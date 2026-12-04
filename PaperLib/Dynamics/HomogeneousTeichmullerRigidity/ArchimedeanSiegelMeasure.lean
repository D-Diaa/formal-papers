module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjectiveHaarMeasure

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Finite Haar Measure of Archimedean Siegel Sets in $\mathrm{PGL}_n(\mathbb{R})$ and $\mathbb{C}$

This module proves that every archimedean Siegel set in $\mathrm{PGL}_n(\mathbb{R})$,
$\mathrm{PGL}_n(\mathbb{C})$, and $\mathrm{PGL}_n(F_w)$ (for an infinite place $w$ of a number
field $F$) has finite Haar measure for every $n \ge 1$.

The proof avoids Lie-algebraic Iwasawa Jacobians: we cover the projective Siegel set by a countable
family of compact dyadic shells in the diagonal parameters, embed each shell's lift in
`detShellGL 𝕜 n` into a measurable reverse-order Gram–Schmidt box `gsBox`, bound its matrix volume
by iterated Fubini over the rows, and sum the resulting geometric decay over the integer lattice of
dyadic exponents using Abel summation.

## Main declarations

- `Dynamics.measure_siegelSetPGL_lt_top_real`: finiteness of Haar measure for Siegel sets in
  $\mathrm{PGL}_n(\mathbb{R})$.
- `Dynamics.measure_siegelSetPGL_lt_top_complex`: finiteness of Haar measure for Siegel sets in
  $\mathrm{PGL}_n(\mathbb{C})$.
- `Dynamics.measure_siegelSetPGLInfinitePlace_lt_top`: finiteness of Haar measure for Siegel sets
  in $\mathrm{PGL}_n(F_w)$ at every infinite place $w$ of a field $F$.
-/

open Filter Function InnerProductSpace MeasureTheory NumberField Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixGroups Pointwise

namespace Dynamics

public section

/-! ### 1. Reverse Gram–Schmidt box volume bound via iterated Fubini -/

section BoxVolumeBound

/-- Convert a raw coordinate vector in `Fin n → 𝕜` to `EuclideanSpace 𝕜 (Fin n)`. -/
private abbrev toEuc {𝕜 : Type*} {n : ℕ} (v : Fin n → 𝕜) :
    EuclideanSpace 𝕜 (Fin n) :=
  (WithLp.equiv 2 (Fin n → 𝕜)).symm v

private lemma measurable_toEuc {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {n : ℕ} : Measurable (toEuc (𝕜 := 𝕜) (n := n)) :=
  (PiLp.homeomorph 2 fun _ : Fin n ↦ 𝕜).symm.continuous.measurable

private lemma measurable_gramSchmidt_coord {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (j : Fin r) :
    Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
      gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j) := by
  suffices ∀ (k : ℕ) (hk : k < r),
      Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
        gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) ⟨k, hk⟩) from this j.1 j.2
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let j : Fin r := ⟨k, hk⟩
    have hEq : (fun v : Fin r → (Fin n → 𝕜) ↦ gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j) =
        fun v ↦ toEuc (v j) - ∑ i ∈ Finset.Iio j,
          (⟪gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i, toEuc (v j)⟫_𝕜 /
            (‖gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i‖ : 𝕜) ^ 2) •
          gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i := by
      funext v
      exact eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 (fun l ↦ toEuc (v l)) j).symm
    rw [hEq]
    refine (measurable_toEuc.comp (measurable_pi_apply j)).sub ?_
    refine Finset.measurable_sum (Finset.Iio j) fun i hi_mem ↦ ?_
    have hi := ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi_mem)) i.2
    have hinner : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
        ⟪gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i, toEuc (v j)⟫_𝕜 :=
      (continuous_inner (𝕜 := 𝕜)).measurable.comp
        (hi.prodMk (measurable_toEuc.comp (measurable_pi_apply j)))
    have hdenom : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
        (‖gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i‖ : 𝕜) ^ 2 :=
      ((RCLike.continuous_ofReal.comp continuous_norm).pow 2).measurable.comp hi
    exact (hinner.div hdenom).smul hi

private lemma measurable_gramSchmidtNormed_coord {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (j : Fin r) :
    Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
      gramSchmidtNormed 𝕜 (fun i ↦ toEuc (v i)) j) := by
  have hgs := measurable_gramSchmidt_coord (𝕜 := 𝕜) (n := n) j
  have hsc : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
      ((‖gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j‖ : 𝕜)⁻¹) :=
    (RCLike.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hgs)).inv
  exact hsc.smul hgs

/-- Inductive Gram–Schmidt box of `r`-tuples of row vectors in `𝕜^n` (`r ≤ n`). -/
private def gsBox (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : ℝ) :
    (r : ℕ) → (Fin r → ℝ) → Set (Fin r → (Fin n → 𝕜))
  | 0, _ => Set.univ
  | r + 1, a =>
    { v | (v ∘ Fin.castSucc) ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc) ∧
      (∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j ≠ 0) ∧
      (∀ j : Fin r,
        ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
          toEuc (v (Fin.last r))⟫_𝕜‖ ≤ M * a j.castSucc) ∧
      ‖toEuc (v (Fin.last r)) - ∑ j : Fin r,
        ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
          toEuc (v (Fin.last r))⟫_𝕜 •
        gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j‖ ≤ a (Fin.last r) }

private lemma measurableSet_gsBox {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) (M : ℝ) :
    ∀ (r : ℕ) (a : Fin r → ℝ), MeasurableSet (gsBox 𝕜 n M r a)
  | 0, _ => MeasurableSet.univ
  | r + 1, a => by
    have hproj : Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦ v ∘ Fin.castSucc) :=
      Measurable.of_eval fun j : Fin r ↦ measurable_pi_apply j.castSucc
    have hlast : Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦ toEuc (v (Fin.last r))) :=
      measurable_toEuc.comp (measurable_pi_apply (Fin.last r))
    have hgs : ∀ j : Fin r, Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
        gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j) := fun j ↦
      (measurable_gramSchmidt_coord (𝕜 := 𝕜) (n := n) j).comp hproj
    have hgsn : ∀ j : Fin r, Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
        gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j) := fun j ↦
      (measurable_gramSchmidtNormed_coord (𝕜 := 𝕜) (n := n) j).comp hproj
    have h1 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        (v ∘ Fin.castSucc) ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc)} :=
      (measurableSet_gsBox n M r (a ∘ Fin.castSucc)).preimage hproj
    have h2 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j ≠ 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (isClosed_singleton.measurableSet.compl).preimage (hgs j)
    have h3 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ∀ j : Fin r,
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜‖ ≤ M * a j.castSucc} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hfn : Measurable fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜‖ :=
        continuous_norm.measurable.comp
          ((continuous_inner (𝕜 := 𝕜)).measurable.comp ((hgsn j).prodMk hlast))
      exact measurableSet_le hfn measurable_const
    have h4 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ‖toEuc (v (Fin.last r)) - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j‖ ≤
            a (Fin.last r)} := by
      have hsum : Measurable fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
          ∑ j : Fin r,
            ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
              toEuc (v (Fin.last r))⟫_𝕜 •
            gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j :=
        Finset.measurable_sum _ fun j _ ↦
          ((continuous_inner (𝕜 := 𝕜)).measurable.comp ((hgsn j).prodMk hlast)).smul (hgsn j)
      exact measurableSet_le (continuous_norm.measurable.comp (hlast.sub hsum)) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))

private lemma vecAddHaar_image_orthonormalBasis_repr {𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    (b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (s : Set (Fin n → 𝕜)) :
    vecAddHaar 𝕜 n ((fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' s) =
      vecAddHaar 𝕜 n s := by
  let eLp : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] (Fin n → 𝕜) :=
    WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
  let L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    eLp.toLinearMap.comp (b.repr.toLinearEquiv.toLinearMap.comp eLp.symm.toLinearMap)
  have hdet_norm : ‖L.det‖ = 1 := by
    have hconj : L.det = b.repr.toLinearEquiv.toLinearMap.det :=
      LinearMap.det_conj b.repr.toLinearEquiv.toLinearMap eLp
    let std := EuclideanSpace.basisFun (Fin n) 𝕜
    let U : Matrix (Fin n) (Fin n) 𝕜 := b.repr.toMatrix std.toBasis std.toBasis
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
      b.repr.toMatrix_mem_unitaryGroup std std
    have hdet_eq : b.repr.toLinearEquiv.toLinearMap.det = U.det :=
      (LinearMap.det_toMatrix std.toBasis b.repr.toLinearEquiv.toLinearMap).symm
    have hunit := (Matrix.det_of_mem_unitary hU_mem).2
    rw [RCLike.star_def, RCLike.mul_conj] at hunit
    norm_cast at hunit
    rw [hconj, hdet_eq]
    rwa [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hunit
  have hEq : (fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' s =
      (L.restrictScalars ℝ) '' s := rfl
  rw [hEq, Measure.addHaar_image_linearMap, hd L, hdet_norm, one_pow, ENNReal.ofReal_one, one_mul]

private lemma vecAddHaar_gsBox_slice_le {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (hr : r < n) (M : ℝ) (hM : 0 ≤ M) (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    {v : Fin r → (Fin n → 𝕜)}
    (hv : ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i)) j ≠ 0) :
    vecAddHaar 𝕜 n
      { w : Fin n → 𝕜 |
        (∀ j : Fin r,
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j, toEuc w⟫_𝕜‖ ≤
            M * a j.castSucc) ∧
        ‖toEuc w - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j, toEuc w⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j‖ ≤ a (Fin.last r) } ≤
      ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
        (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
        ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
  let e : Fin r → EuclideanSpace 𝕜 (Fin n) :=
    gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i))
  have he_ne : ∀ j : Fin r, e j ≠ 0 := fun j ↦ by
    simp only [e, gramSchmidtNormed]
    exact smul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv j))))
      (hv j)
  have he_ortho : Orthonormal 𝕜 e := by
    refine ⟨fun j ↦ gramSchmidtNormed_unit_length' (he_ne j), fun i j hij ↦ ?_⟩
    simp [e, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal 𝕜 _ hij]
  let s : Set (Fin n) := {i : Fin n | i.1 < r}
  let extVec : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    if h : i.1 < r then e ⟨i.1, h⟩ else 0
  have hext_ortho : Orthonormal 𝕜 (s.domRestrict extVec) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · simp only [Set.domRestrict_apply, extVec, show i.1 < r from hi, ↓reduceDIte]
      exact he_ortho.1 ⟨i.1, hi⟩
    · simp only [Set.domRestrict_apply, extVec, show i.1 < r from hi, show j.1 < r from hj,
        ↓reduceDIte]
      refine he_ortho.2 fun h ↦ hij (Subtype.ext (Fin.ext ?_))
      exact congrArg (Fin.val : Fin r → ℕ) h
  have hfinrank : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by
    simp
  obtain ⟨b, hb⟩ := hext_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb_lt : ∀ j : Fin r, b ⟨j.1, Nat.lt_trans j.2 hr⟩ = e j := fun j ↦ by
    have h := hb ⟨j.1, Nat.lt_trans j.2 hr⟩ j.2
    simpa [extVec, j.2] using h
  let rad : Fin n → ℝ := fun i ↦
    if h : i.1 < r then M * a ⟨i.1, Nat.lt_trans h (Nat.lt_succ_self r)⟩
    else a (Fin.last r)
  set S : Set (Fin n → 𝕜) :=
    { w | (∀ j : Fin r, ‖⟪e j, toEuc w⟫_𝕜‖ ≤ M * a j.castSucc) ∧
      ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ ≤ a (Fin.last r) }
  have hsub : (fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' S ⊆
      Set.univ.pi fun i : Fin n ↦ Metric.closedBall (0 : 𝕜) (rad i) := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ i _
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hi : i.1 < r
    · simp only [rad, hi, ↓reduceDIte]
      have hbi : b i = e ⟨i.1, hi⟩ := hb_lt ⟨i.1, hi⟩
      rw [b.repr_apply_apply, hbi]
      exact hw1 ⟨i.1, hi⟩
    · simp only [rad, hi, ↓reduceDIte]
      have horth : ∀ j : Fin r, ⟪b i, e j⟫_𝕜 = 0 := fun j ↦ by
        rw [← hb_lt j]
        refine b.orthonormal.2 fun heq ↦ hi ?_
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      have hinner_eq : ⟪b i, toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j⟫_𝕜 =
          b.repr (toEuc w) i := by
        rw [inner_sub_right, inner_sum, Finset.sum_eq_zero (fun j _ ↦ by
          rw [inner_smul_right, horth j, mul_zero]), sub_zero, b.repr_apply_apply]
      calc ‖b.repr (toEuc w) i‖
          = ‖⟪b i, toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j⟫_𝕜‖ := by
            rw [hinner_eq]
        _ ≤ ‖b i‖ * ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ :=
            norm_inner_le_norm _ _
        _ = ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ := by
            rw [b.orthonormal.1 i, one_mul]
        _ ≤ a (Fin.last r) := hw2
  have hvol_ball : ∀ R : ℝ, 0 ≤ R →
      (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) R) =
        ENNReal.ofReal (R ^ Module.finrank ℝ 𝕜) *
          (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1) := fun R hR ↦ by
    by_cases hR0 : R = 0
    · subst hR0
      have hd_pos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
      rw [zero_pow hd_pos.ne', ENNReal.ofReal_zero, zero_mul, Metric.closedBall_zero]
      exact measure_singleton (0 : 𝕜)
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hEq : Metric.closedBall (0 : 𝕜) R = R • Metric.closedBall (0 : 𝕜) 1 := by
        ext x
        simp only [Metric.mem_closedBall, dist_zero_right,
          Set.mem_smul_set_iff_inv_smul_mem₀ hR_pos.ne', norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hR_pos, inv_mul_le_iff₀ hR_pos, mul_one]
      rw [hEq, Measure.addHaar_smul_of_nonneg _ hR]
  calc vecAddHaar 𝕜 n S
      = vecAddHaar 𝕜 n ((fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' S) :=
        (vecAddHaar_image_orthonormalBasis_repr hd b S).symm
    _ ≤ vecAddHaar 𝕜 n (Set.univ.pi fun i : Fin n ↦ Metric.closedBall (0 : 𝕜) (rad i)) :=
        measure_mono hsub
    _ = ∏ i : Fin n, (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) (rad i)) := by
        rw [vecAddHaar_def, Measure.pi_pi]
    _ = ∏ i : Fin n, (ENNReal.ofReal ((rad i) ^ Module.finrank ℝ 𝕜) *
          (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ hvol_ball (rad i) ?_
        dsimp only [rad]
        split_ifs
        · exact mul_nonneg hM (ha _).le
        · exact (ha _).le
    _ = ((Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1)) ^ n *
          ∏ i : Fin n, ENNReal.ofReal ((rad i) ^ Module.finrank ℝ 𝕜) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_comm]
    _ = ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
          (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
          ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
        rw [mul_assoc]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
        congr 1
        · refine Finset.prod_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
            (fun j _ ↦ ⟨⟨j.1, Nat.lt_trans j.2 hr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            fun i hi ↦ ?_
          have hlt : i.1 < r := (Finset.mem_filter.mp hi).2
          simp [rad, hlt]
        · have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r)).card = n - r := by
            have hlt_card : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card = r := by
              trans (Finset.univ : Finset (Fin r)).card
              · exact Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
                  (fun j _ ↦ ⟨⟨j.1, Nat.lt_trans j.2 hr⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              · exact Finset.card_fin r
            have hadd := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < r)
            rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hadd
            omega
          calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r),
                ENNReal.ofReal (rad i ^ Module.finrank ℝ 𝕜)
              = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r),
                  ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hnot : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
                simp [rad, hnot]
            _ = ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
                rw [Finset.prod_const, hcard]

private lemma pi_vecAddHaar_gsBox_le {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜) :
    ∀ (r : ℕ), r ≤ n → ∀ (a : Fin r → ℝ), (∀ i, 0 < a i) →
      (Measure.pi fun _ : Fin r ↦ vecAddHaar 𝕜 n) (gsBox 𝕜 n M r a) ≤
        ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ (r * n) *
          ENNReal.ofReal (M ^ (Module.finrank ℝ 𝕜 * (r * (r - 1) / 2))) *
          ∏ j : Fin r, ENNReal.ofReal ((a j) ^ (Module.finrank ℝ 𝕜 * (n + r - 1 - 2 * j.1)))
  | 0, _, _, _ => by
    simp [gsBox]
  | r + 1, hr, a, ha => by
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    let μr : Measure (Fin r → (Fin n → 𝕜)) := Measure.pi fun _ : Fin r ↦ vecAddHaar 𝕜 n
    let μr1 : Measure (Fin (r + 1) → (Fin n → 𝕜)) :=
      Measure.pi fun _ : Fin (r + 1) ↦ vecAddHaar 𝕜 n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin n → 𝕜)) (Fin.last r)
    have hmp : MeasurePreserving e μr1 ((vecAddHaar 𝕜 n).prod μr) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ vecAddHaar 𝕜 n) (Fin.last r)
    have hmeas_box : MeasurableSet (gsBox 𝕜 n M (r + 1) a) := measurableSet_gsBox n M (r + 1) a
    have hmeas_img : MeasurableSet (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) :=
      hmeas_box.preimage e.symm.measurable
    have hEq_meas : μr1 (gsBox 𝕜 n M (r + 1) a) =
        ((vecAddHaar 𝕜 n).prod μr) (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable hmeas_img]
      congr 1; ext x; simp
    rw [hEq_meas, Measure.prod_apply_symm hmeas_img]
    set C_slice : ℝ≥0∞ :=
      ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
        (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
        ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r)
    have hcomp_eq : ∀ (w : Fin n → 𝕜) (v : Fin r → (Fin n → 𝕜)),
        (e.symm (w, v)) ∘ Fin.castSucc = v := fun w v ↦ by
      funext i; simp [e]
    have hslice_le : ∀ v : Fin r → (Fin n → 𝕜),
        vecAddHaar 𝕜 n ((fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a)) ≤
          (gsBox 𝕜 n M r (a ∘ Fin.castSucc)).indicator (fun _ ↦ C_slice) v := by
      intro v
      by_cases hv_box : v ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc)
      · rw [Set.indicator_of_mem hv_box]
        by_cases hv_ne : ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i)) j ≠ 0
        · refine (measure_mono ?_).trans (vecAddHaar_gsBox_slice_le hr_lt M hM a ha hd hv_ne)
          intro w hw
          have hw' : e.symm (w, v) ∈ gsBox 𝕜 n M (r + 1) a := hw
          have hlast : e.symm (w, v) (Fin.last r) = w := by simp [e]
          have hfun : (fun i : Fin r ↦ toEuc (e.symm (w, v) i.castSucc)) =
              fun i : Fin r ↦ toEuc (v i) := funext fun i ↦
            congrArg toEuc (congrFun (hcomp_eq w v) i)
          rcases hw' with ⟨_, _, hw3, hw4⟩
          rw [hlast, hfun] at hw3 hw4
          exact ⟨hw3, hw4⟩
        · have hempty :
              (fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) = ∅ := by
            ext w
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hw
            have hfun : (fun i : Fin r ↦ toEuc (e.symm (w, v) i.castSucc)) =
                fun i : Fin r ↦ toEuc (v i) := funext fun i ↦
              congrArg toEuc (congrFun (hcomp_eq w v) i)
            exact hv_ne (hfun ▸ hw.2.1)
          rw [hempty, measure_empty]
          exact bot_le
      · rw [Set.indicator_of_notMem hv_box]
        have hempty : (fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) = ∅ := by
          ext w; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hw ↦ hv_box (hcomp_eq w v ▸ hw.1)
        rw [hempty, measure_empty]
    have hIH := pi_vecAddHaar_gsBox_le M hM hd r hr_lt.le (a ∘ Fin.castSucc)
      (fun i ↦ ha i.castSucc)
    have hlin : ∫⁻ v, vecAddHaar 𝕜 n ((fun w ↦ (w, v)) ⁻¹'
          (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a)) ∂μr ≤
        C_slice * μr (gsBox 𝕜 n M r (a ∘ Fin.castSucc)) := by
      refine (lintegral_mono hslice_le).trans_eq ?_
      rw [lintegral_indicator (measurableSet_gsBox n M r (a ∘ Fin.castSucc)), setLIntegral_const]
    have hmul : C_slice * μr (gsBox 𝕜 n M r (a ∘ Fin.castSucc)) ≤
        C_slice * (((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ (r * n) *
          ENNReal.ofReal (M ^ (Module.finrank ℝ 𝕜 * (r * (r - 1) / 2))) *
          ∏ j : Fin r, ENNReal.ofReal
            ((a j.castSucc) ^ (Module.finrank ℝ 𝕜 * (n + r - 1 - 2 * j.1)))) := by
      gcongr; exact hIH
    refine hlin.trans (hmul.trans (le_of_eq ?_))
    set B₁ : ℝ≥0∞ := (Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)
    set d : ℕ := Module.finrank ℝ 𝕜
    have hM_prod : ∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d) =
        ENNReal.ofReal (M ^ (d * r)) * ∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ d) := by
      have h1 : ∀ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d) =
          ENNReal.ofReal (M ^ d) * ENNReal.ofReal ((a j.castSucc) ^ d) := fun j ↦ by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hM d)]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (pow_nonneg hM d), ← pow_mul]
    have hM_comb : ENNReal.ofReal (M ^ (d * r)) * ENNReal.ofReal (M ^ (d * (r * (r - 1) / 2))) =
        ENNReal.ofReal (M ^ (d * ((r + 1) * r / 2))) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hM _), ← pow_add, ← mul_add]; congr 3
      cases r with
      | zero => simp
      | succ k =>
        have hEq : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
        rw [show k + 1 + 1 = k + 2 from rfl, Nat.add_sub_cancel, hEq,
          Nat.add_mul_div_right _ _ two_pos]
        omega
    have ha_last : ENNReal.ofReal ((a (Fin.last r)) ^ d) ^ (n - r) =
        ENNReal.ofReal ((a (Fin.last r)) ^ (d * (n + (r + 1) - 1 - 2 * (Fin.last r).1))) := by
      rw [← ENNReal.ofReal_pow (pow_nonneg (ha _).le d), ← pow_mul]; congr 3
      simp only [Fin.val_last]; omega
    have ha_init : (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ d)) *
        (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + r - 1 - 2 * j.1)))) =
        ∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + (r + 1) - 1 - 2 * j.1))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (ha _).le _), ← pow_add, ← mul_one_add]
      congr 3
      have hj : j.1 < r := j.2
      omega
    have hprod_split :
        ∏ j : Fin (r + 1), ENNReal.ofReal ((a j) ^ (d * (n + (r + 1) - 1 - 2 * j.1))) =
        (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + (r + 1) - 1 - 2 * j.1)))) *
          ENNReal.ofReal ((a (Fin.last r)) ^ (d * (n + (r + 1) - 1 - 2 * (Fin.last r).1))) :=
      Fin.prod_univ_castSucc _
    have hB_pow : B₁ ^ n * B₁ ^ (r * n) = B₁ ^ ((r + 1) * n) := by
      rw [← pow_add, show n + r * n = (r + 1) * n by ring]
    dsimp only [C_slice]
    change B₁ ^ n * (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d)) *
        ENNReal.ofReal (a (Fin.last r) ^ d) ^ (n - r) * _ = _
    rw [hM_prod, ha_last, hprod_split, ← ha_init, Nat.add_sub_cancel r 1, ← hM_comb, ← hB_pow]
    ring

end BoxVolumeBound

/-! ### 2. Dyadic shell decomposition and finite Siegel volume -/

section SiegelFiniteVolume

private lemma prod_two_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ (f i) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

private lemma rev_rows_mem_gsBox {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : ℝ}
    {u k : GL (Fin n) 𝕜} {d a : Fin n → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
    (huM : ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M)
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hd_pos : ∀ i, 0 < d i) (hda : ∀ i, d i ≤ a i) :
    (fun i : Fin n ↦
      ((u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜)) *
        (k : Matrix (Fin n) (Fin n) 𝕜)) (Fin.rev i)) ∈
      gsBox 𝕜 n M n (fun i ↦ a (Fin.rev i)) := by
  let X : Matrix (Fin n) (Fin n) 𝕜 :=
    (u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜)) *
      (k : Matrix (Fin n) (Fin n) 𝕜)
  let row : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦ toEuc (X (Fin.rev i))
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    toEuc ((k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i))
  have hkU : (k : Matrix (Fin n) (Fin n) 𝕜) ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
  have he_ortho : Orthonormal 𝕜 e := by
    have hkk : (k : Matrix (Fin n) (Fin n) 𝕜) * (k : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hkU
    have hinner : ∀ i j : Fin n, ⟪e i, e j⟫_𝕜 = if i = j then 1 else 0 := fun i j ↦ by
      have hentry := congrFun (congrFun hkk (Fin.rev j)) (Fin.rev i)
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      have hsum : ⟪e i, e j⟫_𝕜 =
          ∑ l : Fin n, (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev j) l *
            star ((k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) l) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [e, RCLike.inner_apply]
      rw [hsum]
      simpa [Matrix.conjTranspose_apply, Fin.rev_inj, eq_comm] using hentry
    refine ⟨fun i ↦ ?_, fun i j hij ↦ by simp [hinner i j, hij]⟩
    have hsq : (‖e i‖ : 𝕜) ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq_to_K, hinner i i]
      simp
    have hsqR : ‖e i‖ ^ 2 = 1 := by
      have := congrArg RCLike.re hsq
      simpa using this
    nlinarith [norm_nonneg (e i)]
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hrow_eq : ∀ i : Fin n,
      row i = ((d (Fin.rev i) : 𝕜) • e i) +
        ∑ j ∈ Finset.Iio i,
          ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) * (d (Fin.rev j) : 𝕜)) •
            e j := by
    intro i
    ext l
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    change X (Fin.rev i) l = (d (Fin.rev i) : 𝕜) *
        (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) l +
      ∑ j ∈ Finset.Iio i,
        ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) * (d (Fin.rev j) : 𝕜)) *
          (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev j) l
    dsimp only [X]
    rw [Matrix.mul_apply]
    have hmul_diag : ∀ m : Fin n,
        ((u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜))) (Fin.rev i) m *
          (k : Matrix (Fin n) (Fin n) 𝕜) m l =
        ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) m * (d m : 𝕜)) *
          (k : Matrix (Fin n) (Fin n) 𝕜) m l := fun m ↦ by
      rw [Matrix.mul_diagonal]
    simp_rw [hmul_diag]
    let eRev : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    rw [← Equiv.sum_comp eRev]
    dsimp only [eRev, Equiv.coe_fn_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev i) = 1 := hu'.apply_diag _
    rw [hdiag, one_mul]
    congr 1
    symm
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hj).ne, Finset.mem_univ _⟩)
      fun j hj hnot ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hlt : i < j := lt_of_le_of_ne (not_lt.mp (by simpa [Finset.mem_Iio] using hnot)) hne.symm
    have hrev_lt : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hlt
    have hzero : (u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) = 0 :=
      hu'.isUpperTriangular hrev_lt
    rw [hzero, zero_mul, zero_mul]
  have hgs_eq : ∀ (r : ℕ) (hr : r ≤ n) (i : Fin r),
      gramSchmidt 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) i =
        (d (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) : 𝕜) •
          e ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := by
    intro r hr i
    suffices ∀ (m : ℕ) (hm : m < r),
        gramSchmidt 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) ⟨m, hm⟩ =
          (d (Fin.rev ⟨m, Nat.lt_of_lt_of_le hm hr⟩) : 𝕜) •
            e ⟨m, Nat.lt_of_lt_of_le hm hr⟩ from this i.1 i.2
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let i : Fin r := ⟨m, hm⟩
      let f : Fin r → EuclideanSpace 𝕜 (Fin n) := fun l ↦ row ⟨l.1, Nat.lt_of_lt_of_le l.2 hr⟩
      have hgs_sub : gramSchmidt 𝕜 f i = f i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f j :=
        eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 f i).symm
      have hsum_eq : ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f j =
          ∑ j ∈ Finset.Iio ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩,
            ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)
              (Fin.rev j) * (d (Fin.rev j) : 𝕜)) • e j := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩)
          (fun j hj ↦ Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj))))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun k hk ↦ ⟨⟨k.1, Nat.lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hk)) i.2⟩,
            Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk))), rfl⟩)
          fun j hj ↦ ?_
        have hjlt : j < i := Finset.mem_Iio.mp hj
        have hjgs : gramSchmidt 𝕜 f j =
            (d (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) : 𝕜) •
              e ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := ih j.1 hjlt j.2
        rw [hjgs]
        set dj : ℝ := d (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩)
        have hdj_pos : 0 < dj := hd_pos _
        set ej := e ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩
        have hnorm : (‖(dj : 𝕜) • ej‖ : 𝕜) ^ 2 = (dj : 𝕜) ^ 2 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hdj_pos, he_ortho.1 _, mul_one]
        have hstar_dj : starRingEnd 𝕜 (dj : 𝕜) = (dj : 𝕜) := RCLike.conj_ofReal dj
        rw [inner_smul_left, hstar_dj, hnorm, smul_smul]
        have hcoeff : (dj : 𝕜) * ⟪ej, f i⟫_𝕜 / (dj : 𝕜) ^ 2 * (dj : 𝕜) = ⟪ej, f i⟫_𝕜 := by
          have hne : (dj : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hdj_pos.ne'
          field_simp [hne]
        rw [hcoeff]
        dsimp only [f]
        rw [hrow_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, inner_add_right, inner_smul_right,
          he_ortho.2 (fun h ↦ hjlt.ne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))), mul_zero,
          zero_add, inner_sum]
        rw [Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he_ortho.1 _, RCLike.ofReal_one,
            one_pow, mul_one]
        · intro b _ hne
          rw [inner_smul_right, he_ortho.2 (Ne.symm hne), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hjlt)) hnot
      change gramSchmidt 𝕜 f i = _
      rw [hgs_sub, hsum_eq]
      dsimp only [f]
      rw [hrow_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, add_sub_cancel_right]
  have hgsn_eq : ∀ (r : ℕ) (hr : r ≤ n) (i : Fin r),
      gramSchmidtNormed 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) i =
        e ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := fun r hr i ↦ by
    rw [gramSchmidtNormed, hgs_eq r hr i, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hd_pos _), he_ortho.1 _, mul_one, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ (hd_pos _).ne',
      RCLike.ofReal_one, one_smul]
  have hinner_row : ∀ {r : ℕ} (hr : r + 1 ≤ n) (j : Fin r),
      ⟪gramSchmidtNormed 𝕜
          (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
        row ⟨r, hr⟩⟫_𝕜 =
      (u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨r, hr⟩)
        (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩) *
        (d (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩) : 𝕜) := by
    intro r hr j
    rw [hgsn_eq r (Nat.le_of_succ_le hr) j, hrow_eq ⟨r, hr⟩, inner_add_right, inner_smul_right,
      he_ortho.2 (fun h ↦ (j.2).ne (congrArg (Fin.val : Fin n → ℕ) h)), mul_zero, zero_add,
      inner_sum]
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he_ortho.1 _, RCLike.ofReal_one,
        one_pow, mul_one]
    · intro b _ hne
      rw [inner_smul_right, he_ortho.2 (Ne.symm hne), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr j.2)) hnot
  have hmem : ∀ (r : ℕ) (hr : r ≤ n),
      (fun i : Fin r ↦ X (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)) ∈
        gsBox 𝕜 n M r (fun i : Fin r ↦ a (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)) := by
    intro r
    induction r with
    | zero => intro _; trivial
    | succ r ih =>
      intro hr
      refine ⟨ih (Nat.le_of_succ_le hr), ?_, ?_, ?_⟩
      · intro j
        change gramSchmidt 𝕜
          (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j ≠ 0
        rw [hgs_eq r (Nat.le_of_succ_le hr) j]
        exact smul_ne_zero (RCLike.ofReal_ne_zero.mpr (hd_pos _).ne') (he_ortho.ne_zero _)
      · intro j
        change ‖⟪gramSchmidtNormed 𝕜
            (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
          row ⟨r, hr⟩⟫_𝕜‖ ≤
          M * a (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩)
        rw [hinner_row hr j, norm_mul, RCLike.norm_ofReal, abs_of_pos (hd_pos _)]
        have hlt : Fin.rev ⟨r, hr⟩ <
            Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩ :=
          Fin.rev_lt_rev.mpr j.2
        exact mul_le_mul (huM _ _ hlt) (hda _) (hd_pos _).le
          ((norm_nonneg _).trans (huM _ _ hlt))
      · change ‖row ⟨r, hr⟩ - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜
              (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
            row ⟨r, hr⟩⟫_𝕜 •
          gramSchmidtNormed 𝕜
            (fun i : Fin r ↦
              row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j‖ ≤
          a (Fin.rev ⟨r, hr⟩)
        have hsum_eq : ∑ j : Fin r,
            ⟪gramSchmidtNormed 𝕜
                (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
              row ⟨r, hr⟩⟫_𝕜 •
            gramSchmidtNormed 𝕜
              (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j =
            ∑ j ∈ Finset.Iio ⟨r, hr⟩,
              ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨r, hr⟩) (Fin.rev j) *
                (d (Fin.rev j) : 𝕜)) • e j := by
          refine Finset.sum_bij
            (fun j _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩)
            (fun j _ ↦ Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr j.2))
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
            (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _,
              rfl⟩)
            fun j _ ↦ by rw [hinner_row hr j, hgsn_eq r (Nat.le_of_succ_le hr) j]
        rw [hsum_eq, hrow_eq ⟨r, hr⟩, add_sub_cancel_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (hd_pos _), he_ortho.1 _, mul_one]
        exact hda _
  simpa using hmem n le_rfl

private lemma sum_weighted_diff : ∀ (r : ℕ) (f : Fin (r + 1) → ℤ),
    ∑ j : Fin r, ((j.1 + 1 : ℤ) * (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) =
      (∑ k : Fin (r + 1), f k) - (r + 1 : ℤ) * f (Fin.last r)
  | 0, f => by simp
  | r + 1, f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := sum_weighted_diff r (f ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last] at ih ⊢
    have h1 : (⟨r, by omega⟩ : Fin (r + 2)) = (Fin.last r).castSucc := rfl
    have h2 : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
    have hsum :
        ∑ x : Fin r, ((x.1 + 1 : ℤ) * (f (⟨x.1, by omega⟩ : Fin (r + 1)).castSucc -
          f (⟨x.1 + 1, by omega⟩ : Fin (r + 1)).castSucc)) =
        ∑ x : Fin r, ((x.1 + 1 : ℤ) * (f ⟨x.1, by omega⟩ - f ⟨x.1 + 1, by omega⟩)) := rfl
    rw [hsum] at ih
    rw [h1, h2]
    push_cast at ih ⊢
    linarith

private lemma abel_sum_siegel_exponent_succ : ∀ (r : ℕ) (m : Fin (r + 1) → ℤ),
    ∑ k : Fin (r + 1), ((2 * (k.1 : ℤ) + 1) * m k) =
      ((r + 1 : ℕ) : ℤ) * (∑ k : Fin (r + 1), m k) -
        ∑ j : Fin r,
          ((j.1 + 1 : ℤ) * ((r - j.1 : ℕ) : ℤ) *
            (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩))
  | 0, m => by simp
  | r + 1, m => by
    have hih := abel_sum_siegel_exponent_succ r (m ∘ Fin.castSucc)
    have hdiff :
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * ((r + 1 - j.1 : ℕ) : ℤ) *
            (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) -
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * ((r - j.1 : ℕ) : ℤ) *
            (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) =
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 < r := j.2
      have hcast : ((r + 1 - j.1 : ℕ) : ℤ) - ((r - j.1 : ℕ) : ℤ) = 1 := by omega
      have hfac : ∀ a b c d : ℤ, a * b * d - a * c * d = a * (b - c) * d := fun _ _ _ _ ↦ by ring
      rw [hfac, hcast, mul_one]
    have htel :
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) =
          (∑ k : Fin (r + 1), m k.castSucc) - (r + 1 : ℤ) * m (Fin.last r).castSucc :=
      sum_weighted_diff r (m ∘ Fin.castSucc)
    have hS1 : ∑ k : Fin (r + 2), ((2 * (k.1 : ℤ) + 1) * m k) =
        (∑ k : Fin (r + 1), ((2 * (k.1 : ℤ) + 1) * m k.castSucc)) +
          (2 * ((r + 1 : ℕ) : ℤ) + 1) * m (Fin.last (r + 1)) := by
      simpa [Fin.val_castSucc, Fin.val_last] using
        Fin.sum_univ_castSucc (fun k : Fin (r + 2) ↦ (2 * (k.1 : ℤ) + 1) * m k)
    have hS3 :
        ∑ j : Fin (r + 1), ((j.1 + 1 : ℤ) * ((r + 1 - j.1 : ℕ) : ℤ) *
          (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) =
        (∑ j : Fin r, ((j.1 + 1 : ℤ) * ((r + 1 - j.1 : ℕ) : ℤ) *
          (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩))) +
          ((r : ℤ) + 1) * (m (Fin.last r).castSucc - m (Fin.last (r + 1))) := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; congr 1
      have hsub : ((r + 1 - r : ℕ) : ℤ) = 1 := by omega
      rw [hsub, mul_one]; rfl
    rw [hS1, Fin.sum_univ_castSucc m, hS3]
    simp only [Function.comp_apply] at hih
    have hsum_cast :
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * ((r - j.1 : ℕ) : ℤ) *
          (m (⟨j.1, by omega⟩ : Fin (r + 1)).castSucc -
            m (⟨j.1 + 1, by omega⟩ : Fin (r + 1)).castSucc)) =
        ∑ j : Fin r, ((j.1 + 1 : ℤ) * ((r - j.1 : ℕ) : ℤ) *
          (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) := rfl
    rw [hsum_cast] at hih; push_cast at hih ⊢; linarith

private lemma abel_sum_siegel_exponent {n : ℕ} (m : Fin n → ℤ) :
    ∑ k : Fin n, ((2 * (k.1 : ℤ) + 1) * m k) =
      (n : ℤ) * (∑ k : Fin n, m k) -
        ∑ j : Fin (n - 1),
          ((j.1 + 1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ) *
            (m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩)) := by
  cases n with
  | zero => simp
  | succ r => exact abel_sum_siegel_exponent_succ r m

private lemma tsum_geom_inv_two_pi (k : ℕ) :
    ∑' t : Fin k → ℕ, ∏ j : Fin k, ((2 : ℝ≥0∞)⁻¹) ^ (t j) = (2 : ℝ≥0∞) ^ k := by
  induction k with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ k ihk =>
    let eFin : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    rw [← eFin.symm.tsum_eq]
    have hsplit : ∀ p : ℕ × (Fin k → ℕ),
        ∏ j : Fin (k + 1), ((2 : ℝ≥0∞)⁻¹) ^ (eFin.symm p j) =
          ((2 : ℝ≥0∞)⁻¹) ^ p.1 * ∏ j : Fin k, ((2 : ℝ≥0∞)⁻¹) ^ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp [eFin]
    simp_rw [hsplit]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ihk, ENNReal.tsum_mul_right]
    have hgeom2 : ∑' a : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ a = 2 := by
      have hreal : ∑' a : ℕ, ((2 : ℝ)⁻¹) ^ a = 2 := tsum_geometric_inv_two
      have hEq : (fun a : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ a) =
          fun a : ℕ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ a) := funext fun a ↦ by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num)), hreal,
        ENNReal.ofReal_ofNat]
    rw [hgeom2, pow_succ']

private lemma pglExplicitHaar_siegelSetPGL_lt_top {𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
    [MeasurableSpace PGL(n, 𝕜)] [BorelSpace PGL(n, 𝕜)]
    (hd_vec : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    pglExplicitHaar 𝕜 n (siegelSetPGL 𝕜 n c₀ M) < ⊤ := by
  classical
  let π : GL (Fin n) 𝕜 →* PGL(n, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  set M₀ : ℤ := ⌊Real.logb 2 (c₀ / 2)⌋
  let ValidM : Set (Fin n → ℤ) :=
    { m | -(n : ℤ) ≤ ∑ i : Fin n, m i ∧ (∑ i : Fin n, m i) ≤ 0 ∧
      ∀ (j : ℕ) (hj : j + 1 < n), M₀ ≤ m ⟨j, Nat.lt_of_succ_lt hj⟩ - m ⟨j + 1, hj⟩ }
  let U_M : Set (GL (Fin n) 𝕜) :=
    { u | u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ∧
      ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M }
  have hU_M_comp : IsCompact U_M := by
    let Bmat : Set (Matrix (Fin n) (Fin n) 𝕜) :=
      { A | A.IsUpperTriangular ∧ (∀ i, A i i = 1) ∧ ∀ i j : Fin n, i < j → ‖A i j‖ ≤ M }
    have hBmat_sub : Bmat ⊆ Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun j : Fin n ↦
        Metric.closedBall (0 : 𝕜) (max M 1) := by
      intro A hA i _ j _
      simp only [Metric.mem_closedBall, dist_zero_right]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hA.2.2 i j hij).trans (le_max_left M 1)
      · rw [hA.2.1 i, norm_one]; exact le_max_right M 1
      · rw [hA.1 hji, norm_zero]; exact le_trans zero_le_one (le_max_right M 1)
    have hBmat_closed : IsClosed Bmat := by
      have h1 : IsClosed {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsUpperTriangular} := by
        have hEq : {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsUpperTriangular} =
            ⋂ (i : Fin n) (j : Fin n) (_ : j < i), {A | A i j = 0} := by
          ext A; simp [Matrix.IsUpperTriangular, Matrix.BlockTriangular]
        rw [hEq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
      have h2 : IsClosed {A : Matrix (Fin n) (Fin n) 𝕜 | ∀ i : Fin n, A i i = 1} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦
          isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
      have h3 : IsClosed {A : Matrix (Fin n) (Fin n) 𝕜 |
          ∀ i j : Fin n, i < j → ‖A i j‖ ≤ M} := by
        have hEq : {A : Matrix (Fin n) (Fin n) 𝕜 | ∀ i j : Fin n, i < j → ‖A i j‖ ≤ M} =
            ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {A | ‖A i j‖ ≤ M} := by
          ext A; simp
        rw [hEq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i)))
            continuous_const
      exact h1.inter (h2.inter h3)
    have hBmat_comp : IsCompact Bmat :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_closedBall (0 : 𝕜) (max M 1)).of_isClosed_subset hBmat_closed hBmat_sub
    have hpre_eq : U_M = Units.val ⁻¹' Bmat := by
      ext u
      change (u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜 ∧ _) ↔ _
      rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
      exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    have hBmat_range :
        Bmat ⊆ Set.range (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := by
      intro A hA
      have hdet : A.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hA.1]
        exact Finset.prod_eq_one fun i _ ↦ hA.2.1 i
      exact (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hdet]; exact isUnit_one)
    rw [hpre_eq, (isOpenEmbedding_gl_val 𝕜 n).isInducing.isCompact_iff,
      Set.image_preimage_eq_iff.mpr hBmat_range]
    exact hBmat_comp
  let A_box (m : Fin n → ℤ) : Set (GL (Fin n) 𝕜) :=
    { a | ∃ d : Fin n → ℝ,
        (∀ i, (2 : ℝ) ^ (m i) ≤ d i ∧ d i ≤ (2 : ℝ) ^ (m i + 1)) ∧
        (a : Matrix (Fin n) (Fin n) 𝕜) = Matrix.diagonal (fun i ↦ (d i : 𝕜)) }
  have hA_box_comp : ∀ m : Fin n → ℤ, IsCompact (A_box m) := fun m ↦ by
    let Dmat : Set (Matrix (Fin n) (Fin n) 𝕜) :=
      (fun d : Fin n → ℝ ↦ Matrix.diagonal (fun i ↦ (d i : 𝕜))) ''
        (Set.univ.pi fun i : Fin n ↦ Set.Icc ((2 : ℝ) ^ (m i)) ((2 : ℝ) ^ (m i + 1)))
    have hDmat_comp : IsCompact Dmat :=
      (isCompact_univ_pi fun i ↦ isCompact_Icc).image
        (Continuous.matrix_diagonal (continuous_pi fun i ↦
          RCLike.continuous_ofReal.comp (continuous_apply i)))
    have hDmat_range :
        Dmat ⊆ Set.range (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := by
      rintro _ ⟨d, hd, rfl⟩
      have hd_pos : ∀ i, 0 < d i := fun i ↦
        lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (m i)) (hd i trivial).1
      rw [Set.mem_range]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ RCLike.ofReal_ne_zero.mpr (hd_pos i).ne'))
    have hpre : A_box m = Units.val ⁻¹' Dmat := by
      ext a
      exact ⟨fun ⟨d, hd, ha⟩ ↦ ⟨d, fun i _ ↦ hd i, ha.symm⟩,
        fun ⟨d, hd, ha⟩ ↦ ⟨d, fun i ↦ hd i trivial, ha.symm⟩⟩
    rw [hpre, (isOpenEmbedding_gl_val 𝕜 n).isInducing.isCompact_iff,
      Set.image_preimage_eq_iff.mpr hDmat_range]
    exact hDmat_comp
  let C_shell (m : Fin n → ℤ) : Set (GL (Fin n) 𝕜) :=
    (fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 × GL (Fin n) 𝕜 ↦ p.1 * p.2.1 * p.2.2) ''
      (U_M ×ˢ (A_box m ×ˢ (unitarySubgroup (GL (Fin n) 𝕜) : Set (GL (Fin n) 𝕜))))
  have hC_shell_comp : ∀ m : Fin n → ℤ, IsCompact (C_shell m) := fun m ↦
    (hU_M_comp.prod ((hA_box_comp m).prod
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup)).image
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd))
  have hcover : siegelSetPGL 𝕜 n c₀ M ⊆ ⋃ m : ValidM, π '' C_shell m.1 := by
    rw [siegelSetPGL_def, siegelSetGL_def]
    rintro _ ⟨g, ⟨u, d, k, hu, huM, hd_pos, hd_ratio, hk, hg_eq⟩, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hprod_pos : 0 < ∏ i : Fin n, d i := Finset.prod_pos fun i _ ↦ hd_pos i
    set s : ℝ := (∏ i : Fin n, d i) ^ (-(n : ℝ)⁻¹)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hprod_pos _
    let d' : Fin n → ℝ := fun i ↦ s * d i
    have hd'_pos : ∀ i, 0 < d' i := fun i ↦ mul_pos hs_pos (hd_pos i)
    have hd'_prod : ∏ i : Fin n, d' i = 1 := by
      simp only [d', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast s n, ← Real.rpow_mul hprod_pos.le, neg_mul,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one, inv_mul_cancel₀ hprod_pos.ne']
    let m : Fin n → ℤ := fun i ↦ ⌊Real.logb 2 (d' i)⌋
    have hm_bounds :
        ∀ i, (2 : ℝ) ^ (m i) ≤ d' i ∧ d' i < (2 : ℝ) ^ (m i + 1) := fun i ↦ by
      have h1 : (m i : ℝ) ≤ Real.logb 2 (d' i) := Int.floor_le _
      have h2 : Real.logb 2 (d' i) < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      have hpow_le : (2 : ℝ) ^ (m i) = (2 : ℝ) ^ (m i : ℝ) := (Real.rpow_intCast 2 (m i)).symm
      have hpow_lt : (2 : ℝ) ^ (m i + 1) = (2 : ℝ) ^ ((m i : ℝ) + 1) := by
        rw [← Real.rpow_intCast 2 (m i + 1), Int.cast_add, Int.cast_one]
      have hd'_eq : d' i = (2 : ℝ) ^ (Real.logb 2 (d' i)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (hd'_pos i)).symm
      rw [hpow_le, hpow_lt]
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [hd'_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      · conv_lhs => rw [hd'_eq]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2
    have hm_valid : m ∈ ValidM := by
      refine ⟨?_, ?_, ?_⟩
      · have hprod_lt : (1 : ℝ) < (2 : ℝ) ^ ((∑ i : Fin n, m i) + (n : ℤ)) := by
          rw [← hd'_prod]
          have h1 : ∏ i : Fin n, d' i < ∏ i : Fin n, (2 : ℝ) ^ (m i + 1) := by
            let i₀ : Fin n := ⟨0, by omega⟩
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
            have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, d' i :=
              Finset.prod_pos fun i _ ↦ hd'_pos i
            have hrest_le : ∏ i ∈ Finset.univ.erase i₀, d' i ≤
                ∏ i ∈ Finset.univ.erase i₀, (2 : ℝ) ^ (m i + 1) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hd'_pos i).le) fun i _ ↦ (hm_bounds i).2.le
            calc d' i₀ * ∏ i ∈ Finset.univ.erase i₀, d' i
                < (2 : ℝ) ^ (m i₀ + 1) * ∏ i ∈ Finset.univ.erase i₀, d' i :=
                  mul_lt_mul_of_pos_right (hm_bounds i₀).2 hrest_pos
              _ ≤ (2 : ℝ) ^ (m i₀ + 1) * ∏ i ∈ Finset.univ.erase i₀, (2 : ℝ) ^ (m i + 1) :=
                  mul_le_mul_of_nonneg_left hrest_le
                    (zpow_pos (by norm_num : (0 : ℝ) < 2) (m i₀ + 1)).le
          have h2 : ∏ i : Fin n, (2 : ℝ) ^ (m i + 1) =
              (2 : ℝ) ^ ((∑ i : Fin n, m i) + (n : ℤ)) := by
            rw [prod_two_zpow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin]
            simp
          exact h2 ▸ h1
        have hpos_exp : (0 : ℤ) < (∑ i : Fin n, m i) + (n : ℤ) := by
          by_contra hle
          push Not at hle
          have : (2 : ℝ) ^ ((∑ i : Fin n, m i) + (n : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) hle
          simp only [zpow_zero] at this
          linarith
        omega
      · have hprod_le : (2 : ℝ) ^ (∑ i : Fin n, m i) ≤ 1 := by
          rw [← hd'_prod, ← prod_two_zpow]
          gcongr with i _
          exact (hm_bounds i).1
        by_contra hgt
        push Not at hgt
        have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (∑ i : Fin n, m i) :=
          zpow_lt_zpow_right₀ (by norm_num) hgt
        simp only [zpow_zero] at this
        linarith
      · intro j hj
        have hrat : c₀ * d' ⟨j + 1, hj⟩ ≤ d' ⟨j, Nat.lt_of_succ_lt hj⟩ := by
          dsimp only [d']
          have := mul_le_mul_of_nonneg_left (hd_ratio j hj) hs_pos.le
          linarith
        have hlt : (c₀ / 2) * (2 : ℝ) ^ (m ⟨j + 1, hj⟩) <
            (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩) := by
          have h1 := (hm_bounds ⟨j + 1, hj⟩).1
          have h2 := (hm_bounds ⟨j, Nat.lt_of_succ_lt hj⟩).2
          have h2' : (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩ + 1) =
              2 * (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩) := by
            rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          rw [h2'] at h2
          have h3 : c₀ * (2 : ℝ) ^ (m ⟨j + 1, hj⟩) ≤ c₀ * d' ⟨j + 1, hj⟩ :=
            mul_le_mul_of_nonneg_left h1 hc₀.le
          linarith
        have hdiv :
            c₀ / 2 < (2 : ℝ) ^ (m ⟨j, Nat.lt_of_succ_lt hj⟩ - m ⟨j + 1, hj⟩) := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), lt_div_iff₀ (zpow_pos (by norm_num) _)]
          exact hlt
        have hlog : Real.logb 2 (c₀ / 2) <
            ((m ⟨j, Nat.lt_of_succ_lt hj⟩ - m ⟨j + 1, hj⟩ : ℤ) : ℝ) := by
          have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv
          rw [← Real.rpow_intCast (2 : ℝ),
            Real.logb_rpow (by norm_num) (by norm_num)] at hlog_lt
          exact hlog_lt
        exact Int.le_of_lt (Int.floor_lt.mpr hlog)
    let sr : GL (Fin n) 𝕜 :=
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.mk0 (s : 𝕜) (RCLike.ofReal_ne_zero.mpr hs_pos.ne'))
    have hsr_center : sr ∈ Subgroup.center (GL (Fin n) 𝕜) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩
    let a' : GL (Fin n) 𝕜 :=
      Units.mkOfMulEqOne (Matrix.diagonal fun i ↦ (d' i : 𝕜))
        (Matrix.diagonal fun i ↦ ((d' i : 𝕜))⁻¹) (by
          ext i j
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hd'_pos i).ne')
          · rfl)
    refine Set.mem_iUnion.mpr ⟨⟨m, hm_valid⟩, u * a' * k, ?_, ?_⟩
    · exact ⟨(u, a', k),
        ⟨⟨hu, huM⟩,
          ⟨d', fun i ↦ ⟨(hm_bounds i).1, (hm_bounds i).2.le⟩, rfl⟩, hk⟩, rfl⟩
    · have hg'_eq : u * a' * k = sr * g := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, Units.val_mul, hg_eq]
        have hd'_mat : (a' : Matrix (Fin n) (Fin n) 𝕜) =
            (s : 𝕜) • Matrix.diagonal (fun i ↦ (d i : 𝕜)) := by
          ext i j
          simp [a', d', Matrix.diagonal_apply, RCLike.ofReal_mul]
        have hs_mat : (sr : Matrix (Fin n) (Fin n) 𝕜) = (s : 𝕜) • 1 := by
          ext i j
          simp [sr, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply, Matrix.one_apply]
        rw [hd'_mat, hs_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [hg'_eq, map_mul, Matrix.ProjGenLinGroup.mk_eq_one.mpr hsr_center, one_mul]
  set d : ℕ := Module.finrank ℝ 𝕜
  have hd_pos_nat : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := 𝕜))
  set B₁ : ℝ≥0∞ := (Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)
  have hB₁_lt_top : B₁ < ⊤ := (isCompact_closedBall (0 : 𝕜) 1).measure_lt_top
  set C_base : ℝ≥0∞ :=
    B₁ ^ (n * n) * ENNReal.ofReal (M ^ (d * (n * (n - 1) / 2))) *
      ENNReal.ofReal ((8 : ℝ) ^ (d * (n * n)))
  have hC_base_lt_top : C_base < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB₁_lt_top) ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hshell_bound : ∀ m : ValidM,
      pglExplicitHaar 𝕜 n (π '' C_shell m.1) ≤
        C_base * ENNReal.ofReal
          ((2 : ℝ) ^ ((d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k)) := by
    intro ⟨m, hm_lo, hm_hi, hm_diff⟩
    let a : Fin n → ℝ := fun i ↦ 8 * (2 : ℝ) ^ (m i)
    have ha_pos : ∀ i, 0 < a i := fun i ↦ by positivity
    let eRev : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let revPi := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ (Fin n → 𝕜)) eRev
    have hrev_apply :
        ∀ (X : Fin n → Fin n → 𝕜) (i : Fin n), revPi X i = X (Fin.rev i) := by
      intro X i
      change Equiv.piCongrLeft (fun _ : Fin n ↦ (Fin n → 𝕜)) eRev X i = X (Fin.rev i)
      simpa [eRev] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ (Fin n → 𝕜)) eRev X (Fin.rev i)
    have hrev_mp : MeasurePreserving revPi
        (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n)
        (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ vecAddHaar 𝕜 n) eRev
    let T_pi : Set (Fin n → Fin n → 𝕜) :=
      revPi ⁻¹' (gsBox 𝕜 n M n (fun i ↦ a (Fin.rev i)))
    have hT_pi_meas : MeasurableSet T_pi :=
      (measurableSet_gsBox n M n _).preimage revPi.measurable
    let T : Set (Matrix (Fin n) (Fin n) 𝕜) := Matrix.of.symm ⁻¹' T_pi
    have hT_meas : MeasurableSet T :=
      hT_pi_meas.preimage (Matrix.ofMeasurableEquiv _ _ _).symm.measurable
    have hmeas_shell : MeasurableSet (π '' C_shell m) :=
      ((hC_shell_comp m).image hπ_cont).isClosed.measurableSet
    have hsub : Units.val '' (π ⁻¹' (π '' C_shell m) ∩ detShellGL 𝕜 n) ⊆ T := by
      rintro _ ⟨g, ⟨hg_mem, hgD⟩, rfl⟩
      rw [mem_detShellGL] at hgD
      obtain ⟨g₀, ⟨⟨u, a₀, k⟩, ⟨⟨hu, huM⟩, ⟨d₀, hd₀, ha₀_eq⟩, hk⟩, rfl⟩, hπeq⟩ := hg_mem
      obtain ⟨c, hzg⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hπeq
      have hg_eq : (g : Matrix (Fin n) (Fin n) 𝕜) =
          (c : 𝕜) • ((u : Matrix (Fin n) (Fin n) 𝕜) *
            Matrix.diagonal (fun i ↦ (d₀ i : 𝕜)) *
            (k : Matrix (Fin n) (Fin n) 𝕜)) := by
        have h1 := congrArg Units.val hzg.symm
        rw [Units.val_mul, Units.val_mul, Units.val_mul, ha₀_eq] at h1
        ext i j
        have h2 := congrFun (congrFun h1 i) j
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm] using h2
      have hc_pos : 0 < ‖(c : 𝕜)‖ := norm_pos_iff.mpr c.ne_zero
      have hdet_u : ‖(u : Matrix (Fin n) (Fin n) 𝕜).det‖ = 1 := by
        have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
        rw [hu'.det_eq_one, norm_one]
      have hdet_k : ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ = 1 := by
        have hkU := TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
        have hkk : (k : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (k : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hkU
        have h1 : star (k : Matrix (Fin n) (Fin n) 𝕜).det *
            (k : Matrix (Fin n) (Fin n) 𝕜).det = 1 := by
          rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hkk, Matrix.det_one]
        have h2 : ‖(k : Matrix (Fin n) (Fin n) 𝕜).det‖ ^ 2 = 1 := by
          have := congrArg (‖·‖) h1
          simp only [norm_mul, norm_star, norm_one, ← sq] at this
          exact this
        nlinarith [norm_nonneg (k : Matrix (Fin n) (Fin n) 𝕜).det]
      have hd₀_pos : ∀ i, 0 < d₀ i := fun i ↦
        lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (m i)) (hd₀ i).1
      have hdet_d₀ :
          ‖(Matrix.diagonal (fun i ↦ (d₀ i : 𝕜))).det‖ = ∏ i : Fin n, d₀ i := by
        rw [Matrix.det_diagonal, norm_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [RCLike.norm_ofReal, abs_of_pos (hd₀_pos i)]
      have hdet_g : ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ =
          ‖(c : 𝕜)‖ ^ n * ∏ i : Fin n, d₀ i := by
        rw [hg_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
          norm_mul, norm_mul, norm_mul, norm_pow, hdet_u, hdet_k, hdet_d₀, one_mul, mul_one]
      have hprod_d₀_ge : (2 : ℝ) ^ (-(n : ℤ)) ≤ ∏ i : Fin n, d₀ i := by
        calc (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (∑ i : Fin n, m i) :=
              zpow_le_zpow_right₀ (by norm_num) hm_lo
          _ = ∏ i : Fin n, (2 : ℝ) ^ (m i) := (prod_two_zpow Finset.univ m).symm
          _ ≤ ∏ i : Fin n, d₀ i := by
              gcongr with i _
              exact (hd₀ i).1
      have hc_le4 : ‖(c : 𝕜)‖ ≤ 4 := by
        have hpow : ‖(c : 𝕜)‖ ^ n ≤ (4 : ℝ) ^ n := by
          have h1 : ‖(c : 𝕜)‖ ^ n * (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ n := by
            calc ‖(c : 𝕜)‖ ^ n * (2 : ℝ) ^ (-(n : ℤ))
                ≤ ‖(c : 𝕜)‖ ^ n * ∏ i : Fin n, d₀ i :=
                  mul_le_mul_of_nonneg_left hprod_d₀_ge (by positivity)
              _ = ‖(g : Matrix (Fin n) (Fin n) 𝕜).det‖ := hdet_g.symm
              _ ≤ (2 : ℝ) ^ n := hgD.2.le
          have h2 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          have h3 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
            rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
          calc ‖(c : 𝕜)‖ ^ n
              = ‖(c : 𝕜)‖ ^ n * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := by
                rw [mul_assoc, h3, mul_one]
            _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (4 : ℝ) ^ n := h2.symm
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4) (by omega : n ≠ 0)
        linarith
      set ω : 𝕜 := ((‖(c : 𝕜)‖⁻¹ : ℝ) : 𝕜) * (c : 𝕜)
      have hω_norm : ‖ω‖ = 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos),
          inv_mul_cancel₀ hc_pos.ne']
      have hω_star : star ω * ω = 1 := by
        have h2 : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : 𝕜) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        rw [h2, hω_norm, one_pow, RCLike.ofReal_one]
      have hω_ne : ω ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm
      let sω : GL (Fin n) 𝕜 := Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 ω hω_ne)
      have hsω_unitary : sω ∈ unitarySubgroup (GL (Fin n) 𝕜) := by
        rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
        change (Matrix.diagonal (fun _ : Fin n ↦ ω))ᴴ * Matrix.diagonal (fun _ : Fin n ↦ ω) = 1
        ext i j
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, -RCLike.star_def,
          hω_star]
      let k' : GL (Fin n) 𝕜 := sω * k
      have hk' : k' ∈ unitarySubgroup (GL (Fin n) 𝕜) := mul_mem hsω_unitary hk
      let d' : Fin n → ℝ := fun i ↦ ‖(c : 𝕜)‖ * d₀ i
      have hd'_pos : ∀ i, 0 < d' i := fun i ↦ mul_pos hc_pos (hd₀_pos i)
      have hd'_le : ∀ i, d' i ≤ a i := fun i ↦ by
        dsimp only [d', a]
        have h1 : d₀ i ≤ 2 * (2 : ℝ) ^ (m i) := by
          have := (hd₀ i).2
          rwa [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at this
        have h2 := mul_le_mul hc_le4 h1 (hd₀_pos i).le (by norm_num)
        linarith
      have hg_eq' : (g : Matrix (Fin n) (Fin n) 𝕜) =
          (u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun i ↦ (d' i : 𝕜)) *
            (k' : Matrix (Fin n) (Fin n) 𝕜) := by
        rw [hg_eq]
        have hd'_mat : Matrix.diagonal (fun i ↦ (d' i : 𝕜)) =
            (‖(c : 𝕜)‖ : 𝕜) • Matrix.diagonal (fun i ↦ (d₀ i : 𝕜)) := by
          ext i j
          simp [Matrix.diagonal_apply, d', RCLike.ofReal_mul]
        have hω_mat : (sω : Matrix (Fin n) (Fin n) 𝕜) = ω • 1 := by
          ext i j
          simp [sω, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply, Matrix.one_apply]
        have hsmul_d : (‖(c : 𝕜)‖ : 𝕜) * ω = (c : 𝕜) := by
          simp only [ω, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
            RCLike.ofReal_one, one_mul]
        change (c : 𝕜) • _ = _ * _ * ((sω * k : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)
        rw [Units.val_mul, hd'_mat, hω_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm ω, hsmul_d]
      have hrev_g : revPi (Matrix.of.symm (g : Matrix (Fin n) (Fin n) 𝕜)) =
          fun i : Fin n ↦
            ((u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d' j : 𝕜)) *
              (k' : Matrix (Fin n) (Fin n) 𝕜)) (Fin.rev i) := by
        funext i
        rw [hrev_apply, hg_eq']
        rfl
      change revPi (Matrix.of.symm (g : Matrix (Fin n) (Fin n) 𝕜)) ∈
        gsBox 𝕜 n M n (fun i ↦ a (Fin.rev i))
      rw [hrev_g]
      exact rev_rows_mem_gsBox hu huM hk' hd'_pos hd'_le
    have hvol := pi_vecAddHaar_gsBox_le (𝕜 := 𝕜) (n := n) M hM hd_vec n le_rfl
      (fun i ↦ a (Fin.rev i)) (fun i ↦ ha_pos (Fin.rev i))
    have hpre_vol : matAddHaar 𝕜 n T =
        (Measure.pi fun _ : Fin n ↦ vecAddHaar 𝕜 n)
          (gsBox 𝕜 n M n (fun i ↦ a (Fin.rev i))) := by
      rw [matAddHaar_apply 𝕜 n hT_meas]
      have hpreT : Matrix.of ⁻¹' T = T_pi := rfl
      rw [hpreT]
      exact hrev_mp.measure_preimage (measurableSet_gsBox n M n _).nullMeasurableSet
    refine (pglExplicitHaar_le_matAddHaar hmeas_shell hsub).trans
      (hpre_vol.le.trans (hvol.trans (le_of_eq ?_)))
    have hreidx :
        ∏ j : Fin n, ENNReal.ofReal ((a (Fin.rev j)) ^ (d * (n + n - 1 - 2 * j.1))) =
        ∏ k : Fin n, ENNReal.ofReal ((a k) ^ (d * (2 * k.1 + 1))) := by
      refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
        (Equiv.prod_comp eRev (fun k ↦ ENNReal.ofReal ((a k) ^ (d * (2 * k.1 + 1)))))
      simp only [eRev, Equiv.coe_fn_mk, Fin.val_rev]
      congr 3
      have hj : j.1 < n := j.2
      omega
    have hsum_odds : ∀ r : ℕ, ∑ k : Fin r, (2 * k.1 + 1) = r * r := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihr]
        ring
    have hprod_eval :
        ∏ k : Fin n, ENNReal.ofReal ((a k) ^ (d * (2 * k.1 + 1))) =
        ENNReal.ofReal ((8 : ℝ) ^ (d * (n * n))) *
          ENNReal.ofReal
            ((2 : ℝ) ^ ((d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m k)) := by
      have hfactor : ∀ k : Fin n,
          ENNReal.ofReal ((a k) ^ (d * (2 * k.1 + 1))) =
            ENNReal.ofReal ((8 : ℝ) ^ (d * (2 * k.1 + 1))) *
              ENNReal.ofReal
                ((2 : ℝ) ^ ((d : ℤ) * ((2 * (k.1 : ℤ) + 1) * m k))) := fun k ↦ by
        dsimp only [a]
        rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← zpow_natCast ((2 : ℝ) ^ (m k)), ← zpow_mul]
        congr 1
        push_cast
        ring
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      · rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by positivity),
          Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_odds n]
      · rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by positivity),
          prod_two_zpow, ← Finset.mul_sum]
    rw [hreidx, hprod_eval]
    dsimp only [C_base, B₁, d]
    ring
  let Φ : ValidM → (Finset.Icc (-(n : ℤ)) 0) × (Fin (n - 1) → ℕ) := fun m ↦
    (⟨∑ k : Fin n, m.1 k, Finset.mem_Icc.mpr ⟨m.2.1, m.2.2.1⟩⟩,
      fun j ↦ (m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩ - M₀).toNat)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
    have hsum_eq : ∑ k : Fin n, m₁ k = ∑ k : Fin n, m₂ k := congrArg (fun p ↦ p.1.1) hEq
    have hdiff_eq : ∀ (j : ℕ) (hj : j + 1 < n),
        m₁ ⟨j, Nat.lt_of_succ_lt hj⟩ - m₁ ⟨j + 1, hj⟩ =
          m₂ ⟨j, Nat.lt_of_succ_lt hj⟩ - m₂ ⟨j + 1, hj⟩ := fun j hj ↦ by
      have htoNat := congrFun (congrArg Prod.snd hEq) ⟨j, by omega⟩
      have hcast := congrArg (Nat.cast (R := ℤ)) htoNat
      dsimp only [Φ] at hcast
      rw [Int.ofNat_toNat, Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr (hm₁.2.2 j hj)),
        max_eq_left (sub_nonneg.mpr (hm₂.2.2 j hj))] at hcast
      linarith
    have hshift :
        ∀ k : Fin n, m₁ k - m₂ k = m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩ := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => rfl
      | succ k ihk => linarith [hdiff_eq k hk, ihk (Nat.lt_of_succ_lt hk)]
    have hzero : m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩ = 0 := by
      have hsum_diff : ∑ k : Fin n, (m₁ k - m₂ k) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hconst : ∑ k : Fin n, (m₁ k - m₂ k) =
          (n : ℤ) * (m₁ ⟨0, by omega⟩ - m₂ ⟨0, by omega⟩) := by
        simp_rw [hshift]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst] at hsum_diff
      exact (mul_eq_zero.mp hsum_diff).resolve_left (Int.natCast_ne_zero.mpr (by omega))
    exact Subtype.ext (funext fun k ↦ by linarith [hshift k])
  set W : ℤ := ∑ j : Fin (n - 1), (j.1 + 1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ)
  set C_exp : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ) * M₀ * W))
  have hterm_le : ∀ m : ValidM,
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k)) ≤
        C_exp * ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) := fun m ↦ by
    have hsum_le : (n : ℤ) * (∑ k : Fin n, m.1 k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) m.2.2.1
    have hdiff_decomp : ∀ j : Fin (n - 1),
        m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩ =
          M₀ + (((Φ m).2 j : ℕ) : ℤ) := fun j ↦ by
      dsimp only [Φ]
      rw [Int.ofNat_toNat, max_eq_left (sub_nonneg.mpr (m.2.2.2 j.1 (by omega)))]
      ring
    have hexp_le : ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k ≤
        -(M₀ * W) - ∑ j : Fin (n - 1), (((Φ m).2 j : ℕ) : ℤ) := by
      rw [abel_sum_siegel_exponent m.1]
      have hge : M₀ * W + ∑ j : Fin (n - 1), (((Φ m).2 j : ℕ) : ℤ) ≤
          ∑ j : Fin (n - 1), (j.1 + 1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ) *
            (m.1 ⟨j.1, by omega⟩ - m.1 ⟨j.1 + 1, by omega⟩) := by
        have hW : M₀ * W = ∑ j : Fin (n - 1),
            (j.1 + 1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ) * M₀ := by
          dsimp only [W]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hW, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hdiff_decomp j, mul_add]
        gcongr
        have hj : j.1 < n - 1 := j.2
        have hcoeff : (1 : ℤ) ≤ (j.1 + 1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ) := by
          nlinarith [show (1 : ℤ) ≤ j.1 + 1 by omega, show (1 : ℤ) ≤ (n - 1 - j.1 : ℕ) by omega]
        nlinarith [Int.natCast_nonneg ((Φ m).2 j)]
      linarith
    have hd_exp_le : (d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k ≤
        -(d : ℤ) * M₀ * W - ∑ j : Fin (n - 1), (((Φ m).2 j : ℕ) : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le (Int.natCast_nonneg d)
      have hnn : (0 : ℤ) ≤ ∑ j : Fin (n - 1), (((Φ m).2 j : ℕ) : ℤ) :=
        Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
      have hd1 : (1 : ℤ) ≤ (d : ℤ) := Int.ofNat_le.mpr hd_pos_nat
      nlinarith
    have hpow_le : (2 : ℝ) ^ ((d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k) ≤
        (2 : ℝ) ^ (-(d : ℤ) * M₀ * W) * ∏ j : Fin (n - 1), ((2 : ℝ)⁻¹) ^ ((Φ m).2 j) := by
      refine (zpow_le_zpow_right₀ (by norm_num) hd_exp_le).trans_eq ?_
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), ← Finset.sum_neg_distrib, ← prod_two_zpow]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
    refine (ENNReal.ofReal_le_ofReal hpow_le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
  have hgeom_lt_top :
      ∑' p : (Finset.Icc (-(n : ℤ)) 0) × (Fin (n - 1) → ℕ),
        ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ (p.2 j) < ⊤ := by
    rw [tsum_prod']
    simp_rw [tsum_geom_inv_two_pi, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.pow_lt_top (by simp))
  have htsum_le :
      ∑' m : ValidM, ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) ≤
        ∑' p : (Finset.Icc (-(n : ℤ)) 0) × (Fin (n - 1) → ℕ),
          ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ (p.2 j) :=
    tsum_comp_le_tsum_of_injective hΦ_inj
      (fun p : (Finset.Icc (-(n : ℤ)) 0) × (Fin (n - 1) → ℕ) ↦
        ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ (p.2 j))
  calc pglExplicitHaar 𝕜 n (siegelSetPGL 𝕜 n c₀ M)
      ≤ pglExplicitHaar 𝕜 n (⋃ m : ValidM, π '' C_shell m.1) := measure_mono hcover
    _ ≤ ∑' m : ValidM, pglExplicitHaar 𝕜 n (π '' C_shell m.1) := measure_iUnion_le _
    _ ≤ ∑' m : ValidM,
          C_base * ENNReal.ofReal
            ((2 : ℝ) ^ ((d : ℤ) * ∑ k : Fin n, (2 * (k.1 : ℤ) + 1) * m.1 k)) :=
        tsum_le_tsum hshell_bound
    _ ≤ ∑' m : ValidM,
          C_base * (C_exp * ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j)) :=
        tsum_le_tsum fun m ↦ by gcongr; exact hterm_le m
    _ = C_base * C_exp *
          ∑' m : ValidM, ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ ((Φ m).2 j) := by
        simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ C_base * C_exp *
          ∑' p : (Finset.Icc (-(n : ℤ)) 0) × (Fin (n - 1) → ℕ),
            ∏ j : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹) ^ (p.2 j) := by gcongr
    _ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_base_lt_top ENNReal.ofReal_lt_top) hgeom_lt_top

/-- Any Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{R})$ ($n \ge 1$) assigns finite measure
to every archimedean Siegel set `siegelSetPGL ℝ n c₀ M` with $c_0 > 0$ and $M \ge 0$. -/
theorem measure_siegelSetPGL_lt_top_real {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)]
    (μ : Measure PGL(n, ℝ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (siegelSetPGL ℝ n c₀ M) < ⊤ := by
  let _ : MeasurableSpace (GL (Fin n) ℝ) := borel _
  have _ : BorelSpace (GL (Fin n) ℝ) := ⟨rfl⟩
  have hhaar : (pglExplicitHaar ℝ n).IsHaarMeasure := pglExplicitHaar_isHaarMeasure_real hn
  have hsmul : μ = Measure.haarScalarFactor μ (pglExplicitHaar ℝ n) • pglExplicitHaar ℝ n :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ (pglExplicitHaar ℝ n)
  rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hd_vec : ∀ f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ ℝ := fun f ↦ by
    simp [Real.norm_eq_abs]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (pglExplicitHaar_siegelSetPGL_lt_top hn hd_vec hc₀ hM)

/-- Any Borel left Haar measure on $\mathrm{PGL}_n(\mathbb{C})$ ($n \ge 1$) assigns finite measure
to every archimedean Siegel set `siegelSetPGL ℂ n c₀ M` with $c_0 > 0$ and $M \ge 0$. -/
theorem measure_siegelSetPGL_lt_top_complex {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace PGL(n, ℂ)] [BorelSpace PGL(n, ℂ)]
    (μ : Measure PGL(n, ℂ)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (siegelSetPGL ℂ n c₀ M) < ⊤ := by
  let _ : MeasurableSpace (GL (Fin n) ℂ) := borel _
  have _ : BorelSpace (GL (Fin n) ℂ) := ⟨rfl⟩
  have hhaar : (pglExplicitHaar ℂ n).IsHaarMeasure := pglExplicitHaar_isHaarMeasure_complex hn
  have hsmul : μ = Measure.haarScalarFactor μ (pglExplicitHaar ℂ n) • pglExplicitHaar ℂ n :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ (pglExplicitHaar ℂ n)
  rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hd_vec : ∀ f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ ℂ := fun f ↦ by
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq,
      Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (pglExplicitHaar_siegelSetPGL_lt_top hn hd_vec hc₀ hM)

private lemma isHaarMeasure_map_pglHomeomorph {n : ℕ} {R S : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalSemiring S] [T2Space S]
    [MeasurableSpace PGL(n, R)] [BorelSpace PGL(n, R)]
    [MeasurableSpace PGL(n, S)] [BorelSpace PGL(n, S)]
    (e : R ≃+* S) (he : Continuous e) (hes : Continuous e.symm)
    (μ : Measure PGL(n, R)) [μ.IsHaarMeasure] :
    (μ.map (pglHomeomorphOfRingEquiv (n := Fin n) e he hes)).IsHaarMeasure := by
  let hHomeo := pglHomeomorphOfRingEquiv (n := Fin n) e he hes
  exact
    { toIsMulLeftInvariant := ⟨fun g ↦ by
        ext s hs
        have hmulS : Measurable (fun x : PGL(n, S) ↦ g * x) :=
          (continuous_const.mul continuous_id).measurable
        have hmulR : Measurable (fun x : PGL(n, R) ↦ hHomeo.symm g * x) :=
          (continuous_const.mul continuous_id).measurable
        rw [Measure.map_apply hmulS hs,
          Measure.map_apply hHomeo.continuous.measurable (hs.preimage hmulS),
          Measure.map_apply hHomeo.continuous.measurable hs]
        have hpre : hHomeo ⁻¹' ((g * ·) ⁻¹' s) =
            (hHomeo.symm g * ·) ⁻¹' (hHomeo ⁻¹' s) := by
          ext x
          simp only [Set.mem_preimage]
          have hmul : hHomeo (hHomeo.symm g * x) = g * hHomeo x := by
            rw [pglHomeomorphOfRingEquiv_apply e he hes, map_mul,
              ← pglHomeomorphOfRingEquiv_apply e he hes,
              ← pglHomeomorphOfRingEquiv_apply e he hes, hHomeo.apply_symm_apply]
          rw [hmul]
        rw [hpre, ← Measure.map_apply hmulR (hs.preimage hHomeo.continuous.measurable),
          map_mul_left_eq_self μ (hHomeo.symm g)]⟩
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.map_apply hHomeo.continuous.measurable hK.isClosed.measurableSet]
        exact (hHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩
      toIsOpenPosMeasure := ⟨fun U hU hUne ↦ by
        rw [Measure.map_apply hHomeo.continuous.measurable hU.measurableSet]
        exact (hU.preimage hHomeo.continuous).measure_ne_zero μ
          (hUne.preimage hHomeo.surjective)⟩ }

/-- Any Borel left Haar measure on $\mathrm{PGL}_n(F_w)$ at an infinite place $w$ of a field $F$
($n \ge 1$) assigns finite measure to every archimedean Siegel set
`siegelSetPGLInfinitePlace w n c₀ M` with $c_0 > 0$ and $M \ge 0$. -/
theorem measure_siegelSetPGLInfinitePlace_lt_top {F : Type*} [Field F]
    (w : InfinitePlace F) {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace PGL(n, w.Completion)] [BorelSpace PGL(n, w.Completion)]
    (μ : Measure PGL(n, w.Completion)) [μ.IsHaarMeasure]
    {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (siegelSetPGLInfinitePlace w n c₀ M) < ⊤ := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [siegelSetPGLInfinitePlace_of_isReal hw]
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let he_iso := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let hHomeo := pglHomeomorphOfRingEquiv (n := Fin n) e he_iso.continuous he_iso.symm.continuous
    let _ : MeasurableSpace PGL(n, ℝ) := borel _
    have _ : BorelSpace PGL(n, ℝ) := ⟨rfl⟩
    have _ : (μ.map hHomeo).IsHaarMeasure :=
      isHaarMeasure_map_pglHomeomorph e he_iso.continuous he_iso.symm.continuous μ
    exact (Measure.le_map_apply hHomeo.continuous.measurable.aemeasurable
      (siegelSetPGL ℝ n c₀ M)).trans_lt
      (measure_siegelSetPGL_lt_top_real hn (μ.map hHomeo) hc₀ hM)
  · rw [siegelSetPGLInfinitePlace_of_isComplex hw]
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let he_iso := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    let hHomeo := pglHomeomorphOfRingEquiv (n := Fin n) e he_iso.continuous he_iso.symm.continuous
    let _ : MeasurableSpace PGL(n, ℂ) := borel _
    have _ : BorelSpace PGL(n, ℂ) := ⟨rfl⟩
    have _ : (μ.map hHomeo).IsHaarMeasure :=
      isHaarMeasure_map_pglHomeomorph e he_iso.continuous he_iso.symm.continuous μ
    exact (Measure.le_map_apply hHomeo.continuous.measurable.aemeasurable
      (siegelSetPGL ℂ n c₀ M)).trans_lt
      (measure_siegelSetPGL_lt_top_complex hn (μ.map hHomeo) hc₀ hM)

end SiegelFiniteVolume

end

end Dynamics
