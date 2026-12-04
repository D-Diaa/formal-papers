module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.HkzSiegel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fubini--Polar Integrability on Siegel Tuple Sets

This module establishes the Gram--Schmidt determinant identity and iterated Fubini--polar
integrability of inverse Gram--Schmidt prefix products on the Siegel tuple domain in
$(\mathbb{R}^d)^d$ under standard Lean axioms:

1. **Gram--Schmidt determinant identity**:
   `PaperLib.Dynamics.prod_norm_gramSchmidt_matrixCols_eq_abs_det`
   proves $\prod_{j=0}^{d-1} \|b_j^*(A)\| = |\det A|$ for every invertible matrix
   $A \in M_d(\mathbb{R})$, yielding $\prod_{j=0}^{d-1} \|b_j^*(g)\| = 1$ for
   $g \in \mathrm{SL}(d, \mathbb{R})$.
2. **Polar ball power integral and slice estimate**:
   combines `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi` with an orthonormal
   coordinate splitting to bound the column-$t$ slice integral of
   $(\prod_{j=0}^t \|b_j^*\|)^{-\alpha}$ by a constant multiple of
   $(\prod_{j=0}^{t-1} \|b_j^*\|)^{-\alpha (d - t - 1) / (d - t)}$.
3. **Iterated Fubini integrability on Siegel tuples**:
   integrates backwards via `Measure.volume_preserving_piFinSuccAbove` from $t = r + 1$ to $0$
   and forwards via bounded slice volume from $k = r + 1$ to $d$, proving
   `PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_slSiegelTupleSet_lt_top` for every $r :
   \mathrm{Fin}\,d$
   with $r + 1 < d$.

## Main declarations

- `PaperLib.Dynamics.slSiegelTupleSet`, `PaperLib.Dynamics.measurable_gramSchmidt_sl`,
  `PaperLib.Dynamics.measurableSet_slSiegelTupleSet`, `PaperLib.Dynamics.gramSchmidt_smul_fun`.
- `PaperLib.Dynamics.prod_norm_gramSchmidt_matrixCols_eq_abs_det`,
  `PaperLib.Dynamics.prod_norm_gramSchmidt_sl_eq_one`,
  `PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_slSiegelTupleSet_lt_top`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

/-- The $m$-column Siegel tuple region in $(\mathbb{R}^d)^m$ defined by nonzero Gram--Schmidt
vectors, unit shear coordinates, and Minkowski norm-product bounds. -/
@[expose] def slSiegelTupleSet (n m : ℕ) : Set (Fin m → EuclideanSpace ℝ (Fin n)) :=
  {x |
    (∀ k : Fin m, gramSchmidt ℝ x k ≠ 0) ∧
    (∀ j k : Fin m, j < k →
      |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
    (∀ k : Fin m,
      ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val)}

/-- Definitional unfolding of `PaperLib.Dynamics.slSiegelTupleSet`. -/
theorem slSiegelTupleSet_def (n m : ℕ) :
    slSiegelTupleSet n m =
      {x |
        (∀ k : Fin m, gramSchmidt ℝ x k ≠ 0) ∧
        (∀ j k : Fin m, j < k →
          |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
        (∀ k : Fin m,
          ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
            ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val)} := rfl

end PaperLib.Dynamics

end

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

section FubiniPolarIntegrability

/-- Column linear independence for any matrix with nonzero determinant. -/
theorem matrixCols_linearIndependent_of_det_ne_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    LinearIndependent ℝ (matrixCols A) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, matrixCols_apply_ofLp] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hA hmul) i

/-- Positive scalar homogeneity of Gram--Schmidt orthogonalization. -/
theorem gramSchmidt_smul_fun {m n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    gramSchmidt ℝ (fun j ↦ t • x j) k = t • gramSchmidt ℝ x k := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ih j (Finset.mem_Iio.mp hj), Submodule.starProjection_singleton,
    Submodule.starProjection_singleton]
  simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  congr 1; rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne'), mul_comm]

/-- For any invertible matrix $A \in M_d(\mathbb{R})$, the product of its Gram--Schmidt column
norms equals $|\det A|$. -/
theorem prod_norm_gramSchmidt_matrixCols_eq_abs_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) :
    ∏ j : Fin d, ‖gramSchmidt ℝ (matrixCols A) j‖ = |A.det| := by
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ gramSchmidt ℝ (matrixCols A) j
  have hli : LinearIndependent ℝ (matrixCols A) :=
    matrixCols_linearIndependent_of_det_ne_zero A hA
  have hw_pos : ∀ j : Fin d, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ ‖w j‖⁻¹ • w j
  have hu_orth : Orthonormal ℝ ((Set.univ : Set (Fin d)).domRestrict u) := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [Set.domRestrict_apply, u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      field_simp [(hw_pos i.1).ne']
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        gramSchmidt_orthogonal ℝ (matrixCols A) hne, mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin d)) (by simp) hu_orth
  have hb_eq : ∀ j : Fin d, b j = u j := fun j ↦ hb j (Set.mem_univ j)
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
  have hQ_orth : Q * Qᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at hinner
    simpa [RCLike.inner_apply, mul_comm] using hinner
  have hQ_abs_det : |Q.det| = 1 := by
    have hsq : Q.det ^ 2 = 1 := calc Q.det ^ 2 = Q.det * Q.det := sq _
      _ = Q.det * Qᵀ.det := by rw [Matrix.det_transpose]
      _ = (Q * Qᵀ).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hQ_orth, Matrix.det_one]
    nlinarith [sq_abs Q.det, abs_nonneg Q.det]
  have hQA_entry : ∀ i j : Fin d, (Q * A) i j = ⟪b i, matrixCols A j⟫_ℝ := fun i j ↦ by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Q, matrixCols_apply_ofLp, RCLike.inner_apply, mul_comm]
  have hQA_ut : (Q * A).BlockTriangular id := fun i j hij ↦ by
    rw [hQA_entry i j, hb_eq i]
    dsimp only [u]
    rw [inner_smul_left, RCLike.conj_to_real]
    have htr : ⟪gramSchmidt ℝ (matrixCols A) i, matrixCols A j⟫_ℝ = 0 :=
      gramSchmidt_inv_triangular ℝ (matrixCols A) hij
    change ‖w i‖⁻¹ * ⟪gramSchmidt ℝ (matrixCols A) i, matrixCols A j⟫_ℝ = 0
    rw [htr, mul_zero]
  have hQA_diag : ∀ i : Fin d, (Q * A) i i = ‖w i‖ := fun i ↦ by
    rw [hQA_entry i i, hb_eq i]
    dsimp only [u]
    rw [inner_smul_left, RCLike.conj_to_real]
    have hself : ⟪w i, matrixCols A i⟫_ℝ = ‖w i‖ ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℝ (matrixCols A) i]
      rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
      have h0 : ∑ j ∈ Finset.Iio i, ⟪w i,
          (⟪w j, matrixCols A i⟫_ℝ / ‖w j‖ ^ 2) • w j⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [inner_smul_right,
            gramSchmidt_orthogonal ℝ (matrixCols A) (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
      have hres := congrArg (‖w i‖ ^ 2 + ·) h0
      rwa [add_zero] at hres
    rw [hself]; field_simp [(hw_pos i).ne']
  have hQA_det : (Q * A).det = ∏ i : Fin d, ‖w i‖ := by
    rw [Matrix.det_of_isUpperTriangular hQA_ut]
    exact Finset.prod_congr rfl fun i _ ↦ hQA_diag i
  have hprod_nn : 0 ≤ ∏ i : Fin d, ‖w i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc ∏ j : Fin d, ‖w j‖ = |(Q * A).det| := by rw [hQA_det, abs_of_nonneg hprod_nn]
    _ = |Q.det| * |A.det| := by rw [Matrix.det_mul, abs_mul]
    _ = |A.det| := by rw [hQ_abs_det, one_mul]

/-- For every $g \in \mathrm{SL}(d, \mathbb{R})$, the product of its Gram--Schmidt column norms
is $1$. -/
theorem prod_norm_gramSchmidt_sl_eq_one {d : ℕ} (g : SL(d, ℝ)) :
    ∏ j : Fin d, ‖gramSchmidt ℝ (matrixCols g.1) j‖ = 1 := by
  have h := prod_norm_gramSchmidt_matrixCols_eq_abs_det g.1 (by simp [g.2])
  simpa [g.2] using h

private lemma siegelBound_pos' {n k : ℕ} (hk : k < n) : 0 < siegelBound n k := by
  rw [siegelBound_def]
  exact mul_pos two_pos (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk))) _)

/-- Measurability of the $k$-th Gram--Schmidt vector as a function on $(\mathbb{R}^n)^m$. -/
theorem measurable_gramSchmidt_sl {m n : ℕ} (k : Fin m) :
    Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ gramSchmidt ℝ x k) := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ gramSchmidt ℝ x k) =
      fun x ↦ x k - ∑ j ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
    funext x; rw [gramSchmidt_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.starProjection_singleton]; rfl
  rw [heq]
  refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun j hj ↦ ?_)
  have hmj := ih j (Finset.mem_Iio.mp hj)
  have hinner : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ⟪gramSchmidt ℝ x j, x k⟫_ℝ) :=
    continuous_inner.measurable.comp (hmj.prodMk (measurable_pi_apply k))
  exact (hinner.div (hmj.norm.pow_const 2)).smul hmj

/-- Measurability of `PaperLib.Dynamics.slSiegelTupleSet n m`. -/
theorem measurableSet_slSiegelTupleSet (n m : ℕ) :
    MeasurableSet (slSiegelTupleSet n m) := by
  rw [slSiegelTupleSet_def]
  have h1 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ k : Fin m, gramSchmidt ℝ x k ≠ 0} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).preimage
        (measurable_gramSchmidt_sl k) |>.compl
  have h2 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ j k : Fin m, j < k →
        |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ ?_
    have hinner : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
        ⟪gramSchmidt ℝ x j, x k⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((measurable_gramSchmidt_sl j).prodMk (measurable_pi_apply k))
    exact measurableSet_lt
      (continuous_abs.measurable.comp
        (hinner.div ((measurable_gramSchmidt_sl j).norm.pow_const 2))) measurable_const
  have h3 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ k : Fin m,
        ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt
      (((measurable_gramSchmidt_sl k).norm.pow_const (n - k.val)).mul
        (Finset.measurable_prod _ fun j _ ↦ (measurable_gramSchmidt_sl j).norm)) measurable_const
  exact h1.inter (h2.inter h3)

private lemma Iio_castSucc_eq {m : ℕ} (j : Fin m) :
    Finset.Iio j.castSucc = (Finset.Iio j).image Fin.castSucc := by
  ext i; simp only [Finset.mem_Iio, Finset.mem_image]
  constructor
  · intro hi; have hilt : i.val < j.val := by simpa [Fin.lt_def] using hi
    exact ⟨⟨i.val, lt_trans hilt j.isLt⟩, by simpa [Fin.lt_def] using hilt, Fin.ext rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact Fin.castSucc_lt_castSucc_iff.mpr ha

private lemma gramSchmidt_castSucc_snoc {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    gramSchmidt ℝ (Fin.snoc x y) j.castSucc = gramSchmidt ℝ x j := by
  induction j using WellFoundedLT.induction with | ind j ih =>
  rw [gramSchmidt_def, gramSchmidt_def, Fin.snoc_castSucc, Iio_castSucc_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_Iio.mp hi)]

private lemma slSiegel_slice_mem {n m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (hy : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1)) :
    x ∈ slSiegelTupleSet n m ∧
    (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
    ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
        gramSchmidt ℝ x j‖ ^ (n - m) *
      ∏ j : Fin m, ‖gramSchmidt ℝ x j‖ < siegelBound n m := by
  rw [slSiegelTupleSet_def] at hy ⊢
  rcases hy with ⟨hne, hshear, hnorm⟩
  have hx_mem : x ∈ {x | (∀ k : Fin m, gramSchmidt ℝ x k ≠ 0) ∧
      (∀ j k : Fin m, j < k → |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
      (∀ k : Fin m, ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val)} := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · simpa [gramSchmidt_castSucc_snoc] using hne j.castSucc
    · simpa [gramSchmidt_castSucc_snoc, Fin.snoc_castSucc] using
        hshear j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk)
    · have hk := hnorm k.castSucc
      rw [Iio_castSucc_eq, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hk
      simpa [gramSchmidt_castSucc_snoc] using hk
  refine ⟨hx_mem, fun j ↦ ?_, ?_⟩
  · simpa [gramSchmidt_castSucc_snoc, Fin.snoc_last] using
      hshear j.castSucc (Fin.last m) (Fin.castSucc_lt_last j)
  · have hlast := hnorm (Fin.last m)
    have hIio_last : Finset.Iio (Fin.last m) = Finset.univ.image Fin.castSucc := by
      ext i; simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨⟨i.val, by simpa [Fin.lt_def] using hi⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ Fin.castSucc_lt_last j⟩
    have hgs_last : gramSchmidt ℝ (Fin.snoc x y) (Fin.last m) =
        y - ∑ j : Fin m,
          (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
      rw [gramSchmidt_def, Fin.snoc_last, hIio_last,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [gramSchmidt_castSucc_snoc, Submodule.starProjection_singleton]; rfl
    rw [hgs_last, hIio_last,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hlast
    simpa [gramSchmidt_castSucc_snoc] using hlast

private lemma polar_ball_rpow_lintegral_eq {N : ℕ} (hN : 2 ≤ N)
    {P R α : ℝ} (hP : 0 < P) (hR : 0 < R) (hα1 : α ≤ 1) :
    ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ENNReal.ofReal ((P * ‖u‖) ^ (-α)) ∂volume =
      ENNReal.ofReal
        (((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ /
          ((N : ℝ) - α)) * P ^ (-α) * R ^ ((N : ℝ) - α)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have _ : Nontrivial E := by
    refine ⟨⟨WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : E ↦ v.ofLp ⟨0, by omega⟩) h
    simp at h0
  let q : ℝ := (N - 1 : ℕ) - α
  have hN1 : (1 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq1_eq : q + 1 = (N : ℝ) - α := by
    dsimp only [q]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hq1_pos : 0 < q + 1 := by linarith
  let f : E → ℝ≥0∞ := (Metric.ball (0 : E) R).indicator fun u ↦ ENNReal.ofReal ((P * ‖u‖) ^ (-α))
  have hf_meas : Measurable f :=
    (((measurable_const.mul measurable_norm).pow_const _).ennreal_ofReal).indicator
      measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_meas]
  have hcont_q : Continuous fun ρ : ℝ ↦ ρ ^ q :=
    continuous_id.rpow_const fun _ ↦ Or.inr hq_nn
  have hray : ∀ θ : Metric.sphere (0 : E) 1,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) * f (ρ • (θ : E)) =
        ENNReal.ofReal (P ^ (-α) * (R ^ ((N : ℝ) - α) / ((N : ℝ) - α))) := fun θ ↦ by
    have hθ_norm : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
    have hIoi_eq : ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) * f (ρ • (θ : E)) =
        ENNReal.ofReal (P ^ (-α)) * ∫⁻ ρ in Ioo 0 R, ENNReal.ofReal (ρ ^ q) := by
      have hind : ∀ ρ ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) * f (ρ • (θ : E)) =
            (Ioo 0 R).indicator (fun ρ ↦ ENNReal.ofReal (P ^ (-α)) * ENNReal.ofReal (ρ ^ q)) ρ := by
        intro ρ (hρ : 0 < ρ)
        have hmem : ρ • (θ : E) ∈ Metric.ball (0 : E) R ↔ ρ < R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, hθ_norm, mul_one,
            Real.norm_of_nonneg hρ.le]
        by_cases hρR : ρ < R
        · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hρ, hρR⟩)]
          dsimp only [f]
          rw [Set.indicator_of_mem (hmem.mpr hρR), finrank_euclideanSpace_fin,
            ← ENNReal.ofReal_mul (pow_nonneg hρ.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hP.le _)]
          congr 1
          rw [norm_smul, hθ_norm, mul_one, Real.norm_of_nonneg hρ.le,
            Real.mul_rpow hP.le hρ.le, mul_left_comm, ← Real.rpow_natCast ρ (N - 1),
            ← Real.rpow_add hρ, ← sub_eq_add_neg]
        · rw [Set.indicator_of_notMem fun (h : ρ ∈ Ioo 0 R) ↦ hρR h.2]
          dsimp only [f]; rw [Set.indicator_of_notMem (mt hmem.mp hρR), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hind,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
        lintegral_const_mul _ hcont_q.measurable.ennreal_ofReal]
    rw [hIoi_eq]
    have hint_Ioc : IntegrableOn (fun ρ : ℝ ↦ ρ ^ q) (Ioc 0 R) :=
      hcont_q.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hl_Ioo : ∫⁻ ρ in Ioo 0 R, ENNReal.ofReal (ρ ^ q) =
        ENNReal.ofReal (∫ ρ in (0 : ℝ)..R, ρ ^ q) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ ↦ Real.rpow_nonneg hρ.1.le q),
        intervalIntegral.integral_of_le hR.le]
    have hint_val : ∫ ρ in (0 : ℝ)..R, ρ ^ q = R ^ ((N : ℝ) - α) / ((N : ℝ) - α) := by
      rw [_root_.integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow hq1_pos.ne', sub_zero, hq1_eq]
    rw [hl_Ioo, hint_val, ← ENNReal.ofReal_mul (Real.rpow_nonneg hP.le _)]
  simp_rw [hray]
  have hr_nn : 0 ≤ P ^ (-α) * (R ^ ((N : ℝ) - α) / ((N : ℝ) - α)) :=
    mul_nonneg (Real.rpow_nonneg hP.le _) (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith))
  rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top (volume : Measure E).toSphere _),
    ← ENNReal.ofReal_mul hr_nn]
  congr 1; change P ^ (-α) * (R ^ ((N : ℝ) - α) / ((N : ℝ) - α)) *
      (volume : Measure E).toSphere.real Set.univ = _
  ring

private lemma volume_fiber_rad_le {n m : ℕ} (hm : m < n)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hx_ne : ∀ j : Fin m, gramSchmidt ℝ x j ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    volume {y : EuclideanSpace ℝ (Fin n) |
      (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
          gramSchmidt ℝ x j‖ < R} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * (∏ j : Fin m, ‖gramSchmidt ℝ x j‖) * R ^ (n - m)) := by
  let w : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ gramSchmidt ℝ x j
  have hw_pos : ∀ j : Fin m, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (hx_ne j)
  let P : ℝ := ∏ j : Fin m, ‖w j‖
  let s : Set (Fin n) := {i : Fin n | i.val < m}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h : i.val < m then ‖w ⟨i.val, h⟩‖⁻¹ • w ⟨i.val, h⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : a.1.val < m := a.2; have hb : b.1.val < m := b.2
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      field_simp [(hw_pos _).ne']
    · have hne : (⟨a.1.val, ha⟩ : Fin m) ≠ ⟨b.1.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
      simp [w, gramSchmidt_orthogonal ℝ x hne, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin n)) (by simp) hv_orth
  have hb_lt : ∀ j : Fin m, b ⟨j.val, lt_trans j.isLt hm⟩ = ‖w j‖⁻¹ • w j := fun j ↦ by
    simpa [v, j.isLt] using hb ⟨j.val, lt_trans j.isLt hm⟩ j.isLt
  let lo : Fin n → ℝ := fun i ↦ if h : i.val < m then -‖w ⟨i.val, h⟩‖ else -R
  let hi : Fin n → ℝ := fun i ↦ if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Ioo (lo i) (hi i)
  let e : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun y ↦ (b.repr y).ofLp
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr
  have hsub : {y : EuclideanSpace ℝ (Fin n) |
      (∀ j : Fin m, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ < R} ⊆ e ⁻¹' box := by
    intro y ⟨hy_shear, hy_norm⟩ i _
    have hcoord : e y i = ⟪b i, y⟫_ℝ := by
      change (b.repr y).ofLp i = ⟪b i, y⟫_ℝ; rw [OrthonormalBasis.repr_apply_apply]
    by_cases him : i.val < m
    · let j : Fin m := ⟨i.val, him⟩
      have hbi : b i = ‖w j‖⁻¹ • w j := by
        have hi_eq : i = ⟨j.val, lt_trans j.isLt hm⟩ := Fin.ext rfl
        rw [hi_eq, hb_lt j]
      have hinner : e y i = ‖w j‖⁻¹ * ⟪w j, y⟫_ℝ := by
        rw [hcoord, hbi, inner_smul_left, RCLike.conj_to_real]
      have habs : |e y i| < ‖w j‖ := by
        have hlt := hy_shear j
        rw [abs_div, abs_of_pos (pow_pos (hw_pos j) 2), div_lt_one (pow_pos (hw_pos j) 2)] at hlt
        rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr (hw_pos j)), inv_mul_lt_iff₀ (hw_pos j)]
        simpa [sq] using hlt
      simpa [lo, hi, him, j] using abs_lt.mp habs
    · let yperp : EuclideanSpace ℝ (Fin n) :=
        y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j
      have hbi_orth : ∀ j : Fin m, ⟪b i, w j⟫_ℝ = 0 := fun j ↦ by
        have hne : i ≠ ⟨j.val, lt_trans j.isLt hm⟩ := fun h ↦ him (by rw [h]; exact j.isLt)
        have h0 := (orthonormal_iff_ite.mp b.orthonormal) i ⟨j.val, lt_trans j.isLt hm⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hb_lt j, inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hw_pos j).ne')
      have hinner_perp : ⟪b i, yperp⟫_ℝ = e y i := by
        rw [hcoord]; simp only [yperp, inner_sub_right, inner_sum, inner_smul_right]
        have hsum0 : ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) * ⟪b i, w j⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hbi_orth j, mul_zero]
        rw [hsum0, sub_zero]
      have hle_perp : |e y i| ≤ ‖yperp‖ := by
        rw [← hinner_perp]
        simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) yperp
      simpa [lo, hi, him] using abs_lt.mp (lt_of_le_of_lt hle_perp hy_norm)
  calc volume _ ≤ volume (e ⁻¹' box) := measure_mono hsub
    _ = volume box :=
        he_mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
    _ = ∏ i : Fin n, ENNReal.ofReal (hi i - lo i) := Real.volume_pi_Ioo
    _ = ENNReal.ofReal (∏ i : Fin n, (hi i - lo i)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
          dsimp only [lo, hi]; split_ifs
          · linarith [hw_pos ⟨i.val, by assumption⟩]
          · linarith]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * P * R ^ (n - m)) := by
        congr 1
        have hfactor : ∀ i : Fin n, hi i - lo i =
            2 * (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) := fun i ↦ by
          dsimp only [lo, hi]; split_ifs <;> ring
        simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        rw [mul_assoc]; congr 1
        let sFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
        have hsFin_eq : sFin = Finset.univ.image (Fin.castLE hm.le) := by
          ext i; simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < m)]
        have hleft : ∏ i ∈ sFin, (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = P := by
          rw [hsFin_eq, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm.le h)]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
        have hcard_lt : sFin.card = m := by
          rw [hsFin_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hm.le),
            Finset.card_fin]
        have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m).card = n - m := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.val < m)
          rw [Finset.card_fin] at hadd
          change sFin.card + _ = n at hadd; omega
        have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
            (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = R ^ (n - m) := by
          have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
              (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = R :=
            fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_ge]
        rw [hleft, hright]

private lemma measurable_snoc_const {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (@Fin.snoc m (fun _ ↦ EuclideanSpace ℝ (Fin d)) x) := by
  rw [measurable_pi_iff]; intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact measurable_id
  · simp only [Fin.snoc_castSucc]; exact measurable_const

private lemma slice_rpow_lintegral_le {d t : ℕ} (ht : t < d) (hd_sub : 2 ≤ d - t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (hx : x ∈ slSiegelTupleSet d t)
    {α : ℝ} (hα1 : α ≤ 1) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | Fin.snoc x y ∈ slSiegelTupleSet d (t + 1)},
        ENNReal.ofReal ((∏ j : Fin (t + 1), ‖gramSchmidt ℝ (Fin.snoc x y) j‖) ^ (-α))
          ∂volume ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ t *
          ((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
            ((d - t : ℕ) - α)) *
          (siegelBound d t) ^ (1 - α / (d - t : ℕ)) *
          (∏ j : Fin t, ‖gramSchmidt ℝ x j‖) ^ (-α * ((d - t : ℕ) - 1) / (d - t : ℕ))) := by
  let w : Fin t → EuclideanSpace ℝ (Fin d) := fun j ↦ gramSchmidt ℝ x j
  have hw_pos : ∀ j : Fin t, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (hx.1 j)
  let P : ℝ := ∏ j : Fin t, ‖w j‖
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hw_pos j
  have hC_pos : 0 < siegelBound d t := siegelBound_pos' ht
  let R : ℝ := (siegelBound d t / P) ^ ((d - t : ℕ) : ℝ)⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC_pos hP_pos) _
  have hdt_ne : ((d - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_pow : R ^ (d - t) = siegelBound d t / P := by
    rw [← Real.rpow_natCast R (d - t), ← Real.rpow_mul (div_pos hC_pos hP_pos).le,
      inv_mul_cancel₀ hdt_ne, Real.rpow_one]
  let s : Set (Fin d) := {i : Fin d | i.val < t}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.val < t then ‖w ⟨i.val, h⟩‖⁻¹ • w ⟨i.val, h⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : a.1.val < t := a.2; have hb : b.1.val < t := b.2
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      field_simp [(hw_pos _).ne']
    · have hne : (⟨a.1.val, ha⟩ : Fin t) ≠ ⟨b.1.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)))
      simp [w, gramSchmidt_orthogonal ℝ x hne, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin d)) (by simp) hv_orth
  have hb_lt : ∀ j : Fin t, b ⟨j.val, lt_trans j.isLt ht⟩ = ‖w j‖⁻¹ • w j := fun j ↦ by
    simpa [v, j.isLt] using hb ⟨j.val, lt_trans j.isLt ht⟩ j.isLt
  let σ : Fin t ⊕ Fin (d - t) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht.le))
  let e_split : EuclideanSpace ℝ (Fin d) ≃ᵐ
      (Fin t → ℝ) × EuclideanSpace ℝ (Fin (d - t)) :=
    ((b.repr.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin t ⊕ Fin (d - t) ↦ ℝ)))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin t → ℝ))
        (MeasurableEquiv.toLp 2 (Fin (d - t) → ℝ)))
  have he_mp : MeasurePreserving e_split volume (volume.prod volume) := by
    have h1 : MeasurePreserving (b.repr.toHomeomorph.toMeasurableEquiv) volume volume :=
      b.measurePreserving_repr
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin d)
    have h3 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ).symm
        volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) σ).symm
    have h4 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin t ⊕ Fin (d - t) ↦ ℝ))
        volume (volume.prod volume) :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin t ⊕ Fin (d - t) ↦ ℝ)
    have h5 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin t → ℝ))
        (MeasurableEquiv.toLp 2 (Fin (d - t) → ℝ))) (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin (d - t)))
    exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have he_fst : ∀ (y : EuclideanSpace ℝ (Fin d)) (j : Fin t),
      (e_split y).1 j = ⟪b ⟨j.val, lt_trans j.isLt ht⟩, y⟫_ℝ := fun y j ↦ by
    change (b.repr y).ofLp (σ (Sum.inl j)) = _
    rw [OrthonormalBasis.repr_apply_apply]; rfl
  have he_snd : ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin (d - t)),
      (e_split y).2.ofLp i = ⟪b ⟨t + i.val, by omega⟩, y⟫_ℝ := fun y i ↦ by
    change (b.repr y).ofLp (σ (Sum.inr i)) = _
    rw [OrthonormalBasis.repr_apply_apply]; rfl
  let yperp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    y - ∑ j : Fin t, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j
  have hyperp_norm : ∀ y : EuclideanSpace ℝ (Fin d), ‖yperp y‖ = ‖(e_split y).2‖ := fun y ↦ by
    have hsq : ‖yperp y‖ ^ 2 = ‖(e_split y).2‖ ^ 2 := by
      rw [← b.repr.norm_map (yperp y), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord_lt : ∀ j : Fin t, (b.repr (yperp y)).ofLp ⟨j.val, lt_trans j.isLt ht⟩ = 0 :=
        fun j ↦ by
        dsimp only [yperp]
        rw [OrthonormalBasis.repr_apply_apply, inner_sub_right, inner_sum, hb_lt j,
          inner_smul_left, RCLike.conj_to_real]
        have hsum_j : ∑ k : Fin t, ⟪‖w j‖⁻¹ • w j, (⟪w k, y⟫_ℝ / ‖w k‖ ^ 2) • w k⟫_ℝ =
            ‖w j‖⁻¹ * ⟪w j, y⟫_ℝ := by
          rw [Finset.sum_eq_single j]
          · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
            field_simp [(hw_pos j).ne']
          · intro k _ hkj
            rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ x hkj.symm,
              mul_zero, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum_j, sub_self]
      have hcoord_ge : ∀ i : Fin (d - t),
          (b.repr (yperp y)).ofLp ⟨t + i.val, by omega⟩ = (e_split y).2.ofLp i := fun i ↦ by
        dsimp only [yperp]
        rw [OrthonormalBasis.repr_apply_apply, he_snd y i, inner_sub_right, inner_sum]
        have hsum0 : ∑ j : Fin t, ⟪b ⟨t + i.val, by omega⟩,
            (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j⟫_ℝ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hne : (⟨t + i.val, by omega⟩ : Fin d) ≠ ⟨j.val, lt_trans j.isLt ht⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h0 := (orthonormal_iff_ite.mp b.orthonormal)
            ⟨t + i.val, by omega⟩ ⟨j.val, lt_trans j.isLt ht⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hb_lt j, inner_smul_right] at h0
          have hw0 : ⟪b ⟨t + i.val, by omega⟩, w j⟫_ℝ = 0 :=
            (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hw_pos j).ne')
          rw [inner_smul_right, hw0, mul_zero]
        rw [hsum0, sub_zero]
      rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
      have hsum_inl : ∑ j : Fin t, ‖(b.repr (yperp y)).ofLp (σ (Sum.inl j))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hσ : σ (Sum.inl j) = ⟨j.val, lt_trans j.isLt ht⟩ := Fin.ext rfl
          rw [hσ, hcoord_lt j, norm_zero, zero_pow two_ne_zero]
      rw [hsum_inl, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hσ : σ (Sum.inr i) = ⟨t + i.val, by omega⟩ := Fin.ext rfl
      rw [hσ, hcoord_ge i]
    nlinarith [norm_nonneg (yperp y), norm_nonneg (e_split y).2]
  have hprod_snoc : ∀ y : EuclideanSpace ℝ (Fin d),
      ∏ j : Fin (t + 1), ‖gramSchmidt ℝ (Fin.snoc x y) j‖ = P * ‖(e_split y).2‖ := fun y ↦ by
    rw [Fin.prod_univ_castSucc]
    have hpre : ∏ j : Fin t, ‖gramSchmidt ℝ (Fin.snoc x y) j.castSucc‖ = P :=
      Finset.prod_congr rfl fun j _ ↦ by rw [gramSchmidt_castSucc_snoc]
    have hIio_last : Finset.Iio (Fin.last t) = Finset.univ.image Fin.castSucc := by
      ext i; simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨⟨i.val, by simpa [Fin.lt_def] using hi⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ Fin.castSucc_lt_last j⟩
    have hlast : gramSchmidt ℝ (Fin.snoc x y) (Fin.last t) = yperp y := by
      rw [gramSchmidt_def, Fin.snoc_last, hIio_last,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [gramSchmidt_castSucc_snoc, Submodule.starProjection_singleton]; rfl
    rw [hpre, hlast, hyperp_norm]
  let box : Set (Fin t → ℝ) := Set.univ.pi fun j ↦ Ioo (-‖w j‖) ‖w j‖
  let S_slice : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | Fin.snoc x y ∈ slSiegelTupleSet d (t + 1)}
  have hS_meas : MeasurableSet S_slice :=
    (measurableSet_slSiegelTupleSet d (t + 1)).preimage (measurable_snoc_const x)
  have hS_sub : S_slice ⊆ e_split ⁻¹' (box ×ˢ Metric.ball 0 R) := by
    intro y hy
    obtain ⟨_, hshear, hnorm⟩ := slSiegel_slice_mem x y hy
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · have hinner : (e_split y).1 j = ‖w j‖⁻¹ * ⟪w j, y⟫_ℝ := by
        rw [he_fst y j, hb_lt j, inner_smul_left, RCLike.conj_to_real]
      have hlt := hshear j
      rw [abs_div, abs_of_pos (pow_pos (hw_pos j) 2), div_lt_one (pow_pos (hw_pos j) 2)] at hlt
      have habs : |(e_split y).1 j| < ‖w j‖ := by
        rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr (hw_pos j)), inv_mul_lt_iff₀ (hw_pos j)]
        simpa [sq] using hlt
      exact abs_lt.mp habs
    · rw [Metric.mem_ball, dist_zero_right, ← hyperp_norm y]
      have hpow : ‖yperp y‖ ^ (d - t) < R ^ (d - t) := by
        rw [hR_pow, lt_div_iff₀ hP_pos]; exact hnorm
      by_contra! hge
      exact not_le_of_gt hpow (pow_le_pow_left₀ hR_pos.le hge (d - t))
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_box : volume box = ENNReal.ofReal ((2 : ℝ) ^ t * P) := by
    rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by linarith [hw_pos j]]
    congr 1; simp_rw [sub_neg_eq_add, ← two_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
    rfl
  have hball_int := polar_ball_rpow_lintegral_eq hd_sub hP_pos hR_pos hα1
  have hR_pow_α : R ^ ((d - t : ℕ) - α) =
      (siegelBound d t) ^ (1 - α / (d - t : ℕ)) * P ^ (-(1 - α / (d - t : ℕ))) := by
    have h1 : R ^ ((d - t : ℕ) - α) =
        (siegelBound d t / P) ^ (((d - t : ℕ) - α) / (d - t : ℕ)) := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_pos hC_pos hP_pos).le, inv_mul_eq_div]
    have hdiv_eq : (((d - t : ℕ) : ℝ) - α) / (d - t : ℕ) = 1 - α / (d - t : ℕ) := by
      field_simp [hdt_ne]
    rw [h1, hdiv_eq, Real.div_rpow hC_pos.le hP_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hP_pos.le]
  have hP_comb : (2 : ℝ) ^ t * P *
      (((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
        ((d - t : ℕ) - α)) * P ^ (-α) * R ^ ((d - t : ℕ) - α)) =
      (2 : ℝ) ^ t *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
          ((d - t : ℕ) - α)) *
        (siegelBound d t) ^ (1 - α / (d - t : ℕ)) *
        P ^ (-α * ((d - t : ℕ) - 1) / (d - t : ℕ)) := by
    rw [hR_pow_α]
    have hP_exp : P * P ^ (-α) * P ^ (-(1 - α / (d - t : ℕ))) =
        P ^ (-α * ((d - t : ℕ) - 1) / (d - t : ℕ)) := by
      calc P * P ^ (-α) * P ^ (-(1 - α / (d - t : ℕ)))
          = P ^ (1 : ℝ) * P ^ (-α) * P ^ (-(1 - α / (d - t : ℕ))) := by rw [Real.rpow_one]
        _ = P ^ (1 + -α + -(1 - α / (d - t : ℕ))) := by
            rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
        _ = P ^ (-α * ((d - t : ℕ) - 1) / (d - t : ℕ)) := by
            congr 1; field_simp [hdt_ne]; ring
    calc (2 : ℝ) ^ t * P *
            (((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
              ((d - t : ℕ) - α)) * P ^ (-α) *
              ((siegelBound d t) ^ (1 - α / (d - t : ℕ)) * P ^ (-(1 - α / (d - t : ℕ)))))
        = (2 : ℝ) ^ t *
            ((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
              ((d - t : ℕ) - α)) *
            (siegelBound d t) ^ (1 - α / (d - t : ℕ)) *
            (P * P ^ (-α) * P ^ (-(1 - α / (d - t : ℕ)))) := by ring
      _ = _ := by rw [hP_exp]
  have hlint_prod : ∫⁻ y in S_slice, ENNReal.ofReal ((P * ‖(e_split y).2‖) ^ (-α)) ∂volume ≤
      volume box * ∫⁻ u₂ in Metric.ball (0 : EuclideanSpace ℝ (Fin (d - t))) R,
        ENNReal.ofReal ((P * ‖u₂‖) ^ (-α)) ∂volume := by
    let g_prod : (Fin t → ℝ) × EuclideanSpace ℝ (Fin (d - t)) → ℝ≥0∞ :=
      (box ×ˢ Metric.ball 0 R).indicator fun p ↦ ENNReal.ofReal ((P * ‖p.2‖) ^ (-α))
    have hg_meas : Measurable g_prod :=
      ((((measurable_const.mul
        (measurable_norm.comp measurable_snd)).pow_const _).ennreal_ofReal).indicator
        (hbox_meas.prod measurableSet_ball))
    have hle_ind : ∫⁻ y in S_slice, ENNReal.ofReal ((P * ‖(e_split y).2‖) ^ (-α)) ∂volume ≤
        ∫⁻ y, g_prod (e_split y) ∂volume := by
      rw [← lintegral_indicator hS_meas]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ S_slice
      · rw [Set.indicator_of_mem hy]
        dsimp only [g_prod]
        rw [Set.indicator_of_mem (Set.mem_preimage.mp (hS_sub hy))]
      · rw [Set.indicator_of_notMem hy]; exact bot_le
    refine hle_ind.trans_eq ?_
    rw [← lintegral_map hg_meas he_mp.measurable, he_mp.map_eq]
    have hsplit_ind : g_prod = fun p ↦
        box.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          (Metric.ball 0 R).indicator (fun u ↦ ENNReal.ofReal ((P * ‖u‖) ^ (-α))) p.2 := by
      ext ⟨p₁, p₂⟩
      by_cases h1 : p₁ ∈ box <;> by_cases h2 : p₂ ∈ Metric.ball 0 R <;>
        simp [g_prod, Set.mem_prod, h1, h2]
    have hf1 : AEMeasurable (box.indicator fun _ ↦ (1 : ℝ≥0∞)) volume :=
      (measurable_const.indicator hbox_meas).aemeasurable
    have hf2 : AEMeasurable ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d - t))) R).indicator
        fun u ↦ ENNReal.ofReal ((P * ‖u‖) ^ (-α))) volume :=
      (((measurable_const.mul measurable_norm).pow_const _).ennreal_ofReal.indicator
        measurableSet_ball).aemeasurable
    rw [hsplit_ind]; dsimp only
    rw [lintegral_prod_mul hf1 hf2, lintegral_indicator hbox_meas, setLIntegral_const, one_mul,
      lintegral_indicator measurableSet_ball]
  calc ∫⁻ y in S_slice,
          ENNReal.ofReal ((∏ j : Fin (t + 1), ‖gramSchmidt ℝ (Fin.snoc x y) j‖) ^ (-α)) ∂volume
      = ∫⁻ y in S_slice, ENNReal.ofReal ((P * ‖(e_split y).2‖) ^ (-α)) ∂volume := by
          refine setLIntegral_congr_fun hS_meas fun y _ ↦ ?_; rw [hprod_snoc y]
    _ ≤ volume box * ∫⁻ u₂ in Metric.ball (0 : EuclideanSpace ℝ (Fin (d - t))) R,
          ENNReal.ofReal ((P * ‖u₂‖) ^ (-α)) ∂volume := hlint_prod
    _ = ENNReal.ofReal ((2 : ℝ) ^ t * P) * ENNReal.ofReal
          (((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
            ((d - t : ℕ) - α)) * P ^ (-α) * R ^ ((d - t : ℕ) - α)) := by
          rw [hvol_box, hball_int]
    _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hP_pos.le), hP_comb]

/-- For every $r : \mathrm{Fin}\,d$ with $r + 1 < d$, the inverse Gram--Schmidt prefix product
$(\prod_{j=0}^r \|b_j^*\|)^{-1}$ is Lebesgue-integrable over `PaperLib.Dynamics.slSiegelTupleSet d
d`. -/
theorem lintegral_inv_prod_gramSchmidt_slSiegelTupleSet_lt_top {d : ℕ}
    (r : Fin d) (hr : r.val + 1 < d) :
    ∫⁻ x in slSiegelTupleSet d d, ENNReal.ofReal (∏ j : Fin (r.val + 1),
      ‖gramSchmidt ℝ x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt r.2)⟩‖)⁻¹ ∂volume < ⊤ := by
  let α_step : ℕ → ℝ := fun t ↦ ((d - r.val - 1 : ℕ) : ℝ) / ((d - t : ℕ) : ℝ)
  have hprefix_lt : ∀ t : ℕ, t ≤ r.val + 1 →
      ∫⁻ x in slSiegelTupleSet d t, ENNReal.ofReal
        ((∏ j : Fin t, ‖gramSchmidt ℝ x j‖) ^ (-α_step t)) ∂volume < ⊤ := by
    intro t
    induction t with
    | zero =>
      intro _
      have h1 : volume (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin d))) = 1 := by
        have h := Measure.pi_pi
          (fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) (fun _ ↦ Set.univ)
        rw [show (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
          Set.univ from by ext; simp, Fintype.prod_empty] at h
        exact h
      calc ∫⁻ x in slSiegelTupleSet d 0,
              ENNReal.ofReal ((∏ j : Fin 0, ‖gramSchmidt ℝ x j‖) ^ (-α_step 0)) ∂volume
          ≤ ∫⁻ _ in (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin d))), (1 : ℝ≥0∞) ∂volume := by
            simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.one_rpow, ENNReal.ofReal_one]
            exact lintegral_mono_set (Set.subset_univ _)
        _ = 1 := by rw [setLIntegral_const, h1, mul_one]
        _ < ⊤ := ENNReal.one_lt_top
    | succ t ih =>
      intro ht_le
      have ht_lt : t < d := by omega
      have hd_sub : 2 ≤ d - t := by omega
      have hIH := ih (by omega)
      have hα1 : α_step (t + 1) ≤ 1 := by
        dsimp only [α_step]
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : d - r.val - 1 ≤ d - (t + 1))
      have hα_rel : -α_step (t + 1) * ((d - t : ℕ) - 1) / (d - t : ℕ) = -α_step t := by
        dsimp only [α_step]
        have h1 : ((d - t : ℕ) : ℝ) - 1 = ((d - (t + 1) : ℕ) : ℝ) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]; rfl
        have hne1 : ((d - (t + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne2 : ((d - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h1]; field_simp [hne1, hne2]
      let K : ℝ := (2 : ℝ) ^ t *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d - t)))).toSphere.real Set.univ /
          ((d - t : ℕ) - α_step (t + 1))) *
        (siegelBound d t) ^ (1 - α_step (t + 1) / (d - t : ℕ))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ EuclideanSpace ℝ (Fin d))
        (Fin.last t)
      have he_mp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove _ (Fin.last t)
      have he_symm_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (x : Fin t → EuclideanSpace ℝ (Fin d)),
          e.symm (y, x) = Fin.snoc x y := fun y x ↦ by
        funext i
        change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (Fin.last t) y x i =
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x y i
        rw [Fin.insertNth_last]; rfl
      let F_int : (Fin (t + 1) → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
        (slSiegelTupleSet d (t + 1)).indicator
          fun x ↦ ENNReal.ofReal ((∏ j : Fin (t + 1), ‖gramSchmidt ℝ x j‖) ^ (-α_step (t + 1)))
      have hF_meas : Measurable F_int :=
        (((Finset.measurable_prod _ fun j _ ↦
          (measurable_gramSchmidt_sl j).norm).pow_const _).ennreal_ofReal).indicator
          (measurableSet_slSiegelTupleSet d (t + 1))
      rw [← lintegral_indicator (measurableSet_slSiegelTupleSet d (t + 1)),
        ← he_mp.symm.map_eq, lintegral_map hF_meas e.symm.measurable,
        lintegral_prod_symm (fun a ↦ F_int (e.symm a))
          (hF_meas.comp e.symm.measurable).aemeasurable]
      have hinner_le : ∀ x : Fin t → EuclideanSpace ℝ (Fin d),
          ∫⁻ y, F_int (e.symm (y, x)) ∂volume ≤ ENNReal.ofReal K *
            ((slSiegelTupleSet d t).indicator (fun x ↦ ENNReal.ofReal
              ((∏ j : Fin t, ‖gramSchmidt ℝ x j‖) ^ (-α_step t))) x) := fun x ↦ by
        by_cases hx : x ∈ slSiegelTupleSet d t
        · rw [Set.indicator_of_mem hx]
          have hind_eq : (fun y ↦ F_int (e.symm (y, x))) =
              {y | Fin.snoc x y ∈ slSiegelTupleSet d (t + 1)}.indicator
                fun y ↦ ENNReal.ofReal
                  ((∏ j : Fin (t + 1), ‖gramSchmidt ℝ (Fin.snoc x y) j‖) ^ (-α_step (t + 1))) := by
            ext y; dsimp only [F_int]; rw [he_symm_eq y x]
            by_cases hy : Fin.snoc x y ∈ slSiegelTupleSet d (t + 1)
            · simp [hy]
            · simp [hy]
          have hslice_meas : MeasurableSet {y | Fin.snoc x y ∈ slSiegelTupleSet d (t + 1)} :=
            (measurableSet_slSiegelTupleSet d (t + 1)).preimage (measurable_snoc_const x)
          rw [hind_eq, lintegral_indicator hslice_meas]
          have hsl := slice_rpow_lintegral_le ht_lt hd_sub x hx hα1
          rw [hα_rel] at hsl
          have hdt2 : (2 : ℝ) ≤ (d - t : ℕ) := by exact_mod_cast hd_sub
          have hK_nn : 0 ≤ K := by
            dsimp only [K]
            exact mul_nonneg (mul_nonneg (by positivity)
              (div_nonneg ENNReal.toReal_nonneg (by linarith)))
              (Real.rpow_nonneg (siegelBound_pos' ht_lt).le _)
          refine hsl.trans_eq ?_
          rw [← ENNReal.ofReal_mul hK_nn]
        · rw [Set.indicator_of_notMem hx, mul_zero]
          have hzero : ∀ y, F_int (e.symm (y, x)) = 0 := fun y ↦ by
            dsimp only [F_int]; rw [he_symm_eq y x]
            exact Set.indicator_of_notMem (fun hy ↦ hx (slSiegel_slice_mem x y hy).1) _
          simp_rw [hzero]; simp
      calc ∫⁻ x, ∫⁻ y, F_int (e.symm (y, x)) ∂volume ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal K * ((slSiegelTupleSet d t).indicator (fun x ↦ ENNReal.ofReal
              ((∏ j : Fin t, ‖gramSchmidt ℝ x j‖) ^ (-α_step t))) x) ∂volume :=
            lintegral_mono hinner_le
        _ = ENNReal.ofReal K * ∫⁻ x in slSiegelTupleSet d t,
              ENNReal.ofReal ((∏ j : Fin t, ‖gramSchmidt ℝ x j‖) ^ (-α_step t)) ∂volume := by
            rw [lintegral_const_mul _ (((Finset.measurable_prod _ fun j _ ↦
              (measurable_gramSchmidt_sl j).norm).pow_const _).ennreal_ofReal.indicator
              (measurableSet_slSiegelTupleSet d t)),
              lintegral_indicator (measurableSet_slSiegelTupleSet d t)]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIH
  let prefProd : ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ := fun k x ↦
    ∏ j : Fin (r.val + 1), if h : j.val < k then ‖gramSchmidt ℝ x ⟨j.1, h⟩‖ else 1
  have hpref_meas : ∀ k : ℕ, Measurable (prefProd k) := fun k ↦
    Finset.measurable_prod _ fun j _ ↦ by
      split_ifs with hj
      · exact (measurable_gramSchmidt_sl ⟨j.1, hj⟩).norm
      · exact measurable_const
  have hextend : ∀ k : ℕ, r.val + 1 ≤ k → k ≤ d →
      ∫⁻ x in slSiegelTupleSet d k, ENNReal.ofReal (prefProd k x)⁻¹ ∂volume < ⊤ := by
    intro k hk_ge hk_le
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hkeq : k + 1 = r.val + 1
      · have hk_eq : k = r.val := by omega
        subst hk_eq
        have hbase := hprefix_lt (r.val + 1) le_rfl
        have hα_one : α_step (r.val + 1) = 1 := by
          dsimp only [α_step]
          have hne : ((d - (r.val + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : d - r.val - 1 = d - (r.val + 1) := by omega
          rw [hsub, div_self hne]
        have heq_int : (fun x : Fin (r.val + 1) → EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal ((∏ j : Fin (r.val + 1), ‖gramSchmidt ℝ x j‖) ^ (-α_step (r.val + 1)))) =
            fun x ↦ ENNReal.ofReal (prefProd (r.val + 1) x)⁻¹ := by
          funext x; rw [hα_one, Real.rpow_neg_one]; congr 2
          exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
        rwa [← heq_int]
      · have hIH := ih (by omega) (by omega)
        have hk_lt : k < d := by omega
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d))
          (Fin.last k)
        have he_mp : MeasurePreserving e volume (volume.prod volume) :=
          volume_preserving_piFinSuccAbove _ (Fin.last k)
        have he_symm_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (x : Fin k → EuclideanSpace ℝ (Fin d)),
            e.symm (y, x) = Fin.snoc x y := fun y x ↦ by
          funext i
          change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (Fin.last k) y x i =
            Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x y i
          rw [Fin.insertNth_last]; rfl
        let G_int : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
          (slSiegelTupleSet d (k + 1)).indicator fun x ↦ ENNReal.ofReal (prefProd (k + 1) x)⁻¹
        have hG_meas : Measurable G_int :=
          (((hpref_meas (k + 1)).inv).ennreal_ofReal).indicator
            (measurableSet_slSiegelTupleSet d (k + 1))
        rw [← lintegral_indicator (measurableSet_slSiegelTupleSet d (k + 1)),
          ← he_mp.symm.map_eq, lintegral_map hG_meas e.symm.measurable,
          lintegral_prod_symm (fun a ↦ G_int (e.symm a))
            (hG_meas.comp e.symm.measurable).aemeasurable]
        have hslice_vol : ∀ x ∈ slSiegelTupleSet d k,
            volume {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)} ≤
              ENNReal.ofReal ((2 : ℝ) ^ d * siegelBound d k) := fun x hx ↦ by
          let P : ℝ := ∏ j : Fin k, ‖gramSchmidt ℝ x j‖
          have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hx.1 j)
          have hC_pos : 0 < siegelBound d k := siegelBound_pos' hk_lt
          let R : ℝ := (siegelBound d k / P) ^ ((d - k : ℕ) : ℝ)⁻¹
          have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC_pos hP_pos) _
          have hdk_ne : ((d - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hR_pow : R ^ (d - k) = siegelBound d k / P := by
            rw [← Real.rpow_natCast R (d - k), ← Real.rpow_mul (div_pos hC_pos hP_pos).le,
              inv_mul_cancel₀ hdk_ne, Real.rpow_one]
          have hsub : {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)} ⊆
              {y | (∀ j : Fin k, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
                ‖y - ∑ j : Fin k, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
                  gramSchmidt ℝ x j‖ < R} := fun y hy ↦ by
            obtain ⟨_, hshear, hnorm⟩ := slSiegel_slice_mem x y hy
            refine ⟨hshear, ?_⟩
            have hpow : ‖y - ∑ j : Fin k, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
                gramSchmidt ℝ x j‖ ^ (d - k) < R ^ (d - k) := by
              rw [hR_pow, lt_div_iff₀ hP_pos]; exact hnorm
            by_contra! hge
            exact not_le_of_gt hpow (pow_le_pow_left₀ hR_pos.le hge (d - k))
          calc volume {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)}
              ≤ volume _ := measure_mono hsub
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d * P * R ^ (d - k)) :=
                volume_fiber_rad_le hk_lt x hx.1 hR_pos
            _ = ENNReal.ofReal ((2 : ℝ) ^ d * siegelBound d k) := by
                congr 1; rw [hR_pow, mul_assoc, mul_div_cancel₀ _ hP_pos.ne']
        have hinner_le : ∀ x : Fin k → EuclideanSpace ℝ (Fin d),
            ∫⁻ y, G_int (e.symm (y, x)) ∂volume ≤ ENNReal.ofReal ((2 : ℝ) ^ d * siegelBound d k) *
              ((slSiegelTupleSet d k).indicator (fun x ↦ ENNReal.ofReal (prefProd k x)⁻¹) x) :=
          fun x ↦ by
          by_cases hx : x ∈ slSiegelTupleSet d k
          · rw [Set.indicator_of_mem hx]
            have hind_eq : (fun y ↦ G_int (e.symm (y, x))) =
                {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)}.indicator
                  fun _ ↦ ENNReal.ofReal (prefProd k x)⁻¹ := by
              ext y; dsimp only [G_int]; rw [he_symm_eq y x]
              by_cases hy : Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)
              · rw [Set.indicator_of_mem hy _]
                rw [Set.indicator_of_mem
                  (show y ∈ {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)} from hy) _]
                congr 2; dsimp only [prefProd]
                refine Finset.prod_congr rfl fun j _ ↦ ?_
                have hj_lt : j.val < k := by omega
                have hj_lt1 : j.val < k + 1 := by omega
                simp only [hj_lt, hj_lt1, ↓reduceDIte]
                have hcast_eq : (⟨j.1, hj_lt1⟩ : Fin (k + 1)) = (⟨j.1, hj_lt⟩ : Fin k).castSucc :=
                  Fin.ext rfl
                rw [hcast_eq, gramSchmidt_castSucc_snoc]
              · rw [Set.indicator_of_notMem hy _]
                rw [Set.indicator_of_notMem
                  (show y ∉ {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)} from hy) _]
            have hslice_meas : MeasurableSet {y | Fin.snoc x y ∈ slSiegelTupleSet d (k + 1)} :=
              (measurableSet_slSiegelTupleSet d (k + 1)).preimage (measurable_snoc_const x)
            rw [hind_eq, lintegral_indicator hslice_meas, setLIntegral_const, mul_comm]
            exact mul_le_mul_left (hslice_vol x hx) _
          · rw [Set.indicator_of_notMem hx, mul_zero]
            have hzero : ∀ y, G_int (e.symm (y, x)) = 0 := fun y ↦ by
              dsimp only [G_int]; rw [he_symm_eq y x]
              exact Set.indicator_of_notMem (fun hy ↦ hx (slSiegel_slice_mem x y hy).1) _
            simp_rw [hzero]; simp
        have hmeas_ind : Measurable ((slSiegelTupleSet d k).indicator
            fun x ↦ ENNReal.ofReal (prefProd k x)⁻¹) :=
          ((hpref_meas k).inv.ennreal_ofReal).indicator (measurableSet_slSiegelTupleSet d k)
        calc ∫⁻ x, ∫⁻ y, G_int (e.symm (y, x)) ∂volume ∂volume
            ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ d * siegelBound d k) *
                ((slSiegelTupleSet d k).indicator
                  (fun x ↦ ENNReal.ofReal (prefProd k x)⁻¹) x) ∂volume :=
              lintegral_mono hinner_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ d * siegelBound d k) *
                ∫⁻ x in slSiegelTupleSet d k, ENNReal.ofReal (prefProd k x)⁻¹ ∂volume := by
              rw [lintegral_const_mul _ hmeas_ind,
                lintegral_indicator (measurableSet_slSiegelTupleSet d k)]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIH
  have hfin := hextend d (by omega) le_rfl
  have heq_d : (fun x : Fin d → EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (prefProd d x)⁻¹) =
      fun x ↦ ENNReal.ofReal (∏ j : Fin (r.val + 1),
        ‖gramSchmidt ℝ x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt r.2)⟩‖)⁻¹ := by
    funext x; congr 2; dsimp only [prefProd]
    exact Finset.prod_congr rfl fun j _ ↦ by
      have hj : j.val < d := Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt r.2)
      simp [hj]
  rwa [← heq_d]

end FubiniPolarIntegrability

end PaperLib.Dynamics

end
