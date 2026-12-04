module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCompact

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Moments and Macroscopic Collision-Invariant Basis

1. Higher velocity moments of `standardMaxwellian d`: coordinate moments
   $\int v_i v_j \mathcal{M}(v)\, dv = \delta_{ij}$, odd cubic moments
   $\int v_i \lVert v \rVert^2 \mathcal{M}(v)\, dv = 0$, and fourth moment
   $\int \lVert v \rVert^4 \mathcal{M}(v)\, dv = d(d + 2)$.
2. Orthonormal $L^2(\mathbb{R}^d)$ collision-invariant basis `guoBasis` and macroscopic projection
   `guoMacroProj`, together with `guoLinearL_guoMacroProj_ae_zero`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

section GaussianMoments

private lemma integrable_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (ha_int.add hs_int).congr (.of_forall fun x ↦ by
      simp only [Pi.add_apply, Finset.sum_insert ha])

private lemma integral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_eq : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, hs_eq]

private lemma measurePreserving_lie {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U volume volume := by
  let e :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.toHomeomorph.toMeasurableEquiv
  have hmp₁ : MeasurePreserving e.symm volume volume :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).measurePreserving_repr_symm
  have hmp₂ :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).measurePreserving_repr_symm
  have hcomp : ⇑((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).map U).repr.symm =
      U ∘ e.symm := by
    ext x i
    change U (((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr.symm) x) i = _
    simp [e]
  have h1' : MeasurePreserving (U ∘ e.symm) volume volume := by
    rw [← hcomp]
    exact hmp₂
  simpa [Function.comp_def, e] using h1'.comp hmp₁.symm

private noncomputable def flipCoordEquiv {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
  invFun v := WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
  left_inv v := by ext k; dsimp; split_ifs <;> simp
  right_inv v := by ext k; dsimp; split_ifs <;> simp
  map_add' u v := by
    ext k
    change (if k = i then -(u k + v k) else u k + v k) =
      (if k = i then -u k else u k) + (if k = i then -v k else v k)
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    change (if k = i then -(c * v k) else c * v k) = c * (if k = i then -v k else v k)
    split_ifs <;> ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |if k = i then -v k else v k| ^ 2 = |v k| ^ 2
    split_ifs <;> simp

private noncomputable def swapCoordEquiv {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun k ↦ v (Equiv.swap i j k))
  invFun v := WithLp.toLp 2 (fun k ↦ v (Equiv.swap i j k))
  left_inv v := by ext k; simp
  right_inv v := by ext k; simp
  map_add' u v := by ext k; rfl
  map_smul' c v := by ext k; rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun _ ↦ rfl

/-- Zero first coordinate moment of `standardMaxwellian`. -/
lemma integral_coord_standardMaxwellian (d : ℕ) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * standardMaxwellian d v) = 0 := by
  have h := integral_neg_eq_self
    (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * standardMaxwellian d v) volume
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (-v) i * standardMaxwellian d (-v)) =
      fun v ↦ -(v i * standardMaxwellian d v) := funext fun v ↦ by
    rw [standardMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply,
      globalMaxwellian_apply]
    simp only [sub_zero, norm_neg, PiLp.neg_apply]
    ring
  rw [heq, integral_neg] at h
  linarith

/-- Zero odd cubic moment $\int v_i \lVert v \rVert^2 \mathcal{M}(v)\, dv = 0$. -/
lemma integral_coord_mul_norm_sq_standardMaxwellian (d : ℕ) (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * ‖v‖ ^ 2 * standardMaxwellian d v) = 0 := by
  have h := integral_neg_eq_self
    (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * ‖v‖ ^ 2 * standardMaxwellian d v) volume
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (-v) i * ‖-v‖ ^ 2 * standardMaxwellian d (-v)) =
      fun v ↦ -(v i * ‖v‖ ^ 2 * standardMaxwellian d v) := funext fun v ↦ by
    rw [standardMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply,
      globalMaxwellian_apply]
    simp only [sub_zero, norm_neg, PiLp.neg_apply]
    ring
  rw [heq, integral_neg] at h
  linarith

/-- Polynomial-growth integrability against `standardMaxwellian`. -/
lemma integrable_poly_mul_standardMaxwellian {d : ℕ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ v, |f v| ≤ C * (1 + ‖v‖ ^ 2) ^ k) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ f v * standardMaxwellian d v) volume := by
  refine ((integrable_rpow_norm_standardMaxwellian d k).const_mul C).mono'
    (hf.aestronglyMeasurable.mul (contDiff_standardMaxwellian d).continuous.aestronglyMeasurable)
    (.of_forall fun v ↦ ?_)
  have hMnn : 0 ≤ standardMaxwellian d v :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMnn]
  calc |f v| * standardMaxwellian d v
      ≤ (C * (1 + ‖v‖ ^ 2) ^ k) * standardMaxwellian d v :=
        mul_le_mul_of_nonneg_right (hC v) hMnn
    _ = C * ((1 + ‖v‖ ^ 2) ^ (k : ℝ) * standardMaxwellian d v) := by
        rw [Real.rpow_natCast]; ring

/-- Coordinate second-moment orthogonality $\int v_i v_j \mathcal{M}(v)\, dv = \delta_{ij}$. -/
lemma integral_coord_mul_coord_standardMaxwellian (d : ℕ) (i j : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d), v i * v j * standardMaxwellian d v) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have hsame : ∀ k : Fin d,
        (∫ v : EuclideanSpace ℝ (Fin d), v k * v k * standardMaxwellian d v) =
          ∫ v : EuclideanSpace ℝ (Fin d), v i * v i * standardMaxwellian d v := fun k ↦ by
      let U := swapCoordEquiv k i
      have hmp := measurePreserving_lie U
      have heq : (fun v ↦ (U v) k * (U v) k * standardMaxwellian d (U v)) =
          fun v ↦ v i * v i * standardMaxwellian d v := funext fun v ↦ by
        have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
          rw [standardMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply,
            globalMaxwellian_apply]
          simp only [sub_zero, U.norm_map]
        have hUk : (U v) k = v i := by
          change v (Equiv.swap k i k) = v i
          rw [Equiv.swap_apply_left]
        rw [hUk, hM]
      rw [← hmp.integral_comp U.toHomeomorph.measurableEmbedding
        (fun v ↦ v k * v k * standardMaxwellian d v), heq]
    have hsum : (∑ k : Fin d,
          ∫ v : EuclideanSpace ℝ (Fin d), v k * v k * standardMaxwellian d v) =
        ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * standardMaxwellian d v := by
      rw [← integral_finset_sum_fun Finset.univ]
      · refine integral_congr_ae (.of_forall fun v ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      · intro k _
        refine integrable_poly_mul_standardMaxwellian 1 (C := 1)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.mul
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable) fun v ↦ ?_
        have hle : |v k| ≤ ‖v‖ := PiLp.norm_apply_le v k
        rw [abs_mul]
        calc |v k| * |v k| ≤ ‖v‖ ^ 2 := by nlinarith [abs_nonneg (v k)]
          _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 1 := by linarith
    simp_rw [hsame] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_norm_sq_standardMaxwellian d] at hsum
    have hdi : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    exact (mul_left_eq_self₀.mp (by simpa [mul_comm] using hsum)).resolve_right hdi
  · let U := flipCoordEquiv i
    have hmp := measurePreserving_lie U
    have hint := hmp.integral_comp U.toHomeomorph.measurableEmbedding
      (fun v ↦ v i * v j * standardMaxwellian d v)
    have heq : (fun v ↦ (U v) i * (U v) j * standardMaxwellian d (U v)) =
        fun v ↦ -(v i * v j * standardMaxwellian d v) := funext fun v ↦ by
      have hM : standardMaxwellian d (U v) = standardMaxwellian d v := by
        rw [standardMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply,
          globalMaxwellian_apply]
        simp only [sub_zero, U.norm_map]
      have hUi : (U v) i = -v i := by
        change (if i = i then -v i else v i) = -v i
        simp
      have hUj : (U v) j = v j := by
        change (if j = i then -v j else v j) = v j
        simp [Ne.symm hij]
      rw [hUi, hUj, hM]; ring
    rw [heq, integral_neg] at hint
    linarith

private lemma integral_norm_sq_rexp_neg_mul_sq {d : ℕ} {b₀ : ℝ} (hb₀ : 0 < b₀) :
    (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * rexp (-b₀ * ‖v‖ ^ 2)) =
      ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) * b₀ ^ (-((d : ℝ) / 2) - 1) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ rexp (-b * ‖v‖ ^ 2)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ -‖v‖ ^ 2 * rexp (-b * ‖v‖ ^ 2)
  have hint0 : Integrable (F b₀) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) hb₀ 0).congr
      (.of_forall fun v ↦ by dsimp only [F]; simp)
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ ^ 2 * rexp (-(b₀ / 2) * ‖v‖ ^ 2)) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by positivity : 0 < b₀ / 2) 1).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
        nlinarith [Real.exp_pos (-(b₀ / 2) * ‖v‖ ^ 2)])
  have hs : Set.Ioo (b₀ / 2) (2 * b₀) ∈ nhds b₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hd_int : HasDerivAt (fun b ↦ ∫ v, F b v) (∫ v, F' b₀ v) b₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
      hint0
      (Continuous.aestronglyMeasurable (by dsimp [F']; fun_prop))
      (.of_forall fun v b hb ↦ by
        dsimp only [F']
        rw [norm_mul, norm_neg, norm_pow, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hb.1, sq_nonneg ‖v‖])) (sq_nonneg _))
      hdom (.of_forall fun v b _ ↦ by
        simpa [F, F', mul_comm] using (((hasDerivAt_id b).neg.mul_const (‖v‖ ^ 2)).exp))).2
  have hd_eq : HasDerivAt (fun b ↦ ∫ v, F b v)
      (π ^ ((d : ℝ) / 2) * (-((d : ℝ) / 2) * b₀ ^ (-((d : ℝ) / 2) - 1))) b₀ := by
    have hpow : HasDerivAt (fun b : ℝ ↦ π ^ ((d : ℝ) / 2) * b ^ (-((d : ℝ) / 2)))
        (π ^ ((d : ℝ) / 2) * (-((d : ℝ) / 2) * b₀ ^ (-((d : ℝ) / 2) - 1))) b₀ :=
      (hasDerivAt_rpow_const (p := -((d : ℝ) / 2)) (Or.inl hb₀.ne')).const_mul _
    refine hpow.congr_of_eventuallyEq (Filter.eventually_of_mem hs fun b hb ↦ ?_)
    have hb_pos : 0 < b := by linarith [hb.1]
    have hg :=
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb_pos
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hg
    dsimp only [F]
    rw [hg, Real.div_rpow Real.pi_nonneg hb_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hb_pos.le]
  have heq : (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 * rexp (-b₀ * ‖v‖ ^ 2)) =
      -(∫ v, F' b₀ v) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [F']; ring
  rw [heq, hd_int.unique hd_eq]
  ring

/-- Fourth moment $\int \lVert v \rVert^4 \mathcal{M}(v)\, dv = d(d + 2)$ of
`standardMaxwellian`. -/
lemma integral_norm_pow_four_standardMaxwellian (d : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 4 * standardMaxwellian d v) =
      (d : ℝ) * ((d : ℝ) + 2) := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ ‖v‖ ^ 2 * rexp (-b * ‖v‖ ^ 2)
  let G' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun b v ↦ -‖v‖ ^ 4 * rexp (-b * ‖v‖ ^ 2)
  have hint_half : Integrable (G (1 / 2)) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 2) 1).mono'
      (Continuous.aestronglyMeasurable (by dsimp [G]; fun_prop)) (.of_forall fun v ↦ by
        dsimp only [G]
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * ‖v‖ ^ 2)])
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ ^ 4 * rexp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) volume :=
    (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by norm_num : (0 : ℝ) < 1 / 4) 2).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : ‖v‖ ^ 4 ≤ (1 + ‖v‖ ^ 2) ^ (2 : ℝ) := by
          norm_cast; nlinarith [sq_nonneg ‖v‖]
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  have hs : Set.Ioo (1 / 4 : ℝ) 1 ∈ nhds (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hd_int : HasDerivAt (fun b ↦ ∫ v, G b v) (∫ v, G' (1 / 2) v) (1 / 2) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by dsimp [G]; fun_prop))
      hint_half
      (Continuous.aestronglyMeasurable (by dsimp [G']; fun_prop))
      (.of_forall fun v b hb ↦ by
        dsimp only [G']
        rw [norm_mul, norm_neg, norm_pow, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hb.1, sq_nonneg ‖v‖]))
          (pow_nonneg (norm_nonneg v) 4))
      hdom (.of_forall fun v b _ ↦ by
        dsimp only [G, G']
        have hd1 : HasDerivAt (fun t ↦ rexp (-t * ‖v‖ ^ 2))
            (-‖v‖ ^ 2 * rexp (-b * ‖v‖ ^ 2)) b := by
          simpa [mul_comm] using (((hasDerivAt_id b).neg.mul_const (‖v‖ ^ 2)).exp)
        convert hd1.const_mul (‖v‖ ^ 2) using 1; ring)).2
  let C : ℝ := ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2)
  let p : ℝ := -((d : ℝ) / 2) - 1
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hd_eq : HasDerivAt (fun b ↦ ∫ v, G b v) (C * (p * (1 / 2 : ℝ) ^ (p - 1))) (1 / 2) :=
    ((hasDerivAt_rpow_const (p := p) (Or.inl h12)).const_mul C).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun b hb ↦
        integral_norm_sq_rexp_neg_mul_sq (by linarith [hb.1]))
  have hrew : (∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 4 * standardMaxwellian d v) =
      -(2 * π) ^ (-(d : ℝ) / 2) * ∫ v, G' (1 / 2) v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [G']
    rw [standardMaxwellian_apply, globalMaxwellian_apply]
    simp only [sub_zero, mul_one, one_mul]
    ring_nf
  have hpow1 : (1 / 2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ ((d : ℝ) / 2 + 2) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; dsimp only [p]; ring
  have hpow2 : (2 : ℝ) ^ ((d : ℝ) / 2 + 2) = 4 * (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_add (by norm_num), mul_comm ((2 : ℝ) ^ _)]; norm_num
  have hrpow :
      (2 * π) ^ (-(d : ℝ) / 2) * (π ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) = 1 := by
    have hmul : π ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = (2 * π) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow Real.pi_nonneg (by norm_num), mul_comm π 2]
    rw [hmul, ← Real.rpow_add (by positivity)]
    have h0 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  rw [hrew, hd_int.unique hd_eq, hpow1, hpow2]
  dsimp only [C, p]
  linear_combination (d : ℝ) * ((d : ℝ) + 2) * hrpow

end GaussianMoments

section CollisionInvariantsBasis

/-- Orthonormal $L^2(\mathbb{R}^d)$ collision-invariant basis
$\psi_0 = \sqrt{\mathcal{M}}$, $\psi_{i+1} = v_i \sqrt{\mathcal{M}}$,
$\psi_{d+1} = \frac{\lVert v \rVert^2 - d}{\sqrt{2d}} \sqrt{\mathcal{M}}$. -/
noncomputable def guoBasis (d : ℕ) (j : Fin (d + 2))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (if hj0 : j.1 = 0 then 1
   else if hjd : j.1 ≤ d then v ⟨j.1 - 1, by omega⟩
   else (‖v‖ ^ 2 - d) / Real.sqrt (2 * d)) * Real.sqrt (standardMaxwellian d v)

@[simp] lemma guoBasis_zero (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    guoBasis d 0 v = Real.sqrt (standardMaxwellian d v) := by
  simp [guoBasis]

lemma guoBasis_coord {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    guoBasis d ⟨i.1 + 1, by omega⟩ v = v i * Real.sqrt (standardMaxwellian d v) := by
  have hle : i.1 + 1 ≤ d := i.2
  simp [guoBasis, hle]

lemma guoBasis_energy (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    guoBasis d ⟨d + 1, by omega⟩ v =
      ((‖v‖ ^ 2 - d) / Real.sqrt (2 * d)) * Real.sqrt (standardMaxwellian d v) := by
  have h2 : ¬ (d + 1 ≤ d) := by omega
  simp [guoBasis, h2]

lemma measurable_guoBasis (d : ℕ) (j : Fin (d + 2)) :
    Measurable (guoBasis d j) := by
  refine Measurable.mul ?_ (contDiff_sqrt_standardMaxwellian d).continuous.measurable
  split_ifs
  · exact measurable_const
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _).measurable
  · exact ((continuous_norm.pow 2).sub continuous_const |>.div_const _).measurable

lemma guoBasis_abs_le (d : ℕ) (j : Fin (d + 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      |guoBasis d j v| ≤ C * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v) := by
  let c0 : ℝ := max 1 (1 / Real.sqrt (2 * d) * (1 + d))
  have hc0 : 0 < c0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c0, hc0, fun v ↦ ?_⟩
  have hMnn : 0 ≤ Real.sqrt (standardMaxwellian d v) := (sqrt_standardMaxwellian_pos v).le
  dsimp only [guoBasis]
  rw [abs_mul, abs_of_nonneg hMnn]
  refine mul_le_mul_of_nonneg_right ?_ hMnn
  split_ifs with hj0 hjd
  · rw [abs_one]
    have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg v])
    calc (1 : ℝ) ≤ c0 := le_max_left _ _
      _ ≤ c0 * (1 + ‖v‖) ^ 2 := le_mul_of_one_le_right hc0.le h1
  · have hle : |v ⟨j.1 - 1, by omega⟩| ≤ ‖v‖ := PiLp.norm_apply_le v _
    have h1 : ‖v‖ ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    calc |v ⟨j.1 - 1, by omega⟩| ≤ ‖v‖ := hle
      _ ≤ 1 * (1 + ‖v‖) ^ 2 := by linarith
      _ ≤ c0 * (1 + ‖v‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : |‖v‖ ^ 2 - d| ≤ (1 + d : ℝ) * (1 + ‖v‖) ^ 2 := by
      have hsub : |‖v‖ ^ 2 - (d : ℝ)| ≤ ‖v‖ ^ 2 + d :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) d]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (2 * (d : ℝ))) with h0 | hpos
    · rw [← h0, div_zero]
      exact mul_nonneg (by positivity) (sq_nonneg _)
    · rw [div_eq_inv_mul]
      calc (Real.sqrt (2 * d))⁻¹ * |‖v‖ ^ 2 - d|
          ≤ (Real.sqrt (2 * d))⁻¹ * ((1 + d : ℝ) * (1 + ‖v‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (1 / Real.sqrt (2 * d) * (1 + d)) * (1 + ‖v‖) ^ 2 := by ring
        _ ≤ c0 * (1 + ‖v‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

lemma guoNuMem_guoBasis {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j : Fin (d + 2)) :
    guoNuMem d γ b (guoBasis d j) := by
  obtain ⟨ν₀, ν₁, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  obtain ⟨C, hC₀, hC⟩ := guoBasis_abs_le d j
  refine ⟨(measurable_guoBasis d j).aestronglyMeasurable, ?_⟩
  have hwt : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (ν₁ * C ^ 2 * 2 ^ (5 : ℝ)) *
        ((1 + ‖v‖ ^ 2) ^ (5 : ℝ) * standardMaxwellian d v)) volume :=
    (integrable_rpow_norm_standardMaxwellian d 5).const_mul (ν₁ * C ^ 2 * 2 ^ (5 : ℝ))
  refine hwt.mono' (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.mul
    ((measurable_guoBasis d j).pow_const 2)).aestronglyMeasurable) (.of_forall fun v ↦ ?_)
  have hν_nn : 0 ≤ guoCollisionFreq d γ b v := by
    have := (hbd v).1
    nlinarith [Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg v)) γ]
  rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
  have hν₁ : 0 ≤ ν₁ := by
    have := hbd 0
    have hr : (0 : ℝ) ≤ (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ γ := by positivity
    nlinarith
  have h1 : guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) := by
    have hpow : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
    rw [Real.rpow_one] at hpow
    exact (hbd v).2.trans (mul_le_mul_of_nonneg_left hpow hν₁)
  have h2 : (guoBasis d j v) ^ 2 ≤ C ^ 2 * (1 + ‖v‖) ^ 4 * standardMaxwellian d v := by
    rw [← sq_abs]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hC v) 2
    have hMnn : 0 ≤ standardMaxwellian d v :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    calc |guoBasis d j v| ^ 2
        ≤ (C * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) ^ 2 := hs
      _ = C ^ 2 * (1 + ‖v‖) ^ 4 * (Real.sqrt (standardMaxwellian d v)) ^ 2 := by ring
      _ = C ^ 2 * (1 + ‖v‖) ^ 4 * standardMaxwellian d v := by rw [Real.sq_sqrt hMnn]
  have h5nat : (1 + ‖v‖) ^ 5 ≤ 2 ^ 5 * (1 + ‖v‖ ^ 2) ^ 5 := by
    have hlin : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
    calc (1 + ‖v‖) ^ 5 ≤ (2 * (1 + ‖v‖ ^ 2)) ^ 5 := pow_le_pow_left₀ (by positivity) hlin 5
      _ = 2 ^ 5 * (1 + ‖v‖ ^ 2) ^ 5 := by ring
  have h5 : (1 + ‖v‖) ^ 5 ≤ 2 ^ (5 : ℝ) * (1 + ‖v‖ ^ 2) ^ (5 : ℝ) := by
    simpa using h5nat
  have hMnn : 0 ≤ standardMaxwellian d v :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  calc guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2
      ≤ (ν₁ * (1 + ‖v‖)) * (C ^ 2 * (1 + ‖v‖) ^ 4 * standardMaxwellian d v) :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))
    _ = ν₁ * C ^ 2 * ((1 + ‖v‖) ^ 5 * standardMaxwellian d v) := by ring
    _ ≤ ν₁ * C ^ 2 *
          (2 ^ (5 : ℝ) * (1 + ‖v‖ ^ 2) ^ (5 : ℝ) * standardMaxwellian d v) := by
        gcongr
    _ = (ν₁ * C ^ 2 * 2 ^ (5 : ℝ)) *
          ((1 + ‖v‖ ^ 2) ^ (5 : ℝ) * standardMaxwellian d v) := by
        ring

private lemma integral_guoBasis_zero_energy (d : ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoBasis d 0 v * guoBasis d ⟨d + 1, by omega⟩ v) = 0 := by
  have heq : (fun v ↦ guoBasis d 0 v * guoBasis d ⟨d + 1, by omega⟩ v) =
      fun v ↦ (Real.sqrt (2 * d))⁻¹ * (‖v‖ ^ 2 * standardMaxwellian d v -
        (d : ℝ) * standardMaxwellian d v) := funext fun v ↦ by
    have hM : Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) =
        standardMaxwellian d v :=
      Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    rw [guoBasis_zero, guoBasis_energy, ← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, hM]
    ring
  rw [heq, integral_const_mul, integral_sub
    (integrable_poly_mul_standardMaxwellian 1 (C := 1) (continuous_norm.measurable.pow_const 2)
      fun v ↦ by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    ((integrable_standardMaxwellian d).const_mul _),
    integral_norm_sq_standardMaxwellian, integral_const_mul, integral_standardMaxwellian]
  ring

private lemma integral_guoBasis_coord_energy {d : ℕ} (i : Fin d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      guoBasis d ⟨i.1 + 1, by omega⟩ v * guoBasis d ⟨d + 1, by omega⟩ v) = 0 := by
  have heq : (fun v ↦
        guoBasis d ⟨i.1 + 1, by omega⟩ v * guoBasis d ⟨d + 1, by omega⟩ v) =
      fun v ↦ (Real.sqrt (2 * d))⁻¹ * (v i * ‖v‖ ^ 2 * standardMaxwellian d v -
        (d : ℝ) * (v i * standardMaxwellian d v)) := funext fun v ↦ by
    have hM : Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) =
        standardMaxwellian d v :=
      Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    rw [guoBasis_coord, guoBasis_energy]
    calc (v i * Real.sqrt (standardMaxwellian d v)) *
          ((‖v‖ ^ 2 - d) / Real.sqrt (2 * d) * Real.sqrt (standardMaxwellian d v))
        = (Real.sqrt (2 * d))⁻¹ * (v i * (‖v‖ ^ 2 - d)) *
            (Real.sqrt (standardMaxwellian d v) *
              Real.sqrt (standardMaxwellian d v)) := by ring
      _ = _ := by rw [hM]; ring
  have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      v i * ‖v‖ ^ 2 * standardMaxwellian d v) volume :=
    integrable_poly_mul_standardMaxwellian 2 (C := 1)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.mul
        (continuous_norm.measurable.pow_const 2)) fun v ↦ by
      have hle : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      have h3 : ‖v‖ ^ 3 ≤ (1 + ‖v‖ ^ 2) ^ 2 := by
        nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
      calc |v i| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = ‖v‖ ^ 3 := by ring
        _ ≤ 1 * (1 + ‖v‖ ^ 2) ^ 2 := by linarith
  have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * (v i * standardMaxwellian d v)) volume :=
    (integrable_poly_mul_standardMaxwellian 1 (C := 1)
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable fun v ↦ by
      have hle : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
      nlinarith [sq_nonneg (‖v‖ - 1)]).const_mul _
  rw [heq, integral_const_mul, integral_sub hint1 hint2,
    integral_coord_mul_norm_sq_standardMaxwellian, integral_const_mul,
    integral_coord_standardMaxwellian]
  ring

/-- Orthonormality of the collision-invariant basis `guoBasis`. -/
lemma integral_guoBasis_mul_eq {d : ℕ} (hd : 2 ≤ d) (j k : Fin (d + 2)) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoBasis d j v * guoBasis d k v) =
      if j = k then 1 else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_sq : ∀ v : EuclideanSpace ℝ (Fin d),
      Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v) =
        standardMaxwellian d v := fun v ↦
    Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  have hzero : j.1 = 0 ∨ j.1 ≤ d ∧ 1 ≤ j.1 ∨ j.1 = d + 1 := by omega
  have hkzero : k.1 = 0 ∨ k.1 ≤ d ∧ 1 ≤ k.1 ∨ k.1 = d + 1 := by omega
  rcases hzero with hj0 | ⟨hj1, hj2⟩ | hjd <;> rcases hkzero with hk0 | ⟨hk1, hk2⟩ | hkd
  · have hjk : j = k := Fin.ext (by omega)
    simp only [hjk, ↓reduceIte]
    have hk_eq : k = 0 := Fin.ext hk0
    simp only [hk_eq]
    have heq : (fun v ↦ guoBasis d 0 v * guoBasis d 0 v) = standardMaxwellian d :=
      funext fun v ↦ by rw [guoBasis_zero, hM_sq]
    rw [heq, integral_standardMaxwellian]
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    let i : Fin d := ⟨k.1 - 1, by omega⟩
    have hj_eq : j = 0 := Fin.ext hj0
    have hk_eq : k = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    simp only [hj_eq, hk_eq]
    have heq : (fun v ↦ guoBasis d 0 v * guoBasis d ⟨i.1 + 1, by omega⟩ v) =
        fun v ↦ v i * standardMaxwellian d v := funext fun v ↦ by
      rw [guoBasis_zero, guoBasis_coord]
      calc Real.sqrt (standardMaxwellian d v) * (v i * Real.sqrt (standardMaxwellian d v))
          = v i * (Real.sqrt (standardMaxwellian d v) *
              Real.sqrt (standardMaxwellian d v)) := by ring
        _ = v i * standardMaxwellian d v := by rw [hM_sq]
    rw [heq, integral_coord_standardMaxwellian]
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    have hj_eq : j = 0 := Fin.ext hj0
    have hk_eq : k = ⟨d + 1, by omega⟩ := Fin.ext hkd
    simp only [hj_eq, hk_eq]
    exact integral_guoBasis_zero_energy d
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    let i : Fin d := ⟨j.1 - 1, by omega⟩
    have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hk_eq : k = 0 := Fin.ext hk0
    simp only [hj_eq, hk_eq]
    have heq : (fun v ↦ guoBasis d ⟨i.1 + 1, by omega⟩ v * guoBasis d 0 v) =
        fun v ↦ v i * standardMaxwellian d v := funext fun v ↦ by
      rw [guoBasis_zero, guoBasis_coord, mul_assoc, hM_sq]
    rw [heq, integral_coord_standardMaxwellian]
  · let i₁ : Fin d := ⟨j.1 - 1, by omega⟩
    let i₂ : Fin d := ⟨k.1 - 1, by omega⟩
    have hj_eq : j = ⟨i₁.1 + 1, by omega⟩ := Fin.ext (by simp [i₁]; omega)
    have hk_eq : k = ⟨i₂.1 + 1, by omega⟩ := Fin.ext (by simp [i₂]; omega)
    have hiff : j = k ↔ i₁ = i₂ := by simp only [Fin.ext_iff, i₁, i₂]; omega
    have heq : (fun v ↦ guoBasis d ⟨i₁.1 + 1, by omega⟩ v *
          guoBasis d ⟨i₂.1 + 1, by omega⟩ v) =
        fun v ↦ v i₁ * v i₂ * standardMaxwellian d v := funext fun v ↦ by
      rw [guoBasis_coord, guoBasis_coord]
      calc (v i₁ * Real.sqrt (standardMaxwellian d v)) *
            (v i₂ * Real.sqrt (standardMaxwellian d v))
          = v i₁ * v i₂ * (Real.sqrt (standardMaxwellian d v) *
              Real.sqrt (standardMaxwellian d v)) := by ring
        _ = v i₁ * v i₂ * standardMaxwellian d v := by rw [hM_sq]
    have hmain : (∫ v : EuclideanSpace ℝ (Fin d),
        guoBasis d ⟨i₁.1 + 1, by omega⟩ v * guoBasis d ⟨i₂.1 + 1, by omega⟩ v) =
        if j = k then 1 else 0 := by
      rw [heq, integral_coord_mul_coord_standardMaxwellian]
      simp only [hiff]
    simpa only [← hj_eq, ← hk_eq] using hmain
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    let i : Fin d := ⟨j.1 - 1, by omega⟩
    have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hk_eq : k = ⟨d + 1, by omega⟩ := Fin.ext hkd
    simp only [hj_eq, hk_eq]
    exact integral_guoBasis_coord_energy i
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    have hj_eq : j = ⟨d + 1, by omega⟩ := Fin.ext hjd
    have hk_eq : k = 0 := Fin.ext hk0
    simp only [hj_eq, hk_eq]
    simp_rw [mul_comm (guoBasis d ⟨d + 1, by omega⟩ _)]
    exact integral_guoBasis_zero_energy d
  · have hne : j ≠ k := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    let i : Fin d := ⟨k.1 - 1, by omega⟩
    have hj_eq : j = ⟨d + 1, by omega⟩ := Fin.ext hjd
    have hk_eq : k = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    simp only [hj_eq, hk_eq]
    simp_rw [mul_comm (guoBasis d ⟨d + 1, by omega⟩ _)]
    exact integral_guoBasis_coord_energy i
  · have hjk : j = k := Fin.ext (by omega)
    simp only [hjk, ↓reduceIte]
    have hk_eq : k = ⟨d + 1, by omega⟩ := Fin.ext hkd
    simp only [hk_eq]
    have hsq_c : (Real.sqrt (2 * d)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
    have heq : (fun v ↦ guoBasis d ⟨d + 1, by omega⟩ v *
          guoBasis d ⟨d + 1, by omega⟩ v) =
        fun v ↦ (2 * (d : ℝ))⁻¹ * (‖v‖ ^ 4 * standardMaxwellian d v -
          (2 * d * (‖v‖ ^ 2 * standardMaxwellian d v) -
            d ^ 2 * standardMaxwellian d v)) :=
      funext fun v ↦ by
        rw [guoBasis_energy]
        calc ((‖v‖ ^ 2 - d) / Real.sqrt (2 * d) * Real.sqrt (standardMaxwellian d v)) *
              ((‖v‖ ^ 2 - d) / Real.sqrt (2 * d) * Real.sqrt (standardMaxwellian d v))
            = ((‖v‖ ^ 2 - d) ^ 2 / (Real.sqrt (2 * d)) ^ 2) *
                (Real.sqrt (standardMaxwellian d v) *
                  Real.sqrt (standardMaxwellian d v)) := by ring
          _ = _ := by rw [hsq_c, hM_sq]; ring
    have hint4 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ‖v‖ ^ 4 * standardMaxwellian d v) volume :=
      integrable_poly_mul_standardMaxwellian 2 (C := 1) (continuous_norm.measurable.pow_const 4)
        fun v ↦ by
          rw [abs_of_nonneg (pow_nonneg (norm_nonneg v) 4)]
          nlinarith [sq_nonneg ‖v‖]
    have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        2 * (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v)) volume :=
      (integrable_poly_mul_standardMaxwellian 1 (C := 1) (continuous_norm.measurable.pow_const 2)
        fun v ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; linarith).const_mul _
    have hint0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (d : ℝ) ^ 2 * standardMaxwellian d v) volume :=
      (integrable_standardMaxwellian d).const_mul _
    have hsub2 : (∫ v : EuclideanSpace ℝ (Fin d),
          2 * (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v) -
            (d : ℝ) ^ 2 * standardMaxwellian d v) =
        2 * (d : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 * 1 := by
      rw [integral_sub hint2 hint0, integral_const_mul, integral_norm_sq_standardMaxwellian,
        integral_const_mul, integral_standardMaxwellian]
    have hsub20 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          2 * (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v) -
            (d : ℝ) ^ 2 * standardMaxwellian d v) volume := hint2.sub hint0
    have hsub4 : (∫ v : EuclideanSpace ℝ (Fin d),
          ‖v‖ ^ 4 * standardMaxwellian d v -
            (2 * (d : ℝ) * (‖v‖ ^ 2 * standardMaxwellian d v) -
              (d : ℝ) ^ 2 * standardMaxwellian d v)) =
        (d : ℝ) * ((d : ℝ) + 2) - (2 * (d : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 * 1) := by
      rw [integral_sub hint4 hsub20, integral_norm_pow_four_standardMaxwellian, hsub2]
    rw [heq, integral_const_mul, hsub4]
    field_simp [hd0]
    ring

/-- Macroscopic hydrodynamic projection $P h = \sum_{j=0}^{d+1} \langle h, \psi_j \rangle \psi_j$
onto the $(d+2)$-dimensional kernel of the linearized Boltzmann operator $L$. -/
noncomputable def guoMacroProj (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (d + 2), (∫ w : EuclideanSpace ℝ (Fin d), h w * guoBasis d j w) * guoBasis d j v

@[simp] lemma guoMacroProj_zero (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    guoMacroProj d 0 v = 0 := by
  simp [guoMacroProj]

lemma guoMacroProj_smul (d : ℕ) (c : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoMacroProj d (c • h) v = c * guoMacroProj d h v := by
  simp only [guoMacroProj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun w ↦ (c * h w) * guoBasis d j w) =
      fun w ↦ c * (h w * guoBasis d j w) := funext fun w ↦ by ring
  rw [heq, integral_const_mul, mul_assoc]

private lemma guoNuMem_sum_guoBasis {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (s : Finset (Fin (d + 2))) :
    guoNuMem d γ b (fun v ↦ ∑ j ∈ s,
      (∫ w : EuclideanSpace ℝ (Fin d), h w * guoBasis d j w) * guoBasis d j v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aestronglyMeasurable_const, ?_⟩
    simp
  | @insert a s has ih =>
    have heq : (fun v ↦ ∑ j ∈ insert a s,
          (∫ w, h w * guoBasis d j w) * guoBasis d j v) =
        ((∫ w, h w * guoBasis d a w) • guoBasis d a) +
          fun v ↦ ∑ j ∈ s, (∫ w, h w * guoBasis d j w) * guoBasis d j v := by
      ext v; rw [Finset.sum_insert has]; rfl
    rw [heq]
    exact ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb a).smul _).add hd hγ₀ hγ₁ hb ih

lemma guoNuMem_guoMacroProj {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoNuMem d γ b (guoMacroProj d h) :=
  guoNuMem_sum_guoBasis hd hγ₀ hγ₁ hb h Finset.univ

lemma guoMacroProj_congr {d : ℕ} {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hae : g =ᵐ[volume] h)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoMacroProj d g v = guoMacroProj d h v := by
  dsimp only [guoMacroProj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact integral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw])

lemma guoMacroProj_guoBasis {d : ℕ} (hd : 2 ≤ d) (k : Fin (d + 2))
    (v : EuclideanSpace ℝ (Fin d)) :
    guoMacroProj d (guoBasis d k) v = guoBasis d k v := by
  dsimp only [guoMacroProj]
  have heq : (fun j : Fin (d + 2) ↦
        (∫ w : EuclideanSpace ℝ (Fin d), guoBasis d k w * guoBasis d j w) * guoBasis d j v) =
      fun j ↦ if k = j then guoBasis d k v else 0 := by
    ext j
    rw [integral_guoBasis_mul_eq hd k j]
    split_ifs with h1
    · subst h1; ring
    · ring
  simp [heq]

private lemma measurable_div_standardMaxwellian (d : ℕ) (j k : Fin (d + 2)) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoBasis d j v * guoBasis d k v) / standardMaxwellian d v) :=
  ((measurable_guoBasis d j).mul (measurable_guoBasis d k)).div
    (contDiff_standardMaxwellian d).continuous.measurable

private lemma integrable_guoBasis_mul_guoBasis (d : ℕ) (j k : Fin (d + 2)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoBasis d j v * guoBasis d k v) volume := by
  obtain ⟨Cj, hCj0, hCj⟩ := guoBasis_abs_le d j
  obtain ⟨Ck, hCk0, hCk⟩ := guoBasis_abs_le d k
  have hm := measurable_div_standardMaxwellian d j k
  refine (integrable_poly_mul_standardMaxwellian 2 (C := 4 * Cj * Ck) hm fun v ↦ ?_).congr
    (.of_forall fun v ↦ ?_)
  · have hMnn : 0 ≤ standardMaxwellian d v :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    have hMpos : 0 < standardMaxwellian d v := globalMaxwellian_pos (u := 0) one_pos one_pos v
    have h4 : (1 + ‖v‖) ^ 4 ≤ 4 * (1 + ‖v‖ ^ 2) ^ 2 := by
      have h1 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
      calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + ‖v‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (1 + ‖v‖ ^ 2) ^ 2 := by ring
    rw [abs_div, abs_mul, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |guoBasis d j v| * |guoBasis d k v|
        ≤ (Cj * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) *
            (Ck * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) :=
          mul_le_mul (hCj v) (hCk v) (abs_nonneg _) (by positivity)
      _ = Cj * Ck * (1 + ‖v‖) ^ 4 *
            (Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v)) := by ring
      _ = Cj * Ck * (1 + ‖v‖) ^ 4 * standardMaxwellian d v := by rw [Real.mul_self_sqrt hMnn]
      _ ≤ Cj * Ck * (4 * (1 + ‖v‖ ^ 2) ^ 2) * standardMaxwellian d v := by gcongr
      _ = 4 * Cj * Ck * (1 + ‖v‖ ^ 2) ^ 2 * standardMaxwellian d v := by ring
  · have hMpos : 0 < standardMaxwellian d v := globalMaxwellian_pos (u := 0) one_pos one_pos v
    exact div_mul_cancel₀ _ hMpos.ne'

lemma integral_guoMacroProj_mul_guoBasis {d : ℕ} (hd : 2 ≤ d)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin (d + 2)) :
    (∫ v : EuclideanSpace ℝ (Fin d), guoMacroProj d h v * guoBasis d k v) =
      ∫ v : EuclideanSpace ℝ (Fin d), h v * guoBasis d k v := by
  have hint : ∀ j : Fin (d + 2),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ((∫ w, h w * guoBasis d j w) * guoBasis d j v) * guoBasis d k v) volume := fun j ↦ by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
          ((∫ w, h w * guoBasis d j w) * guoBasis d j v) * guoBasis d k v) =
        fun v ↦ (∫ w, h w * guoBasis d j w) * (guoBasis d j v * guoBasis d k v) :=
      funext fun v ↦ by ring
    rw [heq]
    exact (integrable_guoBasis_mul_guoBasis d j k).const_mul _
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ guoMacroProj d h v * guoBasis d k v) =
      fun v ↦ ∑ j : Fin (d + 2),
        ((∫ w, h w * guoBasis d j w) * guoBasis d j v) * guoBasis d k v :=
    funext fun v ↦ by dsimp only [guoMacroProj]; rw [Finset.sum_mul]
  rw [heq, integral_finset_sum_fun Finset.univ fun j _ ↦ hint j]
  have hterm : ∀ j : Fin (d + 2),
      (∫ v, ((∫ w, h w * guoBasis d j w) * guoBasis d j v) * guoBasis d k v) =
        if j = k then ∫ w, h w * guoBasis d k w else 0 := fun j ↦ by
    have hmul : (fun v ↦ ((∫ w, h w * guoBasis d j w) * guoBasis d j v) * guoBasis d k v) =
        fun v ↦ (∫ w, h w * guoBasis d j w) * (guoBasis d j v * guoBasis d k v) :=
      funext fun v ↦ by ring
    rw [hmul, integral_const_mul, integral_guoBasis_mul_eq hd j k]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  simp [hterm]

lemma integral_sub_guoMacroProj_mul_guoMacroProj {d : ℕ} (hd : 2 ≤ d)
    {h g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_int : ∀ j : Fin (d + 2), Integrable (fun v ↦ h v * guoBasis d j v) volume) :
    (∫ v : EuclideanSpace ℝ (Fin d), (h v - guoMacroProj d h v) * guoMacroProj d g v) = 0 := by
  have hproj_int : ∀ j : Fin (d + 2),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoMacroProj d h v * guoBasis d j v)
        volume := fun j ↦ by
    have hproj : (fun v ↦ guoMacroProj d h v * guoBasis d j v) =
        fun v ↦ ∑ k : Fin (d + 2),
          (∫ w, h w * guoBasis d k w) * (guoBasis d k v * guoBasis d j v) :=
      funext fun v ↦ by
        dsimp only [guoMacroProj]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hproj]
    exact integrable_finset_sum_fun Finset.univ fun k _ ↦
      (integrable_guoBasis_mul_guoBasis d k j).const_mul _
  have hint : ∀ j : Fin (d + 2), Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (h v - guoMacroProj d h v) * ((∫ w, g w * guoBasis d j w) * guoBasis d j v)) volume :=
    fun j ↦ by
      have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
            (h v - guoMacroProj d h v) * ((∫ w, g w * guoBasis d j w) * guoBasis d j v)) =
          fun v ↦ (∫ w, g w * guoBasis d j w) *
            (h v * guoBasis d j v - guoMacroProj d h v * guoBasis d j v) :=
        funext fun v ↦ by ring
      rw [heq]
      exact ((hh_int j).sub (hproj_int j)).const_mul _
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (h v - guoMacroProj d h v) * guoMacroProj d g v) =
      fun v ↦ ∑ j : Fin (d + 2),
        (h v - guoMacroProj d h v) * ((∫ w, g w * guoBasis d j w) * guoBasis d j v) :=
    funext fun v ↦ by dsimp only [guoMacroProj]; rw [Finset.mul_sum]
  rw [heq, integral_finset_sum_fun Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hmul : (fun v ↦ (h v - guoMacroProj d h v) *
        ((∫ w, g w * guoBasis d j w) * guoBasis d j v)) =
      fun v ↦ (∫ w, g w * guoBasis d j w) *
        (h v * guoBasis d j v - guoMacroProj d h v * guoBasis d j v) :=
    funext fun v ↦ by ring
  rw [hmul, integral_const_mul, integral_sub (hh_int j) (hproj_int j),
    integral_guoMacroProj_mul_guoBasis hd h j, sub_self, mul_zero]

lemma guoLinearL_collisionInvariant_eq_zero {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_bd : ∀ v, |φ v| ≤ C * (1 + ‖v‖) ^ 2)
    (hφ_inv : ∀ v vStar uω : EuclideanSpace ℝ (Fin d), ‖uω‖ = 1 →
      φ (elasticPostVel v vStar uω) + φ (elasticPostVelStar v vStar uω) - φ v - φ vStar = 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b (fun w ↦ φ w * Real.sqrt (standardMaxwellian d w)) v = 0 := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ φ w * Real.sqrt (standardMaxwellian d w)
  obtain ⟨C0, hC0, hdec⟩ := exists_poly_decay_sqrt_standardMaxwellian d 2
  have hM : ∀ w, |h w| ≤ (|C| + 1) * C0 := fun w ↦ by
    have hMnn : 0 ≤ Real.sqrt (standardMaxwellian d w) := (sqrt_standardMaxwellian_pos w).le
    rw [abs_mul, abs_of_nonneg hMnn]
    have h1 := hφ_bd w
    have h2 : C ≤ |C| + 1 := le_trans (le_abs_self C) (by linarith)
    calc |φ w| * Real.sqrt (standardMaxwellian d w)
        ≤ ((|C| + 1) * (1 + ‖w‖) ^ 2) * Real.sqrt (standardMaxwellian d w) :=
          mul_le_mul_of_nonneg_right
            (h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) hMnn
      _ = (|C| + 1) * ((1 + ‖w‖) ^ 2 * Real.sqrt (standardMaxwellian d w)) := by ring
      _ ≤ (|C| + 1) * C0 := mul_le_mul_of_nonneg_left (hdec w) (by positivity)
  set M : ℝ := (|C| + 1) * C0
  have hMnn : 0 ≤ M := by positivity
  have hh_meas : Measurable h :=
    hφ_meas.mul (contDiff_sqrt_standardMaxwellian d).continuous.measurable
  let B := gradCutoffKernel (d := d) γ (symCutoffProfile b)
  let D := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 *
      (φ (elasticPostVel v p.1 p.2) + φ (elasticPostVelStar v p.1 p.2) - φ v - φ p.1)
  have hD_ae : D =ᵐ[volume.prod (sphereSurfaceMeasure d)] 0 := by
    filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp
    dsimp only [D, Pi.zero_apply]
    rw [hφ_inv v p.1 p.2 hp, mul_zero]
  have hbase := integrable_gradCutoffKernel_mul_sqrt_maxwellian hd hγ₀ hγ₁ hb v
  have hB_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      B (v - p.1) p.2) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
        ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
    exact hm1.mul hm2
  let T1 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) * h (elasticPostVel v p.1 p.2)
  let T2 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      h (elasticPostVelStar v p.1 p.2)
  let T3 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * standardMaxwellian d p.1 * h v
  let T4 := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) *
      Real.sqrt (standardMaxwellian d p.1) * h p.1
  have hpost1_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) :=
    (by simp only [elasticPostVel_apply]; fun_prop :
      Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2).measurable
  have hpost2_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) :=
    (by simp only [elasticPostVelStar_apply]; fun_prop :
      Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2).measurable
  have hT1_int : Integrable T1 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable T1 :=
      ((hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpost2_meas)).mul
        (hh_meas.comp hpost1_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            |h (elasticPostVel v p.1 p.2)|
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * 1 * M := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hM _
      _ = M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hT2_int : Integrable T2 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable T2 :=
      ((hB_meas.mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpost1_meas)).mul
        (hh_meas.comp hpost2_meas)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos _).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            |h (elasticPostVelStar v p.1 p.2)|
        ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * 1 * M := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hM _
      _ = M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hT3_int : Integrable T3 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable T3 :=
      (hB_meas.mul ((contDiff_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul measurable_const
    refine (hbase.const_mul |h v|).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    have hMnn1 : 0 ≤ standardMaxwellian d p.1 :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hBnn, Real.norm_of_nonneg hMnn1, Real.norm_eq_abs]
    have hsq : standardMaxwellian d p.1 =
        Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.1) :=
      (Real.mul_self_sqrt hMnn1).symm
    calc B (v - p.1) p.2 * standardMaxwellian d p.1 * |h v|
        = B (v - p.1) p.2 * (Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d p.1)) * |h v| := by
          conv_lhs => rw [hsq]
      _ = B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d p.1) * |h v| := by ring
      _ ≤ B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1) * 1 * |h v| := by
          gcongr; exact sqrt_standardMaxwellian_le_one _
      _ = |h v| * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hT4_int : Integrable T4 (volume.prod (sphereSurfaceMeasure d)) := by
    have hm : Measurable T4 :=
      ((hB_meas.mul measurable_const).mul ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        continuous_fst).measurable).mul (hh_meas.comp continuous_fst.measurable)
    refine (hbase.const_mul M).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hBnn : 0 ≤ B (v - p.1) p.2 :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hBnn,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos v).le,
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos p.1).le, Real.norm_eq_abs]
    calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) *
          Real.sqrt (standardMaxwellian d p.1) * |h p.1|
        ≤ B (v - p.1) p.2 * 1 * Real.sqrt (standardMaxwellian d p.1) * M := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hM _
      _ = M * (B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d p.1)) := by ring
  have hD_split :
      D =ᵐ[volume.prod (sphereSurfaceMeasure d)] fun p ↦ T1 p + T2 p - T3 p - T4 p := by
    filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp2
    have hsbal := sqrt_standardMaxwellian_mul_elasticPostVel v p.1 hp2
    have hMp : Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.1) =
        standardMaxwellian d p.1 :=
      Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
    have hM1 : Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 =
        Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
          Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) := by
      calc Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1
          = Real.sqrt (standardMaxwellian d p.1) *
              (Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d p.1)) := by
            conv_lhs => rw [← hMp]
            ring
        _ = Real.sqrt (standardMaxwellian d p.1) *
              (Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
                Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))) := by
            rw [← hsbal]
        _ = _ := by ring
    have hT12 : B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 *
          (φ (elasticPostVel v p.1 p.2) + φ (elasticPostVelStar v p.1 p.2)) =
        T1 p + T2 p := by
      dsimp only [T1, T2, h]
      calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 *
            (φ (elasticPostVel v p.1 p.2) + φ (elasticPostVelStar v p.1 p.2))
          = B (v - p.1) p.2 * (Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1) *
              (φ (elasticPostVel v p.1 p.2) + φ (elasticPostVelStar v p.1 p.2)) := by ring
        _ = B (v - p.1) p.2 * (Real.sqrt (standardMaxwellian d p.1) *
              Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
              Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2))) *
              (φ (elasticPostVel v p.1 p.2) + φ (elasticPostVelStar v p.1 p.2)) := by rw [hM1]
        _ = _ := by ring
    have hT34 : B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 *
          (φ v + φ p.1) = T3 p + T4 p := by
      dsimp only [T3, T4, h]
      calc B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) * standardMaxwellian d p.1 *
            (φ v + φ p.1)
          = B (v - p.1) p.2 * standardMaxwellian d p.1 *
                (φ v * Real.sqrt (standardMaxwellian d v)) +
            B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) *
              standardMaxwellian d p.1 * φ p.1 := by ring
        _ = B (v - p.1) p.2 * standardMaxwellian d p.1 *
                (φ v * Real.sqrt (standardMaxwellian d v)) +
            B (v - p.1) p.2 * Real.sqrt (standardMaxwellian d v) *
              (Real.sqrt (standardMaxwellian d p.1) *
                Real.sqrt (standardMaxwellian d p.1)) * φ p.1 := by
              conv_lhs => rhs; rw [← hMp]
        _ = _ := by ring
    dsimp only [D]
    linear_combination hT12 - hT34
  have hint_D0 : (∫ p, D p ∂(volume.prod (sphereSurfaceMeasure d))) = 0 := by
    rw [integral_congr_ae hD_ae]
    simp
  have hint_D1 : (∫ p, D p ∂(volume.prod (sphereSurfaceMeasure d))) =
      ∫ p, T1 p ∂(volume.prod (sphereSurfaceMeasure d)) +
        ∫ p, T2 p ∂(volume.prod (sphereSurfaceMeasure d)) -
        ∫ p, T3 p ∂(volume.prod (sphereSurfaceMeasure d)) -
        ∫ p, T4 p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    have h12 : Integrable (fun p ↦ T1 p + T2 p) (volume.prod (sphereSurfaceMeasure d)) :=
      hT1_int.add hT2_int
    have h123 : Integrable (fun p ↦ T1 p + T2 p - T3 p) (volume.prod (sphereSurfaceMeasure d)) :=
      h12.sub hT3_int
    rw [integral_congr_ae hD_split, integral_sub h123 hT4_int, integral_sub h12 hT3_int,
      integral_add hT1_int hT2_int]
  have hT1_eq :
      (∫ p, T1 p ∂(volume.prod (sphereSurfaceMeasure d))) = guoLinearK2Gain d γ b h v := by
    rw [integral_prod _ hT1_int]; rfl
  have hT2_eq :
      (∫ p, T2 p ∂(volume.prod (sphereSurfaceMeasure d))) = guoLinearK2Star d γ b h v := by
    rw [integral_prod _ hT2_int]; rfl
  have hT3_eq : (∫ p, T3 p ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoCollisionFreq d γ b v * h v := by
    rw [integral_prod _ hT3_int]
    have h_in : (fun vStar ↦ ∫ uω, T3 (vStar, uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦
          gradCutoffConst d b * (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) * h v := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      simp only [T3]
      rw [integral_mul_const, integral_mul_const,
        show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral B (v - vStar) from rfl,
        (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
      ring
    rw [integral_congr_ae h_in, integral_mul_const, integral_const_mul, guoCollisionFreq_def]
  have hT4_eq :
      (∫ p, T4 p ∂(volume.prod (sphereSurfaceMeasure d))) = guoLinearK1 d γ b h v := by
    rw [integral_prod _ hT4_int]
    have h_in : (fun vStar ↦ ∫ uω, T4 (vStar, uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) *
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      simp only [T4]
      rw [integral_mul_const, integral_mul_const, integral_mul_const,
        show (∫ uω, B (v - vStar) uω ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral B (v - vStar) from rfl,
        (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
      ring
    rw [integral_congr_ae h_in, integral_const_mul, guoLinearK1_def]
  rw [hint_D0, hT1_eq, hT2_eq, hT3_eq, hT4_eq] at hint_D1
  rw [guoLinearL_def, guoLinearK_def]
  linarith

lemma guoLinearL_guoBasis_eq_zero {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j : Fin (d + 2))
    (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearL d γ b (guoBasis d j) v = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    if hj0 : j.1 = 0 then 1
    else if hjd : j.1 ≤ d then w ⟨j.1 - 1, by omega⟩
    else (‖w‖ ^ 2 - d) / Real.sqrt (2 * d)
  have hφ_meas : Measurable φ := by
    dsimp only [φ]
    split_ifs
    · exact measurable_const
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _).measurable
    · exact ((continuous_norm.pow 2).sub continuous_const |>.div_const _).measurable
  have hφ_bd : ∀ w, |φ w| ≤ max 1 (1 / Real.sqrt (2 * d) * (1 + d)) * (1 + ‖w‖) ^ 2 := by
    intro w
    let c0 : ℝ := max 1 (1 / Real.sqrt (2 * d) * (1 + d))
    have hc0 : 0 < c0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [φ]
    split_ifs with hj0 hjd
    · rw [abs_one]
      have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg w])
      calc (1 : ℝ) ≤ c0 := le_max_left _ _
        _ ≤ c0 * (1 + ‖w‖) ^ 2 := le_mul_of_one_le_right hc0.le h1
    · have hle : |w ⟨j.1 - 1, by omega⟩| ≤ ‖w‖ := PiLp.norm_apply_le w _
      have h1 : ‖w‖ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
      calc |w ⟨j.1 - 1, by omega⟩| ≤ ‖w‖ := hle
        _ ≤ 1 * (1 + ‖w‖) ^ 2 := by linarith
        _ ≤ c0 * (1 + ‖w‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : |‖w‖ ^ 2 - (d : ℝ)| ≤ (1 + d : ℝ) * (1 + ‖w‖) ^ 2 := by
        have hsub : |‖w‖ ^ 2 - (d : ℝ)| ≤ ‖w‖ ^ 2 + d :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)])
        nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) d]
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (2 * (d : ℝ))) with h0 | hpos
      · rw [← h0, div_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      · rw [div_eq_inv_mul]
        calc (Real.sqrt (2 * d))⁻¹ * |‖w‖ ^ 2 - d|
            ≤ (Real.sqrt (2 * d))⁻¹ * ((1 + d : ℝ) * (1 + ‖w‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / Real.sqrt (2 * d) * (1 + d)) * (1 + ‖w‖) ^ 2 := by ring
          _ ≤ c0 * (1 + ‖w‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hφ_inv : ∀ w wStar uω : EuclideanSpace ℝ (Fin d), ‖uω‖ = 1 →
      φ (elasticPostVel w wStar uω) + φ (elasticPostVelStar w wStar uω) - φ w - φ wStar = 0 := by
    intro w wStar uω hu
    dsimp only [φ]
    split_ifs with hj0 hjd
    · ring
    · have hadd : elasticPostVel w wStar uω + elasticPostVelStar w wStar uω = w + wStar := by
        simp [elasticPostVel_apply, elasticPostVelStar_apply]
      have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨j.1 - 1, by omega⟩) hadd
      simp only [PiLp.add_apply] at hi
      linarith
    · have he := norm_sq_elasticPostVel_add_norm_sq w wStar hu
      have hsub : (‖elasticPostVel w wStar uω‖ ^ 2 - d) / Real.sqrt (2 * d) +
            (‖elasticPostVelStar w wStar uω‖ ^ 2 - d) / Real.sqrt (2 * d) -
            (‖w‖ ^ 2 - d) / Real.sqrt (2 * d) - (‖wStar‖ ^ 2 - d) / Real.sqrt (2 * d) =
          (‖elasticPostVel w wStar uω‖ ^ 2 + ‖elasticPostVelStar w wStar uω‖ ^ 2 -
            (‖w‖ ^ 2 + ‖wStar‖ ^ 2)) / Real.sqrt (2 * d) := by ring
      rw [hsub, he, sub_self, zero_div]
  have hfun : guoBasis d j = fun w ↦ φ w * Real.sqrt (standardMaxwellian d w) := rfl
  rw [hfun]
  exact guoLinearL_collisionInvariant_eq_zero hd hγ₀ hγ₁ hb φ hφ_meas hφ_bd hφ_inv v

lemma guoLinearL_guoMacroProj_ae_zero {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    guoLinearL d γ b (guoMacroProj d h) =ᵐ[volume] 0 := by
  classical
  have hstep : ∀ s : Finset (Fin (d + 2)),
      guoLinearL d γ b (fun v ↦ ∑ j ∈ s,
        (∫ w : EuclideanSpace ℝ (Fin d), h w * guoBasis d j w) * guoBasis d j v) =ᵐ[volume] 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine .of_forall fun v ↦ ?_
      have heq : (fun v ↦ ∑ j ∈ (∅ : Finset (Fin (d + 2))),
            (∫ w, h w * guoBasis d j w) * guoBasis d j v) = (0 : ℝ) • guoBasis d 0 := by
        ext v; simp
      rw [heq, guoLinearL_smul, zero_mul]
      simp only [Pi.zero_apply]
    | @insert a s has ih =>
      let g1 : EuclideanSpace ℝ (Fin d) → ℝ :=
        (∫ w, h w * guoBasis d a w) • guoBasis d a
      let g2 : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun v ↦ ∑ j ∈ s, (∫ w, h w * guoBasis d j w) * guoBasis d j v
      have hg1 : guoNuMem d γ b g1 := (guoNuMem_guoBasis hd hγ₀ hγ₁ hb a).smul _
      have hg2 : guoNuMem d γ b g2 := guoNuMem_sum_guoBasis hd hγ₀ hγ₁ hb h s
      have heq : (fun v ↦ ∑ j ∈ insert a s,
            (∫ w, h w * guoBasis d j w) * guoBasis d j v) = g1 + g2 := by
        ext v; rw [Finset.sum_insert has]; rfl
      rw [heq]
      have hadd := guoLinearL_add_ae hd hγ₀ hγ₁ hb hg1 hg2
      filter_upwards [hadd, ih] with v hvadd hvih
      rw [hvadd, hvih]
      simp only [Pi.zero_apply, g1, guoLinearL_smul, guoLinearL_guoBasis_eq_zero hd hγ₀ hγ₁ hb a v]
      ring
  exact hstep Finset.univ

end CollisionInvariantsBasis

end MeasureTheory
