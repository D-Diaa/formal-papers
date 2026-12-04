module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SiegelReduction
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Log-Moment Integrability on Siegel Sets in `SL(n, ℝ)`

This module establishes that all polynomial moments of `1 + Real.log (2 + ∑ i j, |g i j|)` are
integrable over `Dynamics.siegelLeftSet n` with respect to any left Haar measure on
`Matrix.SpecialLinearGroup (Fin n) ℝ` (`1 ≤ n`).

## Main declarations

- `BanachPropertyT.lintegral_log_norm_pow_siegelLeftSet_lt_top`
- `BanachPropertyT.lintegral_log_norm_pow_siegelLeftSet_sl2_lt_top`
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups Pointwise RealInnerProductSpace

namespace BanachPropertyT
private lemma locallyCompactSpace_slReal (n : ℕ) :
    LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma secondCountableTopology_slReal (n : ℕ) :
    SecondCountableTopology (Matrix.SpecialLinearGroup (Fin n) ℝ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology


section SiegelLogMoments

private lemma siegelBound_pos {n k : ℕ} (hk : k < n) : 0 < Dynamics.siegelBound n k := by
  rw [Dynamics.siegelBound_def]
  have hpos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  exact mul_pos two_pos (pow_pos (Real.sqrt_pos.mpr hpos) _)

private def slSiegelTupleSet (n m : ℕ) : Set (Fin m → EuclideanSpace ℝ (Fin n)) :=
  {x |
    (∀ k : Fin m, gramSchmidt ℝ x k ≠ 0) ∧
    (∀ j k : Fin m, j < k →
      |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
    (∀ k : Fin m,
      ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < Dynamics.siegelBound n k.val)}

private lemma measurable_gramSchmidt_sl {m n : ℕ} (k : Fin m) :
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

private lemma measurableSet_slSiegelTupleSet (n m : ℕ) :
    MeasurableSet (slSiegelTupleSet n m) := by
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
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < Dynamics.siegelBound n k.val} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt
      (((measurable_gramSchmidt_sl k).norm.pow_const (n - k.val)).mul
        (Finset.measurable_prod _ fun j _ ↦ (measurable_gramSchmidt_sl j).norm)) measurable_const
  exact h1.inter (h2.inter h3)

private lemma slSiegel_prod_bound (n m : ℕ) (hm : m ≤ n) :
    ∀ t : ℕ, t ≤ m → ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ slSiegelTupleSet n m,
      ∏ j : Fin m, (if j.val < t then ‖gramSchmidt ℝ x j‖ else 1) ≤ B := by
  intro t ht
  induction t with
  | zero => exact ⟨1, le_rfl, fun _ _ ↦ by simp⟩
  | succ t ih =>
    obtain ⟨B₀, hB₀, ih_le⟩ := ih (by omega)
    let k : Fin m := ⟨t, by omega⟩
    let M : ℝ := max 1 (Dynamics.siegelBound n t * B₀ ^ (n - t - 1))
    refine ⟨M, le_max_left 1 _, fun x hx ↦ ?_⟩
    have hpow_le : (∏ j : Fin m, (if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1)) ^ (n - t) ≤
        M := by
      have hsplit : ∏ j : Fin m, (if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1) =
          ‖gramSchmidt ℝ x k‖ * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ := by
        have hIic : (Finset.univ.filter fun j : Fin m ↦ j.val < t + 1) =
            insert k (Finset.Iio k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_Iio, Fin.ext_iff, Fin.lt_def, k]; omega
        have hpf : (∏ j : Fin m, if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < t + 1), ‖gramSchmidt ℝ x j‖ :=
          (Finset.prod_filter _ _).symm
        rw [hpf, hIic, Finset.prod_insert Finset.notMem_Iio_self]
      have hIio_prod : ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ =
          ∏ j : Fin m, (if j.val < t then ‖gramSchmidt ℝ x j‖ else 1) := by
        have hIio : Finset.Iio k = Finset.univ.filter (fun j : Fin m ↦ j.val < t) := by
          ext j; simp [Fin.lt_def, k]
        rw [hIio, Finset.prod_filter]
      have hk_bd : ‖gramSchmidt ℝ x k‖ ^ (n - t) * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ ≤
          Dynamics.siegelBound n t := (hx.2.2 k).le
      have hP_le : ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ ≤ B₀ := hIio_prod ▸ ih_le x hx
      have hP_nn : 0 ≤ ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hnt_pos : 1 ≤ n - t := by omega
      have hpow_eq : (‖gramSchmidt ℝ x k‖ * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖) ^ (n - t) =
          (‖gramSchmidt ℝ x k‖ ^ (n - t) * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖) *
            (∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖) ^ (n - t - 1) := by
        rw [mul_pow, mul_assoc]; congr 1
        conv_lhs => rw [← Nat.sub_add_cancel hnt_pos, pow_add, pow_one]
        rw [mul_comm]
      rw [hsplit, hpow_eq]
      calc (‖gramSchmidt ℝ x k‖ ^ (n - t) * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖) *
              (∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖) ^ (n - t - 1)
          ≤ Dynamics.siegelBound n t * B₀ ^ (n - t - 1) :=
            mul_le_mul hk_bd (pow_le_pow_left₀ hP_nn hP_le _) (pow_nonneg hP_nn _)
              (siegelBound_pos (by omega)).le
        _ ≤ M := le_max_right _ _
    have hprod_nn : 0 ≤ ∏ j : Fin m, (if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1) :=
      Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
    by_contra! hlt
    have hM1 : 1 ≤ M := le_max_left 1 _
    have hpow_gt : M < (∏ j : Fin m, (if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1)) ^
        (n - t) := by
      have h1 : M ^ (n - t) <
          (∏ j : Fin m, (if j.val < t + 1 then ‖gramSchmidt ℝ x j‖ else 1)) ^ (n - t) :=
        pow_lt_pow_left₀ hlt (by linarith) (by omega)
      exact lt_of_le_of_lt (le_self_pow₀ hM1 (by omega)) h1
    linarith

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
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hw_pos j
  let s : Set (Fin n) := {i : Fin n | i.val < m}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h : i.val < m then ‖w ⟨i.val, h⟩‖⁻¹ • w ⟨i.val, h⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1.val < m := a.2
    have hb : b.1.val < m := b.2
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (hw_pos _).ne')]
      simp
    · have hne : (⟨a.1.val, ha⟩ : Fin m) ≠ ⟨b.1.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
      dsimp only [w]
      simp [gramSchmidt_orthogonal ℝ x hne, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin n)) (by simp) hv_orth
  have hb_lt : ∀ j : Fin m, b ⟨j.val, lt_trans j.isLt hm⟩ = ‖w j‖⁻¹ • w j := fun j ↦ by
    have hmem : (⟨j.val, lt_trans j.isLt hm⟩ : Fin n) ∈ s := j.isLt
    simpa [v, j.isLt] using hb ⟨j.val, lt_trans j.isLt hm⟩ hmem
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
        have h0 := b.orthonormal.2 hne
        dsimp only at h0
        rw [hb_lt j, inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hw_pos j).ne')
      have hinner_perp : ⟪b i, yperp⟫_ℝ = e y i := by
        rw [hcoord]
        simp only [yperp, inner_sub_right, inner_sum, inner_smul_right]
        have hsum0 : ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) * ⟪b i, w j⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hbi_orth j, mul_zero]
        rw [hsum0, sub_zero]
      have hle_perp : |e y i| ≤ ‖yperp‖ := by
        rw [← hinner_perp]
        simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) yperp
      have habs : |e y i| < R := lt_of_le_of_lt hle_perp hy_norm
      simpa [lo, hi, him] using abs_lt.mp habs
  calc volume {y : EuclideanSpace ℝ (Fin n) |
        (∀ j : Fin m, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
        ‖y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ < R}
      ≤ volume (e ⁻¹' box) := measure_mono hsub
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

private lemma Iio_castSucc_eq_sl {m : ℕ} (j : Fin m) :
    Finset.Iio j.castSucc = (Finset.Iio j).image Fin.castSucc := by
  ext i; simp only [Finset.mem_Iio, Finset.mem_image]
  constructor
  · intro hi; have hilt : i.val < j.val := by simpa [Fin.lt_def] using hi
    exact ⟨⟨i.val, lt_trans hilt j.isLt⟩, by simpa [Fin.lt_def] using hilt, Fin.ext rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact Fin.castSucc_lt_castSucc_iff.mpr ha

private lemma gramSchmidt_castSucc_snoc_sl {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    gramSchmidt ℝ (Fin.snoc x y) j.castSucc = gramSchmidt ℝ x j := by
  induction j using WellFoundedLT.induction with | ind j ih =>
  rw [gramSchmidt_def, gramSchmidt_def, Fin.snoc_castSucc, Iio_castSucc_eq_sl,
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
      ∏ j : Fin m, ‖gramSchmidt ℝ x j‖ < Dynamics.siegelBound n m := by
  rcases hy with ⟨hne, hshear, hnorm⟩
  have hx_mem : x ∈ slSiegelTupleSet n m := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · simpa [gramSchmidt_castSucc_snoc_sl] using hne j.castSucc
    · simpa [gramSchmidt_castSucc_snoc_sl, Fin.snoc_castSucc] using
        hshear j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk)
    · have hk := hnorm k.castSucc
      rw [Iio_castSucc_eq_sl, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hk
      simpa [gramSchmidt_castSucc_snoc_sl] using hk
  refine ⟨hx_mem, fun j ↦ ?_, ?_⟩
  · simpa [gramSchmidt_castSucc_snoc_sl, Fin.snoc_last] using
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
        rw [gramSchmidt_castSucc_snoc_sl, Submodule.starProjection_singleton]; rfl
    rw [hgs_last, hIio_last,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hlast
    simpa [gramSchmidt_castSucc_snoc_sl] using hlast

private lemma volume_slSiegelTupleSet_norm_lt_le {n : ℕ} (r : Fin n) :
    ∃ V K : ℝ≥0∞, V < ⊤ ∧ K < ⊤ ∧ volume (slSiegelTupleSet n n) ≤ V ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        volume {x ∈ slSiegelTupleSet n n | ‖gramSchmidt ℝ x r‖ < δ} ≤ K * ENNReal.ofReal δ := by
  have hvol_step : ∀ m : ℕ, m ≤ n →
      ∃ V : ℝ≥0∞, V < ⊤ ∧
        (∀ hr_lt : r.val < m, ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          volume {x ∈ slSiegelTupleSet n m | ‖gramSchmidt ℝ x ⟨r.val, hr_lt⟩‖ < δ} ≤
            ENNReal.ofReal (K * δ)) ∧
        (volume (slSiegelTupleSet n m) ≤ V) := by
    intro m hm
    induction m with
    | zero =>
      have h1 : volume (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin n))) = 1 := by
        have h := Measure.pi_pi
          (fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))) (fun _ ↦ Set.univ)
        rw [show (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) =
          Set.univ from by ext; simp, Fintype.prod_empty] at h
        exact h
      exact ⟨1, ENNReal.one_lt_top, fun h ↦ absurd h (by omega),
        (measure_mono (Set.subset_univ _)).trans h1.le⟩
    | succ m ih =>
      obtain ⟨V₀, hV₀_top, hIH_lt, hIH_vol⟩ := ih (by omega)
      have hm_lt : m < n := by omega
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin n))
        (Fin.last m)
      have he_mp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove _ (Fin.last m)
      have he_symm_eq : ∀ (y : EuclideanSpace ℝ (Fin n)) (x : Fin m → EuclideanSpace ℝ (Fin n)),
          e.symm (y, x) = Fin.snoc x y := fun y x ↦ by
        funext i
        change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (Fin.last m) y x i =
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) x y i
        rw [Fin.insertNth_last]; rfl
      have hfiber_siegel : ∀ x : Fin m → EuclideanSpace ℝ (Fin n),
          x ∈ slSiegelTupleSet n m →
          volume {y : EuclideanSpace ℝ (Fin n) | Fin.snoc x y ∈ slSiegelTupleSet n (m + 1)} ≤
            ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) := fun x hx ↦ by
        let P : ℝ := ∏ j : Fin m, ‖gramSchmidt ℝ x j‖
        have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hx.1 j)
        have hC_pos : 0 < Dynamics.siegelBound n m := siegelBound_pos hm_lt
        let R : ℝ := (Dynamics.siegelBound n m / P) ^ ((n - m : ℕ) : ℝ)⁻¹
        have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC_pos hP_pos) _
        have hR_pow : R ^ (n - m) = Dynamics.siegelBound n m / P := by
          have hnm_ne : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← Real.rpow_natCast R (n - m), ← Real.rpow_mul (div_pos hC_pos hP_pos).le,
            inv_mul_cancel₀ hnm_ne, Real.rpow_one]
        have hsub : {y : EuclideanSpace ℝ (Fin n) | Fin.snoc x y ∈ slSiegelTupleSet n (m + 1)} ⊆
            {y : EuclideanSpace ℝ (Fin n) |
              (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
              ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
                gramSchmidt ℝ x j‖ < R} := by
          intro y hy
          obtain ⟨_, hshear, hnorm⟩ := slSiegel_slice_mem x y hy
          refine ⟨hshear, ?_⟩
          have hpow : ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
              gramSchmidt ℝ x j‖ ^ (n - m) < R ^ (n - m) := by
            rw [hR_pow, lt_div_iff₀ hP_pos]; exact hnorm
          by_contra! hge
          exact not_le_of_gt hpow (pow_le_pow_left₀ hR_pos.le hge (n - m))
        calc volume {y | Fin.snoc x y ∈ slSiegelTupleSet n (m + 1)}
            ≤ volume _ := measure_mono hsub
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * P * R ^ (n - m)) :=
              volume_fiber_rad_le hm_lt x hx.1 hR_pos
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) := by
              congr 1; rw [hR_pow, mul_assoc, mul_div_cancel₀ _ hP_pos.ne']
      let T : Set (EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n))) :=
        e.symm ⁻¹' slSiegelTupleSet n (m + 1)
      have hT_meas : MeasurableSet T :=
        (measurableSet_slSiegelTupleSet n (m + 1)).preimage e.symm.measurable
      have hvol_full : volume (slSiegelTupleSet n (m + 1)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) * V₀ := by
        rw [(he_mp.symm.measure_preimage
          (measurableSet_slSiegelTupleSet n (m + 1)).nullMeasurableSet).symm]
        change (volume.prod volume) T ≤ _
        rw [Measure.prod_apply_symm hT_meas]
        calc ∫⁻ x, volume ((fun y ↦ (y, x)) ⁻¹' T) ∂volume
            ≤ ∫⁻ x, (slSiegelTupleSet n m).indicator
                (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m)) x ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ slSiegelTupleSet n m
              · rw [Set.indicator_of_mem hx]
                have hpre : (fun y ↦ (y, x)) ⁻¹' T =
                    {y | Fin.snoc x y ∈ slSiegelTupleSet n (m + 1)} := by
                  ext y; simp [T, he_symm_eq]
                rw [hpre]; exact hfiber_siegel x hx
              · rw [Set.indicator_of_notMem hx]
                have hemp : (fun y ↦ (y, x)) ⁻¹' T = ∅ :=
                  Set.eq_empty_of_forall_notMem fun y hy ↦ by
                    have hy' : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1) := by
                      simpa [T, he_symm_eq] using hy
                    exact hx (slSiegel_slice_mem x y hy').1
                rw [hemp, measure_empty]
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) *
                volume (slSiegelTupleSet n m) := by
              rw [lintegral_indicator (measurableSet_slSiegelTupleSet n m), setLIntegral_const]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) * V₀ := by
              gcongr
      refine ⟨ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) * V₀,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₀_top, fun hrm ↦ ?_, hvol_full⟩
      by_cases hreq : r.val = m
      · obtain ⟨B, hB1, hB_bd⟩ := slSiegel_prod_bound n m (by omega) m le_rfl
        have hB_nn : 0 ≤ B := by linarith
        refine ⟨(2 : ℝ) ^ n * B * V₀.toReal,
          mul_nonneg (mul_nonneg (by positivity) hB_nn) ENNReal.toReal_nonneg,
          fun δ hδ ↦ ?_⟩
        let Sδ := {x ∈ slSiegelTupleSet n (m + 1) | ‖gramSchmidt ℝ x ⟨r.val, hrm⟩‖ < δ}
        have hSδ_meas : MeasurableSet Sδ := (measurableSet_slSiegelTupleSet n (m + 1)).inter
          (measurableSet_lt (measurable_gramSchmidt_sl _).norm measurable_const)
        let Tδ := e.symm ⁻¹' Sδ
        have hTδ_meas : MeasurableSet Tδ := hSδ_meas.preimage e.symm.measurable
        rw [(he_mp.symm.measure_preimage hSδ_meas.nullMeasurableSet).symm]
        change (volume.prod volume) Tδ ≤ _
        rw [Measure.prod_apply_symm hTδ_meas]
        have hslice_δ : ∀ x ∈ slSiegelTupleSet n m,
            volume ((fun y ↦ (y, x)) ⁻¹' Tδ) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * B * δ) :=
          fun x hx ↦ by
            have hP_le : ∏ j : Fin m, ‖gramSchmidt ℝ x j‖ ≤ B := by
              have hb := hB_bd x hx
              simpa [Fin.isLt] using hb
            have hsub : (fun y ↦ (y, x)) ⁻¹' Tδ ⊆ {y : EuclideanSpace ℝ (Fin n) |
                (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
                ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
                  gramSchmidt ℝ x j‖ < δ} := by
              intro y hy
              have hy' : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1) ∧
                  ‖gramSchmidt ℝ (Fin.snoc x y) ⟨r.val, hrm⟩‖ < δ := by
                simpa [Tδ, Sδ, he_symm_eq] using hy
              obtain ⟨_, hshear, _⟩ := slSiegel_slice_mem x y hy'.1
              refine ⟨hshear, ?_⟩
              have hlast_eq : (⟨r.val, hrm⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hreq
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
                  rw [gramSchmidt_castSucc_snoc_sl, Submodule.starProjection_singleton]; rfl
              simpa [hlast_eq, hgs_last] using hy'.2
            calc volume ((fun y ↦ (y, x)) ⁻¹' Tδ)
                ≤ volume _ := measure_mono hsub
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (∏ j : Fin m, ‖gramSchmidt ℝ x j‖) *
                    δ ^ (n - m)) := volume_fiber_rad_le hm_lt x hx.1 hδ.1
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * B * δ) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hδ_pow : δ ^ (n - m) ≤ δ := by
                    calc δ ^ (n - m) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by omega)
                      _ = δ := pow_one δ
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hP_le (by positivity)) hδ_pow
                    (pow_nonneg hδ.1.le _) (by positivity)
        have hB_nn' : 0 ≤ (2 : ℝ) ^ n * B * δ :=
          mul_nonneg (mul_nonneg (by positivity) hB_nn) hδ.1.le
        calc ∫⁻ x, volume ((fun y ↦ (y, x)) ⁻¹' Tδ) ∂volume
            ≤ ∫⁻ x, (slSiegelTupleSet n m).indicator
                (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * B * δ)) x ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ slSiegelTupleSet n m
              · rw [Set.indicator_of_mem hx]; exact hslice_δ x hx
              · rw [Set.indicator_of_notMem hx]
                have hemp : (fun y ↦ (y, x)) ⁻¹' Tδ = ∅ :=
                  Set.eq_empty_of_forall_notMem fun y hy ↦ by
                    have hy' : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1) ∧
                        ‖gramSchmidt ℝ (Fin.snoc x y) ⟨r.val, hrm⟩‖ < δ := by
                      simpa [Tδ, Sδ, he_symm_eq] using hy
                    exact hx (slSiegel_slice_mem x y hy'.1).1
                rw [hemp, measure_empty]
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * B * δ) * volume (slSiegelTupleSet n m) := by
              rw [lintegral_indicator (measurableSet_slSiegelTupleSet n m), setLIntegral_const]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * B * δ) * V₀ := by gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * B * V₀.toReal * δ) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hV₀_top.ne]
              rw [← ENNReal.ofReal_mul hB_nn']
              congr 1; ring
      · obtain ⟨K₀, hK₀, hK₀_bd⟩ := hIH_lt (by omega)
        refine ⟨(2 : ℝ) ^ n * Dynamics.siegelBound n m * K₀,
          mul_nonneg (mul_nonneg (by positivity) (siegelBound_pos hm_lt).le) hK₀, fun δ hδ ↦ ?_⟩
        let Sδ := {x ∈ slSiegelTupleSet n (m + 1) | ‖gramSchmidt ℝ x ⟨r.val, hrm⟩‖ < δ}
        let Sδ₀ := {x ∈ slSiegelTupleSet n m | ‖gramSchmidt ℝ x ⟨r.val, by omega⟩‖ < δ}
        have hSδ_meas : MeasurableSet Sδ := (measurableSet_slSiegelTupleSet n (m + 1)).inter
          (measurableSet_lt (measurable_gramSchmidt_sl _).norm measurable_const)
        let Tδ := e.symm ⁻¹' Sδ
        have hTδ_meas : MeasurableSet Tδ := hSδ_meas.preimage e.symm.measurable
        rw [(he_mp.symm.measure_preimage hSδ_meas.nullMeasurableSet).symm]
        change (volume.prod volume) Tδ ≤ _
        rw [Measure.prod_apply_symm hTδ_meas]
        calc ∫⁻ x, volume ((fun y ↦ (y, x)) ⁻¹' Tδ) ∂volume
            ≤ ∫⁻ x, Sδ₀.indicator
                (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m)) x ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ Sδ₀
              · rw [Set.indicator_of_mem hx]
                refine le_trans (measure_mono fun y hy ↦ ?_) (hfiber_siegel x hx.1)
                have hy' : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1) ∧
                    ‖gramSchmidt ℝ (Fin.snoc x y) ⟨r.val, hrm⟩‖ < δ := by
                  simpa [Tδ, Sδ, he_symm_eq] using hy
                exact hy'.1
              · rw [Set.indicator_of_notMem hx]
                have hemp : (fun y ↦ (y, x)) ⁻¹' Tδ = ∅ :=
                  Set.eq_empty_of_forall_notMem fun y hy ↦ by
                    have hy' : Fin.snoc x y ∈ slSiegelTupleSet n (m + 1) ∧
                        ‖gramSchmidt ℝ (Fin.snoc x y) ⟨r.val, hrm⟩‖ < δ := by
                      simpa [Tδ, Sδ, he_symm_eq] using hy
                    have hx1 : x ∈ slSiegelTupleSet n m := (slSiegel_slice_mem x y hy'.1).1
                    have hr_cast : (⟨r.val, hrm⟩ : Fin (m + 1)) =
                        (⟨r.val, by omega⟩ : Fin m).castSucc := rfl
                    have hnorm_lt : ‖gramSchmidt ℝ x ⟨r.val, by omega⟩‖ < δ := by
                      rw [hr_cast, gramSchmidt_castSucc_snoc_sl] at hy'; exact hy'.2
                    exact hx ⟨hx1, hnorm_lt⟩
                rw [hemp, measure_empty]
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) * volume Sδ₀ := by
              have hSδ₀_meas : MeasurableSet Sδ₀ := (measurableSet_slSiegelTupleSet n m).inter
                (measurableSet_lt (measurable_gramSchmidt_sl _).norm measurable_const)
              rw [lintegral_indicator hSδ₀_meas, setLIntegral_const]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m) *
                ENNReal.ofReal (K₀ * δ) := by
              gcongr
              exact hK₀_bd δ hδ
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * Dynamics.siegelBound n m * K₀ * δ) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (siegelBound_pos hm_lt).le)]
              congr 1; ring
  obtain ⟨V, hV_top, hres, hV_bd⟩ := hvol_step n le_rfl
  obtain ⟨K, hK_nn, hK_bd⟩ := hres r.isLt
  refine ⟨V, ENNReal.ofReal K, hV_top, ENNReal.ofReal_lt_top, hV_bd, fun δ hδ ↦ ?_⟩
  rw [← ENNReal.ofReal_mul hK_nn]
  exact hK_bd δ hδ

private lemma lintegral_negLog_pow_slSiegelTupleSet_lt_top (n : ℕ) (r : Fin n) (p : ℕ) :
    ∫⁻ x in slSiegelTupleSet n n,
      ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume < ⊤ := by
  obtain ⟨V, K, hV_top, hK_top, hV_bd, hK_bd⟩ := volume_slSiegelTupleSet_norm_lt_le r
  let A : ℕ → Set (Fin n → EuclideanSpace ℝ (Fin n)) := fun d ↦
    {x ∈ slSiegelTupleSet n n |
      (2 : ℝ)⁻¹ ^ (d + 1) ≤ ‖gramSchmidt ℝ x r‖ ∧ ‖gramSchmidt ℝ x r‖ < (2 : ℝ)⁻¹ ^ d}
  let B : Set (Fin n → EuclideanSpace ℝ (Fin n)) :=
    {x ∈ slSiegelTupleSet n n | 1 ≤ ‖gramSchmidt ℝ x r‖}
  have hsub : slSiegelTupleSet n n ⊆ (⋃ d : ℕ, A d) ∪ B := by
    intro x hx
    rcases lt_or_ge ‖gramSchmidt ℝ x r‖ 1 with hlt1 | hge1
    · refine Or.inl (Set.mem_iUnion.mpr ?_)
      have hpos : 0 < ‖gramSchmidt ℝ x r‖ := norm_pos_iff.mpr (hx.1 r)
      have htend : Tendsto (fun d : ℕ ↦ (2 : ℝ)⁻¹ ^ d) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨d₀, hd₀⟩ := ((tendsto_order.mp htend).2 ‖gramSchmidt ℝ x r‖ hpos).exists
      let S_d : Set ℕ := {d : ℕ | (2 : ℝ)⁻¹ ^ d ≤ ‖gramSchmidt ℝ x r‖}
      have hS_ne : S_d.Nonempty := ⟨d₀, hd₀.le⟩
      classical
      let m := Nat.find hS_ne
      have hm_spec : (2 : ℝ)⁻¹ ^ m ≤ ‖gramSchmidt ℝ x r‖ := Nat.find_spec hS_ne
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm_spec; linarith
      refine ⟨m - 1, hx, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hm_pos]; exact hm_spec
      · by_contra! hge
        exact Nat.find_min hS_ne (Nat.sub_lt hm_pos zero_lt_one) hge
    · exact Or.inr ⟨hx, hge1⟩
  have hB_le : ∫⁻ x in B, ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume ≤
      V := by
    calc ∫⁻ x in B, ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume
        ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂volume := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun x hx ↦ ?_)
          have hlog : -Real.log ‖gramSchmidt ℝ x r‖ ≤ 0 := by linarith [Real.log_nonneg hx.2]
          rw [max_eq_left hlog]
          cases p <;> simp
      _ = volume B := by rw [setLIntegral_const, one_mul]
      _ ≤ volume (slSiegelTupleSet n n) := measure_mono fun _ hx ↦ hx.1
      _ ≤ V := hV_bd
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hAd_le : ∀ d : ℕ,
      ∫⁻ x in A d, ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume ≤
        ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ d) * K := fun d ↦ by
    have hbd : ∀ x ∈ A d,
        ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ≤
          ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p) := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left _ _) ?_ p)
      refine max_le (by positivity) ?_
      have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (d + 1) := by positivity
      have hle1 : Real.log ((2 : ℝ)⁻¹ ^ (d + 1)) ≤ Real.log ‖gramSchmidt ℝ x r‖ :=
        Real.log_le_log hpow_pos hx.2.1
      rw [Real.log_pow, Real.log_inv] at hle1
      nlinarith
    have hvol_Ad : volume (A d) ≤ K * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := by
      have hsub_d : A d ⊆ {x ∈ slSiegelTupleSet n n | ‖gramSchmidt ℝ x r‖ < (2 : ℝ)⁻¹ ^ d} :=
        fun x hx ↦ ⟨hx.1, hx.2.2⟩
      exact (measure_mono hsub_d).trans
        (hK_bd ((2 : ℝ)⁻¹ ^ d) ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    calc ∫⁻ x in A d, ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume
        ≤ ∫⁻ _ in A d, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p) ∂volume :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hbd)
      _ = ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p) * volume (A d) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p) * (K * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d)) := by
          gcongr
      _ = ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ d) * K := by
          rw [ENNReal.ofReal_mul (by positivity), mul_comm K, ← mul_assoc]
  have hsum_real : Summable (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ d) := by
    have hs := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one p (r := (2 : ℝ)⁻¹) (by norm_num))
    exact (hs.mul_left 2).congr fun d ↦ by
      rw [pow_succ']
      ring
  have hsum_enn : ∑' d : ℕ, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ d) * K < ⊤ := by
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ by positivity) hsum_real]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_top
  calc ∫⁻ x in slSiegelTupleSet n n,
        ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume
      ≤ ∫⁻ x in (⋃ d : ℕ, A d) ∪ B,
          ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ d : ℕ, A d,
            ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume) +
          ∫⁻ x in B, ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume :=
        lintegral_union_le _ _ _
    _ ≤ (∑' d : ℕ, ∫⁻ x in A d,
            ENNReal.ofReal ((max 0 (-Real.log ‖gramSchmidt ℝ x r‖)) ^ p) ∂volume) + V :=
        add_le_add (lintegral_iUnion_le _ _) hB_le
    _ ≤ (∑' d : ℕ, ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ p * (2 : ℝ)⁻¹ ^ d) * K) + V :=
        add_le_add (tsum_le_tsum hAd_le) le_rfl
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hsum_enn, hV_top⟩

private lemma lintegral_log_norm_pow_slSiegelTupleSet_lt_top (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    ∫⁻ x in slSiegelTupleSet n n,
      ENNReal.ofReal ((1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p)
      ∂volume < ⊤ := by
  have : NeZero n := ⟨by omega⟩
  let S_max : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦
    Dynamics.siegelBound n j.val)
  have hS_max_ge1 : 1 ≤ S_max := le_max_left 1 _
  have hS_max_bd : ∀ j : Fin n, Dynamics.siegelBound n j.val ≤ S_max := fun j ↦
    (Finset.le_sup' (fun k : Fin n ↦ Dynamics.siegelBound n k.val) (Finset.mem_univ j)).trans
      (le_max_right 1 _)
  let C₀ : ℝ := 1 + |Real.log (2 + (n : ℝ) ^ 3 * S_max)|
  have hC₀_pos : 0 < C₀ := by positivity
  have hpt : ∀ x ∈ slSiegelTupleSet n n,
      1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|) ≤
        C₀ + ∑ r : Fin n, max 0 (-Real.log ‖gramSchmidt ℝ x r‖) := fun x hx ↦ by
    let δ : Fin n → ℝ := fun r ↦ min 1 ‖gramSchmidt ℝ x r‖
    have hδ_pos : ∀ r, 0 < δ r := fun r ↦ lt_min one_pos (norm_pos_iff.mpr (hx.1 r))
    have hδ_le1 : ∀ r, δ r ≤ 1 := fun r ↦ min_le_left 1 _
    let Δ : ℝ := ∏ r : Fin n, δ r
    have hΔ_pos : 0 < Δ := Finset.prod_pos fun r _ ↦ hδ_pos r
    have hprod_le : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
        (∀ r ∈ s, 0 ≤ f r) → (∀ r ∈ s, f r ≤ g r) → ∏ r ∈ s, f r ≤ ∏ r ∈ s, g r := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))
            (fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr)))
          (Finset.prod_nonneg fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))
          ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    have hΔ_le1 : Δ ≤ 1 :=
      (hprod_le Finset.univ δ (fun _ ↦ 1) (fun r _ ↦ (hδ_pos r).le)
        fun r _ ↦ hδ_le1 r).trans_eq Finset.prod_const_one
    have hΔ_le_prod : ∀ k : Fin n, Δ ≤ ∏ r ∈ Finset.Iio k, ‖gramSchmidt ℝ x r‖ := fun k ↦ by
      calc Δ = (∏ r ∈ Finset.Iio k, δ r) * ∏ r ∈ (Finset.Iio k)ᶜ, δ r := by
              dsimp only [Δ]
              rw [← Finset.prod_compl_mul_prod (Finset.Iio k), mul_comm]
        _ ≤ (∏ r ∈ Finset.Iio k, δ r) * 1 :=
              mul_le_mul_of_nonneg_left
                ((hprod_le (Finset.Iio k)ᶜ δ (fun _ ↦ 1) (fun r _ ↦ (hδ_pos r).le)
                  fun r _ ↦ hδ_le1 r).trans_eq Finset.prod_const_one)
                (Finset.prod_nonneg fun r _ ↦ (hδ_pos r).le)
        _ = ∏ r ∈ Finset.Iio k, δ r := mul_one _
        _ ≤ ∏ r ∈ Finset.Iio k, ‖gramSchmidt ℝ x r‖ :=
              hprod_le (Finset.Iio k) δ (fun r ↦ ‖gramSchmidt ℝ x r‖)
                (fun r _ ↦ (hδ_pos r).le) fun r _ ↦ min_le_right 1 _
    have hgs_bd : ∀ k : Fin n, ‖gramSchmidt ℝ x k‖ ≤ S_max / Δ := fun k ↦ by
      by_cases h1 : ‖gramSchmidt ℝ x k‖ ≤ 1
      · calc ‖gramSchmidt ℝ x k‖ ≤ 1 := h1
          _ ≤ S_max := hS_max_ge1
          _ ≤ S_max / Δ := le_div_self (by positivity) hΔ_pos hΔ_le1
      · have hgt1 : 1 < ‖gramSchmidt ℝ x k‖ := not_le.mp h1
        have hnk : 1 ≤ n - k.val := Nat.sub_pos_of_lt k.isLt
        have hprod_pos : 0 < ∏ r ∈ Finset.Iio k, ‖gramSchmidt ℝ x r‖ :=
          Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hx.1 r)
        have hpow : ‖gramSchmidt ℝ x k‖ ≤ ‖gramSchmidt ℝ x k‖ ^ (n - k.val) :=
          le_self_pow₀ hgt1.le (by omega)
        have hsieg : ‖gramSchmidt ℝ x k‖ ^ (n - k.val) ≤
            Dynamics.siegelBound n k.val / ∏ r ∈ Finset.Iio k, ‖gramSchmidt ℝ x r‖ :=
          (le_div_iff₀ hprod_pos).mpr (hx.2.2 k).le
        exact hpow.trans (hsieg.trans (div_le_div₀ (by positivity) (hS_max_bd k) hΔ_pos
          (hΔ_le_prod k)))
    have hx_norm : ∀ k : Fin n, ‖x k‖ ≤ (n : ℝ) * (S_max / Δ) := fun k ↦ by
      have hdecomp : x k = gramSchmidt ℝ x k + ∑ j ∈ Finset.Iio k,
          (⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
        rw [gramSchmidt_def]
        have hsum : ∑ j ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ x j).starProjection (x k) =
            ∑ j ∈ Finset.Iio k,
              (⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.starProjection_singleton]; rfl
        rw [hsum, sub_add_cancel]
      have hsum_bd : ∑ j ∈ Finset.Iio k, ‖(⟪gramSchmidt ℝ x j, x k⟫_ℝ /
            ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j‖ ≤
          ∑ _j ∈ Finset.Iio k, (S_max / Δ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hlt1 := (hx.2.1 j k (Finset.mem_Iio.mp hj)).le
        exact (mul_le_of_le_one_left (norm_nonneg _) hlt1).trans (hgs_bd j)
      calc ‖x k‖ ≤ ‖gramSchmidt ℝ x k‖ + ∑ j ∈ Finset.Iio k,
              ‖(⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j‖ := by
            conv_lhs => rw [hdecomp]
            exact (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
        _ ≤ S_max / Δ + ∑ _j ∈ Finset.Iio k, (S_max / Δ) := add_le_add (hgs_bd k) hsum_bd
        _ = (1 + (k.val : ℝ)) * (S_max / Δ) := by
            rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]; ring
        _ ≤ (n : ℝ) * (S_max / Δ) := by
            gcongr; have hk1 : 1 + k.val ≤ n := by omega
            exact_mod_cast hk1
    have hsum_entries : ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i| ≤
        (n : ℝ) ^ 3 * (S_max / Δ) := by
      calc ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|
          ≤ ∑ k : Fin n, ∑ _i : Fin n, ((n : ℝ) * (S_max / Δ)) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            exact (PiLp.norm_apply_le (x k) i).trans (hx_norm k)
        _ = (n : ℝ) ^ 3 * (S_max / Δ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hinside : 2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i| ≤
        (2 + (n : ℝ) ^ 3 * S_max) / Δ := by
      have h2le : 2 ≤ 2 / Δ := le_div_self (by norm_num) hΔ_pos hΔ_le1
      calc 2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|
          ≤ 2 / Δ + (n : ℝ) ^ 3 * (S_max / Δ) := add_le_add h2le hsum_entries
        _ = (2 + (n : ℝ) ^ 3 * S_max) / Δ := by ring
    have hlog : Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|) ≤
        Real.log (2 + (n : ℝ) ^ 3 * S_max) - Real.log Δ := by
      rw [← Real.log_div (by positivity) hΔ_pos.ne']
      exact Real.log_le_log (by positivity) hinside
    have hlogΔ : -Real.log Δ = ∑ r : Fin n, max 0 (-Real.log ‖gramSchmidt ℝ x r‖) := by
      dsimp only [Δ]
      rw [Real.log_prod (fun r _ ↦ (hδ_pos r).ne'), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change -Real.log (min 1 ‖gramSchmidt ℝ x r‖) = _
      by_cases hr1 : ‖gramSchmidt ℝ x r‖ ≤ 1
      · rw [min_eq_right hr1]
        have hnr : 0 ≤ -Real.log ‖gramSchmidt ℝ x r‖ := by
          have := Real.log_nonpos (norm_nonneg _) hr1; linarith
        exact (max_eq_right hnr).symm
      · have hr_gt : 1 ≤ ‖gramSchmidt ℝ x r‖ := (not_le.mp hr1).le
        rw [min_eq_left hr_gt, Real.log_one, neg_zero]
        have hnr : -Real.log ‖gramSchmidt ℝ x r‖ ≤ 0 := by
          have := Real.log_nonneg hr_gt; linarith
        exact (max_eq_left hnr).symm
    linarith [le_abs_self (Real.log (2 + (n : ℝ) ^ 3 * S_max))]
  let g : Option (Fin n) → (Fin n → EuclideanSpace ℝ (Fin n)) → ℝ := fun o x ↦ match o with
    | none => C₀
    | some r => max 0 (-Real.log ‖gramSchmidt ℝ x r‖)
  have hpow_le : ∀ x ∈ slSiegelTupleSet n n,
      ENNReal.ofReal ((1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p) ≤
        ENNReal.ofReal ((n + 1 : ℝ) ^ p) *
          ∑ o : Option (Fin n), ENNReal.ofReal ((g o x) ^ p) := fun x hx ↦ by
    have hnn : ∀ o : Option (Fin n), 0 ≤ g o x := fun o ↦ by
      cases o with
      | none => exact hC₀_pos.le
      | some r => exact le_max_left 0 _
    have hsum_opt : ∑ o : Option (Fin n), g o x =
        C₀ + ∑ r : Fin n, max 0 (-Real.log ‖gramSchmidt ℝ x r‖) := by
      rw [Fintype.sum_option]
    have hlog_nn : 0 ≤ 1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|) := by
      have h2 : (1 : ℝ) ≤ 2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i| := by
        have : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      linarith [Real.log_nonneg h2]
    let M := Finset.univ.sup' Finset.univ_nonempty fun o : Option (Fin n) ↦ g o x
    obtain ⟨o₀, _, ho₀⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Option (Fin n)))) Finset.univ_nonempty fun o ↦ g o x
    change M = g o₀ x at ho₀
    have hsum_le_M : ∑ o : Option (Fin n), g o x ≤ (n + 1 : ℝ) * M := by
      calc ∑ o : Option (Fin n), g o x ≤ ∑ _o : Option (Fin n), M :=
            Finset.sum_le_sum fun o _ ↦ Finset.le_sup' (fun o ↦ g o x) (Finset.mem_univ o)
        _ = (n + 1 : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
    have hM_nn : 0 ≤ M := ho₀ ▸ hnn o₀
    have hMp_le : M ^ p ≤ ∑ o : Option (Fin n), (g o x) ^ p := by
      rw [ho₀]
      exact Finset.single_le_sum (fun o _ ↦ pow_nonneg (hnn o) p) (Finset.mem_univ o₀)
    have hrhs : (1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p ≤
        (n + 1 : ℝ) ^ p * ∑ o : Option (Fin n), (g o x) ^ p := by
      calc (1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p
          ≤ (∑ o : Option (Fin n), g o x) ^ p := pow_le_pow_left₀ hlog_nn (hsum_opt ▸ hpt x hx) p
        _ ≤ ((n + 1 : ℝ) * M) ^ p := pow_le_pow_left₀ (Finset.sum_nonneg fun o _ ↦ hnn o)
            hsum_le_M p
        _ = (n + 1 : ℝ) ^ p * M ^ p := mul_pow _ _ _
        _ ≤ (n + 1 : ℝ) ^ p * ∑ o : Option (Fin n), (g o x) ^ p :=
            mul_le_mul_of_nonneg_left hMp_le (by positivity)
    calc ENNReal.ofReal ((1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p)
        ≤ ENNReal.ofReal ((n + 1 : ℝ) ^ p * ∑ o : Option (Fin n), (g o x) ^ p) :=
          ENNReal.ofReal_le_ofReal hrhs
      _ = ENNReal.ofReal ((n + 1 : ℝ) ^ p) *
            ENNReal.ofReal (∑ o : Option (Fin n), (g o x) ^ p) := ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal ((n + 1 : ℝ) ^ p) *
            ∑ o : Option (Fin n), ENNReal.ofReal ((g o x) ^ p) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun o _ ↦ pow_nonneg (hnn o) p]
  have hg_lt : ∀ o : Option (Fin n),
      ∫⁻ x in slSiegelTupleSet n n, ENNReal.ofReal ((g o x) ^ p) ∂volume < ⊤ := fun o ↦ by
    cases o with
    | none =>
      obtain ⟨V, _, hV_top, _, hV_bd, -⟩ := volume_slSiegelTupleSet_norm_lt_le ⟨0, hn⟩
      dsimp only [g]
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hV_bd hV_top)
    | some r =>
      exact lintegral_negLog_pow_slSiegelTupleSet_lt_top n r p
  have hmeas_g : ∀ o : Option (Fin n),
      Measurable fun x : Fin n → EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal ((g o x) ^ p) :=
    fun o ↦ by
    cases o with
    | none => dsimp only [g]; exact measurable_const
    | some r =>
      exact (((measurable_const.max
        ((measurable_gramSchmidt_sl r).norm.log.neg)).pow_const p).ennreal_ofReal)
  calc ∫⁻ x in slSiegelTupleSet n n,
        ENNReal.ofReal ((1 + Real.log (2 + ∑ k : Fin n, ∑ i : Fin n, |(x k).ofLp i|)) ^ p)
        ∂volume
      ≤ ∫⁻ x in slSiegelTupleSet n n,
          ENNReal.ofReal ((n + 1 : ℝ) ^ p) *
            ∑ o : Option (Fin n), ENNReal.ofReal ((g o x) ^ p) ∂volume :=
        setLIntegral_mono_ae (Measurable.aemeasurable (by
          refine (Finset.measurable_sum _ fun o _ ↦ hmeas_g o).const_mul _))
          (Eventually.of_forall hpow_le)
    _ = ENNReal.ofReal ((n + 1 : ℝ) ^ p) *
          ∑ o : Option (Fin n),
            ∫⁻ x in slSiegelTupleSet n n, ENNReal.ofReal ((g o x) ^ p) ∂volume := by
        have hsum_int : ∀ s : Finset (Option (Fin n)),
            ∫⁻ x in slSiegelTupleSet n n, ∑ o ∈ s, ENNReal.ofReal ((g o x) ^ p) ∂volume =
              ∑ o ∈ s, ∫⁻ x in slSiegelTupleSet n n, ENNReal.ofReal ((g o x) ^ p) ∂volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert o s ho ih =>
            simp_rw [Finset.sum_insert ho]
            rw [lintegral_add_left (hmeas_g o), ih]
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun o _ ↦ hmeas_g o), hsum_int]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr fun o _ ↦ hg_lt o)

private def slMulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun A i j := (B * Matrix.of A) i j
  map_add' A C := by
    funext i j; simp only [Pi.add_apply]
    change (B * (Matrix.of A + Matrix.of C)) i j = (B * Matrix.of A) i j + (B * Matrix.of C) i j
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' c A := by
    funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (B * (c • Matrix.of A)) i j = c * (B * Matrix.of A) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

private lemma det_slMulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (slMulLeftLin B) = B.det ^ n := by
  let e : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun A j i ↦ A i j, invFun := fun A i j ↦ A j i
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hconj : e.toLinearMap.comp ((slMulLeftLin B).comp e.symm.toLinearMap) =
      LinearMap.pi fun j : Fin n ↦ (Matrix.toLin' B).comp (LinearMap.proj j) := by
    refine LinearMap.ext fun A ↦ funext fun j ↦ funext fun i ↦ ?_
    simp [slMulLeftLin, Matrix.mulVec, dotProduct, Matrix.mul_apply, e]
  have hdet := LinearMap.det_conj (slMulLeftLin B) e
  rw [hconj, LinearMap.det_pi] at hdet
  rw [← hdet]; simp [LinearMap.det_toLin']

private noncomputable def slGlPosHaar (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  (volume.restrict {A : Fin n → Fin n → ℝ | 0 < (Matrix.of A).det}).withDensity
    (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))

private def slPosRealSubgroup : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < (u : ℝ)}
  mul_mem' ha hb := by change (0 : ℝ) < ((_ * _ : ℝˣ) : ℝ); rw [Units.val_mul]; exact mul_pos ha hb
  one_mem' := by change (0 : ℝ) < ((1 : ℝˣ) : ℝ); simp
  inv_mem' ha := by
    change (0 : ℝ) < ((_⁻¹ : ℝˣ) : ℝ); rw [Units.val_inv_eq_inv_val]; exact inv_pos.mpr ha

private lemma slPosReal_isInducing :
    IsInducing (fun u : slPosRealSubgroup ↦ (u.1 : ℝ)) := by
  let f : slPosRealSubgroup → ℝ := fun u ↦ (u.1 : ℝ)
  have hf_cont : Continuous f := Units.continuous_val.comp continuous_subtype_val
  let invR : ℝ → ℝ × ℝᵐᵒᵖ := fun x ↦ (x, MulOpposite.op x⁻¹)
  have hcomp : (fun u : slPosRealSubgroup ↦ Units.embedProduct ℝ u.1) = invR ∘ f := by
    funext u; exact Prod.ext rfl (MulOpposite.unop_injective (Units.val_inv_eq_inv_val u.1))
  have hEmb_ind : IsInducing (fun u : slPosRealSubgroup ↦ Units.embedProduct ℝ u.1) :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  have hinv_cont : ContinuousOn invR (Set.range f) := by
    refine ContinuousOn.prodMk continuousOn_id (MulOpposite.continuous_op.comp_continuousOn ?_)
    refine continuousOn_inv₀.mono fun x hx ↦ ?_
    rcases hx with ⟨u, rfl⟩; exact u.2.ne'
  rw [isInducing_iff_nhds]; intro u
  refine le_antisymm hf_cont.continuousAt.tendsto.le_comap ?_
  have h1 : nhds u = comap (invR ∘ f) (nhds (invR (f u))) := by
    have hpt : Units.embedProduct ℝ u.1 = invR (f u) := congrFun hcomp u
    rw [← hcomp, ← hpt]; exact hEmb_ind.nhds_eq_comap u
  rw [h1, ← Filter.comap_comap]
  have hmem : Set.range f ∈ nhds (f u) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds u.2) fun x hx ↦
      ⟨⟨Units.mk0 x (hx : (0 : ℝ) < x).ne',
        show (0 : ℝ) < (Units.mk0 x (hx : (0 : ℝ) < x).ne' : ℝ) from hx⟩, rfl⟩
  exact Filter.comap_mono (hinv_cont.continuousAt hmem).tendsto.le_comap

private def slConeMap (n : ℕ) (p : slPosRealSubgroup × SL(n, ℝ)) : Fin n → Fin n → ℝ :=
  fun i j ↦ (p.1.1 : ℝ) * p.2.1 i j

/-- **Siegel log-moment integrability**: for every `n ≥ 1`, left Haar measure `μ` on
`SL(n, ℝ)`, and exponent `p : ℕ`, the function `(1 + Real.log (2 + ∑ i j, |g i j|)) ^ p`
is Lebesgue-integrable over `Dynamics.siegelLeftSet n`. -/
theorem lintegral_log_norm_pow_siegelLeftSet_lt_top {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (Matrix.SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] (p : ℕ) :
    ∫⁻ g in Dynamics.siegelLeftSet n,
      ENNReal.ofReal ((1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |g.1 i j|)) ^ p) ∂μ < ⊤ := by
  have : LocallyCompactSpace SL(n, ℝ) := locallyCompactSpace_slReal n
  have : SecondCountableTopology SL(n, ℝ) := secondCountableTopology_slReal n
  have : BorelSpace slPosRealSubgroup := by
    refine ⟨?_⟩
    change (inferInstance : MeasurableSpace slPosRealSubgroup) = borel slPosRealSubgroup
    have hms : (inferInstance : MeasurableSpace slPosRealSubgroup) =
        MeasurableSpace.comap (fun u : slPosRealSubgroup ↦ (u.1 : ℝ)) inferInstance := by
      change MeasurableSpace.comap Subtype.val (MeasurableSpace.comap Units.val inferInstance) = _
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hms, BorelSpace.measurable_eq (α := ℝ), ← borel_comap, ← slPosReal_isInducing.eq_induced]
  have : LocallyCompactSpace slPosRealSubgroup := by
    have : LocallyCompactSpace ℝˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
    have hopen : IsOpen (slPosRealSubgroup : Set ℝˣ) := by
      rw [show (slPosRealSubgroup : Set ℝˣ) = {u : ℝˣ | (0 : ℝ) < (u : ℝ)} from rfl]
      exact isOpen_lt continuous_const Units.continuous_val
    exact hopen.locallyCompactSpace
  have : SecondCountableTopology slPosRealSubgroup := slPosReal_isInducing.secondCountableTopology
  let posDetSet : Set (Fin n → Fin n → ℝ) := {A | 0 < (Matrix.of A).det}
  have hcont_det : Continuous (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply i j)
  have hopen_posDet : IsOpen posDetSet := isOpen_lt continuous_const hcont_det
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hΦ_mem : ∀ q : slPosRealSubgroup × SL(n, ℝ), slConeMap n q ∈ posDetSet := fun q ↦ by
    change 0 < (Matrix.of (slConeMap n q)).det
    have hmat : Matrix.of (slConeMap n q) = (q.1.1 : ℝ) • q.2.1 := by ext i j; rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin, q.2.2, mul_one]
    exact pow_pos q.1.2 n
  have hΦ_open : IsOpenEmbedding (slConeMap n) := by
    let toSub : slPosRealSubgroup × SL(n, ℝ) → posDetSet := fun q ↦ ⟨slConeMap n q, hΦ_mem q⟩
    let invSub : posDetSet → slPosRealSubgroup × SL(n, ℝ) := fun A ↦
      let t : ℝ := (Matrix.of A.1).det ^ (n : ℝ)⁻¹
      have ht_pos : 0 < t := Real.rpow_pos_of_pos A.2 _
      have ht_pow : t ^ n = (Matrix.of A.1).det := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_mul A.2.le, inv_mul_cancel₀ hn_pos.ne',
          Real.rpow_one]
      (⟨Units.mk0 t ht_pos.ne', show (0 : ℝ) < (Units.mk0 t ht_pos.ne' : ℝ) from ht_pos⟩,
       ⟨t⁻¹ • Matrix.of A.1, by
         rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow, inv_mul_cancel₀ A.2.ne']⟩)
    have hto_cont : Continuous toSub := Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        ((Units.continuous_val.comp continuous_subtype_val).comp continuous_fst).mul
          (((continuous_apply j).comp ((continuous_apply i).comp
            Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)).comp continuous_snd)) _
    have ht_cont : Continuous (fun A : posDetSet ↦ (Matrix.of A.1).det ^ (n : ℝ)⁻¹) :=
      (hcont_det.comp continuous_subtype_val).rpow_const fun A ↦ Or.inl A.2.ne'
    have hinv_cont : Continuous invSub := Continuous.prodMk
      (slPosReal_isInducing.continuous_iff.mpr ht_cont)
      (Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
        (ht_cont.inv₀ fun A ↦ (Real.rpow_pos_of_pos A.2 _).ne').mul
          ((continuous_apply_apply i j).comp continuous_subtype_val)) _)
    have hleft : LeftInverse invSub toSub := fun ⟨u, g⟩ ↦ by
      have hu_pos : 0 < (u.1 : ℝ) := u.2
      have hdet : (Matrix.of (slConeMap n (u, g))).det = (u.1 : ℝ) ^ n := by
        have hmat : Matrix.of (slConeMap n (u, g)) = (u.1 : ℝ) • g.1 := by ext i j; rfl
        rw [hmat, Matrix.det_smul, Fintype.card_fin, g.2, mul_one]
      have ht : (Matrix.of (slConeMap n (u, g))).det ^ (n : ℝ)⁻¹ = (u.1 : ℝ) := by
        rw [hdet, ← Real.rpow_natCast (u.1 : ℝ) n, ← Real.rpow_mul hu_pos.le,
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      apply Prod.ext
      · exact Subtype.ext (Units.ext (by simpa [invSub, toSub] using ht))
      · exact Subtype.ext (by
          ext i j; simp [invSub, toSub, slConeMap, ht])
    have hright : RightInverse invSub toSub := fun A ↦ Subtype.ext (by
      funext i j
      have ht_pos : 0 < (Matrix.of A.1).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos A.2 _
      simp [toSub, invSub, slConeMap, mul_inv_cancel_left₀ ht_pos.ne'])
    exact hopen_posDet.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.isOpenEmbedding ⟨⟨toSub, invSub, hleft, hright⟩, hto_cont, hinv_cont⟩)
  have hΦ_me : MeasurableEmbedding (slConeMap n) := hΦ_open.measurableEmbedding
  have hgl_pre : ∀ (B : Matrix (Fin n) (Fin n) ℝ), 0 < B.det →
      ∀ {E : Set (Fin n → Fin n → ℝ)}, MeasurableSet E →
        slGlPosHaar n (slMulLeftLin B ⁻¹' E) = slGlPosHaar n E := by
    intro B hB E hE
    have hL_cont : Continuous (slMulLeftLin B) := LinearMap.continuous_of_finiteDimensional _
    have hdet_pos : 0 < LinearMap.det (slMulLeftLin B) := by
      rw [det_slMulLeftLin]; exact pow_pos hB n
    have hmap_vol : Measure.map (slMulLeftLin B) (volume : Measure (Fin n → Fin n → ℝ)) =
        ENNReal.ofReal ((B.det ^ n)⁻¹) • volume := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_pos.ne', det_slMulLeftLin,
        abs_of_pos (inv_pos.mpr (pow_pos hB n))]
    have hdens_meas : Measurable (fun A : Fin n → Fin n → ℝ ↦
        ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
      ((hcont_det.measurable.pow_const n).inv).ennreal_ofReal
    have hpre_pos : slMulLeftLin B ⁻¹' posDetSet = posDetSet := by
      ext A; change 0 < (B * Matrix.of A).det ↔ 0 < (Matrix.of A).det
      rw [Matrix.det_mul]; exact mul_pos_iff_of_pos_left hB
    let gfn : (Fin n → Fin n → ℝ) → ℝ≥0∞ :=
      (posDetSet ∩ E).indicator (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))
    have hg_meas : Measurable gfn := hdens_meas.indicator (hopen_posDet.measurableSet.inter hE)
    have hcomp : ∀ A, gfn (slMulLeftLin B A) = ENNReal.ofReal ((B.det ^ n)⁻¹) *
        (posDetSet ∩ slMulLeftLin B ⁻¹' E).indicator
          (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) A := fun A ↦ by
      dsimp only [gfn]
      by_cases hA : A ∈ posDetSet ∩ slMulLeftLin B ⁻¹' E
      · have hLA : slMulLeftLin B A ∈ posDetSet ∩ E := by
          refine ⟨?_, hA.2⟩
          change A ∈ slMulLeftLin B ⁻¹' posDetSet
          rw [hpre_pos]
          exact hA.1
        rw [Set.indicator_of_mem hLA, Set.indicator_of_mem hA,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hB n).le)]
        congr 1; change (((B * Matrix.of A).det) ^ n)⁻¹ = _; rw [Matrix.det_mul, mul_pow, mul_inv]
      · have hLA : slMulLeftLin B A ∉ posDetSet ∩ E := fun h ↦ by
          refine hA ⟨?_, h.2⟩
          have h1 : A ∈ slMulLeftLin B ⁻¹' posDetSet := h.1
          rwa [hpre_pos] at h1
        rw [Set.indicator_of_notMem hLA, Set.indicator_of_notMem hA, mul_zero]
    have hlint_eq : ∫⁻ A, gfn (slMulLeftLin B A) ∂volume =
        ENNReal.ofReal ((B.det ^ n)⁻¹) * ∫⁻ C, gfn C ∂volume := by
      rw [← lintegral_map hg_meas hL_cont.measurable, hmap_vol, lintegral_smul_measure, smul_eq_mul]
    have hlhs : ∫⁻ A, gfn (slMulLeftLin B A) ∂volume =
        ENNReal.ofReal ((B.det ^ n)⁻¹) * slGlPosHaar n (slMulLeftLin B ⁻¹' E) := by
      simp_rw [hcomp]
      rw [lintegral_const_mul _ (hdens_meas.indicator
          (hopen_posDet.measurableSet.inter (hL_cont.measurable hE))),
        slGlPosHaar, withDensity_apply _ (hL_cont.measurable hE),
        Measure.restrict_restrict (hL_cont.measurable hE),
        ← lintegral_indicator ((hL_cont.measurable hE).inter hopen_posDet.measurableSet),
        Set.inter_comm]
    have hrhs : ∫⁻ C, gfn C ∂volume = slGlPosHaar n E := by
      rw [slGlPosHaar, withDensity_apply _ hE, Measure.restrict_restrict hE,
        ← lintegral_indicator (hE.inter hopen_posDet.measurableSet), Set.inter_comm]
    rw [hlhs, hrhs] at hlint_eq
    exact (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hB n))).ne' ENNReal.ofReal_ne_top).mp hlint_eq
  let μH : Measure (slPosRealSubgroup × SL(n, ℝ)) := (slGlPosHaar n).comap (slConeMap n)
  have hμH_apply : ∀ {E : Set (slPosRealSubgroup × SL(n, ℝ))}, MeasurableSet E →
      μH E = slGlPosHaar n (slConeMap n '' E) := fun hE ↦
    Measure.comap_apply (slConeMap n) hΦ_me.injective hΦ_me.measurableSet_image' _ hE
  have hμH_inv : μH.IsMulLeftInvariant := ⟨fun x ↦ by
    ext E hE
    rw [Measure.map_apply (continuous_const_mul x).measurable hE,
      hμH_apply ((continuous_const_mul x).measurable hE), hμH_apply hE]
    have hB_pos : 0 < (Matrix.of (slConeMap n x)).det := hΦ_mem x
    have hpre_eq : slConeMap n '' ((x * ·) ⁻¹' E) =
        slMulLeftLin (Matrix.of (slConeMap n x)) ⁻¹' (slConeMap n '' E) := by
      ext A; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨x * y, hy, ?_⟩
        funext i j
        simp only [slConeMap, slMulLeftLin, Matrix.mul_apply, Finset.mul_sum, Prod.fst_mul,
          Prod.snd_mul, Subgroup.coe_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · rintro ⟨z, hz, hAz⟩
        have hA_pos : A ∈ posDetSet := by
          have hdet_mul : (Matrix.of (slConeMap n x)).det * (Matrix.of A).det =
              (Matrix.of (slConeMap n z)).det := by
            rw [← Matrix.det_mul]; exact congrArg (fun M ↦ (Matrix.of M).det) hAz.symm
          exact (mul_pos_iff_of_pos_left hB_pos).mp (hdet_mul.symm ▸ hΦ_mem z)
        have hrange : Set.range (slConeMap n) = posDetSet := by
          ext M; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hΦ_mem q, fun hM ↦ ?_⟩
          let t : ℝ := (Matrix.of M).det ^ (n : ℝ)⁻¹
          have ht_pos : 0 < t := Real.rpow_pos_of_pos hM _
          have ht_pow : t ^ n = (Matrix.of M).det := by
            rw [← Real.rpow_natCast t n, ← Real.rpow_mul hM.le, inv_mul_cancel₀ hn_pos.ne',
              Real.rpow_one]
          refine ⟨(⟨Units.mk0 t ht_pos.ne',
              show (0 : ℝ) < (Units.mk0 t ht_pos.ne' : ℝ) from ht_pos⟩,
            ⟨t⁻¹ • Matrix.of M, by
              rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow, inv_mul_cancel₀ hM.ne']⟩),
            ?_⟩
          funext i j; simp [slConeMap, mul_inv_cancel_left₀ ht_pos.ne']
        rcases (hrange ▸ hA_pos : A ∈ Set.range (slConeMap n)) with ⟨y, rfl⟩
        have heq : slConeMap n (x * y) = slConeMap n z := by
          rw [hAz]; funext i j
          simp only [slConeMap, slMulLeftLin, Matrix.mul_apply, Finset.mul_sum, Prod.fst_mul,
            Prod.snd_mul, Subgroup.coe_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        exact ⟨y, hΦ_me.injective heq ▸ hz, rfl⟩
    rw [hpre_eq, hgl_pre _ hB_pos (hΦ_me.measurableSet_image' hE)]⟩
  have hμH_fin : IsFiniteMeasureOnCompacts μH := ⟨fun K hK ↦ by
    rw [hμH_apply hK.measurableSet, slGlPosHaar,
      withDensity_apply _ (hΦ_me.measurableSet_image' hK.measurableSet)]
    have hK_img : IsCompact (slConeMap n '' K) := hK.image hΦ_open.continuous
    have hf_cont : ContinuousOn (fun A : Fin n → Fin n → ℝ ↦ ((Matrix.of A).det ^ n)⁻¹)
        (slConeMap n '' K) :=
      ContinuousOn.inv₀ ((hcont_det.continuousOn).pow n) fun A ⟨q, _, hq⟩ ↦
        pow_ne_zero n (hq ▸ hΦ_mem q).ne'
    obtain ⟨M, hM⟩ := hK_img.exists_bound_of_continuousOn hf_cont
    have hle : ∫⁻ A in slConeMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
        ∂(volume.restrict posDetSet) ≤ ENNReal.ofReal M * volume (slConeMap n '' K) := by
      calc ∫⁻ A in slConeMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict posDetSet)
          ≤ ∫⁻ _ in slConeMap n '' K, ENNReal.ofReal M ∂(volume.restrict posDetSet) :=
            setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun A hA ↦
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hM A hA)))
        _ = ENNReal.ofReal M * (volume.restrict posDetSet) (slConeMap n '' K) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal M * volume (slConeMap n '' K) :=
            mul_le_mul_right (Measure.restrict_le_self _) _
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_img.measure_lt_top)⟩
  have hμH_open : Measure.IsOpenPosMeasure μH := ⟨fun U hU ⟨p₀, hp₀⟩ ↦ by
    rw [hμH_apply hU.measurableSet, slGlPosHaar,
      withDensity_apply _ (hΦ_open.isOpenMap U hU).measurableSet]
    let c : ℝ := ((Matrix.of (slConeMap n p₀)).det ^ n)⁻¹ / 2
    have hc_pos : 0 < c := half_pos (inv_pos.mpr (pow_pos (hΦ_mem p₀) n))
    let V : Set (Fin n → Fin n → ℝ) :=
      (slConeMap n '' U) ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}
    have hV_sub_pos : V ⊆ posDetSet := by rintro A ⟨⟨q, _, rfl⟩, _⟩; exact hΦ_mem q
    have hV_open : IsOpen V := by
      have hopen2 : IsOpen (posDetSet ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) :=
        (ContinuousOn.inv₀ (hcont_det.continuousOn.pow n)
          fun A (hA : 0 < (Matrix.of A).det) ↦ pow_ne_zero n hA.ne').isOpen_inter_preimage
          hopen_posDet isOpen_Ioi
      have hV_eq : V = (slConeMap n '' U) ∩
          (posDetSet ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) := by
        ext A; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hV_sub_pos ⟨h1, h2⟩, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hV_eq]; exact (hΦ_open.isOpenMap U hU).inter hopen2
    have hV_ne : V.Nonempty := by
      have hpos : 0 < ((Matrix.of (slConeMap n p₀)).det ^ n)⁻¹ :=
        inv_pos.mpr (pow_pos (hΦ_mem p₀) n)
      exact ⟨slConeMap n p₀, ⟨p₀, hp₀, rfl⟩, by change c < _; dsimp [c]; linarith⟩
    refine ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (hV_open.measure_pos volume hV_ne).ne') ?_)
    calc ENNReal.ofReal c * volume V
        = ENNReal.ofReal c * (volume.restrict posDetSet) V := by
          rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr hV_sub_pos]
      _ = ∫⁻ _ in V, ENNReal.ofReal c ∂(volume.restrict posDetSet) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ A in V, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ∂(volume.restrict posDetSet) :=
          setLIntegral_mono_ae
            (((hcont_det.measurable.pow_const n).inv).ennreal_ofReal.aemeasurable)
            (Eventually.of_forall fun _ hA ↦ ENNReal.ofReal_le_ofReal hA.2.le)
      _ ≤ ∫⁻ A in slConeMap n '' U, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict posDetSet) := lintegral_mono_set Set.inter_subset_left⟩
  have : μH.IsHaarMeasure := ⟨⟩
  let μR : Measure slPosRealSubgroup := Measure.haar
  let μProd : Measure (slPosRealSubgroup × SL(n, ℝ)) := μR.prod μ
  have hμH_eq : μH = Measure.haarScalarFactor μH μProd • μProd :=
    Measure.isMulLeftInvariant_eq_smul μH μProd
  have hc_pos : 0 < Measure.haarScalarFactor μH μProd :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μH μProd
  let J : Set slPosRealSubgroup := {u : slPosRealSubgroup | (1 / 2 : ℝ) < (u.1 : ℝ) ∧ (u.1 : ℝ) < 1}
  have hJ_open : IsOpen J :=
    (isOpen_lt continuous_const (Units.continuous_val.comp continuous_subtype_val)).inter
      (isOpen_lt (Units.continuous_val.comp continuous_subtype_val) continuous_const)
  have hJ_pos : 0 < μR J := hJ_open.measure_pos μR
    ⟨⟨Units.mk0 (3 / 4 : ℝ) (by norm_num),
      show (0 : ℝ) < (Units.mk0 (3 / 4 : ℝ) (by norm_num) : ℝ) from by norm_num⟩,
      by norm_num, by norm_num⟩
  have hS_meas : MeasurableSet (Dynamics.siegelLeftSet n) :=
    (Dynamics.isOpen_siegelLeftSet n).measurableSet
  let F : SL(n, ℝ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal ((1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |g.1 i j|)) ^ p)
  have hF_meas : Measurable F := by
    have hsum : Measurable fun g : SL(n, ℝ) ↦ ∑ i : Fin n, ∑ j : Fin n, |g.1 i j| := by
      have hg_mat : Measurable (fun g : SL(n, ℝ) ↦ (g.1 : Fin n → Fin n → ℝ)) :=
        measurable_subtype_coe
      have hentry : ∀ i j : Fin n, Measurable (fun A : Fin n → Fin n → ℝ ↦ |A i j|) :=
        fun i j ↦ (continuous_apply_apply i j).abs.measurable
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (hentry i j).comp hg_mat
    exact ((((hsum.const_add (2 : ℝ)).log.const_add (1 : ℝ)).pow_const p).ennreal_ofReal)
  let G : (Fin n → Fin n → ℝ) → ℝ≥0∞ := fun A ↦
    ENNReal.ofReal ((1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |A i j|)) ^ p)
  have hG_meas : Measurable G := by
    have hsum : Measurable fun A : Fin n → Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((continuous_apply_apply i j).abs).measurable
    exact ((((hsum.const_add (2 : ℝ)).log.const_add (1 : ℝ)).pow_const p).ennreal_ofReal)
  let colsEquiv : (Fin n → Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin n)) :=
    fun A i ↦ WithLp.toLp 2 (A i)
  have hcols_mp : MeasurePreserving colsEquiv volume volume :=
    volume_preserving_pi fun _ : Fin n ↦ PiLp.volume_preserving_toLp (Fin n)
  let L_fun : (Fin n → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |(x i).ofLp j|)) ^ p)
  have hL_meas : Measurable L_fun := by
    have hsum : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, |(x i).ofLp j| :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (((EuclideanSpace.proj j).continuous.comp (continuous_apply i)).abs).measurable
    exact ((((hsum.const_add (2 : ℝ)).log.const_add (1 : ℝ)).pow_const p).ennreal_ofReal)
  let annulus : Set (Fin n → Fin n → ℝ) :=
    {A | ∃ t ∈ Icc ((1 : ℝ) / 2) 1, ∃ g ∈ Dynamics.siegelLeftSet n, Matrix.of A = t • g.1}
  have himg_sub : slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n) ⊆ annulus := by
    rintro A ⟨⟨u, g⟩, ⟨hu, hg⟩, rfl⟩
    exact ⟨(u.1 : ℝ), ⟨hu.1.le, hu.2.le⟩, g, hg, by ext i j; rfl⟩
  have hann_sub : annulus ⊆ colsEquiv ⁻¹' slSiegelTupleSet n n := by
    rintro A ⟨t, ht, g, hg, hA⟩
    have hA' : A = fun i j ↦ t * g.1 i j := by
      ext i j; simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hA
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hcols_eq : colsEquiv A = fun j ↦ t • Dynamics.matrixCols g.1ᵀ j := by
      funext j; ext i; simp [colsEquiv, hA']
    have hgs_eq : ∀ k : Fin n, gramSchmidt ℝ (colsEquiv A) k =
        t • gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k := fun k ↦ by
      rw [hcols_eq]
      induction k using WellFoundedLT.induction with | ind k ih =>
      rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_Iio.mp hj), Submodule.starProjection_singleton,
        Submodule.starProjection_singleton]
      simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
      congr 1; rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 ht_pos.ne'), mul_comm]
    have hdet : g.1ᵀ.det ≠ 0 := by simp [g.2]
    have hli : LinearIndependent ℝ (Dynamics.matrixCols g.1ᵀ) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hmul : g.1ᵀ.mulVec c = 0 := by
        ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hc
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Dynamics.matrixCols_apply_ofLp] at hi
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
      exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) i
    rw [Dynamics.siegelLeftSet_def] at hg
    have hg' : (⟨g.1ᵀ, by simp [g.2]⟩ : SL(n, ℝ)) ∈ Dynamics.siegelRightSet n := hg
    rw [Dynamics.siegelRightSet_def] at hg'
    have hg_and :
        (∀ j k : Fin n, j < k →
          |⟪gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j, Dynamics.matrixCols g.1ᵀ k⟫_ℝ /
            ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖ ^ 2| < 1) ∧
        (∀ k : Fin n,
          ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
            ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖ <
              Dynamics.siegelBound n k.val) := hg'
    rcases hg_and with ⟨hg_shear, hg_norm⟩
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · rw [hgs_eq k]; exact smul_ne_zero ht_pos.ne' (gramSchmidt_ne_zero k hli)
    · rw [hgs_eq j, hcols_eq, inner_smul_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, RCLike.conj_to_real, ← mul_assoc, ← sq,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht_pos.ne')]
      exact hg_shear j k hjk
    · simp_rw [hgs_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_const, Fin.card_Iio k]
      have hpow : t ^ (n - k.val) * t ^ k.val = t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
      have hprod_nn : 0 ≤ ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖ :=
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc t ^ (n - k.val) * ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
            (t ^ k.val * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖)
          = t ^ n * (‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖) := by
            rw [← hpow]; ring
        _ ≤ 1 * (‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (Dynamics.matrixCols g.1ᵀ) j‖) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ ht_pos.le ht.2) hprod_nn
        _ < Dynamics.siegelBound n k.val := by rw [one_mul]; exact hg_norm k
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hF_bd : ∀ q ∈ J ×ˢ Dynamics.siegelLeftSet n,
      F q.2 ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * G (slConeMap n q) := fun ⟨u, g⟩ ⟨hu, _⟩ ↦ by
    have hu_gt : (1 / 2 : ℝ) < (u.1 : ℝ) := hu.1
    have hu_pos : (0 : ℝ) < (u.1 : ℝ) := lt_trans (by norm_num) hu_gt
    set sg : ℝ := ∑ i : Fin n, ∑ j : Fin n, |g.1 i j|
    set su : ℝ := ∑ i : Fin n, ∑ j : Fin n, |slConeMap n (u, g) i j|
    have hsg_nn : 0 ≤ sg := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsu_nn : 0 ≤ su := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum_le : sg ≤ 2 * su := by
      dsimp only [sg, su]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change |g.1 i j| ≤ 2 * |(u.1 : ℝ) * g.1 i j|
      rw [abs_mul, abs_of_pos hu_pos]; nlinarith [abs_nonneg (g.1 i j)]
    have hlog_le : 1 + Real.log (2 + sg) ≤ 2 * (1 + Real.log (2 + su)) := by
      have h1 : Real.log (2 + sg) ≤ Real.log 2 + Real.log (2 + su) := by
        rw [← Real.log_mul (by norm_num) (by linarith only [hsu_nn])]
        exact Real.log_le_log (by linarith only [hsg_nn]) (by linarith only [hsum_le])
      have hpos : 0 ≤ Real.log (2 + su) := Real.log_nonneg (by linarith only [hsu_nn])
      linarith only [h1, hlog2_le, hpos]
    have hnn : 0 ≤ 1 + Real.log (2 + sg) := by
      linarith only [Real.log_nonneg (by linarith only [hsg_nn] : (1 : ℝ) ≤ 2 + sg)]
    calc F g ≤ ENNReal.ofReal ((2 * (1 + Real.log (2 + su))) ^ p) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnn hlog_le p)
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * G (slConeMap n (u, g)) := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  have hdet_bd : ∀ A ∈ slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n),
      ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) := by
    rintro A ⟨⟨u, g⟩, ⟨hu, _⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hmat : Matrix.of (slConeMap n (u, g)) = (u.1 : ℝ) • g.1 := by ext i j; rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin, g.2, mul_one, ← pow_mul]
    have hhalf_le : ((1 / 2 : ℝ) ^ (n * n)) ≤ (u.1 : ℝ) ^ (n * n) :=
      pow_le_pow_left₀ (by norm_num) hu.1.le _
    calc ((u.1 : ℝ) ^ (n * n))⁻¹ ≤ ((1 / 2 : ℝ) ^ (n * n))⁻¹ := inv_anti₀ (by positivity) hhalf_le
      _ = (2 : ℝ) ^ (n * n) := by rw [one_div, inv_pow, inv_inv]
  have hμH_lt : ∫⁻ q in J ×ˢ Dynamics.siegelLeftSet n, F q.2 ∂μH < ⊤ := by
    have hJS_meas : MeasurableSet (J ×ˢ Dynamics.siegelLeftSet n) :=
      hJ_open.measurableSet.prod hS_meas
    have hΦJS_meas : MeasurableSet (slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n)) :=
      hΦ_me.measurableSet_image' hJS_meas
    have hmap_le : ∀ E, MeasurableSet E → Measure.map (slConeMap n) μH E ≤ slGlPosHaar n E :=
      fun E hE ↦ by
        rw [Measure.map_apply hΦ_me.measurable hE,
          Measure.comap_preimage _ _ hΦ_me.injective hΦ_me.measurable
            (fun t ht ↦ (hΦ_me.measurableSet_image' ht).nullMeasurableSet) hE]
        exact measure_mono Set.inter_subset_left
    have hG_lint : ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n), G A ∂(slGlPosHaar n) <
        ⊤ := by
      have hwd : ∀ s, MeasurableSet s →
          (slGlPosHaar n).restrict s =
            ((volume.restrict posDetSet).restrict s).withDensity
              (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
        fun s hs ↦ restrict_withDensity hs _
      have hdens_m : Measurable (fun A : Fin n → Fin n → ℝ ↦
          ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
        ((hcont_det.measurable.pow_const n).inv).ennreal_ofReal
      rw [hwd _ hΦJS_meas,
        lintegral_withDensity_eq_lintegral_mul₀ hdens_m.aemeasurable hG_meas.aemeasurable]
      calc ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n),
              ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) * G A ∂(volume.restrict posDetSet)
          ≤ ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n),
              ENNReal.ofReal ((2 : ℝ) ^ (n * n)) * G A ∂(volume.restrict posDetSet) :=
            setLIntegral_mono_ae (hG_meas.const_mul _).aemeasurable
              (Eventually.of_forall fun A hA ↦ mul_le_mul' (hdet_bd A hA) le_rfl)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
              ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n), G A
                ∂(volume.restrict posDetSet) :=
            lintegral_const_mul _ hG_meas
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
              ∫⁻ A in colsEquiv ⁻¹' slSiegelTupleSet n n, G A ∂volume :=
            mul_le_mul' le_rfl ((lintegral_mono_set (himg_sub.trans hann_sub)).trans
              (lintegral_mono' (Measure.le_iff.mpr fun A hA ↦ by
                rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
                exact Measure.restrict_le_self _) le_rfl))
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
              ∫⁻ x in slSiegelTupleSet n n, L_fun x ∂volume := by
            congr 1
            have hL_ind : Measurable ((slSiegelTupleSet n n).indicator L_fun) :=
              hL_meas.indicator (measurableSet_slSiegelTupleSet n n)
            rw [← lintegral_indicator (hcols_mp.measurable (measurableSet_slSiegelTupleSet n n)),
              ← lintegral_indicator (measurableSet_slSiegelTupleSet n n),
              ← hcols_mp.map_eq, lintegral_map hL_ind hcols_mp.measurable]
            congr 1
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_log_norm_pow_slSiegelTupleSet_lt_top n hn p)
    calc ∫⁻ q in J ×ˢ Dynamics.siegelLeftSet n, F q.2 ∂μH
        ≤ ∫⁻ q in J ×ˢ Dynamics.siegelLeftSet n,
            ENNReal.ofReal ((2 : ℝ) ^ p) * G (slConeMap n q) ∂μH :=
          setLIntegral_mono_ae ((hG_meas.comp hΦ_me.measurable).const_mul _).aemeasurable
            (Eventually.of_forall hF_bd)
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∫⁻ q in J ×ˢ Dynamics.siegelLeftSet n, G (slConeMap n q) ∂μH :=
          lintegral_const_mul _ (hG_meas.comp hΦ_me.measurable)
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n), G A
              ∂(Measure.map (slConeMap n) μH) := by
          congr 1
          rw [← lintegral_indicator hJS_meas, ← lintegral_indicator hΦJS_meas,
            lintegral_map (hG_meas.indicator hΦJS_meas) hΦ_me.measurable]
          congr 1; funext q
          by_cases hq : q ∈ J ×ˢ Dynamics.siegelLeftSet n
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mem_image_of_mem _ hq)]
          · have hq' : slConeMap n q ∉ slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n) :=
              fun ⟨q', hq', heq⟩ ↦ hq (hΦ_me.injective heq ▸ hq')
            rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∫⁻ A in slConeMap n '' (J ×ˢ Dynamics.siegelLeftSet n), G A ∂(slGlPosHaar n) := by
          gcongr
          exact Measure.le_iff.mpr fun s hs ↦ hmap_le s hs
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lint
  have hprod_eq : ∫⁻ q in J ×ˢ Dynamics.siegelLeftSet n, F q.2 ∂μH =
      (Measure.haarScalarFactor μH μProd : ℝ≥0∞) *
        (μR J * ∫⁻ g in Dynamics.siegelLeftSet n, F g ∂μ) := by
    nth_rw 1 [hμH_eq]
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator (hJ_open.measurableSet.prod hS_meas)]
    have hind : (J ×ˢ Dynamics.siegelLeftSet n).indicator (fun q : slPosRealSubgroup × SL(n, ℝ) ↦
        F q.2) = fun q ↦ J.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 *
          (Dynamics.siegelLeftSet n).indicator F q.2 := by
      ext ⟨u, g⟩
      by_cases hu : u ∈ J <;> by_cases hg : g ∈ Dynamics.siegelLeftSet n <;>
        simp [Set.mem_prod, hu, hg]
    rw [hind, lintegral_prod_mul (measurable_const.indicator hJ_open.measurableSet).aemeasurable
      (hF_meas.indicator hS_meas).aemeasurable]
    rw [lintegral_indicator hJ_open.measurableSet, lintegral_indicator hS_meas,
      setLIntegral_const, one_mul]
  rw [hprod_eq] at hμH_lt
  by_contra! htop
  have htop' : ∫⁻ g in Dynamics.siegelLeftSet n, F g ∂μ = ⊤ := top_le_iff.mp htop
  rw [htop', ENNReal.mul_top hJ_pos.ne',
    ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_pos.ne')] at hμH_lt
  exact lt_irrefl ⊤ hμH_lt

/-- Positive witness: `SL(2, ℝ)` admits a left Haar measure for which `(1 + log (2 + ‖g‖₁)) ^ 2`
is Lebesgue-integrable over the Siegel set `Dynamics.siegelLeftSet 2`. -/
theorem lintegral_log_norm_pow_siegelLeftSet_sl2_lt_top :
    ∃ μ : Measure (Matrix.SpecialLinearGroup (Fin 2) ℝ),
      μ.IsHaarMeasure ∧
      ∫⁻ g in Dynamics.siegelLeftSet 2,
        ENNReal.ofReal ((1 + Real.log (2 + ∑ i : Fin 2, ∑ j : Fin 2, |g.1 i j|)) ^ 2) ∂μ < ⊤ := by
  have : LocallyCompactSpace SL(2, ℝ) := locallyCompactSpace_slReal 2
  exact ⟨Measure.haar, inferInstance, lintegral_log_norm_pow_siegelLeftSet_lt_top (by norm_num) _ 2⟩

end SiegelLogMoments

end BanachPropertyT
