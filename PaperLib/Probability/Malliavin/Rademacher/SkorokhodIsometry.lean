module

public import PaperLib.Probability.Malliavin.Rademacher.WalshBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Discrete Rademacher Malliavin Calculus: Skorokhod Isometry and Divergence `L²` Bounds

Discrete one-coordinate integration by parts for `L²` observables, exact discrete Skorokhod `L²`
isometry and upper bound for finite coordinate-independent sums, and an `L²` norm bound for the
discrete Rademacher divergence operator `HasRademacherDiv` via finite-truncation Skorokhod bounds
and duality against `InRademacherSobolev p`. All declarations in this module are proved under
standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.integral_mul_rademacherStdCoord_eq_integral_rademacherGrad`:
  one-coordinate discrete integration by parts `∫ H · (v · Y_k) = ∫ D_k H · v` for
  `H, v ∈ L²(rademacherSeqLaw p)` when `v` does not depend on coordinate `k`.
* `PaperLib.ProbabilityTheory.integral_sq_sum_mul_rademacherStdCoord_eq`: exact discrete
  Skorokhod `L²` isometry for finite sums `∑ k ∈ s, u_k · Y_k` of coordinate-independent `L²`
  integrands.
* `PaperLib.ProbabilityTheory.integral_sq_sum_mul_rademacherStdCoord_le`: discrete Skorokhod `L²`
  upper bound for finite sums `∑ k ∈ s, u_k · Y_k` of coordinate-independent `L²` integrands.
* `PaperLib.ProbabilityTheory.sqrt_integral_rademacherDiv_sq_le_of_trunc_bound`: `L²` norm bound
  for `HasRademacherDiv p u K` obtained from uniform finite-truncation Skorokhod bounds.

## References

* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng, *A simplified second-order Gaussian
  Poincaré inequality in discrete setting with applications*, Ann. Inst. H. Poincaré Probab. Stat.
  59(1), 271–302 (2023).
* N. Privault, *Stochastic Analysis in Discrete and Continuous Settings*, Lecture Notes in
  Mathematics 1982, Springer (2009).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Private Coordinate-Value and `L²` Helpers -/

private lemma rademacherStdCoord_update_one {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) (x : ℕ → ℝ) :
    rademacherStdCoord p k (Function.update x k 1) =
      (1 - p k) / Real.sqrt (p k * (1 - p k)) := by
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  rw [rademacherStdCoord_apply, Function.update_self,
    show (1 - p k) * p k = p k * (1 - p k) from mul_comm _ _]
  field_simp [hne]; ring

private lemma rademacherStdCoord_update_neg_one {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) (x : ℕ → ℝ) :
    rademacherStdCoord p k (Function.update x k (-1)) =
      -p k / Real.sqrt (p k * (1 - p k)) := by
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))).ne'
  rw [rademacherStdCoord_apply, Function.update_self,
    show (1 - p k) * p k = p k * (1 - p k) from mul_comm _ _]
  field_simp [hne]; ring

private lemma memLp_mul_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (k : ℕ) {v : (ℕ → ℝ) → ℝ} (hv : MemLp v 2 (rademacherSeqLaw p)) :
    MemLp (fun x ↦ v x * rademacherStdCoord p k x) 2 (rademacherSeqLaw p) := by
  let M : ℝ := (1 + |p k| + |1 - p k|) / |2 * Real.sqrt ((1 - p k) * p k)|
  refine MemLp.of_le_mul (c := M) hv
    (hv.aestronglyMeasurable.mul (measurable_rademacherStdCoord p k).aestronglyMeasurable) ?_
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]; gcongr
  rw [rademacherStdCoord_apply, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hx1 : |x k| = 1 := by rcases hx with h | h <;> simp [h]
  calc |x k - p k + (1 - p k)|
      ≤ |x k - p k| + |1 - p k| := abs_add_le _ _
    _ ≤ |x k| + |p k| + |1 - p k| := by gcongr; exact abs_sub _ _
    _ = 1 + |p k| + |1 - p k| := by rw [hx1]

private lemma rademacherGrad_eq_zero_of_update_inv {p : ℕ → ℝ} (k : ℕ)
    {v : (ℕ → ℝ) → ℝ} (hind : ∀ x c, v (Function.update x k c) = v x) (x : ℕ → ℝ) :
    rademacherGrad p k v x = 0 := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply, hind, hind,
    sub_self, mul_zero]

private lemma rademacherGrad_mul_rademacherStdCoord_ne {p : ℕ → ℝ} {k l : ℕ} (hkl : k ≠ l)
    (v : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p k (fun y ↦ v y * rademacherStdCoord p l y) x =
      rademacherGrad p k v x * rademacherStdCoord p l x := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
    rademacherStdCoord_update_ne p hkl.symm, rademacherStdCoord_update_ne p hkl.symm,
    rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  ring

private lemma rademacherGrad_update_inv_ne {p : ℕ → ℝ} {k l : ℕ} (hkl : k ≠ l)
    {v : (ℕ → ℝ) → ℝ} (hind : ∀ x c, v (Function.update x l c) = v x) (x : ℕ → ℝ) (c : ℝ) :
    rademacherGrad p k v (Function.update x l c) = rademacherGrad p k v x := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
    Function.update_comm hkl.symm, hind, Function.update_comm hkl.symm, hind,
    rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]

private lemma memLp_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure (ℕ → ℝ)}
    {f : ι → (ℕ → ℝ) → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure (ℕ → ℝ)}
    {f : ι → (ℕ → ℝ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure (ℕ → ℝ)}
    {f : ι → (ℕ → ℝ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_fun s hrest),
      ih hrest]

/-! ### 2. One-Coordinate Discrete Integration by Parts -/

/-- One-coordinate discrete integration by parts for `L²` observables: if `H, v ∈ L²(μ_p)` and
`v` does not depend on coordinate `k`, then `∫ H · (v · Y_k) dμ_p = ∫ (D_k H) · v dμ_p`. -/
theorem integral_mul_rademacherStdCoord_eq_integral_rademacherGrad {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) {H v : (ℕ → ℝ) → ℝ}
    (hH : MemLp H 2 (rademacherSeqLaw p)) (hv : MemLp v 2 (rademacherSeqLaw p))
    (hind : ∀ x c, v (Function.update x k c) = v x) :
    ∫ x, H x * (v x * rademacherStdCoord p k x) ∂(rademacherSeqLaw p) =
      ∫ x, rademacherGrad p k H x * v x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hint : Integrable (fun x ↦ H x * (v x * rademacherStdCoord p k x)) μ :=
    hH.integrable_mul (memLp_mul_rademacherStdCoord hpIcc k hv)
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
  simp_rw [hind, rademacherStdCoord_update_one hp k, rademacherStdCoord_update_neg_one hp k]
  simp_rw [← rademacherFlipPos_apply, ← rademacherFlipNeg_apply]
  let y1 : ℝ := (1 - p k) / Real.sqrt (p k * (1 - p k))
  let y2 : ℝ := -p k / Real.sqrt (p k * (1 - p k))
  have hi1 : Integrable (fun x ↦ p k * (rademacherFlipPos k H x * (v x * y1))) μ :=
    ((memLp_rademacherFlipPos hp k hH).integrable_mul (hv.mul_const y1)).const_mul _
  have hi2 : Integrable (fun x ↦ (1 - p k) * (rademacherFlipNeg k H x * (v x * y2))) μ :=
    ((memLp_rademacherFlipNeg hp k hH).integrable_mul (hv.mul_const y2)).const_mul _
  change p k * ∫ x, rademacherFlipPos k H x * (v x * y1) ∂μ +
      (1 - p k) * ∫ x, rademacherFlipNeg k H x * (v x * y2) ∂μ = _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [y1, y2]
  rw [rademacherGrad_apply]
  have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
  have hsq : Real.sqrt (p k * (1 - p k)) ^ 2 = p k * (1 - p k) := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]; rw [hsq]; ring

/-! ### 3. Discrete Skorokhod `L²` Isometry and Upper Bound -/

private lemma integral_mul_rademacherStdCoord_diag {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) {v : (ℕ → ℝ) → ℝ}
    (hv : MemLp v 2 (rademacherSeqLaw p))
    (hind : ∀ x c, v (Function.update x k c) = v x) :
    ∫ x, (v x * rademacherStdCoord p k x) * (v x * rademacherStdCoord p k x)
        ∂(rademacherSeqLaw p) =
      ∫ x, v x ^ 2 ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hvy : MemLp (fun x ↦ v x * rademacherStdCoord p k x) 2 μ :=
    memLp_mul_rademacherStdCoord hpIcc k hv
  have hint : Integrable (fun x ↦ (v x * rademacherStdCoord p k x) *
      (v x * rademacherStdCoord p k x)) μ := hvy.integrable_mul hvy
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
  simp_rw [hind, rademacherStdCoord_update_one hp k, rademacherStdCoord_update_neg_one hp k]
  let y1 : ℝ := (1 - p k) / Real.sqrt (p k * (1 - p k))
  let y2 : ℝ := -p k / Real.sqrt (p k * (1 - p k))
  have h1 : (fun x ↦ (v x * y1) * (v x * y1)) = fun x ↦ y1 ^ 2 * v x ^ 2 := by
    ext x; ring
  have h2 : (fun x ↦ (v x * y2) * (v x * y2)) = fun x ↦ y2 ^ 2 * v x ^ 2 := by
    ext x; ring
  change p k * ∫ x, (v x * y1) * (v x * y1) ∂μ +
      (1 - p k) * ∫ x, (v x * y2) * (v x * y2) ∂μ = _
  rw [h1, h2, integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
  have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
  have hsq : Real.sqrt (p k * (1 - p k)) ^ 2 = p k * (1 - p k) := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcoeff : p k * y1 ^ 2 + (1 - p k) * y2 ^ 2 = 1 := by
    dsimp only [y1, y2]
    field_simp [hne]; rw [hsq]; ring
  rw [hcoeff, one_mul]

private lemma integral_mul_rademacherStdCoord_offDiag {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {k l : ℕ} (hkl : k ≠ l) {uk ul : (ℕ → ℝ) → ℝ}
    (huk : MemLp uk 2 (rademacherSeqLaw p)) (hul : MemLp ul 2 (rademacherSeqLaw p))
    (hind_k : ∀ x c, uk (Function.update x k c) = uk x)
    (hind_l : ∀ x c, ul (Function.update x l c) = ul x) :
    ∫ x, (uk x * rademacherStdCoord p k x) * (ul x * rademacherStdCoord p l x)
        ∂(rademacherSeqLaw p) =
      ∫ x, rademacherGrad p l uk x * rademacherGrad p k ul x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hstep1 : ∫ x, (uk x * rademacherStdCoord p k x) * (ul x * rademacherStdCoord p l x) ∂μ =
      ∫ x, rademacherGrad p k (fun y ↦ ul y * rademacherStdCoord p l y) x * uk x ∂μ := by
    have hcomm : (fun x ↦ (uk x * rademacherStdCoord p k x) * (ul x * rademacherStdCoord p l x)) =
        fun x ↦ (ul x * rademacherStdCoord p l x) * (uk x * rademacherStdCoord p k x) := by
      ext x; ring
    rw [hcomm]
    exact integral_mul_rademacherStdCoord_eq_integral_rademacherGrad hp k
      (memLp_mul_rademacherStdCoord hpIcc l hul) huk hind_k
  have hstep2 : (fun x ↦ rademacherGrad p k (fun y ↦ ul y * rademacherStdCoord p l y) x * uk x) =
      fun x ↦ uk x * (rademacherGrad p k ul x * rademacherStdCoord p l x) := by
    ext x; rw [rademacherGrad_mul_rademacherStdCoord_ne hkl]; ring
  rw [hstep1, hstep2]
  exact integral_mul_rademacherStdCoord_eq_integral_rademacherGrad hp l huk
    (memLp_rademacherGrad hp k hul) (rademacherGrad_update_inv_ne hkl hind_l)

/-- Exact discrete Skorokhod `L²` isometry for finite coordinate-independent sums: if
`u_k ∈ L²(μ_p)` does not depend on coordinate `k` for each `k ∈ s`, then
`∫ (∑ k ∈ s, u_k Y_k)² dμ_p = ∑ k ∈ s, ∫ u_k² dμ_p + ∑ k ∈ s, ∑ l ∈ s, ∫ (D_l u_k)(D_k u_l) dμ_p`.
-/
theorem integral_sq_sum_mul_rademacherStdCoord_eq {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (s : Finset ℕ) {u : ℕ → (ℕ → ℝ) → ℝ}
    (hu : ∀ k ∈ s, MemLp (u k) 2 (rademacherSeqLaw p))
    (hind : ∀ k ∈ s, ∀ x c, u k (Function.update x k c) = u k x) :
    ∫ x, (∑ k ∈ s, u k x * rademacherStdCoord p k x) ^ 2 ∂(rademacherSeqLaw p) =
      (∑ k ∈ s, ∫ x, u k x ^ 2 ∂(rademacherSeqLaw p)) +
        ∑ k ∈ s, ∑ l ∈ s,
          ∫ x, rademacherGrad p l (u k) x * rademacherGrad p k (u l) x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hprod_int (k l : ℕ) (hk : k ∈ s) (hl : l ∈ s) :
      Integrable (fun x ↦ (u k x * rademacherStdCoord p k x) *
        (u l x * rademacherStdCoord p l x)) μ :=
    (memLp_mul_rademacherStdCoord hpIcc k (hu k hk)).integrable_mul
      (memLp_mul_rademacherStdCoord hpIcc l (hu l hl))
  have hexpand : (fun x ↦ (∑ k ∈ s, u k x * rademacherStdCoord p k x) ^ 2) =
      fun x ↦ ∑ k ∈ s, ∑ l ∈ s,
        (u k x * rademacherStdCoord p k x) * (u l x * rademacherStdCoord p l x) := by
    ext x; rw [sq, Finset.sum_mul_sum]
  rw [hexpand, integral_finset_sum_fun s fun k hk ↦
    integrable_finset_sum_fun s fun l hl ↦ hprod_int k l hk hl]
  have hinner : ∀ k ∈ s,
      ∫ x, (∑ l ∈ s, (u k x * rademacherStdCoord p k x) *
          (u l x * rademacherStdCoord p l x)) ∂μ =
        ∑ l ∈ s, ((if k = l then ∫ x, u k x ^ 2 ∂μ else 0) +
          ∫ x, rademacherGrad p l (u k) x * rademacherGrad p k (u l) x ∂μ) := by
    intro k hk
    rw [integral_finset_sum_fun s fun l hl ↦ hprod_int k l hk hl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hzero : ∫ x, rademacherGrad p k (u k) x * rademacherGrad p k (u k) x ∂μ = 0 := by
        simp_rw [rademacherGrad_eq_zero_of_update_inv k (hind k hk), mul_zero, integral_zero]
      rw [hzero, add_zero]
      exact integral_mul_rademacherStdCoord_diag hp k (hu k hk) (hind k hk)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkl h).elim), zero_add]
      exact integral_mul_rademacherStdCoord_offDiag hp hkl (hu k hk) (hu l hl)
        (hind k hk) (hind l hl)
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_ite_eq s k (fun _ ↦ ∫ x, u k x ^ 2 ∂μ), ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

/-- Discrete Skorokhod `L²` upper bound for finite coordinate-independent sums: if `u_k ∈ L²(μ_p)`
does not depend on coordinate `k` for each `k ∈ s`, then
`∫ (∑ k ∈ s, u_k Y_k)² dμ_p ≤ ∑ k ∈ s, ∫ u_k² dμ_p + ∑ k ∈ s, ∑ l ∈ s, ∫ (D_l u_k)² dμ_p`. -/
theorem integral_sq_sum_mul_rademacherStdCoord_le {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (s : Finset ℕ) {u : ℕ → (ℕ → ℝ) → ℝ}
    (hu : ∀ k ∈ s, MemLp (u k) 2 (rademacherSeqLaw p))
    (hind : ∀ k ∈ s, ∀ x c, u k (Function.update x k c) = u k x) :
    ∫ x, (∑ k ∈ s, u k x * rademacherStdCoord p k x) ^ 2 ∂(rademacherSeqLaw p) ≤
      (∑ k ∈ s, ∫ x, u k x ^ 2 ∂(rademacherSeqLaw p)) +
        ∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p l (u k) x ^ 2 ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  rw [integral_sq_sum_mul_rademacherStdCoord_eq hp s hu hind]
  refine add_le_add le_rfl ?_
  have hpair (k l : ℕ) (hk : k ∈ s) (hl : l ∈ s) :
      ∫ x, rademacherGrad p l (u k) x * rademacherGrad p k (u l) x ∂μ ≤
        (1 / 2 : ℝ) * ((∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ) +
          ∫ x, rademacherGrad p k (u l) x ^ 2 ∂μ) := by
    have h1 : MemLp (rademacherGrad p l (u k)) 2 μ := memLp_rademacherGrad hp l (hu k hk)
    have h2 : MemLp (rademacherGrad p k (u l)) 2 μ := memLp_rademacherGrad hp k (hu l hl)
    have hlhs : Integrable
        (fun x ↦ rademacherGrad p l (u k) x * rademacherGrad p k (u l) x) μ :=
      h1.integrable_mul h2
    have hrhs : Integrable (fun x ↦ (1 / 2 : ℝ) *
        (rademacherGrad p l (u k) x ^ 2 + rademacherGrad p k (u l) x ^ 2)) μ :=
      (h1.integrable_sq.add h2.integrable_sq).const_mul (1 / 2)
    refine (integral_mono hlhs hrhs fun x ↦ ?_).trans_eq ?_
    · nlinarith [sq_nonneg (rademacherGrad p l (u k) x - rademacherGrad p k (u l) x)]
    · rw [integral_const_mul, integral_add h1.integrable_sq h2.integrable_sq]
  calc ∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p l (u k) x * rademacherGrad p k (u l) x ∂μ
      ≤ ∑ k ∈ s, ∑ l ∈ s, (1 / 2 : ℝ) * ((∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ) +
          ∫ x, rademacherGrad p k (u l) x ^ 2 ∂μ) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hpair k l hk hl
    _ = (1 / 2 : ℝ) * ((∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ) +
          ∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p k (u l) x ^ 2 ∂μ) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ := by
        have hswap : (∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p k (u l) x ^ 2 ∂μ) =
            ∑ k ∈ s, ∑ l ∈ s, ∫ x, rademacherGrad p l (u k) x ^ 2 ∂μ := Finset.sum_comm
        rw [hswap]; ring

/-! ### 4. `L²` Norm Bound for `HasRademacherDiv` via Finite Truncations -/

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ∞) : Summable f :=
  summable_of_sum_le hf (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) fun s ↦ by
    have hle : ∑ k ∈ s, ENNReal.ofReal (f k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) := sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf k)] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle

private lemma integral_tsum_mul_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v u : ℕ → α → ℝ} (hv_m : ∀ k, MemLp (v k) 2 μ)
    (hv_s : Summable (fun k ↦ ∫ x, v k x ^ 2 ∂μ)) (hu_m : ∀ k, MemLp (u k) 2 μ)
    (hu_s : Summable (fun k ↦ ∫ x, u k x ^ 2 ∂μ)) :
    Summable (fun k : ℕ ↦ ∫ x, v k x * u k x ∂μ) ∧
      ∫ x, (∑' k : ℕ, v k x * u k x) ∂μ = ∑' k : ℕ, ∫ x, v k x * u k x ∂μ := by
  have hi (k : ℕ) : Integrable (fun x ↦ v k x * u k x) μ := (hv_m k).integrable_mul (hu_m k)
  have hterm_le (k : ℕ) : ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ((∫ x, v k x ^ 2 ∂μ) + ∫ x, u k x ^ 2 ∂μ)) := by
    refine (lintegral_mono
      (g := fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * (v k x ^ 2 + u k x ^ 2)))
      fun x ↦ ?_).trans_eq ?_
    · rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_; rw [abs_mul]
      nlinarith [sq_nonneg (|v k x| - |u k x|), sq_abs (v k x), sq_abs (u k x)]
    · have hint : Integrable (fun x ↦ (1 / 2 : ℝ) * (v k x ^ 2 + u k x ^ 2)) μ :=
        ((hv_m k).integrable_sq.add (hu_m k).integrable_sq).const_mul (1 / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_add (hv_m k).integrable_sq (hu_m k).integrable_sq]
  have htop : (∑' k : ℕ, ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum hterm_le).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by norm_num) (add_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
        ((hv_s.add hu_s).mul_left (1 / 2))).symm)
  have hnorm (k : ℕ) : ENNReal.ofReal (∫ x, ‖v k x * u k x‖ ∂μ) = ∫⁻ x, ‖v k x * u k x‖ₑ ∂μ :=
    (ofReal_integral_eq_lintegral_ofReal (hi k).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
      (lintegral_congr fun x ↦ by rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs])
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ x, ‖v k x * u k x‖ ∂μ) :=
    summable_of_tsum_ofReal_ne_top (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ((tsum_congr hnorm).symm ▸ htop)
  exact ⟨Summable.of_norm_bounded hsum_norm fun k ↦ norm_integral_le_integral_norm _,
    integral_tsum (fun k ↦ (hi k).aestronglyMeasurable) htop⟩

/-- `L²` norm bound for `HasRademacherDiv` via finite-truncation Skorokhod bounds: if `K = δ(u)`,
each `u_k` does not depend on coordinate `k`, and the Skorokhod energy over `Finset.range N` is
uniformly bounded by `C²` (`0 ≤ C`), then `√(∫ K² dμ_p) ≤ C`. -/
theorem sqrt_integral_rademacherDiv_sq_le_of_trunc_bound {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ}
    (hdiv : HasRademacherDiv p u K)
    (hind : ∀ k x c, u k (Function.update x k c) = u k x)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ x, u k x ^ 2 ∂(rademacherSeqLaw p)) +
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          ∫ x, rademacherGrad p l (u k) x ^ 2 ∂(rademacherSeqLaw p) ≤ C ^ 2) :
    Real.sqrt (∫ x, K x ^ 2 ∂(rademacherSeqLaw p)) ≤ C := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  obtain ⟨hu_mem, hu_sum, hK_mem, hdiv_eq⟩ := (hasRademacherDiv_iff p u K).mp hdiv
  refine sqrt_integral_sq_le_of_forall_sobolev_abs_integral_mul_le hp hK_mem hC fun G hG ↦ ?_
  obtain ⟨hG_mem, hG_sum⟩ := (inRademacherSobolev_iff p G).mp hG
  have htsum := integral_tsum_mul_of_l2 (fun k ↦ memLp_rademacherGrad hp k hG_mem)
    hG_sum hu_mem hu_sum
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∫ x, rademacherGrad p k G x * u k x ∂μ)
      atTop (𝓝 (∫ x, G x * K x ∂μ)) := by
    rw [← hdiv_eq G hG, htsum.2]
    exact htsum.1.hasSum.tendsto_sum_nat
  have hstep (N : ℕ) :
      |∑ k ∈ Finset.range N, ∫ x, rademacherGrad p k G x * u k x ∂μ| ≤
        C * Real.sqrt (∫ x, G x ^ 2 ∂μ) := by
    let KN : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ Finset.range N, u k x * rademacherStdCoord p k x
    have hKN_mem : MemLp KN 2 μ :=
      memLp_finset_sum_fun (Finset.range N) fun k _ ↦
        memLp_mul_rademacherStdCoord hpIcc k (hu_mem k)
    have hsum_eq : (∑ k ∈ Finset.range N, ∫ x, rademacherGrad p k G x * u k x ∂μ) =
        ∫ x, G x * KN x ∂μ := by
      have hterm (k : ℕ) : ∫ x, rademacherGrad p k G x * u k x ∂μ =
          ∫ x, G x * (u k x * rademacherStdCoord p k x) ∂μ :=
        (integral_mul_rademacherStdCoord_eq_integral_rademacherGrad hp k hG_mem (hu_mem k)
          (hind k)).symm
      have hterm_int (k : ℕ) :
          Integrable (fun x ↦ G x * (u k x * rademacherStdCoord p k x)) μ :=
        hG_mem.integrable_mul (memLp_mul_rademacherStdCoord hpIcc k (hu_mem k))
      simp_rw [hterm]
      rw [← integral_finset_sum_fun (Finset.range N) fun k _ ↦ hterm_int k]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [KN]; rw [Finset.mul_sum]
    rw [hsum_eq]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hG_mem hKN_mem
    have hKN_sq : ∫ x, KN x ^ 2 ∂μ ≤ C ^ 2 :=
      (integral_sq_sum_mul_rademacherStdCoord_le hp (Finset.range N)
        (fun k _ ↦ hu_mem k) (fun k _ ↦ hind k)).trans (hbound N)
    have hG_nn : 0 ≤ ∫ x, G x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : (∫ x, G x * KN x ∂μ) ^ 2 ≤ (C * Real.sqrt (∫ x, G x ^ 2 ∂μ)) ^ 2 := by
      calc (∫ x, G x * KN x ∂μ) ^ 2
          ≤ (∫ x, G x ^ 2 ∂μ) * (∫ x, KN x ^ 2 ∂μ) := hcs
        _ ≤ (∫ x, G x ^ 2 ∂μ) * C ^ 2 := mul_le_mul_of_nonneg_left hKN_sq hG_nn
        _ = (C * Real.sqrt (∫ x, G x ^ 2 ∂μ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hG_nn, mul_comm]
    have hcrhs : 0 ≤ C * Real.sqrt (∫ x, G x ^ 2 ∂μ) := mul_nonneg hC (Real.sqrt_nonneg _)
    nlinarith [sq_abs (∫ x, G x * KN x ∂μ), abs_nonneg (∫ x, G x * KN x ∂μ)]
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim) (Filter.Eventually.of_forall hstep)

end PaperLib.ProbabilityTheory
