module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.CornerSetup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.MeasureTheory.Integral.OrthantSpherical.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Weighted Radial-Corner Integral Bounds in the Positive Orthant

This module proves the weighted radial-corner `lintegral` and Bochner `integral` inequalities on
the annular corner sets defined in
`PaperLib.MeasureTheory.Integral.OrthantSpherical.CornerSetup`.

## Main definitions

* `PaperLib.MeasureTheory.radialCornerConst`, `PaperLib.MeasureTheory.annulusCornerConst`:
  explicit positive finite constants independent of thresholds `c` and radial profile `g`.

## Main results

* `PaperLib.MeasureTheory.lintegral_radialCornerSet_le`,
  `PaperLib.MeasureTheory.integrableOn_radialCornerSet`: general weighted corner `lintegral`,
  Bochner `integral`, and automatic integrability bounds for arbitrary `0 < r₁ < r₂`, `k ≤ n`,
  and `α_i > -1`.
* `PaperLib.MeasureTheory.map_sum_sq_ac_of_subset_radialAnnulus`: absolute continuity of the radial
  squared-norm pushforward on any measurable subset of an open positive-orthant annulus.
* `PaperLib.MeasureTheory.lintegral_annulusCornerSet_le`,
  `PaperLib.MeasureTheory.integral_annulusCornerSet_le`,
  `PaperLib.MeasureTheory.integral_annulusCornerSet_sq_le`: standard dyadic annulus
  (`1 / 2 < |x|² < 2`, `c_i ≤ 2^{-(n+1)}`) specialization.
* `PaperLib.MeasureTheory.lintegral_finsetCornerSet_le`: coordinate-permutation-invariant version
  for arbitrary proper subsets `s ⊊ Fin (n + 1)`.

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007,
  `doi:10.1007/978-3-540-34514-5`.
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hf' : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s'))
        (ih hf' fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg hf') (le_trans (hf a (Finset.mem_insert_self a s'))
          (hfg a (Finset.mem_insert_self a s')))

private lemma rpow_le_const_abs_of_bounds {a x y : ℝ} (ha : 0 < a) (h1 : 1 ≤ a) (hx : 0 < x)
    (hlo : a⁻¹ * y ≤ x) (hhi : x ≤ y) (α : ℝ) : x ^ α ≤ a ^ |α| * y ^ α := by
  have hy : 0 < y := lt_of_lt_of_le hx hhi
  by_cases hα : 0 ≤ α
  · rw [abs_of_nonneg hα]
    calc
      x ^ α ≤ y ^ α := Real.rpow_le_rpow hx.le hhi hα
      _ = 1 * y ^ α := (one_mul _).symm
      _ ≤ a ^ α * y ^ α :=
          mul_le_mul_of_nonneg_right (Real.one_le_rpow h1 hα) (Real.rpow_nonneg hy.le _)
  · push Not at hα
    rw [abs_of_neg hα]
    have hle : x ^ α ≤ (a⁻¹ * y) ^ α :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr ha) hy) hlo hα.le
    rw [Real.mul_rpow (inv_pos.mpr ha).le hy.le, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at hle
    exact hle

private lemma rpow_sin_le {θ α : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (Real.sin θ) ^ α ≤ (Real.pi / 2) ^ |α| * θ ^ α := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))
  refine rpow_le_const_abs_of_bounds (by positivity) (by linarith [Real.two_le_pi]) hsin_pos ?_
    (Real.sin_le hθ.1.le) α
  have hinv : (Real.pi / 2)⁻¹ = 2 / Real.pi := by field_simp [Real.pi_pos.ne']
  rw [hinv]; exact Real.mul_le_sin hθ.1.le hθ.2.le

private lemma rpow_prod_cos_le {p : ℝ} {m : ℕ} (hp_lo : (1 / Real.sqrt 2) ^ m ≤ p) (hp_hi : p ≤ 1)
    (α : ℝ) : p ^ α ≤ (Real.sqrt 2) ^ (m * |α|) := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h := rpow_le_const_abs_of_bounds (a := (Real.sqrt 2) ^ m) (y := 1)
    (by positivity) (one_le_pow₀ hsqrt) (lt_of_lt_of_le (by positivity) hp_lo)
    (by simpa [one_div, inv_pow] using hp_lo) hp_hi α
  rwa [Real.one_rpow, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h

private lemma rpow_le_max_endpoints {r₁ r₂ r e : ℝ} (hr₁ : 0 < r₁) (h1 : r₁ ≤ r) (h2 : r ≤ r₂) :
    r ^ e ≤ max (r₁ ^ e) (r₂ ^ e) := by
  by_cases he : 0 ≤ e
  · exact le_trans (Real.rpow_le_rpow (le_trans hr₁.le h1) h2 he) (le_max_right _ _)
  · exact le_trans (Real.rpow_le_rpow_of_nonpos hr₁ h1 (le_of_not_ge he)) (le_max_left _ _)

/-! ### Explicit Constants and General Corner Integral Bound (`Lemma \label{x_k}`) -/

/-- Explicit positive constant for the weighted radial-corner integral bound on `radialCornerSet`.
Depends only on `n`, `k`, `r₁`, `r₂`, and `α` (independent of thresholds `c` and radial profile). -/
@[expose] noncomputable def radialCornerConst (n k : ℕ) (r₁ r₂ : ℝ) (α : Fin k → ℝ) : ℝ :=
  max (r₁ ^ ((n : ℝ) + ∑ i : Fin k, α i)) (r₂ ^ ((n : ℝ) + ∑ i : Fin k, α i)) *
    (1 / (2 * r₁)) * (Real.pi / 2) ^ (n - k) *
    ∏ i : Fin k,
      (Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i| *
        (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1))

theorem radialCornerConst_pos {n k : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {α : Fin k → ℝ} (hα : ∀ i, -1 < α i) :
    0 < radialCornerConst n k r₁ r₂ α := by
  unfold radialCornerConst
  have hmax : 0 < max (r₁ ^ ((n : ℝ) + ∑ i : Fin k, α i))
      (r₂ ^ ((n : ℝ) + ∑ i : Fin k, α i)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hr₁ _) (le_max_left _ _)
  refine mul_pos (mul_pos (mul_pos hmax (by positivity)) (pow_pos (half_pos Real.pi_pos) _)) ?_
  refine Finset.prod_pos fun i _ ↦ ?_
  have hαi : 0 < α i + 1 := by linarith [hα i]
  have hbase : 0 < Real.pi / 2 * Real.sqrt 2 ^ i.val / r₁ := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) _)
    (Real.rpow_pos_of_pos (half_pos Real.pi_pos) _))
    (div_pos (Real.rpow_pos_of_pos hbase _) hαi)

private lemma coord_rpow_prod_le {n k : ℕ} (hk : k ≤ n) {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r)
    {θ : Fin n → ℝ} (hθ : θ ∈ orthantAngleBox n) {c : Fin k → ℝ}
    (hc_le : ∀ i : Fin k, c i ≤ r₁ * (1 / Real.sqrt 2) ^ (i.val + 1))
    (hx : ∀ i : Fin k, orthantSpherical n r θ (Fin.castLE (by omega) i) < c i) (α : Fin k → ℝ) :
    ∏ i : Fin k, (orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ (α i) ≤
      r ^ (∑ i : Fin k, α i) *
        (∏ i : Fin k, (Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i|) *
        ∏ i : Fin k, (θ (Fin.castLE hk i)) ^ (α i) := by
  have hr_pos : 0 < r := lt_trans hr₁ hr
  have hang := sin_lt_of_radialCorner hk hr₁ hr hθ hc_le hx
  have hcos_pos : ∀ j : Fin n, 0 < Real.cos (θ j) := fun j ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ j).1, Real.pi_pos], (hθ j).2⟩
  have hterm : ∀ i : Fin k,
      (orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ (α i) ≤
        r ^ (α i) * ((Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i|) *
          (θ (Fin.castLE hk i)) ^ (α i) := by
    intro i
    set i0 : Fin n := Fin.castLE hk i
    rw [show orthantSpherical n r θ (Fin.castLE (by omega) i) =
        orthantSpherical n r θ i0.castSucc from rfl, orthantSpherical_castSucc]
    have hsin_pos : 0 < Real.sin (θ i0) :=
      Real.sin_pos_of_pos_of_lt_pi (hθ i0).1 (lt_trans (hθ i0).2 (half_lt_self Real.pi_pos))
    have hpc_pos : 0 < ∏ j ∈ Finset.Iio i0, Real.cos (θ j) :=
      Finset.prod_pos fun j _ ↦ hcos_pos j
    have hpc_lo : (1 / Real.sqrt 2) ^ i.val ≤ ∏ j ∈ Finset.Iio i0, Real.cos (θ j) := by
      rw [← show (Finset.Iio i0).card = i.val by simp [i0], ← Finset.prod_const]
      exact prod_le_prod_real _ (fun _ _ ↦ by positivity) fun j hj ↦ by
        have hjlt : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        exact (hang ⟨j.val, lt_trans hjlt i.isLt⟩).2.2.le
    have hpc_hi : ∏ j ∈ Finset.Iio i0, Real.cos (θ j) ≤ 1 := by
      simpa using prod_le_prod_real (Finset.Iio i0) (fun j _ ↦ (hcos_pos j).le)
        (fun j _ ↦ Real.cos_le_one (θ j))
    rw [Real.mul_rpow (mul_pos hr_pos hsin_pos).le hpc_pos.le,
      Real.mul_rpow hr_pos.le hsin_pos.le]
    have h1 := rpow_sin_le (α := α i) (hθ i0)
    have h2 := rpow_prod_cos_le hpc_lo hpc_hi (α i)
    have hmul_nn : 0 ≤ r ^ α i * ((Real.pi / 2) ^ |α i| * θ i0 ^ α i) :=
      mul_nonneg (Real.rpow_nonneg hr_pos.le _)
        (mul_nonneg (Real.rpow_nonneg (half_pos Real.pi_pos).le _)
          (Real.rpow_nonneg (hθ i0).1.le _))
    calc
      r ^ α i * Real.sin (θ i0) ^ α i * (∏ j ∈ Finset.Iio i0, Real.cos (θ j)) ^ α i
        ≤ r ^ α i * ((Real.pi / 2) ^ |α i| * θ i0 ^ α i) *
            (Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_pos.le _)) h2
            (Real.rpow_nonneg hpc_pos.le _) hmul_nn
      _ = _ := by ring
  calc
    ∏ i : Fin k, (orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ (α i)
      ≤ ∏ i : Fin k, (r ^ (α i) *
          ((Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i|) *
          (θ (Fin.castLE hk i)) ^ (α i)) :=
        prod_le_prod_real _ (fun i _ ↦ Real.rpow_nonneg (orthantSpherical_pos hr_pos hθ _).le _)
          (fun i _ ↦ hterm i)
    _ = (∏ i : Fin k, r ^ (α i)) *
          (∏ i : Fin k, (Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i|) *
          ∏ i : Fin k, (θ (Fin.castLE hk i)) ^ (α i) := by simp only [Finset.prod_mul_distrib]
    _ = _ := by rw [Real.rpow_sum_of_pos hr_pos]

private lemma prod_filter_angle_eval {n k : ℕ} (hk : k ≤ n) {r₁ : ℝ} (hr₁ : 0 < r₁)
    {α : Fin k → ℝ} (hα : ∀ i, -1 < α i) {c : Fin k → ℝ} (hc_pos : ∀ i, 0 < c i) :
    let b : Fin n → ℝ := fun j ↦
      if hj : j.val < k then (Real.pi / 2) * (c ⟨j.val, hj⟩ / r₁) * (Real.sqrt 2) ^ j.val
      else Real.pi / 2
    let hθ : Fin n → ℝ → ℝ≥0∞ := fun j t ↦
      if hj : j.val < k then ENNReal.ofReal (t ^ α ⟨j.val, hj⟩) else 1
    ∏ j : Fin n, ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ j t =
      ENNReal.ofReal ((Real.pi / 2) ^ (n - k)) *
        (∏ i : Fin k, ENNReal.ofReal
          (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1))) *
        (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) := by
  intro b hθ
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < k)
      (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hsplit : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun j : Fin n ↦ j.val < k) ∪
        (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hrem_card : (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k).card = n - k := by
    have hlt : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k :=
      (Finset.card_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i) (fun i _ ↦ by simp)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦
          ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
        (Fintype.card_fin k)
    have htot := Finset.card_union_of_disjoint hdisj
    rw [← hsplit, Finset.card_univ, Fintype.card_fin, hlt] at htot; omega
  have hrem : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k),
      ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ j t = ENNReal.ofReal ((Real.pi / 2) ^ (n - k)) := by
    have heach : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k),
        ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ j t = ENNReal.ofReal (Real.pi / 2) := fun j hj ↦ by
      have hnj := (Finset.mem_filter.mp hj).2
      simp [b, hθ, dite_eq_right_iff.mpr (fun h ↦ absurd h hnj), Real.volume_Ioo]
    rw [Finset.prod_congr rfl heach, Finset.prod_const, hrem_card,
      ← ENNReal.ofReal_pow (half_pos Real.pi_pos).le]
  have hinit : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
      ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ j t =
      (∏ i : Fin k, ENNReal.ofReal
        (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1))) *
      (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) := by
    rw [← Finset.prod_mul_distrib]; symm
    refine Finset.prod_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i)
      (fun i _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ ?_
    have hi_pos : 0 < (Real.pi / 2) * (c i / r₁) * (Real.sqrt 2) ^ i.val := by
      have := hc_pos i; positivity
    have hbase : 0 < (Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁ := by positivity
    simp only [b, hθ, Fin.val_castLE, i.isLt, dite_true, Fin.eta]
    rw [lintegral_rpow_Ioo (hα i) hi_pos]
    have hfac : ((Real.pi / 2) * (c i / r₁) * (Real.sqrt 2) ^ i.val) ^ (α i + 1) / (α i + 1) =
        (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1)) *
          (c i) ^ (α i + 1) := by
      rw [show (Real.pi / 2) * (c i / r₁) * (Real.sqrt 2) ^ i.val =
          ((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) * c i by ring,
        Real.mul_rpow hbase.le (hc_pos i).le]
      ring
    rw [hfac, ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hbase.le _) (by linarith [hα i]))]
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  rw [hrem, hinit]; ring

/-- General weighted radial-corner `lintegral` bound on `radialCornerSet (n + 1) k _ (r₁²) (r₂²) c`
for arbitrary `0 < r₁ < r₂`, `k ≤ n`, `α_i > -1`, `0 < c_i ≤ r₁ * (1 / √2)^{i+1}`, and
`g : ℝ → ℝ≥0∞` `AEMeasurable` on `(r₁², r₂²)`. -/
theorem lintegral_radialCornerSet_le {n k : ℕ} (hk : k ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {α : Fin k → ℝ} (hα : ∀ i, -1 < α i) {c : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i : Fin k, c i ≤ r₁ * (1 / Real.sqrt 2) ^ (i.val + 1))
    (g : ℝ → ℝ≥0∞) (hg : AEMeasurable g (volume.restrict (Set.Ioo (r₁ ^ 2) (r₂ ^ 2)))) :
    ∫⁻ x in radialCornerSet (n + 1) k (by omega) (r₁ ^ 2) (r₂ ^ 2) c,
        g (∑ j, (x j) ^ 2) *
          ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)) ≤
      ENNReal.ofReal (radialCornerConst n k r₁ r₂ α) *
        (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) *
          ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u := by
  set S := radialCornerSet (n + 1) k (by omega) (r₁ ^ 2) (r₂ ^ 2) c
  have hS_meas : MeasurableSet S := measurableSet_radialCornerSet _ _ _ _ _ _
  have hS_sub : S ⊆ posOrthant (n + 1) := radialCornerSet_subset_posOrthant _ _ _ _ _ _
  have hlhs :
      ∫⁻ x in S, g (∑ j, (x j) ^ 2) *
          ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)) =
      ∫⁻ x in posOrthant (n + 1), S.indicator (fun x ↦ g (∑ j, (x j) ^ 2) *
          ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i))) x := by
    rw [lintegral_indicator hS_meas, Measure.restrict_restrict hS_meas,
      Set.inter_eq_self_of_subset_left hS_sub]
  let b : Fin n → ℝ := fun j ↦
    if hj : j.val < k then (Real.pi / 2) * (c ⟨j.val, hj⟩ / r₁) * (Real.sqrt 2) ^ j.val
    else Real.pi / 2
  let hθ_fn : Fin n → ℝ → ℝ≥0∞ := fun j t ↦
    if hj : j.val < k then ENNReal.ofReal (t ^ α ⟨j.val, hj⟩) else 1
  set rBound : ℝ := max (r₁ ^ ((n : ℝ) + ∑ i : Fin k, α i)) (r₂ ^ ((n : ℝ) + ∑ i : Fin k, α i))
  set Cθ : ℝ := ∏ i : Fin k, (Real.sqrt 2) ^ ((i.val : ℝ) * |α i|) * (Real.pi / 2) ^ |α i|
  have hCθ_nn : 0 ≤ Cθ := Finset.prod_nonneg fun i _ ↦ by positivity
  have hrBound_nn : 0 ≤ rBound := le_trans (Real.rpow_nonneg hr₁.le _) (le_max_left _ _)
  rw [hlhs, lintegral_posOrthant_eq_orthantSpherical n]
  have hmaj :
      ∫⁻ p in orthantSphericalDomain n,
        ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2) *
          S.indicator (fun x ↦ g (∑ j, (x j) ^ 2) *
            ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)))
            (orthantSpherical n p.1 p.2) ≤
      ∫⁻ p in Set.Ioo r₁ r₂ ×ˢ Set.univ.pi (fun j ↦ Set.Ioo (0 : ℝ) (b j)),
        ENNReal.ofReal (rBound * Cθ) * g (p.1 ^ 2) * ∏ j : Fin n, hθ_fn j (p.2 j) := by
    set T := Set.Ioo r₁ r₂ ×ˢ Set.univ.pi (fun j : Fin n ↦ Set.Ioo (0 : ℝ) (b j))
    have hT_meas : MeasurableSet T :=
      measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    rw [← lintegral_indicator (measurableSet_orthantSphericalDomain n),
      ← lintegral_indicator hT_meas]
    refine lintegral_mono fun ⟨r, θ⟩ ↦ ?_
    by_cases hdom : (r, θ) ∈ orthantSphericalDomain n
    · simp only [Set.indicator_of_mem hdom]
      by_cases hxS : orthantSpherical n r θ ∈ S
      · simp only [Set.indicator_of_mem hxS]
        have hr_sq : r₁ ^ 2 < r ^ 2 ∧ r ^ 2 < r₂ ^ 2 := by
          have := hxS.1.2; rwa [sum_sq_orthantSpherical] at this
        have hr_pos : 0 < r := hdom.1
        have hr_mem : r ∈ Set.Ioo r₁ r₂ :=
          ⟨by nlinarith [hr_pos, hr₁, hr_sq.1], by nlinarith [hr_pos, hr, hr₁, hr_sq.2]⟩
        have hmemT : (r, θ) ∈ T := by
          refine ⟨hr_mem, fun j _ ↦ ?_⟩
          by_cases hj : j.val < k
          · simp only [b, hj, dite_true, Set.mem_Ioo]
            exact ⟨(hdom.2 j).1,
              angle_lt_of_radialCorner hk hr₁ hr_mem.1 hdom.2 hc_le hxS.2 ⟨j.val, hj⟩⟩
          · simp only [b, hj, dite_false]; exact hdom.2 j
        simp only [Set.indicator_of_mem hmemT, sum_sq_orthantSpherical]
        have hθ_prod :
            ∏ i : Fin k, ENNReal.ofReal ((θ (Fin.castLE hk i)) ^ (α i)) =
              ∏ j : Fin n, hθ_fn j (θ j) := by
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < k)
              (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
          have hsp : (Finset.univ : Finset (Fin n)) =
              (Finset.univ.filter fun j : Fin n ↦ j.val < k) ∪
                (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < k) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]; exact em _
          conv_rhs => rw [hsp, Finset.prod_union hdisj]
          have hone : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k), hθ_fn j (θ j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hnj := (Finset.mem_filter.mp hj).2; simp [hθ_fn, hnj]
          rw [hone, mul_one]
          refine Finset.prod_bij (fun i _ ↦ Fin.castLE hk i) (fun i _ ↦ by simp)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun i _ ↦ by simp only [hθ_fn, Fin.val_castLE, i.isLt, dite_true]
        have hreal_prod :
            ENNReal.ofReal (orthantSphericalJacobian n r θ) *
              ∏ i : Fin k,
                ENNReal.ofReal ((orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ α i) ≤
            ENNReal.ofReal (rBound * Cθ) * ∏ j : Fin n, hθ_fn j (θ j) := by
          rw [← hθ_prod,
            ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
              Real.rpow_nonneg (orthantSpherical_pos hdom.1 hdom.2 _).le _),
            ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
              Real.rpow_nonneg (hdom.2 (Fin.castLE hk i)).1.le _),
            ← ENNReal.ofReal_mul (orthantSphericalJacobian_nonneg hdom.1.le hdom.2),
            ← ENNReal.ofReal_mul (mul_nonneg hrBound_nn hCθ_nn)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr_pow : r ^ n * r ^ (∑ i : Fin k, α i) ≤ rBound := by
            rw [← Real.rpow_natCast r n, ← Real.rpow_add hdom.1]
            exact rpow_le_max_endpoints hr₁ hr_mem.1.le hr_mem.2.le
          calc
            orthantSphericalJacobian n r θ *
                ∏ i : Fin k, (orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ (α i)
              ≤ r ^ n * (r ^ (∑ i : Fin k, α i) * Cθ *
                  ∏ i : Fin k, (θ (Fin.castLE hk i)) ^ (α i)) :=
                mul_le_mul (orthantSphericalJacobian_le hdom.1.le hdom.2)
                  (coord_rpow_prod_le hk hr₁ hr_mem.1 hdom.2 hc_le hxS.2 α)
                  (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg
                    (orthantSpherical_pos hdom.1 hdom.2 _).le _) (pow_nonneg hdom.1.le n)
            _ = (r ^ n * r ^ (∑ i : Fin k, α i)) * Cθ *
                  ∏ i : Fin k, (θ (Fin.castLE hk i)) ^ (α i) := by ring
            _ ≤ rBound * Cθ * ∏ i : Fin k, (θ (Fin.castLE hk i)) ^ (α i) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_pow hCθ_nn)
                  (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hdom.2 _).1.le _)
        calc
          ENNReal.ofReal (orthantSphericalJacobian n r θ) *
              (g (r ^ 2) * ∏ i : Fin k,
                ENNReal.ofReal ((orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ α i))
            = g (r ^ 2) * (ENNReal.ofReal (orthantSphericalJacobian n r θ) *
                ∏ i : Fin k,
                  ENNReal.ofReal ((orthantSpherical n r θ (Fin.castLE (by omega) i)) ^ α i)) := by
                ring
          _ ≤ g (r ^ 2) * (ENNReal.ofReal (rBound * Cθ) * ∏ j : Fin n, hθ_fn j (θ j)) := by
              gcongr
          _ = ENNReal.ofReal (rBound * Cθ) * g (r ^ 2) * ∏ j : Fin n, hθ_fn j (θ j) := by ring
      · simp [Set.indicator_of_notMem hxS]
    · simp [Set.indicator_of_notMem hdom]
  have hθ_meas : ∀ j : Fin n, Measurable (hθ_fn j) := fun j ↦ by
    by_cases hj : j.val < k
    · simp only [hθ_fn, hj, dite_true]
      exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    · simp only [hθ_fn, hj, dite_false]; exact measurable_const
  have hprod_eval :
      ∫⁻ p in Set.Ioo r₁ r₂ ×ˢ Set.univ.pi (fun j : Fin n ↦ Set.Ioo (0 : ℝ) (b j)),
        ENNReal.ofReal (rBound * Cθ) * g (p.1 ^ 2) * ∏ j : Fin n, hθ_fn j (p.2 j) =
      ENNReal.ofReal (rBound * Cθ) * (∫⁻ r in Set.Ioo r₁ r₂, g (r ^ 2)) *
        (∏ j : Fin n, ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ_fn j t) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1 := AEMeasurable.const_mul (aemeasurable_comp_sq hr₁ hr hg)
      (ENNReal.ofReal (rBound * Cθ))
    have h2 : AEMeasurable (fun θ : Fin n → ℝ ↦ ∏ j : Fin n, hθ_fn j (θ j))
        (volume.restrict (Set.univ.pi fun j : Fin n ↦ Set.Ioo (0 : ℝ) (b j))) :=
      (Finset.measurable_prod _ fun j _ ↦ (hθ_meas j).comp (measurable_pi_apply j)).aemeasurable
    rw [lintegral_prod_mul h1 h2, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne,
      lintegral_fin_pi_prod _ _ hθ_meas]
  have hang := prod_filter_angle_eval hk hr₁ hα hc_pos
  have hconst :
      ENNReal.ofReal (rBound * Cθ) * ENNReal.ofReal (1 / (2 * r₁)) *
        ENNReal.ofReal ((Real.pi / 2) ^ (n - k)) *
        (∏ i : Fin k, ENNReal.ofReal
          (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1))) =
      ENNReal.ofReal (radialCornerConst n k r₁ r₂ α) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
        div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [hα i])),
      ← ENNReal.ofReal_mul (mul_nonneg hrBound_nn hCθ_nn),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold radialCornerConst; simp only [Cθ, rBound, Finset.prod_mul_distrib]; ring
  calc
    _ ≤ ENNReal.ofReal (rBound * Cθ) * (∫⁻ r in Set.Ioo r₁ r₂, g (r ^ 2)) *
          (∏ j : Fin n, ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ_fn j t) := hmaj.trans_eq hprod_eval
    _ ≤ ENNReal.ofReal (rBound * Cθ) *
          (ENNReal.ofReal (1 / (2 * r₁)) * ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u) *
          (∏ j : Fin n, ∫⁻ t in Set.Ioo (0 : ℝ) (b j), hθ_fn j t) := by
        gcongr; exact lintegral_comp_sq_le hr₁ hr g
    _ = (ENNReal.ofReal (rBound * Cθ) * ENNReal.ofReal (1 / (2 * r₁)) *
          ENNReal.ofReal ((Real.pi / 2) ^ (n - k)) *
          ∏ i : Fin k, ENNReal.ofReal
            (((Real.pi / 2) * (Real.sqrt 2) ^ i.val / r₁) ^ (α i + 1) / (α i + 1))) *
          (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) *
          ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u := by
        dsimp only at hang; rw [hang]; ring
    _ = _ := by rw [hconst]

/-- Shared absolute-continuity helper: pushing forward Lebesgue measure on any measurable subset of
`radialAnnulus (n + 1) (r₁²) (r₂²)` along `x ↦ ∑ (x j)²` is absolutely continuous with respect to
Lebesgue measure on `(r₁², r₂²)`. -/
theorem map_sum_sq_ac_of_subset_radialAnnulus {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {A : Set (Fin (n + 1) → ℝ)} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ radialAnnulus (n + 1) (r₁ ^ 2) (r₂ ^ 2)) :
    Measure.map (fun x : Fin (n + 1) → ℝ ↦ ∑ j, (x j) ^ 2) (volume.restrict A) ≪
      volume.restrict (Set.Ioo (r₁ ^ 2) (r₂ ^ 2)) := by
  refine Measure.AbsolutelyContinuous.mk fun t ht ht0 ↦ ?_
  have hsq_m : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∑ j, (x j) ^ 2) := by fun_prop
  rw [Measure.map_apply hsq_m ht, Measure.restrict_apply (hsq_m ht)]
  have h0 : ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), t.indicator 1 u = 0 := by
    rw [lintegral_indicator ht]; simp [ht0]
  have hb0 := lintegral_radialCornerSet_le (n := n) (k := 0) (Nat.zero_le n) hr₁ hr
    (α := Fin.elim0) (fun i ↦ i.elim0) (c := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (t.indicator 1) (measurable_one.indicator ht).aemeasurable
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, h0, mul_zero,
    nonpos_iff_eq_zero] at hb0
  have hsub' : A ⊆ radialCornerSet (n + 1) 0 (Nat.zero_le _) (r₁ ^ 2) (r₂ ^ 2) Fin.elim0 :=
    fun x hx ↦ ⟨hA_sub hx, fun i ↦ i.elim0⟩
  have hzero : ∫⁻ x in A, t.indicator 1 (∑ j, (x j) ^ 2) = 0 :=
    le_antisymm ((lintegral_mono_set hsub').trans_eq hb0) bot_le
  have hind : ∫⁻ x in A, ((fun x : Fin (n + 1) → ℝ ↦ ∑ j, (x j) ^ 2) ⁻¹' t).indicator 1 x = 0 := by
    convert hzero using 1
    refine setLIntegral_congr_fun hA_meas fun x _ ↦ ?_
    by_cases hx : ∑ j, (x j) ^ 2 ∈ t <;> simp [hx]
  rw [lintegral_indicator (hsq_m ht)] at hind
  simpa [Measure.restrict_apply (hsq_m ht)] using hind

/-- Bochner integrability and integral bound on `radialCornerSet`, derived directly from
`lintegral_radialCornerSet_le`. -/
theorem integrableOn_radialCornerSet {n k : ℕ} (hk : k ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {α : Fin k → ℝ} (hα : ∀ i, -1 < α i) {c : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i : Fin k, c i ≤ r₁ * (1 / Real.sqrt 2) ^ (i.val + 1))
    {g : ℝ → ℝ} (hg_nonneg : ∀ u ∈ Set.Ioo (r₁ ^ 2) (r₂ ^ 2), 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioo (r₁ ^ 2) (r₂ ^ 2)) volume) :
    IntegrableOn
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i))
      (radialCornerSet (n + 1) k (by omega) (r₁ ^ 2) (r₂ ^ 2) c) volume ∧
    ∫ x in radialCornerSet (n + 1) k (by omega) (r₁ ^ 2) (r₂ ^ 2) c,
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i) ≤
      radialCornerConst n k r₁ r₂ α * (∏ i : Fin k, (c i) ^ (α i + 1)) *
        ∫ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u := by
  set S := radialCornerSet (n + 1) k (by omega) (r₁ ^ 2) (r₂ ^ 2) c
  have hS_meas : MeasurableSet S := measurableSet_radialCornerSet _ _ _ _ _ _
  have hbound := lintegral_radialCornerSet_le hk hr₁ hr hα hc_pos hc_le
    (fun u ↦ ENNReal.ofReal (g u)) hg_int.aemeasurable.ennreal_ofReal
  have hg_lint : ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), ENNReal.ofReal (g u) =
      ENNReal.ofReal (∫ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hg_nonneg u hu).symm
  have hsq_ac := map_sum_sq_ac_of_subset_radialAnnulus hr₁ hr hS_meas
    (radialCornerSet_subset_radialAnnulus _ _ _ _ _ _)
  have hpow_m : Measurable (fun x : Fin (n + 1) → ℝ ↦
      ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_pi_apply (Fin.castLE (by omega) i)).pow_const (α i)
  have haes : AEStronglyMeasurable
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i))
      (volume.restrict S) :=
    ((hg_int.aestronglyMeasurable.mono_ac hsq_ac).comp_measurable (by fun_prop)).mul
      hpow_m.aestronglyMeasurable
  have hnorm_eq : ∀ x ∈ S,
      ‖g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i)‖ₑ =
        ENNReal.ofReal (g (∑ j, (x j) ^ 2)) *
          ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)) := fun x hx ↦ by
    have hxp : ∀ i : Fin k, 0 ≤ (x (Fin.castLE (by omega) i)) ^ (α i) := fun i ↦
      Real.rpow_nonneg (hx.1.1 _).le _
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hg_nonneg _ hx.1.2) (Finset.prod_nonneg fun i _ ↦ hxp i)),
      ENNReal.ofReal_mul (hg_nonneg _ hx.1.2), ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hxp i)]
  have hfin : HasFiniteIntegral
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i))
      (volume.restrict S) := by
    rw [HasFiniteIntegral, setLIntegral_congr_fun hS_meas hnorm_eq]
    calc
      _ ≤ ENNReal.ofReal (radialCornerConst n k r₁ r₂ α) *
            (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) *
            ENNReal.ofReal (∫ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u) := by rwa [hg_lint] at hbound
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  have hint : IntegrableOn _ S volume := ⟨haes, hfin⟩
  refine ⟨hint, ?_⟩
  have hnn : ∀ᵐ x ∂volume.restrict S,
      0 ≤ g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i) := by
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    exact mul_nonneg (hg_nonneg _ hx.1.2)
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.1.1 _).le _)
  have hC_nn : 0 ≤ radialCornerConst n k r₁ r₂ α := (radialCornerConst_pos hr₁ hα).le
  have hc_nn : 0 ≤ ∏ i : Fin k, (c i) ^ (α i + 1) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hc_pos i).le _
  have hgu_nn : 0 ≤ ∫ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u :=
    setIntegral_nonneg measurableSet_Ioo hg_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC_nn hc_nn) hgu_nn)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.ofReal_mul (mul_nonneg hC_nn hc_nn),
    ENNReal.ofReal_mul hC_nn,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hc_pos i).le _)]
  rw [show ∫⁻ x in S, ENNReal.ofReal
      (g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i)) =
      ∫⁻ x in S, ENNReal.ofReal (g (∑ j, (x j) ^ 2)) *
        ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)) from
    setLIntegral_congr_fun hS_meas fun x hx ↦ by
      rw [ENNReal.ofReal_mul (hg_nonneg _ hx.1.2),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hx.1.1 _).le _)]]
  rwa [hg_lint] at hbound

/-! ### Dyadic Annulus Specialization (`1 / 2 < |x|² < 2`, Lemma `\label{x_k}`) -/

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma sqrt_two_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

private lemma inv_sqrt_two_lt_sqrt_two : 1 / Real.sqrt 2 < Real.sqrt 2 := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Standard dyadic annulus corner constant matching `1 / 2 < |x|² < 2`. -/
@[expose] noncomputable def annulusCornerConst (n k : ℕ) (α : Fin k → ℝ) : ℝ :=
  radialCornerConst n k (1 / Real.sqrt 2) (Real.sqrt 2) α

theorem annulusCornerConst_pos {n k : ℕ} {α : Fin k → ℝ} (hα : ∀ i, -1 < α i) :
    0 < annulusCornerConst n k α :=
  radialCornerConst_pos (by positivity) hα

/-- Dyadic `lintegral` corner bound. -/
theorem lintegral_annulusCornerSet_le {n k : ℕ} (hk : k ≤ n) {α : Fin k → ℝ}
    (hα : ∀ i, -1 < α i) {c : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i, c i ≤ (1 / 2 : ℝ) ^ (n + 1))
    (g : ℝ → ℝ≥0∞) (hg : AEMeasurable g (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2))) :
    ∫⁻ x in radialCornerSet (n + 1) k (by omega) (1 / 2) 2 c,
        g (∑ j, (x j) ^ 2) *
          ∏ i : Fin k, ENNReal.ofReal ((x (Fin.castLE (by omega) i)) ^ (α i)) ≤
      ENNReal.ofReal (annulusCornerConst n k α) *
        (∏ i : Fin k, ENNReal.ofReal ((c i) ^ (α i + 1))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  have h := lintegral_radialCornerSet_le hk (r₁ := 1 / Real.sqrt 2) (r₂ := Real.sqrt 2)
    (by positivity) inv_sqrt_two_lt_sqrt_two hα hc_pos
    (fun i ↦ le_trans (hc_le i) (pow_half_le_inv_sqrt_two_pow hk i)) g
    (by rwa [inv_sqrt_two_sq, sqrt_two_sq])
  rwa [inv_sqrt_two_sq, sqrt_two_sq] at h

/-- Dyadic Bochner integral bound,
with automatic integrability. -/
theorem integral_annulusCornerSet_le {n k : ℕ} (hk : k ≤ n) {α : Fin k → ℝ}
    (hα : ∀ i, -1 < α i) {c : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i, c i ≤ (1 / 2 : ℝ) ^ (n + 1))
    {g : ℝ → ℝ} (hg_nonneg : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 2, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioo (1 / 2 : ℝ) 2) volume) :
    IntegrableOn
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i))
      (radialCornerSet (n + 1) k (by omega) (1 / 2) 2 c) volume ∧
    ∫ x in radialCornerSet (n + 1) k (by omega) (1 / 2) 2 c,
        g (∑ j, (x j) ^ 2) * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i) ≤
      annulusCornerConst n k α * (∏ i : Fin k, (c i) ^ (α i + 1)) *
        ∫ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  have h := integrableOn_radialCornerSet hk (r₁ := 1 / Real.sqrt 2) (r₂ := Real.sqrt 2)
    (by positivity) inv_sqrt_two_lt_sqrt_two hα hc_pos
    (fun i ↦ le_trans (hc_le i) (pow_half_le_inv_sqrt_two_pow hk i))
    (by rwa [inv_sqrt_two_sq, sqrt_two_sq]) (by rwa [inv_sqrt_two_sq, sqrt_two_sq])
  rwa [inv_sqrt_two_sq, sqrt_two_sq] at h

/-- Exact `|m (R |x|²)|²` formulation of Lemma `\label{x_k}` bounded by the global `L²(ℝ)` norm
`∫ u, |m (R * u)| ^ 2`. -/
theorem integral_annulusCornerSet_sq_le {n k : ℕ} (hk : k ≤ n) {α : Fin k → ℝ}
    (hα : ∀ i, -1 < α i) {c : Fin k → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i, c i ≤ (1 / 2 : ℝ) ^ (n + 1))
    {m : ℝ → ℝ} (R : ℝ) (hm : Integrable (fun u : ℝ ↦ |m (R * u)| ^ 2) volume) :
    ∫ x in radialCornerSet (n + 1) k (by omega) (1 / 2) 2 c,
        |m (R * ∑ j, (x j) ^ 2)| ^ 2 * ∏ i : Fin k, (x (Fin.castLE (by omega) i)) ^ (α i) ≤
      annulusCornerConst n k α * (∏ i : Fin k, (c i) ^ (α i + 1)) *
        ∫ u : ℝ, |m (R * u)| ^ 2 := by
  have h := (integral_annulusCornerSet_le hk hα hc_pos hc_le
    (g := fun u ↦ |m (R * u)| ^ 2) (fun _ _ ↦ sq_nonneg _) hm.integrableOn).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (annulusCornerConst_pos hα).le
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hc_pos i).le _)))
  exact setIntegral_le_integral hm (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-! ### Permutation-Invariant Proper-Subset Corner Bound and Empty Full Corner -/

private lemma exists_perm_finset {N : ℕ} (s : Finset (Fin N)) :
    ∃ e : Fin N ≃ Fin N, ∀ j : Fin N, j ∈ s ↔ (e.symm j).val < s.card := by
  classical
  have hcard : s.card + (Finset.univ \ s).card = N := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    simp only [Finset.card_univ, Fintype.card_fin] at h; omega
  let e1 : Fin s.card ≃ {j : Fin N // j ∈ (s : Set (Fin N))} :=
    (s.equivFin).symm.trans (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  let e2 : Fin (Finset.univ \ s).card ≃ {j : Fin N // j ∉ (s : Set (Fin N))} :=
    ((Finset.univ \ s).equivFin).symm.trans (Equiv.subtypeEquivRight fun j ↦ by simp)
  let e : Fin N ≃ Fin N :=
    (finCongr hcard.symm).trans <| finSumFinEquiv.symm.trans <|
      (Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (s : Set (Fin N)))
  refine ⟨e, fun j ↦ ?_⟩
  by_cases hj : j ∈ s
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hj⟩
    have hval : e.symm j = finCongr hcard (finSumFinEquiv (Sum.inl (e1.symm ⟨j, hj⟩))) := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_mem (s := (s : Set (Fin N))) hj]
    rw [hval]; simp
  · refine ⟨fun h ↦ absurd h hj, fun hlt ↦ ?_⟩
    have hval : e.symm j = finCongr hcard (finSumFinEquiv (Sum.inr (e2.symm ⟨j, hj⟩))) := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem (s := (s : Set (Fin N))) hj]
    rw [hval] at hlt; simp at hlt

/-- Arbitrary proper-subset `s ⊊ Fin (n + 1)` version of `lintegral_annulusCornerSet_le`,
proved by permuting `s` to the initial segment `{0, ..., s.card - 1}`. -/
theorem lintegral_finsetCornerSet_le {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s ≠ Finset.univ)
    {α : Fin (n + 1) → ℝ} (hα : ∀ j, -1 < α j) :
    ∃ C > 0, ∀ {c : Fin (n + 1) → ℝ},
      (∀ j ∈ s, 0 < c j) → (∀ j ∈ s, c j ≤ (1 / 2 : ℝ) ^ (n + 1)) →
      ∀ (g : ℝ → ℝ≥0∞), AEMeasurable g (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) →
        ∫⁻ x in finsetCornerSet (n + 1) s (1 / 2) 2 c,
            g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j)) ≤
          ENNReal.ofReal C * (∏ j ∈ s, ENNReal.ofReal ((c j) ^ (α j + 1))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  classical
  have hscard : s.card ≤ n := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
  obtain ⟨e, he⟩ := exists_perm_finset s
  let α' : Fin s.card → ℝ := fun i ↦ α (e (Fin.castLE (by omega) i))
  refine ⟨annulusCornerConst n s.card α', annulusCornerConst_pos fun i ↦ hα _, ?_⟩
  intro c hc_pos hc_le g hg
  let c' : Fin s.card → ℝ := fun i ↦ c (e (Fin.castLE (by omega) i))
  have hmem_e : ∀ i : Fin s.card, e (Fin.castLE (by omega) i) ∈ s := fun i ↦ by rw [he]; simp
  set P := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e
  have hmp : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
  have hP_apply : ∀ (y : Fin (n + 1) → ℝ) (j : Fin (n + 1)), P y j = y (e.symm j) := fun y j ↦ by
    simp [P, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hpre : P ⁻¹' finsetCornerSet (n + 1) s (1 / 2) 2 c =
      radialCornerSet (n + 1) s.card (by omega) (1 / 2) 2 c' := by
    ext y
    simp only [Set.mem_preimage, mem_finsetCornerSet, mem_radialCornerSet, mem_radialAnnulus,
      mem_posOrthant, hP_apply]
    have hpos_iff : (∀ j, 0 < y (e.symm j)) ↔ (∀ j, 0 < y j) :=
      ⟨fun h j ↦ by simpa using h (e j), fun h j ↦ h _⟩
    have hc_iff : (∀ j ∈ s, y (e.symm j) < c j) ↔
        (∀ i : Fin s.card, y (Fin.castLE (by omega) i) < c' i) :=
      ⟨fun h i ↦ by simpa [c'] using h _ (hmem_e i),
       fun h j hj ↦ by simpa [c', Fin.castLE] using h ⟨(e.symm j).val, (he j).mp hj⟩⟩
    rw [hpos_iff, Equiv.sum_comp e.symm (fun j ↦ (y j) ^ 2), hc_iff]
  rw [← hmp.setLIntegral_comp_preimage_emb P.measurableEmbedding, hpre]
  have hprod_s : ∀ (f : Fin (n + 1) → ℝ≥0∞),
      ∏ j ∈ s, f j = ∏ i : Fin s.card, f (e (Fin.castLE (by omega) i)) := fun f ↦ by
    symm
    refine Finset.prod_bij (fun (i : Fin s.card) _ ↦ e (Fin.castLE (by omega) i))
      (fun i _ ↦ hmem_e i) (fun _ _ _ _ h ↦ Fin.ext (by
        have h' := congrArg Fin.val (e.injective h); simpa using h'))
      (fun j hj ↦ ⟨⟨(e.symm j).val, (he j).mp hj⟩, Finset.mem_univ _, by simp [Fin.castLE]⟩)
      (fun _ _ ↦ rfl)
  have heq_int :
      (∫⁻ y in radialCornerSet (n + 1) s.card (by omega) (1 / 2) 2 c',
        g (∑ j, (P y j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((P y j) ^ (α j))) =
      ∫⁻ y in radialCornerSet (n + 1) s.card (by omega) (1 / 2) 2 c',
        g (∑ j, (y j) ^ 2) *
          ∏ i : Fin s.card, ENNReal.ofReal ((y (Fin.castLE (by omega) i)) ^ (α' i)) := by
    refine setLIntegral_congr_fun (measurableSet_radialCornerSet _ _ _ _ _ _) fun y _ ↦ ?_
    simp_rw [hP_apply]
    rw [Equiv.sum_comp e.symm (fun j ↦ (y j) ^ 2), hprod_s]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [α']
  rw [heq_int, hprod_s (fun j ↦ ENNReal.ofReal ((c j) ^ (α j + 1)))]
  exact lintegral_annulusCornerSet_le hscard (fun i ↦ hα _)
    (fun i ↦ hc_pos _ (hmem_e i)) (fun i ↦ hc_le _ (hmem_e i)) g hg

end PaperLib.MeasureTheory
