module

public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# Linear Block Recurrences, Weighted Cesàro Convolutions, and Polynomial-Exponential Asymptotics

Discrete-time linear/affine recurrence asymptotics on finite index types over `ℝ` (and semirings
for Duhamel identities), building on `PaperLib.LinearAlgebra.Matrix.Substochastic`:
variation-of-constants formulas, `polyExpScale d r t := (t + 1) ^ d * r ^ t`, subcritical affine
and matrix convolution limits (`perronRoot Θ < 1` or `< r`), weighted Cesàro power-sum and
convolution limits, the 3-case forced recurrence trichotomy (subcritical, self-dominant, and
resonant Jordan-block growth `d ↦ d + 1` with arbitrary forcing), two-block coupled system
corollaries, ratio and eventual-sign corollaries, and concrete `Fin 2` witnesses.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Duhamel / variation-of-constants formulas -/

section Duhamel
variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_range_reflect_id {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (t : ℕ) :
    ∑ k ∈ Finset.range t, g (t - 1 - k) k = ∑ k ∈ Finset.range t, g k (t - 1 - k) := by
  rw [← Finset.sum_range_reflect (fun k ↦ g k (t - 1 - k)) t]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have := Finset.mem_range.mp hk; rw [show t - 1 - (t - 1 - k) = k by omega]

/-- Closed form for a homogeneous linear vector recurrence `x (t + 1) = Θ *ᵥ x t`. -/
theorem mulVec_recurrence_hom_eq (Θ : Matrix ι ι R) (x : ℕ → ι → R)
    (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t) (t : ℕ) : x t = (Θ ^ t) *ᵥ x 0 := by
  induction t with | zero => simp | succ t ih => rw [hrec t, ih, mulVec_mulVec, ← pow_succ']

/-- Forward Duhamel / variation-of-constants formula for `X (t + 1) = Θ * X t + F t`. -/
theorem matrix_recurrence_eq {κ : Type*} (Θ : Matrix ι ι R) (X F : ℕ → Matrix ι κ R)
    (hrec : ∀ t, X (t + 1) = Θ * X t + F t) (t : ℕ) :
    X t = Θ ^ t * X 0 + ∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * F k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hrec t, ih, Matrix.mul_add, ← Matrix.mul_assoc, ← pow_succ', Matrix.mul_sum, add_assoc,
      Finset.sum_range_succ]
    congr 1; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk
      rw [← Matrix.mul_assoc, ← pow_succ', show (t - 1 - k) + 1 = t - k by omega]

/-- Reflected Duhamel / variation-of-constants formula for `X (t + 1) = Θ * X t + F t`. -/
theorem matrix_recurrence_eq_rev {κ : Type*} (Θ : Matrix ι ι R) (X F : ℕ → Matrix ι κ R)
    (hrec : ∀ t, X (t + 1) = Θ * X t + F t) (t : ℕ) :
    X t = Θ ^ t * X 0 + ∑ k ∈ Finset.range t, Θ ^ k * F (t - 1 - k) := by
  rw [matrix_recurrence_eq Θ X F hrec t, sum_range_reflect_id (fun a b ↦ Θ ^ a * F b) t]

/-- Forward Duhamel / variation-of-constants formula for `x (t + 1) = Θ *ᵥ x t + f t`. -/
theorem mulVec_recurrence_eq (Θ : Matrix ι ι R) (x f : ℕ → ι → R)
    (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t) (t : ℕ) :
    x t = (Θ ^ t) *ᵥ x 0 + ∑ k ∈ Finset.range t, (Θ ^ (t - 1 - k)) *ᵥ f k := by
  have hM := matrix_recurrence_eq Θ (fun t ↦ Matrix.of fun i (_ : Unit) ↦ x t i)
    (fun t ↦ Matrix.of fun i (_ : Unit) ↦ f t i) (fun n ↦ by
      ext i _; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (hrec n) i) t
  ext i
  simpa [Matrix.mul_apply, Matrix.sum_apply, mulVec, dotProduct] using congrFun (congrFun hM i) ()

/-- Reflected Duhamel / variation-of-constants formula for `x (t + 1) = Θ *ᵥ x t + f t`. -/
theorem mulVec_recurrence_eq_rev (Θ : Matrix ι ι R) (x f : ℕ → ι → R)
    (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t) (t : ℕ) :
    x t = (Θ ^ t) *ᵥ x 0 + ∑ k ∈ Finset.range t, (Θ ^ k) *ᵥ f (t - 1 - k) := by
  rw [mulVec_recurrence_eq Θ x f hrec t, sum_range_reflect_id (fun a b ↦ (Θ ^ a) *ᵥ f b) t]

/-- Forward Duhamel formula for `X 0 = 0` and power forcing `X (t + 1) = Θ * X t + B * S ^ t`. -/
theorem matrix_recurrence_pow_forcing_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Θ : Matrix ι ι R) (B : Matrix ι κ R) (S : Matrix κ κ R) (X : ℕ → Matrix ι κ R)
    (h0 : X 0 = 0) (hrec : ∀ t, X (t + 1) = Θ * X t + B * S ^ t) (t : ℕ) :
    X t = ∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * B * S ^ k := by
  rw [matrix_recurrence_eq Θ X (fun k ↦ B * S ^ k) hrec t, h0, Matrix.mul_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ (Matrix.mul_assoc _ _ _).symm

/-- Reflected Duhamel formula for `X 0 = 0` and power forcing `X (t + 1) = Θ * X t + B * S ^ t`. -/
theorem matrix_recurrence_pow_forcing_eq_rev {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Θ : Matrix ι ι R) (B : Matrix ι κ R) (S : Matrix κ κ R) (X : ℕ → Matrix ι κ R)
    (h0 : X 0 = 0) (hrec : ∀ t, X (t + 1) = Θ * X t + B * S ^ t) (t : ℕ) :
    X t = ∑ k ∈ Finset.range t, Θ ^ k * B * S ^ (t - 1 - k) := by
  rw [matrix_recurrence_eq_rev Θ X (fun k ↦ B * S ^ k) hrec t, h0, Matrix.mul_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ (Matrix.mul_assoc _ _ _).symm
end Duhamel

/-! ### 2. Dominated-convergence convolution engine and shared helpers -/

private lemma tendsto_sum_range_mul_of_summable {a : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {w_lim : ℕ → ℝ}
    {M : ℝ} (ha : Summable (fun k ↦ ‖a k‖)) (hM : 0 ≤ M)
    (hbound : ∀ᶠ t in atTop, ∀ k < t, ‖w t k‖ ≤ M)
    (hlim : ∀ k, Tendsto (fun t ↦ w t k) atTop (𝓝 (w_lim k))) :
    Tendsto (fun t ↦ ∑ k ∈ Finset.range t, a k * w t k) atTop (𝓝 (∑' k, a k * w_lim k)) := by
  let F : ℕ → ℕ → ℝ := fun t k ↦ if k < t then a k * w t k else 0
  have hsum_eq : ∀ t, ∑ k ∈ Finset.range t, a k * w t k = ∑' k, F t k := fun t ↦ by
    rw [tsum_eq_sum (s := Finset.range t) fun k hk ↦ by simp [F, show ¬ k < t by simpa using hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [F, Finset.mem_range.mp hk]
  simp_rw [hsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ ‖a k‖ * M) (ha.mul_right M)
    (fun k ↦ ((hlim k).const_mul (a k)).congr' <|
      (eventually_gt_atTop k).mono fun t ht ↦ by simp [F, ht]) ?_
  filter_upwards [hbound] with t ht k
  by_cases hkt : k < t
  · simpa [F, hkt, norm_mul] using mul_le_mul_of_nonneg_left (ht k hkt) (norm_nonneg (a k))
  · simpa [F, hkt] using mul_nonneg (norm_nonneg (a k)) hM

private lemma exists_bound_of_tendsto_real {c : ℕ → ℝ} {L : ℝ} (hc : Tendsto c atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) 1 one_pos
  refine ⟨max (|L| + 1) (∑ n ∈ Finset.range N, ‖c n‖), by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (Finset.single_le_sum (fun m _ ↦ norm_nonneg (c m))
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · have hdist := hN n (not_lt.mp hn); rw [Real.dist_eq] at hdist
    exact (show ‖c n‖ ≤ |L| + 1 by
      rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (c n) L]).trans (le_max_left _ _)

private lemma summable_norm_inv_pow_mul_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℝ} {r : ℝ} (hr : perronRoot Θ < r) (i j : ι) :
    Summable (fun k : ℕ ↦ ‖r⁻¹ ^ (k + 1) * (Θ ^ k) i j‖) := by
  have hrp : 0 < r := lt_of_le_of_lt (perronRoot_nonneg Θ) hr
  obtain ⟨C, _, ρ, ⟨hρ0, hρl⟩, hb⟩ := exists_norm_pow_le_of_perronRoot_lt hr
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hρ0.le hrp.le) ((div_lt_one hrp).mpr hρl)).mul_left
      (r⁻¹ * C))
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hrp.le) _), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb k i j) (pow_nonneg (inv_nonneg.mpr hrp.le) _)).trans_eq
    (by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring)

private lemma tendsto_inv_add_one_zero : Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_inv_add_one_pow_zero (d : ℕ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹) atTop (𝓝 0) := by
  simpa [inv_pow, zero_pow (Nat.succ_ne_zero d)] using tendsto_inv_add_one_zero.pow (d + 1)

private lemma tendsto_sub_one_sub (k : ℕ) : Tendsto (fun t : ℕ ↦ t - 1 - k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k + 1, fun t ht ↦ by omega⟩

private lemma tendsto_sub_div_add_one_pow (k d : ℕ) :
    Tendsto (fun t : ℕ ↦ (((t - 1 - k + 1 : ℕ) : ℝ) / (t + 1 : ℝ)) ^ d) atTop (𝓝 (1 : ℝ)) := by
  have hlin : Tendsto (fun t : ℕ ↦ 1 - (k + 1 : ℝ) / (t + 1 : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_add_one_zero.const_mul (k + 1 : ℝ))
  have hbase : Tendsto (fun t : ℕ ↦ ((t - 1 - k + 1 : ℕ) : ℝ) / (t + 1 : ℝ)) atTop (𝓝 1) :=
    hlin.congr' <| (eventually_gt_atTop k).mono fun t ht ↦ by
      dsimp only
      have hc : ((t - 1 - k + 1 : ℕ) : ℝ) + (k + 1 : ℝ) = (t + 1 : ℝ) := by
        exact_mod_cast (show t - 1 - k + 1 + (k + 1) = t + 1 by omega)
      rw [show ((t - 1 - k + 1 : ℕ) : ℝ) = (t + 1 : ℝ) - (k + 1 : ℝ) by linarith,
        sub_div, div_self (by positivity)]
  simpa [one_pow] using hbase.pow d

private lemma sum_range_pow_le (j t : ℕ) :
    ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ j ≤ (t + 1 : ℝ) ^ (j + 1) := calc
  _ ≤ ∑ _ ∈ Finset.range t, (t + 1 : ℝ) ^ j := Finset.sum_le_sum fun k hk ↦
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show k + 1 ≤ t + 1 by have := Finset.mem_range.mp hk; omega)) j
  _ ≤ (t + 1 : ℝ) ^ (j + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma sum_mulVec_coord_swap {ι κ : Type*} [Fintype κ]
    (s : Finset ℕ) (M : ℕ → Matrix ι κ ℝ) (v : ℕ → κ → ℝ) (i : ι) :
    (∑ k ∈ s, M k *ᵥ v k) i = ∑ j : κ, ∑ k ∈ s, M k i j * v k j := by
  simp only [Finset.sum_apply, mulVec, dotProduct]; exact Finset.sum_comm

private lemma continuous_mulVec_const {ι κ : Type*} [Fintype κ] (v : κ → ℝ) :
    Continuous (fun M : Matrix ι κ ℝ ↦ M *ᵥ v) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp (continuous_apply i : Continuous fun M : Matrix ι κ ℝ ↦ M i)).mul
      (continuous_const (y := v j))

private lemma continuous_const_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    Continuous (fun v : κ → ℝ ↦ A *ᵥ v) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const (y := A i j)).mul (continuous_apply j)

/-! ### 3. Polynomial-exponential growth scale -/

/-- Polynomial-exponential growth scale `(t + 1) ^ d * r ^ t` (positive when `r > 0`). -/
def polyExpScale (d : ℕ) (r : ℝ) (t : ℕ) : ℝ := (t + 1 : ℝ) ^ d * r ^ t

theorem polyExpScale_def (d : ℕ) (r : ℝ) (t : ℕ) :
    polyExpScale d r t = (t + 1 : ℝ) ^ d * r ^ t := rfl

@[simp] theorem polyExpScale_zero_deg (r : ℝ) (t : ℕ) : polyExpScale 0 r t = r ^ t := by
  simp [polyExpScale]

@[simp] theorem polyExpScale_zero_time (d : ℕ) (r : ℝ) : polyExpScale d r 0 = 1 := by
  simp [polyExpScale]

@[simp] theorem polyExpScale_one_right (d t : ℕ) : polyExpScale d 1 t = (t + 1 : ℝ) ^ d := by
  simp [polyExpScale]

theorem polyExpScale_succ_deg (d : ℕ) (r : ℝ) (t : ℕ) :
    polyExpScale (d + 1) r t = (t + 1 : ℝ) * polyExpScale d r t := by
  simp [polyExpScale, pow_succ', mul_assoc]

theorem polyExpScale_nonneg {r : ℝ} (hr : 0 ≤ r) (d t : ℕ) : 0 ≤ polyExpScale d r t :=
  mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg hr t)

theorem polyExpScale_pos {r : ℝ} (hr : 0 < r) (d t : ℕ) : 0 < polyExpScale d r t :=
  mul_pos (pow_pos (by positivity) d) (pow_pos hr t)

theorem polyExpScale_ne_zero {r : ℝ} (hr : 0 < r) (d t : ℕ) : polyExpScale d r t ≠ 0 :=
  (polyExpScale_pos hr d t).ne'

/-- Consecutive ratio formula for `polyExpScale`. -/
theorem polyExpScale_succ_div {r : ℝ} (hr : 0 < r) (d t : ℕ) :
    polyExpScale d r (t + 1) / polyExpScale d r t = ((t + 2 : ℝ) / (t + 1 : ℝ)) ^ d * r := by
  simp only [polyExpScale_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
    pow_succ, div_pow]
  field_simp [(by positivity : (t + 1 : ℝ) ≠ 0), (pow_pos hr t).ne']

/-- Consecutive ratios of `polyExpScale d r` converge to `r` for every `d : ℕ` and `r > 0`. -/
theorem tendsto_polyExpScale_succ_div (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ ↦ polyExpScale d r (t + 1) / polyExpScale d r t) atTop (𝓝 r) := by
  simp_rw [polyExpScale_succ_div hr d]
  have hadd : Tendsto (fun t : ℕ ↦ 1 + ((t + 1 : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_add_one_zero
  have hfrac : Tendsto (fun t : ℕ ↦ (t + 2 : ℝ) / (t + 1 : ℝ)) atTop (𝓝 1) :=
    hadd.congr fun t ↦ by field_simp [(by positivity : (t + 1 : ℝ) ≠ 0)]; ring
  simpa [one_pow, one_mul] using (hfrac.pow d).mul_const r

/-! ### 4. Subcritical affine recurrences and matrix convolution limits -/

section Subcritical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subcritical polynomial-exponential forced recurrence (Case 1)**: if `perronRoot Θ < r` and
`(polyExpScale d r t)⁻¹ • f t → c`, then `(polyExpScale d r t)⁻¹ • x t → (r • 1 - Θ)⁻¹ *ᵥ c`. -/
theorem tendsto_polyExpScale_subcritical {Θ : Matrix ι ι ℝ} {d : ℕ} {r : ℝ}
    (hr : perronRoot Θ < r) {x f : ℕ → ι → ℝ} (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t)
    {c : ι → ℝ} (hf : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • f t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • x t) atTop
      (𝓝 ((r • (1 : Matrix ι ι ℝ) - Θ)⁻¹ *ᵥ c)) := by
  have hrp : 0 < r := lt_of_le_of_lt (perronRoot_nonneg Θ) hr
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  let g : ℕ → ι → ℝ := fun m ↦ (polyExpScale d r m)⁻¹ • f m
  let q : ℕ → ℕ → ℝ := fun t k ↦ (((t - 1 - k + 1 : ℕ) : ℝ) / (t + 1 : ℝ)) ^ d
  have hterm : ∀ t, ((polyExpScale d r t)⁻¹ • x t) i =
      ((t + 1 : ℝ) ^ d)⁻¹ * (((r⁻¹ ^ t) • Θ ^ t) *ᵥ x 0) i + ∑ j : ι, ∑ k ∈ Finset.range t,
        (r⁻¹ ^ (k + 1) * (Θ ^ k) i j) * (q t k * g (t - 1 - k) j) := fun t ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mulVec_recurrence_eq_rev Θ x f hrec t, Pi.add_apply, mul_add,
      sum_mulVec_coord_swap, Finset.mul_sum]
    congr 1
    · simp only [polyExpScale_def, mul_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_pow]; ring
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      have hfm : f (t - 1 - k) j = polyExpScale d r (t - 1 - k) * g (t - 1 - k) j := by
        simp only [g, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (polyExpScale_ne_zero hrp d _), one_mul]
      have hrpow : r ^ t = r ^ (t - 1 - k) * r ^ (k + 1) := by
        rw [← pow_add, show t - 1 - k + (k + 1) = t by omega]
      rw [hfm]; simp only [q, polyExpScale_def, mul_inv, inv_pow, div_pow, Nat.cast_add,
        Nat.cast_one, hrpow]
      field_simp [(by positivity : (t + 1 : ℝ) ^ d ≠ 0),
        (pow_pos hrp (k + 1)).ne', (pow_pos hrp (t - 1 - k)).ne']
  simp_rw [hterm]
  have hpow0 : Tendsto (fun t : ℕ ↦ (((r⁻¹ ^ t) • Θ ^ t) *ᵥ x 0) i) atTop (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp (((continuous_mulVec_const (x 0)).tendsto 0).comp
      (tendsto_inv_pow_smul_pow_atTop_zero_of_perronRoot_lt hr))) i
  have h1 : Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ d)⁻¹ * (((r⁻¹ ^ t) • Θ ^ t) *ᵥ x 0) i)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa only [norm_zero] using hpow0.norm)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (n := d) (show (1 : ℝ) ≤ t + 1 by linarith)))
  have h2 : Tendsto (fun t ↦ ∑ j : ι, ∑ k ∈ Finset.range t, (r⁻¹ ^ (k + 1) * (Θ ^ k) i j) *
      (q t k * g (t - 1 - k) j)) atTop (𝓝 (((r • (1 : Matrix ι ι ℝ) - Θ)⁻¹ *ᵥ c) i)) := by
    simp only [mulVec, dotProduct]; refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hgj : Tendsto (fun m ↦ g m j) atTop (𝓝 (c j)) := (tendsto_pi_nhds.mp hf) j
    obtain ⟨M, hM0, hMb⟩ := exists_bound_of_tendsto_real hgj
    have hconv := tendsto_sum_range_mul_of_summable (a := fun k ↦ r⁻¹ ^ (k + 1) * (Θ ^ k) i j)
      (w := fun t k ↦ q t k * g (t - 1 - k) j) (w_lim := fun _ ↦ c j)
      (summable_norm_inv_pow_mul_pow_apply hr i j) hM0
      (Eventually.of_forall fun t k hkt ↦ by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (by positivity) d)]
        have hle : (((t - 1 - k + 1 : ℕ) : ℝ) / (t + 1 : ℝ)) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast (show t - 1 - k + 1 ≤ t + 1 by omega))
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hle)
          (norm_nonneg _)).trans (by rw [one_mul]; exact hMb _))
      (fun k ↦ by
        have hm := (tendsto_sub_div_add_one_pow k d).mul (hgj.comp (tendsto_sub_one_sub k))
        rwa [one_mul] at hm)
    rwa [tsum_mul_right, (hasSum_inv_smul_one_sub_apply hr i j).tsum_eq] at hconv
  simpa [zero_add] using h1.add h2

/-- **Subcritical affine recurrence limit**: if `perronRoot Θ < 1`, `b t → b*`, and
`x (t + 1) = Θ *ᵥ x t + b t`, then `x t → (1 - Θ)⁻¹ *ᵥ b*`. -/
theorem tendsto_affine_recurrence_of_perronRoot_lt_one {Θ : Matrix ι ι ℝ}
    (hΘ : perronRoot Θ < 1) {x b : ℕ → ι → ℝ} (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + b t)
    {b_lim : ι → ℝ} (hb : Tendsto b atTop (𝓝 b_lim)) :
    Tendsto x atTop (𝓝 (((1 : Matrix ι ι ℝ) - Θ)⁻¹ *ᵥ b_lim)) := by
  simpa [polyExpScale_zero_deg, one_pow, inv_one, one_smul] using
    tendsto_polyExpScale_subcritical (d := 0) (r := 1) hΘ hrec (by simpa using hb)

/-- **Subcritical matrix convolution limit**: if `perronRoot Θ < 1` and `F t → F*`, then
`∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * F k → (1 - Θ)⁻¹ * F*`. -/
theorem tendsto_matrix_convolution_of_perronRoot_lt_one {κ : Type*} {Θ : Matrix ι ι ℝ}
    (hΘ : perronRoot Θ < 1) {F : ℕ → Matrix ι κ ℝ} {F_lim : Matrix ι κ ℝ}
    (hF : Tendsto F atTop (𝓝 F_lim)) :
    Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * F k) atTop
      (𝓝 (((1 : Matrix ι ι ℝ) - Θ)⁻¹ * F_lim)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
  have hrew : ∀ t, (∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * F k) i l =
      ∑ j : ι, ∑ k ∈ Finset.range t, (Θ ^ k) i j * F (t - 1 - k) j l := fun t ↦ by
    rw [sum_range_reflect_id (fun a b ↦ Θ ^ a * F b) t]
    simp only [Matrix.sum_apply, Matrix.mul_apply]; exact Finset.sum_comm
  simp_rw [hrew, Matrix.mul_apply]; refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hFjl := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hF) j)) l
  obtain ⟨M, hM0, hMb⟩ := exists_bound_of_tendsto_real hFjl
  have hconv := tendsto_sum_range_mul_of_summable (a := fun k ↦ (Θ ^ k) i j)
    (w := fun t k ↦ F (t - 1 - k) j l) (w_lim := fun _ ↦ F_lim j l)
    (by simpa [inv_one, one_pow, one_mul] using summable_norm_inv_pow_mul_pow_apply hΘ i j) hM0
    (Eventually.of_forall fun _ _ _ ↦ hMb _) (fun k ↦ hFjl.comp (tendsto_sub_one_sub k))
  rwa [tsum_mul_right, show (∑' k : ℕ, (Θ ^ k) i j) = ((1 : Matrix ι ι ℝ) - Θ)⁻¹ i j by
    simpa [inv_one, one_pow, one_mul, one_smul] using
      (hasSum_inv_smul_one_sub_apply hΘ i j).tsum_eq] at hconv

/-- **Subcritical block matrix convolution limit**: if `perronRoot Θ < 1` and `S ^ t → S*`, then
`∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * B * S ^ k → (1 - Θ)⁻¹ * B * S*`. -/
theorem tendsto_matrix_block_convolution_of_perronRoot_lt_one {κ : Type*} [Fintype κ]
    [DecidableEq κ] {Θ : Matrix ι ι ℝ} (hΘ : perronRoot Θ < 1) (B : Matrix ι κ ℝ)
    {S S_lim : Matrix κ κ ℝ} (hS : Tendsto (fun t : ℕ ↦ S ^ t) atTop (𝓝 S_lim)) :
    Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, Θ ^ (t - 1 - k) * B * S ^ k) atTop
      (𝓝 (((1 : Matrix ι ι ℝ) - Θ)⁻¹ * B * S_lim)) := by
  have hBS : Tendsto (fun t : ℕ ↦ B * S ^ t) atTop (𝓝 (B * S_lim)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto S_lim).comp hS
  simpa only [Matrix.mul_assoc] using tendsto_matrix_convolution_of_perronRoot_lt_one hΘ hBS
end Subcritical

/-! ### 5. Weighted Cesàro power-sum and convolution limits -/

/-- **Power-sum asymptotic**: `((t + 1) ^ (d + 1))⁻¹ * ∑_{k<t} (k + 1)^d → (d + 1)⁻¹`. -/
theorem tendsto_sum_pow_div_pow_succ (d : ℕ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ * ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d)
      atTop (𝓝 ((d + 1 : ℝ)⁻¹)) := by
  let S : ℕ → ℕ → ℝ := fun j t ↦ ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ j
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) + 1 : ℝ) ^ (d + 1) - (k + 1 : ℝ) ^ (d + 1) =
      (d + 1 : ℝ) * (k + 1 : ℝ) ^ d +
        ∑ j ∈ Finset.range d, (Nat.choose (d + 1) j : ℝ) * (k + 1 : ℝ) ^ j := fun k ↦ by
    have hbin := add_pow (k + 1 : ℝ) (1 : ℝ) (d + 1)
    simp only [Nat.cast_add, Nat.cast_one, one_pow, mul_one] at hbin ⊢
    rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right,
      Finset.sum_range_succ, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, add_comm]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hformula : ∀ t : ℕ, ((t + 1 : ℝ) ^ (d + 1))⁻¹ * S d t =
      (d + 1 : ℝ)⁻¹ * (1 - ((t + 1 : ℝ) ^ (d + 1))⁻¹ - ∑ j ∈ Finset.range d,
        (Nat.choose (d + 1) j : ℝ) * (((t + 1 : ℝ) ^ (d + 1))⁻¹ * S j t)) := fun t ↦ by
    have hid : (t + 1 : ℝ) ^ (d + 1) - 1 = (d + 1 : ℝ) * S d t +
        ∑ j ∈ Finset.range d, (Nat.choose (d + 1) j : ℝ) * S j t := by
      rw [show (t + 1 : ℝ) ^ (d + 1) - 1 = ∑ k ∈ Finset.range t,
        (((k + 1 : ℕ) + 1 : ℝ) ^ (d + 1) - (k + 1 : ℝ) ^ (d + 1)) by
        simpa using (Finset.sum_range_sub (fun k : ℕ ↦ (k + 1 : ℝ) ^ (d + 1)) t).symm]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hmul := congrArg (fun z ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ * z) hid
    rw [mul_sub, inv_mul_cancel₀ (by positivity), mul_one, mul_add] at hmul
    rw [show ((t + 1 : ℝ) ^ (d + 1))⁻¹ * ∑ j ∈ Finset.range d,
        (Nat.choose (d + 1) j : ℝ) * S j t = ∑ j ∈ Finset.range d,
          (Nat.choose (d + 1) j : ℝ) * (((t + 1 : ℝ) ^ (d + 1))⁻¹ * S j t) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hmul
    exact (eq_inv_mul_iff_mul_eq₀ (by positivity)).mpr (by
      rw [show ((t + 1 : ℝ) ^ (d + 1))⁻¹ * ((d + 1 : ℝ) * S d t) =
        (d + 1 : ℝ) * (((t + 1 : ℝ) ^ (d + 1))⁻¹ * S d t) by ring] at hmul; linarith)
  change Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ * S d t) atTop (𝓝 ((d + 1 : ℝ)⁻¹))
  simp_rw [hformula]
  have hlow : Tendsto (fun t : ℕ ↦ ∑ j ∈ Finset.range d,
      (Nat.choose (d + 1) j : ℝ) * (((t + 1 : ℝ) ^ (d + 1))⁻¹ * S j t)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range d, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have ht : Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ * S j t) atTop (𝓝 0) :=
      squeeze_zero (fun (t : ℕ) ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (fun t ↦ (mul_le_mul_of_nonneg_left ((sum_range_pow_le j t).trans
          (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hj)))
            (by positivity)).trans_eq <| by
            rw [pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d (by positivity)),
              mul_one]) tendsto_inv_add_one_zero
    simpa [mul_zero] using ht.const_mul (Nat.choose (d + 1) j : ℝ)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa [sub_zero, mul_one] using
    ((h1.sub (tendsto_inv_add_one_pow_zero d)).sub hlow).const_mul (d + 1 : ℝ)⁻¹

private lemma tendsto_weighted_cesaro_convolution_real {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (d : ℕ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ *
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * (a (t - 1 - k) * b k))
      atTop (𝓝 ((d + 1 : ℝ)⁻¹ * (A * B))) := by
  let err : ℕ → ℕ → ℝ := fun m n ↦ a m * b n - A * B
  have hmain : Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ *
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * (A * B)) atTop (𝓝 ((d + 1 : ℝ)⁻¹ * (A * B))) := by
    simpa only [← Finset.sum_mul, mul_assoc] using
      (tendsto_sum_pow_div_pow_succ d).mul_const (A * B)
  have herr : Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ *
      ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * err (t - 1 - k) k) atTop (𝓝 0) := by
    obtain ⟨Ma, hMa0, hMab⟩ := exists_bound_of_tendsto_real ha
    obtain ⟨Mb, _, hMbb⟩ := exists_bound_of_tendsto_real hb
    let K : ℝ := Ma * Mb + |A * B|
    have hKb : ∀ m n, |err m n| ≤ K := fun m n ↦ (abs_sub _ _).trans <| by
      rw [abs_mul]; exact add_le_add (mul_le_mul (hMab m) (hMbb n) (abs_nonneg _) hMa0) le_rfl
    rw [Metric.tendsto_atTop]; intro ε hε
    have hprod : Tendsto (fun p : ℕ × ℕ ↦ a p.1 * b p.2) atTop (𝓝 (A * B)) := by
      rw [← Filter.prod_atTop_atTop_eq]; exact (ha.comp tendsto_fst).mul (hb.comp tendsto_snd)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hprod (ε / 2) (half_pos hε))
    let N : ℕ := max N0.1 N0.2; obtain ⟨T, hT⟩ := exists_nat_gt (4 * (N : ℝ) * K / ε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)]
    let p : ℕ → Prop := fun k ↦ N ≤ k ∧ k + N < t
    let sg := (Finset.range t).filter p; let sb := (Finset.range t).filter fun k ↦ ¬ p k
    have hgood : ∑ k ∈ sg, (k + 1 : ℝ) ^ d * |err (t - 1 - k) k| ≤
        (ε / 2) * (t + 1 : ℝ) ^ (d + 1) := calc
      _ ≤ ∑ k ∈ sg, (k + 1 : ℝ) ^ d * (ε / 2) := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (by
            have hpk := (Finset.mem_filter.mp hk).2
            have h1 : N0.1 ≤ t - 1 - k := le_trans (le_max_left N0.1 N0.2) (by omega)
            have h2 : N0.2 ≤ k := le_trans (le_max_right N0.1 N0.2) hpk.1
            have hd := hN0 (t - 1 - k, k) ⟨h1, h2⟩; rw [Real.dist_eq] at hd; exact hd.le)
            (by positivity)
      _ ≤ ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * (ε / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ (ε / 2) * (t + 1 : ℝ) ^ (d + 1) := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (sum_range_pow_le d t) (by positivity)
    have hbc : sb.card ≤ 2 * N := by
      refine (Finset.card_le_card (t := Finset.range N ∪ Finset.Ico (t - N) t) fun k hk ↦ ?_).trans
        ((Finset.card_union_le _ _).trans (by simp only [Finset.card_range, Nat.card_Ico]; omega))
      obtain ⟨hkt, hnp⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hkt
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      exact if hkn : k < N then Or.inl hkn else Or.inr ⟨by omega, hkt⟩
    have hbad : ∑ k ∈ sb, (k + 1 : ℝ) ^ d * |err (t - 1 - k) k| ≤
        (2 * (N : ℝ) * K) * (t + 1 : ℝ) ^ d := calc
      _ ≤ ∑ _ ∈ sb, (t + 1 : ℝ) ^ d * K := Finset.sum_le_sum fun k hk ↦
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast
            (show k + 1 ≤ t + 1 by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega))
            d) (hKb _ _) (abs_nonneg _) (by positivity)
      _ ≤ ((2 * N : ℕ) : ℝ) * ((t + 1 : ℝ) ^ d * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbc) (by positivity)
      _ = (2 * (N : ℝ) * K) * (t + 1 : ℝ) ^ d := by push_cast; ring
    have htri : |∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * err (t - 1 - k) k| ≤
        (ε / 2) * (t + 1 : ℝ) ^ (d + 1) + (2 * (N : ℝ) * K) * (t + 1 : ℝ) ^ d :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        rw [Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_nonneg (by positivity)],
          ← Finset.sum_filter_add_sum_filter_not (Finset.range t) p]
        exact add_le_add hgood hbad
    have htT : (T : ℝ) ≤ t := by exact_mod_cast ht
    have htail : (2 * (N : ℝ) * K) / (t + 1 : ℝ) < ε / 2 := (div_lt_iff₀ (by positivity)).mpr <| by
      linarith [(div_lt_iff₀ hε).mp (by linarith : 4 * (N : ℝ) * K / ε < (t + 1 : ℝ))]
    calc _ ≤ ((t + 1 : ℝ) ^ (d + 1))⁻¹ *
              ((ε / 2) * (t + 1 : ℝ) ^ (d + 1) + (2 * (N : ℝ) * K) * (t + 1 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ε / 2 + (2 * (N : ℝ) * K) / (t + 1 : ℝ) := by
            rw [pow_succ']; field_simp [(by positivity : (t + 1 : ℝ) ^ d ≠ 0),
              (by positivity : (t + 1 : ℝ) ≠ 0)]
      _ < ε := by linarith
  have hsum := herr.add hmain; rw [zero_add] at hsum
  exact hsum.congr fun t ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp only [err]; ring)

/-- **Weighted Cesàro convolution lemma**: if `a t → A` in `Matrix ι κ ℝ` and `c t → c*` in
`κ → ℝ`, then `((t + 1) ^ (d + 1))⁻¹ • ∑_{k<t} (k + 1)^d • (a (t - 1 - k) *ᵥ c k) →
(d + 1)⁻¹ • (A *ᵥ c*)`. -/
theorem tendsto_weighted_cesaro_convolution {ι κ : Type*} [Fintype κ]
    {a : ℕ → Matrix ι κ ℝ} {A : Matrix ι κ ℝ} (ha : Tendsto a atTop (𝓝 A))
    {c : ℕ → κ → ℝ} {c_lim : κ → ℝ} (hc : Tendsto c atTop (𝓝 c_lim)) (d : ℕ) :
    Tendsto (fun t : ℕ ↦ ((t + 1 : ℝ) ^ (d + 1))⁻¹ •
      ∑ k ∈ Finset.range t, ((k + 1 : ℝ) ^ d) • (a (t - 1 - k) *ᵥ c k))
      atTop (𝓝 (((d + 1 : ℝ)⁻¹) • (A *ᵥ c_lim))) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hcoord : ∀ t : ℕ, (((t + 1 : ℝ) ^ (d + 1))⁻¹ •
      ∑ k ∈ Finset.range t, ((k + 1 : ℝ) ^ d) • (a (t - 1 - k) *ᵥ c k)) i =
      ∑ j : κ, ((t + 1 : ℝ) ^ (d + 1))⁻¹ *
        ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ d * (a (t - 1 - k) i j * c k j) := fun t ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  have hlim : (((d + 1 : ℝ)⁻¹) • (A *ᵥ c_lim)) i = ∑ j : κ, (d + 1 : ℝ)⁻¹ * (A i j * c_lim j) := by
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  simp_rw [hcoord]; rw [hlim]
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_weighted_cesaro_convolution_real
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ha) i)) j) ((tendsto_pi_nhds.mp hc) j) d

/-! ### 6. Self-dominant and resonant forced recurrence theorems (Cases 2 and 3) -/

section ForcedRecurrenceCases
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Self-dominant forced recurrence (Case 2, exponential bound)**: if `Θ` is primitive with Perron
eigenvalue `μ` and eigenvectors `u, v`, and `∀ᶠ t, ‖f t‖ ≤ C * ρ ^ t` with `0 ≤ ρ < μ`, then
`(μ⁻¹ ^ (k + 1)) • f k` is summable and
`(μ⁻¹ ^ t) • x t → vecMulVec u v *ᵥ (x 0 + ∑' k, (μ⁻¹ ^ (k + 1)) • f k)`. -/
theorem tendsto_self_dominant_of_norm_le [Nonempty ι] {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsIrreducible) (hper : matrixPeriod Θ = 1)
    {μ : ℝ} {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hΘu : Θ *ᵥ u = μ • u) (hvΘ : v ᵥ* Θ = μ • v) (hvu : v ⬝ᵥ u = 1)
    {x f : ℕ → ι → ℝ} (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t)
    {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < μ) (hf : ∀ᶠ t in atTop, ‖f t‖ ≤ C * ρ ^ t) :
    Summable (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) • f k) ∧
      Tendsto (fun t : ℕ ↦ (μ⁻¹ ^ t) • x t) atTop
        (𝓝 (vecMulVec u v *ᵥ (x 0 + ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • f k))) := by
  have hμ : 0 < μ := lt_of_le_of_lt hρ0 hρ
  have hsn : ∀ j : ι, Summable (fun k : ℕ ↦ ‖μ⁻¹ ^ (k + 1) * f k j‖) := fun j ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hf
    have hg : Summable (fun k : ℕ ↦ (μ⁻¹ * max C 0) * (ρ / μ) ^ (k + N)) :=
      ((summable_geometric_of_lt_one (div_nonneg hρ0 hμ.le) ((div_lt_one hμ).mpr hρ)).mul_left
        (μ⁻¹ * max C 0)).comp_injective (add_left_injective N)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hg
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ.le) _)]
    have hfk : ‖f (k + N) j‖ ≤ max C 0 * ρ ^ (k + N) :=
      (norm_le_pi_norm (f (k + N)) j).trans <| (hN (k + N) (Nat.le_add_left N k)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hρ0 _))
    exact (mul_le_mul_of_nonneg_left hfk (pow_nonneg (inv_nonneg.mpr hμ.le) _)).trans_eq
      (by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring)
  have hs : Summable (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) • f k) := Pi.summable.mpr fun j ↦ (hsn j).of_norm
  refine ⟨hs, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hpl := tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hΘ hper hμ hu hv hΘu hvΘ hvu
  have hterm : ∀ t, ((μ⁻¹ ^ t) • x t) i = (((μ⁻¹ ^ t) • Θ ^ t) *ᵥ x 0) i +
      ∑ j : ι, ∑ k ∈ Finset.range t, (μ⁻¹ ^ (k + 1) * f k j) *
        (((μ⁻¹ ^ (t - 1 - k)) • Θ ^ (t - 1 - k)) i j) := fun t ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mulVec_recurrence_eq Θ x f hrec t, Pi.add_apply, mul_add,
      sum_mulVec_coord_swap, Finset.mul_sum]
    congr 1
    · simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [show μ⁻¹ ^ t = μ⁻¹ ^ (k + 1) * μ⁻¹ ^ (t - 1 - k) by
        rw [← pow_add, show (k + 1) + (t - 1 - k) = t by omega]]; ring
  simp_rw [hterm]
  have h1 := (tendsto_pi_nhds.mp (((continuous_mulVec_const (x 0)).tendsto _).comp hpl)) i
  have h2 : Tendsto (fun t ↦ ∑ j : ι, ∑ k ∈ Finset.range t, (μ⁻¹ ^ (k + 1) * f k j) *
      (((μ⁻¹ ^ (t - 1 - k)) • Θ ^ (t - 1 - k)) i j)) atTop
      (𝓝 ((vecMulVec u v *ᵥ ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • f k) i)) := by
    simp only [mulVec, dotProduct]; refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hlij := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpl) i)) j
    obtain ⟨M, hM0, hMb⟩ := exists_bound_of_tendsto_real hlij
    have hconv := tendsto_sum_range_mul_of_summable (a := fun k ↦ μ⁻¹ ^ (k + 1) * f k j)
      (w := fun t k ↦ ((μ⁻¹ ^ (t - 1 - k)) • Θ ^ (t - 1 - k)) i j)
      (w_lim := fun _ ↦ vecMulVec u v i j) (hsn j) hM0 (Eventually.of_forall fun _ _ _ ↦ hMb _)
      (fun k ↦ hlij.comp (tendsto_sub_one_sub k))
    rw [show (∑' k : ℕ, (μ⁻¹ ^ (k + 1) • f k)) j = ∑' k : ℕ, μ⁻¹ ^ (k + 1) * f k j by
      simpa [Pi.smul_apply, smul_eq_mul] using (Pi.hasSum.mp hs.hasSum j).tsum_eq.symm]
    rwa [tsum_mul_right, mul_comm] at hconv
  simpa [mulVec_add] using h1.add h2

/-- **Self-dominant forced recurrence (Case 2, polynomial-exponential forcing)**: if `Θ` is
primitive with Perron eigenvalue `μ`, `0 < r < μ`, and `(polyExpScale d r t)⁻¹ • f t → c`, then
`(μ⁻¹ ^ (k + 1)) • f k` is summable and
`(μ⁻¹ ^ t) • x t → vecMulVec u v *ᵥ (x 0 + ∑' k, (μ⁻¹ ^ (k + 1)) • f k)`. -/
theorem tendsto_self_dominant_of_polyExpScale [Nonempty ι] {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsIrreducible) (hper : matrixPeriod Θ = 1)
    {μ r : ℝ} {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hΘu : Θ *ᵥ u = μ • u) (hvΘ : v ᵥ* Θ = μ • v) (hvu : v ⬝ᵥ u = 1)
    {x f : ℕ → ι → ℝ} (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t)
    {d : ℕ} {c : ι → ℝ} (hr0 : 0 < r) (hrμ : r < μ)
    (hf : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • f t) atTop (𝓝 c)) :
    Summable (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) • f k) ∧
      Tendsto (fun t : ℕ ↦ (μ⁻¹ ^ t) • x t) atTop
        (𝓝 (vecMulVec u v *ᵥ (x 0 + ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • f k))) := by
  set ρ : ℝ := (r + μ) / 2 with hρ_def
  have hρ0 : 0 < ρ := by linarith [hρ_def]
  have hq0 : 0 < r / ρ := div_pos hr0 hρ0
  have hq1 : r / ρ < 1 := (div_lt_one hρ0).mpr (by linarith [hρ_def])
  have hpoly0 : Tendsto (fun t : ℕ ↦ (t + 1 : ℝ) ^ d * (r / ρ) ^ t) atTop (𝓝 0) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one d (r := r / ρ)
      (by rwa [Real.norm_of_nonneg hq0.le])
    have hdiv := (hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).div_const (r / ρ)
    rw [zero_div] at hdiv
    exact hdiv.congr fun t ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hq0.ne']
  refine tendsto_self_dominant_of_norm_le (C := ‖c‖ + 1) hΘ hper hu hv hΘu hvΘ hvu hrec hρ0.le
    (by linarith [hρ_def]) ?_
  filter_upwards [hpoly0.eventually (gt_mem_nhds zero_lt_one),
    hf.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with t hp hn
  have hsp := polyExpScale_pos hr0 d t
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsp.le)] at hn
  calc ‖f t‖ ≤ (‖c‖ + 1) * ((t + 1 : ℝ) ^ d * r ^ t) := by
        have := mul_le_mul_of_nonneg_left hn.le hsp.le
        rwa [← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul, mul_comm (polyExpScale d r t)] at this
    _ = (‖c‖ + 1) * ((t + 1 : ℝ) ^ d * (r / ρ) ^ t) * ρ ^ t := by
        rw [div_pow]; field_simp [(pow_pos hρ0 t).ne']
    _ ≤ (‖c‖ + 1) * ρ ^ t := by
        simpa [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp.le (by positivity)) (pow_nonneg hρ0.le t)

/-- **Resonant Jordan-block forced recurrence (Case 3)**: if `Θ` is primitive with Perron
eigenvalue `r > 0` and `(polyExpScale d r t)⁻¹ • f t → c`, then the polynomial growth exponent
increments `d ↦ d + 1` with no zero-forcing restriction:
`(polyExpScale (d + 1) r t)⁻¹ • x t → ((d + 1) * r)⁻¹ • (vecMulVec u v *ᵥ c)`. -/
theorem tendsto_polyExpScale_resonant [Nonempty ι] {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsIrreducible) (hper : matrixPeriod Θ = 1)
    {r : ℝ} (hr : 0 < r) {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hΘu : Θ *ᵥ u = r • u) (hvΘ : v ᵥ* Θ = r • v) (hvu : v ⬝ᵥ u = 1)
    {x f : ℕ → ι → ℝ} (hrec : ∀ t, x (t + 1) = Θ *ᵥ x t + f t)
    {d : ℕ} {c : ι → ℝ} (hf : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • f t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ (polyExpScale (d + 1) r t)⁻¹ • x t) atTop
      (𝓝 ((((d + 1 : ℝ) * r)⁻¹) • (vecMulVec u v *ᵥ c))) := by
  let a : ℕ → Matrix ι ι ℝ := fun m ↦ (r⁻¹ ^ m) • Θ ^ m
  let g : ℕ → ι → ℝ := fun k ↦ (polyExpScale d r k)⁻¹ • f k
  have ha : Tendsto a atTop (𝓝 (vecMulVec u v)) :=
    tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hΘ hper hr hu hv hΘu hvΘ hvu
  have hdecomp : ∀ t, (polyExpScale (d + 1) r t)⁻¹ • x t =
      ((t + 1 : ℝ) ^ (d + 1))⁻¹ • (a t *ᵥ x 0) + r⁻¹ • (((t + 1 : ℝ) ^ (d + 1))⁻¹ •
        ∑ k ∈ Finset.range t, ((k + 1 : ℝ) ^ d) • (a (t - 1 - k) *ᵥ g k)) := fun t ↦ by
    rw [mulVec_recurrence_eq Θ x f hrec t, smul_add]; congr 1
    · ext i; simp only [a, polyExpScale_def, mul_inv, inv_pow, smul_mulVec, Pi.smul_apply,
        smul_eq_mul]; ring
    · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      rw [show f k = polyExpScale d r k • g k by
        simp only [g, smul_smul, mul_inv_cancel₀ (polyExpScale_ne_zero hr d k), one_smul]]
      ext i
      have hpow : r ^ t = r * r ^ (t - 1 - k) * r ^ k := by
        rw [mul_assoc, ← pow_add, ← pow_succ', show (t - 1 - k) + k + 1 = t by omega]
      simp only [a, polyExpScale_def, mulVec_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul,
        mul_inv, inv_pow, hpow]
      field_simp [hr.ne', (pow_pos hr (t - 1 - k)).ne', (pow_pos hr k).ne']
  simp_rw [hdecomp]
  have h1 := (tendsto_inv_add_one_pow_zero d).smul
    (((continuous_mulVec_const (x 0)).tendsto _).comp ha)
  rw [zero_smul] at h1
  have h2 := (tendsto_weighted_cesaro_convolution ha hf d).const_smul r⁻¹
  rw [smul_smul, show r⁻¹ * (d + 1 : ℝ)⁻¹ = ((d + 1 : ℝ) * r)⁻¹ by rw [mul_inv, mul_comm]] at h2
  have hadd := h1.add h2; rwa [zero_add] at hadd
end ForcedRecurrenceCases

/-! ### 7. Two-block coupled system corollaries -/

section TwoBlockCoupled

private lemma tendsto_twoBlock_forcing_lim {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] {r : ℝ} (hr : 0 < r) {Θ₁₁ : Matrix ι₁ ι₁ ℝ} (hΘ₁₁ : Θ₁₁.IsIrreducible)
    (hper₁ : matrixPeriod Θ₁₁ = 1) {u₁ v₁ : ι₁ → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hΘ₁₁u : Θ₁₁ *ᵥ u₁ = r • u₁) (hv₁Θ : v₁ ᵥ* Θ₁₁ = r • v₁) (hvu₁ : v₁ ⬝ᵥ u₁ = 1)
    (Θ₂₁ : Matrix ι₂ ι₁ ℝ) {x₁ : ℕ → ι₁ → ℝ} (hx₁ : ∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t) :
    Tendsto (fun t : ℕ ↦ (polyExpScale 0 r t)⁻¹ • (Θ₂₁ *ᵥ x₁ t)) atTop
      (𝓝 (Θ₂₁ *ᵥ (vecMulVec u₁ v₁ *ᵥ x₁ 0))) := by
  have heq : ∀ t, (polyExpScale 0 r t)⁻¹ • (Θ₂₁ *ᵥ x₁ t) =
      Θ₂₁ *ᵥ (((r⁻¹ ^ t) • Θ₁₁ ^ t) *ᵥ x₁ 0) := fun t ↦ by
    rw [mulVec_recurrence_hom_eq Θ₁₁ x₁ hx₁ t, polyExpScale_zero_deg, ← inv_pow, smul_mulVec,
      mulVec_smul]
  simp_rw [heq]
  exact (((continuous_const_mulVec Θ₂₁).comp (continuous_mulVec_const (x₁ 0))).tendsto _).comp
    (tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hΘ₁₁ hper₁ hr hu₁ hv₁ hΘ₁₁u hv₁Θ hvu₁)

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Two-block coupled system — forcing-dominant case (`perronRoot Θ₂₂ < r₁`)**:
`(r₁⁻¹ ^ t) • x₂ t → (r₁ • 1 - Θ₂₂)⁻¹ *ᵥ (Θ₂₁ *ᵥ (vecMulVec u₁ v₁ *ᵥ x₁ 0))`. -/
theorem tendsto_twoBlock_forcing_dominant [Nonempty ι₁]
    {Θ₁₁ : Matrix ι₁ ι₁ ℝ} (hΘ₁₁ : Θ₁₁.IsIrreducible) (hper₁ : matrixPeriod Θ₁₁ = 1)
    {r₁ : ℝ} {u₁ v₁ : ι₁ → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hΘ₁₁u : Θ₁₁ *ᵥ u₁ = r₁ • u₁) (hv₁Θ : v₁ ᵥ* Θ₁₁ = r₁ • v₁) (hvu₁ : v₁ ⬝ᵥ u₁ = 1)
    {Θ₂₂ : Matrix ι₂ ι₂ ℝ} (hr : perronRoot Θ₂₂ < r₁) (Θ₂₁ : Matrix ι₂ ι₁ ℝ)
    {x₁ : ℕ → ι₁ → ℝ} (hx₁ : ∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t)
    {x₂ : ℕ → ι₂ → ℝ} (hx₂ : ∀ t, x₂ (t + 1) = Θ₂₂ *ᵥ x₂ t + Θ₂₁ *ᵥ x₁ t) :
    Tendsto (fun t : ℕ ↦ (r₁⁻¹ ^ t) • x₂ t) atTop
      (𝓝 ((r₁ • (1 : Matrix ι₂ ι₂ ℝ) - Θ₂₂)⁻¹ *ᵥ (Θ₂₁ *ᵥ (vecMulVec u₁ v₁ *ᵥ x₁ 0)))) := by
  simpa [polyExpScale_zero_deg, inv_pow] using tendsto_polyExpScale_subcritical (d := 0) (r := r₁)
    hr hx₂ (tendsto_twoBlock_forcing_lim (lt_of_le_of_lt (perronRoot_nonneg Θ₂₂) hr)
      hΘ₁₁ hper₁ hu₁ hv₁ hΘ₁₁u hv₁Θ hvu₁ Θ₂₁ hx₁)

/-- **Two-block coupled system — self-dominant case (`perronRoot Θ₁₁ < r₂`)**:
`(r₂⁻¹ ^ t) • x₂ t → vecMulVec u₂ v₂ *ᵥ (x₂ 0 + Θ₂₁ *ᵥ ((r₂ • 1 - Θ₁₁)⁻¹ *ᵥ x₁ 0))`. -/
theorem tendsto_twoBlock_self_dominant [Nonempty ι₂]
    {Θ₂₂ : Matrix ι₂ ι₂ ℝ} (hΘ₂₂ : Θ₂₂.IsIrreducible) (hper₂ : matrixPeriod Θ₂₂ = 1)
    {r₂ : ℝ} {u₂ v₂ : ι₂ → ℝ} (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ i, 0 < v₂ i)
    (hΘ₂₂u : Θ₂₂ *ᵥ u₂ = r₂ • u₂) (hv₂Θ : v₂ ᵥ* Θ₂₂ = r₂ • v₂) (hvu₂ : v₂ ⬝ᵥ u₂ = 1)
    {Θ₁₁ : Matrix ι₁ ι₁ ℝ} (hr : perronRoot Θ₁₁ < r₂) (Θ₂₁ : Matrix ι₂ ι₁ ℝ)
    {x₁ : ℕ → ι₁ → ℝ} (hx₁ : ∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t)
    {x₂ : ℕ → ι₂ → ℝ} (hx₂ : ∀ t, x₂ (t + 1) = Θ₂₂ *ᵥ x₂ t + Θ₂₁ *ᵥ x₁ t) :
    Tendsto (fun t : ℕ ↦ (r₂⁻¹ ^ t) • x₂ t) atTop
      (𝓝 (vecMulVec u₂ v₂ *ᵥ
        (x₂ 0 + Θ₂₁ *ᵥ ((r₂ • (1 : Matrix ι₁ ι₁ ℝ) - Θ₁₁)⁻¹ *ᵥ x₁ 0)))) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρl⟩, hb⟩ := exists_norm_pow_le_of_perronRoot_lt hr
  let M : ℝ := (∑ i : ι₂, ∑ j : ι₁, |Θ₂₁ i j|) * (∑ l : ι₁, |x₁ 0 l|) * C
  have hfb : ∀ t : ℕ, ‖Θ₂₁ *ᵥ x₁ t‖ ≤ M * ρ ^ t := fun t ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hρ0.le t))]
    intro i; rw [mulVec_recurrence_hom_eq Θ₁₁ x₁ hx₁ t, Real.norm_eq_abs, mulVec, dotProduct]
    have hinner : ∀ j : ι₁, |((Θ₁₁ ^ t) *ᵥ x₁ 0) j| ≤ (∑ l : ι₁, |x₁ 0 l|) * (C * ρ ^ t) :=
      fun j ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| calc
        _ ≤ ∑ l : ι₁, (C * ρ ^ t) * |x₁ 0 l| := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb t j l) (abs_nonneg _)
        _ = (∑ l : ι₁, |x₁ 0 l|) * (C * ρ ^ t) := by rw [← Finset.mul_sum, mul_comm]
    calc _ ≤ (∑ j : ι₁, |Θ₂₁ i j|) * ((∑ l : ι₁, |x₁ 0 l|) * (C * ρ ^ t)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner j) (abs_nonneg _)).trans_eq
              (Finset.sum_mul ..).symm
      _ ≤ (∑ i' : ι₂, ∑ j : ι₁, |Θ₂₁ i' j|) * ((∑ l : ι₁, |x₁ 0 l|) * (C * ρ ^ t)) :=
            mul_le_mul_of_nonneg_right (Finset.single_le_sum
              (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Θ₂₁ i' j)) (Finset.mem_univ i))
              (by positivity)
      _ = M * ρ ^ t := by simp only [M]; ring
  have hmain := (tendsto_self_dominant_of_norm_le hΘ₂₂ hper₂ hu₂ hv₂ hΘ₂₂u hv₂Θ hvu₂ hx₂
    hρ0.le hρl (Eventually.of_forall hfb)).2
  let R : Matrix ι₁ ι₁ ℝ := (r₂ • (1 : Matrix ι₁ ι₁ ℝ) - Θ₁₁)⁻¹
  have htsum : (∑' k : ℕ, (r₂⁻¹ ^ (k + 1)) • (Θ₂₁ *ᵥ x₁ k)) = Θ₂₁ *ᵥ (R *ᵥ x₁ 0) :=
    HasSum.tsum_eq <| Pi.hasSum.mpr fun i ↦ by
      have hcoord : ∀ k, ((r₂⁻¹ ^ (k + 1)) • (Θ₂₁ *ᵥ x₁ k)) i =
          ∑ j : ι₁, ∑ l : ι₁, Θ₂₁ i j * (r₂⁻¹ ^ (k + 1) * (Θ₁₁ ^ k) j l) * x₁ 0 l := fun k ↦ by
        rw [mulVec_recurrence_hom_eq Θ₁₁ x₁ hx₁ k]
        simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlim_c : (Θ₂₁ *ᵥ (R *ᵥ x₁ 0)) i = ∑ j : ι₁, ∑ l : ι₁, Θ₂₁ i j * R j l * x₁ 0 l := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hcoord, hlim_c]
      exact hasSum_sum fun j _ ↦ hasSum_sum fun l _ ↦
        ((hasSum_inv_smul_one_sub_apply hr j l).mul_left (Θ₂₁ i j)).mul_right (x₁ 0 l)
  rwa [htsum] at hmain

/-- **Two-block coupled system — resonant case (`r > 0`, arbitrary coupling `Θ₂₁`)**:
`(((t + 1) * r ^ t)⁻¹) • x₂ t → r⁻¹ • (vecMulVec u₂ v₂ *ᵥ (Θ₂₁ *ᵥ (vecMulVec u₁ v₁ *ᵥ x₁ 0)))`. -/
theorem tendsto_twoBlock_resonant [Nonempty ι₁] [Nonempty ι₂] {r : ℝ} (hr : 0 < r)
    {Θ₁₁ : Matrix ι₁ ι₁ ℝ} (hΘ₁₁ : Θ₁₁.IsIrreducible) (hper₁ : matrixPeriod Θ₁₁ = 1)
    {u₁ v₁ : ι₁ → ℝ} (hu₁ : ∀ i, 0 < u₁ i) (hv₁ : ∀ i, 0 < v₁ i)
    (hΘ₁₁u : Θ₁₁ *ᵥ u₁ = r • u₁) (hv₁Θ : v₁ ᵥ* Θ₁₁ = r • v₁) (hvu₁ : v₁ ⬝ᵥ u₁ = 1)
    {Θ₂₂ : Matrix ι₂ ι₂ ℝ} (hΘ₂₂ : Θ₂₂.IsIrreducible) (hper₂ : matrixPeriod Θ₂₂ = 1)
    {u₂ v₂ : ι₂ → ℝ} (hu₂ : ∀ i, 0 < u₂ i) (hv₂ : ∀ i, 0 < v₂ i)
    (hΘ₂₂u : Θ₂₂ *ᵥ u₂ = r • u₂) (hv₂Θ : v₂ ᵥ* Θ₂₂ = r • v₂) (hvu₂ : v₂ ⬝ᵥ u₂ = 1)
    (Θ₂₁ : Matrix ι₂ ι₁ ℝ)
    {x₁ : ℕ → ι₁ → ℝ} (hx₁ : ∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t)
    {x₂ : ℕ → ι₂ → ℝ} (hx₂ : ∀ t, x₂ (t + 1) = Θ₂₂ *ᵥ x₂ t + Θ₂₁ *ᵥ x₁ t) :
    Tendsto (fun t : ℕ ↦ (((t + 1 : ℝ) * r ^ t)⁻¹) • x₂ t) atTop
      (𝓝 (r⁻¹ • (vecMulVec u₂ v₂ *ᵥ (Θ₂₁ *ᵥ (vecMulVec u₁ v₁ *ᵥ x₁ 0))))) := by
  simpa [polyExpScale_def, pow_one, zero_add, one_mul] using
    tendsto_polyExpScale_resonant hΘ₂₂ hper₂ hr hu₂ hv₂ hΘ₂₂u hv₂Θ hvu₂ hx₂ (d := 0)
      (tendsto_twoBlock_forcing_lim hr hΘ₁₁ hper₁ hu₁ hv₁ hΘ₁₁u hv₁Θ hvu₁ Θ₂₁ hx₁)
end TwoBlockCoupled

/-! ### 8. Ratio and eventual-sign corollaries for `polyExpScale` -/

section RatioAndSign
variable {ι ι₁ ι₂ : Type*}

/-- If `(polyExpScale d r t)⁻¹ • y t → w` with `w i ≠ 0`, then `y t i` is eventually nonzero. -/
theorem eventually_ne_zero_of_tendsto_polyExpScale {d : ℕ} {r : ℝ} {y : ℕ → ι → ℝ} {w : ι → ℝ}
    (hy : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • y t) atTop (𝓝 w))
    {i : ι} (hwi : w i ≠ 0) : ∀ᶠ t in atTop, y t i ≠ 0 := by
  filter_upwards [((tendsto_pi_nhds.mp hy) i).eventually_ne hwi] with t ht h0
  exact ht (by simp [h0])

/-- If `(polyExpScale d r t)⁻¹ • y t → w` with `r > 0` and `w i ≠ 0`, then consecutive coordinate
ratios `y (t + 1) i / y t i` converge to `r`. -/
theorem tendsto_ratio_of_tendsto_polyExpScale {d : ℕ} {r : ℝ} (hr : 0 < r)
    {y : ℕ → ι → ℝ} {w : ι → ℝ}
    (hy : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • y t) atTop (𝓝 w))
    {i : ι} (hwi : w i ≠ 0) : Tendsto (fun t : ℕ ↦ y (t + 1) i / y t i) atTop (𝓝 r) := by
  let z : ℕ → ℝ := fun t ↦ (polyExpScale d r t)⁻¹ * y t i
  have hz : Tendsto z atTop (𝓝 (w i)) := (tendsto_pi_nhds.mp hy) i
  have hprod : Tendsto (fun t : ℕ ↦ (z (t + 1) / z t) *
      (polyExpScale d r (t + 1) / polyExpScale d r t)) atTop (𝓝 ((w i / w i) * r)) :=
    ((hz.comp (tendsto_add_atTop_nat 1)).div hz hwi).mul (tendsto_polyExpScale_succ_div d hr)
  rw [div_self hwi, one_mul] at hprod
  refine hprod.congr' <| (hz.eventually_ne hwi).mono fun t hzt ↦ ?_
  simp only [z] at hzt ⊢
  field_simp [polyExpScale_ne_zero hr d t, polyExpScale_ne_zero hr d (t + 1)]

/-- If `(polyExpScale d r t)⁻¹ • y t → w` with `r > 0` and `w i ≠ 0`, then `0 < y t i * w i`
eventually. -/
theorem eventually_same_sign_of_tendsto_polyExpScale {d : ℕ} {r : ℝ} (hr : 0 < r)
    {y : ℕ → ι → ℝ} {w : ι → ℝ}
    (hy : Tendsto (fun t ↦ (polyExpScale d r t)⁻¹ • y t) atTop (𝓝 w))
    {i : ι} (hwi : w i ≠ 0) : ∀ᶠ t in atTop, 0 < y t i * w i := by
  filter_upwards [(((tendsto_pi_nhds.mp hy) i).mul_const (w i)).eventually
    (lt_mem_nhds (mul_self_pos.mpr hwi))] with t ht
  simp only [Pi.smul_apply, smul_eq_mul] at ht
  have hs := polyExpScale_pos hr d t; have hmul := mul_pos hs ht
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul

/-- **Eventual same-sign pairing** across possibly distinct growth exponents `(d₁, r₁)` and
`(d₂, r₂)`: if `0 < w₁ i * w₂ j`, then `0 < y₁ t i * y₂ t j` eventually. -/
theorem eventually_same_sign_pair_of_tendsto_polyExpScale {d₁ d₂ : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {y₁ : ℕ → ι₁ → ℝ} {y₂ : ℕ → ι₂ → ℝ}
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hy₁ : Tendsto (fun t ↦ (polyExpScale d₁ r₁ t)⁻¹ • y₁ t) atTop (𝓝 w₁))
    (hy₂ : Tendsto (fun t ↦ (polyExpScale d₂ r₂ t)⁻¹ • y₂ t) atTop (𝓝 w₂))
    {i : ι₁} {j : ι₂} (hsign : 0 < w₁ i * w₂ j) : ∀ᶠ t in atTop, 0 < y₁ t i * y₂ t j := by
  filter_upwards [(((tendsto_pi_nhds.mp hy₁) i).mul ((tendsto_pi_nhds.mp hy₂) j)).eventually
    (lt_mem_nhds hsign)] with t ht
  simp only [Pi.smul_apply, smul_eq_mul] at ht
  have hs1 := polyExpScale_pos hr₁ d₁ t; have hs2 := polyExpScale_pos hr₂ d₂ t
  have hmul := mul_pos (mul_pos hs1 hs2) ht
  rwa [show (polyExpScale d₁ r₁ t * polyExpScale d₂ r₂ t) * (((polyExpScale d₁ r₁ t)⁻¹ * y₁ t i) *
    ((polyExpScale d₂ r₂ t)⁻¹ * y₂ t j)) = y₁ t i * y₂ t j by field_simp [hs1.ne', hs2.ne']] at hmul

/-- **Eventual opposite-sign pairing** across possibly distinct growth exponents `(d₁, r₁)` and
`(d₂, r₂)`: if `w₁ i * w₂ j < 0`, then `y₁ t i * y₂ t j < 0` eventually. -/
theorem eventually_opposite_sign_pair_of_tendsto_polyExpScale {d₁ d₂ : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {y₁ : ℕ → ι₁ → ℝ} {y₂ : ℕ → ι₂ → ℝ}
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hy₁ : Tendsto (fun t ↦ (polyExpScale d₁ r₁ t)⁻¹ • y₁ t) atTop (𝓝 w₁))
    (hy₂ : Tendsto (fun t ↦ (polyExpScale d₂ r₂ t)⁻¹ • y₂ t) atTop (𝓝 w₂))
    {i : ι₁} {j : ι₂} (hsign : w₁ i * w₂ j < 0) : ∀ᶠ t in atTop, y₁ t i * y₂ t j < 0 := by
  have hy₂' : Tendsto (fun t ↦ (polyExpScale d₂ r₂ t)⁻¹ • (-y₂ t)) atTop (𝓝 (-w₂)) := by
    simpa [smul_neg] using hy₂.neg
  filter_upwards [eventually_same_sign_pair_of_tendsto_polyExpScale hr₁ hr₂ hy₁ hy₂'
    (i := i) (j := j) (by simp only [Pi.neg_apply, mul_neg]; linarith)] with t ht
  simp only [Pi.neg_apply, mul_neg] at ht; linarith
end RatioAndSign

/-! ### 9. Concrete nontrivial witnesses -/

/-- Lower-triangular `2 × 2` resonant Jordan-type matrix `[[1/2, 0], [1/4, 1/2]]`. -/
noncomputable def jordanBlockHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 0], ![1 / 4, 1 / 2]]

/-- Explicit power evolution `(jordanBlockHalf ^ t) *ᵥ ![1, 0]` on `Fin 2`. -/
theorem jordanBlockHalf_pow_mulVec (t : ℕ) :
    (jordanBlockHalf ^ t) *ᵥ ![(1 : ℝ), 0] =
      ![(1 / 2 : ℝ) ^ t, (t : ℝ) * (1 / 4) * (1 / 2) ^ (t - 1)] := by
  induction t with
  | zero => ext i; fin_cases i <;> norm_num
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]; ext i; fin_cases i
    · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, jordanBlockHalf,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, jordanBlockHalf,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
      cases t with
      | zero => norm_num
      | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Complete witness for the resonant two-block coupled system induced by `jordanBlockHalf`:
`Θ₁₁ = Θ₂₂ = [[1/2]]`, `Θ₂₁ = [[1/4]]`, `x₁₀ = ![1]`, `x₂₀ = ![0]`. Proves the explicit closed form,
the resonant limit `((t + 1) * (1/2)^t)⁻¹ • x₂ t → ![1/2]`, the ratio limit `1/2`, eventual
positivity, and divergence under naive `O((1/2)^t)` scaling (`Θ₂₁ ≠ 0` sharpness). -/
theorem jordanBlockHalf_coupled_properties :
    let Θ₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let Θ₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let Θ₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 4 : ℝ)]]
    let x₁ : ℕ → Fin 1 → ℝ := fun t ↦ ![(1 / 2 : ℝ) ^ t]
    let x₂ : ℕ → Fin 1 → ℝ := fun t ↦ ![(t : ℝ) * (1 / 4) * (1 / 2) ^ (t - 1)]
    (∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t) ∧ x₂ 0 = ![0] ∧
      (∀ t, x₂ (t + 1) = Θ₂₂ *ᵥ x₂ t + Θ₂₁ *ᵥ x₁ t) ∧
      (∀ t, x₁ t 0 = ((jordanBlockHalf ^ t) *ᵥ ![(1 : ℝ), 0]) 0 ∧
            x₂ t 0 = ((jordanBlockHalf ^ t) *ᵥ ![(1 : ℝ), 0]) 1) ∧
      Tendsto (fun t : ℕ ↦ (((t + 1 : ℝ) * (1 / 2 : ℝ) ^ t)⁻¹) • x₂ t) atTop (𝓝 ![1 / 2]) ∧
      Tendsto (fun t : ℕ ↦ x₂ (t + 1) 0 / x₂ t 0) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ᶠ t in atTop, 0 < x₂ t 0 * (1 / 2 : ℝ)) ∧
      ∀ L : Fin 1 → ℝ, ¬ Tendsto (fun t : ℕ ↦ (((1 / 2 : ℝ) ^ t)⁻¹) • x₂ t) atTop (𝓝 L) := by
  intro Θ₁₁ Θ₂₂ Θ₂₁ x₁ x₂
  have hx₁ : ∀ t, x₁ (t + 1) = Θ₁₁ *ᵥ x₁ t := fun t ↦ by
    ext i; fin_cases i; simp [x₁, Θ₁₁, mulVec, dotProduct, pow_succ']; ring
  have hx₂ : ∀ t, x₂ (t + 1) = Θ₂₂ *ᵥ x₂ t + Θ₂₁ *ᵥ x₁ t := fun t ↦ by
    ext i; fin_cases i; cases t with
    | zero => norm_num [x₁, x₂, Θ₂₂, Θ₂₁, mulVec, dotProduct]
    | succ k => simp [x₁, x₂, Θ₂₂, Θ₂₁]; ring
  have hirr : Θ₁₁.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess (fun i j ↦ by
      fin_cases i; fin_cases j; norm_num [Θ₁₁])).mpr fun i j ↦ by
      fin_cases i; fin_cases j; exact ⟨1, le_rfl, by norm_num [Θ₁₁]⟩
  have hper : matrixPeriod Θ₁₁ = 1 := matrixPeriod_eq_one_of_pos_diag hirr ⟨0, by norm_num [Θ₁₁]⟩
  have hpos : ∀ i : Fin 1, 0 < (![(1 : ℝ)] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hAu : Θ₁₁ *ᵥ ![1] = (1 / 2 : ℝ) • ![1] := by
    ext i; fin_cases i; norm_num [Θ₁₁, mulVec, dotProduct]
  have hvA : ![1] ᵥ* Θ₁₁ = (1 / 2 : ℝ) • ![1] := by
    ext i; fin_cases i; norm_num [Θ₁₁, vecMul, dotProduct]
  have hres := tendsto_twoBlock_resonant (r := (1 / 2 : ℝ)) (by norm_num)
    hirr hper hpos hpos hAu hvA (by norm_num [dotProduct])
    hirr hper hpos hpos hAu hvA (by norm_num [dotProduct]) Θ₂₁ hx₁ hx₂
  rw [show (1 / 2 : ℝ)⁻¹ • (vecMulVec (![1] : Fin 1 → ℝ) ![1] *ᵥ
      (Θ₂₁ *ᵥ (vecMulVec (![1] : Fin 1 → ℝ) ![1] *ᵥ x₁ 0))) = ![(1 / 2 : ℝ)] by
    ext i; fin_cases i; norm_num [Θ₂₁, x₁, mulVec, dotProduct, vecMulVec_apply]] at hres
  have hpoly : Tendsto (fun t : ℕ ↦ (polyExpScale 1 (1 / 2 : ℝ) t)⁻¹ • x₂ t) atTop
      (𝓝 ![(1 / 2 : ℝ)]) := by simpa [polyExpScale_def, pow_one] using hres
  have hsign : ∀ᶠ t in atTop, 0 < x₂ t 0 * (1 / 2 : ℝ) := by
    simpa using eventually_same_sign_of_tendsto_polyExpScale (d := 1) (r := 1 / 2)
      (by norm_num) hpoly (i := 0) (by norm_num)
  refine ⟨hx₁, by ext i; fin_cases i; norm_num [x₂], hx₂,
    fun t ↦ by rw [jordanBlockHalf_pow_mulVec t]; simp [x₁, x₂], hres,
    tendsto_ratio_of_tendsto_polyExpScale (d := 1) (r := 1 / 2) (by norm_num) hpoly (by norm_num),
    hsign, fun L hL ↦ ?_⟩
  refine not_tendsto_nhds_of_tendsto_atTop ?_ (L 0) ((tendsto_pi_nhds.mp hL) 0)
  refine (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  cases t with
  | zero => omega
  | succ k =>
    simp only [x₂, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [pow_succ']; field_simp [(by positivity : (1 / 2 : ℝ) ^ k ≠ 0)]; ring

/-- Concrete `Fin 2` subcritical affine recurrence witness using `finTwoSubstochastic`:
every solution to `x (t + 1) = finTwoSubstochastic *ᵥ x t + ![1, 2]` converges to
`![16 / 3, 20 / 3]`. -/
theorem finTwoSubstochastic_affine_limit {x : ℕ → Fin 2 → ℝ}
    (hrec : ∀ t, x (t + 1) = finTwoSubstochastic *ᵥ x t + ![(1 : ℝ), 2]) :
    Tendsto x atTop (𝓝 ![(16 / 3 : ℝ), 20 / 3]) := by
  have hlim := tendsto_affine_recurrence_of_perronRoot_lt_one
    finTwoSubstochastic_properties.2.2.2.2.2.2.1 hrec tendsto_const_nhds
  rw [finTwoSubstochastic_properties.2.2.2.2.2.2.2.2.1] at hlim
  rwa [show Matrix.of ![![(8 / 3 : ℝ), 4 / 3], ![4 / 3, 8 / 3]] *ᵥ ![(1 : ℝ), 2] =
    ![(16 / 3 : ℝ), 20 / 3] by ext i; fin_cases i <;> norm_num [mulVec, dotProduct,
      Fin.sum_univ_two]] at hlim

end Matrix
