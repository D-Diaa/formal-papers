module

public import PaperLib.Analysis.Subadditive.ErodedCubeFekete

/-!
# Monotone Cube Superadditivity, Fekete Convergence, and Annular Vanishing

Nonnegative extensive functionals on macroscopic cubes $[-n, n]^d$ (such as relative entropy in
continuum statistical mechanics) are monotone in $n$ and superadditive under disjoint sub-cube
packing: $\lfloor n / m \rfloor^d \, s(m) \le s(n)$ for all $0 < m \le n$, taking values in
$[0, \infty]$ (`ℝ≥0∞`). Building on `Subadditive.cubeVol` from
`PaperLib.Analysis.Subadditive.ErodedCubeFekete`, this module develops:

1. `Subadditive.IsMonotoneCubeSuperadditive` (`ℝ≥0∞`) and
   `Subadditive.IsMonotoneCubeSuperadditiveReal` (`ℝ`), with `_def`/`_iff` APIs, cone and
   maximum closure, `ENNReal.ofReal`/`ENNReal.toReal` bridges, and embedding into zero-corridor
   `Subadditive.IsErodedCubeSuperadditiveWith`.
2. Packing-density and cube-volume ratio limits (`Subadditive.tendsto_natDiv_pow_div_cubeVol`,
   `Subadditive.tendsto_cubeVol_add_div_cubeVol`) and general shift-invariance / annular-vanishing
   theorems in `ℝ`, `ℝ≥0∞`, and `EReal`.
3. Unified `ℝ≥0∞` monotone cube Fekete convergence to $\sup_{m \ge 1} s(m) / (2m)^d$ (both finite
   and infinite limits), `EReal` and finite-limit `ℝ` forms, automatic finiteness $s(n) \ne \infty$
   for all $n \in \mathbb{N}$ (including $n = 0$), and annular vanishing.
4. Non-vacuity and separation witnesses (finite limit $1$, infinite limit $\infty$, scaling failure,
   and monotonicity sharpness at $n = 0$).

## Main declarations

* `Subadditive.IsMonotoneCubeSuperadditive`, `Subadditive.IsMonotoneCubeSuperadditiveReal`:
  monotone cube-packing superadditivity predicates in `ℝ≥0∞` and `ℝ`.
* `Subadditive.isMonotoneCubeSuperadditive_ofReal_iff`,
  `Subadditive.IsMonotoneCubeSuperadditiveReal.isErodedCubeSuperadditiveWith`:
  exact bridges between `ℝ`, `ℝ≥0∞`, and zero-corridor `IsErodedCubeSuperadditiveWith`.
* `Subadditive.tendsto_natDiv_pow_div_cubeVol`, `Subadditive.tendsto_cubeVol_add_div_cubeVol`:
  packing density and shifted volume-ratio limits.
* `Subadditive.tendsto_shift_add_div_cubeVol`, `Subadditive.tendsto_shift_sub_div_cubeVol`,
  `Subadditive.tendsto_shift_add_sub_div_cubeVol`, `Subadditive.tendsto_sub_shift_sub_div_cubeVol`,
  `Subadditive.tendsto_shift_add_sub_shift_sub_div_cubeVol`,
  `Subadditive.ennreal_tendsto_shift_add_div_cubeVol`,
  `Subadditive.ennreal_tendsto_shift_sub_div_cubeVol`,
  `Subadditive.ennreal_tendsto_shift_add_sub_div_cubeVol`,
  `Subadditive.ennreal_tendsto_sub_shift_sub_div_cubeVol`,
  `Subadditive.ereal_tendsto_shift_add_div_cubeVol`,
  `Subadditive.ereal_tendsto_shift_sub_div_cubeVol`:
  general shift-invariance and annular-vanishing theorems.
* `Subadditive.IsMonotoneCubeSuperadditive.tendsto_div_cubeVol_iSup`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_toEReal_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditive.ne_top_of_iSup_ne_top`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_toReal_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_annulus_add_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_add_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_sub_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_add_sub_div_cubeVol`,
  `Subadditive.IsMonotoneCubeSuperadditiveReal.tendsto_div_cubeVol_of_le_mul`:
  monotone cube Fekete convergence, finiteness propagation, and annular vanishing.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Subadditive

/-! ### 1. Monotone cube-superadditivity predicates, closure, and bridges -/

section Predicates

/-- Monotone cube-packing superadditivity of $s : \mathbb{N} \to [0, \infty]$ in dimension
$d \ge 1$: $s$ is monotone and satisfies $\lfloor n / m \rfloor^d \, s(m) \le s(n)$ for all
integers $0 < m \le n$. -/
def IsMonotoneCubeSuperadditive (d : ℕ) (s : ℕ → ℝ≥0∞) : Prop :=
  1 ≤ d ∧ Monotone s ∧ ∀ m n : ℕ, 0 < m → m ≤ n → ((n / m : ℕ) : ℝ≥0∞) ^ d * s m ≤ s n

/-- Definitional equality expanding `Subadditive.IsMonotoneCubeSuperadditive d s`. -/
theorem isMonotoneCubeSuperadditive_def (d : ℕ) (s : ℕ → ℝ≥0∞) :
    IsMonotoneCubeSuperadditive d s =
      (1 ≤ d ∧ Monotone s ∧ ∀ m n : ℕ, 0 < m → m ≤ n →
        ((n / m : ℕ) : ℝ≥0∞) ^ d * s m ≤ s n) := rfl

/-- Unfolding equivalence for `Subadditive.IsMonotoneCubeSuperadditive d s`. -/
@[simp, grind =] theorem isMonotoneCubeSuperadditive_iff {d : ℕ} {s : ℕ → ℝ≥0∞} :
    IsMonotoneCubeSuperadditive d s ↔
      1 ≤ d ∧ Monotone s ∧ ∀ m n : ℕ, 0 < m → m ≤ n →
        ((n / m : ℕ) : ℝ≥0∞) ^ d * s m ≤ s n := Iff.rfl

/-- Dimension lower bound from `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.one_le_dim {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) : 1 ≤ d := hs.1

/-- Monotonicity from `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.monotone {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) : Monotone s := hs.2.1

/-- Packing superadditivity inequality from `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.mul_le {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((n / m : ℕ) : ℝ≥0∞) ^ d * s m ≤ s n := hs.2.2 m n hm hmn

/-- The zero sequence is monotone cube-superadditive for every $d \ge 1$. -/
theorem isMonotoneCubeSuperadditive_zero {d : ℕ} (hd : 1 ≤ d) :
    IsMonotoneCubeSuperadditive d (fun _ ↦ 0) :=
  ⟨hd, monotone_const, fun _ _ _ _ ↦ by simp⟩

/-- Pointwise sum preserves `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.add {d : ℕ} {s t : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (ht : IsMonotoneCubeSuperadditive d t) :
    IsMonotoneCubeSuperadditive d (fun n ↦ s n + t n) :=
  ⟨hs.one_le_dim, hs.monotone.add ht.monotone, fun _ _ hm hmn ↦ by
    rw [mul_add]; exact add_le_add (hs.mul_le hm hmn) (ht.mul_le hm hmn)⟩

/-- Scalar multiplication by any $c \in [0, \infty]$ preserves
`Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.const_mul {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (c : ℝ≥0∞) :
    IsMonotoneCubeSuperadditive d (fun n ↦ c * s n) :=
  ⟨hs.one_le_dim, fun _ _ hab ↦ mul_le_mul_right (hs.monotone hab) c, fun _ _ hm hmn ↦ by
    rw [mul_left_comm]; exact mul_le_mul_right (hs.mul_le hm hmn) c⟩

/-- Pointwise supremum preserves `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.sup {d : ℕ} {s t : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (ht : IsMonotoneCubeSuperadditive d t) :
    IsMonotoneCubeSuperadditive d (fun n ↦ s n ⊔ t n) := by
  refine ⟨hs.one_le_dim, hs.monotone.sup ht.monotone, fun m n hm hmn ↦ ?_⟩
  dsimp only
  rcases le_total (s m) (t m) with h | h
  · rw [sup_eq_right.mpr h]; exact (ht.mul_le hm hmn).trans le_sup_right
  · rw [sup_eq_left.mpr h]; exact (hs.mul_le hm hmn).trans le_sup_left

/-- Real-valued monotone cube-packing superadditivity of $f : \mathbb{N} \to \mathbb{R}$ in
dimension $d \ge 1$: $f$ is nonnegative, monotone, and satisfies
$\lfloor n / m \rfloor^d \, f(m) \le f(n)$ for all integers $0 < m \le n$. -/
def IsMonotoneCubeSuperadditiveReal (d : ℕ) (f : ℕ → ℝ) : Prop :=
  1 ≤ d ∧ (∀ n : ℕ, 0 ≤ f n) ∧ Monotone f ∧
    ∀ m n : ℕ, 0 < m → m ≤ n → ((n / m : ℕ) : ℝ) ^ d * f m ≤ f n

/-- Definitional equality expanding `Subadditive.IsMonotoneCubeSuperadditiveReal d f`. -/
theorem isMonotoneCubeSuperadditiveReal_def (d : ℕ) (f : ℕ → ℝ) :
    IsMonotoneCubeSuperadditiveReal d f =
      (1 ≤ d ∧ (∀ n : ℕ, 0 ≤ f n) ∧ Monotone f ∧
        ∀ m n : ℕ, 0 < m → m ≤ n → ((n / m : ℕ) : ℝ) ^ d * f m ≤ f n) := rfl

/-- Unfolding equivalence for `Subadditive.IsMonotoneCubeSuperadditiveReal d f`. -/
@[simp, grind =] theorem isMonotoneCubeSuperadditiveReal_iff {d : ℕ} {f : ℕ → ℝ} :
    IsMonotoneCubeSuperadditiveReal d f ↔
      1 ≤ d ∧ (∀ n : ℕ, 0 ≤ f n) ∧ Monotone f ∧
        ∀ m n : ℕ, 0 < m → m ≤ n → ((n / m : ℕ) : ℝ) ^ d * f m ≤ f n := Iff.rfl

/-- Dimension lower bound from `Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.one_le_dim {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) : 1 ≤ d := hf.1

/-- Nonnegativity from `Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.nonneg {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) (n : ℕ) : 0 ≤ f n := hf.2.1 n

/-- Monotonicity from `Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.monotone {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) : Monotone f := hf.2.2.1

/-- Packing superadditivity inequality from `Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.mul_le {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ((n / m : ℕ) : ℝ) ^ d * f m ≤ f n := hf.2.2.2 m n hm hmn

/-- The zero real sequence is monotone cube-superadditive for every $d \ge 1$. -/
theorem isMonotoneCubeSuperadditiveReal_zero {d : ℕ} (hd : 1 ≤ d) :
    IsMonotoneCubeSuperadditiveReal d (fun _ ↦ 0) :=
  ⟨hd, fun _ ↦ le_rfl, monotone_const, fun _ _ _ _ ↦ by simp⟩

/-- Pointwise sum preserves `Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.add {d : ℕ} {f g : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) (hg : IsMonotoneCubeSuperadditiveReal d g) :
    IsMonotoneCubeSuperadditiveReal d (fun n ↦ f n + g n) :=
  ⟨hf.one_le_dim, fun n ↦ add_nonneg (hf.nonneg n) (hg.nonneg n), hf.monotone.add hg.monotone,
    fun _ _ hm hmn ↦ by linarith [hf.mul_le hm hmn, hg.mul_le hm hmn]⟩

/-- Multiplication by a nonnegative real scalar preserves
`Subadditive.IsMonotoneCubeSuperadditiveReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.const_mul {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneCubeSuperadditiveReal d (fun n ↦ c * f n) :=
  ⟨hf.one_le_dim, fun n ↦ mul_nonneg hc (hf.nonneg n),
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hf.monotone hab) hc, fun m n hm hmn ↦ by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hf.mul_le hm hmn) hc⟩

/-- Exact bridge: for nonnegative $f : \mathbb{N} \to \mathbb{R}$, `ENNReal.ofReal ∘ f` is
monotone cube-superadditive in `ℝ≥0∞` iff $f$ is monotone cube-superadditive in $\mathbb{R}$. -/
theorem isMonotoneCubeSuperadditive_ofReal_iff {d : ℕ} {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) :
    IsMonotoneCubeSuperadditive d (fun n ↦ ENNReal.ofReal (f n)) ↔
      IsMonotoneCubeSuperadditiveReal d f := by
  have hpow (k : ℕ) : (k : ℝ≥0∞) ^ d = ENNReal.ofReal ((k : ℝ) ^ d) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  constructor
  · rintro ⟨hd, hmono, hmul⟩
    refine ⟨hd, hf, fun a b hab ↦ (ENNReal.ofReal_le_ofReal_iff (hf b)).mp (hmono hab),
      fun m n hm hmn ↦ ?_⟩
    have h := hmul m n hm hmn
    rw [hpow, ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hf n)).mp h
  · rintro ⟨hd, _, hmono, hmul⟩
    refine ⟨hd, fun _ _ hab ↦ ENNReal.ofReal_le_ofReal (hmono hab), fun m n hm hmn ↦ ?_⟩
    rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hmul m n hm hmn)

/-- Lifting `Subadditive.IsMonotoneCubeSuperadditiveReal` to `ℝ≥0∞` via `ENNReal.ofReal`. -/
theorem IsMonotoneCubeSuperadditiveReal.isMonotoneCubeSuperadditive_ofReal {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) :
    IsMonotoneCubeSuperadditive d (fun n ↦ ENNReal.ofReal (f n)) :=
  (isMonotoneCubeSuperadditive_ofReal_iff hf.nonneg).mpr hf

/-- Projecting an everywhere-finite `Subadditive.IsMonotoneCubeSuperadditive` sequence to
$\mathbb{R}$ via `ENNReal.toReal`. -/
theorem IsMonotoneCubeSuperadditive.isMonotoneCubeSuperadditiveReal_toReal {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (hfin : ∀ n : ℕ, s n ≠ ⊤) :
    IsMonotoneCubeSuperadditiveReal d (fun n ↦ (s n).toReal) :=
  (isMonotoneCubeSuperadditive_ofReal_iff fun _ ↦ ENNReal.toReal_nonneg).mp
    (by simpa only [ENNReal.ofReal_toReal (hfin _)] using hs)

/-- Embedding into zero-corridor eroded-cube superadditivity ($R_0 = 0$, $C_1 = C_2 = 0$). -/
theorem IsMonotoneCubeSuperadditiveReal.isErodedCubeSuperadditiveWith {d : ℕ} {f : ℕ → ℝ}
    (hf : IsMonotoneCubeSuperadditiveReal d f) :
    IsErodedCubeSuperadditiveWith d 0 0 0 f :=
  ⟨hf.one_le_dim, fun _ _ hm hn ↦ by simpa using hf.mul_le hm hn.le⟩

end Predicates

/-! ### 2. Cube-packing ratio limits and shift invariance in `ℝ`, `ℝ≥0∞`, and `EReal` -/

section ShiftInvariance

/-- For $n > 0$, `ENNReal.ofReal (cubeVol d n)` is strictly positive. -/
theorem ofReal_cubeVol_pos {d n : ℕ} (hn : 0 < n) : 0 < ENNReal.ofReal (cubeVol d n) :=
  ENNReal.ofReal_pos.mpr (cubeVol_pos hn)

/-- For $n > 0$, `ENNReal.ofReal (cubeVol d n)` is nonzero. -/
theorem ofReal_cubeVol_ne_zero {d n : ℕ} (hn : 0 < n) : ENNReal.ofReal (cubeVol d n) ≠ 0 :=
  (ofReal_cubeVol_pos hn).ne'

/-- Multiplicativity of `ENNReal.ofReal (cubeVol d _)`. -/
theorem ofReal_cubeVol_mul (d k m : ℕ) :
    ENNReal.ofReal (cubeVol d (k * m)) = (k : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVol d m) := by
  rw [cubeVol_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- For every fixed scale $m > 0$ and dimension $d \in \mathbb{N}$,
$\lfloor n / m \rfloor^d / (2n)^d \to 1 / (2m)^d$ as $n \to \infty$. -/
theorem tendsto_natDiv_pow_div_cubeVol {d m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) ^ d / cubeVol d n) atTop (𝓝 (1 / cubeVol d m)) := by
  have h_low : Tendsto (fun n : ℕ ↦ 1 / (2 * (m : ℝ)) - 1 / (2 * (n : ℝ))) atTop
      (𝓝 (1 / (2 * (m : ℝ)))) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_pred_div_cubeVol_zero le_rfl)
  have h_lin : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / (2 * (n : ℝ))) atTop
      (𝓝 (1 / (2 * (m : ℝ)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_lt : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
        exact_mod_cast (show n < (n / m + 1) * m by
          rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m) m]
          linarith [Nat.div_add_mod n m, Nat.mod_lt n hm])
      have h_diff : 1 / (2 * (m : ℝ)) - 1 / (2 * (n : ℝ)) =
          ((n : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * (n : ℝ)) := by field_simp
      rw [h_diff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_mul : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
      linarith
  simpa only [div_pow, one_pow, ← cubeVol_apply] using h_lin.pow d

/-- For all $d, R_0 \in \mathbb{N}$, $(2(n + R_0))^d / (2n)^d \to 1$ as $n \to \infty$. -/
theorem tendsto_cubeVol_add_div_cubeVol (d R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ cubeVol d (n + R₀) / cubeVol d n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (R₀ : ℝ) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (R₀ : ℝ)
  have h_pow : Tendsto (fun n : ℕ ↦ (1 + (R₀ : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (R₀ : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    simpa using h1.pow d
  refine h_pow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [cubeVol_apply, cubeVol_apply, ← div_pow, Nat.cast_add]
  congr 1; field_simp [hn_pos.ne']

private lemma tendsto_ofReal_cubeVol_comp {d : ℕ} {g : ℕ → ℕ}
    (hg : Tendsto (fun n : ℕ ↦ cubeVol d (g n) / cubeVol d n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d (g n)) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d (g n) / cubeVol d n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hg
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ENNReal.ofReal_div_of_pos (cubeVol_pos hn)

/-- In `ℝ≥0∞`, $\mathrm{ofReal}((2(n + R_0))^d) / \mathrm{ofReal}((2n)^d) \to 1$. -/
theorem tendsto_ofReal_cubeVol_add_div_cubeVol (d R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d (n + R₀)) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1) :=
  tendsto_ofReal_cubeVol_comp (tendsto_cubeVol_add_div_cubeVol d R₀)

/-- In `ℝ≥0∞`, $\mathrm{ofReal}((2(n - R_0))^d) / \mathrm{ofReal}((2n)^d) \to 1$. -/
theorem tendsto_ofReal_cubeVol_sub_div_cubeVol (d R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d (n - R₀)) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1) :=
  tendsto_ofReal_cubeVol_comp (tendsto_cubeVol_sub_div_cubeVol d R₀)

private lemma tendsto_sub_nat_atTop (R₀ : ℕ) : Tendsto (fun n : ℕ ↦ n - R₀) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + R₀, fun _ ha ↦ Nat.le_sub_of_add_le ha⟩

private lemma tendsto_comp_div_cubeVol_real {d : ℕ} {g : ℕ → ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hg : Tendsto g atTop atTop)
    (hr : Tendsto (fun n : ℕ ↦ cubeVol d (g n) / cubeVol d n) atTop (𝓝 1))
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (g n) / cubeVol d n) atTop (𝓝 p) := by
  have hmul : Tendsto (fun n : ℕ ↦ (u (g n) / cubeVol d (g n)) * (cubeVol d (g n) / cubeVol d n))
      atTop (𝓝 p) := by
    simpa only [Function.comp_def, mul_one] using (hu.comp hg).mul hr
  refine hmul.congr' ?_
  filter_upwards [hg.eventually_ge_atTop 1] with n hn
  have hpos : cubeVol d (g n) ≠ 0 := (cubeVol_pos hn).ne'
  field_simp [hpos]

/-- Real forward shift invariance: $u(n) / (2n)^d \to p \implies u(n + R_0) / (2n)^d \to p$. -/
theorem tendsto_shift_add_div_cubeVol {d R₀ : ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (n + R₀) / cubeVol d n) atTop (𝓝 p) :=
  tendsto_comp_div_cubeVol_real (tendsto_add_atTop_nat R₀) (tendsto_cubeVol_add_div_cubeVol d R₀) hu

/-- Real backward shift invariance: $u(n) / (2n)^d \to p \implies u(n - R_0) / (2n)^d \to p$. -/
theorem tendsto_shift_sub_div_cubeVol {d R₀ : ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (n - R₀) / cubeVol d n) atTop (𝓝 p) :=
  tendsto_comp_div_cubeVol_real (tendsto_sub_nat_atTop R₀) (tendsto_cubeVol_sub_div_cubeVol d R₀) hu

/-- Real forward annular vanishing: $u(n) / (2n)^d \to p \implies (u(n + R_0) - u(n)) / (2n)^d \to
0$. -/
theorem tendsto_shift_add_sub_div_cubeVol {d R₀ : ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ (u (n + R₀) - u n) / cubeVol d n) atTop (𝓝 0) := by
  have h := (tendsto_shift_add_div_cubeVol (R₀ := R₀) hu).sub hu
  rw [sub_self] at h
  exact h.congr fun _ ↦ (sub_div _ _ _).symm

/-- Real backward annular vanishing: $u(n) / (2n)^d \to p \implies (u(n) - u(n - R_0)) / (2n)^d
\to 0$. -/
theorem tendsto_sub_shift_sub_div_cubeVol {d R₀ : ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ (u n - u (n - R₀)) / cubeVol d n) atTop (𝓝 0) := by
  have h := hu.sub (tendsto_shift_sub_div_cubeVol (R₀ := R₀) hu)
  rw [sub_self] at h
  exact h.congr fun _ ↦ (sub_div _ _ _).symm

/-- Real symmetric annular vanishing: $u(n) / (2n)^d \to p \implies
(u(n + R_0) - u(n - R_0)) / (2n)^d \to 0$. -/
theorem tendsto_shift_add_sub_shift_sub_div_cubeVol {d R₀ : ℕ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ (u (n + R₀) - u (n - R₀)) / cubeVol d n) atTop (𝓝 0) := by
  have h := (tendsto_shift_add_div_cubeVol (R₀ := R₀) hu).sub
    (tendsto_shift_sub_div_cubeVol (R₀ := R₀) hu)
  rw [sub_self] at h
  exact h.congr fun _ ↦ (sub_div _ _ _).symm

private lemma tendsto_comp_div_cubeVol_ennreal {d : ℕ} {g : ℕ → ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hg : Tendsto g atTop atTop)
    (hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d (g n)) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1))
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ s (g n) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L) := by
  have hmul : Tendsto (fun n : ℕ ↦
      (s (g n) / ENNReal.ofReal (cubeVol d (g n))) *
        (ENNReal.ofReal (cubeVol d (g n)) / ENNReal.ofReal (cubeVol d n))) atTop (𝓝 L) := by
    simpa only [Function.comp_def, mul_one] using
      ENNReal.Tendsto.mul (hs.comp hg) (Or.inr ENNReal.one_ne_top) hr (Or.inl one_ne_zero)
  refine hmul.congr' ?_
  filter_upwards [hg.eventually_ge_atTop 1] with n hn
  have hpos : ENNReal.ofReal (cubeVol d (g n)) ≠ 0 := ofReal_cubeVol_ne_zero hn
  simp only [div_eq_mul_inv]
  rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (cubeVol d (g n)))⁻¹,
    ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]

/-- Forward shift invariance in `ℝ≥0∞` (allowing $L = \infty$). -/
theorem ennreal_tendsto_shift_add_div_cubeVol {d R₀ : ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ s (n + R₀) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L) :=
  tendsto_comp_div_cubeVol_ennreal (tendsto_add_atTop_nat R₀)
    (tendsto_ofReal_cubeVol_add_div_cubeVol d R₀) hs

/-- Backward shift invariance in `ℝ≥0∞` (allowing $L = \infty$). -/
theorem ennreal_tendsto_shift_sub_div_cubeVol {d R₀ : ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ s (n - R₀) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L) :=
  tendsto_comp_div_cubeVol_ennreal (tendsto_sub_nat_atTop R₀)
    (tendsto_ofReal_cubeVol_sub_div_cubeVol d R₀) hs

private lemma ennreal_tendsto_sub_div_cubeVol {d : ℕ} {a b : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto (fun n : ℕ ↦ a n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L))
    (hb : Tendsto (fun n : ℕ ↦ b n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L))
    (hL : L ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (a n - b n) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ ↦
      a n / ENNReal.ofReal (cubeVol d n) - b n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub ha hb (Or.inl hL)
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [div_eq_mul_inv]
  exact (ENNReal.sub_mul fun _ _ ↦ ENNReal.inv_ne_top.mpr (ofReal_cubeVol_ne_zero hn)).symm

/-- Forward annular vanishing in `ℝ≥0∞` when $L \ne \infty$. -/
theorem ennreal_tendsto_shift_add_sub_div_cubeVol {d R₀ : ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L))
    (hL : L ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (s (n + R₀) - s n) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) :=
  ennreal_tendsto_sub_div_cubeVol (ennreal_tendsto_shift_add_div_cubeVol (R₀ := R₀) hs) hs hL

/-- Backward annular vanishing in `ℝ≥0∞` when $L \ne \infty$. -/
theorem ennreal_tendsto_sub_shift_sub_div_cubeVol {d R₀ : ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L))
    (hL : L ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (s n - s (n - R₀)) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) :=
  ennreal_tendsto_sub_div_cubeVol hs (ennreal_tendsto_shift_sub_div_cubeVol (R₀ := R₀) hs) hL

/-- Symmetric annular vanishing in `ℝ≥0∞` when $L \ne \infty$. -/
theorem ennreal_tendsto_shift_add_sub_shift_sub_div_cubeVol {d R₀ : ℕ} {s : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hs : Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 L))
    (hL : L ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (s (n + R₀) - s (n - R₀)) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 0) :=
  ennreal_tendsto_sub_div_cubeVol (ennreal_tendsto_shift_add_div_cubeVol (R₀ := R₀) hs)
    (ennreal_tendsto_shift_sub_div_cubeVol (R₀ := R₀) hs) hL

private lemma ereal_div_mul_ratio_eq {x : EReal} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x / (a : EReal)) * ((a / b : ℝ) : EReal) = x / (b : EReal) := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a),
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top b),
      EReal.bot_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a),
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top b),
      EReal.top_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | coe r =>
    rw [← EReal.coe_div, ← EReal.coe_mul, ← EReal.coe_div]
    congr 1; field_simp [ha.ne']

private lemma tendsto_comp_div_cubeVol_ereal {d : ℕ} {g : ℕ → ℕ} {u : ℕ → EReal} {p : EReal}
    (hg : Tendsto g atTop atTop)
    (hr : Tendsto (fun n : ℕ ↦ cubeVol d (g n) / cubeVol d n) atTop (𝓝 1))
    (hu : Tendsto (fun n : ℕ ↦ u n / (cubeVol d n : EReal)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (g n) / (cubeVol d n : EReal)) atTop (𝓝 p) := by
  have hrat : Tendsto (fun n : ℕ ↦ ((cubeVol d (g n) / cubeVol d n : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
    simpa only [Function.comp_def, EReal.coe_one] using
      (continuous_coe_real_ereal.tendsto 1).comp hr
  have hmul : Tendsto (fun n : ℕ ↦
      (u (g n) / (cubeVol d (g n) : EReal)) * ((cubeVol d (g n) / cubeVol d n : ℝ) : EReal))
      atTop (𝓝 p) := by
    simpa only [Function.comp_def, mul_one] using EReal.Tendsto.mul (hu.comp hg) hrat
      (Or.inr (EReal.coe_ne_bot 1)) (Or.inr (EReal.coe_ne_top 1))
      (Or.inr one_ne_zero) (Or.inr one_ne_zero)
  refine hmul.congr' ?_
  filter_upwards [hg.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hgn hn
  exact ereal_div_mul_ratio_eq (cubeVol_pos hgn) (cubeVol_pos hn)

/-- Extended real forward shift invariance (allowing $p = \pm \infty$). -/
theorem ereal_tendsto_shift_add_div_cubeVol {d R₀ : ℕ} {u : ℕ → EReal} {p : EReal}
    (hu : Tendsto (fun n : ℕ ↦ u n / (cubeVol d n : EReal)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (n + R₀) / (cubeVol d n : EReal)) atTop (𝓝 p) :=
  tendsto_comp_div_cubeVol_ereal (tendsto_add_atTop_nat R₀)
    (tendsto_cubeVol_add_div_cubeVol d R₀) hu

/-- Extended real backward shift invariance (allowing $p = \pm \infty$). -/
theorem ereal_tendsto_shift_sub_div_cubeVol {d R₀ : ℕ} {u : ℕ → EReal} {p : EReal}
    (hu : Tendsto (fun n : ℕ ↦ u n / (cubeVol d n : EReal)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ u (n - R₀) / (cubeVol d n : EReal)) atTop (𝓝 p) :=
  tendsto_comp_div_cubeVol_ereal (tendsto_sub_nat_atTop R₀)
    (tendsto_cubeVol_sub_div_cubeVol d R₀) hu

end ShiftInvariance

/-! ### 3. Monotone cube Fekete convergence and annular vanishing -/

section MonotoneFekete

/-- Equivalence between indexing positive scales by $m + 1$ ($m \in \mathbb{N}$) and bounded
supremum over $m > 0$. -/
theorem iSup_succ_div_cubeVol_eq_biSup (d : ℕ) (s : ℕ → ℝ≥0∞) :
    (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) =
      ⨆ (m : ℕ) (_ : 0 < m), s m / ENNReal.ofReal (cubeVol d m) := by
  refine le_antisymm (iSup_le fun m ↦ le_iSup₂_of_le (m + 1) (Nat.succ_pos m) le_rfl)
    (iSup₂_le fun m hm ↦ ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact le_iSup (fun j : ℕ ↦ s (j + 1) / ENNReal.ofReal (cubeVol d (j + 1))) k

/-- Fixed-scale lower bound in `ℝ≥0∞`: for every $m > 0$,
$s(m) / \mathrm{ofReal}((2m)^d) \le \liminf_{n \to \infty} s(n) / \mathrm{ofReal}((2n)^d)$. -/
theorem IsMonotoneCubeSuperadditive.le_liminf_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) {m : ℕ} (hm : 0 < m) :
    s m / ENNReal.ofReal (cubeVol d m) ≤
      Filter.liminf (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop := by
  have hrat_real : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) ^ d * cubeVol d m / cubeVol d n)
      atTop (𝓝 1) := by
    have h := (tendsto_natDiv_pow_div_cubeVol (d := d) hm).mul_const (cubeVol d m)
    rw [one_div_mul_cancel (cubeVol_pos hm).ne'] at h
    exact h.congr fun _ ↦ by ring
  have hrat : Tendsto (fun n : ℕ ↦
      ((n / m : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVol d m) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n / m : ℕ) : ℝ) ^ d * cubeVol d m / cubeVol d n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hrat_real
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ENNReal.ofReal_div_of_pos (cubeVol_pos hn), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hlim : Tendsto (fun n : ℕ ↦
      (((n / m : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVol d m) / ENNReal.ofReal (cubeVol d n)) *
        (s m / ENNReal.ofReal (cubeVol d m)))
      atTop (𝓝 (s m / ENNReal.ofReal (cubeVol d m))) := by
    simpa only [one_mul] using
      ENNReal.Tendsto.mul_const hrat (b := s m / ENNReal.ofReal (cubeVol d m))
        (Or.inl one_ne_zero)
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hVm : ENNReal.ofReal (cubeVol d m) ≠ 0 := ofReal_cubeVol_ne_zero hm
  have heq :
      (((n / m : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVol d m) / ENNReal.ofReal (cubeVol d n)) *
        (s m / ENNReal.ofReal (cubeVol d m)) =
      (((n / m : ℕ) : ℝ≥0∞) ^ d * s m) / ENNReal.ofReal (cubeVol d n) := by
    simp only [div_eq_mul_inv]
    calc (((n / m : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVol d m) *
            (ENNReal.ofReal (cubeVol d n))⁻¹) * (s m * (ENNReal.ofReal (cubeVol d m))⁻¹)
        = ((n / m : ℕ) : ℝ≥0∞) ^ d * s m * (ENNReal.ofReal (cubeVol d n))⁻¹ *
            (ENNReal.ofReal (cubeVol d m) * (ENNReal.ofReal (cubeVol d m))⁻¹) := by ring
      _ = ((n / m : ℕ) : ℝ≥0∞) ^ d * s m * (ENNReal.ofReal (cubeVol d n))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hVm ENNReal.ofReal_ne_top, mul_one]
  rw [heq]
  exact ENNReal.div_le_div_right (hs.mul_le hm hn) (ENNReal.ofReal (cubeVol d n))

/-- Monotone cube Fekete theorem in `ℝ≥0∞`: $s(n) / \mathrm{ofReal}((2n)^d)$ converges as
$n \to \infty$ to $\sup_{m \in \mathbb{N}} s(m + 1) / \mathrm{ofReal}((2(m + 1))^d)$, handling
both finite limits ($< \infty$) and the infinite limit ($\infty$). -/
theorem IsMonotoneCubeSuperadditive.tendsto_div_cubeVol_iSup {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) :
    Tendsto (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1)))) := by
  set L : ℝ≥0∞ := ⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))
  have hle_liminf : L ≤ Filter.liminf (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop :=
    iSup_le fun m ↦ hs.le_liminf_div_cubeVol (Nat.succ_pos m)
  have hlimsup_le : Filter.limsup (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop ≤ L := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    exact le_iSup (fun k : ℕ ↦ s (k + 1) / ENNReal.ofReal (cubeVol d (k + 1))) m
  have hli_le : Filter.liminf (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ s n / ENNReal.ofReal (cubeVol d n)) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hli_le.trans hlimsup_le) hle_liminf)
    (le_antisymm hlimsup_le (hle_liminf.trans hli_le))

/-- `EReal` form of the monotone cube Fekete theorem via `ENNReal.toEReal`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_toEReal_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) :
    Tendsto (fun n : ℕ ↦ (s n).toEReal / (cubeVol d n : EReal)) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))).toEReal) := by
  have h : Tendsto (fun n : ℕ ↦ (s n / ENNReal.ofReal (cubeVol d n)).toEReal) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))).toEReal) := by
    simpa only [Function.comp_def] using
      (continuous_coe_ennreal_ereal.tendsto _).comp hs.tendsto_div_cubeVol_iSup
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < cubeVol d n := cubeVol_pos hn
  cases hsn : s n with
  | top =>
    rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top,
      show (⊤ : ℝ≥0∞).toEReal = ⊤ from rfl,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hpos) (EReal.coe_ne_top _)]
  | coe r =>
    set v : ℝ≥0 := ⟨cubeVol d n, hpos.le⟩
    have hv_ne : v ≠ 0 := fun hv ↦ hpos.ne' (congrArg NNReal.toReal hv)
    have hV : ENNReal.ofReal (cubeVol d n) = (v : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hpos.le
    rw [hV, ← ENNReal.coe_div hv_ne]
    exact (EReal.coe_div (r : ℝ) (v : ℝ)).symm

/-- Finiteness propagation: if the limit supremum is finite ($L \ne \infty$), then $s(n) \ne \infty$
for every $n \in \mathbb{N}$ (including $n = 0$, by monotonicity). -/
theorem IsMonotoneCubeSuperadditive.ne_top_of_iSup_ne_top {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (n : ℕ) :
    s n ≠ ⊤ := by
  have hpos_fin : ∀ k : ℕ, s (k + 1) ≠ ⊤ := fun k hk ↦ by
    have hle := le_iSup (fun m : ℕ ↦ s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) k
    rw [hk, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hle
    exact hL (top_le_iff.mp hle)
  cases n with
  | zero => exact ne_top_of_le_ne_top (hpos_fin 0) (hs.monotone (Nat.zero_le 1))
  | succ k => exact hpos_fin k

/-- Finite-limit $\mathbb{R}$ form of the monotone cube Fekete theorem. -/
theorem IsMonotoneCubeSuperadditive.tendsto_toReal_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (s n).toReal / cubeVol d n) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))).toReal) := by
  have h : Tendsto (fun n : ℕ ↦ (s n / ENNReal.ofReal (cubeVol d n)).toReal) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))).toReal) :=
    (ENNReal.tendsto_toReal hL).comp hs.tendsto_div_cubeVol_iSup
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (cubeVol_nonneg d n)]

/-- Under $L \ne \infty$, truncated subtraction in `ℝ≥0∞` matches real subtraction along $m \le n$.
-/
theorem IsMonotoneCubeSuperadditive.toReal_sub_of_le {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤)
    {m n : ℕ} (hmn : m ≤ n) :
    (s n - s m).toReal = (s n).toReal - (s m).toReal :=
  ENNReal.toReal_sub_of_le (hs.monotone hmn) (hs.ne_top_of_iSup_ne_top hL n)

/-- Forward shift invariance in `ℝ≥0∞` for `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_shift_add_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ s (n + R₀) / ENNReal.ofReal (cubeVol d n)) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1)))) :=
  ennreal_tendsto_shift_add_div_cubeVol hs.tendsto_div_cubeVol_iSup

/-- Backward shift invariance in `ℝ≥0∞` for `Subadditive.IsMonotoneCubeSuperadditive`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_shift_sub_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ s (n - R₀) / ENNReal.ofReal (cubeVol d n)) atTop
      (𝓝 (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1)))) :=
  ennreal_tendsto_shift_sub_div_cubeVol hs.tendsto_div_cubeVol_iSup

/-- Forward annular vanishing in `ℝ≥0∞` for finite-limit monotone cube-superadditive sequences. -/
theorem IsMonotoneCubeSuperadditive.tendsto_annulus_add_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ (s (n + R₀) - s n) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) :=
  ennreal_tendsto_shift_add_sub_div_cubeVol hs.tendsto_div_cubeVol_iSup hL

/-- Backward annular vanishing in `ℝ≥0∞` for finite-limit monotone cube-superadditive sequences. -/
theorem IsMonotoneCubeSuperadditive.tendsto_annulus_sub_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ (s n - s (n - R₀)) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) :=
  ennreal_tendsto_sub_shift_sub_div_cubeVol hs.tendsto_div_cubeVol_iSup hL

/-- Symmetric annular vanishing in `ℝ≥0∞` for finite-limit monotone cube-superadditive sequences. -/
theorem IsMonotoneCubeSuperadditive.tendsto_annulus_add_sub_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ (s (n + R₀) - s (n - R₀)) / ENNReal.ofReal (cubeVol d n)) atTop (𝓝 0) :=
  ennreal_tendsto_shift_add_sub_shift_sub_div_cubeVol hs.tendsto_div_cubeVol_iSup hL

/-- Forward annular vanishing in $\mathbb{R}$ for finite-limit `ℝ≥0∞` sequences via `toReal`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_add_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ((s (n + R₀)).toReal - (s n).toReal) / cubeVol d n) atTop (𝓝 0) :=
  tendsto_shift_add_sub_div_cubeVol (hs.tendsto_toReal_div_cubeVol hL)

/-- Backward annular vanishing in $\mathbb{R}$ for finite-limit `ℝ≥0∞` sequences via `toReal`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_sub_div_cubeVol {d : ℕ} {s : ℕ → ℝ≥0∞}
    (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ((s n).toReal - (s (n - R₀)).toReal) / cubeVol d n) atTop (𝓝 0) :=
  tendsto_sub_shift_sub_div_cubeVol (hs.tendsto_toReal_div_cubeVol hL)

/-- Symmetric annular vanishing in $\mathbb{R}$ for finite-limit `ℝ≥0∞` sequences via `toReal`. -/
theorem IsMonotoneCubeSuperadditive.tendsto_toReal_annulus_add_sub_div_cubeVol {d : ℕ}
    {s : ℕ → ℝ≥0∞} (hs : IsMonotoneCubeSuperadditive d s)
    (hL : (⨆ m : ℕ, s (m + 1) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤) (R₀ : ℕ) :
    Tendsto (fun n : ℕ ↦ ((s (n + R₀)).toReal - (s (n - R₀)).toReal) / cubeVol d n)
      atTop (𝓝 0) :=
  tendsto_shift_add_sub_shift_sub_div_cubeVol (hs.tendsto_toReal_div_cubeVol hL)

/-- Real-valued monotone cube Fekete theorem under $f(n) \le C (2n)^d$ ($n \ge 1$):
$f(n) / (2n)^d \to \sup_{m \in \mathbb{N}} f(m + 1) / (2(m + 1))^d$. -/
theorem IsMonotoneCubeSuperadditiveReal.tendsto_div_cubeVol_of_le_mul {d : ℕ} {C : ℝ}
    {f : ℕ → ℝ} (hf : IsMonotoneCubeSuperadditiveReal d f)
    (hC : ∀ n : ℕ, 1 ≤ n → f n ≤ C * cubeVol d n) :
    Tendsto (fun n : ℕ ↦ f n / cubeVol d n) atTop
      (𝓝 (⨆ m : ℕ, f (m + 1) / cubeVol d (m + 1))) := by
  have hterm (m : ℕ) : ENNReal.ofReal (f (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1)) =
      ENNReal.ofReal (f (m + 1) / cubeVol d (m + 1)) :=
    (ENNReal.ofReal_div_of_pos (cubeVol_pos (Nat.succ_pos m))).symm
  have hbdd : BddAbove (Set.range (fun m : ℕ ↦ f (m + 1) / cubeVol d (m + 1))) :=
    ⟨C, by rintro _ ⟨m, rfl⟩
           exact (div_le_iff₀ (cubeVol_pos (Nat.succ_pos m))).mpr (hC (m + 1) (Nat.succ_pos m))⟩
  have hL_ne_top :
      (⨆ m : ℕ, ENNReal.ofReal (f (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun m ↦ by
      rw [hterm m]
      exact ENNReal.ofReal_le_ofReal
        ((div_le_iff₀ (cubeVol_pos (Nat.succ_pos m))).mpr (hC (m + 1) (Nat.succ_pos m))))
  have hiSup_eq :
      (⨆ m : ℕ, ENNReal.ofReal (f (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1))).toReal =
        ⨆ m : ℕ, f (m + 1) / cubeVol d (m + 1) := by
    have hsup_nn : 0 ≤ ⨆ m : ℕ, f (m + 1) / cubeVol d (m + 1) :=
      le_ciSup_of_le hbdd 0 (div_nonneg (hf.nonneg 1) (cubeVol_nonneg d 1))
    have h_eq : (⨆ m : ℕ, ENNReal.ofReal (f (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1))) =
        ENNReal.ofReal (⨆ m : ℕ, f (m + 1) / cubeVol d (m + 1)) := by
      refine le_antisymm (iSup_le fun m ↦ ?_) ?_
      · rw [hterm m]
        exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd m)
      rw [ENNReal.ofReal_le_iff_le_toReal hL_ne_top]
      refine ciSup_le fun m ↦ ?_
      have hle := le_iSup (fun k : ℕ ↦
        ENNReal.ofReal (f (k + 1)) / ENNReal.ofReal (cubeVol d (k + 1))) m
      rw [hterm m] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hL_ne_top).mp hle
    rw [h_eq, ENNReal.toReal_ofReal hsup_nn]
  have hlim := hf.isMonotoneCubeSuperadditive_ofReal.tendsto_toReal_div_cubeVol hL_ne_top
  rw [hiSup_eq] at hlim
  exact hlim.congr fun n ↦ by rw [ENNReal.toReal_ofReal (hf.nonneg n)]

end MonotoneFekete

/-! ### 4. Non-vacuity, finite/infinite limit, and separation witnesses -/

section Witnesses

/-- Positive finite-limit witness: $s(n) = \mathrm{ofReal}((2n)^d)$ satisfies
`Subadditive.IsMonotoneCubeSuperadditive d` for every $d \ge 1$. -/
theorem isMonotoneCubeSuperadditive_ofReal_cubeVol {d : ℕ} (hd : 1 ≤ d) :
    IsMonotoneCubeSuperadditive d (fun n ↦ ENNReal.ofReal (cubeVol d n)) := by
  refine ⟨hd, fun _ _ hab ↦ ENNReal.ofReal_le_ofReal ?_, fun m n _ _ ↦ ?_⟩
  · rw [cubeVol_apply, cubeVol_apply]; gcongr
  · rw [← ofReal_cubeVol_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [cubeVol_apply, cubeVol_apply]
    have hdiv : (n / m) * m ≤ n := Nat.div_mul_le_self n m
    gcongr

/-- The supremum density of the cube-volume witness $n \mapsto \mathrm{ofReal}((2n)^d)$ is $1$. -/
theorem iSup_ofReal_cubeVol_div_cubeVol (d : ℕ) :
    (⨆ m : ℕ, ENNReal.ofReal (cubeVol d (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1))) = 1 := by
  have h (m : ℕ) :
      ENNReal.ofReal (cubeVol d (m + 1)) / ENNReal.ofReal (cubeVol d (m + 1)) = 1 :=
    ENNReal.div_self (ofReal_cubeVol_ne_zero (Nat.succ_pos m)) ENNReal.ofReal_ne_top
  simp only [h, ciSup_const]

/-- For every $d \ge 1$, the cube-volume witness has normalized Fekete limit $1$. -/
theorem tendsto_ofReal_cubeVol_div_cubeVol_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cubeVol d n) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 1) := by
  simpa only [iSup_ofReal_cubeVol_div_cubeVol d] using
    (isMonotoneCubeSuperadditive_ofReal_cubeVol hd).tendsto_div_cubeVol_iSup

/-- Positive real-valued witness: $f(n) = (2n)^d$ satisfies
`Subadditive.IsMonotoneCubeSuperadditiveReal d` for every $d \ge 1$. -/
theorem isMonotoneCubeSuperadditiveReal_cubeVol {d : ℕ} (hd : 1 ≤ d) :
    IsMonotoneCubeSuperadditiveReal d (fun n ↦ cubeVol d n) :=
  (isMonotoneCubeSuperadditive_ofReal_iff (cubeVol_nonneg d)).mp
    (isMonotoneCubeSuperadditive_ofReal_cubeVol hd)

/-- Positive infinite-limit witness: $s(0) = 0$, $s(n) = \infty$ ($n \ge 1$) satisfies
`Subadditive.IsMonotoneCubeSuperadditive d` for every $d \ge 1$. -/
theorem isMonotoneCubeSuperadditive_topIndicator {d : ℕ} (hd : 1 ≤ d) :
    IsMonotoneCubeSuperadditive d (fun n : ℕ ↦ if n = 0 then (0 : ℝ≥0∞) else ⊤) :=
  ⟨hd, fun a b hab ↦ by by_cases ha : a = 0 <;> simp [ha, show a ≠ 0 → b ≠ 0 by omega],
    fun _ _ hm hmn ↦ by simp [hm.ne', (hm.trans_le hmn).ne']⟩

/-- The supremum density of the infinite-limit indicator witness equals $\infty$. -/
theorem iSup_topIndicator_div_cubeVol (d : ℕ) :
    (⨆ m : ℕ, (if m + 1 = 0 then (0 : ℝ≥0∞) else ⊤) / ENNReal.ofReal (cubeVol d (m + 1))) =
      ⊤ := by
  have h (m : ℕ) :
      (if m + 1 = 0 then (0 : ℝ≥0∞) else ⊤) / ENNReal.ofReal (cubeVol d (m + 1)) = ⊤ := by
    simp [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  simp only [h, ciSup_const]

/-- For every $d \ge 1$, the infinite-limit indicator witness has normalized Fekete limit $\infty$.
-/
theorem tendsto_topIndicator_div_cubeVol_top {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (if n = 0 then (0 : ℝ≥0∞) else ⊤) / ENNReal.ofReal (cubeVol d n))
      atTop (𝓝 ⊤) := by
  simpa only [iSup_topIndicator_div_cubeVol d] using
    (isMonotoneCubeSuperadditive_topIndicator hd).tendsto_div_cubeVol_iSup

/-- Negative witness (scaling failure): $s(n) = \mathbf{1}_{n \ge 1}$ fails
`Subadditive.IsMonotoneCubeSuperadditive d` for every $d \in \mathbb{N}$. -/
theorem not_isMonotoneCubeSuperadditive_unitIndicator (d : ℕ) :
    ¬ IsMonotoneCubeSuperadditive d (fun n : ℕ ↦ if n = 0 then (0 : ℝ≥0∞) else 1) := by
  rintro ⟨hd, _, hmul⟩
  have h := hmul 1 2 Nat.one_pos (by omega)
  simp only [Nat.div_one, Nat.cast_ofNat, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
    mul_one] at h
  have h2 : (2 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d :=
    (pow_one (2 : ℝ≥0∞)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd)
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (h2.trans h)

/-- Negative real witness (scaling failure): $f(n) = \mathbf{1}_{n \ge 1}$ fails
`Subadditive.IsMonotoneCubeSuperadditiveReal d` for every $d \in \mathbb{N}$. -/
theorem not_isMonotoneCubeSuperadditiveReal_unitIndicator (d : ℕ) :
    ¬ IsMonotoneCubeSuperadditiveReal d (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1) := by
  intro hf
  refine not_isMonotoneCubeSuperadditive_unitIndicator d ?_
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (if n = 0 then (0 : ℝ) else 1)) =
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ≥0∞) else 1) := by
    funext n; split_ifs <;> simp
  exact heq ▸ hf.isMonotoneCubeSuperadditive_ofReal

/-- Monotonicity-sharpness witness in `ℝ≥0∞`: $s(0) = \infty$, $s(n) = \mathrm{ofReal}((2n)^d)$
($n \ge 1$) satisfies the packing inequality for all $0 < m \le n$ with finite limit $1$, yet
fails `Subadditive.IsMonotoneCubeSuperadditive d` at $n = 0$. -/
theorem not_isMonotoneCubeSuperadditive_topZero_cubeVol {d : ℕ} (hd : 1 ≤ d) :
    (∀ m n : ℕ, 0 < m → m ≤ n →
      ((n / m : ℕ) : ℝ≥0∞) ^ d * (if m = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (cubeVol d m)) ≤
        if n = 0 then ⊤ else ENNReal.ofReal (cubeVol d n)) ∧
    ¬ IsMonotoneCubeSuperadditive d
        (fun n : ℕ ↦ if n = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (cubeVol d n)) := by
  refine ⟨fun m n hm hmn ↦ ?_, ?_⟩
  · simp only [hm.ne', (hm.trans_le hmn).ne', ↓reduceIte]
    exact (isMonotoneCubeSuperadditive_ofReal_cubeVol hd).mul_le hm hmn
  · rintro ⟨_, hmono, _⟩
    have h01 := hmono (Nat.zero_le 1)
    simp only [Nat.one_ne_zero, ↓reduceIte] at h01
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h01)

/-- Monotonicity-sharpness witness in $\mathbb{R}$: $f(0) = 2^d + 1$, $f(n) = (2n)^d$ ($n \ge 1$)
satisfies the packing inequality for all $0 < m \le n$, yet fails monotonicity at $n = 0$. -/
theorem not_isMonotoneCubeSuperadditiveReal_spikeZero_cubeVol {d : ℕ} (hd : 1 ≤ d) :
    (∀ m n : ℕ, 0 < m → m ≤ n →
      ((n / m : ℕ) : ℝ) ^ d * (if m = 0 then (2 : ℝ) ^ d + 1 else cubeVol d m) ≤
        if n = 0 then (2 : ℝ) ^ d + 1 else cubeVol d n) ∧
    ¬ IsMonotoneCubeSuperadditiveReal d
        (fun n : ℕ ↦ if n = 0 then (2 : ℝ) ^ d + 1 else cubeVol d n) := by
  refine ⟨fun m n hm hmn ↦ ?_, ?_⟩
  · simp only [hm.ne', (hm.trans_le hmn).ne', ↓reduceIte]
    exact (isMonotoneCubeSuperadditiveReal_cubeVol hd).mul_le hm hmn
  · rintro ⟨_, _, hmono, _⟩
    have h01 := hmono (Nat.zero_le 1)
    simp only [Nat.one_ne_zero, ↓reduceIte, cubeVol_apply, Nat.cast_one, mul_one] at h01
    linarith

/-- Non-vacuity witness for `Subadditive.IsMonotoneCubeSuperadditive d` ($d \ge 1$). -/
theorem exists_isMonotoneCubeSuperadditive {d : ℕ} (hd : 1 ≤ d) :
    ∃ s : ℕ → ℝ≥0∞, IsMonotoneCubeSuperadditive d s ∧ s ≠ 0 :=
  ⟨fun n ↦ ENNReal.ofReal (cubeVol d n), isMonotoneCubeSuperadditive_ofReal_cubeVol hd,
    fun h0 ↦ ofReal_cubeVol_ne_zero (d := d) Nat.one_pos (congrFun h0 1)⟩

/-- Non-tautology witness for `Subadditive.IsMonotoneCubeSuperadditive d`. -/
theorem exists_not_isMonotoneCubeSuperadditive (d : ℕ) :
    ∃ s : ℕ → ℝ≥0∞, ¬ IsMonotoneCubeSuperadditive d s :=
  ⟨fun n ↦ if n = 0 then 0 else 1, not_isMonotoneCubeSuperadditive_unitIndicator d⟩

/-- Non-vacuity witness for `Subadditive.IsMonotoneCubeSuperadditiveReal d` ($d \ge 1$). -/
theorem exists_isMonotoneCubeSuperadditiveReal {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : ℕ → ℝ, IsMonotoneCubeSuperadditiveReal d f ∧ f ≠ 0 :=
  ⟨fun n ↦ cubeVol d n, isMonotoneCubeSuperadditiveReal_cubeVol hd, fun h0 ↦ by
    have h1 : cubeVol d 1 = 0 := congrFun h0 1
    linarith [cubeVol_pos (d := d) Nat.one_pos]⟩

/-- Non-tautology witness for `Subadditive.IsMonotoneCubeSuperadditiveReal d`. -/
theorem exists_not_isMonotoneCubeSuperadditiveReal (d : ℕ) :
    ∃ f : ℕ → ℝ, ¬ IsMonotoneCubeSuperadditiveReal d f :=
  ⟨fun n ↦ if n = 0 then 0 else 1, not_isMonotoneCubeSuperadditiveReal_unitIndicator d⟩

end Witnesses

end Subadditive
