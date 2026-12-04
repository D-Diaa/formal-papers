module

public import Mathlib.Analysis.Subadditive

/-!
# Eroded-Cube Superadditivity and Multidimensional Fekete Convergence

In spatial point processes, continuum percolation, and statistical mechanics on $\mathbb{R}^d$,
superadditive functionals evaluated on macroscopic cubes $[-n, n]^d$ acquire a finite interaction
corridor of width $R_0$ and boundary surface errors of order $n^{d - 1}$ when packing $[-n, n]^d$
by $\lfloor n / m \rfloor^d$ eroded sub-cubes of half-side $m - R_0$. This module formalizes
macroscopic cube volumes, surface-area deficit bounds, eroded-cube superadditivity predicates,
separation witnesses, and multidimensional Fekete convergence in `EReal` and `ℝ`.

## Main declarations

* `Subadditive.cubeVol`: macroscopic volume $(2n)^d$ of $[-n, n]^d$ at integer scale $n$.
* `Subadditive.cubeVol_sub_mul_cubeVol_le_surface_error`: eroded packing surface-deficit bound.
* `Subadditive.IsErodedCubeSuperadditiveWith`, `Subadditive.IsErodedCubeVolumeSuperadditive`:
  eroded-cube superadditivity with surface constants $(C_1, C_2)$ and volume superadditivity.
* `Subadditive.ereal_limsup_shift_div_cubeVol_eq`, `Subadditive.ereal_limsup_add_div_cubeVol_eq`:
  shift invariance of `EReal` cube-volume upper limits under $m \mapsto m - R_0$ and
  $k \mapsto k + R_0$.
* `Subadditive.IsErodedCubeSuperadditiveWith.ereal_tendsto_div_cubeVol`,
  `Subadditive.tendsto_erodedCubeSuperadditive_div_cubeVol`,
  `Subadditive.IsErodedCubeSuperadditiveWith.exists_tendsto_div_cubeVol_of_bounds`:
  multidimensional Fekete convergence in `EReal` and under two-sided density bounds in `ℝ`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Subadditive

/-! ### 1. Macroscopic cube volumes and surface-deficit inequalities -/

section CubeVol

/-- The macroscopic volume $|\Lambda_n|_d = (2n)^d$ of $[-n, n]^d$ at scale $n \in \mathbb{N}$. -/
def cubeVol (d n : ℕ) : ℝ := (2 * (n : ℝ)) ^ d

/-- Evaluation formula for `Subadditive.cubeVol d n`: `cubeVol d n = (2 * (n : ℝ)) ^ d`. -/
@[simp, grind =] theorem cubeVol_apply (d n : ℕ) : cubeVol d n = (2 * (n : ℝ)) ^ d := rfl

/-- For all $d, n \in \mathbb{N}$, the macroscopic cube volume $(2n)^d$ is nonnegative. -/
theorem cubeVol_nonneg (d n : ℕ) : 0 ≤ cubeVol d n := by rw [cubeVol_apply]; positivity

/-- For all $d, n \in \mathbb{N}$ with $0 < n$, $(2n)^d$ is strictly positive. -/
theorem cubeVol_pos {d n : ℕ} (hn : 0 < n) : 0 < cubeVol d n := by rw [cubeVol_apply]; positivity

/-- Multiplicativity of macroscopic cube volume: $|\Lambda_{km}|_d = k^d |\Lambda_m|_d$. -/
theorem cubeVol_mul (d k m : ℕ) : cubeVol d (k * m) = (k : ℝ) ^ d * cubeVol d m := by
  rw [cubeVol_apply, cubeVol_apply, Nat.cast_mul, ← mul_pow]; ring

/-- For every $d \in \mathbb{N}$ and all real numbers $0 \le b \le a$, we have
$a^d - b^d \le d (a - b) a^{d - 1}$. -/
theorem pow_sub_pow_le_mul_sub_mul_pow_pred {a b : ℝ} (d : ℕ) (hb : 0 ≤ b)
    (hba : b ≤ a) : a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * a ^ (d - 1) := by
  have ha : 0 ≤ a := hb.trans hba
  have h := (le_abs_self (a ^ d - b ^ d)).trans (abs_pow_sub_pow_le (a := a) (b := b) (n := d))
  rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hba] at h
  linarith

/-- For all $d, R_0, m, n \in \mathbb{N}$ with $0 < m$ and $R_0 \le m$, setting
$k = \lfloor n / m \rfloor$, we have
$(2n)^d - k^d (2(m - R_0))^d \le 2d k^d R_0 (2m)^{d - 1} + 2d m (2n)^{d - 1}$. -/
theorem cubeVol_sub_mul_cubeVol_le_surface_error {d R₀ m n : ℕ} (hm : 0 < m)
    (hR₀ : R₀ ≤ m) :
    cubeVol d n - ((n / m : ℕ) : ℝ) ^ d * cubeVol d (m - R₀) ≤
      (2 * (d : ℝ)) * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
        (2 * (d : ℝ)) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by
  set k := n / m
  have hkm_le : k * m ≤ n := Nat.div_mul_le_self n m
  have hn_sub_le : n - k * m ≤ m := by
    have hmod : n % m < m := Nat.mod_lt n hm
    have hdiv : k * m + n % m = n := by rw [Nat.mul_comm, Nat.div_add_mod]
    omega
  have h_decomp : cubeVol d n - (k : ℝ) ^ d * cubeVol d (m - R₀) =
      (cubeVol d n - cubeVol d (k * m)) + (k : ℝ) ^ d * (cubeVol d m - cubeVol d (m - R₀)) := by
    rw [cubeVol_mul]; ring
  have h_erode : cubeVol d m - cubeVol d (m - R₀) ≤
      (2 * (d : ℝ)) * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) := by
    rw [cubeVol_apply, cubeVol_apply]
    have hle : 2 * ((m - R₀ : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by gcongr; exact Nat.sub_le m R₀
    have hsub : 2 * (m : ℝ) - 2 * ((m - R₀ : ℕ) : ℝ) = 2 * (R₀ : ℝ) := by
      rw [Nat.cast_sub hR₀]; ring
    exact (pow_sub_pow_le_mul_sub_mul_pow_pred d (by positivity) hle).trans_eq
      (by rw [hsub]; ring)
  have h_rem : cubeVol d n - cubeVol d (k * m) ≤
      (2 * (d : ℝ)) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by
    rw [cubeVol_apply, cubeVol_apply]
    have hle : 2 * ((k * m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by gcongr
    have hsub_nat : (n : ℝ) - ((k * m : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [← Nat.cast_sub hkm_le]; exact Nat.cast_le.mpr hn_sub_le
    have hsub : 2 * (n : ℝ) - 2 * ((k * m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc (2 * (n : ℝ)) ^ d - (2 * ((k * m : ℕ) : ℝ)) ^ d ≤
          (d : ℝ) * (2 * (n : ℝ) - 2 * ((k * m : ℕ) : ℝ)) * (2 * (n : ℝ)) ^ (d - 1) :=
          pow_sub_pow_le_mul_sub_mul_pow_pred d (by positivity) hle
      _ ≤ (d : ℝ) * (2 * (m : ℝ)) * (2 * (n : ℝ)) ^ (d - 1) := by gcongr
      _ = (2 * (d : ℝ)) * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by ring
  have hk_mul : (k : ℝ) ^ d * (cubeVol d m - cubeVol d (m - R₀)) ≤
      (2 * (d : ℝ)) * (k : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) :=
    (mul_le_mul_of_nonneg_left h_erode (by positivity)).trans_eq (by ring)
  linarith

end CubeVol

/-! ### 2. Eroded-cube superadditivity predicates, closure, and witnesses -/

section ErodedCubePredicates

/-- Multidimensional eroded-cube superadditivity of $u : \mathbb{N} \to \mathbb{R}$ with dimension
$d \ge 1$, interaction range $R_0 \in \mathbb{N}$, and boundary constants $C_1, C_2 \in
\mathbb{R}$: for all $R_0 < m < n$ and $k = \lfloor n / m \rfloor$,
$u(n) \ge k^d u(m - R_0) - (C_1 k^d R_0 (2m)^{d - 1} + C_2 m (2n)^{d - 1})$. -/
def IsErodedCubeSuperadditiveWith (d R₀ : ℕ) (C₁ C₂ : ℝ) (u : ℕ → ℝ) : Prop :=
  1 ≤ d ∧ ∀ m n : ℕ, R₀ < m → m < n →
    ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
      (C₁ * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
        C₂ * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) ≤ u n

/-- Definitional equality expanding `Subadditive.IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u`. -/
theorem isErodedCubeSuperadditiveWith_def (d R₀ : ℕ) (C₁ C₂ : ℝ) (u : ℕ → ℝ) :
    IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u =
      (1 ≤ d ∧ ∀ m n : ℕ, R₀ < m → m < n →
        ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
          (C₁ * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
            C₂ * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) ≤ u n) := rfl

/-- Unfolding equivalence for `Subadditive.IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u`. -/
@[simp, grind =] theorem isErodedCubeSuperadditiveWith_iff {d R₀ : ℕ} {C₁ C₂ : ℝ} {u : ℕ → ℝ} :
    IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u ↔
      1 ≤ d ∧ ∀ m n : ℕ, R₀ < m → m < n →
        ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
          (C₁ * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) +
            C₂ * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1)) ≤ u n := Iff.rfl

/-- Enlarging the surface constants $C_1 \le C_1'$ and $C_2 \le C_2'$ preserves
`Subadditive.IsErodedCubeSuperadditiveWith`. -/
theorem IsErodedCubeSuperadditiveWith.mono_constants {d R₀ : ℕ} {C₁ C₂ C₁' C₂' : ℝ} {u : ℕ → ℝ}
    (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u) (hC₁ : C₁ ≤ C₁') (hC₂ : C₂ ≤ C₂') :
    IsErodedCubeSuperadditiveWith d R₀ C₁' C₂' u := by
  refine ⟨hu.1, fun m n hm hn ↦ ?_⟩
  have h1 : C₁ * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) ≤
      C₁' * ((n / m : ℕ) : ℝ) ^ d * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1) := by gcongr
  have h2 : C₂ * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) ≤
      C₂' * (m : ℝ) * (2 * (n : ℝ)) ^ (d - 1) := by gcongr
  linarith [hu.2 m n hm hn]

/-- Eroded-cube volume superadditivity of $u : \mathbb{N} \to \mathbb{R}$ with dimension $d$ and
interaction range $R_0 \in \mathbb{N}$: for all $R_0 < m < n$ and $k = \lfloor n / m \rfloor$,
$u(n) \ge k^d u(m - R_0) - ((2n)^d - k^d (2(m - R_0))^d)$. -/
def IsErodedCubeVolumeSuperadditive (d R₀ : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, R₀ < m → m < n →
    ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
      (cubeVol d n - ((n / m : ℕ) : ℝ) ^ d * cubeVol d (m - R₀)) ≤ u n

/-- Definitional equality expanding `Subadditive.IsErodedCubeVolumeSuperadditive d R₀ u`. -/
theorem isErodedCubeVolumeSuperadditive_def (d R₀ : ℕ) (u : ℕ → ℝ) :
    IsErodedCubeVolumeSuperadditive d R₀ u =
      (∀ m n : ℕ, R₀ < m → m < n →
        ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
          (cubeVol d n - ((n / m : ℕ) : ℝ) ^ d * cubeVol d (m - R₀)) ≤ u n) := rfl

/-- Unfolding equivalence for `Subadditive.IsErodedCubeVolumeSuperadditive d R₀ u`. -/
@[simp, grind =] theorem isErodedCubeVolumeSuperadditive_iff {d R₀ : ℕ} {u : ℕ → ℝ} :
    IsErodedCubeVolumeSuperadditive d R₀ u ↔
      ∀ m n : ℕ, R₀ < m → m < n →
        ((n / m : ℕ) : ℝ) ^ d * u (m - R₀) -
          (cubeVol d n - ((n / m : ℕ) : ℝ) ^ d * cubeVol d (m - R₀)) ≤ u n := Iff.rfl

/-- Every sequence satisfying `Subadditive.IsErodedCubeVolumeSuperadditive` at dimension $d \ge 1$
and interaction range $R_0$ also satisfies `Subadditive.IsErodedCubeSuperadditiveWith` with
boundary constants $(2d, 2d)$. -/
theorem IsErodedCubeVolumeSuperadditive.isErodedCubeSuperadditiveWith {d R₀ : ℕ} {u : ℕ → ℝ}
    (hd : 1 ≤ d) (hu : IsErodedCubeVolumeSuperadditive d R₀ u) :
    IsErodedCubeSuperadditiveWith d R₀ (2 * (d : ℝ)) (2 * (d : ℝ)) u := by
  refine ⟨hd, fun m n hm hn ↦ ?_⟩
  linarith [hu m n hm hn,
    cubeVol_sub_mul_cubeVol_le_surface_error (d := d) (n := n)
      ((Nat.zero_le R₀).trans_lt hm) hm.le]

/-- If $-u : \mathbb{N} \to \mathbb{R}$ is subadditive, then $u$ satisfies
`Subadditive.IsErodedCubeSuperadditiveWith` with $d = 1$, $R_0 = 0$, $C_1 = 0$, and
$C_2 = \max(0, -u(1)) + \max(0, -u(0))$. -/
theorem IsErodedCubeSuperadditiveWith.of_subadditive_neg {u : ℕ → ℝ} (hu : Subadditive (-u)) :
    IsErodedCubeSuperadditiveWith 1 0 0 (max 0 (-u 1) + max 0 (-u 0)) u := by
  refine ⟨le_rfl, fun m n hm hn ↦ ?_⟩
  set k := n / m
  set r := n % m
  have hdiv : k * m + r = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have h1 := hu.apply_mul_add_le k m r
  have h2 := hu.apply_mul_add_le r 1 0
  rw [hdiv] at h1; rw [mul_one, add_zero] at h2
  simp only [Pi.neg_apply] at h1 h2
  have hr_le : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.mod_lt n hm).le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hc1 : (r : ℝ) * (-u 1) ≤ (m : ℝ) * max 0 (-u 1) :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 (-u 1)) (Nat.cast_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr_le (le_max_left 0 (-u 1)))
  have hc0 : -u 0 ≤ (m : ℝ) * max 0 (-u 0) :=
    (le_max_right 0 (-u 0)).trans (le_mul_of_one_le_left (le_max_left 0 (-u 0)) hm1)
  simp only [pow_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_add,
    pow_zero, mul_one]
  linarith

/-- For all $d, R_0 \in \mathbb{N}$, $n \mapsto -(2n)^d$ satisfies
`Subadditive.IsErodedCubeVolumeSuperadditive d R₀`. -/
theorem isErodedCubeVolumeSuperadditive_neg_cubeVol (d R₀ : ℕ) :
    IsErodedCubeVolumeSuperadditive d R₀ (fun n ↦ -cubeVol d n) := fun _ _ _ _ ↦ by linarith

/-- For all $d \ge 1$ and $R_0 \in \mathbb{N}$, $n \mapsto -(2n)^d$ satisfies
`Subadditive.IsErodedCubeSuperadditiveWith` with constants $(2d, 2d)$. -/
theorem isErodedCubeSuperadditiveWith_neg_cubeVol {d : ℕ} (hd : 1 ≤ d) (R₀ : ℕ) :
    IsErodedCubeSuperadditiveWith d R₀ (2 * (d : ℝ)) (2 * (d : ℝ)) (fun n ↦ -cubeVol d n) :=
  (isErodedCubeVolumeSuperadditive_neg_cubeVol d R₀).isErodedCubeSuperadditiveWith hd

/-- For all $C_1, C_2 \in \mathbb{R}$, the quadratic sequence $u(n) = -(2n)^2$ fails
`Subadditive.IsErodedCubeSuperadditiveWith 1 0 C₁ C₂`. -/
theorem not_isErodedCubeSuperadditiveWith_neg_sq (C₁ C₂ : ℝ) :
    ¬ IsErodedCubeSuperadditiveWith 1 0 C₁ C₂ (fun n : ℕ ↦ -((2 * (n : ℝ)) ^ 2)) := by
  rintro ⟨_, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C₂
  have h1 := h 1 (k + 2) (by omega) (by omega)
  simp only [Nat.div_one, pow_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_one, pow_zero, mul_one] at h1
  push_cast at h1; nlinarith

/-- The quadratic sequence $u(n) = -(2n)^2$ fails `Subadditive.IsErodedCubeVolumeSuperadditive 1 0`.
-/
theorem not_isErodedCubeVolumeSuperadditive_neg_sq :
    ¬ IsErodedCubeVolumeSuperadditive 1 0 (fun n : ℕ ↦ -((2 * (n : ℝ)) ^ 2)) :=
  fun h ↦ not_isErodedCubeSuperadditiveWith_neg_sq _ _ (h.isErodedCubeSuperadditiveWith le_rfl)

/-- Non-vacuity witness: for every $d, R_0 \in \mathbb{N}$, there exists a nonzero sequence
satisfying `Subadditive.IsErodedCubeVolumeSuperadditive d R₀`. -/
theorem exists_isErodedCubeVolumeSuperadditive (d R₀ : ℕ) :
    ∃ u : ℕ → ℝ, IsErodedCubeVolumeSuperadditive d R₀ u ∧ u ≠ 0 := by
  refine ⟨fun n ↦ -cubeVol d n, isErodedCubeVolumeSuperadditive_neg_cubeVol d R₀, fun h0 ↦ ?_⟩
  have h1 : (-cubeVol d 1 : ℝ) = 0 := congrFun h0 1
  linarith [cubeVol_pos (d := d) Nat.one_pos]

/-- Non-tautology witness: there exists $u : \mathbb{N} \to \mathbb{R}$ failing
`Subadditive.IsErodedCubeVolumeSuperadditive 1 0`. -/
theorem exists_not_isErodedCubeVolumeSuperadditive :
    ∃ u : ℕ → ℝ, ¬ IsErodedCubeVolumeSuperadditive 1 0 u :=
  ⟨fun n ↦ -((2 * (n : ℝ)) ^ 2), not_isErodedCubeVolumeSuperadditive_neg_sq⟩

/-- Non-vacuity witness: for every $d \ge 1$ and $R_0 \in \mathbb{N}$, there exists a nonzero
sequence satisfying `Subadditive.IsErodedCubeSuperadditiveWith d R₀ (2 * d) (2 * d)`. -/
theorem exists_isErodedCubeSuperadditiveWith {d : ℕ} (hd : 1 ≤ d) (R₀ : ℕ) :
    ∃ u : ℕ → ℝ, IsErodedCubeSuperadditiveWith d R₀ (2 * (d : ℝ)) (2 * (d : ℝ)) u ∧ u ≠ 0 := by
  refine ⟨fun n ↦ -cubeVol d n, isErodedCubeSuperadditiveWith_neg_cubeVol hd R₀, fun h0 ↦ ?_⟩
  have h1 : (-cubeVol d 1 : ℝ) = 0 := congrFun h0 1
  linarith [cubeVol_pos (d := d) Nat.one_pos]

/-- Non-tautology witness: there exists $u : \mathbb{N} \to \mathbb{R}$ failing
`Subadditive.IsErodedCubeSuperadditiveWith 1 0 C₁ C₂` for all $C_1, C_2 \in \mathbb{R}$. -/
theorem exists_not_isErodedCubeSuperadditiveWith :
    ∃ u : ℕ → ℝ, ∀ C₁ C₂ : ℝ, ¬ IsErodedCubeSuperadditiveWith 1 0 C₁ C₂ u :=
  ⟨fun n ↦ -((2 * (n : ℝ)) ^ 2), not_isErodedCubeSuperadditiveWith_neg_sq⟩

end ErodedCubePredicates

/-! ### 3. Multidimensional eroded-cube Fekete convergence -/

section FeketeConvergence

private lemma ereal_limsup_le_of_tendsto_mul_sub {x s c : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 0)) :
    Filter.limsup (fun m : ℕ ↦ ((x m : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun m : ℕ ↦ ((s m * x m - c m : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | hybot
  · exact bot_le
  · lift y to ℝ using ⟨(hy.trans_le le_top).ne, hybot.ne'⟩
    obtain ⟨z, hyz, hz⟩ := exists_between hy
    rcases eq_top_or_lt_top z with rfl | hztop
    · exact (not_top_lt hz).elim
    · lift z to ℝ using ⟨hztop.ne, ((EReal.bot_lt_coe y).trans hyz).ne'⟩
      have hlim : Tendsto (fun m ↦ s m * z - c m) atTop (𝓝 z) := by
        simpa using (hs.mul_const z).sub hc
      have hev : ∀ᶠ m in atTop, 0 < s m ∧ y < s m * z - c m :=
        ((tendsto_order.mp hs).1 0 zero_lt_one).and
          ((tendsto_order.mp hlim).1 y (EReal.coe_lt_coe_iff.mp hyz))
      refine le_limsup_of_frequently_le
        (((frequently_lt_of_lt_limsup (by isBoundedDefault) hz).and_eventually hev).mono
          fun m ⟨hmx, hs_pos, hy_lt⟩ ↦ EReal.coe_le_coe_iff.mpr ?_)
        (by isBoundedDefault)
      linarith [mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hmx) hs_pos]

/-- For any dimension $d \ge 1$, $(2n)^{d - 1} / (2n)^d \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_pred_div_cubeVol_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ (d - 1) / cubeVol d n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_mul := h_inv.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h_mul
    exact h_mul.congr fun n ↦ by ring
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ (d - 1) := by positivity
  have hpow : (2 * (n : ℝ)) ^ d = (2 * (n : ℝ)) ^ (d - 1) * (2 * (n : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [cubeVol_apply, hpow]
  simpa using (mul_div_mul_left (1 : ℝ) (2 * (n : ℝ)) hn_pos.ne').symm

/-- Fixed-scale lower bound for `Subadditive.IsErodedCubeSuperadditiveWith`: for every integer
$m > R_0$, $\liminf_{n \to \infty} u(n) / (2n)^d \ge (u(m - R_0) - C_1 R_0 (2m)^{d - 1}) / (2m)^d$
in `EReal`. -/
theorem IsErodedCubeSuperadditiveWith.ereal_le_liminf_div_cubeVol {d R₀ : ℕ} {C₁ C₂ : ℝ}
    {u : ℕ → ℝ} (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u) {m : ℕ} (hm : R₀ < m) :
    (((u (m - R₀) - C₁ * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) / cubeVol d m : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop := by
  have hm_pos : 0 < m := (Nat.zero_le R₀).trans_lt hm
  have h_div : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) ^ d / cubeVol d n) atTop
      (𝓝 (1 / cubeVol d m)) := by
    have h_low : Tendsto (fun n : ℕ ↦ 1 / (2 * (m : ℝ)) - 1 / (2 * (n : ℝ))) atTop
        (𝓝 (1 / (2 * (m : ℝ)))) := by
      simpa using tendsto_const_nhds.sub (tendsto_pow_pred_div_cubeVol_zero le_rfl)
    have h_lin : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / (2 * (n : ℝ))) atTop
        (𝓝 (1 / (2 * (m : ℝ)))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_nat : n < (n / m + 1) * m := by
          rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m) m]
          linarith [Nat.div_add_mod n m, Nat.mod_lt n hm_pos]
        have hn_lt : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hn_nat
        have h_diff : 1 / (2 * (m : ℝ)) - 1 / (2 * (n : ℝ)) =
            ((n : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * (n : ℝ)) := by field_simp
        rw [h_diff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h_mul_le : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ n := by
          exact_mod_cast Nat.div_mul_le_self n m
        linarith
    simpa only [div_pow, one_pow, ← cubeVol_apply] using h_lin.pow d
  let L : ℕ → ℝ := fun n ↦
    (((n / m : ℕ) : ℝ) ^ d / cubeVol d n) *
        (u (m - R₀) - C₁ * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) -
      C₂ * (m : ℝ) * ((2 * (n : ℝ)) ^ (d - 1) / cubeVol d n)
  have hL_lim : Tendsto L atTop
      (𝓝 ((u (m - R₀) - C₁ * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) / cubeVol d m)) := by
    have h1 := h_div.mul_const (u (m - R₀) - C₁ * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1))
    have h2 := (tendsto_pow_pred_div_cubeVol_zero hu.1).const_mul (C₂ * (m : ℝ))
    simpa [L, div_eq_inv_mul] using h1.sub h2
  rw [← (continuous_coe_real_ereal.continuousAt.tendsto.comp hL_lim).liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact EReal.coe_le_coe_iff.mpr ((le_of_eq (by dsimp [L]; ring)).trans
    (div_le_div_of_nonneg_right (hu.2 m n hm hn) (cubeVol_pos (d := d) (hm_pos.trans hn)).le))

/-- For all $d, R_0 \in \mathbb{N}$, $(2(m - R_0))^d / (2m)^d \to 1$ as $m \to \infty$. -/
theorem tendsto_cubeVol_sub_div_cubeVol (d R₀ : ℕ) :
    Tendsto (fun m : ℕ ↦ cubeVol d (m - R₀) / cubeVol d m) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ ↦ (R₀ : ℝ) * ((m : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (R₀ : ℝ)
  have h1 : Tendsto (fun m : ℕ ↦ 1 - (R₀ : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0
  have h_pow : Tendsto (fun m : ℕ ↦ (1 - (R₀ : ℝ) / (m : ℝ)) ^ d) atTop (𝓝 1) := by
    simpa using h1.pow d
  refine h_pow.congr' ?_
  filter_upwards [eventually_gt_atTop R₀] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr ((Nat.zero_le R₀).trans_lt hm)
  rw [cubeVol_apply, cubeVol_apply, ← div_pow, Nat.cast_sub hm.le]
  congr 1; field_simp [hm_pos.ne']

/-- For any sequence $u : \mathbb{N} \to \mathbb{R}$ and any $d, R_0 \in \mathbb{N}$,
$\limsup_{m \to \infty} u(m - R_0) / (2m)^d = \limsup_{m \to \infty} u(m) / (2m)^d$ in `EReal`. -/
theorem ereal_limsup_shift_div_cubeVol_eq (d R₀ : ℕ) (u : ℕ → ℝ) :
    Filter.limsup (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d m : ℝ) : EReal)) atTop =
      Filter.limsup (fun m : ℕ ↦ ((u m / cubeVol d m : ℝ) : EReal)) atTop := by
  have hr := tendsto_cubeVol_sub_div_cubeVol d R₀
  have h_congr : Filter.limsup (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d m : ℝ) : EReal)) atTop =
      Filter.limsup (fun m : ℕ ↦
        (((cubeVol d (m - R₀) / cubeVol d m) *
          (u (m - R₀) / cubeVol d (m - R₀)) : ℝ) : EReal)) atTop := by
    refine limsup_congr ?_
    filter_upwards [eventually_gt_atTop R₀] with m hm
    have h_pos : cubeVol d (m - R₀) ≠ 0 := (cubeVol_pos (Nat.sub_pos_of_lt hm)).ne'
    congr 1
    generalize cubeVol d (m - R₀) = V₁ at h_pos ⊢
    generalize cubeVol d m = V₂
    field_simp [h_pos]
  have h_mul : Filter.limsup (fun m : ℕ ↦
      (((cubeVol d (m - R₀) / cubeVol d m) *
        (u (m - R₀) / cubeVol d (m - R₀)) : ℝ) : EReal)) atTop =
      Filter.limsup (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d (m - R₀) : ℝ) : EReal)) atTop := by
    refine le_antisymm ?_
      (by simpa using ereal_limsup_le_of_tendsto_mul_sub hr tendsto_const_nhds)
    have h_inv : Tendsto (fun m ↦ (cubeVol d (m - R₀) / cubeVol d m)⁻¹) atTop (𝓝 1) := by
      simpa using hr.inv₀ one_ne_zero
    exact (ereal_limsup_le_of_tendsto_mul_sub h_inv (tendsto_const_nhds (x := 0))).trans_eq
      (limsup_congr ((hr.eventually_ne one_ne_zero).mono
        fun m hm ↦ by rw [sub_zero, inv_mul_cancel_left₀ hm]))
  rw [h_congr, h_mul,
    ← limsup_nat_add (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d (m - R₀) : ℝ) : EReal)) R₀]
  simp only [Nat.add_sub_cancel]

/-- For any sequence $u : \mathbb{N} \to \mathbb{R}$ and any $d, R_0 \in \mathbb{N}$,
$\limsup_{k \to \infty} u(k) / (2(k + R_0))^d = \limsup_{m \to \infty} u(m) / (2m)^d$ in `EReal`.
-/
theorem ereal_limsup_add_div_cubeVol_eq (d R₀ : ℕ) (u : ℕ → ℝ) :
    Filter.limsup (fun k : ℕ ↦ ((u k / cubeVol d (k + R₀) : ℝ) : EReal)) atTop =
      Filter.limsup (fun m : ℕ ↦ ((u m / cubeVol d m : ℝ) : EReal)) atTop := by
  have hshift := limsup_nat_add
    (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d m : ℝ) : EReal)) R₀
  simp only [Nat.add_sub_cancel] at hshift
  exact hshift.trans (ereal_limsup_shift_div_cubeVol_eq d R₀ u)

/-- If $u : \mathbb{N} \to \mathbb{R}$ satisfies `Subadditive.IsErodedCubeSuperadditiveWith`, then
$\limsup_{m \to \infty} u(m) / (2m)^d \le \liminf_{n \to \infty} u(n) / (2n)^d$ in `EReal`. -/
theorem IsErodedCubeSuperadditiveWith.ereal_limsup_le_liminf {d R₀ : ℕ} {C₁ C₂ : ℝ} {u : ℕ → ℝ}
    (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u) :
    Filter.limsup (fun m : ℕ ↦ ((u m / cubeVol d m : ℝ) : EReal)) atTop ≤
      Filter.liminf (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop := by
  have hc : Tendsto (fun m : ℕ ↦ C₁ * (R₀ : ℝ) * ((2 * (m : ℝ)) ^ (d - 1) / cubeVol d m)) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_pred_div_cubeVol_zero hu.1).const_mul (C₁ * (R₀ : ℝ))
  calc Filter.limsup (fun m : ℕ ↦ ((u m / cubeVol d m : ℝ) : EReal)) atTop =
        Filter.limsup (fun m : ℕ ↦ ((u (m - R₀) / cubeVol d m : ℝ) : EReal)) atTop :=
        (ereal_limsup_shift_div_cubeVol_eq d R₀ u).symm
    _ ≤ Filter.limsup (fun m : ℕ ↦
          ((1 * (u (m - R₀) / cubeVol d m) -
            C₁ * (R₀ : ℝ) * ((2 * (m : ℝ)) ^ (d - 1) / cubeVol d m) : ℝ) : EReal)) atTop :=
        ereal_limsup_le_of_tendsto_mul_sub tendsto_const_nhds hc
    _ = Filter.limsup (fun m : ℕ ↦
          (((u (m - R₀) - C₁ * (R₀ : ℝ) * (2 * (m : ℝ)) ^ (d - 1)) / cubeVol d m : ℝ) : EReal))
          atTop := limsup_congr (.of_forall fun m ↦ by congr 1; ring)
    _ ≤ Filter.liminf (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_gt_atTop R₀] with m hm using hu.ereal_le_liminf_div_cubeVol hm

/-- Multidimensional eroded-cube Fekete convergence in `EReal`: $(u(n) / (2n)^d : \text{`EReal`})$
converges as $n \to \infty$ to its upper limit. -/
theorem IsErodedCubeSuperadditiveWith.ereal_tendsto_div_cubeVol {d R₀ : ℕ} {C₁ C₂ : ℝ} {u : ℕ → ℝ}
    (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u) :
    Tendsto (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop
      (𝓝 (Filter.limsup (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop)) :=
  tendsto_of_liminf_eq_limsup
    (le_antisymm (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
      hu.ereal_limsup_le_liminf) rfl

/-- Multidimensional eroded-cube Fekete convergence in $\mathbb{R}$: under two-sided volume bounds
$a (2n)^d \le u(n) \le b (2n)^d$ ($n \ge 1$), $u(n) / (2n)^d$ converges in $\mathbb{R}$ to the real
projection of its `EReal` upper limit. -/
theorem tendsto_erodedCubeSuperadditive_div_cubeVol {d R₀ : ℕ} {C₁ C₂ a b : ℝ} {u : ℕ → ℝ}
    (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u)
    (h_lower : ∀ n : ℕ, 1 ≤ n → a * cubeVol d n ≤ u n)
    (h_upper : ∀ n : ℕ, 1 ≤ n → u n ≤ b * cubeVol d n) :
    Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop
      (𝓝 (Filter.limsup (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop).toReal) := by
  have h_tendsto := hu.ereal_tendsto_div_cubeVol
  have ha_le : (a : EReal) ≤
      Filter.limsup (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop :=
    le_limsup_of_frequently_le
      ((eventually_ge_atTop 1).frequently.mono fun n hn ↦
        EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (cubeVol_pos hn)).mpr (h_lower n hn)))
      (by isBoundedDefault)
  have hL_le : Filter.limsup (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop ≤
      (b : EReal) :=
    limsup_le_of_le (by isBoundedDefault)
      ((eventually_ge_atTop 1).mono fun n hn ↦
        EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (cubeVol_pos hn)).mpr (h_upper n hn)))
  generalize hL : Filter.limsup (fun n : ℕ ↦ ((u n / cubeVol d n : ℝ) : EReal)) atTop = L
    at h_tendsto ha_le hL_le
  lift L to ℝ using
    ⟨(hL_le.trans_lt (EReal.coe_lt_top b)).ne, ((EReal.bot_lt_coe a).trans_le ha_le).ne'⟩
  simpa using EReal.tendsto_coe.mp h_tendsto

/-- If $u : \mathbb{N} \to \mathbb{R}$ satisfies `Subadditive.IsErodedCubeSuperadditiveWith` and
$a (2n)^d \le u(n) \le b (2n)^d$ for all $n \ge 1$, then $u(n) / (2n)^d$ converges in $\mathbb{R}$
to a finite limit $p \in [a, b]$. -/
theorem IsErodedCubeSuperadditiveWith.exists_tendsto_div_cubeVol_of_bounds {d R₀ : ℕ}
    {C₁ C₂ a b : ℝ} {u : ℕ → ℝ} (hu : IsErodedCubeSuperadditiveWith d R₀ C₁ C₂ u)
    (h_lower : ∀ n : ℕ, 1 ≤ n → a * cubeVol d n ≤ u n)
    (h_upper : ∀ n : ℕ, 1 ≤ n → u n ≤ b * cubeVol d n) :
    ∃ p ∈ Set.Icc a b, Tendsto (fun n : ℕ ↦ u n / cubeVol d n) atTop (𝓝 p) := by
  have h_tendsto := tendsto_erodedCubeSuperadditive_div_cubeVol hu h_lower h_upper
  exact ⟨_, ⟨ge_of_tendsto h_tendsto ((eventually_ge_atTop 1).mono fun n hn ↦
    (le_div_iff₀ (cubeVol_pos hn)).mpr (h_lower n hn)),
    le_of_tendsto h_tendsto ((eventually_ge_atTop 1).mono fun n hn ↦
      (div_le_iff₀ (cubeVol_pos hn)).mpr (h_upper n hn))⟩, h_tendsto⟩

end FeketeConvergence

end Subadditive
