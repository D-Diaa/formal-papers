/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GaussianProcess.InformationGain
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Multi-stage Cascade Processes, Uncertainty Propagation, and Restricted GP Information Gain

This module provides reusable, universe-polymorphic foundations for multi-stage cascade processes
and their Gaussian-process (GP) surrogate models:

1. **Finite-coordinate $\ell_1$ metrics and box projections**: `ProbabilityTheory.coordL1Dist`,
   `ProbabilityTheory.prodL1Dist`, `ProbabilityTheory.boxClamp`, and
   `ProbabilityTheory.boxClampVec`, together with metric properties and coordinatewise contraction
   bounds.
2. **Domain-restricted maximal GP information gain**: `ProbabilityTheory.gpMaxInfoGainOn`,
   extending `ProbabilityTheory.gpMaxInfoGain` to compact or bounded subsets `S : Set X` without
   requiring subtype coercions inside posterior evaluations.
3. **Abstract $N$-stage cascade composition**: `ProbabilityTheory.cascadeStep`,
   `ProbabilityTheory.cascadeState`, `ProbabilityTheory.cascadeFinal`,
   `ProbabilityTheory.cascadeOutput`, and additive stage perturbations
   `ProbabilityTheory.perturbedStage`, with semigroup composition, input-congruence, and
   domain-invariance laws.
4. **Lipschitz-propagated surrogate standard deviations**:
   `ProbabilityTheory.cascadePropStdStep` and `ProbabilityTheory.cascadePropStd`, encoding the
   chain-rule recursive uncertainty bound across multi-stage vector-valued surrogate models.

## Main declarations

* `ProbabilityTheory.coordL1Dist`, `ProbabilityTheory.prodL1Dist`: finite-coordinate $\ell_1$
  distance on `ι → ℝ` and product spaces `(ι → ℝ) × (κ → ℝ)`.
* `ProbabilityTheory.boxClamp`, `ProbabilityTheory.boxClampVec`: symmetric hypercube clamping onto
  `[-L, L]` and `[-L, L]^ι`, with 1-Lipschitz contraction and exact distance splitting.
* `ProbabilityTheory.gpMaxInfoGainOn`, `ProbabilityTheory.sum_gpPostVar_le_gpMaxInfoGainOn`,
  `ProbabilityTheory.sum_gpPostStd_le_gpMaxInfoGainOn`: maximal GP information gain restricted to
  a subset `S : Set X` and Srinivas-type variance/width sum bounds.
* `ProbabilityTheory.cascadeStep`, `ProbabilityTheory.cascadeState`,
  `ProbabilityTheory.cascadeFinal`, `ProbabilityTheory.cascadeOutput`,
  `ProbabilityTheory.perturbedStage`: $N$-stage cascade evaluation combinators.
* `ProbabilityTheory.cascadePropStdStep`, `ProbabilityTheory.cascadePropStd`: recursive
  Lipschitz-propagated uncertainty bounds for multi-stage vector surrogates.
-/

namespace ProbabilityTheory

open scoped BigOperators

private theorem eqRec_mem {α : Type*} {P : α → Type*} {S : ∀ a, Set (P a)}
    {a b : α} (h : a = b) {v : P a} (hv : v ∈ S a) : (h ▸ v : P b) ∈ S b := by
  subst h
  exact hv

private theorem eqRec_nonneg {α : Type*} {M : α → ℕ} {a b : α} (h : a = b)
    {v : Fin (M a) → ℝ} (hv : ∀ j, 0 ≤ v j) (j : Fin (M b)) :
    0 ≤ (h ▸ v : Fin (M b) → ℝ) j := by
  subst h
  exact hv j

private theorem eqRec_congr_arg {α : Type*} {P : α → Type*} {a b : α} (h : a = b)
    {v₁ v₂ : P a} (hv : v₁ = v₂) : (h ▸ v₁ : P b) = (h ▸ v₂ : P b) := by
  rw [hv]

public section

/-! ### Finite-coordinate $\ell_1$ distances -/

section L1Dist

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-coordinate $\ell_1$ distance $\sum_i |u_i - v_i|$ on `ι → ℝ`. -/
def coordL1Dist (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, |u i - v i|

theorem coordL1Dist_def (u v : ι → ℝ) : coordL1Dist u v = ∑ i : ι, |u i - v i| := by rfl

@[simp]
theorem coordL1Dist_self (u : ι → ℝ) : coordL1Dist u u = 0 := by
  simp [coordL1Dist]

theorem coordL1Dist_comm (u v : ι → ℝ) : coordL1Dist u v = coordL1Dist v u := by
  simp only [coordL1Dist, abs_sub_comm]

theorem coordL1Dist_nonneg (u v : ι → ℝ) : 0 ≤ coordL1Dist u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem coordL1Dist_triangle (u v w : ι → ℝ) :
    coordL1Dist u w ≤ coordL1Dist u v + coordL1Dist v w := by
  rw [coordL1Dist_def, coordL1Dist_def, coordL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (u i) (v i) (w i)

theorem coordL1Dist_eq_zero {u v : ι → ℝ} : coordL1Dist u v = 0 ↔ u = v := by
  rw [coordL1Dist_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (h i (Finset.mem_univ i)))
  · rintro rfl i _
    simp

@[simp]
theorem coordL1Dist_add_right (u v w : ι → ℝ) :
    coordL1Dist (u + w) (v + w) = coordL1Dist u v := by
  simp [coordL1Dist]

@[simp]
theorem coordL1Dist_add_left (u v w : ι → ℝ) :
    coordL1Dist (w + u) (w + v) = coordL1Dist u v := by
  simp [coordL1Dist]

/-- Product $\ell_1$ distance on `(ι → ℝ) × (κ → ℝ)` summing both coordinate blocks. -/
def prodL1Dist (p q : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  coordL1Dist p.1 q.1 + coordL1Dist p.2 q.2

theorem prodL1Dist_def (p q : (ι → ℝ) × (κ → ℝ)) :
    prodL1Dist p q = coordL1Dist p.1 q.1 + coordL1Dist p.2 q.2 := by rfl

@[simp]
theorem prodL1Dist_self (p : (ι → ℝ) × (κ → ℝ)) : prodL1Dist p p = 0 := by
  simp [prodL1Dist]

theorem prodL1Dist_comm (p q : (ι → ℝ) × (κ → ℝ)) : prodL1Dist p q = prodL1Dist q p := by
  simp only [prodL1Dist, coordL1Dist_comm]

theorem prodL1Dist_nonneg (p q : (ι → ℝ) × (κ → ℝ)) : 0 ≤ prodL1Dist p q :=
  add_nonneg (coordL1Dist_nonneg _ _) (coordL1Dist_nonneg _ _)

theorem prodL1Dist_triangle (p q r : (ι → ℝ) × (κ → ℝ)) :
    prodL1Dist p r ≤ prodL1Dist p q + prodL1Dist q r := by
  have h1 := coordL1Dist_triangle p.1 q.1 r.1
  have h2 := coordL1Dist_triangle p.2 q.2 r.2
  simp only [prodL1Dist]
  linarith

@[simp]
theorem prodL1Dist_same_right (w₁ w₂ : ι → ℝ) (x : κ → ℝ) :
    prodL1Dist (w₁, x) (w₂, x) = coordL1Dist w₁ w₂ := by
  simp [prodL1Dist]

@[simp]
theorem prodL1Dist_same_left (w : ι → ℝ) (x₁ x₂ : κ → ℝ) :
    prodL1Dist (w, x₁) (w, x₂) = coordL1Dist x₁ x₂ := by
  simp [prodL1Dist]

end L1Dist

/-! ### Symmetric hypercube clamping and coordinatewise projection -/

section BoxProjection

/-- Metric projection of a real scalar `a` onto the symmetric interval `[-L, L]`. -/
def boxClamp (L a : ℝ) : ℝ :=
  max (-L) (min L a)

theorem boxClamp_def (L a : ℝ) : boxClamp L a = max (-L) (min L a) := by rfl

theorem boxClamp_mem_Icc {L : ℝ} (hL : 0 ≤ L) (a : ℝ) :
    boxClamp L a ∈ Set.Icc (-L) L := by
  rw [boxClamp_def]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem boxClamp_eq_self {L a : ℝ} (ha : a ∈ Set.Icc (-L) L) : boxClamp L a = a := by
  rw [boxClamp_def, min_eq_right ha.2, max_eq_right ha.1]

/-- Exact distance splitting for scalar projection onto `[-L, L]`: for any `y ∈ [-L, L]`,
`|y - a| = |y - boxClamp L a| + |boxClamp L a - a|`. -/
theorem abs_sub_boxClamp_add {L y : ℝ} (hy : y ∈ Set.Icc (-L) L) (a : ℝ) :
    |y - boxClamp L a| + |boxClamp L a - a| = |y - a| := by
  have hL : 0 ≤ L := by linarith [hy.1, hy.2]
  rw [boxClamp_def]
  rcases le_total a (-L) with ha_lo | ha_lo
  · have hmin : min L a = a := min_eq_right (by linarith)
    have hmax : max (-L) a = -L := max_eq_left ha_lo
    rw [hmin, hmax]
    rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith [hy.1])]
    ring
  · rcases le_total a L with ha_hi | ha_hi
    · rw [min_eq_right ha_hi, max_eq_right ha_lo, sub_self, abs_zero, add_zero]
    · rw [min_eq_left ha_hi, max_eq_right (by linarith)]
      rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith [hy.2])]
      ring

theorem abs_sub_boxClamp_le {L y : ℝ} (hy : y ∈ Set.Icc (-L) L) (a : ℝ) :
    |y - boxClamp L a| ≤ |y - a| := by
  linarith [abs_sub_boxClamp_add hy a, abs_nonneg (boxClamp L a - a)]

private theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb]
  · simp [abs_nonneg]
  · constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩

private theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb]
  · exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · simp [abs_nonneg]

theorem abs_boxClamp_sub_boxClamp_le (L a b : ℝ) :
    |boxClamp L a - boxClamp L b| ≤ |a - b| := by
  rw [boxClamp_def, boxClamp_def]
  exact (abs_max_sub_max_le (-L) (min L a) (min L b)).trans (abs_min_sub_min_le L a b)

variable {ι : Type*}

/-- Coordinatewise clamping of `a : ι → ℝ` onto the symmetric hypercube `[-L, L]^ι`. -/
def boxClampVec (L : ℝ) (a : ι → ℝ) : ι → ℝ :=
  fun i ↦ boxClamp L (a i)

theorem boxClampVec_def (L : ℝ) (a : ι → ℝ) :
    boxClampVec L a = fun i ↦ boxClamp L (a i) := by rfl

@[simp]
theorem boxClampVec_apply (L : ℝ) (a : ι → ℝ) (i : ι) :
    boxClampVec L a i = boxClamp L (a i) := by rfl

theorem boxClampVec_mem_pi_Icc {L : ℝ} (hL : 0 ≤ L) (a : ι → ℝ) :
    boxClampVec L a ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-L) L) :=
  fun i _ ↦ boxClamp_mem_Icc hL (a i)

theorem boxClampVec_eq_self {L : ℝ} {a : ι → ℝ}
    (ha : a ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-L) L)) :
    boxClampVec L a = a :=
  funext fun i ↦ boxClamp_eq_self (ha i trivial)

theorem coordL1Dist_boxClampVec_le [Fintype ι] {L : ℝ} {y a : ι → ℝ}
    (hy : y ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-L) L)) :
    coordL1Dist y (boxClampVec L a) ≤ coordL1Dist y a :=
  Finset.sum_le_sum fun i _ ↦ abs_sub_boxClamp_le (hy i trivial) (a i)

theorem coordL1Dist_boxClampVec_boxClampVec_le [Fintype ι] (L : ℝ) (a b : ι → ℝ) :
    coordL1Dist (boxClampVec L a) (boxClampVec L b) ≤ coordL1Dist a b :=
  Finset.sum_le_sum fun i _ ↦ abs_boxClamp_sub_boxClamp_le L (a i) (b i)

end BoxProjection

/-! ### Domain-restricted maximal GP information gain -/

section RestrictedInfoGain

variable {X : Type*}

private theorem gpSampleInfoGain_subtype (S : Set X) (k : X → X → ℝ) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (hx : ∀ i, x i ∈ S) :
    gpSampleInfoGain (fun a b : S ↦ k a.1 b.1) σ (fun i ↦ ⟨x i, hx i⟩) =
      gpSampleInfoGain k σ x := by
  rw [gpSampleInfoGain_def, gpSampleInfoGain_def]
  have hK : RKHS.gramMatrix (fun a b : S ↦ k a.1 b.1) (fun i ↦ ⟨x i, hx i⟩) =
      RKHS.gramMatrix k x := by
    ext i j
    rw [RKHS.gramMatrix_apply, RKHS.gramMatrix_apply]
  rw [hK]

private theorem gpPostVar_subtype (S : Set X) (k : X → X → ℝ) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (hx : ∀ i, x i ∈ S)
    (z : X) (hz : z ∈ S) :
    gpPostVar (fun a b : S ↦ k a.1 b.1) σ (fun i ↦ ⟨x i, hx i⟩) ⟨z, hz⟩ =
      gpPostVar k σ x z := by
  rw [gpPostVar_def, gpPostVar_def]
  have hK : RKHS.gramMatrix (fun a b : S ↦ k a.1 b.1) (fun i ↦ ⟨x i, hx i⟩) =
      RKHS.gramMatrix k x := by
    ext i j
    rw [RKHS.gramMatrix_apply, RKHS.gramMatrix_apply]
  have hv : RKHS.kernelVec (fun a b : S ↦ k a.1 b.1) (fun i ↦ ⟨x i, hx i⟩) ⟨z, hz⟩ =
      RKHS.kernelVec k x z := by
    ext i
    rw [RKHS.kernelVec_apply, RKHS.kernelVec_apply]
  rw [hK, hv]

private theorem gpPostStd_subtype (S : Set X) (k : X → X → ℝ) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (hx : ∀ i, x i ∈ S)
    (z : X) (hz : z ∈ S) :
    gpPostStd (fun a b : S ↦ k a.1 b.1) σ (fun i ↦ ⟨x i, hx i⟩) ⟨z, hz⟩ =
      gpPostStd k σ x z := by
  rw [gpPostStd_def, gpPostStd_def, gpPostVar_subtype]

/-- Maximal Gaussian process information gain of kernel `k` with observation noise `σ` restricted
to `t` design points lying inside the subset `S : Set X`. -/
noncomputable def gpMaxInfoGainOn (S : Set X) (k : X → X → ℝ) (σ : ℝ) (t : ℕ) : ℝ :=
  gpMaxInfoGain (fun a b : S ↦ k a.1 b.1) σ t

theorem gpMaxInfoGainOn_def (S : Set X) (k : X → X → ℝ) (σ : ℝ) (t : ℕ) :
    gpMaxInfoGainOn S k σ t = gpMaxInfoGain (fun a b : S ↦ k a.1 b.1) σ t := by rfl

@[simp]
theorem gpMaxInfoGainOn_zero (S : Set X) (k : X → X → ℝ) (σ : ℝ) :
    gpMaxInfoGainOn S k σ 0 = 0 :=
  gpMaxInfoGain_zero _ σ

theorem gpMaxInfoGainOn_nonneg {S : Set X} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef (fun a b : S ↦ k a.1 b.1)) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ S, k z z ≤ C) (t : ℕ) :
    0 ≤ gpMaxInfoGainOn S k σ t :=
  gpMaxInfoGain_nonneg hk hσ (fun z ↦ hC z.1 z.2) t

theorem le_gpMaxInfoGainOn {S : Set X} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef (fun a b : S ↦ k a.1 b.1)) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ S, k z z ≤ C) {t : ℕ} (x : Fin t → X) (hx : ∀ i, x i ∈ S) :
    gpSampleInfoGain k σ x ≤ gpMaxInfoGainOn S k σ t := by
  rw [gpMaxInfoGainOn_def, ← gpSampleInfoGain_subtype S k σ x hx]
  exact le_gpMaxInfoGain hk hσ (fun z ↦ hC z.1 z.2) (fun i ↦ ⟨x i, hx i⟩)

theorem gpMaxInfoGainOn_mono {S : Set X} (hS : S.Nonempty) {k : X → X → ℝ}
    (hk : Matrix.PosSemidef (fun a b : S ↦ k a.1 b.1)) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ S, k z z ≤ C) :
    Monotone (gpMaxInfoGainOn S k σ) := by
  have : Nonempty S := hS.to_subtype
  exact gpMaxInfoGain_mono hk hσ (fun z ↦ hC z.1 z.2)

/-- Srinivas cumulative posterior variance bound for design sequences in `S`. -/
theorem sum_gpPostVar_le_gpMaxInfoGainOn {S : Set X} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef (fun a b : S ↦ k a.1 b.1)) {σ : ℝ} (hσ : σ ≠ 0)
    (hk₁ : ∀ z ∈ S, k z z ≤ 1) (x : ℕ → X) (hx : ∀ t, x t ∈ S) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) ≤
      (2 / Real.log (1 + σ⁻¹ ^ 2)) * gpMaxInfoGainOn S k σ T := by
  rw [gpMaxInfoGainOn_def]
  have hsum : ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) =
      ∑ t ∈ Finset.range T,
        gpPostVar (fun a b : S ↦ k a.1 b.1) σ (fun i : Fin t ↦ ⟨x i, hx i⟩) ⟨x t, hx t⟩ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (gpPostVar_subtype S k σ (fun i : Fin t ↦ x i) (fun i ↦ hx i) (x t) (hx t)).symm
  rw [hsum]
  exact sum_gpPostVar_le_max hk hσ (fun z ↦ hk₁ z.1 z.2) (fun t ↦ ⟨x t, hx t⟩) T

/-- Srinivas cumulative posterior standard-deviation bound for design sequences in `S`. -/
theorem sum_gpPostStd_le_gpMaxInfoGainOn {S : Set X} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef (fun a b : S ↦ k a.1 b.1)) {σ : ℝ} (hσ : σ ≠ 0)
    (hk₁ : ∀ z ∈ S, k z z ≤ 1) (x : ℕ → X) (hx : ∀ t, x t ∈ S) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpMaxInfoGainOn S k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  rw [gpMaxInfoGainOn_def]
  have hsum : ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) =
      ∑ t ∈ Finset.range T,
        gpPostStd (fun a b : S ↦ k a.1 b.1) σ (fun i : Fin t ↦ ⟨x i, hx i⟩) ⟨x t, hx t⟩ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (gpPostStd_subtype S k σ (fun i : Fin t ↦ x i) (fun i ↦ hx i) (x t) (hx t)).symm
  rw [hsum]
  exact sum_gpPostStd_le_max hk hσ (fun z ↦ hk₁ z.1 z.2) (fun t ↦ ⟨x t, hx t⟩) T

end RestrictedInfoGain

/-! ### Abstract $N$-stage cascade composition -/

section CascadeEval

variable {N : ℕ} {Y : Fin (N + 1) → Type*} {X : Fin N → Type*}

/-- Forward step-count evaluation of an `N`-stage cascade process `f` starting from stage `s` with
initial state `y₀ : Y s` and controllable input profile `x`, advancing `k` stages (`s + k ≤ N`). -/
def cascadeStep (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) :
    (k : ℕ) → (hk : s.1 + k ≤ N) → Y ⟨s.1 + k, Nat.lt_succ_of_le hk⟩
  | 0, _ => y₀
  | k + 1, hk =>
    have hk' : s.1 + k < N := by omega
    f ⟨s.1 + k, hk'⟩ (cascadeStep f x s y₀ k (le_of_lt hk')) (x ⟨s.1 + k, hk'⟩)

@[simp]
theorem cascadeStep_zero (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) (hk : s.1 + 0 ≤ N) :
    cascadeStep f x s y₀ 0 hk = y₀ := by rfl

@[simp]
theorem cascadeStep_succ (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) (k : ℕ) (hk : s.1 + (k + 1) ≤ N) :
    cascadeStep f x s y₀ (k + 1) hk =
      f ⟨s.1 + k, by omega⟩ (cascadeStep f x s y₀ k (by omega)) (x ⟨s.1 + k, by omega⟩) := by rfl

theorem cascadeStep_congr_input (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    {x₁ x₂ : ∀ n : Fin N, X n} (s : Fin (N + 1)) (y₀ : Y s) :
    ∀ (k : ℕ) (hk : s.1 + k ≤ N),
      (∀ n : Fin N, s.1 ≤ n.1 → n.1 < s.1 + k → x₁ n = x₂ n) →
      cascadeStep f x₁ s y₀ k hk = cascadeStep f x₂ s y₀ k hk
  | 0, _, _ => rfl
  | k + 1, hk, hcongr => by
    have hk' : s.1 + k < N := by omega
    have ih := cascadeStep_congr_input f s y₀ k (le_of_lt hk')
      (fun n hlo hhi ↦ hcongr n hlo (by omega))
    have hcur : x₁ ⟨s.1 + k, hk'⟩ = x₂ ⟨s.1 + k, hk'⟩ :=
      hcongr ⟨s.1 + k, hk'⟩ (Nat.le_add_right _ _) (Nat.lt_succ_self _)
    simp only [cascadeStep_succ, ih, hcur]

theorem cascadeStep_mem (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (Yset : ∀ m : Fin (N + 1), Set (Y m)) (Xset : ∀ n : Fin N, Set (X n))
    (hf : ∀ (n : Fin N) (w : Y n.castSucc) (u : X n),
      w ∈ Yset n.castSucc → u ∈ Xset n → f n w u ∈ Yset n.succ)
    {x : ∀ n : Fin N, X n} (hx : ∀ n, x n ∈ Xset n)
    (s : Fin (N + 1)) {y₀ : Y s} (hy₀ : y₀ ∈ Yset s) :
    ∀ (k : ℕ) (hk : s.1 + k ≤ N),
      cascadeStep f x s y₀ k hk ∈ Yset ⟨s.1 + k, Nat.lt_succ_of_le hk⟩
  | 0, _ => hy₀
  | k + 1, hk =>
    hf ⟨s.1 + k, by omega⟩ _ _ (cascadeStep_mem f Yset Xset hf hx s hy₀ k (by omega))
      (hx ⟨s.1 + k, by omega⟩)

/-- State at stage `m : Fin (N + 1)` of an `N`-stage cascade process `f` evaluated from stage
`s ≤ m` with initial state `y₀ : Y s` and input profile `x`. -/
def cascadeState (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s)
    (m : Fin (N + 1)) (hsm : s ≤ m) : Y m :=
  have hk : s.1 + (m.1 - s.1) ≤ N := by
    have hm : m.1 ≤ N := Nat.le_of_lt_succ m.2
    omega
  have heq : (⟨s.1 + (m.1 - s.1), Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = m :=
    Fin.ext (Nat.add_sub_of_le hsm)
  heq ▸ cascadeStep f x s y₀ (m.1 - s.1) hk

private theorem cascadeState_eq_cast (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) (m : Fin (N + 1)) (hsm : s ≤ m)
    {k : ℕ} (hk : s.1 + k ≤ N) (heq : (⟨s.1 + k, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = m) :
    cascadeState f x s y₀ m hsm = heq ▸ cascadeStep f x s y₀ k hk := by
  have hk_eq : m.1 - s.1 = k := by
    have hval : s.1 + k = m.1 := congrArg Fin.val heq
    omega
  unfold cascadeState
  subst hk_eq
  rfl

@[simp]
theorem cascadeState_self (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) :
    cascadeState f x s y₀ s le_rfl = y₀ := by
  have hk0 : s.1 + 0 ≤ N := Nat.le_of_lt_succ s.2
  have heq0 : (⟨s.1 + 0, Nat.lt_succ_of_le hk0⟩ : Fin (N + 1)) = s := Fin.ext (Nat.add_zero _)
  rw [cascadeState_eq_cast f x s y₀ s le_rfl hk0 heq0]
  rfl

private theorem eqRec_fin_succ {f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ}
    {x : ∀ n : Fin N, X n} {a b : Fin N} (hab : a = b) (v : Y a.castSucc) :
    (congrArg Fin.succ hab ▸ f a v (x a) : Y b.succ) =
      f b (congrArg Fin.castSucc hab ▸ v) (x b) := by
  subst hab
  rfl

theorem cascadeState_succ (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s)
    (n : Fin N) (hsn : s ≤ n.castSucc) :
    cascadeState f x s y₀ n.succ (le_trans hsn (Fin.le_of_lt n.castSucc_lt_succ)) =
      f n (cascadeState f x s y₀ n.castSucc hsn) (x n) := by
  set k := n.1 - s.1
  have hk_val : s.1 + k = n.1 := Nat.add_sub_of_le hsn
  have hk1 : s.1 + k ≤ N := by omega
  have hk2 : s.1 + (k + 1) ≤ N := by omega
  have hidx : (⟨s.1 + k, by omega⟩ : Fin N) = n := Fin.ext hk_val
  have heq1 : (⟨s.1 + k, Nat.lt_succ_of_le hk1⟩ : Fin (N + 1)) = n.castSucc :=
    congrArg Fin.castSucc hidx
  have heq2 : (⟨s.1 + (k + 1), Nat.lt_succ_of_le hk2⟩ : Fin (N + 1)) = n.succ :=
    congrArg Fin.succ hidx
  rw [cascadeState_eq_cast f x s y₀ n.succ _ hk2 heq2,
    cascadeState_eq_cast f x s y₀ n.castSucc hsn hk1 heq1, cascadeStep_succ]
  exact eqRec_fin_succ hidx (cascadeStep f x s y₀ k hk1)

/-- Semigroup (composition) law for cascade evaluation: advancing from `s` to `m` and then from
`m` to `r` coincides with advancing directly from `s` to `r`. -/
theorem cascadeState_trans (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) {s m r : Fin (N + 1)} (hsm : s ≤ m) (hmr : m ≤ r) (y₀ : Y s) :
    cascadeState f x m (cascadeState f x s y₀ m hsm) r hmr =
      cascadeState f x s y₀ r (le_trans hsm hmr) := by
  induction r using Fin.induction with
  | zero =>
    have hm0 : m = 0 := Fin.le_zero_iff.mp hmr
    subst hm0
    have hs0 : s = 0 := Fin.le_zero_iff.mp hsm
    subst hs0
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmr with rfl | hlt
    · simp
    · have hmn : m ≤ n.castSucc := by
        change m.1 ≤ n.1
        have : m.1 < n.1 + 1 := hlt
        omega
      have hsn : s ≤ n.castSucc := le_trans hsm hmn
      rw [cascadeState_succ f x m _ n hmn, cascadeState_succ f x s _ n hsn, ih hmn]

theorem cascadeState_congr_input (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    {x₁ x₂ : ∀ n : Fin N, X n} (s : Fin (N + 1)) (y₀ : Y s) (m : Fin (N + 1)) (hsm : s ≤ m)
    (hcongr : ∀ n : Fin N, s.1 ≤ n.1 → n.1 < m.1 → x₁ n = x₂ n) :
    cascadeState f x₁ s y₀ m hsm = cascadeState f x₂ s y₀ m hsm := by
  unfold cascadeState
  exact eqRec_congr_arg _ (cascadeStep_congr_input f s y₀ (m.1 - s.1) _
    (fun n hlo hhi ↦ hcongr n hlo (by omega)))

theorem cascadeState_mem (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (Yset : ∀ m : Fin (N + 1), Set (Y m)) (Xset : ∀ n : Fin N, Set (X n))
    (hf : ∀ (n : Fin N) (w : Y n.castSucc) (u : X n),
      w ∈ Yset n.castSucc → u ∈ Xset n → f n w u ∈ Yset n.succ)
    {x : ∀ n : Fin N, X n} (hx : ∀ n, x n ∈ Xset n)
    (s : Fin (N + 1)) {y₀ : Y s} (hy₀ : y₀ ∈ Yset s) (m : Fin (N + 1)) (hsm : s ≤ m) :
    cascadeState f x s y₀ m hsm ∈ Yset m := by
  unfold cascadeState
  exact eqRec_mem (S := Yset) _ (cascadeStep_mem f Yset Xset hf hx s hy₀ (m.1 - s.1) _)

/-- Final-stage output of an `N`-stage cascade process started from an intermediate stage `s` with
observed state `y₀ : Y s`. -/
def cascadeFinal (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) : Y (Fin.last N) :=
  cascadeState f x s y₀ (Fin.last N) (Fin.le_last s)

theorem cascadeFinal_def (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Y s) :
    cascadeFinal f x s y₀ = cascadeState f x s y₀ (Fin.last N) (Fin.le_last s) := by rfl

theorem cascadeFinal_congr_input (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    {x₁ x₂ : ∀ n : Fin N, X n} (s : Fin (N + 1)) (y₀ : Y s)
    (hcongr : ∀ n : Fin N, s.1 ≤ n.1 → x₁ n = x₂ n) :
    cascadeFinal f x₁ s y₀ = cascadeFinal f x₂ s y₀ :=
  cascadeState_congr_input f s y₀ (Fin.last N) (Fin.le_last s) (fun n hlo _ ↦ hcongr n hlo)

theorem cascadeFinal_mem (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (Yset : ∀ m : Fin (N + 1), Set (Y m)) (Xset : ∀ n : Fin N, Set (X n))
    (hf : ∀ (n : Fin N) (w : Y n.castSucc) (u : X n),
      w ∈ Yset n.castSucc → u ∈ Xset n → f n w u ∈ Yset n.succ)
    {x : ∀ n : Fin N, X n} (hx : ∀ n, x n ∈ Xset n)
    (s : Fin (N + 1)) {y₀ : Y s} (hy₀ : y₀ ∈ Yset s) :
    cascadeFinal f x s y₀ ∈ Yset (Fin.last N) :=
  cascadeState_mem f Yset Xset hf hx s hy₀ (Fin.last N) (Fin.le_last s)

/-- End-to-end output of an `N`-stage cascade process starting from stage `0` with initial state
`y₀ : Y 0`. -/
def cascadeOutput (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (y₀ : Y 0) (x : ∀ n : Fin N, X n) : Y (Fin.last N) :=
  cascadeFinal f x 0 y₀

theorem cascadeOutput_def (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (y₀ : Y 0) (x : ∀ n : Fin N, X n) :
    cascadeOutput f y₀ x = cascadeFinal f x 0 y₀ := by rfl

theorem cascadeOutput_eq_cascadeFinal (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (y₀ : Y 0) (x : ∀ n : Fin N, X n) (m : Fin (N + 1)) :
    cascadeOutput f y₀ x = cascadeFinal f x m (cascadeState f x 0 y₀ m (Fin.zero_le m)) := by
  rw [cascadeOutput_def, cascadeFinal_def, cascadeFinal_def, cascadeState_trans]

/-- Stage transition family with additive stage-wise perturbation `ε`. -/
def perturbedStage [∀ n : Fin N, Add (Y n.succ)]
    (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (ε : ∀ n : Fin N, Y n.succ) :
    ∀ n : Fin N, Y n.castSucc → X n → Y n.succ :=
  fun n w u ↦ f n w u + ε n

@[simp]
theorem perturbedStage_apply [∀ n : Fin N, Add (Y n.succ)]
    (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ)
    (ε : ∀ n : Fin N, Y n.succ) (n : Fin N) (w : Y n.castSucc) (u : X n) :
    perturbedStage f ε n w u = f n w u + ε n := by rfl

@[simp]
theorem perturbedStage_zero [∀ n : Fin N, AddMonoid (Y n.succ)]
    (f : ∀ n : Fin N, Y n.castSucc → X n → Y n.succ) :
    perturbedStage f (fun _ ↦ 0) = f := by
  funext n w u
  simp [perturbedStage]

end CascadeEval

/-! ### Recursive Lipschitz-propagated surrogate standard deviations -/

section PropagatedStd

variable {N : ℕ} {M : Fin (N + 1) → ℕ} {X : Fin N → Type*}

/-- Step-count recursion for the Lipschitz-propagated surrogate standard deviation
$\tilde{\sigma}^{(s + k)}$ along a vector-valued cascade surrogate with mean maps `μ`,
stage standard deviation maps `σ`, and $\ell_1$-Lipschitz constant `L`. -/
def cascadePropStdStep
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ) :
    (k : ℕ) → (hk : s.1 + k ≤ N) → (Fin (M ⟨s.1 + k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _ => 0
  | k + 1, hk =>
    have hk' : s.1 + k < N := by omega
    let prevMu : Fin (M (⟨s.1 + k, hk'⟩ : Fin N).castSucc) → ℝ :=
      cascadeStep (Y := fun r ↦ Fin (M r) → ℝ) μ x s y₀ k (le_of_lt hk')
    let prevSig := cascadePropStdStep μ σ L x s y₀ k (le_of_lt hk')
    fun j ↦ σ ⟨s.1 + k, hk'⟩ prevMu (x ⟨s.1 + k, hk'⟩) j + L * ∑ u, prevSig u

@[simp]
theorem cascadePropStdStep_zero
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (hk : s.1 + 0 ≤ N) :
    cascadePropStdStep μ σ L x s y₀ 0 hk = 0 := by rfl

@[simp]
theorem cascadePropStdStep_succ
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (k : ℕ) (hk : s.1 + (k + 1) ≤ N) (j : Fin (M ⟨s.1 + (k + 1), Nat.lt_succ_of_le hk⟩)) :
    cascadePropStdStep μ σ L x s y₀ (k + 1) hk j =
      σ ⟨s.1 + k, by omega⟩
        (cascadeStep (Y := fun r ↦ Fin (M r) → ℝ) μ x s y₀ k (by omega))
        (x ⟨s.1 + k, by omega⟩) j +
        L * ∑ u, cascadePropStdStep μ σ L x s y₀ k (by omega) u := by rfl

theorem cascadePropStdStep_one
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (hk : s.1 + 1 ≤ N) (j : Fin (M ⟨s.1 + 1, Nat.lt_succ_of_le hk⟩)) :
    cascadePropStdStep μ σ L x s y₀ 1 hk j = σ ⟨s.1, by omega⟩ y₀ (x ⟨s.1, by omega⟩) j := by
  simp [cascadePropStdStep_succ, cascadePropStdStep_zero, cascadeStep_zero]

theorem cascadePropStdStep_nonneg
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (hσ : ∀ n w u j, 0 ≤ σ n w u j) {L : ℝ} (hL : 0 ≤ L)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ) :
    ∀ (k : ℕ) (hk : s.1 + k ≤ N) (j : Fin (M ⟨s.1 + k, Nat.lt_succ_of_le hk⟩)),
      0 ≤ cascadePropStdStep μ σ L x s y₀ k hk j
  | 0, _, _ => by
    rw [cascadePropStdStep_zero]
    exact le_rfl
  | k + 1, hk, j => by
    rw [cascadePropStdStep_succ]
    refine add_nonneg (hσ _ _ _ _) (mul_nonneg hL (Finset.sum_nonneg fun u _ ↦ ?_))
    exact cascadePropStdStep_nonneg μ σ hσ hL x s y₀ k (by omega) u

theorem cascadePropStdStep_congr_input
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) {x₁ x₂ : ∀ n : Fin N, X n} (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ) :
    ∀ (k : ℕ) (hk : s.1 + k ≤ N),
      (∀ n : Fin N, s.1 ≤ n.1 → n.1 < s.1 + k → x₁ n = x₂ n) →
      cascadePropStdStep μ σ L x₁ s y₀ k hk = cascadePropStdStep μ σ L x₂ s y₀ k hk
  | 0, _, _ => rfl
  | k + 1, hk, hcongr => by
    have hk' : s.1 + k < N := by omega
    funext j
    have ihSig := cascadePropStdStep_congr_input μ σ L s y₀ k (le_of_lt hk')
      (fun n hlo hhi ↦ hcongr n hlo (by omega))
    have ihMu := cascadeStep_congr_input (Y := fun r ↦ Fin (M r) → ℝ) μ s y₀ k (le_of_lt hk')
      (fun n hlo hhi ↦ hcongr n hlo (by omega))
    have hcur : x₁ ⟨s.1 + k, hk'⟩ = x₂ ⟨s.1 + k, hk'⟩ :=
      hcongr ⟨s.1 + k, hk'⟩ (Nat.le_add_right _ _) (Nat.lt_succ_self _)
    simp only [cascadePropStdStep_succ, ihSig, ihMu, hcur]

/-- Propagated surrogate standard deviation at stage `m ≥ s` given initial state `y₀` at `s`. -/
def cascadePropStd
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (m : Fin (N + 1)) (hsm : s ≤ m) : Fin (M m) → ℝ :=
  have hk : s.1 + (m.1 - s.1) ≤ N := by
    have hm : m.1 ≤ N := Nat.le_of_lt_succ m.2
    omega
  have heq : (⟨s.1 + (m.1 - s.1), Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = m :=
    Fin.ext (Nat.add_sub_of_le hsm)
  heq ▸ cascadePropStdStep μ σ L x s y₀ (m.1 - s.1) hk

private theorem cascadePropStd_eq_cast
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (m : Fin (N + 1)) (hsm : s ≤ m) {k : ℕ} (hk : s.1 + k ≤ N)
    (heq : (⟨s.1 + k, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = m) :
    cascadePropStd μ σ L x s y₀ m hsm = heq ▸ cascadePropStdStep μ σ L x s y₀ k hk := by
  have hk_eq : m.1 - s.1 = k := by
    have hval : s.1 + k = m.1 := congrArg Fin.val heq
    omega
  unfold cascadePropStd
  subst hk_eq
  rfl

@[simp]
theorem cascadePropStd_self
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ) :
    cascadePropStd μ σ L x s y₀ s le_rfl = 0 := by
  have hk0 : s.1 + 0 ≤ N := Nat.le_of_lt_succ s.2
  have heq0 : (⟨s.1 + 0, Nat.lt_succ_of_le hk0⟩ : Fin (N + 1)) = s := Fin.ext (Nat.add_zero _)
  rw [cascadePropStd_eq_cast μ σ L x s y₀ s le_rfl hk0 heq0]
  rfl

private theorem eqRec_propStd_succ
    {σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ)}
    {L : ℝ} {x : ∀ n : Fin N, X n} {a b : Fin N} (hab : a = b)
    (vMu vSig : Fin (M a.castSucc) → ℝ) (j : Fin (M b.succ)) :
    (congrArg Fin.succ hab ▸
      (fun j' ↦ σ a vMu (x a) j' + L * ∑ u, vSig u) : Fin (M b.succ) → ℝ) j =
      σ b (congrArg Fin.castSucc hab ▸ vMu) (x b) j +
        L * ∑ u, (congrArg Fin.castSucc hab ▸ vSig : Fin (M b.castSucc) → ℝ) u := by
  subst hab
  rfl

theorem cascadePropStd_succ
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (n : Fin N) (hsn : s ≤ n.castSucc) (j : Fin (M n.succ)) :
    cascadePropStd μ σ L x s y₀ n.succ (le_trans hsn (Fin.le_of_lt n.castSucc_lt_succ)) j =
      σ n (cascadeState (Y := fun r ↦ Fin (M r) → ℝ) μ x s y₀ n.castSucc hsn) (x n) j +
        L * ∑ u, cascadePropStd μ σ L x s y₀ n.castSucc hsn u := by
  set k := n.1 - s.1
  have hk_val : s.1 + k = n.1 := Nat.add_sub_of_le hsn
  have hk1 : s.1 + k ≤ N := by omega
  have hk2 : s.1 + (k + 1) ≤ N := by omega
  have hidx : (⟨s.1 + k, by omega⟩ : Fin N) = n := Fin.ext hk_val
  have heq1 : (⟨s.1 + k, Nat.lt_succ_of_le hk1⟩ : Fin (N + 1)) = n.castSucc :=
    congrArg Fin.castSucc hidx
  have heq2 : (⟨s.1 + (k + 1), Nat.lt_succ_of_le hk2⟩ : Fin (N + 1)) = n.succ :=
    congrArg Fin.succ hidx
  rw [cascadePropStd_eq_cast μ σ L x s y₀ n.succ _ hk2 heq2,
    cascadePropStd_eq_cast μ σ L x s y₀ n.castSucc hsn hk1 heq1,
    cascadeState_eq_cast (Y := fun r ↦ Fin (M r) → ℝ) μ x s y₀ n.castSucc hsn hk1 heq1]
  have hstep : cascadePropStdStep μ σ L x s y₀ (k + 1) hk2 =
      fun j' ↦ σ ⟨s.1 + k, by omega⟩
        (cascadeStep (Y := fun r ↦ Fin (M r) → ℝ) μ x s y₀ k hk1)
        (x ⟨s.1 + k, by omega⟩) j' + L * ∑ u, cascadePropStdStep μ σ L x s y₀ k hk1 u :=
    funext fun j' ↦ cascadePropStdStep_succ μ σ L x s y₀ k hk2 j'
  rw [hstep]
  exact eqRec_propStd_succ hidx _ _ j

theorem cascadePropStd_nonneg
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (hσ : ∀ n w u j, 0 ≤ σ n w u j) {L : ℝ} (hL : 0 ≤ L)
    (x : ∀ n : Fin N, X n) (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (m : Fin (N + 1)) (hsm : s ≤ m) (j : Fin (M m)) :
    0 ≤ cascadePropStd μ σ L x s y₀ m hsm j := by
  unfold cascadePropStd
  exact eqRec_nonneg _ (cascadePropStdStep_nonneg μ σ hσ hL x s y₀ (m.1 - s.1) _) j

theorem cascadePropStd_congr_input
    (μ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (σ : ∀ n : Fin N, (Fin (M n.castSucc) → ℝ) → X n → (Fin (M n.succ) → ℝ))
    (L : ℝ) {x₁ x₂ : ∀ n : Fin N, X n} (s : Fin (N + 1)) (y₀ : Fin (M s) → ℝ)
    (m : Fin (N + 1)) (hsm : s ≤ m)
    (hcongr : ∀ n : Fin N, s.1 ≤ n.1 → n.1 < m.1 → x₁ n = x₂ n) :
    cascadePropStd μ σ L x₁ s y₀ m hsm = cascadePropStd μ σ L x₂ s y₀ m hsm := by
  unfold cascadePropStd
  exact eqRec_congr_arg (P := fun r ↦ Fin (M r) → ℝ) _
    (cascadePropStdStep_congr_input μ σ L s y₀ (m.1 - s.1) _
      (fun n hlo hhi ↦ hcongr n hlo (by omega)))

end PropagatedStd

/-! ### Non-triviality and sharpness witnesses -/

/-- Concrete non-degenerate 2-stage vector-output cascade witness (`M = (1, 2, 1)`): stage 1
produces a 2-vector `(x₀ + 1, 2 x₀)`, stage 2 combines both components nonlinearly with `x₁`,
and the semigroup law holds strictly. -/
theorem exists_cascadeState_nontrivial_witness :
    ∃ (f : ∀ n : Fin 2,
        (Fin (match n.castSucc.1 with | 1 => 2 | _ => 1) → ℝ) → ℝ →
          (Fin (match n.succ.1 with | 1 => 2 | _ => 1) → ℝ))
      (x : Fin 2 → ℝ),
      cascadeOutput (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
        f 0 x ⟨0, by decide⟩ = 9 ∧
      cascadeFinal (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ) f x 1
        (cascadeState (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
          f x 0 0 1 (by decide)) ⟨0, by decide⟩ =
        cascadeOutput (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
          f 0 x ⟨0, by decide⟩ := by
  let f : ∀ n : Fin 2,
      (Fin (match n.castSucc.1 with | 1 => 2 | _ => 1) → ℝ) → ℝ →
        (Fin (match n.succ.1 with | 1 => 2 | _ => 1) → ℝ) := fun n ↦
    match n with
    | ⟨0, _⟩ => fun w u ↦ ![w ⟨0, Nat.zero_lt_one⟩ + u + 1, 2 * u]
    | ⟨1, _⟩ => fun w u ↦ ![w ⟨0, Nat.zero_lt_two⟩ ^ 2 + w ⟨1, Nat.one_lt_two⟩ + u]
  let x : Fin 2 → ℝ := ![1, 3]
  refine ⟨f, x, ?_,
    congrFun (cascadeOutput_eq_cascadeFinal
      (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ) f 0 x 1).symm
      ⟨0, by decide⟩⟩
  have h1 : cascadeState (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
      f x 0 0 (1 : Fin 2).castSucc (by decide) = ![2, 2] := by
    change cascadeState (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
      f x 0 0 (0 : Fin 2).succ (by decide) = ![2, 2]
    rw [cascadeState_succ (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
      f x 0 0 0 le_rfl]
    simp only [Fin.castSucc_zero, cascadeState_self]
    funext i
    fin_cases i <;> norm_num [f, x]
  rw [cascadeOutput_eq_cascadeFinal
    (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ) f 0 x (1 : Fin 2).castSucc,
    h1, cascadeFinal_def]
  change cascadeState (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
      f x (1 : Fin 2).castSucc ![2, 2] (1 : Fin 2).succ (by decide) ⟨0, by decide⟩ = 9
  rw [cascadeState_succ (Y := fun r : Fin 3 ↦ Fin (match r.1 with | 1 => 2 | _ => 1) → ℝ)
    f x (1 : Fin 2).castSucc ![2, 2] 1 le_rfl, cascadeState_self]
  norm_num [f, x]

/-- Concrete 2-stage witness illustrating strict multiplicative amplification in
`cascadePropStd`: two intermediate coordinates with stage-1 stds `1/2` and `1/4` amplify via
Lipschitz constant `L = 2` to final propagated std `1 + 2 * (1/2 + 1/4) = 5/2 > 1`. -/
theorem exists_cascadePropStd_strict_amplification_witness :
    ∃ (μ σ : ∀ n : Fin 2,
        (Fin (match n.castSucc.1 with | 1 => 2 | _ => 1) → ℝ) → Unit →
          (Fin (match n.succ.1 with | 1 => 2 | _ => 1) → ℝ)),
      cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
        μ σ 2 (fun _ ↦ ()) 0 0 (Fin.last 2) (Fin.zero_le _) ⟨0, by decide⟩ = 5 / 2 ∧
      (1 : ℝ) < cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
        μ σ 2 (fun _ ↦ ()) 0 0 (Fin.last 2) (Fin.zero_le _) ⟨0, by decide⟩ := by
  let μ : ∀ n : Fin 2,
      (Fin (match n.castSucc.1 with | 1 => 2 | _ => 1) → ℝ) → Unit →
        (Fin (match n.succ.1 with | 1 => 2 | _ => 1) → ℝ) := fun _ _ _ ↦ 0
  let σ : ∀ n : Fin 2,
      (Fin (match n.castSucc.1 with | 1 => 2 | _ => 1) → ℝ) → Unit →
        (Fin (match n.succ.1 with | 1 => 2 | _ => 1) → ℝ) := fun n ↦
    match n with
    | ⟨0, _⟩ => fun _ _ ↦ ![1 / 2, 1 / 4]
    | ⟨1, _⟩ => fun _ _ ↦ ![1]
  have h1 : cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 (fun _ ↦ ()) 0 0 (1 : Fin 2).castSucc (by decide) = ![1 / 2, 1 / 4] := by
    change cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 (fun _ ↦ ()) 0 0 (0 : Fin 2).succ (by decide) = ![1 / 2, 1 / 4]
    funext j
    rw [cascadePropStd_succ (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 _ 0 0 0 le_rfl j]
    simp only [Fin.castSucc_zero, cascadePropStd_self]
    fin_cases j <;> norm_num [σ]
  have h2 : cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 (fun _ ↦ ()) 0 0 (Fin.last 2) (Fin.zero_le _) ⟨0, by decide⟩ = 5 / 2 := by
    change cascadePropStd (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 (fun _ ↦ ()) 0 0 (1 : Fin 2).succ (by decide) ⟨0, by decide⟩ = 5 / 2
    rw [cascadePropStd_succ (M := fun r : Fin 3 ↦ match r.1 with | 1 => 2 | _ => 1)
      μ σ 2 _ 0 0 1 (by decide) ⟨0, by decide⟩, h1]
    simp only [σ]
    change (1 : ℝ) + 2 * ∑ u : Fin 2, ![1 / 2, 1 / 4] u = 5 / 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨μ, σ, h2, by linarith⟩

/-- Sharpness of `0 ≤ L` in `boxClamp_mem_Icc`: when `L < 0`, the interval `[-L, L]` is empty
and `boxClamp L a` does not belong to it. -/
theorem exists_boxClamp_not_mem_of_neg_bound :
    ∃ (L a : ℝ), L < 0 ∧ boxClamp L a ∉ Set.Icc (-L) L :=
  ⟨-1, 0, by norm_num, fun h ↦ by linarith [h.1, h.2]⟩

end

end ProbabilityTheory
