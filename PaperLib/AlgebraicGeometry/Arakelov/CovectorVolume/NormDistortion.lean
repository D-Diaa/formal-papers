module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Order.Basic

/-!
# $L^2$-vs-Supremum Norm Distortion on Euclidean Lattices and Tower Volume Invariance

In Arakelov geometry, Gillet and Soulé's proof of the arithmetic Hilbert–Samuel theorem
(Gillet–Soulé, *An arithmetic Riemann–Roch theorem*, Invent. Math. **110** (1992), 473–543,
Theorem 2, Step 2) compares the logarithm of the cardinality of global integral sections bounded
in the supremum norm with the logarithmic covolume of the $L^2$ Hermitian lattice via Gromov's
$L^2$-versus-supremum comparison. Across a graded projective tower of relative dimension $d$, the
rank grows as $O(k^d)$ while the Banach–Mazur distortion between the $L^2$ norm and the supremum
norm grows subexponentially in $k$, so the distortion error vanishes after normalization by
$(d + 1)! / k^{d + 1}$.

## Main declarations

- `l2LatticeNorm`, `infLatticeNorm`, `l1LatticeNorm`: weighted lattice norms on `ι → ℤ`, satisfying
  `infLatticeNorm w c ≤ l2LatticeNorm w c ≤ √|ι| * infLatticeNorm w c`.
- `infBallFinset`, `covolLog`, `infBallFinset_mem_iff`, `infBallFinset_card`: explicit $\ell^\infty$
  lattice ball `Finset`, negative logarithmic covolume, and product cardinality formula.
- `distortedBallFinset`, `distortedBallFinset_mem_iff`, `infBallFinset_subset_distortedBallFinset`,
  `distortedBallFinset_subset_infBallFinset`, `distortedBallFinset_log_card_bounds`: distorted gauge
  ball `Finset`, sandwich inclusions, and quantitative log-cardinality bounds.
- `tendsto_logCard_of_subexp_distortion`, `tendsto_logCard_of_poly_distortion`: master
  subexponential tower squeeze theorem and polynomial-distortion corollary.
- `distortedBallFinset_tendsto_uniform_l1`, `distortedBallFinset_tendsto_graded_inf`,
  `distortedBallFinset_simplex_exp_strict_shift`: non-isomorphic concrete graded tower limits and
  exponential-distortion sharpness disproof.

## Source correspondence

- Gillet and Soulé, *An arithmetic Riemann–Roch theorem*, Invent. Math. **110** (1992), Theorem 2,
  Step 2 ($L^2$-vs-supremum lattice point counting and Gromov distortion).
- Subsection `\label{subsec:arakelov-covector-norm-distortion}`:
  `\label{def:covector-lattice-norms}`, `\label{prop:covector-lattice-norm-comparison}`,
  `\label{def:covector-inf-ball-covol}`, `\label{prop:covector-inf-ball-card}`,
  `\label{def:covector-distorted-ball}`, `\label{thm:covector-distorted-ball-bounds}`,
  `\label{thm:covector-subexp-tower-squeeze}`, `\label{cor:covector-poly-distortion-tower}`,
  `\label{thm:covector-concrete-towers}`, `\label{thm:covector-exp-distortion-sharpness}`.
-/

@[expose] public section

open scoped BigOperators Topology

namespace AlgebraicGeometry.Arakelov.CovectorVolume

/-! ### 1. Weighted $\ell^2$, $\ell^\infty$, and $\ell^1$ Lattice Norms -/

section LatticeNorms

variable {ι : Type*} [Fintype ι]

/-- Weighted Euclidean $\ell^2$ norm $\bigl(\sum_i (c_i w_i)^2\bigr)^{1/2}$ on `ι → ℤ`. -/
noncomputable def l2LatticeNorm (w : ι → ℝ) (c : ι → ℤ) : ℝ :=
  Real.sqrt (∑ i, ((c i : ℝ) * w i) ^ 2)

/-- Definitional unfolding of `l2LatticeNorm`. -/
theorem l2LatticeNorm_def (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNorm w c = Real.sqrt (∑ i, ((c i : ℝ) * w i) ^ 2) := rfl

@[scoped simp] theorem l2LatticeNorm_zero (w : ι → ℝ) : l2LatticeNorm w 0 = 0 := by
  simp [l2LatticeNorm]

@[scoped simp] theorem l2LatticeNorm_neg (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNorm w (-c) = l2LatticeNorm w c := by simp [l2LatticeNorm]

/-- Nonnegativity of `l2LatticeNorm`. -/
theorem l2LatticeNorm_nonneg (w : ι → ℝ) (c : ι → ℤ) : 0 ≤ l2LatticeNorm w c := Real.sqrt_nonneg _

/-- Squaring `l2LatticeNorm w c` recovers the sum of squared weighted coordinates. -/
theorem l2LatticeNorm_sq (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNorm w c ^ 2 = ∑ i, ((c i : ℝ) * w i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Integer scalar homogeneity of `l2LatticeNorm`. -/
theorem l2LatticeNorm_smul_int (a : ℤ) (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNorm w (a • c) = |(a : ℝ)| * l2LatticeNorm w c := by
  rw [l2LatticeNorm_def, l2LatticeNorm_def]
  have hsum : (∑ i, ((((a • c) i : ℤ) : ℝ) * w i) ^ 2) =
      (a : ℝ) ^ 2 * ∑ i, ((c i : ℝ) * w i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg (a : ℝ)), Real.sqrt_sq_eq_abs]

/-- Nonnegative rescaling of weights scales `l2LatticeNorm` homogeneously. -/
theorem l2LatticeNorm_scale_weight {r : ℝ} (hr : 0 ≤ r) (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNorm (fun i ↦ r * w i) c = r * l2LatticeNorm w c := by
  rw [l2LatticeNorm_def, l2LatticeNorm_def]
  have hsum : (∑ i, ((c i : ℝ) * (r * w i)) ^ 2) = r ^ 2 * ∑ i, ((c i : ℝ) * w i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Monotonicity of `l2LatticeNorm` with respect to nonnegative coordinate weights. -/
theorem l2LatticeNorm_mono_weight {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) (c : ι → ℤ) :
    l2LatticeNorm w₁ c ≤ l2LatticeNorm w₂ c := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow, mul_pow, ← sq_abs (c i : ℝ), ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hw₁ i))
    (mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)) 2

private lemma sum_mul_le_sqrt_mul_sqrt (a b : ι → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  let A := Real.sqrt (∑ i, a i ^ 2)
  let B := Real.sqrt (∑ i, b i ^ 2)
  by_cases hAB : A * B = 0
  · rcases mul_eq_zero.mp hAB with hA | hB
    · have hAsq0 : ∑ i, a i ^ 2 = 0 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
        change A ^ 2 = 0
        rw [hA]
        ring
      have ha0 : ∀ i, a i = 0 := fun i ↦ pow_eq_zero_iff two_ne_zero |>.mp <|
        le_antisymm ((Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun j _ ↦ sq_nonneg (a j))
          (Finset.mem_univ i)).trans_eq hAsq0) (sq_nonneg (a i))
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i, zero_mul], hAB]
    · have hBsq0 : ∑ i, b i ^ 2 = 0 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i))]
        change B ^ 2 = 0
        rw [hB]
        ring
      have hb0 : ∀ i, b i = 0 := fun i ↦ pow_eq_zero_iff two_ne_zero |>.mp <|
        le_antisymm ((Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun j _ ↦ sq_nonneg (b j))
          (Finset.mem_univ i)).trans_eq hBsq0) (sq_nonneg (b i))
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [hb0 i, mul_zero], hAB]
  · have hABpos : 0 < A * B :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
    have hAsq : A ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))
    have hBsq : B ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i))
    have hquad : 0 ≤ ∑ i, (B * a i - A * b i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ i, (B * a i - A * b i) ^ 2) =
        B ^ 2 * (∑ i, a i ^ 2) + A ^ 2 * (∑ i, b i ^ 2) - (2 * (A * B)) * ∑ i, a i * b i := by
      have hpt : ∀ i, (B * a i - A * b i) ^ 2 =
          B ^ 2 * a i ^ 2 + A ^ 2 * b i ^ 2 - (2 * (A * B)) * (a i * b i) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ← hAsq, ← hBsq] at hquad
    have hmul : (2 * (A * B)) * ∑ i, a i * b i ≤ (2 * (A * B)) * (A * B) := by nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Minkowski triangle inequality for `l2LatticeNorm`. -/
theorem l2LatticeNorm_add_le (w : ι → ℝ) (c d : ι → ℤ) :
    l2LatticeNorm w (c + d) ≤ l2LatticeNorm w c + l2LatticeNorm w d := by
  rw [← Real.sqrt_sq (add_nonneg (l2LatticeNorm_nonneg w c) (l2LatticeNorm_nonneg w d)),
    l2LatticeNorm_def]
  apply Real.sqrt_le_sqrt
  have hexp : (∑ i, ((((c + d) i : ℤ) : ℝ) * w i) ^ 2) =
      (∑ i, ((c i : ℝ) * w i) ^ 2) + 2 * (∑ i, ((c i : ℝ) * w i) * ((d i : ℝ) * w i)) +
        (∑ i, ((d i : ℝ) * w i) ^ 2) := by
    have hpt : ∀ i, ((((c + d) i : ℤ) : ℝ) * w i) ^ 2 =
        ((c i : ℝ) * w i) ^ 2 + 2 * (((c i : ℝ) * w i) * ((d i : ℝ) * w i)) +
          ((d i : ℝ) * w i) ^ 2 := fun i ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := sum_mul_le_sqrt_mul_sqrt (fun i ↦ (c i : ℝ) * w i) (fun i ↦ (d i : ℝ) * w i)
  rw [← l2LatticeNorm_def, ← l2LatticeNorm_def] at hcs
  have hrhs : (l2LatticeNorm w c + l2LatticeNorm w d) ^ 2 =
      l2LatticeNorm w c ^ 2 + 2 * (l2LatticeNorm w c * l2LatticeNorm w d) +
        l2LatticeNorm w d ^ 2 := by ring
  rw [hexp, hrhs, l2LatticeNorm_sq, l2LatticeNorm_sq]
  linarith [hcs]

/-- Weighted $\ell^\infty$ lattice norm $\max_i \lvert c_i \rvert w_i$, folded with base `0` so it
remains nonnegative and total even when `ι` is empty. -/
noncomputable def infLatticeNorm (w : ι → ℝ) (c : ι → ℤ) : ℝ :=
  Finset.fold max 0 (fun i ↦ |(c i : ℝ)| * w i) Finset.univ

/-- Definitional unfolding of `infLatticeNorm`. -/
theorem infLatticeNorm_def (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm w c = Finset.fold max 0 (fun i ↦ |(c i : ℝ)| * w i) Finset.univ := rfl

/-- Nonnegativity of `infLatticeNorm`. -/
theorem infLatticeNorm_nonneg (w : ι → ℝ) (c : ι → ℤ) : 0 ≤ infLatticeNorm w c := by
  rw [infLatticeNorm_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Each weighted coordinate magnitude $\lvert c_i \rvert w_i$ is at most `infLatticeNorm w c`. -/
theorem infLatticeNorm_coord_le (w : ι → ℝ) (c : ι → ℤ) (i : ι) :
    |(c i : ℝ)| * w i ≤ infLatticeNorm w c := by
  rw [infLatticeNorm_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

@[scoped simp] theorem infLatticeNorm_zero (w : ι → ℝ) : infLatticeNorm w 0 = 0 := by
  refine le_antisymm ?_ (infLatticeNorm_nonneg w 0)
  rw [infLatticeNorm_def, Finset.fold_max_le]
  exact ⟨le_rfl, fun _ _ ↦ by simp⟩

@[scoped simp] theorem infLatticeNorm_neg (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm w (-c) = infLatticeNorm w c := by simp [infLatticeNorm]

/-- Exact upper-bound characterization of `infLatticeNorm` for arbitrary real thresholds `R`. -/
theorem infLatticeNorm_le_iff_nonneg_and (w : ι → ℝ) (c : ι → ℤ) (R : ℝ) :
    infLatticeNorm w c ≤ R ↔ 0 ≤ R ∧ ∀ i, |(c i : ℝ)| * w i ≤ R := by
  rw [infLatticeNorm_def, Finset.fold_max_le]
  simp

/-- For `0 ≤ R`, `infLatticeNorm w c ≤ R` holds iff `|(c i : ℝ)| * w i ≤ R` for all `i`. -/
theorem infLatticeNorm_le_iff {R : ℝ} (hR : 0 ≤ R) (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm w c ≤ R ↔ ∀ i, |(c i : ℝ)| * w i ≤ R := by
  rw [infLatticeNorm_le_iff_nonneg_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

/-- Integer scalar homogeneity of `infLatticeNorm`. -/
theorem infLatticeNorm_smul_int (a : ℤ) (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm w (a • c) = |(a : ℝ)| * infLatticeNorm w c := by
  apply le_antisymm
  · rw [infLatticeNorm_le_iff (mul_nonneg (abs_nonneg _) (infLatticeNorm_nonneg w c))]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (infLatticeNorm_coord_le w c i) (abs_nonneg _)
  · by_cases ha : a = 0
    · subst ha
      simp
    · have hapos : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
      rw [← le_div_iff₀' hapos,
        infLatticeNorm_le_iff (div_nonneg (infLatticeNorm_nonneg w (a • c)) hapos.le)]
      intro i
      rw [le_div_iff₀' hapos, ← mul_assoc, ← abs_mul, ← Int.cast_mul]
      exact infLatticeNorm_coord_le w (a • c) i

/-- Nonnegative rescaling of weights scales `infLatticeNorm` homogeneously. -/
theorem infLatticeNorm_scale_weight {r : ℝ} (hr : 0 ≤ r) (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm (fun i ↦ r * w i) c = r * infLatticeNorm w c := by
  apply le_antisymm
  · rw [infLatticeNorm_le_iff (mul_nonneg hr (infLatticeNorm_nonneg w c))]
    intro i
    rw [show |(c i : ℝ)| * (r * w i) = r * (|(c i : ℝ)| * w i) by ring]
    exact mul_le_mul_of_nonneg_left (infLatticeNorm_coord_le w c i) hr
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp [infLatticeNorm_nonneg]
    · rw [← le_div_iff₀' hrpos,
        infLatticeNorm_le_iff (div_nonneg (infLatticeNorm_nonneg _ c) hrpos.le)]
      intro i
      rw [le_div_iff₀' hrpos, show r * (|(c i : ℝ)| * w i) = |(c i : ℝ)| * (r * w i) by ring]
      exact infLatticeNorm_coord_le (fun j ↦ r * w j) c i

/-- Triangle inequality for `infLatticeNorm` under nonnegative weights. -/
theorem infLatticeNorm_add_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c d : ι → ℤ) :
    infLatticeNorm w (c + d) ≤ infLatticeNorm w c + infLatticeNorm w d := by
  rw [infLatticeNorm_le_iff (add_nonneg (infLatticeNorm_nonneg w c) (infLatticeNorm_nonneg w d))]
  intro i
  simp only [Pi.add_apply, Int.cast_add]
  calc
    |(c i : ℝ) + (d i : ℝ)| * w i ≤ (|(c i : ℝ)| + |(d i : ℝ)|) * w i :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw i)
    _ = |(c i : ℝ)| * w i + |(d i : ℝ)| * w i := add_mul _ _ _
    _ ≤ infLatticeNorm w c + infLatticeNorm w d :=
      add_le_add (infLatticeNorm_coord_le w c i) (infLatticeNorm_coord_le w d i)

/-- Every weighted $\ell^\infty$ lattice norm is bounded above by the weighted $\ell^2$ norm. -/
theorem infLatticeNorm_le_l2LatticeNorm (w : ι → ℝ) (c : ι → ℤ) :
    infLatticeNorm w c ≤ l2LatticeNorm w c := by
  rw [infLatticeNorm_le_iff (l2LatticeNorm_nonneg w c)]
  intro i
  rw [l2LatticeNorm_def]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs, ← mul_pow]
  exact Finset.single_le_sum (f := fun j ↦ ((c j : ℝ) * w j) ^ 2)
    (fun j _ ↦ sq_nonneg ((c j : ℝ) * w j)) (Finset.mem_univ i)

/-- Under positive weights, `l2LatticeNorm w c ≤ √|ι| * infLatticeNorm w c`. -/
theorem l2LatticeNorm_le_sqrt_card_mul_infLatticeNorm {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (c : ι → ℤ) :
    l2LatticeNorm w c ≤ Real.sqrt (Fintype.card ι : ℝ) * infLatticeNorm w c := by
  rw [← Real.sqrt_sq (infLatticeNorm_nonneg w c),
    ← Real.sqrt_mul (Nat.cast_nonneg (Fintype.card ι)), l2LatticeNorm_def]
  apply Real.sqrt_le_sqrt
  rw [show (Fintype.card ι : ℝ) * infLatticeNorm w c ^ 2 = ∑ _i : ι, infLatticeNorm w c ^ 2
    by simp]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_pow, ← sq_abs (c i : ℝ), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hw i).le) (infLatticeNorm_coord_le w c i) 2

/-- Positive definiteness of `infLatticeNorm` for strictly positive weights. -/
theorem infLatticeNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ι → ℤ) :
    infLatticeNorm w c = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun h ↦ h ▸ infLatticeNorm_zero w⟩
  have hle : |(c i : ℝ)| * w i ≤ 0 := h0 ▸ infLatticeNorm_coord_le w c i
  have habs0 : |(c i : ℝ)| = 0 :=
    (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (abs_nonneg _) (hw i).le))).resolve_right
      (hw i).ne'
  exact Int.cast_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Positive definiteness of `l2LatticeNorm` for strictly positive weights. -/
theorem l2LatticeNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ι → ℤ) :
    l2LatticeNorm w c = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ (infLatticeNorm_eq_zero_iff hw c).mp ?_, fun h ↦ h ▸ l2LatticeNorm_zero w⟩
  exact le_antisymm ((infLatticeNorm_le_l2LatticeNorm w c).trans_eq h0) (infLatticeNorm_nonneg w c)

/-- Attainment of `l2LatticeNorm w c = infLatticeNorm w c` on single-coordinate basis vectors. -/
theorem l2LatticeNorm_single_eq_infLatticeNorm [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (i : ι) (m : ℤ) :
    l2LatticeNorm w (Pi.single i m) = infLatticeNorm w (Pi.single i m) := by
  have hl2 : l2LatticeNorm w (Pi.single i m) = |(m : ℝ)| * w i := by
    rw [l2LatticeNorm_def, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      rw [mul_pow, ← sq_abs (m : ℝ), ← mul_pow]
      exact Real.sqrt_sq (mul_nonneg (abs_nonneg _) (hw i).le)
    · exact fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have hinf : infLatticeNorm w (Pi.single i m) = |(m : ℝ)| * w i := by
    apply le_antisymm
    · rw [infLatticeNorm_le_iff (mul_nonneg (abs_nonneg _) (hw i).le)]
      intro j
      by_cases hji : j = i
      · subst hji
        simp
      · simp only [Pi.single_eq_of_ne hji, Int.cast_zero, abs_zero, zero_mul]
        exact mul_nonneg (abs_nonneg _) (hw i).le
    · simpa only [Pi.single_eq_same] using infLatticeNorm_coord_le w (Pi.single i m) i
  rw [hl2, hinf]

/-- Attainment of `l2LatticeNorm = √|ι| * infLatticeNorm` on the all-ones vector under constant
positive weight, proving optimality of the upper comparison constant `√|ι|`. -/
theorem l2LatticeNorm_const_one_eq_sqrt_card_mul_infLatticeNorm [Nonempty ι] {w₀ : ℝ}
    (hw₀ : 0 < w₀) :
    l2LatticeNorm (fun _ : ι ↦ w₀) (fun _ ↦ 1) =
      Real.sqrt (Fintype.card ι : ℝ) * infLatticeNorm (fun _ : ι ↦ w₀) (fun _ ↦ 1) := by
  have hinf : infLatticeNorm (fun _ : ι ↦ w₀) (fun _ ↦ 1) = w₀ := by
    apply le_antisymm
    · rw [infLatticeNorm_le_iff hw₀.le]
      exact fun _ ↦ by simp
    · let ⟨i₀⟩ := ‹Nonempty ι›
      simpa using infLatticeNorm_coord_le (fun _ : ι ↦ w₀) (fun _ ↦ 1) i₀
  rw [hinf, l2LatticeNorm_def,
    show (∑ _i : ι, (((1 : ℤ) : ℝ) * w₀) ^ 2) = (Fintype.card ι : ℝ) * w₀ ^ 2 by simp,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hw₀.le]

/-- Weighted $\ell^1$ lattice norm $\sum_i \lvert c_i \rvert w_i$ on `ι → ℤ`. -/
noncomputable def l1LatticeNorm (w : ι → ℝ) (c : ι → ℤ) : ℝ := ∑ i, |(c i : ℝ)| * w i

/-- Definitional unfolding of `l1LatticeNorm`. -/
theorem l1LatticeNorm_def (w : ι → ℝ) (c : ι → ℤ) :
    l1LatticeNorm w c = ∑ i, |(c i : ℝ)| * w i := rfl

@[scoped simp] theorem l1LatticeNorm_zero (w : ι → ℝ) : l1LatticeNorm w 0 = 0 := by
  simp [l1LatticeNorm]

@[scoped simp] theorem l1LatticeNorm_neg (w : ι → ℝ) (c : ι → ℤ) :
    l1LatticeNorm w (-c) = l1LatticeNorm w c := by simp [l1LatticeNorm]

/-- Nonnegativity of `l1LatticeNorm` for nonnegative weights. -/
theorem l1LatticeNorm_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ι → ℤ) :
    0 ≤ l1LatticeNorm w c := Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hw i)

/-- Under positive weights, `l2LatticeNorm w c ≤ l1LatticeNorm w c`. -/
theorem l2LatticeNorm_le_l1LatticeNorm {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ι → ℤ) :
    l2LatticeNorm w c ≤ l1LatticeNorm w c := by
  rw [← Real.sqrt_sq (l1LatticeNorm_nonneg (fun i ↦ (hw i).le) c), l2LatticeNorm_def]
  apply Real.sqrt_le_sqrt
  have hsq : (∑ i, ((c i : ℝ) * w i) ^ 2) =
      ∑ i, (|(c i : ℝ)| * w i) * (|(c i : ℝ)| * w i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← sq_abs (c i : ℝ)]
    ring
  rw [hsq, l1LatticeNorm_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (abs_nonneg (c i : ℝ)) (hw i).le)
  exact Finset.single_le_sum (f := fun j ↦ |(c j : ℝ)| * w j)
    (fun j _ ↦ mul_nonneg (abs_nonneg (c j : ℝ)) (hw j).le) (Finset.mem_univ i)

/-- Cauchy–Schwarz upper bound `l1LatticeNorm w c ≤ √|ι| * l2LatticeNorm w c`. -/
theorem l1LatticeNorm_le_sqrt_card_mul_l2LatticeNorm (w : ι → ℝ) (c : ι → ℤ) :
    l1LatticeNorm w c ≤ Real.sqrt (Fintype.card ι : ℝ) * l2LatticeNorm w c := by
  have hcs := sum_mul_le_sqrt_mul_sqrt (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |(c i : ℝ)| * w i)
  have hone : Real.sqrt (∑ _i : ι, (1 : ℝ) ^ 2) = Real.sqrt (Fintype.card ι : ℝ) := by simp
  have htwo : Real.sqrt (∑ i, (|(c i : ℝ)| * w i) ^ 2) = l2LatticeNorm w c := by
    rw [l2LatticeNorm_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_pow, sq_abs]
  simpa only [one_mul, hone, htwo, ← l1LatticeNorm_def] using hcs

end LatticeNorms

/-! ### 2. Explicit $\ell^\infty$ Lattice Balls and Logarithmic Covolume -/

section InfBallsAndCovolume

variable {ι : Type*} [Fintype ι]

/-- Explicit `Finset` of integer vectors in the weighted $\ell^\infty$ ball of radius `R`, built via
`Fintype.piFinset` of symmetric intervals `[-(⌊R / w i⌋₊ : ℤ), ⌊R / w i⌋₊]`. -/
noncomputable def infBallFinset (w : ι → ℝ) (R : ℝ) : Finset (ι → ℤ) :=
  @Fintype.piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ)
    (fun i ↦ Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i)))

/-- Definitional unfolding of `infBallFinset`. -/
theorem infBallFinset_def (w : ι → ℝ) (R : ℝ) :
    infBallFinset w R =
      @Fintype.piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ)
        (fun i ↦ Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i))) := rfl

/-- Coordinatewise interval membership criterion for `infBallFinset w R`. -/
theorem infBallFinset_mem_pi_iff (w : ι → ℝ) (R : ℝ) (c : ι → ℤ) :
    c ∈ infBallFinset w R ↔
      ∀ i, -(Nat.floor (R / w i) : ℤ) ≤ c i ∧ c i ≤ (Nat.floor (R / w i) : ℤ) := by
  classical
  change c ∈ Fintype.piFinset
    (fun i ↦ Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i))) ↔ _
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]

/-- The zero lattice vector always belongs to `infBallFinset w R`. -/
theorem infBallFinset_zero_mem (w : ι → ℝ) (R : ℝ) : (0 : ι → ℤ) ∈ infBallFinset w R := by
  rw [infBallFinset_mem_pi_iff]
  exact fun _ ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

/-- Every `infBallFinset w R` is nonempty, witnessed by the origin. -/
theorem infBallFinset_nonempty (w : ι → ℝ) (R : ℝ) : (infBallFinset w R).Nonempty :=
  ⟨0, infBallFinset_zero_mem w R⟩

/-- Symmetry of `infBallFinset w R` under negation. -/
theorem infBallFinset_neg_mem_iff (w : ι → ℝ) (R : ℝ) (c : ι → ℤ) :
    -c ∈ infBallFinset w R ↔ c ∈ infBallFinset w R := by
  rw [infBallFinset_mem_pi_iff, infBallFinset_mem_pi_iff]
  refine forall_congr' fun _ ↦ ?_
  simp only [Pi.neg_apply]
  omega

/-- Exact norm-ball characterization `c ∈ infBallFinset w R ↔ infLatticeNorm w c ≤ R` (`0 ≤ R`). -/
theorem infBallFinset_mem_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 ≤ R)
    (c : ι → ℤ) :
    c ∈ infBallFinset w R ↔ infLatticeNorm w c ≤ R := by
  rw [infBallFinset_mem_pi_iff, infLatticeNorm_le_iff hR]
  refine forall_congr' fun i ↦ ?_
  have habs_int : (-(Nat.floor (R / w i) : ℤ) ≤ c i ∧ c i ≤ (Nat.floor (R / w i) : ℤ)) ↔
      (c i).natAbs ≤ Nat.floor (R / w i) := by
    rw [← abs_le, Int.abs_eq_natAbs (c i), Int.ofNat_le]
  rw [habs_int, Nat.le_floor_iff (div_nonneg hR (hw i).le), le_div_iff₀ (hw i),
    show ((c i).natAbs : ℝ) = |(c i : ℝ)| by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]]

/-- Exact product cardinality formula `#(infBallFinset w R) = ∏ i, (2 * ⌊R / w i⌋₊ + 1)`. -/
theorem infBallFinset_card (w : ι → ℝ) (R : ℝ) :
    (infBallFinset w R).card = ∏ i, (2 * Nat.floor (R / w i) + 1) := by
  classical
  change (Fintype.piFinset
    (fun i ↦ Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i)))).card = _
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- Strictly positive cardinality of `infBallFinset w R`. -/
theorem infBallFinset_card_pos (w : ι → ℝ) (R : ℝ) : 0 < (infBallFinset w R).card :=
  Finset.Nonempty.card_pos (infBallFinset_nonempty w R)

/-- Monotonicity of `infBallFinset w R` in the radius `R` for positive weights. -/
theorem infBallFinset_subset_of_radius_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) :
    infBallFinset w R₁ ⊆ infBallFinset w R₂ := by
  intro c hc
  rw [infBallFinset_mem_pi_iff] at hc ⊢
  intro i
  have hfl : (Nat.floor (R₁ / w i) : ℤ) ≤ (Nat.floor (R₂ / w i) : ℤ) :=
    Int.ofNat_le.mpr (Nat.floor_le_floor (div_le_div_of_nonneg_right hR (hw i).le))
  have hci := hc i
  omega

/-- When `0 ≤ R` is strictly smaller than every coordinate weight, `infBallFinset w R = {0}`. -/
theorem infBallFinset_eq_singleton_zero_of_lt_weights {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 ≤ R) (hlt : ∀ i, R < w i) :
    infBallFinset w R = {0} := by
  ext c
  rw [Finset.mem_singleton, infBallFinset_mem_iff hw hR]
  refine ⟨fun hc ↦ funext fun i ↦ ?_, fun h ↦ h ▸ (infLatticeNorm_zero w).trans_le hR⟩
  have hci : |(c i : ℝ)| * w i ≤ R := (infLatticeNorm_coord_le w c i).trans hc
  by_contra hne
  have hone : (1 : ℝ) ≤ |(c i : ℝ)| := by
    have hge1 : (1 : ℤ) ≤ |c i| := abs_pos.mpr hne
    simpa only [Int.cast_one, Int.cast_abs] using (Int.cast_le (R := ℝ)).mpr hge1
  have hwle : w i ≤ |(c i : ℝ)| * w i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (hw i).le
  linarith [hlt i]

/-- Negative logarithmic covolume $-\sum_{i \in \iota} \log(w_i)$ of diagonal weights `w`. -/
noncomputable def covolLog (w : ι → ℝ) : ℝ := -∑ i, Real.log (w i)

/-- Definitional unfolding of `covolLog`. -/
theorem covolLog_def (w : ι → ℝ) : covolLog w = -∑ i, Real.log (w i) := rfl

@[scoped simp] theorem covolLog_const_one : covolLog (fun _ : ι ↦ (1 : ℝ)) = 0 := by
  simp [covolLog]

/-- Logarithmic covolume of a constant weight `r`. -/
theorem covolLog_const (r : ℝ) : covolLog (fun _ : ι ↦ r) = -(Fintype.card ι : ℝ) * Real.log r := by
  simp [covolLog]

/-- Additivity of `covolLog` under coordinatewise multiplication of nonzero weights. -/
theorem covolLog_mul_weights {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ i, w₂ i ≠ 0) :
    covolLog (fun i ↦ w₁ i * w₂ i) = covolLog w₁ + covolLog w₂ := by
  rw [covolLog_def, covolLog_def, covolLog_def]
  have hsum : (∑ i, Real.log (w₁ i * w₂ i)) = (∑ i, Real.log (w₁ i)) + ∑ i, Real.log (w₂ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_mul (hw₁ i) (hw₂ i)
  rw [hsum]
  ring

/-- Uniform nonzero rescaling of weights shifts `covolLog` by `-|ι| * log r`. -/
theorem covolLog_scale_weight {r : ℝ} (hr : r ≠ 0) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    covolLog (fun i ↦ r * w i) = covolLog w - (Fintype.card ι : ℝ) * Real.log r := by
  rw [covolLog_mul_weights (fun _ ↦ hr) hw, covolLog_const]
  ring

private lemma self_lt_two_mul_floor_add_one (x : ℝ) : x < 2 * (Nat.floor x : ℝ) + 1 := by
  by_cases hx : x < 1
  · linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor x)]
  · push Not at hx
    have h1 : 1 ≤ Nat.floor x :=
      (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa only [Nat.cast_one] using hx)
    have hfl1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one x]

/-- Universal lower bound `covolLog w + |ι| * log R ≤ log #(infBallFinset w R)` (`R > 0`). -/
theorem covolLog_add_card_mul_log_le_infBallFinset_log_card {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) :
    covolLog w + (Fintype.card ι : ℝ) * Real.log R ≤
      Real.log ((infBallFinset w R).card : ℝ) := by
  rw [infBallFinset_card, Nat.cast_prod, Real.log_prod fun _ _ ↦ by positivity]
  have hlhs : covolLog w + (Fintype.card ι : ℝ) * Real.log R = ∑ i, Real.log (R / w i) := by
    have hdiff : -(∑ i, Real.log (w i)) + (∑ _i : ι, Real.log R) =
        ∑ i, (Real.log R - Real.log (w i)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [covolLog_def, show (Fintype.card ι : ℝ) * Real.log R = ∑ _i : ι, Real.log R by simp, hdiff]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.log_div hR.ne' (hw i).ne').symm
  rw [hlhs]
  refine Finset.sum_le_sum fun i _ ↦ Real.log_le_log (div_pos hR (hw i)) ?_
  have hlt := self_lt_two_mul_floor_add_one (R / w i)
  push_cast
  exact hlt.le

/-- Quantitative upper bound `log #(infBallFinset w R) ≤ covolLog w + |ι| * log (3 * R)` whenever
`0 < w i ≤ R` for all `i`. -/
theorem infBallFinset_log_card_le_covolLog_add_card_mul_log_three {w : ι → ℝ} {R : ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ R) :
    Real.log ((infBallFinset w R).card : ℝ) ≤
      covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * R) := by
  rw [infBallFinset_card, Nat.cast_prod, Real.log_prod fun _ _ ↦ by positivity]
  have hsum_le : (∑ i, Real.log ((2 * Nat.floor (R / w i) + 1 : ℕ) : ℝ)) ≤
      ∑ i, (Real.log (3 * R) - Real.log (w i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi_pos : 0 < w i := (hw i).1
    have hR_pos : 0 < R := lt_of_lt_of_le hwi_pos (hw i).2
    rw [← Real.log_div (by positivity) hwi_pos.ne']
    apply Real.log_le_log (by positivity)
    have hdiv_ge1 : 1 ≤ R / w i := (one_le_div hwi_pos).mpr (hw i).2
    have hfl_le : (Nat.floor (R / w i) : ℝ) ≤ R / w i :=
      Nat.floor_le (le_trans zero_le_one hdiv_ge1)
    push_cast
    linarith [show 3 * (R / w i) = 3 * R / w i by ring]
  have hrhs : (∑ i, (Real.log (3 * R) - Real.log (w i))) =
      covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * R) := by
    rw [Finset.sum_sub_distrib, covolLog_def,
      show (∑ _i : ι, Real.log (3 * R)) = (Fintype.card ι : ℝ) * Real.log (3 * R) by simp]
    ring
  exact hsum_le.trans_eq hrhs

end InfBallsAndCovolume

/-! ### 3. General Distorted Gauge / Norm Ball Sandwich (`distortedBallFinset`) -/

section DistortedBallSandwich

variable {ι : Type*} [Fintype ι]

/-- Explicit `Finset` of integer lattice points satisfying `N c ≤ R`, carved out of
`infBallFinset w (R / c₁)` using `Classical.decPred`. -/
noncomputable def distortedBallFinset (w : ι → ℝ) (N : (ι → ℤ) → ℝ) (c₁ R : ℝ) :
    Finset (ι → ℤ) :=
  @Finset.filter (ι → ℤ) (fun c ↦ N c ≤ R) (Classical.decPred _) (infBallFinset w (R / c₁))

/-- Definitional unfolding of `distortedBallFinset`. -/
theorem distortedBallFinset_def (w : ι → ℝ) (N : (ι → ℤ) → ℝ) (c₁ R : ℝ) :
    distortedBallFinset w N c₁ R =
      @Finset.filter (ι → ℤ) (fun c ↦ N c ≤ R) (Classical.decPred _)
        (infBallFinset w (R / c₁)) := rfl

/-- Any function `N` sandwiched between multiples of `l2LatticeNorm` vanishes at `0`. -/
theorem distortedBallFinset_norm_zero_eq_zero {w : ι → ℝ} {N : (ι → ℤ) → ℝ} {c₁ c₂ : ℝ}
    (hlo : c₁ * l2LatticeNorm w 0 ≤ N 0) (hup : N 0 ≤ c₂ * l2LatticeNorm w 0) :
    N 0 = 0 := by
  rw [l2LatticeNorm_zero, mul_zero] at hlo hup
  exact le_antisymm hup hlo

/-- Exact membership characterization `c ∈ distortedBallFinset w N c₁ R ↔ N c ≤ R` whenever
`w > 0`, `c₁ > 0`, and `c₁ * l2LatticeNorm w c ≤ N c` for all `c`. -/
theorem distortedBallFinset_mem_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {N : (ι → ℤ) → ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c) (R : ℝ) (c : ι → ℤ) :
    c ∈ distortedBallFinset w N c₁ R ↔ N c ≤ R := by
  rw [distortedBallFinset_def]
  refine ⟨fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h |>.2, fun hNR ↦ ?_⟩
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨?_, hNR⟩
  have hR_nonneg : 0 ≤ R :=
    (mul_nonneg hc₁.le (l2LatticeNorm_nonneg w c)).trans ((hlo c).trans hNR)
  rw [infBallFinset_mem_iff hw (div_nonneg hR_nonneg hc₁.le), le_div_iff₀' hc₁]
  exact (mul_le_mul_of_nonneg_left (infLatticeNorm_le_l2LatticeNorm w c) hc₁.le).trans
    ((hlo c).trans hNR)

/-- Canonical independence of `distortedBallFinset` from the choice of valid positive `c₁`. -/
theorem distortedBallFinset_eq_of_lower_bounds {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {N : (ι → ℤ) → ℝ} {c₁ c₁' : ℝ} (hc₁ : 0 < c₁) (hc₁' : 0 < c₁')
    (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c)
    (hlo' : ∀ c, c₁' * l2LatticeNorm w c ≤ N c) (R : ℝ) :
    distortedBallFinset w N c₁ R = distortedBallFinset w N c₁' R := by
  ext c
  rw [distortedBallFinset_mem_iff hw hc₁ hlo, distortedBallFinset_mem_iff hw hc₁' hlo']

/-- Extensionality of `distortedBallFinset` in the gauge `N` on lattice vectors. -/
theorem distortedBallFinset_congr_norm (w : ι → ℝ) {N₁ N₂ : (ι → ℤ) → ℝ}
    (hN : ∀ c, N₁ c = N₂ c) (c₁ R : ℝ) :
    distortedBallFinset w N₁ c₁ R = distortedBallFinset w N₂ c₁ R := by
  ext c
  rw [distortedBallFinset_def, distortedBallFinset_def,
    @Finset.mem_filter _ _ (Classical.decPred _),
    @Finset.mem_filter _ _ (Classical.decPred _), hN c]

/-- Monotonicity of `distortedBallFinset w N c₁ R` with respect to the radius `R`. -/
theorem distortedBallFinset_mono_radius {w : ι → ℝ} (hw : ∀ i, 0 < w i) {N : (ι → ℤ) → ℝ}
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) :
    distortedBallFinset w N c₁ R₁ ⊆ distortedBallFinset w N c₁ R₂ := by
  intro c hc
  rw [distortedBallFinset_mem_iff hw hc₁ hlo] at hc ⊢
  exact hc.trans hR

/-- Upper inclusion of the distorted ball sandwich into `infBallFinset w (R / c₁)`. -/
theorem distortedBallFinset_subset_infBallFinset (w : ι → ℝ) (N : (ι → ℤ) → ℝ) (c₁ R : ℝ) :
    distortedBallFinset w N c₁ R ⊆ infBallFinset w (R / c₁) :=
  @Finset.filter_subset (ι → ℤ) (fun c ↦ N c ≤ R) (Classical.decPred _) _

/-- Lower inclusion `infBallFinset w (R / (c₂ * √|ι|)) ⊆ distortedBallFinset w N c₁ R`. -/
theorem infBallFinset_subset_distortedBallFinset [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {N : (ι → ℤ) → ℝ} {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR : 0 ≤ R) (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c)
    (hup : ∀ c, N c ≤ c₂ * l2LatticeNorm w c) :
    infBallFinset w (R / (c₂ * Real.sqrt (Fintype.card ι : ℝ))) ⊆
      distortedBallFinset w N c₁ R := by
  intro c hc
  rw [distortedBallFinset_mem_iff hw hc₁ hlo]
  have hden_pos : 0 < c₂ * Real.sqrt (Fintype.card ι : ℝ) :=
    mul_pos hc₂ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  rw [infBallFinset_mem_iff hw (div_nonneg hR hden_pos.le)] at hc
  calc
    N c ≤ c₂ * l2LatticeNorm w c := hup c
    _ ≤ c₂ * (Real.sqrt (Fintype.card ι : ℝ) * infLatticeNorm w c) :=
      mul_le_mul_of_nonneg_left (l2LatticeNorm_le_sqrt_card_mul_infLatticeNorm hw c) hc₂.le
    _ = (c₂ * Real.sqrt (Fintype.card ι : ℝ)) * infLatticeNorm w c := by ring
    _ ≤ (c₂ * Real.sqrt (Fintype.card ι : ℝ)) * (R / (c₂ * Real.sqrt (Fintype.card ι : ℝ))) :=
      mul_le_mul_of_nonneg_left hc hden_pos.le
    _ = R := mul_div_cancel₀ R hden_pos.ne'

/-- Nonemptiness of `distortedBallFinset w N c₁ R` for `0 ≤ R` under two-sided $L^2$ bounds. -/
theorem distortedBallFinset_nonempty {w : ι → ℝ} (hw : ∀ i, 0 < w i) {N : (ι → ℤ) → ℝ}
    {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hR : 0 ≤ R)
    (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c) (hup0 : N 0 ≤ c₂ * l2LatticeNorm w 0) :
    (distortedBallFinset w N c₁ R).Nonempty := by
  refine ⟨0, ?_⟩
  rw [distortedBallFinset_mem_iff hw hc₁ hlo, distortedBallFinset_norm_zero_eq_zero (hlo 0) hup0]
  exact hR

/-- Lower log-cardinality bound for `distortedBallFinset`. -/
theorem distortedBallFinset_covolLog_le_log_card [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {N : (ι → ℤ) → ℝ} {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR : 0 < R) (hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c)
    (hup : ∀ c, N c ≤ c₂ * l2LatticeNorm w c) :
    covolLog w +
        (Fintype.card ι : ℝ) * Real.log (R / (c₂ * Real.sqrt (Fintype.card ι : ℝ))) ≤
      Real.log ((distortedBallFinset w N c₁ R).card : ℝ) := by
  have hden_pos : 0 < c₂ * Real.sqrt (Fintype.card ι : ℝ) :=
    mul_pos hc₂ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hsub := infBallFinset_subset_distortedBallFinset hw hc₁ hc₂ hR.le hlo hup
  exact (covolLog_add_card_mul_log_le_infBallFinset_log_card hw (div_pos hR hden_pos)).trans
    (Real.log_le_log (Nat.cast_pos.mpr (infBallFinset_card_pos _ _))
      (Nat.cast_le.mpr (Finset.card_le_card hsub)))

/-- Upper log-cardinality bound for `distortedBallFinset` whenever `0 < w i ≤ R / c₁`. -/
theorem distortedBallFinset_log_card_le_covolLog {w : ι → ℝ} {N : (ι → ℤ) → ℝ} {c₁ R : ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ R / c₁)
    (hne : (distortedBallFinset w N c₁ R).Nonempty) :
    Real.log ((distortedBallFinset w N c₁ R).card : ℝ) ≤
      covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * R / c₁) := by
  calc
    Real.log ((distortedBallFinset w N c₁ R).card : ℝ) ≤
        Real.log ((infBallFinset w (R / c₁)).card : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne))
        (Nat.cast_le.mpr (Finset.card_le_card (distortedBallFinset_subset_infBallFinset w N c₁ R)))
    _ ≤ covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * (R / c₁)) :=
      infBallFinset_log_card_le_covolLog_add_card_mul_log_three hw
    _ = covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * R / c₁) := by
      rw [show 3 * (R / c₁) = 3 * R / c₁ by ring]

/-- Quantitative two-sided log-cardinality versus $-\log\mathrm{covol}$ distortion theorem. -/
theorem distortedBallFinset_log_card_bounds [Nonempty ι] {w : ι → ℝ} {N : (ι → ℤ) → ℝ}
    {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁₂ : c₁ ≤ c₂ * Real.sqrt (Fintype.card ι : ℝ))
    (hw : ∀ i, 0 < w i ∧ w i ≤ R / (c₂ * Real.sqrt (Fintype.card ι : ℝ)))
    (hN : ∀ c, c₁ * l2LatticeNorm w c ≤ N c ∧ N c ≤ c₂ * l2LatticeNorm w c) :
    covolLog w +
          (Fintype.card ι : ℝ) * Real.log (R / (c₂ * Real.sqrt (Fintype.card ι : ℝ))) ≤
        Real.log ((distortedBallFinset w N c₁ R).card : ℝ) ∧
      Real.log ((distortedBallFinset w N c₁ R).card : ℝ) ≤
        covolLog w + (Fintype.card ι : ℝ) * Real.log (3 * R / c₁) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hden_pos : 0 < c₂ * Real.sqrt (Fintype.card ι : ℝ) :=
    mul_pos hc₂ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hR_pos : 0 < R :=
    (div_pos_iff_of_pos_right hden_pos).mp (lt_of_lt_of_le (hw i₀).1 (hw i₀).2)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ (hw i).1
  have hlo : ∀ c, c₁ * l2LatticeNorm w c ≤ N c := fun c ↦ (hN c).1
  have hup : ∀ c, N c ≤ c₂ * l2LatticeNorm w c := fun c ↦ (hN c).2
  refine ⟨distortedBallFinset_covolLog_le_log_card hw_pos hc₁ hc₂ hR_pos hlo hup, ?_⟩
  have hw_c1 : ∀ i, 0 < w i ∧ w i ≤ R / c₁ := fun i ↦
    ⟨(hw i).1, (hw i).2.trans (div_le_div_of_nonneg_left hR_pos.le hc₁ hc₁₂)⟩
  exact distortedBallFinset_log_card_le_covolLog hw_c1
    (distortedBallFinset_nonempty hw_pos hc₁ hR_pos.le hlo (hup 0))

end DistortedBallSandwich

/-! ### 4. Master Subexponential Distortion Tower Squeeze & Polynomial Corollary -/

section SubexponentialTowerSqueeze

/-- Master subexponential distortion tower squeeze theorem (Gillet–Soulé Theorem 2, Step 2). -/
theorem tendsto_logCard_of_subexp_distortion (d : ℕ) (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (w : (k : ℕ) → ι k → ℝ) (N : (k : ℕ) → (ι k → ℤ) → ℝ)
    (c₁ c₂ : ℕ → ℝ) (V : ℝ)
    (hc : ∀ᶠ k in Filter.atTop,
      0 < c₁ k ∧ 0 < c₂ k ∧ c₁ k ≤ c₂ k * Real.sqrt (Fintype.card (ι k) : ℝ))
    (hw : ∀ᶠ k in Filter.atTop,
      ∀ i, 0 < w k i ∧ w k i ≤ 1 / (c₂ k * Real.sqrt (Fintype.card (ι k) : ℝ)))
    (hN : ∀ᶠ k in Filter.atTop,
      ∀ c, c₁ k * l2LatticeNorm (w k) c ≤ N k c ∧ N k c ≤ c₂ k * l2LatticeNorm (w k) c)
    (herr₂ : Filter.Tendsto
      (fun k ↦ (Fintype.card (ι k) : ℝ) *
        Real.log (c₂ k * Real.sqrt (Fintype.card (ι k) : ℝ)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0))
    (herr₁ : Filter.Tendsto
      (fun k ↦ (Fintype.card (ι k) : ℝ) * Real.log (3 / c₁ k) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0))
    (hcovol : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w k i)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V)) :
    Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) *
        Real.log ((distortedBallFinset (w k) (N k) (c₁ k) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V) := by
  let g : ℕ → ℝ := fun k ↦
    ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w k i)) / (k : ℝ) ^ (d + 1) -
      ((d + 1).factorial : ℝ) * ((Fintype.card (ι k) : ℝ) *
        Real.log (c₂ k * Real.sqrt (Fintype.card (ι k) : ℝ)) / (k : ℝ) ^ (d + 1))
  let h : ℕ → ℝ := fun k ↦
    ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w k i)) / (k : ℝ) ^ (d + 1) +
      ((d + 1).factorial : ℝ) *
        ((Fintype.card (ι k) : ℝ) * Real.log (3 / c₁ k) / (k : ℝ) ^ (d + 1))
  have hg : Filter.Tendsto g Filter.atTop (nhds V) := by
    simpa only [mul_zero, sub_zero] using hcovol.sub (herr₂.const_mul ((d + 1).factorial : ℝ))
  have hh : Filter.Tendsto h Filter.atTop (nhds V) := by
    simpa only [mul_zero, add_zero] using hcovol.add (herr₁.const_mul ((d + 1).factorial : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · refine (hc.and (hw.and hN)).mono fun k ⟨⟨hc₁k, hc₂k, hc₁₂k⟩, hwk, hNk⟩ ↦ ?_
    have hbds := (distortedBallFinset_log_card_bounds hc₁k hc₂k hc₁₂k hwk hNk).1
    rw [one_div, Real.log_inv, covolLog_def] at hbds
    have hscaled := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbds (Nat.cast_nonneg ((d + 1).factorial)))
      (by positivity : 0 ≤ (k : ℝ) ^ (d + 1))
    have hgeq : g k = ((d + 1).factorial : ℝ) *
        (-(∑ i, Real.log (w k i)) + (Fintype.card (ι k) : ℝ) *
          -Real.log (c₂ k * Real.sqrt (Fintype.card (ι k) : ℝ))) / (k : ℝ) ^ (d + 1) := by
      dsimp only [g]
      ring
    exact hgeq.trans_le hscaled
  · refine (hc.and (hw.and hN)).mono fun k ⟨⟨hc₁k, hc₂k, hc₁₂k⟩, hwk, hNk⟩ ↦ ?_
    have hbds := (distortedBallFinset_log_card_bounds hc₁k hc₂k hc₁₂k hwk hNk).2
    rw [mul_one, covolLog_def] at hbds
    have hscaled := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbds (Nat.cast_nonneg ((d + 1).factorial)))
      (by positivity : 0 ≤ (k : ℝ) ^ (d + 1))
    have hheq : ((d + 1).factorial : ℝ) *
        (-(∑ i, Real.log (w k i)) + (Fintype.card (ι k) : ℝ) * Real.log (3 / c₁ k)) /
        (k : ℝ) ^ (d + 1) = h k := by
      dsimp only [h]
      ring
    exact hscaled.trans_eq hheq

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_sq : 2 * Real.log (Real.sqrt x) = Real.log x := by
    rw [← Nat.cast_two, ← Real.log_pow, Real.sq_sqrt hx_pos.le]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]

private lemma tendsto_log_add_one_div_atTop :
    Filter.Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ)) Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun k : ℕ ↦ 2 * Real.sqrt (2 / (k : ℝ))) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2)
    rw [Real.sqrt_zero] at hsqrt
    simpa only [Function.comp_def, mul_zero] using hsqrt.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact (Filter.eventually_ge_atTop 1).mono fun k _ ↦
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (Nat.cast_nonneg k)
  · refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_real
    have h1 := log_le_two_mul_sqrt (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have h2 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (2 * (k : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv_le : Real.log ((k : ℝ) + 1) / (k : ℝ) ≤ 2 * Real.sqrt (2 * (k : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have hrew : 2 * Real.sqrt (2 * (k : ℝ)) / (k : ℝ) = 2 * Real.sqrt (2 / (k : ℝ)) := by
      have hfrac : (2 : ℝ) / (k : ℝ) = (2 * (k : ℝ)) / (k : ℝ) ^ 2 := by field_simp
      rw [hfrac, Real.sqrt_div (by positivity : 0 ≤ 2 * (k : ℝ)), Real.sqrt_sq hk_pos.le,
        mul_div_assoc]
    exact hdiv_le.trans_eq hrew

private lemma tendsto_poly_rank_mul_log_div {d C q : ℕ} {r : ℕ → ℕ} {A : ℝ} (hA : 1 ≤ A)
    {u : ℕ → ℝ} (hcard : ∀ᶠ k in Filter.atTop, r k ≤ C * (k + 1) ^ d)
    (hu : ∀ᶠ k in Filter.atTop, 1 ≤ u k ∧ u k ≤ A * ((k : ℝ) + 1) ^ q) :
    Filter.Tendsto (fun k ↦ (r k : ℝ) * Real.log (u k) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  let K : ℝ := ((C * 2 ^ d : ℕ) : ℝ)
  have hup : Filter.Tendsto
      (fun k : ℕ ↦ K * (Real.log A / (k : ℝ) + (q : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ))))
      Filter.atTop (nhds 0) := by
    have hsum := (tendsto_const_div_atTop_nhds_zero_nat (Real.log A)).add
      (tendsto_log_add_one_div_atTop.const_mul (q : ℝ))
    simpa only [mul_zero, add_zero] using hsum.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact hu.mono fun k hku ↦
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hku.1)) (by positivity)
  · refine ((Filter.eventually_ge_atTop 1).and (hu.and hcard)).mono fun k ⟨hk1, hku, hkC⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hk1)
    have hk2 : k + 1 ≤ 2 * k := by omega
    have hr_le : r k ≤ (C * 2 ^ d) * k ^ d :=
      (hkC.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hk2 d))).trans_eq (by ring)
    have hr_real : (r k : ℝ) ≤ K * (k : ℝ) ^ d := by
      have hcast : ((r k : ℕ) : ℝ) ≤ (((C * 2 ^ d) * k ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hr_le
      simpa only [K, Nat.cast_mul, Nat.cast_pow] using hcast
    have hpref : (r k : ℝ) / (k : ℝ) ^ (d + 1) ≤ K / (k : ℝ) := by
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hk_pos d)).mpr hr_real) hk_pos.le
    have hlog_le : Real.log (u k) ≤ Real.log A + (q : ℝ) * Real.log ((k : ℝ) + 1) :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one hku.1) hku.2).trans_eq <| by
        rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hA).ne' (by positivity), Real.log_pow]
    rw [show (r k : ℝ) * Real.log (u k) / (k : ℝ) ^ (d + 1) =
        ((r k : ℝ) / (k : ℝ) ^ (d + 1)) * Real.log (u k) by ring,
      ← show (K / (k : ℝ)) * (Real.log A + (q : ℝ) * Real.log ((k : ℝ) + 1)) =
        K * (Real.log A / (k : ℝ) + (q : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ))) by ring]
    exact mul_le_mul hpref hlog_le (Real.log_nonneg hku.1) (by positivity)

/-- Polynomial-distortion corollary of `tendsto_logCard_of_subexp_distortion` for
`c₁ k = (M k)⁻¹`, `c₂ k = M k` with `1 ≤ M k ≤ (k + 1) ^ p` and `card (ι k) ≤ C * (k + 1) ^ d`. -/
theorem tendsto_logCard_of_poly_distortion (d p C : ℕ) (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (w : (k : ℕ) → ι k → ℝ) (N : (k : ℕ) → (ι k → ℤ) → ℝ)
    (M : ℕ → ℝ) (V : ℝ)
    (hM : ∀ᶠ k in Filter.atTop, 1 ≤ M k ∧ M k ≤ ((k : ℝ) + 1) ^ p)
    (hcard : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) ≤ C * (k + 1) ^ d)
    (hw : ∀ᶠ k in Filter.atTop,
      ∀ i, 0 < w k i ∧ w k i ≤ 1 / (M k * Real.sqrt (Fintype.card (ι k) : ℝ)))
    (hN : ∀ᶠ k in Filter.atTop,
      ∀ c, (M k)⁻¹ * l2LatticeNorm (w k) c ≤ N k c ∧ N k c ≤ M k * l2LatticeNorm (w k) c)
    (hcovol : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w k i)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V)) :
    Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) *
        Real.log ((distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V) := by
  apply tendsto_logCard_of_subexp_distortion d ι w N (fun k ↦ (M k)⁻¹) M V
  · refine hM.mono fun k hk ↦ ?_
    have hMk_pos : 0 < M k := lt_of_lt_of_le zero_lt_one hk.1
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (ι k) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := ι k)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Fintype.card (ι k) : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hcard_ge1
    exact ⟨inv_pos.mpr hMk_pos, hMk_pos,
      (inv_le_one_of_one_le₀ hk.1).trans (one_le_mul_of_one_le_of_one_le hk.1 hsqrt_ge1)⟩
  · exact hw
  · exact hN
  · refine tendsto_poly_rank_mul_log_div (q := p + d) (A := ((C + 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 1 C) hcard ((hM.and hcard).mono fun k ⟨hkM, hkC⟩ ↦ ?_)
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (ι k) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := ι k)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Fintype.card (ι k) : ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hcard_ge1
    have hsqrt_le : Real.sqrt (Fintype.card (ι k) : ℝ) ≤
        ((C + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ d := by
      have hsq : (Fintype.card (ι k) : ℝ) ≤ (Fintype.card (ι k) : ℝ) ^ 2 := by nlinarith
      have h2 := hkC.trans (Nat.mul_le_mul_right ((k + 1) ^ d) (Nat.le_succ C))
      exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))).trans
        (by exact_mod_cast h2)
    refine ⟨one_le_mul_of_one_le_of_one_le hkM.1 hsqrt_ge1, ?_⟩
    refine (mul_le_mul hkM.2 hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  · refine tendsto_poly_rank_mul_log_div (q := p) (A := 3) (by norm_num) hcard
      (hM.mono fun k hkM ↦ ?_)
    rw [div_inv_eq_mul]
    exact ⟨by linarith [hkM.1], by linarith [hkM.2]⟩
  · exact hcovol

end SubexponentialTowerSqueeze

/-! ### 5. Concrete Graded Norm-Distortion Towers and Exponential-Distortion Counterexample -/

section ConcreteTowersAndCounterexample

private lemma eventually_poly_le_exp {β : ℝ} (hβ : 0 < β) (d C : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ((C : ℝ) * ((k : ℝ) + 1) ^ d) ≤ Real.exp (β * (k : ℝ)) := by
  let M_nat : ℕ :=
    Nat.ceil (((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * ((d + 1 : ℝ) / β) ^ (d + 1)) + 1
  refine (Filter.eventually_ge_atTop M_nat).mono fun k hk ↦ ?_
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  have hstep : β * (k : ℝ) / (d + 1 : ℝ) ≤ Real.exp (β * (k : ℝ) / (d + 1 : ℝ)) := by
    linarith [Real.add_one_le_exp (β * (k : ℝ) / (d + 1 : ℝ))]
  have hpow_exp : (β * (k : ℝ) / (d + 1 : ℝ)) ^ (d + 1) ≤ Real.exp (β * (k : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hstep (d + 1)).trans_eq <| by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
  have hk_large :
      ((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * ((d + 1 : ℝ) / β) ^ (d + 1) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
  have hC : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
  have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hpoly : (C : ℝ) * ((k : ℝ) + 1) ^ d ≤ (((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) * (k : ℝ) ^ d :=
    (mul_le_mul hC (pow_le_pow_left₀ (by positivity) hk2 d)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hinv : ((d + 1 : ℝ) / β) ^ (d + 1) * (β / (d + 1 : ℝ)) ^ (d + 1) = 1 := by
    have hdiv : ((d + 1 : ℝ) / β) * (β / (d + 1 : ℝ)) = 1 := by field_simp
    rw [← mul_pow, hdiv, one_pow]
  have hmul_k := mul_le_mul_of_nonneg_right hk_large
    (by positivity : 0 ≤ (β / (d + 1 : ℝ)) ^ (d + 1))
  have hlhs : (((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * ((d + 1 : ℝ) / β) ^ (d + 1)) *
      (β / (d + 1 : ℝ)) ^ (d + 1) = ((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
    rw [show (((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * ((d + 1 : ℝ) / β) ^ (d + 1)) *
        (β / (d + 1 : ℝ)) ^ (d + 1) = ((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d *
        (((d + 1 : ℝ) / β) ^ (d + 1) * (β / (d + 1 : ℝ)) ^ (d + 1)) by ring, hinv, mul_one]
  rw [hlhs] at hmul_k
  have hdom : (((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) * (k : ℝ) ^ d ≤
      (β * (k : ℝ) / (d + 1 : ℝ)) ^ (d + 1) := by
    refine (mul_le_mul_of_nonneg_right hmul_k (pow_nonneg hk_pos.le d)).trans_eq ?_
    rw [show β * (k : ℝ) / (d + 1 : ℝ) = (β / (d + 1 : ℝ)) * (k : ℝ) by ring, mul_pow, pow_succ']
    ring
  exact (hpoly.trans hdom).trans hpow_exp

private lemma sqrt_succ_bounds (k : ℕ) :
    1 ≤ Real.sqrt ((k : ℝ) + 1) ∧ Real.sqrt ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 1 := by
  have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  exact ⟨by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hge1,
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))).trans_eq (pow_one _).symm⟩

/-- Uniform metric weights $e^{-\beta k}$ on `Fin (k + 1) → ℤ` (`d = 1`). -/
noncomputable def distortedBallFinsetUniformWeight (β : ℝ) (k : ℕ) : Fin (k + 1) → ℝ :=
  fun _ ↦ Real.exp (-β * (k : ℝ))

/-- Inhomogeneous monomial-graded toric weights $e^{-\beta k - \gamma j}$ on `Fin (k + 1) → ℤ`. -/
noncomputable def distortedBallFinsetGradedWeight (β γ : ℝ) (k : ℕ) : Fin (k + 1) → ℝ :=
  fun j ↦ Real.exp (-β * (k : ℝ) - γ * ((j : ℕ) : ℝ))

private lemma uniformWeight_eq_graded_zero (β : ℝ) (k : ℕ) :
    distortedBallFinsetUniformWeight β k = distortedBallFinsetGradedWeight β 0 k := by
  ext j
  simp [distortedBallFinsetUniformWeight, distortedBallFinsetGradedWeight]

private lemma sum_fin_natCast (k : ℕ) :
    (∑ j : Fin (k + 1), ((j : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (m : ℝ)) (k + 1)]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma tendsto_graded_covol (β γ : ℝ) :
    Filter.Tendsto
      (fun k ↦ ((1 + 1).factorial : ℝ) *
        (-∑ j, Real.log (distortedBallFinsetGradedWeight β γ k j)) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β + γ)) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 * β + γ) + (2 * β + γ) / (k : ℝ))
      Filter.atTop (nhds (2 * β + γ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * β + γ))
  refine hlim.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum : -∑ j : Fin (k + 1), Real.log (distortedBallFinsetGradedWeight β γ k j) =
      ((k : ℝ) + 1) * (β * (k : ℝ)) + γ * ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
    have hpt : ∀ j : Fin (k + 1), Real.log (distortedBallFinsetGradedWeight β γ k j) =
        -(β * (k : ℝ) + γ * ((j : ℕ) : ℝ)) := fun _ ↦ by
      simp only [distortedBallFinsetGradedWeight, Real.log_exp]
      ring
    simp_rw [hpt, Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_fin_natCast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hsum, hfac]
  field_simp

/-- Inhomogeneous monomial-graded $\ell^2$ tower on `Fin (k + 1) → ℤ` (`d = 1`): for `β > 0` and
`γ ≥ 0`, the normalized log-cardinality converges to `2 * β + γ`. -/
theorem distortedBallFinset_tendsto_graded_l2 {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    Filter.Tendsto (fun k ↦ ((1 + 1).factorial : ℝ) * Real.log ((distortedBallFinset
      (distortedBallFinsetGradedWeight β γ k)
      (l2LatticeNorm (distortedBallFinsetGradedWeight β γ k)) 1 1).card : ℝ) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β + γ)) := by
  have h := tendsto_logCard_of_poly_distortion 1 0 1 (fun k ↦ Fin (k + 1))
    (distortedBallFinsetGradedWeight β γ)
    (fun k ↦ l2LatticeNorm (distortedBallFinsetGradedWeight β γ k)) (fun _ ↦ 1) (2 * β + γ)
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by simp⟩)
    (Filter.Eventually.of_forall fun _ ↦ by simp) ?_
    (Filter.Eventually.of_forall fun _ _ ↦ by simp) (tendsto_graded_covol β γ)
  · simpa only [inv_one] using h
  · refine (eventually_poly_le_exp hβ 1 1).mono fun k hk j ↦ ⟨Real.exp_pos _, ?_⟩
    simp only [distortedBallFinsetGradedWeight, one_mul, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    rw [Nat.cast_one, one_mul, pow_one] at hk
    have hexp_le : Real.exp (-β * (k : ℝ) - γ * ((j : ℕ) : ℝ)) ≤ Real.exp (-β * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (j : ℕ))])
    have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.exp (β * (k : ℝ)) :=
      ((sqrt_succ_bounds k).2.trans_eq (pow_one _)).trans hk
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)).trans <| by
      rw [neg_mul, Real.exp_neg]
      exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (hsqrt_le.trans_eq (mul_one _).symm)

/-- Uniform projective-line $\ell^2$ tower on `Fin (k + 1) → ℤ` (`d = 1`): for `β > 0`, the
normalized log-cardinality of the weighted $\ell^2$ unit ball converges to `2 * β`. -/
theorem distortedBallFinset_tendsto_uniform_l2 {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun k ↦ ((1 + 1).factorial : ℝ) * Real.log ((distortedBallFinset
      (distortedBallFinsetUniformWeight β k)
      (l2LatticeNorm (distortedBallFinsetUniformWeight β k)) 1 1).card : ℝ) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β)) := by
  have h := distortedBallFinset_tendsto_graded_l2 hβ (le_refl (0 : ℝ))
  rw [add_zero] at h
  exact h.congr (fun k ↦ by rw [uniformWeight_eq_graded_zero])

/-- Uniform projective-line $\ell^1$ tower on `Fin (k + 1) → ℤ` (`d = 1`): despite the unbounded
$\sqrt{k + 1}$ distortion between $\ell^1$ and $\ell^2$, the normalized log-cardinality of the
weighted $\ell^1$ unit ball converges to the exact same arithmetic volume `2 * β`. -/
theorem distortedBallFinset_tendsto_uniform_l1 {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun k ↦ ((1 + 1).factorial : ℝ) * Real.log ((distortedBallFinset
      (distortedBallFinsetUniformWeight β k)
      (l1LatticeNorm (distortedBallFinsetUniformWeight β k)) 1 1).card : ℝ) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β)) := by
  have hcovol : Filter.Tendsto (fun k ↦ ((1 + 1).factorial : ℝ) *
      (-∑ i, Real.log (distortedBallFinsetUniformWeight β k i)) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β)) := by
    have h0 := tendsto_graded_covol β 0
    rw [add_zero] at h0
    exact h0.congr (fun k ↦ by rw [uniformWeight_eq_graded_zero])
  have h := tendsto_logCard_of_poly_distortion 1 1 1 (fun k ↦ Fin (k + 1))
    (distortedBallFinsetUniformWeight β)
    (fun k ↦ l1LatticeNorm (distortedBallFinsetUniformWeight β k))
    (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (2 * β) (Filter.Eventually.of_forall sqrt_succ_bounds)
    (Filter.Eventually.of_forall fun _ ↦ by simp) ?_ ?_ hcovol
  · refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have hw_pos : ∀ i : Fin (k + 1), 0 < distortedBallFinsetUniformWeight β k i :=
      fun _ ↦ Real.exp_pos _
    have hinv_le1 := inv_le_one_of_one_le₀ (sqrt_succ_bounds k).1
    have hlo_inv : ∀ c, (Real.sqrt ((k : ℝ) + 1))⁻¹ *
        l2LatticeNorm (distortedBallFinsetUniformWeight β k) c ≤
          l1LatticeNorm (distortedBallFinsetUniformWeight β k) c := fun c ↦
      (mul_le_mul_of_nonneg_right hinv_le1 (l2LatticeNorm_nonneg _ c)).trans
        ((one_mul _).trans_le (l2LatticeNorm_le_l1LatticeNorm hw_pos c))
    have hlo_one : ∀ c, 1 * l2LatticeNorm (distortedBallFinsetUniformWeight β k) c ≤
        l1LatticeNorm (distortedBallFinsetUniformWeight β k) c := fun c ↦ by
      simpa only [one_mul] using l2LatticeNorm_le_l1LatticeNorm hw_pos c
    rw [distortedBallFinset_eq_of_lower_bounds hw_pos
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) zero_lt_one hlo_inv hlo_one 1]
  · refine (eventually_poly_le_exp hβ 1 1).mono fun k hk _ ↦ ⟨Real.exp_pos _, ?_⟩
    simp only [distortedBallFinsetUniformWeight, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_one, one_mul, pow_one] at hk
    rw [Real.mul_self_sqrt (by positivity), le_div_iff₀ (by positivity), neg_mul, Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (hk.trans_eq (mul_one _).symm)
  · refine Filter.Eventually.of_forall fun k c ↦ ?_
    have hw_pos : ∀ i : Fin (k + 1), 0 < distortedBallFinsetUniformWeight β k i :=
      fun _ ↦ Real.exp_pos _
    have hinv_le1 := inv_le_one_of_one_le₀ (sqrt_succ_bounds k).1
    refine ⟨(mul_le_mul_of_nonneg_right hinv_le1 (l2LatticeNorm_nonneg _ c)).trans
      ((one_mul _).trans_le (l2LatticeNorm_le_l1LatticeNorm hw_pos c)), ?_⟩
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      l1LatticeNorm_le_sqrt_card_mul_l2LatticeNorm (distortedBallFinsetUniformWeight β k) c

/-- Inhomogeneous monomial-graded $\ell^\infty$ Gromov comparison tower on `Fin (k + 1) → ℤ`
(`d = 1`): replacing `l2LatticeNorm` by `infLatticeNorm` with lower distortion `(√(k + 1))⁻¹`
preserves the exact limit `2 * β + γ`. -/
theorem distortedBallFinset_tendsto_graded_inf {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    Filter.Tendsto (fun k ↦ ((1 + 1).factorial : ℝ) * Real.log ((distortedBallFinset
      (distortedBallFinsetGradedWeight β γ k)
      (infLatticeNorm (distortedBallFinsetGradedWeight β γ k))
      (Real.sqrt ((k : ℝ) + 1))⁻¹ 1).card : ℝ) / (k : ℝ) ^ (1 + 1))
      Filter.atTop (nhds (2 * β + γ)) := by
  apply tendsto_logCard_of_poly_distortion 1 1 1 (fun k ↦ Fin (k + 1))
    (distortedBallFinsetGradedWeight β γ)
    (fun k ↦ infLatticeNorm (distortedBallFinsetGradedWeight β γ k))
    (fun k ↦ Real.sqrt ((k : ℝ) + 1)) (2 * β + γ) (Filter.Eventually.of_forall sqrt_succ_bounds)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  · refine (eventually_poly_le_exp hβ 1 1).mono fun k hk j ↦ ⟨Real.exp_pos _, ?_⟩
    simp only [distortedBallFinsetGradedWeight, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_one, one_mul, pow_one] at hk
    have hexp_le : Real.exp (-β * (k : ℝ) - γ * ((j : ℕ) : ℝ)) ≤ Real.exp (-β * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (j : ℕ))])
    rw [Real.mul_self_sqrt (by positivity), le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans <| by
      rw [neg_mul, Real.exp_neg]
      exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (hk.trans_eq (mul_one _).symm)
  · refine Filter.Eventually.of_forall fun k c ↦ ?_
    have hw_pos : ∀ j : Fin (k + 1), 0 < distortedBallFinsetGradedWeight β γ k j :=
      fun _ ↦ Real.exp_pos _
    refine ⟨(inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr ?_, ?_⟩
    · simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        l2LatticeNorm_le_sqrt_card_mul_infLatticeNorm hw_pos c
    · exact (infLatticeNorm_le_l2LatticeNorm _ c).trans ((one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (sqrt_succ_bounds k).1 (l2LatticeNorm_nonneg _ c)))
  · exact tendsto_graded_covol β γ

/-- Projective monomial-basis rank index type `Fin ((k + d).choose d)` of cardinality
$\binom{k + d}{d}$ in arbitrary dimension `d : ℕ`, with uniform metric weight $e^{-\beta k}$. -/
noncomputable def distortedBallFinsetSimplexWeight (β : ℝ) (d k : ℕ) :
    Fin ((k + d).choose d) → ℝ :=
  fun _ ↦ Real.exp (-β * (k : ℝ))

private lemma tendsto_factorial_mul_choose_div_pow (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (d.factorial : ℝ) * (((k + d).choose d : ℕ) : ℝ) / (k : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hfactor : Filter.Tendsto (fun k : ℕ ↦ 1 + ((m + 1 : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat ((m + 1 : ℕ) : ℝ))
    have hprod := hfactor.mul ih
    rw [mul_one] at hprod
    refine hprod.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only
    have hk_ne : (k : ℝ) ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hstep_nat : (m + 1).factorial * (k + (m + 1)).choose (m + 1) =
        (k + 1 + m) * (m.factorial * (k + m).choose m) := by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose k (m + 1),
        ← Nat.ascFactorial_eq_factorial_mul_choose k m, Nat.ascFactorial_succ]
    have hstep_real : (((m + 1).factorial : ℝ) * (((k + (m + 1)).choose (m + 1) : ℕ) : ℝ)) =
        ((k : ℝ) + ((m + 1 : ℕ) : ℝ)) * ((m.factorial : ℝ) * (((k + m).choose m : ℕ) : ℝ)) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hstep_nat
      push_cast at hcast ⊢
      rw [hcast]
      ring
    rw [hstep_real, pow_succ']
    field_simp

/-- Asymptotic Hilbert–Samuel growth of the projective monomial rank $\binom{k + d}{d}$:
$((d + 1)! \cdot \binom{k + d}{d} \cdot k) / k^{d + 1} \to d + 1$ for every $d \in \mathbb{N}$. -/
theorem distortedBallFinset_tendsto_simplex_rank (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ ((d + 1).factorial : ℝ) *
      ((((k + d).choose d : ℕ) : ℝ) * (k : ℝ)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds ((d + 1 : ℕ) : ℝ)) := by
  have hbase := (tendsto_factorial_mul_choose_div_pow d).const_mul ((d + 1 : ℕ) : ℝ)
  rw [mul_one] at hbase
  refine hbase.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

private lemma choose_le_const_mul_add_one_pow (k d : ℕ) :
    (k + d).choose d ≤ ((d + 1) ^ d) * (k + 1) ^ d := by
  have hbound : (k + 1).ascFactorial d ≤ (k + 1 + d) ^ d := by
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Nat.ascFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) m))
  calc
    (k + d).choose d ≤ d.factorial * (k + d).choose d :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
    _ = (k + 1).ascFactorial d := (Nat.ascFactorial_eq_factorial_mul_choose k d).symm
    _ ≤ (k + 1 + d) ^ d := hbound
    _ ≤ ((d + 1) * (k + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = ((d + 1) ^ d) * (k + 1) ^ d := Nat.mul_pow (d + 1) (k + 1) d

private lemma nonempty_fin_choose (k d : ℕ) : Nonempty (Fin ((k + d).choose d)) :=
  ⟨⟨0, Nat.choose_pos (Nat.le_add_left d k)⟩⟩

private lemma tendsto_simplex_covol (d : ℕ) (β : ℝ) :
    Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) *
      (-∑ i, Real.log (distortedBallFinsetSimplexWeight β d k i)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β)) := by
  refine ((distortedBallFinset_tendsto_simplex_rank d).mul_const β).congr'
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hsum : -∑ i : Fin ((k + d).choose d),
      Real.log (distortedBallFinsetSimplexWeight β d k i) =
      (((k + d).choose d : ℕ) : ℝ) * (β * (k : ℝ)) := by
    simp only [distortedBallFinsetSimplexWeight, Real.log_exp, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  ring

/-- Exponentially rescaled Euclidean lattice norm $e^s \lVert c \rVert_{2, w}$. -/
noncomputable def l2LatticeNormExpScaled {ι : Type*} [Fintype ι] (s : ℝ) (w : ι → ℝ)
    (c : ι → ℤ) : ℝ := Real.exp s * l2LatticeNorm w c

/-- Definitional unfolding of `l2LatticeNormExpScaled`. -/
theorem l2LatticeNormExpScaled_def {ι : Type*} [Fintype ι] (s : ℝ) (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNormExpScaled s w c = Real.exp s * l2LatticeNorm w c := rfl

@[scoped simp] theorem l2LatticeNormExpScaled_zero {ι : Type*} [Fintype ι] (s : ℝ) (w : ι → ℝ) :
    l2LatticeNormExpScaled s w 0 = 0 := by simp [l2LatticeNormExpScaled]

/-- Absorbing the exponential factor $e^s$ into the coordinate weights of `l2LatticeNorm`. -/
theorem l2LatticeNormExpScaled_eq_scale_weight {ι : Type*} [Fintype ι] (s : ℝ)
    (w : ι → ℝ) (c : ι → ℤ) :
    l2LatticeNormExpScaled s w c = l2LatticeNorm (fun i ↦ Real.exp s * w i) c :=
  (l2LatticeNorm_scale_weight (Real.exp_pos s).le w c).symm

/-- Exact equality between `distortedBallFinset` of `l2LatticeNormExpScaled s w` and the
undistorted $L^2$ ball of the rescaled weights `exp s * w i`. -/
theorem distortedBallFinset_l2LatticeNormExpScaled_eq {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (s : ℝ) (R : ℝ) :
    distortedBallFinset w (l2LatticeNormExpScaled s w) (Real.exp s) R =
      distortedBallFinset (fun i ↦ Real.exp s * w i)
        (l2LatticeNorm (fun i ↦ Real.exp s * w i)) 1 R := by
  ext c
  have hw_scaled : ∀ i, 0 < Real.exp s * w i := fun i ↦ mul_pos (Real.exp_pos s) (hw i)
  have hlo1 : ∀ d, Real.exp s * l2LatticeNorm w d ≤ l2LatticeNormExpScaled s w d := fun _ ↦ le_rfl
  have hlo2 : ∀ d, 1 * l2LatticeNorm (fun i ↦ Real.exp s * w i) d ≤
      l2LatticeNorm (fun i ↦ Real.exp s * w i) d := fun _ ↦ by rw [one_mul]
  rw [distortedBallFinset_mem_iff hw (Real.exp_pos s) hlo1 R c,
    distortedBallFinset_mem_iff hw_scaled zero_lt_one hlo2 R c,
    l2LatticeNormExpScaled_eq_scale_weight]

/-- General exponential-distortion downward shift theorem on rank-$\binom{k + d}{d}$ towers. -/
theorem distortedBallFinset_tendsto_exp_distortion_general (d : ℕ)
    (w : (k : ℕ) → Fin ((k + d).choose d) → ℝ) (α V : ℝ)
    (hw : ∀ᶠ k in Filter.atTop, ∀ i, 0 < w k i ∧
      w k i ≤ Real.exp (-α * (k : ℝ)) / Real.sqrt (((k + d).choose d : ℕ) : ℝ))
    (hcovol : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w k i)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V)) :
    Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * Real.log ((distortedBallFinset (w k)
        (l2LatticeNormExpScaled (α * (k : ℝ)) (w k)) (Real.exp (α * (k : ℝ))) 1).card : ℝ) /
        (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (V - ((d + 1 : ℕ) : ℝ) * α)) := by
  let w' : (k : ℕ) → Fin ((k + d).choose d) → ℝ := fun k i ↦ Real.exp (α * (k : ℝ)) * w k i
  have hcovol' : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * (-∑ i, Real.log (w' k i)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (V - ((d + 1 : ℕ) : ℝ) * α)) := by
    refine (hcovol.sub ((distortedBallFinset_tendsto_simplex_rank d).mul_const α)).congr'
      (hw.mono fun k hwk ↦ ?_)
    dsimp only
    have hsum : -∑ i : Fin ((k + d).choose d), Real.log (w' k i) =
        (-∑ i, Real.log (w k i)) - (((k + d).choose d : ℕ) : ℝ) * (α * (k : ℝ)) := by
      have hpt : ∀ i, Real.log (w' k i) = α * (k : ℝ) + Real.log (w k i) := fun i ↦ by
        dsimp only [w']
        rw [Real.log_mul (Real.exp_pos _).ne' (hwk i).1.ne', Real.log_exp]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    ring
  have h := @tendsto_logCard_of_poly_distortion d 0 ((d + 1) ^ d)
    (fun k ↦ Fin ((k + d).choose d)) _ (fun k ↦ nonempty_fin_choose k d)
    w' (fun k ↦ l2LatticeNorm (w' k)) (fun _ ↦ 1) (V - ((d + 1 : ℕ) : ℝ) * α)
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by simp⟩)
    (Filter.Eventually.of_forall fun k ↦ by
      simpa only [Fintype.card_fin] using choose_le_const_mul_add_one_pow k d)
    ?_ (Filter.Eventually.of_forall fun _ _ ↦ by simp) hcovol'
  · refine h.congr' (hw.mono fun k hwk ↦ ?_)
    dsimp only
    rw [inv_one, ← distortedBallFinset_l2LatticeNormExpScaled_eq (fun i ↦ (hwk i).1)
      (α * (k : ℝ)) 1]
  · refine hw.mono fun k hwk i ↦ ⟨mul_pos (Real.exp_pos _) (hwk i).1, ?_⟩
    simp only [w', one_mul, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left (hwk i).2 (Real.exp_pos _).le).trans_eq ?_
    rw [neg_mul, show Real.exp (α * (k : ℝ)) *
        (Real.exp (-(α * (k : ℝ))) / Real.sqrt (((k + d).choose d : ℕ) : ℝ)) =
      (Real.exp (α * (k : ℝ)) * Real.exp (-(α * (k : ℝ)))) /
        Real.sqrt (((k + d).choose d : ℕ) : ℝ) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Concrete exponential-distortion counterexample on `distortedBallFinsetSimplexWeight β d k`:
for `α < β`, multiplying the $L^2$ norm by `exp(α * k)` shifts the limit to
`(d + 1) * β - (d + 1) * α`. -/
theorem distortedBallFinset_tendsto_simplex_exp_shift (d : ℕ) {α β : ℝ} (hαβ : α < β) :
    Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) * Real.log ((distortedBallFinset
        (distortedBallFinsetSimplexWeight β d k)
        (l2LatticeNormExpScaled (α * (k : ℝ)) (distortedBallFinsetSimplexWeight β d k))
        (Real.exp (α * (k : ℝ))) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β - ((d + 1 : ℕ) : ℝ) * α)) := by
  refine distortedBallFinset_tendsto_exp_distortion_general d
    (distortedBallFinsetSimplexWeight β d) α (((d + 1 : ℕ) : ℝ) * β) ?_
    (tendsto_simplex_covol d β)
  refine (eventually_poly_le_exp (sub_pos.mpr hαβ) d ((d + 1) ^ d)).mono fun k hk _ ↦
    ⟨Real.exp_pos _, ?_⟩
  simp only [distortedBallFinsetSimplexWeight]
  have hch_pos : 0 < (((k + d).choose d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left d k)
  have hsqrt_le_ch : Real.sqrt (((k + d).choose d : ℕ) : ℝ) ≤ (((k + d).choose d : ℕ) : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (((k + d).choose d : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left d k)
    have hsq : (((k + d).choose d : ℕ) : ℝ) ≤ (((k + d).choose d : ℕ) : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hch_pos.le)
  have hch_poly : (((k + d).choose d : ℕ) : ℝ) ≤ (((d + 1) ^ d : ℕ) : ℝ) * ((k : ℝ) + 1) ^ d := by
    exact_mod_cast choose_le_const_mul_add_one_pow k d
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hch_pos)]
  refine (mul_le_mul_of_nonneg_left ((hsqrt_le_ch.trans hch_poly).trans hk)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Undistorted $L^2$ ball on the rank-$\binom{k + d}{d}$ projective monomial lattice in arbitrary
dimension `d : ℕ`: for `β > 0`, the normalized log-cardinality converges to `(d + 1) * β`. -/
theorem distortedBallFinset_tendsto_simplex_l2 (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) * Real.log ((distortedBallFinset
      (distortedBallFinsetSimplexWeight β d k)
      (l2LatticeNorm (distortedBallFinsetSimplexWeight β d k)) 1 1).card : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β)) := by
  have h0 := distortedBallFinset_tendsto_simplex_exp_shift d (α := 0) hβ
  rw [mul_zero, sub_zero] at h0
  refine h0.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hnorm : ∀ c, l2LatticeNormExpScaled 0 (distortedBallFinsetSimplexWeight β d k) c =
      l2LatticeNorm (distortedBallFinsetSimplexWeight β d k) c := fun _ ↦ by
    simp [l2LatticeNormExpScaled]
  rw [zero_mul, Real.exp_zero, distortedBallFinset_congr_norm _ hnorm 1 1]

/-- Sharpness of subexponential distortion in `tendsto_logCard_of_subexp_distortion`:
for every dimension `d : ℕ` and parameters `0 < α < β`, exponential distortion `exp(α * k)`
strictly shifts the normalized log-cardinality limit downward by `(d + 1) * α > 0`. -/
theorem distortedBallFinset_simplex_exp_strict_shift (d : ℕ) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) :
    Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) * Real.log ((distortedBallFinset
        (distortedBallFinsetSimplexWeight β d k)
        (l2LatticeNorm (distortedBallFinsetSimplexWeight β d k)) 1 1).card : ℝ) /
        (k : ℝ) ^ (d + 1)) Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β)) ∧
      Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) * Real.log ((distortedBallFinset
        (distortedBallFinsetSimplexWeight β d k)
        (l2LatticeNormExpScaled (α * (k : ℝ)) (distortedBallFinsetSimplexWeight β d k))
        (Real.exp (α * (k : ℝ))) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β - ((d + 1 : ℕ) : ℝ) * α)) ∧
      ((d + 1 : ℕ) : ℝ) * β - ((d + 1 : ℕ) : ℝ) * α < ((d + 1 : ℕ) : ℝ) * β := by
  have hshift_pos : 0 < ((d + 1 : ℕ) : ℝ) * α := mul_pos (by positivity) hα
  exact ⟨distortedBallFinset_tendsto_simplex_l2 d (lt_trans hα hαβ),
    distortedBallFinset_tendsto_simplex_exp_shift d hαβ, by linarith⟩

end ConcreteTowersAndCounterexample

end AlgebraicGeometry.Arakelov.CovectorVolume
