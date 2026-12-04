module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multidimensional Lax–Friedrichs Finite-Difference Scheme for Kružkov Conservation Laws

Discrete monotone Lax–Friedrichs scheme on $\mathbb{Z}^d$, its conservation form, monotonicity,
$L^\infty$ invariance, discrete $L^1$ contraction, discrete Kružkov entropy inequality, and
piecewise-constant continuum extension with uniform $L^1$ space-time modulus bounds for compactly
supported Lipschitz initial data.

## Main declarations

- Lattice geometry and summation by parts: `gridBox`, `gridBox_sum_sub_shift_eq_zero`,
  `gridBox_sum_mul_sub_shift`.
- Lax–Friedrichs scheme: `lfMaxSpeed`, `lfLam`, `lfPlus`, `lfMinus`, `lfFlux`, `lfEntFlux`,
  `lfStep`, `lfStep_eq_conservation`, `lfStep_mono`, `lfStep_mem_Icc`, `lfIter_l1_contraction`,
  `lfStep_entropy_le`, `abs_lfEntFlux_sub_kruzkovVectorFlux`.
- Piecewise-constant extension and uniform bounds: `gridPt`, `gridIndex`, `gridCell`,
  `integral_comp_gridIndex`, `lfApprox`, `lfApprox_abs_le`, `lfApprox_measurable`,
  `lfApprox_zero_l1_le`, `lfApprox_spatial_shift_le`, `lfApprox_time_diff_le`,
  `lfApprox_discrete_entropy_ineq`.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

section GridBox

variable {d : ℕ}

/-- Finite integer lattice cube $[-N, N]^d \subseteq \mathbb{Z}^d$. -/
def gridBox (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun (_ : Fin d) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Coordinatewise characterization of membership in `gridBox N`. -/
lemma mem_gridBox {N : ℕ} {j : Fin d → ℤ} :
    j ∈ gridBox N ↔ ∀ i : Fin d, -(N : ℤ) ≤ j i ∧ j i ≤ (N : ℤ) := by
  simp [gridBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Absolute-value characterization of membership in `gridBox N`. -/
lemma mem_gridBox_abs {N : ℕ} {j : Fin d → ℤ} :
    j ∈ gridBox N ↔ ∀ i : Fin d, |j i| ≤ (N : ℤ) := by
  simp only [mem_gridBox, abs_le]

/-- Monotonicity of `gridBox` in its radius parameter. -/
lemma gridBox_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    gridBox (d := d) N₁ ⊆ gridBox (d := d) N₂ := fun _ hj ↦
  mem_gridBox.mpr fun i ↦ by have := mem_gridBox.mp hj i; omega

/-- Cardinality of the lattice cube `gridBox N` is $(2N + 1)^d$. -/
lemma card_gridBox (N : ℕ) : (gridBox (d := d) N).card = (2 * N + 1) ^ d := by
  simp only [gridBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

/-- Shifting a point of `gridBox N` by $+e_i$ stays in `gridBox (N + 1)`. -/
lemma add_single_mem_gridBox {N : ℕ} {j : Fin d → ℤ} (hj : j ∈ gridBox N) (i : Fin d) :
    j + Pi.single i 1 ∈ gridBox (N + 1) :=
  mem_gridBox.mpr fun m ↦ by
    have hm := mem_gridBox.mp hj m
    by_cases hmi : m = i
    · subst hmi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero]; omega

/-- Shifting a point of `gridBox N` by $-e_i$ stays in `gridBox (N + 1)`. -/
lemma sub_single_mem_gridBox {N : ℕ} {j : Fin d → ℤ} (hj : j ∈ gridBox N) (i : Fin d) :
    j - Pi.single i 1 ∈ gridBox (N + 1) :=
  mem_gridBox.mpr fun m ↦ by
    have hm := mem_gridBox.mp hj m
    by_cases hmi : m = i
    · subst hmi; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hmi, sub_zero]; omega

/-- Shifting a point outside `gridBox (N + 1)` by $+e_i$ remains outside `gridBox N`. -/
lemma add_single_notMem_gridBox {N : ℕ} {j : Fin d → ℤ} (hj : j ∉ gridBox (N + 1)) (i : Fin d) :
    j + Pi.single i 1 ∉ gridBox N := fun h ↦
  hj (by simpa using sub_single_mem_gridBox h i)

/-- Shifting a point outside `gridBox (N + 1)` by $-e_i$ remains outside `gridBox N`. -/
lemma sub_single_notMem_gridBox {N : ℕ} {j : Fin d → ℤ} (hj : j ∉ gridBox (N + 1)) (i : Fin d) :
    j - Pi.single i 1 ∉ gridBox N := fun h ↦
  hj (by simpa using add_single_mem_gridBox h i)

/-- Discrete telescoping identity on `gridBox K` for a function supported in `gridBox M` with
$M + 1 \le K$. -/
lemma gridBox_sum_shift_eq {M K : ℕ} (hMK : M + 1 ≤ K) (i : Fin d) {g : (Fin d → ℤ) → ℝ}
    (hg : ∀ j ∉ gridBox M, g j = 0) :
    ∑ j ∈ gridBox K, g (j - Pi.single i 1) = ∑ j ∈ gridBox K, g j := by
  have h1 : ∑ j ∈ gridBox K, g (j - Pi.single i 1) =
      ∑ j ∈ (gridBox K).image (· - Pi.single i 1), g j :=
    (Finset.sum_image fun _ _ _ _ h ↦ sub_left_injective h).symm
  have hsub1 : gridBox M ⊆ (gridBox K).image (· - Pi.single i 1) := fun j hj ↦
    Finset.mem_image.mpr ⟨j + Pi.single i 1,
      gridBox_mono hMK (add_single_mem_gridBox hj i), by simp⟩
  rw [h1, ← Finset.sum_subset hsub1 (fun j _ hj ↦ hg j hj),
    Finset.sum_subset (gridBox_mono (by omega : M ≤ K)) (fun j _ hj ↦ hg j hj)]

/-- Discrete divergence of a function supported in `gridBox M` sums to $0$ over `gridBox K`
($M + 1 \le K$). -/
lemma gridBox_sum_sub_shift_eq_zero {M K : ℕ} (hMK : M + 1 ≤ K) (i : Fin d)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ j ∉ gridBox M, g j = 0) :
    ∑ j ∈ gridBox K, (g j - g (j - Pi.single i 1)) = 0 := by
  rw [Finset.sum_sub_distrib, gridBox_sum_shift_eq hMK i hg, sub_self]

/-- Discrete spatial summation by parts on `gridBox K` when the test weight $\psi$ vanishes outside
`gridBox M` with $M + 2 \le K$. -/
lemma gridBox_sum_mul_sub_shift {M K : ℕ} (hMK : M + 2 ≤ K) (i : Fin d)
    {ψ q : (Fin d → ℤ) → ℝ} (hψ : ∀ j ∉ gridBox M, ψ j = 0) :
    -(∑ j ∈ gridBox K, ψ j * (q j - q (j - Pi.single i 1))) =
      ∑ j ∈ gridBox K, (ψ (j + Pi.single i 1) - ψ j) * q j := by
  have hg : ∀ j ∉ gridBox (M + 1), ψ (j + Pi.single i 1) * q j = 0 := fun j hj ↦ by
    simp [hψ _ (add_single_notMem_gridBox hj i)]
  have hsh' : ∑ j ∈ gridBox K, ψ j * q (j - Pi.single i 1) =
      ∑ j ∈ gridBox K, ψ (j + Pi.single i 1) * q j := by
    simpa using gridBox_sum_shift_eq (M := M + 1) (K := K) (by omega) i hg
  simp_rw [mul_sub, Finset.sum_sub_distrib, hsh', neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Finite discrete time summation by parts for sequences with $\psi(0) = \psi(N) = 0$. -/
lemma range_sum_mul_sub_succ {N : ℕ} {a ψ : ℕ → ℝ} (h0 : ψ 0 = 0) (hN : ψ N = 0) :
    -(∑ n ∈ Finset.range N, ψ (n + 1) * (a (n + 1) - a n)) =
      ∑ n ∈ Finset.range N, (ψ (n + 1) - ψ n) * a n := by
  have hshift : ∑ n ∈ Finset.range N, ψ (n + 1) * a (n + 1) =
      ∑ n ∈ Finset.range N, ψ n * a n := by
    have h1 := Finset.sum_range_succ' (fun n ↦ ψ n * a n) N
    have h2 := Finset.sum_range_succ (fun n ↦ ψ n * a n) N
    linarith [show ψ 0 * a 0 = 0 by simp [h0], show ψ N * a N = 0 by simp [hN]]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hshift, neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

end GridBox

section LaxFriedrichsAlgebra

variable {d : ℕ}

/-- Lax–Friedrichs numerical wave-speed bound $M = \max(\sup_{|s| \le B} \|F'(s)\|, 1) \ge 1$. -/
noncomputable def lfMaxSpeed (F : ℝ → EuclideanSpace ℝ (Fin d)) (B : ℝ) : ℝ :=
  max (sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B)) 1

/-- The Lax–Friedrichs wave-speed bound `lfMaxSpeed F B` is at least $1$. -/
lemma one_le_lfMaxSpeed (F : ℝ → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    1 ≤ lfMaxSpeed F B := le_max_right _ _

/-- The Lax–Friedrichs wave-speed bound `lfMaxSpeed F B` is strictly positive. -/
lemma lfMaxSpeed_pos (F : ℝ → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    0 < lfMaxSpeed F B := lt_of_lt_of_le zero_lt_one (one_le_lfMaxSpeed F B)

/-- Lipschitz bound on a $C^1$ flux $F$ over $[-B, B]$ with constant `lfMaxSpeed F B`. -/
lemma norm_flux_sub_le_lfMaxSpeed {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) :
    ‖F a - F b‖ ≤ lfMaxSpeed F B * |a - b| := by
  have hbdd : BddAbove ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B) :=
    (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      ((hF.continuous_deriv le_rfl).norm.continuousOn)
  have hbound : ∀ s ∈ Set.Icc (-B) B, ‖deriv F s‖ ≤ lfMaxSpeed F B := fun s hs ↦
    (le_csSup hbdd ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs] using (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hF.differentiable one_ne_zero).differentiableAt) hbound hb ha

/-- Coordinatewise Lipschitz bound on $C^1$ flux $F$ on $[-B, B]$ with constant `lfMaxSpeed F B`. -/
lemma abs_flux_apply_sub_le_lfMaxSpeed {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (i : Fin d) :
    |F a i - F b i| ≤ lfMaxSpeed F B * |a - b| := by
  rw [show |F a i - F b i| = ‖(F a - F b) i‖ by simp [Real.norm_eq_abs]]
  exact (PiLp.norm_apply_le (F a - F b) i).trans (norm_flux_sub_le_lfMaxSpeed hF ha hb)

/-- CFL mesh ratio $\lambda = \frac{1}{2 d M}$. -/
noncomputable def lfLam (d : ℕ) (M : ℝ) : ℝ := 1 / (2 * (d : ℝ) * M)

/-- The CFL ratio `lfLam d M` is strictly positive for $d \ge 1$ and $M > 0$. -/
lemma lfLam_pos (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) : 0 < lfLam d M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold lfLam; positivity

/-- Right-going split Lax–Friedrichs flux $g_i^+(s) = s - \frac{F_i(s)}{2 M}$. -/
noncomputable def lfPlus (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (i : Fin d) (s : ℝ) : ℝ :=
  s - F s i / (2 * M)

/-- Left-going split Lax–Friedrichs flux $g_i^-(s) = s + \frac{F_i(s)}{2 M}$. -/
noncomputable def lfMinus (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (i : Fin d) (s : ℝ) : ℝ :=
  s + F s i / (2 * M)

/-- The split Lax–Friedrichs fluxes satisfy $g_i^+(s) + g_i^-(s) = 2 s$. -/
lemma lfPlus_add_lfMinus (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (i : Fin d) (s : ℝ) :
    lfPlus F M i s + lfMinus F M i s = 2 * s := by
  unfold lfPlus lfMinus; ring

/-- Monotonicity of `lfPlus F (lfMaxSpeed F B) i` on $[-B, B]$ for a $C^1$ flux $F$. -/
lemma lfPlus_mono {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) {B : ℝ}
    {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (hab : a ≤ b) (i : Fin d) :
    lfPlus F (lfMaxSpeed F B) i a ≤ lfPlus F (lfMaxSpeed F B) i b := by
  set M := lfMaxSpeed F B; have hM : 0 < M := lfMaxSpeed_pos F B
  have hlip := abs_flux_apply_sub_le_lfMaxSpeed hF hb ha i
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
  have hdiv : (F b i - F a i) / (2 * M) ≤ (b - a) / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [(abs_le.mp hlip).2]
  unfold lfPlus
  linarith [show F b i / (2 * M) - F a i / (2 * M) = (F b i - F a i) / (2 * M) by ring]

/-- Monotonicity of `lfMinus F (lfMaxSpeed F B) i` on $[-B, B]$ for a $C^1$ flux $F$. -/
lemma lfMinus_mono {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) {B : ℝ}
    {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (hab : a ≤ b) (i : Fin d) :
    lfMinus F (lfMaxSpeed F B) i a ≤ lfMinus F (lfMaxSpeed F B) i b := by
  set M := lfMaxSpeed F B; have hM : 0 < M := lfMaxSpeed_pos F B
  have hlip := abs_flux_apply_sub_le_lfMaxSpeed hF hb ha i
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
  have hdiv : -((b - a) / 2) ≤ (F b i - F a i) / (2 * M) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.mp hlip).1]
  unfold lfMinus
  linarith [show F b i / (2 * M) - F a i / (2 * M) = (F b i - F a i) / (2 * M) by ring]

/-- Lipschitz bound with constant $3/2$ for `lfPlus F (lfMaxSpeed F B) i` on $[-B, B]$. -/
lemma abs_lfPlus_sub_le {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) {B : ℝ}
    {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (i : Fin d) :
    |lfPlus F (lfMaxSpeed F B) i a - lfPlus F (lfMaxSpeed F B) i b| ≤ 3 / 2 * |a - b| := by
  set M := lfMaxSpeed F B; have hM : 0 < M := lfMaxSpeed_pos F B
  have hlip := abs_flux_apply_sub_le_lfMaxSpeed hF ha hb i
  rw [show lfPlus F M i a - lfPlus F M i b = (a - b) - (F a i - F b i) / (2 * M) by
    unfold lfPlus; ring]
  have hdiv : |(F a i - F b i) / (2 * M)| ≤ (1 / 2) * |a - b| := by
    rw [abs_div, abs_of_pos (show 0 < 2 * M by positivity), div_le_iff₀ (by positivity)]; linarith
  exact (abs_sub _ _).trans (by linarith)

/-- Lipschitz bound with constant $3/2$ for `lfMinus F (lfMaxSpeed F B) i` on $[-B, B]$. -/
lemma abs_lfMinus_sub_le {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) {B : ℝ}
    {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (i : Fin d) :
    |lfMinus F (lfMaxSpeed F B) i a - lfMinus F (lfMaxSpeed F B) i b| ≤ 3 / 2 * |a - b| := by
  set M := lfMaxSpeed F B; have hM : 0 < M := lfMaxSpeed_pos F B
  have hlip := abs_flux_apply_sub_le_lfMaxSpeed hF ha hb i
  rw [show lfMinus F M i a - lfMinus F M i b = (a - b) + (F a i - F b i) / (2 * M) by
    unfold lfMinus; ring]
  have hdiv : |(F a i - F b i) / (2 * M)| ≤ (1 / 2) * |a - b| := by
    rw [abs_div, abs_of_pos (show 0 < 2 * M by positivity), div_le_iff₀ (by positivity)]; linarith
  exact (abs_add_le _ _).trans (by linarith)

/-- Numerical Lax–Friedrichs flux $H_i(a, b) = M (g_i^-(a) - g_i^+(b)) = \frac{F_i(a)+F_i(b)}{2} +
M (a - b)$. -/
noncomputable def lfFlux (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (i : Fin d) (a b : ℝ) : ℝ :=
  M * (lfMinus F M i a - lfPlus F M i b)

/-- Consistency of the numerical flux `lfFlux`: $H_i(s, s) = F_i(s)$ when $M \ne 0$. -/
lemma lfFlux_self (F : ℝ → EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : M ≠ 0) (i : Fin d) (s : ℝ) :
    lfFlux F M i s s = F s i := by
  unfold lfFlux lfMinus lfPlus; field_simp [hM]; ring

/-- Numerical Kružkov entropy flux $Q_i(a, b; k) = H_i(a \vee k, b \vee k) -
H_i(a \wedge k, b \wedge k)$. -/
noncomputable def lfEntFlux (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (k : ℝ) (i : Fin d)
    (a b : ℝ) : ℝ :=
  lfFlux F M i (max a k) (max b k) - lfFlux F M i (min a k) (min b k)

/-- Max–min identity for `kruzkovVectorFlux`: $q(a; k) = F(a \vee k) - F(a \wedge k)$. -/
lemma kruzkovVectorFlux_eq_max_min (F : ℝ → EuclideanSpace ℝ (Fin d)) (k a : ℝ) :
    kruzkovVectorFlux F k a = F (max a k) - F (min a k) := by
  rw [kruzkovVectorFlux_apply]
  rcases lt_trichotomy a k with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr hlt), max_eq_right hlt.le, min_eq_left hlt.le,
      neg_one_smul, neg_sub]
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), max_eq_left hgt.le, min_eq_right hgt.le, one_smul]

/-- Consistency of `lfEntFlux`: $Q_i(a, a; k) = q_i(a; k)$ when $M \ne 0$. -/
lemma lfEntFlux_self (F : ℝ → EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : M ≠ 0) (k : ℝ) (i : Fin d)
    (a : ℝ) : lfEntFlux F M k i a a = (kruzkovVectorFlux F k a) i := by
  rw [lfEntFlux, lfFlux_self F hM, lfFlux_self F hM, kruzkovVectorFlux_eq_max_min]; rfl

/-- Consistency error bound for `lfEntFlux` against `kruzkovVectorFlux` on $[-B, B]$. -/
lemma abs_lfEntFlux_sub_kruzkovVectorFlux {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (k : ℝ) (i : Fin d) :
    |lfEntFlux F (lfMaxSpeed F B) k i a b - (kruzkovVectorFlux F k a) i| ≤
      3 * lfMaxSpeed F B * |b - a| := by
  set M := lfMaxSpeed F B; have hM : 0 < M := lfMaxSpeed_pos F B
  rw [← lfEntFlux_self F hM.ne' k i a]
  have hdiff : ∀ c₁ c₂ : ℝ, lfFlux F M i c₁ c₂ - lfFlux F M i c₁ c₁ =
      M * (lfPlus F M i c₁ - lfPlus F M i c₂) := fun c₁ c₂ ↦ by unfold lfFlux; ring
  have hsplit : lfEntFlux F M k i a b - lfEntFlux F M k i a a =
      M * (lfPlus F M i (max a k) - lfPlus F M i (max b k)) -
        M * (lfPlus F M i (min a k) - lfPlus F M i (min b k)) := by
    unfold lfEntFlux
    linarith [hdiff (max a k) (max b k), hdiff (min a k) (min b k)]
  rw [hsplit]
  by_cases h1 : B < k
  · rw [max_eq_right (ha.2.trans h1.le), max_eq_right (hb.2.trans h1.le),
      min_eq_left (ha.2.trans h1.le), min_eq_left (hb.2.trans h1.le), sub_self, mul_zero,
      zero_sub, abs_neg, abs_mul, abs_of_pos hM]
    have hbd := abs_lfPlus_sub_le hF ha hb i; rw [abs_sub_comm a b] at hbd
    nlinarith [abs_nonneg (b - a)]
  · by_cases h2 : k < -B
    · rw [max_eq_left (h2.le.trans ha.1), max_eq_left (h2.le.trans hb.1),
        min_eq_right (h2.le.trans ha.1), min_eq_right (h2.le.trans hb.1), sub_self, mul_zero,
        sub_zero, abs_mul, abs_of_pos hM]
      have hbd := abs_lfPlus_sub_le hF ha hb i; rw [abs_sub_comm a b] at hbd
      nlinarith [abs_nonneg (b - a)]
    · have hk : k ∈ Set.Icc (-B) B := ⟨not_lt.mp h2, not_lt.mp h1⟩
      have hb1 := abs_lfPlus_sub_le hF ⟨le_max_of_le_left ha.1, max_le ha.2 hk.2⟩
        ⟨le_max_of_le_left hb.1, max_le hb.2 hk.2⟩ i
      have hb2 := abs_lfPlus_sub_le hF ⟨le_min ha.1 hk.1, min_le_of_left_le ha.2⟩
        ⟨le_min hb.1 hk.1, min_le_of_left_le hb.2⟩ i
      have hmax_lip : |max a k - max b k| ≤ |b - a| := by
        rw [abs_sub_comm b a]; exact abs_max_sub_max_le_abs a b k
      have hmin_lip : |min a k - min b k| ≤ |b - a| := by
        rw [abs_le]
        rcases le_total a k with ha' | ha' <;> rcases le_total b k with hb' | hb' <;>
          simp only [min_eq_left, min_eq_right, ha', hb'] <;>
          constructor <;> linarith [le_abs_self (b - a), neg_abs_le (b - a)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hM]; nlinarith

/-- One step of the multidimensional Lax–Friedrichs scheme on $\mathbb{Z}^d$. -/
noncomputable def lfStep (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (U : (Fin d → ℤ) → ℝ) (j : Fin d → ℤ) : ℝ :=
  (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
    (lfPlus F M i (U (j + Pi.single i 1)) + lfMinus F M i (U (j - Pi.single i 1)))

/-- Conservative difference form of `lfStep` in terms of `lfFlux` for $d \ge 1$ and $M \ne 0$. -/
lemma lfStep_eq_conservation (hd : 1 ≤ d) (F : ℝ → EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : M ≠ 0) (U : (Fin d → ℤ) → ℝ) (j : Fin d → ℤ) :
    lfStep F M U j = U j - lfLam d M * ∑ i : Fin d,
      (lfFlux F M i (U j) (U (j + Pi.single i 1)) -
        lfFlux F M i (U (j - Pi.single i 1)) (U j)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : Fin d,
      lfFlux F M i (U j) (U (j + Pi.single i 1)) -
        lfFlux F M i (U (j - Pi.single i 1)) (U j) =
      M * (2 * U j - (lfPlus F M i (U (j + Pi.single i 1)) +
        lfMinus F M i (U (j - Pi.single i 1)))) := fun i ↦ by
    unfold lfFlux; rw [← lfPlus_add_lfMinus F M i (U j)]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold lfStep lfLam; field_simp [hd_ne, hM]; ring

/-- Constant lattice states are fixed points of `lfStep` for $d \ge 1$. -/
lemma lfStep_const (hd : 1 ≤ d) (F : ℝ → EuclideanSpace ℝ (Fin d)) (M c : ℝ) (j : Fin d → ℤ) :
    lfStep F M (fun _ ↦ c) j = c := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold lfStep
  simp_rw [lfPlus_add_lfMinus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_ne]

/-- Translation equivariance of one Lax–Friedrichs step `lfStep`. -/
lemma lfStep_shift (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (U : (Fin d → ℤ) → ℝ)
    (m j : Fin d → ℤ) :
    lfStep F M (fun k ↦ U (k + m)) j = lfStep F M U (j + m) := by
  unfold lfStep; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [add_right_comm j (Pi.single i 1) m, sub_add_eq_add_sub]

/-- Translation equivariance of $n$-step Lax–Friedrichs iterates `(lfStep F M)^[n]`. -/
lemma lfIter_shift (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) (U : (Fin d → ℤ) → ℝ)
    (m : Fin d → ℤ) (n : ℕ) :
    (lfStep F M)^[n] (fun k ↦ U (k + m)) = fun j ↦ (lfStep F M)^[n] U (j + m) := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [show lfStep F M (fun k ↦ U (k + m)) = fun k ↦ lfStep F M U (k + m) from
      funext fun j ↦ lfStep_shift F M U m j, ih]

/-- Order-preserving monotonicity of `lfStep` on $[-B, B]$-valued states for $C^1$ flux $F$. -/
lemma lfStep_mono {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) {B : ℝ}
    {U V : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B) (hV : ∀ j, V j ∈ Set.Icc (-B) B)
    (hUV : ∀ j, U j ≤ V j) (j : Fin d → ℤ) :
    lfStep F (lfMaxSpeed F B) U j ≤ lfStep F (lfMaxSpeed F B) V j := by
  unfold lfStep
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact add_le_add (lfPlus_mono hF (hU _) (hV _) (hUV _) i)
    (lfMinus_mono hF (hU _) (hV _) (hUV _) i)

/-- Invariance of $[-B, B]$-valued states under `lfStep` ($d \ge 1$, $B \ge 0$, $C^1$ flux $F$). -/
lemma lfStep_mem_Icc (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {U : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B)
    (j : Fin d → ℤ) : lfStep F (lfMaxSpeed F B) U j ∈ Set.Icc (-B) B := by
  have hneg : ∀ k : Fin d → ℤ, (-B : ℝ) ∈ Set.Icc (-B) B := fun _ ↦ ⟨le_rfl, by linarith⟩
  have hpos : ∀ k : Fin d → ℤ, (B : ℝ) ∈ Set.Icc (-B) B := fun _ ↦ ⟨by linarith, le_rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [lfStep_const hd F (lfMaxSpeed F B) (-B) j] using
      lfStep_mono hF hneg hU (fun k ↦ (hU k).1) j
  · simpa [lfStep_const hd F (lfMaxSpeed F B) B j] using
      lfStep_mono hF hU hpos (fun k ↦ (hU k).2) j

/-- Invariance of $[-B, B]$-valued states under iterates of `lfStep` ($d \ge 1$, $B \ge 0$). -/
lemma lfIter_mem_Icc (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {U : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B) (n : ℕ)
    (j : Fin d → ℤ) : (lfStep F (lfMaxSpeed F B))^[n] U j ∈ Set.Icc (-B) B := by
  induction n generalizing j with
  | zero => exact hU j
  | succ n ih => rw [Function.iterate_succ_apply']; exact lfStep_mem_Icc hd hF hB ih j

/-- Finite speed of propagation for `lfStep`: agreement outside `gridBox N` extends to `N + 1`. -/
lemma lfStep_eq_of_eq_outside (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    {U V : (Fin d → ℤ) → ℝ} {N : ℕ} (h : ∀ j ∉ gridBox N, U j = V j) :
    ∀ j ∉ gridBox (N + 1), lfStep F M U j = lfStep F M V j := fun j hj ↦ by
  unfold lfStep; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [h _ (add_single_notMem_gridBox hj i), h _ (sub_single_notMem_gridBox hj i)]

/-- Finite speed of propagation for $n$ steps of `lfStep`: agreement outside `gridBox (N + n)`. -/
lemma lfIter_eq_of_eq_outside (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    {U V : (Fin d → ℤ) → ℝ} {N : ℕ} (h : ∀ j ∉ gridBox N, U j = V j) (n : ℕ) :
    ∀ j ∉ gridBox (N + n), (lfStep F M)^[n] U j = (lfStep F M)^[n] V j := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j hj; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lfStep_eq_of_eq_outside F M ih j (by simpa [Nat.add_assoc] using hj)

/-- Compact-support propagation for $n$ steps of `lfStep`: vanishing outside `gridBox (N + n)`. -/
lemma lfIter_eq_zero_outside (hd : 1 ≤ d) (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    {U : (Fin d → ℤ) → ℝ} {N : ℕ} (h : ∀ j ∉ gridBox N, U j = 0) (n : ℕ) :
    ∀ j ∉ gridBox (N + n), (lfStep F M)^[n] U j = 0 := by
  have hconst : ∀ m : ℕ, (lfStep F M)^[m] (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; exact funext (lfStep_const hd F M 0)
  intro j hj
  simpa [hconst n] using lfIter_eq_of_eq_outside F M (V := fun _ ↦ 0) h n j hj

/-- One-step discrete $L^1$ contraction for Lax–Friedrichs states agreeing outside `gridBox N`. -/
lemma lfStep_l1_contraction (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {U V : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B)
    (hV : ∀ j, V j ∈ Set.Icc (-B) B) {N K : ℕ} (hUV : ∀ j ∉ gridBox N, U j = V j)
    (hNK : N + 2 ≤ K) :
    ∑ j ∈ gridBox K, |lfStep F (lfMaxSpeed F B) U j - lfStep F (lfMaxSpeed F B) V j| ≤
      ∑ j ∈ gridBox K, |U j - V j| := by
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  let Wp : (Fin d → ℤ) → ℝ := fun j ↦ max (U j) (V j)
  let Wm : (Fin d → ℤ) → ℝ := fun j ↦ min (U j) (V j)
  have hWp : ∀ j, Wp j ∈ Set.Icc (-B) B := fun j ↦
    ⟨le_max_of_le_left (hU j).1, max_le (hU j).2 (hV j).2⟩
  have hWm : ∀ j, Wm j ∈ Set.Icc (-B) B := fun j ↦
    ⟨le_min (hU j).1 (hV j).1, min_le_of_left_le (hU j).2⟩
  have hpt : ∀ j, |lfStep F M U j - lfStep F M V j| ≤ lfStep F M Wp j - lfStep F M Wm j :=
    fun j ↦ by
      have h1 : max (lfStep F M U j) (lfStep F M V j) ≤ lfStep F M Wp j :=
        max_le (lfStep_mono hF hU hWp (fun k ↦ le_max_left _ _) j)
          (lfStep_mono hF hV hWp (fun k ↦ le_max_right _ _) j)
      have h2 : lfStep F M Wm j ≤ min (lfStep F M U j) (lfStep F M V j) :=
        le_min (lfStep_mono hF hWm hU (fun k ↦ min_le_left _ _) j)
          (lfStep_mono hF hWm hV (fun k ↦ min_le_right _ _) j)
      have habs : |lfStep F M U j - lfStep F M V j| =
          max (lfStep F M U j) (lfStep F M V j) - min (lfStep F M U j) (lfStep F M V j) := by
        rw [max_sub_min_eq_abs, abs_sub_comm]
      linarith
  refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
  have hcons : ∀ j, lfStep F M Wp j - lfStep F M Wm j = |U j - V j| - lfLam d M *
      ∑ i : Fin d, ((lfFlux F M i (Wp j) (Wp (j + Pi.single i 1)) -
          lfFlux F M i (Wm j) (Wm (j + Pi.single i 1))) -
        (lfFlux F M i (Wp (j - Pi.single i 1)) (Wp j) -
          lfFlux F M i (Wm (j - Pi.single i 1)) (Wm j))) := fun j ↦ by
    rw [lfStep_eq_conservation hd F hM.ne' Wp j, lfStep_eq_conservation hd F hM.ne' Wm j,
      abs_sub_comm (U j) (V j), ← max_sub_min_eq_abs (U j) (V j)]
    let f1 := fun i ↦ lfFlux F M i (Wp j) (Wp (j + Pi.single i 1))
    let f2 := fun i ↦ lfFlux F M i (Wp (j - Pi.single i 1)) (Wp j)
    let g1 := fun i ↦ lfFlux F M i (Wm j) (Wm (j + Pi.single i 1))
    let g2 := fun i ↦ lfFlux F M i (Wm (j - Pi.single i 1)) (Wm j)
    have hsum_eq : (∑ i : Fin d, (f1 i - f2 i)) - (∑ i : Fin d, (g1 i - g2 i)) =
        ∑ i : Fin d, ((f1 i - g1 i) - (f2 i - g2 i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Wp, Wm, f1, f2, g1, g2] at hsum_eq ⊢
    linarith [mul_sub (lfLam d M) (∑ i : Fin d, (f1 i - f2 i)) (∑ i : Fin d, (g1 i - g2 i)),
      congrArg (lfLam d M * ·) hsum_eq]
  rw [Finset.sum_congr rfl (fun j _ ↦ hcons j), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero : ∑ j ∈ gridBox K, ∑ i : Fin d,
      ((lfFlux F M i (Wp j) (Wp (j + Pi.single i 1)) -
          lfFlux F M i (Wm j) (Wm (j + Pi.single i 1))) -
        (lfFlux F M i (Wp (j - Pi.single i 1)) (Wp j) -
          lfFlux F M i (Wm (j - Pi.single i 1)) (Wm j))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let q : (Fin d → ℤ) → ℝ := fun j ↦
      lfFlux F M i (Wp j) (Wp (j + Pi.single i 1)) -
        lfFlux F M i (Wm j) (Wm (j + Pi.single i 1))
    have hq : ∀ j ∉ gridBox (N + 1), q j = 0 := fun j hj ↦ by
      have hj1 : j ∉ gridBox N := fun h ↦ hj (gridBox_mono (Nat.le_succ N) h)
      have hj2 : j + Pi.single i 1 ∉ gridBox N := add_single_notMem_gridBox hj i
      simp [q, Wp, Wm, hUV j hj1, hUV (j + Pi.single i 1) hj2]
    have htel := gridBox_sum_sub_shift_eq_zero (M := N + 1) (K := K) (by omega) i hq
    simpa [q] using htel
  rw [hzero, mul_zero, sub_zero]

/-- Multi-step discrete $L^1$ contraction for Lax–Friedrichs iterates. -/
lemma lfIter_l1_contraction (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {U V : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B)
    (hV : ∀ j, V j ∈ Set.Icc (-B) B) {N : ℕ} (hUV : ∀ j ∉ gridBox N, U j = V j)
    (n : ℕ) {K : ℕ} (hNK : N + n + 1 ≤ K) :
    ∑ j ∈ gridBox K, |(lfStep F (lfMaxSpeed F B))^[n] U j -
        (lfStep F (lfMaxSpeed F B))^[n] V j| ≤
      ∑ j ∈ gridBox N, |U j - V j| := by
  induction n generalizing K with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [← Finset.sum_subset (gridBox_mono (N₁ := N) (N₂ := K) (by omega))
      (fun j _ hj ↦ by simp [hUV j hj])]
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hstep := lfStep_l1_contraction hd hF (lfIter_mem_Icc hd hF hB hU n)
      (lfIter_mem_Icc hd hF hB hV n)
      (lfIter_eq_of_eq_outside F (lfMaxSpeed F B) hUV n) (K := K) (by omega)
    exact hstep.trans (ih (by omega))

/-- One-step discrete Kružkov entropy inequality for all $k \in \mathbb{R}$. -/
lemma lfStep_entropy_le (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {U : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B)
    (k : ℝ) (j : Fin d → ℤ) :
    |lfStep F (lfMaxSpeed F B) U j - k| ≤ |U j - k| - lfLam d (lfMaxSpeed F B) *
      ∑ i : Fin d, (lfEntFlux F (lfMaxSpeed F B) k i (U j) (U (j + Pi.single i 1)) -
        lfEntFlux F (lfMaxSpeed F B) k i (U (j - Pi.single i 1)) (U j)) := by
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  let Up : (Fin d → ℤ) → ℝ := fun m ↦ max (U m) k
  let Um : (Fin d → ℤ) → ℝ := fun m ↦ min (U m) k
  have hstep_b := lfStep_mem_Icc hd hF hB hU j
  have hmain : |lfStep F M U j - k| ≤ lfStep F M Up j - lfStep F M Um j := by
    by_cases h1 : B < k
    · have hUp : Up = fun _ ↦ k := funext fun m ↦ max_eq_right ((hU m).2.trans h1.le)
      have hUm : Um = U := funext fun m ↦ min_eq_left ((hU m).2.trans h1.le)
      rw [hUp, hUm, lfStep_const hd F M k j, abs_of_nonpos (by linarith [hstep_b.2])]
      linarith
    · by_cases h2 : k < -B
      · have hUp : Up = U := funext fun m ↦ max_eq_left (h2.le.trans (hU m).1)
        have hUm : Um = fun _ ↦ k := funext fun m ↦ min_eq_right (h2.le.trans (hU m).1)
        rw [hUp, hUm, lfStep_const hd F M k j, abs_of_nonneg (by linarith [hstep_b.1])]
      · have hk : k ∈ Set.Icc (-B) B := ⟨not_lt.mp h2, not_lt.mp h1⟩
        have hUp : ∀ m, Up m ∈ Set.Icc (-B) B := fun m ↦
          ⟨le_max_of_le_left (hU m).1, max_le (hU m).2 hk.2⟩
        have hUm : ∀ m, Um m ∈ Set.Icc (-B) B := fun m ↦
          ⟨le_min (hU m).1 hk.1, min_le_of_left_le (hU m).2⟩
        have hle1 : max (lfStep F M U j) k ≤ lfStep F M Up j := max_le
          (lfStep_mono hF hU hUp (fun m ↦ le_max_left _ _) j)
          (by
            have h1' : lfStep F M (fun _ ↦ k) j ≤ lfStep F M Up j :=
              lfStep_mono hF (fun _ ↦ hk) hUp (fun m ↦ le_max_right _ _) j
            rwa [lfStep_const hd F M k j] at h1')
        have hle2 : lfStep F M Um j ≤ min (lfStep F M U j) k := le_min
          (lfStep_mono hF hUm hU (fun m ↦ min_le_left _ _) j)
          (by
            have h2' : lfStep F M Um j ≤ lfStep F M (fun _ ↦ k) j :=
              lfStep_mono hF hUm (fun _ ↦ hk) (fun m ↦ min_le_right _ _) j
            rwa [lfStep_const hd F M k j] at h2')
        rw [abs_sub_comm, ← max_sub_min_eq_abs]
        linarith
  refine hmain.trans_eq ?_
  rw [lfStep_eq_conservation hd F hM.ne' Up j, lfStep_eq_conservation hd F hM.ne' Um j,
    abs_sub_comm (U j) k, ← max_sub_min_eq_abs (U j) k]
  let f1 := fun i ↦ lfFlux F M i (Up j) (Up (j + Pi.single i 1))
  let f2 := fun i ↦ lfFlux F M i (Up (j - Pi.single i 1)) (Up j)
  let g1 := fun i ↦ lfFlux F M i (Um j) (Um (j + Pi.single i 1))
  let g2 := fun i ↦ lfFlux F M i (Um (j - Pi.single i 1)) (Um j)
  have hsum : (∑ i : Fin d, (f1 i - f2 i)) - (∑ i : Fin d, (g1 i - g2 i)) =
      ∑ i : Fin d, ((f1 i - g1 i) - (f2 i - g2 i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [Up, Um, lfEntFlux, f1, f2, g1, g2] at hsum ⊢
  linarith [mul_sub (lfLam d M) (∑ i : Fin d, (f1 i - f2 i)) (∑ i : Fin d, (g1 i - g2 i)),
    congrArg (lfLam d M * ·) hsum]

/-- One-step discrete time-difference bound in terms of discrete spatial differences. -/
lemma lfStep_sub_self_l1 (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {U : (Fin d → ℤ) → ℝ} (hU : ∀ j, U j ∈ Set.Icc (-B) B)
    {N K : ℕ} (hU0 : ∀ j ∉ gridBox N, U j = 0) (hNK : N + 2 ≤ K) :
    ∑ j ∈ gridBox K, |lfStep F (lfMaxSpeed F B) U j - U j| ≤
      (3 / (2 * (d : ℝ))) * ∑ i : Fin d, ∑ j ∈ gridBox K, |U (j + Pi.single i 1) - U j| := by
  set M := lfMaxSpeed F B
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpt : ∀ j, |lfStep F M U j - U j| ≤ (3 / (4 * (d : ℝ))) * ∑ i : Fin d,
      (|U (j + Pi.single i 1) - U j| + |U (j - Pi.single i 1) - U j|) := fun j ↦ by
    have havg : U j = (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
        (lfPlus F M i (U j) + lfMinus F M i (U j)) := by
      simp_rw [lfPlus_add_lfMinus, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hd_pos.ne']
    have hdiff : lfStep F M U j - U j = (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
        ((lfPlus F M i (U (j + Pi.single i 1)) - lfPlus F M i (U j)) +
          (lfMinus F M i (U (j - Pi.single i 1)) - lfMinus F M i (U j))) := by
      conv_lhs => rw [havg]
      unfold lfStep
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_pos (show 0 < 1 / (2 * (d : ℝ)) by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans (add_le_add
        (abs_lfPlus_sub_le hF (hU _) (hU _) i)
        (abs_lfMinus_sub_le hF (hU _) (hU _) i)))) (by positivity)).trans_eq ?_
    simp_rw [← mul_add, ← Finset.mul_sum]
    ring
  refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsym : ∀ i : Fin d,
      ∑ j ∈ gridBox K, (|U (j + Pi.single i 1) - U j| + |U (j - Pi.single i 1) - U j|) =
        2 * ∑ j ∈ gridBox K, |U (j + Pi.single i 1) - U j| := fun i ↦ by
    rw [Finset.sum_add_distrib]
    let g : (Fin d → ℤ) → ℝ := fun j ↦ |U (j + Pi.single i 1) - U j|
    have hg : ∀ j ∉ gridBox (N + 1), g j = 0 := fun j hj ↦ by
      have hj1 : j ∉ gridBox N := fun h ↦ hj (gridBox_mono (Nat.le_succ N) h)
      have hj2 : j + Pi.single i 1 ∉ gridBox N := add_single_notMem_gridBox hj i
      simp [g, hU0 j hj1, hU0 (j + Pi.single i 1) hj2]
    have hsh := gridBox_sum_shift_eq (M := N + 1) (K := K) (by omega) i hg
    have hsh' : ∑ j ∈ gridBox K, |U (j - Pi.single i 1) - U j| =
        ∑ j ∈ gridBox K, |U (j + Pi.single i 1) - U j| := by
      have hcongr : ∑ j ∈ gridBox K, g (j - Pi.single i 1) =
          ∑ j ∈ gridBox K, |U (j - Pi.single i 1) - U j| :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [g, sub_add_cancel, abs_sub_comm]
      rw [← hcongr, hsh]
    rw [hsh', two_mul]
  simp_rw [hsym, ← Finset.mul_sum]
  ring

end LaxFriedrichsAlgebra

section GridContinuum

variable {d : ℕ}

/-- Lattice vertex $x_j = h j \in \mathbb{R}^d$. -/
def gridPt (h : ℝ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (j i : ℝ) * h

/-- Coordinate evaluation of the lattice vertex `gridPt h j`. -/
@[simp] lemma gridPt_apply (h : ℝ) (j : Fin d → ℤ) (i : Fin d) :
    gridPt h j i = (j i : ℝ) * h := rfl

/-- Lattice cell index $j(x) = (\lfloor x_i / h \rfloor)_{i=1}^d \in \mathbb{Z}^d$. -/
noncomputable def gridIndex (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i / h⌋

/-- Coordinate evaluation of the lattice cell index `gridIndex h x`. -/
@[simp] lemma gridIndex_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gridIndex h x i = ⌊x i / h⌋ := rfl

/-- Coordinate cell $\prod_i [j_i h, (j_i + 1) h) \subseteq \mathbb{R}^d$ in `Fin d → ℝ`. -/
def gridCellPi (h : ℝ) (j : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico ((j i : ℝ) * h) (((j i : ℝ) + 1) * h)

/-- Lattice cell $C_{h, j} = \prod_i [j_i h, (j_i + 1) h) \subseteq \mathbb{R}^d$. -/
def gridCell (h : ℝ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 '' gridCellPi h j

/-- Membership in `gridCellPi h j` is equivalent to `gridIndex h (toLp 2 y) = j` for $h > 0$. -/
lemma mem_gridCellPi_iff {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) (y : Fin d → ℝ) :
    y ∈ gridCellPi h j ↔ gridIndex h (WithLp.toLp 2 y) = j := by
  simp only [gridCellPi, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, gridIndex,
    funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [le_div_iff₀ hh, div_lt_iff₀ hh]

/-- Membership in the lattice cell `gridCell h j` is equivalent to `gridIndex h x = j` ($h > 0$). -/
lemma mem_gridCell_iff {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ gridCell h j ↔ gridIndex h x = j := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_gridCellPi_iff hh j y).mp hy
  · intro hx
    refine ⟨WithLp.ofLp x, (mem_gridCellPi_iff hh j (WithLp.ofLp x)).mpr ?_, rfl⟩
    simpa using hx

/-- Every coordinate lattice cell `gridCellPi h j` is Borel measurable. -/
lemma measurableSet_gridCellPi (h : ℝ) (j : Fin d → ℤ) : MeasurableSet (gridCellPi h j) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The Lebesgue measure of a coordinate cell `gridCellPi h j` with $h > 0$ equals $h^d$. -/
lemma volume_gridCellPi_toReal {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) :
    (volume (gridCellPi h j)).toReal = h ^ d := by
  have hle : (fun i : Fin d ↦ (j i : ℝ) * h) ≤ fun i ↦ ((j i : ℝ) + 1) * h := fun i ↦ by nlinarith
  rw [gridCellPi, Real.volume_pi_Ico_toReal hle]
  simp only [show ∀ i : Fin d, ((j i : ℝ) + 1) * h - (j i : ℝ) * h = h from fun i ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every coordinate lattice cell `gridCellPi h j` has finite Lebesgue measure. -/
lemma volume_gridCellPi_lt_top (h : ℝ) (j : Fin d → ℤ) :
    volume (gridCellPi h j) < (∞ : ℝ≥0∞) := by
  rw [gridCellPi, Real.volume_pi_Ico]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- The lattice cell index map `gridIndex h` is Borel measurable. -/
lemma measurable_gridIndex (h : ℝ) : Measurable (gridIndex (d := d) h) :=
  Measurable.of_eval fun i ↦
    Int.measurable_floor.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).div_const h)

/-- Integral of a finitely supported piecewise-constant grid function equals $h^d$ times its
lattice sum. -/
lemma integral_comp_gridIndex {h : ℝ} (hh : 0 < h) {N : ℕ} {c : (Fin d → ℤ) → ℝ}
    (hc : ∀ j ∉ gridBox N, c j = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ c (gridIndex h x)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), c (gridIndex h x) = h ^ d * ∑ j ∈ gridBox N, c j := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hfun : (fun y : Fin d → ℝ ↦ c (gridIndex h (e y))) =
      fun y ↦ ∑ j ∈ gridBox N, (gridCellPi h j).indicator (fun _ ↦ c j) y := funext fun y ↦ by
    by_cases hmem : gridIndex h (e y) ∈ gridBox N
    · rw [Finset.sum_eq_single (gridIndex h (e y))]
      · simp only [e, MeasurableEquiv.coe_toLp]
        rw [Set.indicator_of_mem ((mem_gridCellPi_iff hh _ y).mpr rfl)]
      · intro j _ hne
        rw [Set.indicator_of_notMem]
        intro hj; exact hne ((mem_gridCellPi_iff hh j y).mp hj).symm
      · intro hnot; exact absurd hmem hnot
    · rw [hc _ hmem, Finset.sum_eq_zero]
      intro j hj
      rw [Set.indicator_of_notMem]
      intro hy
      exact hmem ((mem_gridCellPi_iff hh j y).mp hy ▸ hj)
  have hint_pi : Integrable (fun y : Fin d → ℝ ↦ c (gridIndex h (e y))) volume := by
    rw [hfun]
    exact integrable_finsetSum _ fun j _ ↦
      (integrableOn_const (volume_gridCellPi_lt_top h j).ne).integrable_indicator
        (measurableSet_gridCellPi h j)
  refine ⟨(hmp.integrable_comp_emb e.measurableEmbedding).mp hint_pi, ?_⟩
  rw [← hmp.integral_comp e.measurableEmbedding, hfun, integral_finsetSum]
  · simp_rw [integral_indicator (measurableSet_gridCellPi h _), setIntegral_const, smul_eq_mul,
      Measure.real, volume_gridCellPi_toReal hh, ← Finset.mul_sum]
  · intro j _
    exact (integrableOn_const (volume_gridCellPi_lt_top h j).ne).integrable_indicator
      (measurableSet_gridCellPi h j)

/-- Distance from $x$ to `gridPt h (gridIndex h x)` is at most $\sqrt{d} \, h$ ($h > 0$). -/
lemma norm_sub_gridPt_le {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - gridPt h (gridIndex h x)‖ ≤ Real.sqrt d * h := by
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ i : Fin d, ‖(x - gridPt h (gridIndex h x)) i‖ ^ 2 ≤ h ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    rcases (mem_gridCell_iff hh (gridIndex h x) x).mpr rfl with ⟨y, hy, hyx⟩
    have hyi := hy i trivial
    have hxi : x i = y i := by rw [← hyx]
    rw [PiLp.sub_apply, hxi, gridPt_apply]
    have h0 : 0 ≤ y i - (gridIndex h x i : ℝ) * h := by linarith [hyi.1]
    have h1 : y i - (gridIndex h x i : ℝ) * h ≤ h := by linarith [hyi.2]
    nlinarith
  calc
    √(∑ i : Fin d, ‖(x - gridPt h (gridIndex h x)) i‖ ^ 2)
        ≤ √(∑ _ : Fin d, h ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = √((d : ℝ) * h ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = √d * h := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hh.le]

private def sliceCell (h u v : ℝ) (i : Fin d) (j : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun m : Fin d ↦
    if m = i then Set.Ico u v else Set.Ico ((j m : ℝ) * h) (((j m : ℝ) + 1) * h)

private lemma measurableSet_sliceCell (h u v : ℝ) (i : Fin d) (j : Fin d → ℤ) :
    MeasurableSet (sliceCell h u v i j) :=
  MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico

private lemma sliceCell_subset_gridCellPi {h u v : ℝ} (i : Fin d) (j : Fin d → ℤ)
    (hu : (j i : ℝ) * h ≤ u) (hv : v ≤ ((j i : ℝ) + 1) * h) :
    sliceCell h u v i j ⊆ gridCellPi h j := fun y hy m _ ↦ by
  have hm := hy m trivial
  by_cases hmi : m = i
  · subst hmi; simp only [↓reduceIte] at hm; exact ⟨hu.trans hm.1, hm.2.trans_le hv⟩
  · simpa only [hmi, ↓reduceIte] using hm

private lemma volume_sliceCell_toReal {h u v : ℝ} (hh : 0 < h) (huv : u ≤ v) (i : Fin d)
    (j : Fin d → ℤ) :
    (volume (sliceCell h u v i j)).toReal * h = (v - u) * h ^ d := by
  let a : Fin d → ℝ := fun m ↦ if m = i then u else (j m : ℝ) * h
  let b : Fin d → ℝ := fun m ↦ if m = i then v else ((j m : ℝ) + 1) * h
  have hab : a ≤ b := fun m ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have heq : sliceCell h u v i j = Set.univ.pi fun m ↦ Set.Ico (a m) (b m) := by
    ext y; simp only [sliceCell, a, b, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_congr' fun m ↦ by split_ifs <;> rfl
  rw [heq, Real.volume_pi_Ico_toReal hab]
  have hterm : ∀ m : Fin d, b m - a m = if m = i then v - u else h := fun m ↦ by
    dsimp only [a, b]; split_ifs <;> ring
  simp only [hterm, Finset.prod_ite, Finset.prod_const, Finset.filter_eq', Finset.mem_univ,
    ↓reduceIte, Finset.card_singleton, pow_one]
  have hcard : (Finset.filter (fun x : Fin d ↦ ¬x = i) Finset.univ).card + 1 = d := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun x ↦ x = i)
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
      Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [mul_assoc, ← pow_succ, hcard]

private lemma gridIndex_add_single_of_mem_sliceCell {h u v s : ℝ} (hh : 0 < h) (i : Fin d)
    (j : Fin d → ℤ) (k : ℤ) (hu : ((j i + k : ℤ) : ℝ) * h ≤ u + s)
    (hv : v + s ≤ (((j i + k : ℤ) : ℝ) + 1) * h) {y : Fin d → ℝ}
    (hy : y ∈ sliceCell h u v i j) :
    gridIndex h (MeasurableEquiv.toLp 2 (Fin d → ℝ) y + EuclideanSpace.single i s) =
      j + Pi.single i k := by
  ext m
  have hm := hy m trivial
  simp only [gridIndex_apply, PiLp.add_apply, Pi.add_apply]
  by_cases hmi : m = i
  · subst hmi
    simp only [↓reduceIte] at hm
    simp only [MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, Pi.single_eq_same, Int.floor_eq_iff]
    rw [le_div_iff₀ hh, div_lt_iff₀ hh]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · simp only [hmi, ↓reduceIte] at hm
    simp only [MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, EuclideanSpace.single,
      PiLp.single_apply, hmi, ↓reduceIte, add_zero, Pi.single_eq_of_ne hmi, Int.floor_eq_iff]
    rw [le_div_iff₀ hh, div_lt_iff₀ hh]
    exact hm

/-- Exact 1D-coordinate spatial shift bound for finitely supported piecewise-constant grid
functions. -/
lemma mul_integral_abs_shift_single_gridIndex {h : ℝ} (hh : 0 < h) {N : ℕ}
    {c : (Fin d → ℤ) → ℝ} (hc : ∀ j ∉ gridBox N, c j = 0) (i : Fin d) (s : ℝ) :
    h * ∫ x : EuclideanSpace ℝ (Fin d),
        |c (gridIndex h (x + EuclideanSpace.single i s)) - c (gridIndex h x)| ≤
      |s| * (h ^ d * ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j|) := by
  suffices hnonneg : ∀ s ≥ 0,
      h * ∫ x : EuclideanSpace ℝ (Fin d),
          |c (gridIndex h (x + EuclideanSpace.single i s)) - c (gridIndex h x)| ≤
        s * (h ^ d * ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j|) by
    rcases le_total 0 s with hs | hs
    · simpa [abs_of_nonneg hs] using hnonneg s hs
    · have htr : ∫ x : EuclideanSpace ℝ (Fin d),
            |c (gridIndex h (x + EuclideanSpace.single i s)) - c (gridIndex h x)| =
          ∫ x : EuclideanSpace ℝ (Fin d),
            |c (gridIndex h (x + EuclideanSpace.single i (-s))) - c (gridIndex h x)| := by
        rw [← integral_add_right_eq_self (fun x : EuclideanSpace ℝ (Fin d) ↦
            |c (gridIndex h (x + EuclideanSpace.single i s)) - c (gridIndex h x)|)
          (EuclideanSpace.single i (-s))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hadd : x + EuclideanSpace.single i (-s) + EuclideanSpace.single i s = x := by
          ext m; by_cases hmi : m = i
          · subst hmi; simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single, hmi]
        dsimp only; rw [hadd, abs_sub_comm]
      rw [htr, abs_of_nonpos hs]
      exact hnonneg (-s) (neg_nonneg.mpr hs)
  intro s hs
  let q : ℕ := ⌊s / h⌋₊
  let r : ℝ := s - (q : ℝ) * h
  have hr0 : 0 ≤ r := by
    have hq := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hs hh.le)); linarith
  have hrh : r < h := by
    have hq := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (s / h)); linarith
  have hrs : (h - r) * (q : ℝ) + r * ((q : ℝ) + 1) = s := by dsimp only [r]; ring
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  let B : Finset (Fin d → ℤ) := gridBox (N + q + 2)
  let subA : (Fin d → ℤ) → Set (Fin d → ℝ) :=
    fun j ↦ sliceCell h ((j i : ℝ) * h) (((j i : ℝ) + 1) * h - r) i j
  let subB : (Fin d → ℤ) → Set (Fin d → ℝ) :=
    fun j ↦ sliceCell h (((j i : ℝ) + 1) * h - r) (((j i : ℝ) + 1) * h) i j
  have hA_meas : ∀ j, MeasurableSet (subA j) := fun j ↦ measurableSet_sliceCell _ _ _ _ j
  have hB_meas : ∀ j, MeasurableSet (subB j) := fun j ↦ measurableSet_sliceCell _ _ _ _ j
  have hA_sub : ∀ j, subA j ⊆ gridCellPi h j := fun j ↦
    sliceCell_subset_gridCellPi i j le_rfl (by linarith)
  have hB_sub : ∀ j, subB j ⊆ gridCellPi h j := fun j ↦
    sliceCell_subset_gridCellPi i j (by linarith) le_rfl
  have hA_fin : ∀ j, volume (subA j) ≠ (∞ : ℝ≥0∞) := fun j ↦
    ((measure_mono (hA_sub j)).trans_lt (volume_gridCellPi_lt_top h j)).ne
  have hB_fin : ∀ j, volume (subB j) ≠ (∞ : ℝ≥0∞) := fun j ↦
    ((measure_mono (hB_sub j)).trans_lt (volume_gridCellPi_lt_top h j)).ne
  have hA_vol : ∀ j, (volume (subA j)).toReal * h = (h - r) * h ^ d := fun j ↦ by
    dsimp only [subA]; rw [volume_sliceCell_toReal hh (by linarith) i j]; ring
  have hB_vol : ∀ j, (volume (subB j)).toReal * h = r * h ^ d := fun j ↦ by
    dsimp only [subB]; rw [volume_sliceCell_toReal hh (by linarith) i j]; ring
  have hshiftA : ∀ j y, y ∈ subA j →
      gridIndex h (e y + EuclideanSpace.single i s) = j + Pi.single i (q : ℤ) := fun j y hy ↦
    gridIndex_add_single_of_mem_sliceCell hh i j (q : ℤ)
      (by push_cast; dsimp only [r] at *; nlinarith)
      (by push_cast; dsimp only [r] at *; nlinarith) hy
  have hshiftB : ∀ j y, y ∈ subB j →
      gridIndex h (e y + EuclideanSpace.single i s) = j + Pi.single i ((q : ℤ) + 1) :=
    fun j y hy ↦ gridIndex_add_single_of_mem_sliceCell hh i j ((q : ℤ) + 1)
      (by push_cast; dsimp only [r] at *; nlinarith)
      (by push_cast; dsimp only [r] at *; nlinarith) hy
  have hfun : (fun y : Fin d → ℝ ↦
        |c (gridIndex h (e y + EuclideanSpace.single i s)) - c (gridIndex h (e y))|) =
      fun y ↦ ∑ j ∈ B,
        ((subA j).indicator (fun _ ↦ |c (j + Pi.single i (q : ℤ)) - c j|) y +
          (subB j).indicator (fun _ ↦ |c (j + Pi.single i ((q : ℤ) + 1)) - c j|) y) :=
    funext fun y ↦ by
      let j₀ := gridIndex h (e y)
      have hj₀_cell : y ∈ gridCellPi h j₀ := (mem_gridCellPi_iff hh j₀ y).mpr rfl
      have hAB_mem : (y ∈ subA j₀ ∧ y ∉ subB j₀) ∨ (y ∉ subA j₀ ∧ y ∈ subB j₀) := by
        by_cases hlt : y i < ((j₀ i : ℝ) + 1) * h - r
        · left
          refine ⟨fun m _ ↦ ?_, fun hB ↦ by
            have := hB i trivial; simp only [↓reduceIte] at this; linarith [this.1]⟩
          by_cases hmi : m = i
          · subst hmi; simp only [↓reduceIte]; exact ⟨(hj₀_cell m trivial).1, hlt⟩
          · simp only [hmi, ↓reduceIte]; exact hj₀_cell m trivial
        · right
          refine ⟨fun hA ↦ by
            have := hA i trivial; simp only [↓reduceIte] at this; linarith [this.2], fun m _ ↦ ?_⟩
          by_cases hmi : m = i
          · subst hmi; simp only [↓reduceIte]; exact ⟨not_lt.mp hlt, (hj₀_cell m trivial).2⟩
          · simp only [hmi, ↓reduceIte]; exact hj₀_cell m trivial
      have hdisj : ∀ j ≠ j₀, y ∉ subA j ∧ y ∉ subB j := fun j hne ↦
        ⟨fun hA ↦ hne ((mem_gridCellPi_iff hh j y).mp (hA_sub j hA)).symm,
         fun hB ↦ hne ((mem_gridCellPi_iff hh j y).mp (hB_sub j hB)).symm⟩
      by_cases hmemB : j₀ ∈ B
      · rw [Finset.sum_eq_single j₀]
        · rcases hAB_mem with ⟨hA, hnotB⟩ | ⟨hnotA, hB⟩
          · rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hnotB, add_zero, hshiftA j₀ y hA]
          · rw [Set.indicator_of_notMem hnotA, Set.indicator_of_mem hB, zero_add, hshiftB j₀ y hB]
        · intro j _ hne
          rw [Set.indicator_of_notMem (hdisj j hne).1, Set.indicator_of_notMem (hdisj j hne).2,
            add_zero]
        · intro hnot; exact absurd hmemB hnot
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          have hne : j ≠ j₀ := fun heq ↦ hmemB (heq ▸ hj)
          rw [Set.indicator_of_notMem (hdisj j hne).1, Set.indicator_of_notMem (hdisj j hne).2,
            add_zero]]
        have hj₀_notN : j₀ ∉ gridBox N := fun h ↦ hmemB (gridBox_mono (by omega) h)
        have hsh_notN : gridIndex h (e y + EuclideanSpace.single i s) ∉ gridBox N := fun hsh ↦
          hmemB (mem_gridBox.mpr fun m ↦ by
            rcases hAB_mem with ⟨hA, _⟩ | ⟨_, hB⟩
            · rw [hshiftA j₀ y hA] at hsh; have hm := mem_gridBox.mp hsh m
              by_cases hmi : m = i
              · subst hmi; simp only [Pi.add_apply, Pi.single_eq_same] at hm; omega
              · simp only [Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero] at hm; omega
            · rw [hshiftB j₀ y hB] at hsh; have hm := mem_gridBox.mp hsh m
              by_cases hmi : m = i
              · subst hmi; simp only [Pi.add_apply, Pi.single_eq_same] at hm; omega
              · simp only [Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero] at hm; omega)
        change |c (gridIndex h (e y + EuclideanSpace.single i s)) - c j₀| = 0
        rw [hc _ hj₀_notN, hc _ hsh_notN, sub_self, abs_zero]
  rw [← hmp.integral_comp e.measurableEmbedding, hfun, integral_finsetSum]
  · have hterm_int : ∀ j ∈ B,
        h * ∫ y, ((subA j).indicator (fun _ ↦ |c (j + Pi.single i (q : ℤ)) - c j|) y +
          (subB j).indicator (fun _ ↦ |c (j + Pi.single i ((q : ℤ) + 1)) - c j|) y) =
        (h - r) * h ^ d * |c (j + Pi.single i (q : ℤ)) - c j| +
          r * h ^ d * |c (j + Pi.single i ((q : ℤ) + 1)) - c j| := fun j _ ↦ by
      rw [integral_add ((integrableOn_const (hA_fin j)).integrable_indicator (hA_meas j))
          ((integrableOn_const (hB_fin j)).integrable_indicator (hB_meas j)),
        integral_indicator (hA_meas j), integral_indicator (hB_meas j),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real]
      have h1 := hA_vol j; have h2 := hB_vol j
      have : h * ((volume (subA j)).toReal * |c (j + Pi.single i (q : ℤ)) - c j| +
          (volume (subB j)).toReal * |c (j + Pi.single i ((q : ℤ) + 1)) - c j|) =
          ((volume (subA j)).toReal * h) * |c (j + Pi.single i (q : ℤ)) - c j| +
          ((volume (subB j)).toReal * h) * |c (j + Pi.single i ((q : ℤ) + 1)) - c j| := by ring
      rw [this, h1, h2]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm_int, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hstep_sum : ∀ m : ℕ, m ≤ q + 1 →
        ∑ j ∈ B, |c (j + Pi.single i (m : ℤ)) - c j| ≤
          (m : ℝ) * ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j| := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        refine (Finset.sum_le_sum fun j _ ↦ abs_sub_le _ (c (j + Pi.single i (m : ℤ))) _).trans ?_
        rw [Finset.sum_add_distrib]
        have hshift_one : ∑ j ∈ B,
            |c (j + Pi.single i ((m + 1 : ℕ) : ℤ)) - c (j + Pi.single i (m : ℤ))| ≤
            ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j| := by
          let f : (Fin d → ℤ) → ℝ := fun k ↦ |c (k + Pi.single i 1) - c k|
          have hf0 : ∀ k ∉ gridBox (N + 1), f k = 0 := fun k hk ↦ by
            have hk1 : k ∉ gridBox N := fun h ↦ hk (gridBox_mono (Nat.le_succ N) h)
            simp [f, hc k hk1, hc (k + Pi.single i 1) (add_single_notMem_gridBox hk i)]
          have hrew : ∑ j ∈ B,
              |c (j + Pi.single i ((m + 1 : ℕ) : ℤ)) - c (j + Pi.single i (m : ℤ))| =
              ∑ j ∈ B, f (j + Pi.single i (m : ℤ)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [f]; rw [add_assoc, ← Pi.single_add]; simp [Nat.cast_add]
          rw [hrew, ← Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective (Pi.single i (m : ℤ)) h)]
          have hsub : gridBox (N + 1) ⊆ B.image (· + Pi.single i (m : ℤ)) := fun k hk ↦
            Finset.mem_image.mpr ⟨k - Pi.single i (m : ℤ), mem_gridBox.mpr fun l ↦ by
              have hl := mem_gridBox.mp hk l
              by_cases hli : l = i
              · subst hli; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
              · simp only [Pi.sub_apply, Pi.single_eq_of_ne hli, sub_zero]; omega, by simp⟩
          exact (Finset.sum_subset hsub (fun k _ hk ↦ hf0 k hk)).symm.le
        have hih := ihm (by omega)
        push_cast at hshift_one ⊢; linarith
    set S : ℝ := ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j|
    set S₁ : ℝ := ∑ j ∈ B, |c (j + Pi.single i (q : ℤ)) - c j|
    set S₂ : ℝ := ∑ j ∈ B, |c (j + Pi.single i ((q : ℤ) + 1)) - c j|
    have hq1 : S₁ ≤ (q : ℝ) * S := hstep_sum q (Nat.le_succ q)
    have hq2 : S₂ ≤ ((q : ℝ) + 1) * S := by
      simpa [S₂, S, Nat.cast_add] using hstep_sum (q + 1) le_rfl
    have h1 := mul_le_mul_of_nonneg_left hq1
      (show 0 ≤ (h - r) * h ^ d by nlinarith [pow_nonneg hh.le d])
    have h2 := mul_le_mul_of_nonneg_left hq2
      (show 0 ≤ r * h ^ d by nlinarith [pow_nonneg hh.le d])
    calc
      (h - r) * h ^ d * S₁ + r * h ^ d * S₂
          ≤ (h - r) * h ^ d * ((q : ℝ) * S) + r * h ^ d * (((q : ℝ) + 1) * S) := add_le_add h1 h2
      _ = ((h - r) * (q : ℝ) + r * ((q : ℝ) + 1)) * (h ^ d * S) := by ring
      _ = s * (h ^ d * S) := by rw [hrs]
  · intro j _
    exact ((integrableOn_const (hA_fin j)).integrable_indicator (hA_meas j)).add
      ((integrableOn_const (hB_fin j)).integrable_indicator (hB_meas j))

/-- Full vector spatial shift $L^1$ bound for finitely supported piecewise-constant grid
functions. -/
lemma mul_integral_abs_shift_gridIndex {h : ℝ} (hh : 0 < h) {N : ℕ}
    {c : (Fin d → ℤ) → ℝ} (hc : ∀ j ∉ gridBox N, c j = 0) (y : EuclideanSpace ℝ (Fin d)) :
    h * ∫ x : EuclideanSpace ℝ (Fin d), |c (gridIndex h (x + y)) - c (gridIndex h x)| ≤
      ∑ i : Fin d, |y i| * (h ^ d * ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j|) := by
  have hint_c : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ c (gridIndex h x)) volume :=
    (integral_comp_gridIndex hh hc).1
  have hsum_y : ∀ s : Finset (Fin d),
      h * ∫ x : EuclideanSpace ℝ (Fin d),
          |c (gridIndex h (x + ∑ i ∈ s, EuclideanSpace.single i (y i))) - c (gridIndex h x)| ≤
        ∑ i ∈ s, |y i| * (h ^ d * ∑ j ∈ gridBox (N + 1), |c (j + Pi.single i 1) - c j|) := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    let z := ∑ i ∈ s, EuclideanSpace.single i (y i)
    have htri : ∀ x : EuclideanSpace ℝ (Fin d),
        |c (gridIndex h (x + (EuclideanSpace.single a (y a) + z))) - c (gridIndex h x)| ≤
          |c (gridIndex h ((x + z) + EuclideanSpace.single a (y a))) - c (gridIndex h (x + z))| +
            |c (gridIndex h (x + z)) - c (gridIndex h x)| := fun x ↦ by
      rw [show x + (EuclideanSpace.single a (y a) + z) =
          (x + z) + EuclideanSpace.single a (y a) by abel]
      exact abs_sub_le _ _ _
    have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c (gridIndex h (x + (EuclideanSpace.single a (y a) + z))) - c (gridIndex h x)|) volume :=
      ((hint_c.comp_add_right _).sub hint_c).abs
    have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c (gridIndex h ((x + z) + EuclideanSpace.single a (y a))) - c (gridIndex h (x + z))|)
        volume :=
      ((hint_c.comp_add_right (z + EuclideanSpace.single a (y a))).congr
        (Filter.Eventually.of_forall fun x ↦ by rw [add_assoc])).sub
        (hint_c.comp_add_right z) |>.abs
    have hi3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c (gridIndex h (x + z)) - c (gridIndex h x)|) volume :=
      ((hint_c.comp_add_right z).sub hint_c).abs
    have hle := integral_mono hi1 (hi2.add hi3) htri
    rw [integral_add' hi2 hi3, integral_add_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        |c (gridIndex h (x + EuclideanSpace.single a (y a))) - c (gridIndex h x)|) z] at hle
    have hstep := mul_integral_abs_shift_single_gridIndex hh hc a (y a)
    nlinarith [mul_le_mul_of_nonneg_left hle hh.le]
  have hy_eq : ∑ i : Fin d, EuclideanSpace.single i (y i) = y := by
    ext i
    simp [EuclideanSpace.single]
  simpa [hy_eq] using hsum_y Finset.univ

end GridContinuum

section LaxFriedrichsApproximant

variable {d : ℕ}

/-- Piecewise-constant Lax–Friedrichs approximate solution $u_h(t, x)$ for mesh size $h > 0$. -/
noncomputable def lfApprox (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lfStep F M)^[⌊t / (lfLam d M * h)⌋₊] (fun j ↦ u₀ (gridPt h j)) (gridIndex h x)

/-- Uniform $L^\infty$ bound $|u_h(t, x)| \le B$ for `lfApprox` ($d \ge 1$, $B \ge 0$). -/
lemma lfApprox_abs_le (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ∀ x, |u₀ x| ≤ B)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |lfApprox F (lfMaxSpeed F B) u₀ h t x| ≤ B :=
  abs_le.mpr (lfIter_mem_Icc hd hF hB (fun j ↦ abs_le.mp (hu₀ (gridPt h j))) _ _)

/-- Joint space-time Borel measurability of the Lax–Friedrichs approximant `lfApprox`. -/
lemma lfApprox_measurable (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    Measurable (Function.uncurry (lfApprox F M u₀ h)) := by
  let idx : ℝ × EuclideanSpace ℝ (Fin d) → ℕ × (Fin d → ℤ) :=
    fun p ↦ (⌊p.1 / (lfLam d M * h)⌋₊, gridIndex h p.2)
  have hidx : Measurable idx :=
    (Nat.measurable_floor.comp (measurable_fst.div_const _)).prodMk
      ((measurable_gridIndex h).comp measurable_snd)
  let val : ℕ × (Fin d → ℤ) → ℝ :=
    fun nj ↦ (lfStep F M)^[nj.1] (fun j ↦ u₀ (gridPt h j)) nj.2
  have hval : Measurable val := measurable_of_countable val
  exact hval.comp hidx

/-- Spatial Borel measurability of the time-$t$ slice `lfApprox F M u₀ h t`. -/
lemma lfApprox_measurable_slice (F : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h t : ℝ) :
    Measurable (lfApprox F M u₀ h t) :=
  (lfApprox_measurable F M u₀ h).comp (measurable_const.prodMk measurable_id)

/-- Lattice vertices with index outside `gridBox (⌈max R 0 / h⌉₊ + 1)` lie outside
$\overline{B}(0, R)$ for $h > 0$. -/
lemma gridPt_notMem_closedBall {R h : ℝ} (hh : 0 < h) {j : Fin d → ℤ}
    (hj : j ∉ gridBox (⌈max R 0 / h⌉₊ + 1)) :
    gridPt h j ∉ Metric.closedBall 0 R := by
  intro hmem
  apply hj
  refine mem_gridBox_abs.mpr fun i ↦ ?_
  have hnorm : |((j i : ℝ) * h)| ≤ R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 := PiLp.norm_apply_le (gridPt h j) i
    simp only [gridPt, WithLp.ofLp_toLp, Real.norm_eq_abs] at h1
    exact h1.trans hmem
  rw [abs_mul, abs_of_pos hh] at hnorm
  have hcast : (|j i| : ℝ) ≤ max R 0 / h := by
    rw [le_div_iff₀ hh]
    simpa [Int.cast_abs] using hnorm.trans (le_max_left R 0)
  have hceil : (|j i| : ℝ) ≤ ((⌈max R 0 / h⌉₊ + 1 : ℕ) : ℝ) :=
    hcast.trans ((Nat.le_ceil _).trans (by push_cast; linarith))
  exact_mod_cast hceil

/-- Uniform $L^1$ initial-data approximation error for `lfApprox` at $t = 0$. -/
lemma lfApprox_zero_l1_le {F : ℝ → EuclideanSpace ℝ (Fin d)} (M : ℝ)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∫ x : EuclideanSpace ℝ (Fin d), |lfApprox F M u₀ h 0 x - u₀ x| ≤
      ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d) * h := by
  have h0_eq : ∀ x, lfApprox F M u₀ h 0 x = u₀ (gridPt h (gridIndex h x)) := fun x ↦ by
    simp [lfApprox]
  simp_rw [h0_eq]
  let N₀ : ℕ := ⌈R / h⌉₊ + 1
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let box : Set (Fin d → ℝ) :=
    Set.univ.pi fun _ : Fin d ↦ Set.Ico (-(N₀ : ℝ) * h) (((N₀ : ℝ) + 1) * h)
  let K : Set (EuclideanSpace ℝ (Fin d)) := e '' box
  have hK_meas : MeasurableSet K := by
    have hpre : K = e.symm ⁻¹' box := by
      ext x
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy, fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage e.symm.measurable
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hK_eq : volume K = volume box := by
    rw [← hmp.measure_preimage hK_meas.nullMeasurableSet, e.injective.preimage_image box]
  have hK_vol_lt : volume K < (∞ : ℝ≥0∞) := by
    rw [hK_eq, Real.volume_pi_Ico]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hK_vol : (volume K).toReal ≤ (2 * R + 6) ^ d := by
    rw [hK_eq, Real.volume_pi_Ico_toReal (fun _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) N₀])]
    simp only [show ((N₀ : ℝ) + 1) * h - -(N₀ : ℝ) * h = (2 * (N₀ : ℝ) + 1) * h by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hceil : (⌈R / h⌉₊ : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (div_nonneg hR hh.le)
    have hN : (N₀ : ℝ) < R / h + 2 := by dsimp only [N₀]; push_cast; linarith
    have hmul : (2 * (N₀ : ℝ) + 1) * h < (2 * (R / h + 2) + 1) * h :=
      mul_lt_mul_of_pos_right (by linarith) hh
    have hcalc : (2 * (R / h + 2) + 1) * h = 2 * R + 5 * h := by field_simp [hh.ne']; ring
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hzero_out : ∀ x ∉ K, |u₀ (gridPt h (gridIndex h x)) - u₀ x| = 0 := fun x hx ↦ by
    have hex : ∃ i : Fin d, x i < -(N₀ : ℝ) * h ∨ ((N₀ : ℝ) + 1) * h ≤ x i := by
      by_contra hall; push Not at hall
      exact hx ⟨WithLp.ofLp x, fun i _ ↦ hall i, rfl⟩
    obtain ⟨i, hi⟩ := hex
    have hNh : R + h ≤ (N₀ : ℝ) * h := by
      have hN_ge : R / h + 1 ≤ (N₀ : ℝ) := by
        dsimp only [N₀]; push_cast; linarith [Nat.le_ceil (R / h)]
      have h1 := mul_le_mul_of_nonneg_right hN_ge hh.le
      have hcalc : (R / h + 1) * h = R + h := by field_simp [hh.ne']
      linarith
    have hfl := (mem_gridCellPi_iff hh (gridIndex h x) (WithLp.ofLp x)).mpr rfl i trivial
    have hxi_out : x ∉ Metric.closedBall 0 R := fun hm ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hni := abs_le.mp (h1.trans hm)
      rcases hi with hlt | hge <;> linarith [hni.1, hni.2]
    have hpt_out : gridPt h (gridIndex h x) ∉ Metric.closedBall 0 R := fun hm ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      have h1 : |(gridIndex h x i : ℝ) * h| ≤ ‖gridPt h (gridIndex h x)‖ := by
        simpa [gridPt, Real.norm_eq_abs] using PiLp.norm_apply_le (gridPt h (gridIndex h x)) i
      have hni := abs_le.mp (h1.trans hm)
      rcases hi with hlt | hge <;> linarith [hni.1, hni.2, hfl.1, hfl.2]
    simp [hsupp _ hxi_out, hsupp _ hpt_out]
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d),
      |u₀ (gridPt h (gridIndex h x)) - u₀ x| ≤ ((L : ℝ) * Real.sqrt d) * h := fun x ↦ by
    have h1 := hLip.dist_le_mul (gridPt h (gridIndex h x)) x
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1
    have h2 := mul_le_mul_of_nonneg_left (norm_sub_gridPt_le hh x) (NNReal.coe_nonneg L)
    linarith
  have hint_ind : Integrable (K.indicator fun _ : EuclideanSpace ℝ (Fin d) ↦
      ((L : ℝ) * Real.sqrt d) * h) volume :=
    (integrableOn_const hK_vol_lt.ne).integrable_indicator hK_meas
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      |u₀ (gridPt h (gridIndex h x)) - u₀ x|) volume := by
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ u₀ (gridPt h (gridIndex h x))) :=
      (measurable_of_countable (fun j ↦ u₀ (gridPt h j))).comp (measurable_gridIndex h)
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        |u₀ (gridPt h (gridIndex h x)) - u₀ x|) volume :=
      (continuous_abs.measurable.comp (hm1.sub hLip.continuous.measurable)).aestronglyMeasurable
    refine Integrable.mono hint_ind hm (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (abs_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      exact hpt_le x
    · rw [Set.indicator_of_notMem hx, hzero_out x hx, norm_zero]
  calc
    ∫ x : EuclideanSpace ℝ (Fin d), |u₀ (gridPt h (gridIndex h x)) - u₀ x|
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            K.indicator (fun _ ↦ ((L : ℝ) * Real.sqrt d) * h) x := by
          refine integral_mono hint_lhs hint_ind fun x ↦ ?_
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]; exact hpt_le x
          · rw [Set.indicator_of_notMem hx, hzero_out x hx]
    _ = (volume K).toReal * (((L : ℝ) * Real.sqrt d) * h) := by
          rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d) * h := by
          have := mul_le_mul_of_nonneg_right hK_vol (show 0 ≤ ((L : ℝ) * Real.sqrt d) * h by
            positivity)
          linarith

/-- Uniform discrete $L^1$ spatial variation bound for Lax–Friedrichs iterates. -/
lemma lfApprox_discrete_var_le (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (n : ℕ) (i : Fin d) {K : ℕ}
    (hK : (⌈R / h⌉₊ + 1) + n + 2 ≤ K) :
    h ^ d * ∑ j ∈ gridBox K,
        |(lfStep F (lfMaxSpeed F B))^[n] (fun k ↦ u₀ (gridPt h k)) (j + Pi.single i 1) -
          (lfStep F (lfMaxSpeed F B))^[n] (fun k ↦ u₀ (gridPt h k)) j| ≤
      ((2 * R + 8) ^ d * (L : ℝ)) * h := by
  set M := lfMaxSpeed F B
  let N₀ : ℕ := ⌈R / h⌉₊ + 1
  let U₀ : (Fin d → ℤ) → ℝ := fun k ↦ u₀ (gridPt h k)
  let V₀ : (Fin d → ℤ) → ℝ := fun k ↦ U₀ (k + Pi.single i 1)
  have hU₀_b : ∀ k, U₀ k ∈ Set.Icc (-B) B := fun k ↦ abs_le.mp (hu₀_b _)
  have hV₀_b : ∀ k, V₀ k ∈ Set.Icc (-B) B := fun k ↦ abs_le.mp (hu₀_b _)
  have hU₀_0 : ∀ k ∉ gridBox N₀, U₀ k = 0 := fun k hk ↦
    hsupp _ (gridPt_notMem_closedBall hh (by simpa [N₀, max_eq_left hR] using hk))
  have hUV_out : ∀ k ∉ gridBox (N₀ + 1), V₀ k = U₀ k := fun k hk ↦ by
    have hk1 : k ∉ gridBox N₀ := fun h' ↦ hk (gridBox_mono (Nat.le_succ N₀) h')
    simp [V₀, hU₀_0 k hk1, hU₀_0 _ (add_single_notMem_gridBox hk i)]
  have hcontr := lfIter_l1_contraction hd hF hB hV₀_b hU₀_b hUV_out n (K := K) (by omega)
  change ∑ j ∈ gridBox K, |(lfStep F M)^[n] V₀ j - (lfStep F M)^[n] U₀ j| ≤ _ at hcontr
  have hsh : ∀ j, (lfStep F M)^[n] V₀ j = (lfStep F M)^[n] U₀ (j + Pi.single i 1) := fun j ↦
    congrFun (lfIter_shift F M U₀ (Pi.single i 1) n) j
  simp_rw [hsh] at hcontr
  have hdiff0 : ∀ j : Fin d → ℤ, |V₀ j - U₀ j| ≤ (L : ℝ) * h := fun j ↦ by
    have h1 := hLip.dist_le_mul (gridPt h (j + Pi.single i 1)) (gridPt h j)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hpt : gridPt h (j + Pi.single i 1) - gridPt h j = EuclideanSpace.single i h := by
      ext m
      by_cases hmi : m = i
      · subst hmi; simp [gridPt, EuclideanSpace.single]; ring
      · simp [gridPt, EuclideanSpace.single, hmi]
    rwa [hpt, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hh] at h1
  have hsum0 : ∑ j ∈ gridBox (N₀ + 1), |V₀ j - U₀ j| ≤
      ((2 * (N₀ + 1) + 1 : ℕ) : ℝ) ^ d * ((L : ℝ) * h) := by
    refine (Finset.sum_le_sum fun j _ ↦ hdiff0 j).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_gridBox, Nat.cast_pow]
  have hN₀ : ((2 * (N₀ + 1) + 1 : ℕ) : ℝ) * h ≤ 2 * R + 8 := by
    have hceil : (⌈R / h⌉₊ : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (div_nonneg hR hh.le)
    have hN : ((2 * (N₀ + 1) + 1 : ℕ) : ℝ) < 2 * (R / h) + 7 := by
      dsimp only [N₀]; push_cast; linarith
    have hmul := mul_lt_mul_of_pos_right hN hh
    have hcalc : (2 * (R / h) + 7) * h = 2 * R + 7 * h := by field_simp [hh.ne']
    linarith
  calc
    h ^ d * ∑ j ∈ gridBox K, |(lfStep F M)^[n] U₀ (j + Pi.single i 1) - (lfStep F M)^[n] U₀ j|
        ≤ h ^ d * ∑ j ∈ gridBox (N₀ + 1), |V₀ j - U₀ j| :=
      mul_le_mul_of_nonneg_left hcontr (pow_nonneg hh.le d)
    _ ≤ h ^ d * (((2 * (N₀ + 1) + 1 : ℕ) : ℝ) ^ d * ((L : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hsum0 (pow_nonneg hh.le d)
    _ = (((2 * (N₀ + 1) + 1 : ℕ) : ℝ) * h) ^ d * ((L : ℝ) * h) := by rw [mul_pow]; ring
    _ ≤ (2 * R + 8) ^ d * ((L : ℝ) * h) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN₀ d) (by positivity)
    _ = ((2 * R + 8) ^ d * (L : ℝ)) * h := by ring

/-- Uniform $L^1$ spatial-translation modulus for `lfApprox`. -/
lemma lfApprox_spatial_shift_le (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        |lfApprox F (lfMaxSpeed F B) u₀ h t (x + y) -
          lfApprox F (lfMaxSpeed F B) u₀ h t x| ≤
      ((2 * R + 8) ^ d * (L : ℝ)) * ∑ i : Fin d, |y i| := by
  set M := lfMaxSpeed F B
  let n : ℕ := ⌊t / (lfLam d M * h)⌋₊
  let N₀ : ℕ := ⌈R / h⌉₊ + 1
  let U₀ : (Fin d → ℤ) → ℝ := fun k ↦ u₀ (gridPt h k)
  let c : (Fin d → ℤ) → ℝ := (lfStep F M)^[n] U₀
  have hU₀_0 : ∀ k ∉ gridBox N₀, U₀ k = 0 := fun k hk ↦
    hsupp _ (gridPt_notMem_closedBall hh (by simpa [N₀, max_eq_left hR] using hk))
  have hc0 : ∀ k ∉ gridBox (N₀ + n), c k = 0 := lfIter_eq_zero_outside hd F M hU₀_0 n
  have hmul := mul_integral_abs_shift_gridIndex hh hc0 y
  have hvar : ∀ i : Fin d,
      h ^ d * ∑ j ∈ gridBox (N₀ + n + 1), |c (j + Pi.single i 1) - c j| ≤
        ((2 * R + 8) ^ d * (L : ℝ)) * h := fun i ↦ by
    have hsub : ∑ j ∈ gridBox (N₀ + n + 1), |c (j + Pi.single i 1) - c j| ≤
        ∑ j ∈ gridBox (N₀ + n + 2), |c (j + Pi.single i 1) - c j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (gridBox_mono (by omega)) fun _ _ _ ↦ abs_nonneg _
    exact (mul_le_mul_of_nonneg_left hsub (pow_nonneg hh.le d)).trans
      (lfApprox_discrete_var_le hd hF hB hLip hR hsupp hu₀_b hh hh1 n i le_rfl)
  have hsum_le : h * ∫ x : EuclideanSpace ℝ (Fin d), |c (gridIndex h (x + y)) - c (gridIndex h x)| ≤
      h * (((2 * R + 8) ^ d * (L : ℝ)) * ∑ i : Fin d, |y i|) := by
    refine hmul.trans ?_
    calc
      ∑ i : Fin d, |y i| * (h ^ d * ∑ j ∈ gridBox (N₀ + n + 1), |c (j + Pi.single i 1) - c j|)
          ≤ ∑ i : Fin d, |y i| * (((2 * R + 8) ^ d * (L : ℝ)) * h) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvar i) (abs_nonneg _)
      _ = h * (((2 * R + 8) ^ d * (L : ℝ)) * ∑ i : Fin d, |y i|) := by
        rw [← Finset.sum_mul]; ring
  exact le_of_mul_le_mul_left hsum_le hh

/-- Uniform $L^1$ time-continuity modulus for `lfApprox`. -/
lemma lfApprox_time_diff_le (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        |lfApprox F (lfMaxSpeed F B) u₀ h t x - lfApprox F (lfMaxSpeed F B) u₀ h s x| ≤
      (3 * (d : ℝ) * lfMaxSpeed F B * (2 * R + 8) ^ d * (L : ℝ)) *
        (|t - s| + lfLam d (lfMaxSpeed F B) * h) := by
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  set τ := lfLam d M * h
  have hτ : 0 < τ := mul_pos (lfLam_pos hd hM) hh
  let N₀ : ℕ := ⌈R / h⌉₊ + 1
  let U₀ : (Fin d → ℤ) → ℝ := fun k ↦ u₀ (gridPt h k)
  let U : ℕ → (Fin d → ℤ) → ℝ := fun k ↦ (lfStep F M)^[k] U₀
  have hU₀_b : ∀ k, U₀ k ∈ Set.Icc (-B) B := fun k ↦ abs_le.mp (hu₀_b _)
  have hU₀_0 : ∀ k ∉ gridBox N₀, U₀ k = 0 := fun k hk ↦
    hsupp _ (gridPt_notMem_closedBall hh (by simpa [N₀, max_eq_left hR] using hk))
  have hstep_l1 : ∀ k : ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d), |U (k + 1) (gridIndex h x) - U k (gridIndex h x)| ≤
        ((3 / 2) * (2 * R + 8) ^ d * (L : ℝ)) * h := fun k ↦ by
    let c : (Fin d → ℤ) → ℝ := fun j ↦ |U (k + 1) j - U k j|
    have hc0 : ∀ j ∉ gridBox (N₀ + k + 2), c j = 0 := fun j hj ↦ by
      have h1 : j ∉ gridBox (N₀ + (k + 1)) := fun h' ↦ hj (gridBox_mono (by omega) h')
      have h2 : j ∉ gridBox (N₀ + k) := fun h' ↦ hj (gridBox_mono (by omega) h')
      dsimp only [c, U]
      rw [lfIter_eq_zero_outside hd F M hU₀_0 (k + 1) j h1,
        lfIter_eq_zero_outside hd F M hU₀_0 k j h2, sub_self, abs_zero]
    rw [(integral_comp_gridIndex hh hc0).2]
    have hsub := lfStep_sub_self_l1 hd hF (lfIter_mem_Icc hd hF hB hU₀_b k)
      (lfIter_eq_zero_outside hd F M hU₀_0 k) (K := N₀ + k + 2) le_rfl
    have hsub' : ∑ j ∈ gridBox (N₀ + k + 2), c j ≤
        (3 / (2 * (d : ℝ))) * ∑ i : Fin d, ∑ j ∈ gridBox (N₀ + k + 2),
          |U k (j + Pi.single i 1) - U k j| := by
      simpa only [c, U, Function.iterate_succ_apply'] using hsub
    have hrew : h ^ d * ((3 / (2 * (d : ℝ))) * ∑ i : Fin d, ∑ j ∈ gridBox (N₀ + k + 2),
          |U k (j + Pi.single i 1) - U k j|) =
        (3 / (2 * (d : ℝ))) * ∑ i : Fin d,
          (h ^ d * ∑ j ∈ gridBox (N₀ + k + 2), |U k (j + Pi.single i 1) - U k j|) := by
      rw [← Finset.mul_sum]; ring
    have hle_sum : ∑ i : Fin d,
          (h ^ d * ∑ j ∈ gridBox (N₀ + k + 2), |U k (j + Pi.single i 1) - U k j|) ≤
        (d : ℝ) * (((2 * R + 8) ^ d * (L : ℝ)) * h) := by
      refine (Finset.sum_le_sum fun i _ ↦
        lfApprox_discrete_var_le hd hF hB hLip hR hsupp hu₀_b hh hh1 k i le_rfl).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (mul_le_mul_of_nonneg_left hsub' (pow_nonneg hh.le d)).trans ?_
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans_eq ?_
    field_simp [hd_ne]
  have hsteps : ∀ a m : ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d), |U (a + m) (gridIndex h x) - U a (gridIndex h x)| ≤
        (m : ℝ) * (((3 / 2) * (2 * R + 8) ^ d * (L : ℝ)) * h) := fun a m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hi_k : ∀ k : ℕ, Integrable (fun x ↦ U k (gridIndex h x)) volume := fun k ↦
        (integral_comp_gridIndex hh (lfIter_eq_zero_outside hd F M hU₀_0 k)).1
      have hint1 := ((hi_k (a + m + 1)).sub (hi_k a)).abs
      have hint2 := ((hi_k (a + m + 1)).sub (hi_k (a + m))).abs
      have hint3 := ((hi_k (a + m)).sub (hi_k a)).abs
      have hmono := integral_mono hint1 (hint2.add hint3) fun x ↦ abs_sub_le _ _ _
      rw [integral_add' hint2 hint3] at hmono
      dsimp only [Pi.sub_apply] at hmono
      have hs1 := hstep_l1 (a + m)
      rw [← Nat.add_assoc]; push_cast; linarith
  have hsym : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ → t₁ ≤ t₂ →
      ∫ x : EuclideanSpace ℝ (Fin d),
          |lfApprox F M u₀ h t₂ x - lfApprox F M u₀ h t₁ x| ≤
        (3 * (d : ℝ) * M * (2 * R + 8) ^ d * (L : ℝ)) * (|t₂ - t₁| + τ) := by
    intro t₁ t₂ ht₁ ht₂ hle
    let n₁ := ⌊t₁ / τ⌋₊
    let n₂ := ⌊t₂ / τ⌋₊
    have hn12 : n₁ ≤ n₂ := Nat.floor_mono (div_le_div_of_nonneg_right hle hτ.le)
    have hbound := hsteps n₁ (n₂ - n₁)
    rw [Nat.add_sub_of_le hn12] at hbound
    have hn_tau : ((n₂ - n₁ : ℕ) : ℝ) * τ ≤ (t₂ - t₁) + τ := by
      have h1 : (n₂ : ℝ) * τ ≤ t₂ := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht₂ hτ.le))
      have h2 : t₁ < ((n₁ : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t₁ / τ))
      rw [Nat.cast_sub hn12]; linarith
    have hrew : ((n₂ - n₁ : ℕ) : ℝ) * (((3 / 2) * (2 * R + 8) ^ d * (L : ℝ)) * h) =
        (3 * (d : ℝ) * M * (2 * R + 8) ^ d * (L : ℝ)) * (((n₂ - n₁ : ℕ) : ℝ) * τ) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [τ, lfLam]; field_simp [hd_ne, hM.ne']
    rw [hrew] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (hn_tau.trans (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])) (by positivity))
  rcases le_total t s with hts | hst
  · simpa [abs_sub_comm] using hsym ht hs hts
  · exact hsym hs ht hst

/-- Summed discrete Kružkov entropy inequality for `lfApprox` against any non-negative test
function vanishing at $t = 0$, $t = N_T \tau$, and outside `gridBox N_x`. -/
lemma lfApprox_discrete_entropy_ineq (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {h : ℝ} (hh : 0 < h) (k : ℝ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ_nn : ∀ p, 0 ≤ φ p)
    {N_T N_x K : ℕ} (hK : N_x + 2 ≤ K)
    (hφ0 : ∀ j, φ (0, gridPt h j) = 0)
    (hφT : ∀ j, φ ((N_T : ℝ) * (lfLam d (lfMaxSpeed F B) * h), gridPt h j) = 0)
    (hφx : ∀ n, ∀ j ∉ gridBox N_x,
      φ (((n + 1 : ℕ) : ℝ) * (lfLam d (lfMaxSpeed F B) * h), gridPt h j) = 0) :
    let M := lfMaxSpeed F B
    let τ := lfLam d M * h
    let U : ℕ → (Fin d → ℤ) → ℝ := fun n ↦ (lfStep F M)^[n] (fun j ↦ u₀ (gridPt h j))
    0 ≤ h ^ d * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
      ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j)) * |U n j - k| +
        lfLam d M * ∑ i : Fin d,
          (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
            φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
            lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1))) := by
  intro M τ U
  let ψ : ℕ → (Fin d → ℤ) → ℝ := fun n j ↦ φ ((n : ℝ) * τ, gridPt h j)
  let Q : ℕ → Fin d → (Fin d → ℤ) → ℝ :=
    fun n i j ↦ lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1))
  have hU_b : ∀ n j, U n j ∈ Set.Icc (-B) B := fun n j ↦
    lfIter_mem_Icc hd hF hB (fun m ↦ abs_le.mp (hu₀_b _)) n j
  have hstep : ∀ n j,
      0 ≤ -(ψ (n + 1) j * (|U (n + 1) j - k| - |U n j - k|)) +
        lfLam d M * ∑ i : Fin d, -(ψ (n + 1) j * (Q n i j - Q n i (j - Pi.single i 1))) := by
    intro n j
    have hent := lfStep_entropy_le hd hF hB (hU_b n) k j
    have hsucc : lfStep F M (U n) j = U (n + 1) j :=
      (congrFun (Function.iterate_succ_apply' (lfStep F M) n (fun j ↦ u₀ (gridPt h j))) j).symm
    rw [hsucc] at hent
    have hmul := mul_nonneg (hφ_nn (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) (sub_nonneg.mpr hent)
    have hQ : ∀ i, Q n i (j - Pi.single i 1) =
        lfEntFlux F M k i (U n (j - Pi.single i 1)) (U n j) := fun i ↦ by
      simp [Q]
    simp_rw [hQ, Finset.sum_neg_distrib, ← Finset.mul_sum]
    dsimp only [ψ, Q] at hmul ⊢
    linarith
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
      (-(ψ (n + 1) j * (|U (n + 1) j - k| - |U n j - k|)) +
        lfLam d M * ∑ i : Fin d, -(ψ (n + 1) j * (Q n i j - Q n i (j - Pi.single i 1)))) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hstep n j
  have htime_eq :
      ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
        -(ψ (n + 1) j * (|U (n + 1) j - k| - |U n j - k|)) =
      ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
        (ψ (n + 1) j - ψ n j) * |U n j - k| := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_neg_distrib]
    exact range_sum_mul_sub_succ (a := fun n ↦ |U n j - k|) (ψ := fun n ↦ ψ n j)
      (by simpa [ψ] using hφ0 j) (hφT j)
  have hspace_eq : ∀ n ∈ Finset.range N_T,
      ∑ j ∈ gridBox K, lfLam d M * ∑ i : Fin d,
        -(ψ (n + 1) j * (Q n i j - Q n i (j - Pi.single i 1))) =
      ∑ j ∈ gridBox K, lfLam d M * ∑ i : Fin d,
        (ψ (n + 1) (j + Pi.single i 1) - ψ (n + 1) j) * Q n i j := fun n _ ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_neg_distrib]
    exact gridBox_sum_mul_sub_shift hK i (ψ := ψ (n + 1)) (q := Q n i) (hφx n)
  simp_rw [Finset.sum_add_distrib] at hsum_nn
  rw [htime_eq, Finset.sum_congr rfl hspace_eq] at hsum_nn
  simp_rw [← Finset.sum_add_distrib] at hsum_nn
  exact mul_nonneg (pow_nonneg hh.le d) hsum_nn

end LaxFriedrichsApproximant

end MeasureTheory
