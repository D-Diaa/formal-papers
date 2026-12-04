module

public import PaperLib.Dynamics.Billiard.StableCurve.Basic

/-!
# Geometric Potentials, Sparse Grazing Recurrence, and Curve-Length Weights

This module develops geometric potentials, finite-horizon partition functions, sub-critical
pressure gaps, sparse grazing recurrence, flat stable curves, admissible Hölder test functions,
and polynomial and logarithmic curve-length weights in dispersing billiard phase space, building
on `PaperLib.Dynamics.Billiard.StableCurve.Basic`:

- **Geometric potentials, partition functions, pressure gap, and sparse grazing recurrence
  (`\label{sec:billiard-stable-curve}`, `\label{def:geometric-potentials-pressure-recurrence}`,
  `\label{thm:geometric-potentials-pressure-recurrence}`)**: `Dynamics.geometricPotential`,
  `Dynamics.reducedTransferWeight`, `Dynamics.geometricPartitionFn`,
  `Dynamics.IsSubcriticalPressureGap`, `Dynamics.grazingProportion`,
  `Dynamics.HasSparseGrazingRecurrence`, `Dynamics.coboundary_weight_factorization`,
  `Dynamics.rpow_neg_lt_exp_iff_neg_div_log_lt`, `Dynamics.isSubcriticalPressureGap_dispersing`,
  and `Dynamics.exists_gt_one_of_hasSparseGrazingRecurrence`.
- **Flat stable curves, admissible Hölder test spaces, and curve-length weights
  (`\label{def:admissible-test-functions-and-curve-weights}`,
  `\label{thm:admissible-test-functions-and-curve-weights}`)**: `Dynamics.flatStableCurve`,
  `Dynamics.flatStableCurveSet`, `Dynamics.IsAdmissibleTestFn`, `Dynamics.IsAdmissibleTestPair`,
  `Dynamics.curveLenWeightPos`, `Dynamics.unstableModulusPos`, `Dynamics.curveLenWeightZero`,
  `Dynamics.unstableModulusZero`, `Dynamics.curveLenWeightZero_rpow_half_mul`, and
  `Dynamics.exists_gt_curveLenWeightPos_rpow_half`.

## Main declarations

- `Dynamics.geometricPotential`, `Dynamics.reducedTransferWeight`, `Dynamics.geometricPartitionFn`,
  `Dynamics.IsSubcriticalPressureGap`, `Dynamics.grazingProportion`,
  `Dynamics.HasSparseGrazingRecurrence`, `Dynamics.coboundary_weight_factorization`,
  `Dynamics.rpow_neg_lt_exp_iff_neg_div_log_lt`,
  `Dynamics.exists_gt_one_of_hasSparseGrazingRecurrence`: geometric potentials, coboundary weight
  factorization, sub-critical pressure gap equivalence, and sparse recurrence margin.
- `Dynamics.flatStableCurve`, `Dynamics.flatStableCurveSet`, `Dynamics.IsAdmissibleTestFn`,
  `Dynamics.IsAdmissibleTestPair`, `Dynamics.curveLenWeightPos`, `Dynamics.unstableModulusPos`,
  `Dynamics.curveLenWeightZero`, `Dynamics.unstableModulusZero`,
  `Dynamics.curveLenWeightZero_rpow_half_mul`,
  `Dynamics.exists_gt_curveLenWeightPos_rpow_half`: flat stable curves, admissible Hölder test
  functions, and logarithmic vs polynomial tangency weight ratios.
-/

@[expose] public section

namespace Dynamics

/-! ### Geometric potentials, partition functions, pressure gap, and sparse recurrence -/

section GeometricPotentials

/-- Geometric potential $\phi_t(J_u) = -t \log J_u$ associated to an unstable Jacobian $J_u$. -/
noncomputable def geometricPotential (t Ju : ℝ) : ℝ := -t * Real.log Ju

/-- Definitional expansion of `Dynamics.geometricPotential`. -/
lemma geometricPotential_def (t Ju : ℝ) : geometricPotential t Ju = -t * Real.log Ju := rfl

/-- At inverse temperature $t = 0$, $\phi_0(J_u) = 0$. -/
@[simp, grind =]
theorem geometricPotential_zero_left (Ju : ℝ) : geometricPotential 0 Ju = 0 := by
  simp [geometricPotential_def]

/-- At unit unstable Jacobian $J_u = 1$, $\phi_t(1) = 0$. -/
@[simp, grind =]
lemma geometricPotential_one_right (t : ℝ) : geometricPotential t 1 = 0 := by
  simp [geometricPotential_def]

/-- For $J_u > 0$, $\exp(-\phi_t(J_u)) = J_u^t$. -/
theorem exp_neg_geometricPotential (t : ℝ) {Ju : ℝ} (hJu : 0 < Ju) :
    Real.exp (-geometricPotential t Ju) = Ju ^ t := by
  rw [geometricPotential_def, neg_mul, neg_neg, mul_comm, Real.rpow_def_of_pos hJu]

/-- Reduced stable transfer weight $J_s^{1 - t}$. -/
noncomputable def reducedTransferWeight (Js t : ℝ) : ℝ := Js ^ (1 - t)

/-- Definitional expansion of `Dynamics.reducedTransferWeight`. -/
lemma reducedTransferWeight_def (Js t : ℝ) : reducedTransferWeight Js t = Js ^ (1 - t) := rfl

/-- At $t = 1$, $J_s^{1 - 1} = 1$. -/
@[simp, grind =]
theorem reducedTransferWeight_one (Js : ℝ) : reducedTransferWeight Js 1 = 1 := by
  rw [reducedTransferWeight_def, sub_self, Real.rpow_zero]

/-- At $t = 0$, $J_s^{1 - 0} = J_s$. -/
@[simp, grind =]
theorem reducedTransferWeight_zero (Js : ℝ) : reducedTransferWeight Js 0 = Js := by
  rw [reducedTransferWeight_def, sub_zero, Real.rpow_one]

/-- Finite-horizon geometric partition function $\mathcal{Q}_n(w, t) = \sum_{i=0}^{n-1} w_i^t$. -/
noncomputable def geometricPartitionFn (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (w i) ^ t

/-- Definitional expansion of `Dynamics.geometricPartitionFn`. -/
lemma geometricPartitionFn_def (n : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    geometricPartitionFn n w t = ∑ i ∈ Finset.range n, (w i) ^ t := rfl

/-- At horizon $n = 0$, the geometric partition function vanishes. -/
@[simp, grind =]
lemma geometricPartitionFn_zero_horizon (w : ℕ → ℝ) (t : ℝ) : geometricPartitionFn 0 w t = 0 := by
  simp [geometricPartitionFn_def]

/-- At $t = 0$, $\mathcal{Q}_n(w, 0) = n$. -/
@[simp, grind =]
theorem geometricPartitionFn_zero_temp (n : ℕ) (w : ℕ → ℝ) : geometricPartitionFn n w 0 = n := by
  simp [geometricPartitionFn_def]

/-- For $n \ge 1$ and positive branch weights $w_i > 0$ ($0 \le i < n$),
$\mathcal{Q}_n(w, t) > 0$. -/
theorem geometricPartitionFn_pos {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ i < n, 0 < w i) (t : ℝ) : 0 < geometricPartitionFn n w t := by
  rw [geometricPartitionFn_def]
  exact Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hw i (Finset.mem_range.mp hi)) t)
    (Finset.nonempty_range_iff.mpr (by omega))

/-- Coboundary weight factorization: whenever $J_s, J_u, S_0, S_1 > 0$ satisfy
$J_s J_u (S_1 / S_0) = C_0 / C_1$, one has
$J_u^t J_s = (S_0 C_0 / (S_1 C_1))^t J_s^{1 - t}$. -/
theorem coboundary_weight_factorization {Js Ju S₀ S₁ C₀ C₁ : ℝ} (t : ℝ)
    (hJs : 0 < Js) (hJu : 0 < Ju) (hS₀ : 0 < S₀) (hS₁ : 0 < S₁)
    (hcob : Js * Ju * (S₁ / S₀) = C₀ / C₁) :
    Ju ^ t * Js = (S₀ * C₀ / (S₁ * C₁)) ^ t * reducedTransferWeight Js t := by
  have hprod : S₀ * C₀ / (S₁ * C₁) = Js * Ju := by
    rw [mul_div_mul_comm, ← hcob]
    have hS₀_ne : S₀ ≠ 0 := hS₀.ne'
    have hS₁_ne : S₁ ≠ 0 := hS₁.ne'
    field_simp
  rw [hprod, reducedTransferWeight_def, Real.mul_rpow hJs.le hJu.le]
  calc
    Ju ^ t * Js = Ju ^ t * (Js ^ t * Js ^ (1 - t)) := by
      rw [← Real.rpow_add hJs, add_sub_cancel, Real.rpow_one]
    _ = Js ^ t * Ju ^ t * Js ^ (1 - t) := by ring

/-- Sub-critical pressure gap regime: $\Lambda > 1$, $t > 0$, and $-P / \log \Lambda < t$. -/
def IsSubcriticalPressureGap (Λ t P : ℝ) : Prop :=
  1 < Λ ∧ 0 < t ∧ -P / Real.log Λ < t

/-- Definitional expansion of `Dynamics.IsSubcriticalPressureGap`. -/
lemma isSubcriticalPressureGap_def (Λ t P : ℝ) :
    IsSubcriticalPressureGap Λ t P = (1 < Λ ∧ 0 < t ∧ -P / Real.log Λ < t) := rfl

/-- Characterization of `Dynamics.IsSubcriticalPressureGap`. -/
@[simp, grind =]
lemma isSubcriticalPressureGap_iff (Λ t P : ℝ) :
    IsSubcriticalPressureGap Λ t P ↔ 1 < Λ ∧ 0 < t ∧ -P / Real.log Λ < t := Iff.rfl

/-- For $\Lambda > 1$ and $t \in \mathbb{R}$, $\Lambda^{-t} < e^P$ iff $-P / \log \Lambda < t$. -/
theorem rpow_neg_lt_exp_iff_neg_div_log_lt {Λ : ℝ} (t P : ℝ) (hΛ : 1 < Λ) :
    Λ ^ (-t) < Real.exp P ↔ -P / Real.log Λ < t := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hlog : 0 < Real.log Λ := Real.log_pos hΛ
  rw [Real.rpow_def_of_pos hΛ0, Real.exp_lt_exp, div_lt_iff₀ hlog]
  constructor <;> intro h <;> linarith

/-- Equivalence between $\Lambda^{-t} < e^P$ and `Dynamics.IsSubcriticalPressureGap` for
$\Lambda > 1$ and $t > 0$. -/
theorem rpow_neg_lt_exp_iff_isSubcriticalPressureGap {Λ t : ℝ} (P : ℝ)
    (hΛ : 1 < Λ) (ht : 0 < t) :
    Λ ^ (-t) < Real.exp P ↔ IsSubcriticalPressureGap Λ t P := by
  rw [isSubcriticalPressureGap_iff, ← rpow_neg_lt_exp_iff_neg_div_log_lt t P hΛ]
  exact ⟨fun h ↦ ⟨hΛ, ht, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Dispersing billiard expansion factor $\Lambda = 1 + 2\mathcal{K}_{\min}\tau_{\min}$
($\mathcal{K}_{\min}, \tau_{\min} > 0$) satisfies `Dynamics.IsSubcriticalPressureGap` at
$t = 1$ and $P = 0$. -/
theorem isSubcriticalPressureGap_dispersing {Kmin τmin : ℝ}
    (hK : 0 < Kmin) (hτ : 0 < τmin) :
    IsSubcriticalPressureGap (1 + 2 * Kmin * τmin) 1 0 :=
  ⟨by nlinarith, zero_lt_one, by simp⟩

/-- Positive and negative witnesses for `Dynamics.IsSubcriticalPressureGap`. -/
theorem exists_isSubcriticalPressureGap :
    (∃ x : ℝ × ℝ × ℝ, IsSubcriticalPressureGap x.1 x.2.1 x.2.2) ∧
      (∃ x : ℝ × ℝ × ℝ, ¬ IsSubcriticalPressureGap x.1 x.2.1 x.2.2) :=
  ⟨⟨(2, 1, 0), by norm_num, zero_lt_one, by simp⟩, ⟨(1, 1, 0), fun ⟨h1, _, _⟩ ↦ by linarith⟩⟩

/-- Finite-orbit grazing proportion $n^{-1} \sum_{i=0}^{n-1} g_i$ (equal to $0$ at $n = 0$). -/
noncomputable def grazingProportion (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g i

/-- Definitional expansion of `Dynamics.grazingProportion`. -/
lemma grazingProportion_def (n : ℕ) (g : ℕ → ℝ) :
    grazingProportion n g = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g i := rfl

/-- At horizon $n = 0$, the finite-orbit grazing proportion vanishes. -/
@[simp, grind =]
lemma grazingProportion_zero_horizon (g : ℕ → ℝ) : grazingProportion 0 g = 0 := by
  simp [grazingProportion_def]

/-- When all grazing indicators vanish, the finite-orbit grazing proportion is $0$. -/
@[simp, grind =]
theorem grazingProportion_zero_fn (n : ℕ) : grazingProportion n (fun _ ↦ 0) = 0 := by
  simp [grazingProportion_def]

/-- If $0 \le g_i \le 1$ for $0 \le i < n$, then `Dynamics.grazingProportion` lies in $[0, 1]$. -/
theorem grazingProportion_mem_Icc (n : ℕ) {g : ℕ → ℝ} (hg : ∀ i < n, 0 ≤ g i ∧ g i ≤ 1) :
    grazingProportion n g ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [grazingProportion_def, Set.mem_Icc]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, g i :=
      Finset.sum_nonneg fun i hi ↦ (hg i (Finset.mem_range.mp hi)).1
    have hsum1 : (∑ i ∈ Finset.range n, g i) ≤ n := by
      simpa using Finset.sum_le_sum fun i hi ↦ (hg i (Finset.mem_range.mp hi)).2
    exact ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum0,
      (mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')⟩

/-- Sparse grazing recurrence condition $s_0 \ge 0$ and $s_0 \log 2 < h_*$. -/
def HasSparseGrazingRecurrence (hStar s₀ : ℝ) : Prop :=
  0 ≤ s₀ ∧ s₀ * Real.log 2 < hStar

/-- Definitional expansion of `Dynamics.HasSparseGrazingRecurrence`. -/
lemma hasSparseGrazingRecurrence_def (hStar s₀ : ℝ) :
    HasSparseGrazingRecurrence hStar s₀ = (0 ≤ s₀ ∧ s₀ * Real.log 2 < hStar) := rfl

/-- Characterization of `Dynamics.HasSparseGrazingRecurrence`. -/
@[simp, grind =]
lemma hasSparseGrazingRecurrence_iff (hStar s₀ : ℝ) :
    HasSparseGrazingRecurrence hStar s₀ ↔ 0 ≤ s₀ ∧ s₀ * Real.log 2 < hStar := Iff.rfl

/-- If $(h_*, s_0)$ satisfies sparse grazing recurrence ($s_0 \ge 0$ and $s_0 \log 2 < h_*$),
there exists $\gamma > 1$ with $\gamma s_0 \log 2 < h_*$ and $2^{s_0 \gamma} < e^{h_*}$. -/
theorem exists_gt_one_of_hasSparseGrazingRecurrence {hStar s₀ : ℝ}
    (h : HasSparseGrazingRecurrence hStar s₀) :
    ∃ γ > 1, γ * s₀ * Real.log 2 < hStar ∧ (2 : ℝ) ^ (s₀ * γ) < Real.exp hStar := by
  obtain ⟨hs₀, hlt⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hslog : 0 ≤ s₀ * Real.log 2 := mul_nonneg hs₀ hlog2.le
  have hden : 0 < 2 * (s₀ * Real.log 2 + 1) := by linarith
  let γ : ℝ := 1 + (hStar - s₀ * Real.log 2) / (2 * (s₀ * Real.log 2 + 1))
  have hγ_gt : 1 < γ := by
    dsimp [γ]; linarith [div_pos (sub_pos.mpr hlt) hden]
  have hγ_lt : γ * s₀ * Real.log 2 < hStar := by
    have hfrac : (hStar - s₀ * Real.log 2) / (2 * (s₀ * Real.log 2 + 1)) * (s₀ * Real.log 2) <
        hStar - s₀ * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    calc
      γ * s₀ * Real.log 2 = s₀ * Real.log 2 +
          (hStar - s₀ * Real.log 2) / (2 * (s₀ * Real.log 2 + 1)) * (s₀ * Real.log 2) := by
        dsimp [γ]; ring
      _ < hStar := by linarith
  refine ⟨γ, hγ_gt, hγ_lt, ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]
  linarith

/-- Positive and negative witnesses for `Dynamics.HasSparseGrazingRecurrence`. -/
theorem exists_hasSparseGrazingRecurrence :
    (∃ p : ℝ × ℝ, HasSparseGrazingRecurrence p.1 p.2) ∧
      (∃ p : ℝ × ℝ, ¬ HasSparseGrazingRecurrence p.1 p.2) :=
  ⟨⟨(1, 0), le_refl 0, by simp⟩, ⟨(0, 0), fun ⟨_, hlt⟩ ↦ by simp at hlt⟩⟩

end GeometricPotentials

/-! ### Flat stable curves, admissible Hölder test functions, and curve-length weights -/

section FlatCurvesTestFunctionsAndWeights

/-- Flat stable curve $W_{\mathrm{flat}}(b)$ over $[0, b]$ with strip index $k = 1$,
$C_s = B_s = 1$, constant angle profile $\varphi \equiv \pi / 2 - 1 \in \overline{\mathbb{H}}_1(2)$,
and vanishing derivatives $\varphi' = \varphi'' \equiv 0$. -/
noncomputable def flatStableCurve (b : ℝ) : StableCurve :=
  ⟨0, b, 1, 1, 1, fun _ ↦ Real.pi / 2 - 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Definitional expansion of `Dynamics.flatStableCurve`. -/
lemma flatStableCurve_def (b : ℝ) :
    flatStableCurve b = ⟨0, b, 1, 1, 1, fun _ ↦ Real.pi / 2 - 1, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

/-- Left endpoint of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_a (b : ℝ) : (flatStableCurve b).a = 0 := rfl

/-- Right endpoint of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_b (b : ℝ) : (flatStableCurve b).b = b := rfl

/-- Homogeneity strip index of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_stripIdx (b : ℝ) : (flatStableCurve b).stripIdx = 1 := rfl

/-- Slope bound of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_slopeBound (b : ℝ) :
    (flatStableCurve b).slopeBound = 1 := rfl

/-- Curvature bound of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_curvBound (b : ℝ) : (flatStableCurve b).curvBound = 1 := rfl

/-- Angle profile of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_profile (b r : ℝ) :
    (flatStableCurve b).profile r = Real.pi / 2 - 1 := rfl

/-- First derivative profile of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_derivProfile (b r : ℝ) :
    (flatStableCurve b).derivProfile r = 0 := rfl

/-- Second derivative profile of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_secondDerivProfile (b r : ℝ) :
    (flatStableCurve b).secondDerivProfile r = 0 := rfl

/-- Parameter interval of `Dynamics.flatStableCurve`. -/
@[simp, grind =] lemma flatStableCurve_interval (b : ℝ) :
    (flatStableCurve b).interval = Set.Icc 0 b := rfl

/-- Arclength density of `Dynamics.flatStableCurve` equals $1$ everywhere. -/
@[simp, grind =] lemma flatStableCurve_arclengthDensity (b r : ℝ) :
    (flatStableCurve b).arclengthDensity r = 1 := by
  simp [StableCurve.arclengthDensity_def]

/-- Two-curve reference family $\mathcal{W}_{\mathrm{flat}} = \{W_{1/4}, W_{1/2}\}$ of flat
homogeneity-adapted stable curves. -/
noncomputable def flatStableCurveSet : Set StableCurve :=
  {flatStableCurve (1 / 4), flatStableCurve (1 / 2)}

/-- Definitional expansion of `Dynamics.flatStableCurveSet`. -/
lemma flatStableCurveSet_def :
    flatStableCurveSet = {flatStableCurve (1 / 4), flatStableCurve (1 / 2)} := rfl

/-- Membership characterization for `Dynamics.flatStableCurveSet`. -/
@[simp, grind =]
lemma mem_flatStableCurveSet_iff (W : StableCurve) :
    W ∈ flatStableCurveSet ↔ W = flatStableCurve (1 / 4) ∨ W = flatStableCurve (1 / 2) := by
  simp [flatStableCurveSet_def]

/-- For every $b > 0$, $W_{\mathrm{flat}}(b)$ is a homogeneity-adapted $C^2$ stable curve graph. -/
theorem isAdaptedStableCurve_flatStableCurve {b : ℝ} (hb : 0 < b) :
    IsAdaptedStableCurve (flatStableCurve b) := by
  refine ⟨hb, by simp, zero_lt_one, zero_lt_one,
    fun r _ ↦ (hasDerivAt_const r (Real.pi / 2 - 1)).hasDerivWithinAt,
    fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt, ?_, ?_,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · intro _ r _
    change (flatStableCurve b).profile r ∈ standardClosedHomogeneityStripPos 1
    rw [flatStableCurve_profile, mem_standardClosedHomogeneityStripPos_iff]
    norm_num
  · intro hk; rw [flatStableCurve_stripIdx] at hk; omega

/-- For all $b_1, b_2 \in \mathbb{R}$,
$d_{\mathcal{W}^s}(W_{\mathrm{flat}}(b_1), W_{\mathrm{flat}}(b_2)) = |b_1 - b_2|$. -/
theorem stableCurveDist_flatStableCurve (b₁ b₂ : ℝ) :
    stableCurveDist (flatStableCurve b₁) (flatStableCurve b₂) = |b₁ - b₂| := by
  have hdiff : ∀ r : ℝ, curveC1PointwiseDiff (flatStableCurve b₁) (flatStableCurve b₂) r = 0 :=
    fun r ↦ by simp [curveC1PointwiseDiff_def]
  have hsup : curveOverlapC1Sup (flatStableCurve b₁) (flatStableCurve b₂) = 0 := by
    rw [curveOverlapC1Sup_def]
    rcases Set.eq_empty_or_nonempty
        ((flatStableCurve b₁).interval ∩ (flatStableCurve b₂).interval) with hemp | hne
    · rw [hemp, Set.image_empty, Real.sSup_empty]
    · have himg : curveC1PointwiseDiff (flatStableCurve b₁) (flatStableCurve b₂) ''
          ((flatStableCurve b₁).interval ∩ (flatStableCurve b₂).interval) = {0} := by
        ext y; simp only [Set.mem_image, hdiff, exists_and_right, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne, hy.symm⟩⟩
      rw [himg, csSup_singleton]
  simp [stableCurveDist_def, hsup]

/-- Exact distance $d_{\mathcal{W}^s}(W_{1/4}, W_{1/2}) = 1 / 4$. -/
theorem stableCurveDist_flatStableCurve_quarter_half :
    stableCurveDist (flatStableCurve (1 / 4)) (flatStableCurve (1 / 2)) = 1 / 4 := by
  rw [stableCurveDist_flatStableCurve]; norm_num

/-- Admissible $\alpha$-Hölder test function predicate $\psi \in \mathcal{D}^\alpha(W)$:
$\psi$ is continuous on $I_W$ with $|\psi(r)| \le 1$ and $|\psi(r) - \psi(s)| \le |r - s|^\alpha$
for all $r, s \in I_W$. -/
def IsAdmissibleTestFn (α : ℝ) (W : StableCurve) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ W.interval ∧ (∀ r ∈ W.interval, |ψ r| ≤ 1) ∧
  (∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ |r - s| ^ α)

/-- Definitional expansion of `Dynamics.IsAdmissibleTestFn`. -/
lemma isAdmissibleTestFn_def (α : ℝ) (W : StableCurve) (ψ : ℝ → ℝ) :
    IsAdmissibleTestFn α W ψ =
      (ContinuousOn ψ W.interval ∧ (∀ r ∈ W.interval, |ψ r| ≤ 1) ∧
      (∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ |r - s| ^ α)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleTestFn`. -/
@[simp, grind =]
lemma isAdmissibleTestFn_iff (α : ℝ) (W : StableCurve) (ψ : ℝ → ℝ) :
    IsAdmissibleTestFn α W ψ ↔
      ContinuousOn ψ W.interval ∧ (∀ r ∈ W.interval, |ψ r| ≤ 1) ∧
      (∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ |r - s| ^ α) := Iff.rfl

namespace IsAdmissibleTestFn

/-- Every admissible test function is continuous on $I_W$. -/
lemma continuousOn {α : ℝ} {W : StableCurve} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleTestFn α W ψ) : ContinuousOn ψ W.interval := hψ.1

/-- Every admissible test function is bounded by $1$ in absolute value on $I_W$. -/
lemma abs_le_one {α : ℝ} {W : StableCurve} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleTestFn α W ψ) {r : ℝ} (hr : r ∈ W.interval) : |ψ r| ≤ 1 := hψ.2.1 r hr

/-- Every admissible test function obeys the $\alpha$-Hölder bound on $I_W$. -/
lemma abs_sub_le {α : ℝ} {W : StableCurve} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleTestFn α W ψ) {r s : ℝ} (hr : r ∈ W.interval) (hs : s ∈ W.interval) :
    |ψ r - ψ s| ≤ |r - s| ^ α := hψ.2.2 r hr s hs

end IsAdmissibleTestFn

/-- Admissible coupled test-function pair $(\psi_1, \psi_2) \in \mathcal{D}^\alpha(W_1, W_2)$:
$\psi_i \in \mathcal{D}^\alpha(W_i)$ and
$d_*(\psi_1, \psi_2)(r) \le d_{\mathcal{W}^s}(W_1, W_2)$ on $I_{W_1} \cap I_{W_2}$. -/
def IsAdmissibleTestPair (α : ℝ) (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  IsAdmissibleTestFn α W₁ ψ₁ ∧ IsAdmissibleTestFn α W₂ ψ₂ ∧
  (∀ r ∈ W₁.interval ∩ W₂.interval, testFnDiffStar W₁ W₂ ψ₁ ψ₂ r ≤ stableCurveDist W₁ W₂)

/-- Definitional expansion of `Dynamics.IsAdmissibleTestPair`. -/
lemma isAdmissibleTestPair_def (α : ℝ) (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ =
      (IsAdmissibleTestFn α W₁ ψ₁ ∧ IsAdmissibleTestFn α W₂ ψ₂ ∧
      (∀ r ∈ W₁.interval ∩ W₂.interval,
        testFnDiffStar W₁ W₂ ψ₁ ψ₂ r ≤ stableCurveDist W₁ W₂)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleTestPair`. -/
@[simp, grind =]
lemma isAdmissibleTestPair_iff (α : ℝ) (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ ↔
      IsAdmissibleTestFn α W₁ ψ₁ ∧ IsAdmissibleTestFn α W₂ ψ₂ ∧
      (∀ r ∈ W₁.interval ∩ W₂.interval,
        testFnDiffStar W₁ W₂ ψ₁ ψ₂ r ≤ stableCurveDist W₁ W₂) := Iff.rfl

/-- Constant $1$ belongs to $\mathcal{D}^\alpha(W)$ for every $\alpha$ and $W$. -/
theorem isAdmissibleTestFn_const_one (α : ℝ) (W : StableCurve) :
    IsAdmissibleTestFn α W (fun _ ↦ 1) :=
  ⟨continuousOn_const, fun _ _ ↦ by norm_num, fun r _ s _ ↦ by
    rw [sub_self, abs_zero]; exact Real.rpow_nonneg (abs_nonneg _) α⟩

/-- Constant pair $(1, 1)$ belongs to
$\mathcal{D}^\alpha(W_{\mathrm{flat}}(b_1), W_{\mathrm{flat}}(b_2))$. -/
theorem isAdmissibleTestPair_const_one_flatStableCurve (α b₁ b₂ : ℝ) :
    IsAdmissibleTestPair α (flatStableCurve b₁) (flatStableCurve b₂) (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨isAdmissibleTestFn_const_one α _, isAdmissibleTestFn_const_one α _, fun r _ ↦ ?_⟩
  simp only [testFnDiffStar_def, flatStableCurve_arclengthDensity, mul_one, sub_self, abs_zero]
  exact stableCurveDist_nonneg _ _

/-- Rescaling criterion: if continuous $\psi$ on $I_W$ satisfies $|\psi(r)| \le C$ and
$|\psi(r) - \psi(s)| \le C |r - s|^\alpha$ with $C > 0$, then
$C^{-1}\psi \in \mathcal{D}^\alpha(W)$. -/
theorem isAdmissibleTestFn_inv_mul {α C : ℝ} {W : StableCurve} {ψ : ℝ → ℝ}
    (hC : 0 < C) (hcont : ContinuousOn ψ W.interval) (hsup : ∀ r ∈ W.interval, |ψ r| ≤ C)
    (hhold : ∀ r ∈ W.interval, ∀ s ∈ W.interval, |ψ r - ψ s| ≤ C * |r - s| ^ α) :
    IsAdmissibleTestFn α W (fun r ↦ C⁻¹ * ψ r) := by
  refine ⟨continuousOn_const.mul hcont, fun r hr ↦ ?_, fun r hr s hs ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hC)]
    exact (mul_le_mul_of_nonneg_left (hsup r hr) (inv_nonneg.mpr hC.le)).trans_eq
      (inv_mul_cancel₀ hC.ne')
  · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hC)]
    exact (mul_le_mul_of_nonneg_left (hhold r hr s hs) (inv_nonneg.mpr hC.le)).trans_eq
      (inv_mul_cancel_left₀ hC.ne' _)

private lemma isAdmissibleTestFn_half_add_const {b c : ℝ} (hc0 : 0 ≤ c) (hbc : b / 2 + c ≤ 1) :
    IsAdmissibleTestFn 1 (flatStableCurve b) (fun r ↦ r / 2 + c) := by
  refine ⟨(continuousOn_id.div_const 2).add continuousOn_const, fun r hr ↦ ?_, fun r _ s _ ↦ ?_⟩
  · rw [flatStableCurve_interval, Set.mem_Icc] at hr
    rw [abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  · rw [show r / 2 + c - (s / 2 + c) = (r - s) / 2 by ring, Real.rpow_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (r - s)]

/-- Nonconstant admissible test function $\psi(r) = r / 2$ in
$\mathcal{D}^1(W_{\mathrm{flat}}(1))$. -/
theorem isAdmissibleTestFn_half_id_flatStableCurve :
    IsAdmissibleTestFn 1 (flatStableCurve 1) (fun r ↦ r / 2) := by
  simpa only [add_zero] using isAdmissibleTestFn_half_add_const (b := 1) (c := 0)
    (le_refl 0) (by norm_num)

/-- Existence of overlapping distinct flat stable curves carrying distinct nonconstant coupled test
functions $(\psi_1, \psi_2) \in \mathcal{D}^1(W_1, W_2)$. -/
theorem exists_overlapping_distinct_isAdmissibleTestPair :
    ∃ (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ),
      W₁ ≠ W₂ ∧ (W₁.interval ∩ W₂.interval).Nonempty ∧ ψ₁ ≠ ψ₂ ∧
        IsAdmissibleTestPair 1 W₁ W₂ ψ₁ ψ₂ := by
  refine ⟨flatStableCurve (1 / 4), flatStableCurve (1 / 2),
    fun r ↦ r / 2, fun r ↦ r / 2 + 1 / 4,
    fun h ↦ by have hb := congrArg StableCurve.b h; norm_num at hb,
    ⟨0, by simp⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    ?_, isAdmissibleTestFn_half_add_const (by norm_num) (by norm_num), ?_⟩
  · simpa only [add_zero] using isAdmissibleTestFn_half_add_const (b := 1 / 4) (c := 0)
      (le_refl 0) (by norm_num)
  · intro r _
    rw [testFnDiffStar_def, flatStableCurve_arclengthDensity, flatStableCurve_arclengthDensity,
      stableCurveDist_flatStableCurve_quarter_half,
      show r / 2 * 1 - (r / 2 + 1 / 4) * 1 = -(1 / 4 : ℝ) by ring]
    norm_num

/-- Constant $\psi \equiv 2$ lies outside $\mathcal{D}^\alpha(W_{\mathrm{flat}}(1))$. -/
theorem not_isAdmissibleTestFn_const_two (α : ℝ) :
    ¬ IsAdmissibleTestFn α (flatStableCurve 1) (fun _ ↦ 2) := fun h ↦ by
  have h0 : |(2 : ℝ)| ≤ 1 := h.abs_le_one (r := 0) (by simp)
  norm_num at h0

/-- Negative witness for `Dynamics.IsAdmissibleTestPair`: the admissible constant test functions
$0$ and $1$ on the overlapping distinct flat stable curves $W_{\mathrm{flat}}(1 / 4)$ and
$W_{\mathrm{flat}}(1 / 2)$ violate the coupling bound $d_*(0, 1)(0) = 1 \not\le 1 / 4$. -/
theorem not_isAdmissibleTestPair_zero_one_flatStableCurve (α : ℝ) :
    ¬ IsAdmissibleTestPair α (flatStableCurve (1 / 4)) (flatStableCurve (1 / 2))
      (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro h
  have h0 := h.2.2 0 ⟨by simp, by simp⟩
  rw [testFnDiffStar_def, flatStableCurve_arclengthDensity, flatStableCurve_arclengthDensity,
    stableCurveDist_flatStableCurve_quarter_half] at h0
  norm_num at h0

/-- Non-tautology witness for `Dynamics.IsAdmissibleTestPair`: there exist distinct overlapping
flat stable curves carrying individually admissible test functions that fail the coupling bound. -/
theorem exists_not_isAdmissibleTestPair (α : ℝ) :
    ∃ (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ),
      W₁ ≠ W₂ ∧ (W₁.interval ∩ W₂.interval).Nonempty ∧
        IsAdmissibleTestFn α W₁ ψ₁ ∧ IsAdmissibleTestFn α W₂ ψ₂ ∧
        ¬ IsAdmissibleTestPair α W₁ W₂ ψ₁ ψ₂ := by
  refine ⟨flatStableCurve (1 / 4), flatStableCurve (1 / 2), fun _ ↦ 0, fun _ ↦ 1,
    fun h ↦ by have hb := congrArg StableCurve.b h; norm_num at hb,
    ⟨0, by simp⟩, ?_, isAdmissibleTestFn_const_one α _,
    not_isAdmissibleTestPair_zero_one_flatStableCurve α⟩
  exact ⟨continuousOn_const, fun _ _ ↦ by norm_num, fun r _ s _ ↦ by
    rw [sub_self, abs_zero]; exact Real.rpow_nonneg (abs_nonneg _) α⟩

/-- Polynomial curve-length weight $w_p(\ell) = \ell^{1 / p}$ at positive temperature. -/
noncomputable def curveLenWeightPos (p ℓ : ℝ) : ℝ := ℓ ^ (1 / p)

/-- Definitional expansion of `Dynamics.curveLenWeightPos`. -/
lemma curveLenWeightPos_def (p ℓ : ℝ) : curveLenWeightPos p ℓ = ℓ ^ (1 / p) := rfl

/-- Normalization $w_p(1) = 1$. -/
@[simp, grind =]
theorem curveLenWeightPos_one_right (p : ℝ) : curveLenWeightPos p 1 = 1 := by
  rw [curveLenWeightPos_def, Real.one_rpow]

/-- Linear specialization $w_1(\ell) = \ell$. -/
@[simp, grind =]
theorem curveLenWeightPos_one_left (ℓ : ℝ) : curveLenWeightPos 1 ℓ = ℓ := by
  rw [curveLenWeightPos_def, div_one, Real.rpow_one]

/-- Positive-temperature unstable modulus $\varpi_\gamma(\varepsilon) = \varepsilon^{-\gamma}$. -/
noncomputable def unstableModulusPos (γ ε : ℝ) : ℝ := ε ^ (-γ)

/-- Definitional expansion of `Dynamics.unstableModulusPos`. -/
lemma unstableModulusPos_def (γ ε : ℝ) : unstableModulusPos γ ε = ε ^ (-γ) := rfl

/-- Normalization $\varpi_\gamma(1) = 1$. -/
@[simp, grind =]
theorem unstableModulusPos_one_right (γ : ℝ) : unstableModulusPos γ 1 = 1 := by
  rw [unstableModulusPos_def, Real.one_rpow]

/-- Strict positivity $\varpi_\gamma(\varepsilon) > 0$ for $\varepsilon > 0$. -/
theorem unstableModulusPos_pos (γ : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < unstableModulusPos γ ε :=
  Real.rpow_pos_of_pos hε (-γ)

/-- Zero-temperature logarithmic curve-length weight
$w_{0, \gamma}(\ell) = |\log \ell|^{-\gamma}$. -/
noncomputable def curveLenWeightZero (γ ℓ : ℝ) : ℝ := |Real.log ℓ| ^ (-γ)

/-- Definitional expansion of `Dynamics.curveLenWeightZero`. -/
lemma curveLenWeightZero_def (γ ℓ : ℝ) : curveLenWeightZero γ ℓ = |Real.log ℓ| ^ (-γ) := rfl

/-- Normalization $w_{0, 0}(\ell) = 1$. -/
@[simp, grind =]
theorem curveLenWeightZero_zero_left (ℓ : ℝ) : curveLenWeightZero 0 ℓ = 1 := by
  rw [curveLenWeightZero_def, neg_zero, Real.rpow_zero]

/-- Zero-temperature logarithmic unstable modulus
$\varpi_{0, \varsigma}(\varepsilon) = |\log \varepsilon|^\varsigma$. -/
noncomputable def unstableModulusZero (ς ε : ℝ) : ℝ := |Real.log ε| ^ ς

/-- Definitional expansion of `Dynamics.unstableModulusZero`. -/
lemma unstableModulusZero_def (ς ε : ℝ) : unstableModulusZero ς ε = |Real.log ε| ^ ς := rfl

/-- Normalization $\varpi_{0, 0}(\varepsilon) = 1$. -/
@[simp, grind =]
theorem unstableModulusZero_zero_left (ε : ℝ) : unstableModulusZero 0 ε = 1 := by
  rw [unstableModulusZero_def, Real.rpow_zero]

/-- Nonnegativity $\varpi_{0, \varsigma}(\varepsilon) \ge 0$. -/
theorem unstableModulusZero_nonneg (ς ε : ℝ) : 0 ≤ unstableModulusZero ς ε :=
  Real.rpow_nonneg (abs_nonneg _) ς

/-- Reciprocity $\varpi_{0, \gamma}(\varepsilon) w_{0, \gamma}(\varepsilon) = 1$ for
$\varepsilon > 0$, $\varepsilon \ne 1$. -/
theorem unstableModulusZero_mul_curveLenWeightZero (γ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≠ 1) :
    unstableModulusZero γ ε * curveLenWeightZero γ ε = 1 := by
  rw [unstableModulusZero_def, curveLenWeightZero_def]
  have hlog : 0 < |Real.log ε| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε hε1)
  rw [← Real.rpow_add hlog, add_neg_cancel, Real.rpow_zero]

/-- Bounded logarithmic tangency weight ratio: for every $\ell \in (0, 1)$,
$w_{0, \gamma}(\ell^{1/2}) |\log \ell|^\gamma = 2^\gamma$. -/
theorem curveLenWeightZero_rpow_half_mul (γ : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    curveLenWeightZero γ (ℓ ^ ((1 : ℝ) / 2)) * |Real.log ℓ| ^ γ = (2 : ℝ) ^ γ := by
  have habs_pos : 0 < |Real.log ℓ| := abs_pos_of_neg (Real.log_neg hℓ0 hℓ1)
  have hlog_half : |Real.log (ℓ ^ ((1 : ℝ) / 2))| = (1 / 2 : ℝ) * |Real.log ℓ| := by
    rw [Real.log_rpow hℓ0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hhalf_pow : ((1 / 2 : ℝ) ^ (-γ)) = (2 : ℝ) ^ γ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg]
  rw [curveLenWeightZero_def, hlog_half, Real.mul_rpow (by norm_num) habs_pos.le,
    hhalf_pow, mul_assoc, ← Real.rpow_add habs_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Polynomial tangency weight blow-up: for every $p > 0$ and $M \in \mathbb{R}$, there exists
$\ell \in (0, 1)$ such that $w_p(\ell^{1/2}) \ell^{-1/p} > M$. -/
theorem exists_gt_curveLenWeightPos_rpow_half {p : ℝ} (hp : 0 < p) (M : ℝ) :
    ∃ ℓ ∈ Set.Ioo (0 : ℝ) 1,
      M < curveLenWeightPos p (ℓ ^ ((1 : ℝ) / 2)) * ℓ ^ (-(1 / p)) := by
  let B : ℝ := max M 1 + 1
  have hB_gt1 : 1 < B := by dsimp [B]; linarith [le_max_right M 1]
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have hB_gtM : M < B := by dsimp [B]; linarith [le_max_left M 1]
  let ℓ : ℝ := B ^ (-2 * p)
  refine ⟨ℓ, ⟨Real.rpow_pos_of_pos hB_pos _,
    Real.rpow_lt_one_of_one_lt_of_neg hB_gt1 (by linarith)⟩,
    ?_⟩
  have hp_ne : p ≠ 0 := hp.ne'
  have h1 : curveLenWeightPos p (ℓ ^ ((1 : ℝ) / 2)) = B ^ (-1 : ℝ) := by
    dsimp [ℓ]; rw [curveLenWeightPos_def, ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le]
    congr 1; field_simp
  have h2 : ℓ ^ (-(1 / p)) = B ^ (2 : ℝ) := by
    dsimp [ℓ]; rw [← Real.rpow_mul hB_pos.le]; congr 1; field_simp
  rw [h1, h2, ← Real.rpow_add hB_pos, show (-1 : ℝ) + 2 = 1 by norm_num, Real.rpow_one]
  exact hB_gtM

end FlatCurvesTestFunctionsAndWeights

end Dynamics
