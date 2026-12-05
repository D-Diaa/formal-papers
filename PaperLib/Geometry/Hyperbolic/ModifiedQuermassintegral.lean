module

public import PaperLib.Geometry.GeometricFlow.ShiftedCurvature
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Modified Quermassintegrals and Alexandrov–Fenchel Deficit Reduction

Algebraic, analytic, and quantitative stability theory of hyperbolic quermassintegrals, modified
quermassintegrals (reusing `modifiedQuermass`), hyperbolic ball profile functions
$f_i, \tilde{f}_i$, Steiner weights $\ell_{k+1}$, and the Alexandrov–Fenchel deficit comparison
$D_{1,0} \le C(k, l, r_{\mathrm{lo}}) D_{k,l}$.

## Main declarations

* `unmodifiedTransform`, `unmodifiedTransform_modifiedQuermass`,
  `modifiedQuermass_unmodifiedTransform` (in `TauCeti.Hyperbolic`): inverse binomial transform
  paired with `modifiedQuermass`.
* `unitSphereArea`, `unitSphereArea_pos`, `hypBallQuermass`, `hypBallModQuermass`,
  `steinerWeight`: unit-sphere area $\omega_n$, hyperbolic ball profiles $f_i, \tilde{f}_i$, and
  Steiner weights $\ell_{k+1}$, with derivatives, continuity, strict monotonicity, positivity,
  surjectivity, exact binomial identities, and increment bounds.
* `choose_div_choose_sub_ge`, `choose_div_choose_strictMono`: binomial ratio monotonicity and
  sharp adjacent-step lower bound.
* `afDeficitReductionConst`, `hypBallModQuermass_zero_sub_le_deficit`,
  `af_inequality_of_modRadii_mono`, `af_deficit_isoperimetric_reduction`,
  `af_deficit_eq_zero_imp`, `modQuermass_eq_adjacent_of_eq`, `af_deficit_zero_witness`,
  `af_deficit_strict_witness`: master Alexandrov–Fenchel deficit reduction
  $D_{1,0} \le C(k, l, r_{\mathrm{lo}}) D_{k,l}$, zero-deficit rigidity, modified AF equality
  chain lemma, and concrete witnesses.
-/

public section

open PaperLib.Geometry.GeometricFlow

namespace PaperLib.Geometry.Hyperbolic

open Filter MeasureTheory Set
open scoped Topology

/-! ### Binomial / modified quermassintegral transform -/

/-- Inverse binomial transform mapping modified quermassintegrals `Wtilde` back to
quermassintegrals `k ↦ ∑ i ∈ range (k + 1), choose k i * Wtilde i`. -/
@[expose]
def unmodifiedTransform (Wtilde : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Wtilde i

theorem unmodifiedTransform_def (Wtilde : ℕ → ℝ) (k : ℕ) :
    unmodifiedTransform Wtilde k =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Wtilde i := rfl

@[simp, grind =] theorem unmodifiedTransform_zero (Wtilde : ℕ → ℝ) :
    unmodifiedTransform Wtilde 0 = Wtilde 0 := by simp [unmodifiedTransform_def]

@[simp, grind =] theorem unmodifiedTransform_one (Wtilde : ℕ → ℝ) :
    unmodifiedTransform Wtilde 1 = Wtilde 0 + Wtilde 1 := by
  simp [unmodifiedTransform_def, Finset.sum_range_succ]

@[simp] theorem modifiedQuermass_add (W₁ W₂ : ℕ → ℝ) (k : ℕ) :
    modifiedQuermass (fun i ↦ W₁ i + W₂ i) k =
      modifiedQuermass W₁ k + modifiedQuermass W₂ k := by
  simp only [modifiedQuermass_def, mul_add, Finset.sum_add_distrib]

@[simp] theorem modifiedQuermass_sub (W₁ W₂ : ℕ → ℝ) (k : ℕ) :
    modifiedQuermass (fun i ↦ W₁ i - W₂ i) k =
      modifiedQuermass W₁ k - modifiedQuermass W₂ k := by
  simp only [modifiedQuermass_def, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem modifiedQuermass_smul (c : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    modifiedQuermass (fun i ↦ c * W i) k = c * modifiedQuermass W k := by
  simp only [modifiedQuermass_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem unmodifiedTransform_add (W₁ W₂ : ℕ → ℝ) (k : ℕ) :
    unmodifiedTransform (fun i ↦ W₁ i + W₂ i) k =
      unmodifiedTransform W₁ k + unmodifiedTransform W₂ k := by
  simp only [unmodifiedTransform_def, mul_add, Finset.sum_add_distrib]

@[simp] theorem unmodifiedTransform_sub (W₁ W₂ : ℕ → ℝ) (k : ℕ) :
    unmodifiedTransform (fun i ↦ W₁ i - W₂ i) k =
      unmodifiedTransform W₁ k - unmodifiedTransform W₂ k := by
  simp only [unmodifiedTransform_def, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem unmodifiedTransform_smul (c : ℝ) (Wtilde : ℕ → ℝ) (k : ℕ) :
    unmodifiedTransform (fun i ↦ c * Wtilde i) k = c * unmodifiedTransform Wtilde k := by
  simp only [unmodifiedTransform_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Congruence of `modifiedQuermass` on sequences agreeing up to index `k`. -/
theorem modifiedQuermass_congr {W₁ W₂ : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, W₁ i = W₂ i) :
    modifiedQuermass W₁ k = modifiedQuermass W₂ k := by
  simp only [modifiedQuermass_def]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Congruence of `unmodifiedTransform` on sequences agreeing up to index `k`. -/
theorem unmodifiedTransform_congr {W₁ W₂ : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, W₁ i = W₂ i) :
    unmodifiedTransform W₁ k = unmodifiedTransform W₂ k :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma binomial_transform_comp (a b : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), a ^ (k - i) * (Nat.choose k i : ℝ) *
        (∑ j ∈ Finset.range (i + 1), b ^ (i - j) * (Nat.choose i j : ℝ) * f j) =
      ∑ j ∈ Finset.range (k + 1), (a + b) ^ (k - j) * (Nat.choose k j : ℝ) * f j := by
  let term (i j : ℕ) : ℝ :=
    a ^ (k - i) * (Nat.choose k i : ℝ) * (b ^ (i - j) * (Nat.choose i j : ℝ) * f j)
  have hswap : ∑ i ∈ Finset.range (k + 1), a ^ (k - i) * (Nat.choose k i : ℝ) *
      (∑ j ∈ Finset.range (i + 1), b ^ (i - j) * (Nat.choose i j : ℝ) * f j) =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), if j ≤ i then term i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
    exact ⟨fun hj ↦ ⟨hj.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hj⟩, fun h ↦ h.2⟩
  rw [hswap]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hreindex : ∑ i ∈ Finset.range (k + 1), (if j ≤ i then term i j else 0) =
      ∑ m ∈ Finset.range (k - j + 1),
        b ^ m * a ^ (k - j - m) * (Nat.choose (k - j) m : ℝ) * ((Nat.choose k j : ℝ) * f j) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun i ↦ i - j) (fun m ↦ j + m) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; omega
    · intro m _; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hi
      have hmul : (Nat.choose k i : ℝ) * (Nat.choose i j : ℝ) =
          (Nat.choose k j : ℝ) * (Nat.choose (k - j) (i - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul hi.2
      dsimp only [term]; rw [show k - i = k - j - (i - j) by omega]
      linear_combination b ^ (i - j) * a ^ (k - j - (i - j)) * f j * hmul
  rw [hreindex, ← Finset.sum_mul, ← add_pow b a (k - j), add_comm b a]; ring

private lemma sum_zero_pow_choose (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (0 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f j = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hne; simp [zero_pow (by have := Finset.mem_range.mp hj; omega : k - j ≠ 0)]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk


/-- Exact binomial inversion: `unmodifiedTransform` is a left inverse to
`modifiedQuermass`. -/
@[simp, grind =] theorem unmodifiedTransform_modifiedQuermass (W : ℕ → ℝ) (k : ℕ) :
    unmodifiedTransform (modifiedQuermass W) k = W k := by
  have h := binomial_transform_comp 1 (-1) W k
  simp only [one_pow, one_mul, add_neg_cancel] at h
  rw [← sum_zero_pow_choose W k]
  simpa only [unmodifiedTransform_def, modifiedQuermass_def] using h

/-- Exact binomial inversion: `modifiedQuermass` is a left inverse to
`unmodifiedTransform`. -/
@[simp, grind =] theorem modifiedQuermass_unmodifiedTransform (Wtilde : ℕ → ℝ) (k : ℕ) :
    modifiedQuermass (unmodifiedTransform Wtilde) k = Wtilde k := by
  have h := binomial_transform_comp (-1) 1 Wtilde k
  simp only [one_pow, one_mul, neg_add_cancel] at h
  rw [← sum_zero_pow_choose Wtilde k]
  simpa only [modifiedQuermass_def, unmodifiedTransform_def] using h

/-! ### Hyperbolic ball quermassintegral profiles and Steiner weights -/

/-- Surface area $\omega_n = 2 \pi^{(n+1)/2} / \Gamma((n+1)/2)$ of the unit $n$-sphere
$\mathbb{S}^n \subset \mathbb{R}^{n+1}$. -/
@[expose]
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

theorem unitSphereArea_def (n : ℕ) :
    unitSphereArea n =
      2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := rfl

/-- The unit $n$-sphere surface area is strictly positive for every `n : ℕ`. -/
theorem unitSphereArea_pos (n : ℕ) : 0 < unitSphereArea n :=
  div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by positivity))

/-- Hyperbolic geodesic ball quermassintegral profile
$f_i(r) = \omega \int_0^r \sinh^{n-i} t \cosh^i t \, dt$. -/
@[expose]
noncomputable def hypBallQuermass (ω : ℝ) (n i : ℕ) (r : ℝ) : ℝ :=
  ω * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - i) * Real.cosh t ^ i

theorem hypBallQuermass_def (ω : ℝ) (n i : ℕ) (r : ℝ) :
    hypBallQuermass ω n i r =
      ω * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - i) * Real.cosh t ^ i := rfl

/-- Hyperbolic geodesic ball modified quermassintegral profile
$\tilde{f}_i(r) = \omega \int_0^r \sinh^{n-i} t \, e^{-i t} \, dt$. -/
@[expose]
noncomputable def hypBallModQuermass (ω : ℝ) (n i : ℕ) (r : ℝ) : ℝ :=
  ω * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - i) * Real.exp (-(i : ℝ) * t)

theorem hypBallModQuermass_def (ω : ℝ) (n i : ℕ) (r : ℝ) :
    hypBallModQuermass ω n i r =
      ω * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - i) * Real.exp (-(i : ℝ) * t) := rfl

/-- Hyperbolic Steiner weight $\ell_{k+1}(t) = \int_0^t \sinh^k s \cosh^{n-k} s \, ds$. -/
@[expose]
noncomputable def steinerWeight (n k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sinh s ^ k * Real.cosh s ^ (n - k)

theorem steinerWeight_def (n k : ℕ) (t : ℝ) :
    steinerWeight n k t =
      ∫ s in (0 : ℝ)..t, Real.sinh s ^ k * Real.cosh s ^ (n - k) := rfl

@[simp, grind =] theorem hypBallQuermass_zero (ω : ℝ) (n i : ℕ) :
    hypBallQuermass ω n i 0 = 0 := by simp [hypBallQuermass_def]

@[simp, grind =] theorem hypBallModQuermass_zero (ω : ℝ) (n i : ℕ) :
    hypBallModQuermass ω n i 0 = 0 := by simp [hypBallModQuermass_def]

@[simp, grind =] theorem steinerWeight_zero (n k : ℕ) :
    steinerWeight n k 0 = 0 := by simp [steinerWeight_def]

@[simp, grind =] theorem hypBallModQuermass_order_zero (ω : ℝ) (n : ℕ) (r : ℝ) :
    hypBallModQuermass ω n 0 r = hypBallQuermass ω n 0 r := by
  simp [hypBallModQuermass_def, hypBallQuermass_def]

private lemma strictMonoOn_integral_of_pos {g : ℝ → ℝ} (hcont : Continuous g)
    (hpos : ∀ t > 0, 0 < g t) :
    StrictMonoOn (fun r ↦ ∫ t in (0 : ℝ)..r, g t) (Ici (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt; dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 r₁)
    (hcont.intervalIntegrable (μ := volume) r₁ r₂)]
  have hint_pos : 0 < ∫ t in r₁..r₂, g t :=
    intervalIntegral.integral_pos hlt hcont.continuousOn
      (fun t ht ↦ (hpos t (lt_of_le_of_lt hr₁ ht.1)).le)
      ⟨r₂, ⟨hlt.le, le_rfl⟩, hpos r₂ (lt_of_le_of_lt hr₁ hlt)⟩
  linarith

private lemma hasDerivAt_integral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, g t) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
    (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt

/-- Derivative of `hypBallQuermass ω n i` at every real radius `r`. -/
theorem hasDerivAt_hypBallQuermass (ω : ℝ) (n i : ℕ) (r : ℝ) :
    HasDerivAt (hypBallQuermass ω n i) (ω * (Real.sinh r ^ (n - i) * Real.cosh r ^ i)) r :=
  (hasDerivAt_integral_of_continuous (by fun_prop) r).const_mul ω

/-- Derivative of `hypBallModQuermass ω n i` at every real radius `r`. -/
theorem hasDerivAt_hypBallModQuermass (ω : ℝ) (n i : ℕ) (r : ℝ) :
    HasDerivAt (hypBallModQuermass ω n i)
      (ω * (Real.sinh r ^ (n - i) * Real.exp (-(i : ℝ) * r))) r :=
  (hasDerivAt_integral_of_continuous (by fun_prop) r).const_mul ω

/-- Derivative of `steinerWeight n k` at every real `t`. -/
theorem hasDerivAt_steinerWeight (n k : ℕ) (t : ℝ) :
    HasDerivAt (steinerWeight n k) (Real.sinh t ^ k * Real.cosh t ^ (n - k)) t :=
  hasDerivAt_integral_of_continuous (by fun_prop) t

/-- Continuity of `hypBallQuermass ω n i` on `ℝ`. -/
theorem continuous_hypBallQuermass (ω : ℝ) (n i : ℕ) : Continuous (hypBallQuermass ω n i) :=
  Differentiable.continuous fun r ↦ (hasDerivAt_hypBallQuermass ω n i r).differentiableAt

/-- Continuity of `hypBallModQuermass ω n i` on `ℝ`. -/
theorem continuous_hypBallModQuermass (ω : ℝ) (n i : ℕ) :
    Continuous (hypBallModQuermass ω n i) :=
  Differentiable.continuous fun r ↦ (hasDerivAt_hypBallModQuermass ω n i r).differentiableAt

/-- Continuity of `steinerWeight n k` on `ℝ`. -/
theorem continuous_steinerWeight (n k : ℕ) : Continuous (steinerWeight n k) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_steinerWeight n k t).differentiableAt

/-- Strict monotonicity of `hypBallQuermass ω n i` on `[0, ∞)` for `ω > 0`. -/
theorem strictMonoOn_hypBallQuermass {ω : ℝ} (hω : 0 < ω) (n i : ℕ) :
    StrictMonoOn (hypBallQuermass ω n i) (Ici (0 : ℝ)) :=
  fun _ hr₁ _ hr₂ hlt ↦ mul_lt_mul_of_pos_left
    (strictMonoOn_integral_of_pos (by fun_prop) (fun t ht ↦
      mul_pos (pow_pos (Real.sinh_pos_iff.mpr ht) _) (pow_pos (Real.cosh_pos t) _)) hr₁ hr₂ hlt) hω

/-- Strict monotonicity of `hypBallModQuermass ω n i` on `[0, ∞)` for `ω > 0`. -/
theorem strictMonoOn_hypBallModQuermass {ω : ℝ} (hω : 0 < ω) (n i : ℕ) :
    StrictMonoOn (hypBallModQuermass ω n i) (Ici (0 : ℝ)) :=
  fun _ hr₁ _ hr₂ hlt ↦ mul_lt_mul_of_pos_left
    (strictMonoOn_integral_of_pos (by fun_prop) (fun t ht ↦
      mul_pos (pow_pos (Real.sinh_pos_iff.mpr ht) _) (Real.exp_pos _)) hr₁ hr₂ hlt) hω

/-- Strict monotonicity of `steinerWeight n k` on `[0, ∞)`. -/
theorem strictMonoOn_steinerWeight (n k : ℕ) : StrictMonoOn (steinerWeight n k) (Ici (0 : ℝ)) :=
  strictMonoOn_integral_of_pos (by fun_prop) fun t ht ↦
    mul_pos (pow_pos (Real.sinh_pos_iff.mpr ht) _) (pow_pos (Real.cosh_pos t) _)

private lemma hypBallModQuermass_sub_nonneg {ω : ℝ} (hω : 0 < ω) (n i : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    0 ≤ hypBallModQuermass ω n i r₂ - hypBallModQuermass ω n i r₁ := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · exact sub_nonneg.mpr (strictMonoOn_hypBallModQuermass hω n i hr₁ (hr₁.trans hlt.le) hlt).le

/-- Strict positivity of `hypBallQuermass ω n i r` for `ω > 0` and `r > 0`. -/
theorem hypBallQuermass_pos {ω : ℝ} (hω : 0 < ω) (n i : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < hypBallQuermass ω n i r := by
  simpa only [hypBallQuermass_zero] using strictMonoOn_hypBallQuermass hω n i (le_refl 0) hr.le hr

/-- Strict positivity of `hypBallModQuermass ω n i r` for `ω > 0` and `r > 0`. -/
theorem hypBallModQuermass_pos {ω : ℝ} (hω : 0 < ω) (n i : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < hypBallModQuermass ω n i r := by
  simpa only [hypBallModQuermass_zero] using
    strictMonoOn_hypBallModQuermass hω n i (le_refl 0) hr.le hr

/-- Strict positivity of `steinerWeight n k t` for `t > 0`. -/
theorem steinerWeight_pos (n k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < steinerWeight n k t := by
  simpa only [steinerWeight_zero] using strictMonoOn_steinerWeight n k (le_refl 0) ht.le ht

/-- Nonnegativity of `hypBallQuermass ω n i r` for `ω > 0` and `0 ≤ r`. -/
theorem hypBallQuermass_nonneg {ω : ℝ} (hω : 0 < ω) (n i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ hypBallQuermass ω n i r :=
  hr.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (hypBallQuermass_pos hω n i h).le

/-- Nonnegativity of `hypBallModQuermass ω n i r` for `ω > 0` and `0 ≤ r`. -/
theorem hypBallModQuermass_nonneg {ω : ℝ} (hω : 0 < ω) (n i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ hypBallModQuermass ω n i r := by
  simpa only [hypBallModQuermass_zero, sub_zero] using
    hypBallModQuermass_sub_nonneg hω n i le_rfl hr

/-- The hyperbolic ball quermassintegral profile `hypBallQuermass ω n i` diverges to `+∞` as
`r → +∞` whenever `ω > 0`. -/
theorem hypBallQuermass_tendsto_atTop {ω : ℝ} (hω : 0 < ω) (n i : ℕ) :
    Tendsto (hypBallQuermass ω n i) atTop atTop := by
  have hc_pos : 0 < Real.sinh 1 ^ (n - i) := pow_pos (Real.sinh_pos_iff.mpr one_pos) _
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop
      hc_pos).const_mul_atTop hω)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [hypBallQuermass_def]
  refine mul_le_mul_of_nonneg_left ?_ hω.le
  have hcont : Continuous fun t : ℝ ↦ Real.sinh t ^ (n - i) * Real.cosh t ^ i := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 r)]
  have h01 : 0 ≤ ∫ t in (0 : ℝ)..1, Real.sinh t ^ (n - i) * Real.cosh t ^ i :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      mul_nonneg (pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) _) (pow_nonneg (Real.cosh_pos t).le _)
  have h1r : Real.sinh 1 ^ (n - i) * (r - 1) ≤
      ∫ t in (1 : ℝ)..r, Real.sinh t ^ (n - i) * Real.cosh t ^ i := by
    rw [show Real.sinh 1 ^ (n - i) * (r - 1) = ∫ _t in (1 : ℝ)..r, Real.sinh 1 ^ (n - i) by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on hr intervalIntegrable_const
      (hcont.intervalIntegrable 1 r) fun t ht ↦ ?_
    simpa only [mul_one] using mul_le_mul
      (pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr zero_le_one)
        (Real.sinh_strictMono.monotone ht.1) _)
      (one_le_pow₀ (Real.one_le_cosh t)) zero_le_one
      (pow_nonneg (Real.sinh_nonneg_iff.mpr (zero_le_one.trans ht.1)) _)
  dsimp only [id_eq]; linarith

/-- Bijective surjectivity onto `[0, ∞)`: for every `ω > 0` and `y ≥ 0`, there is a unique
radius `r ≥ 0` with `hypBallQuermass ω n i r = y`. -/
theorem exists_hypBallQuermass_eq {ω : ℝ} (hω : 0 < ω) (n i : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∃! r : ℝ, 0 ≤ r ∧ hypBallQuermass ω n i r = y := by
  obtain ⟨R, hR⟩ :=
    (tendsto_atTop.mp (hypBallQuermass_tendsto_atTop hω n i) y).exists_forall_of_atTop
  have hmem : y ∈ Icc (hypBallQuermass ω n i 0) (hypBallQuermass ω n i (max R 0)) := by
    rw [hypBallQuermass_zero]; exact ⟨hy, hR (max R 0) (le_max_left R 0)⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (le_max_right R 0)
    (continuous_hypBallQuermass ω n i).continuousOn hmem
  exact ⟨r, ⟨hr_mem.1, hr_eq⟩, fun r' ⟨hr'0, hr'eq⟩ ↦
    (strictMonoOn_hypBallQuermass hω n i).injOn hr'0 hr_mem.1 (hr'eq.trans hr_eq.symm)⟩

private lemma cosh_sub_sinh (t : ℝ) : Real.cosh t - Real.sinh t = Real.exp (-t) := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- Exact binomial transform identity: the alternating binomial transform of `hypBallQuermass`
equals `hypBallModQuermass` for every `k ≤ n`. -/
theorem modifiedQuermass_hypBallQuermass (ω : ℝ) {n k : ℕ} (hkn : k ≤ n) (r : ℝ) :
    modifiedQuermass (fun i ↦ hypBallQuermass ω n i r) k = hypBallModQuermass ω n k r := by
  rw [modifiedQuermass_def, hypBallModQuermass_def]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * hypBallQuermass ω n i r =
        ω * ∫ t in (0 : ℝ)..r, (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
          (Real.sinh t ^ (n - i) * Real.cosh t ^ i) := fun i _ ↦ by
    rw [hypBallQuermass_def, intervalIntegral.integral_const_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 r)]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hpow : ∀ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * (Real.sinh t ^ (n - i) * Real.cosh t ^ i) =
        Real.sinh t ^ (n - k) *
          (Real.cosh t ^ i * (-Real.sinh t) ^ (k - i) * (Nat.choose k i : ℝ)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n - i = (n - k) + (k - i) by omega, pow_add, neg_eq_neg_one_mul, mul_pow]; ring
  rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, ← add_pow (Real.cosh t) (-Real.sinh t) k,
    ← sub_eq_add_neg, cosh_sub_sinh, ← Real.exp_nat_mul]
  congr 2; ring

/-- Inverse binomial transform identity: `unmodifiedTransform` recovers `hypBallQuermass` from
`hypBallModQuermass` for every `k ≤ n`. -/
theorem unmodifiedTransform_hypBallModQuermass (ω : ℝ) {n k : ℕ} (hkn : k ≤ n) (r : ℝ) :
    unmodifiedTransform (fun i ↦ hypBallModQuermass ω n i r) k = hypBallQuermass ω n k r := by
  have hcongr := unmodifiedTransform_congr (k := k) fun i hi ↦
    (modifiedQuermass_hypBallQuermass ω (hi.trans hkn) r).symm
  rw [hcongr, unmodifiedTransform_modifiedQuermass]

private lemma hypBallModQuermass_sub_eq (ω : ℝ) (n i : ℕ) (r₀ r₁ : ℝ) :
    hypBallModQuermass ω n i r₁ - hypBallModQuermass ω n i r₀ =
      ω * ∫ t in r₀..r₁, Real.sinh t ^ (n - i) * Real.exp (-(i : ℝ) * t) := by
  have hc : Continuous fun t : ℝ ↦ Real.sinh t ^ (n - i) * Real.exp (-(i : ℝ) * t) := by fun_prop
  simp only [hypBallModQuermass_def, ← mul_sub]; congr 1
  have := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r₀) (hc.intervalIntegrable (μ := volume) r₀ r₁)
  linarith

/-- Increment comparison between order-`i` and order-`0` modified hyperbolic ball profiles on
`[r₀, r₁]` with `0 < rLo ≤ r₀ ≤ r₁`. -/
theorem hypBallModQuermass_sub_le {ω : ℝ} (hω : 0 < ω) {n i : ℕ} (hin : i ≤ n)
    {rLo r₀ r₁ : ℝ} (hrLo : 0 < rLo) (h0 : rLo ≤ r₀) (h01 : r₀ ≤ r₁) :
    hypBallModQuermass ω n i r₁ - hypBallModQuermass ω n i r₀ ≤
      (Real.exp (-rLo) / Real.sinh rLo) ^ i *
        (hypBallModQuermass ω n 0 r₁ - hypBallModQuermass ω n 0 r₀) := by
  rw [hypBallModQuermass_sub_eq, hypBallModQuermass_sub_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hω.le
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h01
    ((by fun_prop : Continuous _).intervalIntegrable r₀ r₁)
    ((by fun_prop : Continuous _).intervalIntegrable r₀ r₁) fun t ht ↦ ?_
  have ht_ge : rLo ≤ t := h0.trans ht.1
  have hsinh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr (lt_of_lt_of_le hrLo ht_ge)
  have hpow : (Real.exp (-t) / Real.sinh t) ^ i ≤ (Real.exp (-rLo) / Real.sinh rLo) ^ i :=
    pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le hsinh_t.le)
      (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg ht_ge))
        (Real.sinh_pos_iff.mpr hrLo) (Real.sinh_strictMono.monotone ht_ge)) i
  have hident : Real.sinh t ^ (n - i) * Real.exp (-(i : ℝ) * t) =
      (Real.exp (-t) / Real.sinh t) ^ i * Real.sinh t ^ n := by
    have hexp : Real.exp (-(i : ℝ) * t) = Real.exp (-t) ^ i := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsplit : Real.sinh t ^ n = Real.sinh t ^ (n - i) * Real.sinh t ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hin]
    rw [hexp, div_pow, hsplit]; field_simp [(pow_pos hsinh_t i).ne']
  rw [hident]
  simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hsinh_t.le n)

/-- Corollary of `hypBallModQuermass_sub_le` replacing `exp (-rLo) / sinh rLo` by `(sinh rLo)⁻¹`. -/
theorem hypBallModQuermass_sub_le_inv_sinh {ω : ℝ} (hω : 0 < ω) {n i : ℕ} (hin : i ≤ n)
    {rLo r₀ r₁ : ℝ} (hrLo : 0 < rLo) (h0 : rLo ≤ r₀) (h01 : r₀ ≤ r₁) :
    hypBallModQuermass ω n i r₁ - hypBallModQuermass ω n i r₀ ≤
      (Real.sinh rLo)⁻¹ ^ i *
        (hypBallModQuermass ω n 0 r₁ - hypBallModQuermass ω n 0 r₀) := by
  refine (hypBallModQuermass_sub_le hω hin hrLo h0 h01).trans ?_
  have hsinh_pos : 0 < Real.sinh rLo := Real.sinh_pos_iff.mpr hrLo
  have hratio : Real.exp (-rLo) / Real.sinh rLo ≤ (Real.sinh rLo)⁻¹ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) hsinh_pos.le
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le hsinh_pos.le) hratio i)
    (hypBallModQuermass_sub_nonneg hω n 0 (lt_of_lt_of_le hrLo h0).le h01)

/-! ### Binomial ratio monotonicity and master Alexandrov–Fenchel deficit reduction -/

private lemma choose_succ_mul_cast {m b : ℕ} (hb : b ≤ m) :
    (Nat.choose m (b + 1) : ℝ) * ((b : ℝ) + 1) = (Nat.choose m b : ℝ) * ((m : ℝ) - (b : ℝ)) := by
  have hcast : ((Nat.choose m (b + 1) * (b + 1) : ℕ) : ℝ) =
      ((Nat.choose m b * (m - b) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m b
  simpa [Nat.cast_sub hb] using hcast

private lemma sub_div_pos_of_lt {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) :
    0 < ((k : ℝ) - (l : ℝ)) / (l : ℝ) :=
  div_pos (sub_pos.mpr (by exact_mod_cast hlk)) (by exact_mod_cast hl1)

/-- Sharp adjacent-step lower bound for binomial coefficient ratios: for `1 ≤ a ≤ l < k`,
`(k - l) / l ≤ choose k a / choose l a - choose k (a - 1) / choose l (a - 1)`. -/
theorem choose_div_choose_sub_ge {k l a : ℕ} (ha1 : 1 ≤ a) (hal : a ≤ l) (hlk : l < k) :
    ((k : ℝ) - (l : ℝ)) / (l : ℝ) ≤
      (Nat.choose k a : ℝ) / (Nat.choose l a : ℝ) -
        (Nat.choose k (a - 1) : ℝ) / (Nat.choose l (a - 1) : ℝ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hbl : b < l := by omega
  have hclb_pos : (0 : ℝ) < (Nat.choose l b : ℝ) := by exact_mod_cast Nat.choose_pos hbl.le
  have hcla_pos : (0 : ℝ) < (Nat.choose l (b + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hal
  have hlb_pos : (0 : ℝ) < (l : ℝ) - (b : ℝ) := sub_pos.mpr (by exact_mod_cast hbl)
  have h1 : (Nat.choose k (b + 1) : ℝ) / (Nat.choose l (b + 1) : ℝ) =
      ((Nat.choose k b : ℝ) / (Nat.choose l b : ℝ)) *
        (((k : ℝ) - (b : ℝ)) / ((l : ℝ) - (b : ℝ))) := by
    field_simp [hcla_pos.ne', hclb_pos.ne', hlb_pos.ne']
    refine mul_right_cancel₀ (by positivity : ((b : ℝ) + 1) ≠ 0) ?_
    linear_combination
      (Nat.choose l b : ℝ) * ((l : ℝ) - (b : ℝ)) * choose_succ_mul_cast (lt_trans hbl hlk).le -
      (Nat.choose k b : ℝ) * ((k : ℝ) - (b : ℝ)) * choose_succ_mul_cast hbl.le
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [h1, show ((Nat.choose k b : ℝ) / (Nat.choose l b : ℝ)) *
      (((k : ℝ) - (b : ℝ)) / ((l : ℝ) - (b : ℝ))) - (Nat.choose k b : ℝ) / (Nat.choose l b : ℝ) =
      ((Nat.choose k b : ℝ) / (Nat.choose l b : ℝ)) * (((k : ℝ) - (l : ℝ)) / ((l : ℝ) - (b : ℝ)))
    by field_simp [hlb_pos.ne']; ring]
  have hge1 : (1 : ℝ) ≤ (Nat.choose k b : ℝ) / (Nat.choose l b : ℝ) :=
    (one_le_div hclb_pos).mpr (by exact_mod_cast Nat.choose_le_choose b hlk.le)
  have hfrac : ((k : ℝ) - (l : ℝ)) / (l : ℝ) ≤ ((k : ℝ) - (l : ℝ)) / ((l : ℝ) - (b : ℝ)) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hlk.le)) hlb_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) b])
  simpa only [one_mul] using
    mul_le_mul hge1 hfrac (sub_div_pos_of_lt (by omega) hlk).le (by linarith)

/-- Strict monotonicity of binomial ratios `i ↦ choose k i / choose l i` on `{0, ..., l}`
for `l < k`. -/
theorem choose_div_choose_strictMono {k l i j : ℕ} (hlk : l < k) (hij : i < j) (hjl : j ≤ l) :
    (Nat.choose k i : ℝ) / (Nat.choose l i : ℝ) <
      (Nat.choose k j : ℝ) / (Nat.choose l j : ℝ) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ m ih =>
    have hstep : (Nat.choose k m : ℝ) / (Nat.choose l m : ℝ) <
        (Nat.choose k (m + 1) : ℝ) / (Nat.choose l (m + 1) : ℝ) := by
      have hge := choose_div_choose_sub_ge (Nat.succ_pos m) hjl hlk
      have hpos := sub_div_pos_of_lt (by omega : 1 ≤ l) hlk
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hge; linarith
    exact (Nat.lt_succ_iff_lt_or_eq.mp hij).elim
      (fun hlt ↦ lt_trans (ih hlt (Nat.le_of_succ_le hjl)) hstep) (fun h ↦ h ▸ hstep)

private lemma choose_div_choose_mono {k l i j : ℕ} (hlk : l < k) (hij : i ≤ j) (hjl : j ≤ l) :
    (Nat.choose k i : ℝ) / (Nat.choose l i : ℝ) ≤ (Nat.choose k j : ℝ) / (Nat.choose l j : ℝ) :=
  hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (choose_div_choose_strictMono hlk hlt hjl).le

private lemma exp_div_sinh_sum_nonneg (k : ℕ) {rLo : ℝ} (hrLo : 0 < rLo) :
    0 ≤ ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (Real.exp (-rLo) / Real.sinh rLo) ^ i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (div_nonneg (Real.exp_pos _).le (Real.sinh_pos_iff.mpr hrLo).le) i)

/-- Explicit constant $C(k, l, r_{\mathrm{lo}})$ appearing in the Alexandrov–Fenchel deficit
reduction inequality $D_{1,0} \le C(k, l, r_{\mathrm{lo}}) D_{k,l}$. -/
@[expose]
noncomputable def afDeficitReductionConst (k l : ℕ) (rLo : ℝ) : ℝ :=
  if l = 0 then (k : ℝ)⁻¹
  else 1 + ((l : ℝ) / ((k : ℝ) - (l : ℝ))) *
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (Real.exp (-rLo) / Real.sinh rLo) ^ i

theorem afDeficitReductionConst_def (k l : ℕ) (rLo : ℝ) :
    afDeficitReductionConst k l rLo =
      if l = 0 then (k : ℝ)⁻¹
      else 1 + ((l : ℝ) / ((k : ℝ) - (l : ℝ))) *
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Real.exp (-rLo) / Real.sinh rLo) ^ i := rfl

@[simp, grind =] theorem afDeficitReductionConst_zero (k : ℕ) (rLo : ℝ) :
    afDeficitReductionConst k 0 rLo = (k : ℝ)⁻¹ := by simp [afDeficitReductionConst_def]

/-- Positivity of `afDeficitReductionConst k l rLo` for `l < k` and `0 < rLo`. -/
theorem afDeficitReductionConst_pos {k l : ℕ} (hlk : l < k) {rLo : ℝ} (hrLo : 0 < rLo) :
    0 < afDeficitReductionConst k l rLo := by
  rw [afDeficitReductionConst_def]
  split_ifs with hl0
  · exact inv_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  · have hpos := sub_div_pos_of_lt (Nat.pos_of_ne_zero hl0) hlk
    have hcoef : 0 < (l : ℝ) / ((k : ℝ) - (l : ℝ)) := by rw [← inv_div]; exact inv_pos.mpr hpos
    have := mul_nonneg hcoef.le (exp_div_sinh_sum_nonneg k hrLo)
    linarith

private lemma modRadius_zero_eq_radius_zero {ω : ℝ} (hω : 0 < ω) {n k : ℕ}
    {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i)) :
    rtilde 0 = r 0 := by
  have heq : hypBallModQuermass ω n 0 (rtilde 0) = hypBallModQuermass ω n 0 (r 0) := by
    rw [← (hWt 0 (Nat.zero_le k)).2, modifiedQuermass_zero, (hW 0 (Nat.zero_le k)).2,
      hypBallModQuermass_order_zero]
  exact (strictMonoOn_hypBallModQuermass hω n 0).injOn
    (hWt 0 (Nat.zero_le k)).1 (hW 0 (Nat.zero_le k)).1 heq

private lemma deficit_eq_sum_modQuermass_sub {ω : ℝ} {n k : ℕ} (hkn : k ≤ n)
    {W rtilde : ℕ → ℝ}
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (s : ℝ) :
    W k - hypBallQuermass ω n k s =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
        (hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i s) := by
  rw [← unmodifiedTransform_modifiedQuermass W k, ← unmodifiedTransform_hypBallModQuermass ω hkn s,
    unmodifiedTransform_def, unmodifiedTransform_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(hWt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2]; ring

private lemma sum_mul_neg (S : Finset ℕ) (c d : ℕ → ℝ) :
    ∑ i ∈ S, c i * d i = -(∑ i ∈ S, c i * (-d i)) := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma radius_mem_Icc_modRadii {ω : ℝ} (hω : 0 < ω) {n k l : ℕ} (hlk : l ≤ k)
    (hkn : k ≤ n) {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j) :
    rtilde 0 ≤ r l ∧ r l ≤ rtilde l := by
  let d : ℕ → ℝ := fun i ↦ hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i (r l)
  have hsum : ∑ i ∈ Finset.range (l + 1), (Nat.choose l i : ℝ) * d i = 0 := by
    rw [← deficit_eq_sum_modQuermass_sub (hlk.trans hkn) (fun i hi ↦ hWt i (hi.trans hlk)) (r l),
      (hW l hlk).2, sub_self]
  have hne : (Finset.range (l + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos l)⟩
  constructor
  · by_contra hlt; push Not at hlt
    have hpos : 0 < ∑ i ∈ Finset.range (l + 1), (Nat.choose l i : ℝ) * d i :=
      Finset.sum_pos (fun i hi ↦ by
        have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_pos (by exact_mod_cast Nat.choose_pos hil) (sub_pos.mpr
          (strictMonoOn_hypBallModQuermass hω n i (hW l hlk).1 (hWt i (hil.trans hlk)).1
            (lt_of_lt_of_le hlt (hrt_mono 0 i (Nat.zero_le i) (hil.trans hlk)))))) hne
    linarith
  · by_contra hlt; push Not at hlt
    have hpos : 0 < ∑ i ∈ Finset.range (l + 1), (Nat.choose l i : ℝ) * (-d i) :=
      Finset.sum_pos (fun i hi ↦ by
        have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub := sub_pos.mpr (strictMonoOn_hypBallModQuermass hω n i
          (hWt i (hil.trans hlk)).1 (hW l hlk).1 (lt_of_le_of_lt (hrt_mono i l hil hlk) hlt))
        exact mul_pos (by exact_mod_cast Nat.choose_pos hil) (by dsimp only [d]; linarith)) hne
    rw [sum_mul_neg] at hsum; linarith

private lemma exists_crossing_index {l : ℕ} (hl : 1 ≤ l) {rtilde : ℕ → ℝ} {s : ℝ}
    (h0 : rtilde 0 ≤ s) (hl_ge : s ≤ rtilde l) :
    ∃ a, 1 ≤ a ∧ a ≤ l ∧ rtilde (a - 1) ≤ s ∧ s ≤ rtilde a := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 l).filter (fun i ↦ s ≤ rtilde i)
  have hne : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, le_rfl⟩, hl_ge⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hIcc := Finset.mem_Icc.mp hmin.1
  refine ⟨S.min' hne, hIcc.1, hIcc.2, ?_, hmin.2⟩
  by_cases h1 : S.min' hne = 1
  · simpa [h1] using h0
  · refine (lt_of_not_ge fun hle ↦ ?_).le
    have := Finset.min'_le S (S.min' hne - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
    omega

private lemma choose_mul_modQuermass_sub_nonneg {ω : ℝ} (hω : 0 < ω) {n k : ℕ}
    {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j) :
    ∀ i ∈ Finset.range (k + 1), 0 ≤ (Nat.choose k i : ℝ) *
      (hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i (r 0)) := fun i hi ↦
  mul_nonneg (Nat.cast_nonneg _) (hypBallModQuermass_sub_nonneg hω n i (hW 0 (Nat.zero_le k)).1
    (modRadius_zero_eq_radius_zero hω hW hWt ▸
      hrt_mono 0 i (Nat.zero_le i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))

/-- Core lower bound on the Alexandrov–Fenchel deficit for `1 ≤ l < k`:
`((k - l) / l) * (f̃_0(r l) - f̃_0(r 0)) ≤ W k - f_k(r l)`. -/
theorem hypBallModQuermass_zero_sub_le_deficit {ω : ℝ} (hω : 0 < ω) {n k l : ℕ}
    (hl1 : 1 ≤ l) (hlk : l < k) (hkn : k ≤ n) {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j) :
    ((k : ℝ) - (l : ℝ)) / (l : ℝ) *
        (hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0)) ≤
      W k - hypBallQuermass ω n k (r l) := by
  have hrt0 := modRadius_zero_eq_radius_zero hω hW hWt
  have ⟨h0_le, hle_l⟩ := radius_mem_Icc_modRadii hω hlk.le hkn hW hWt hrt_mono
  obtain ⟨a, ha1, hal, ha_lo, ha_hi⟩ := exists_crossing_index hl1 h0_le hle_l
  let d : ℕ → ℝ := fun i ↦ hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i (r l)
  let A : Finset ℕ := Finset.range a
  let B : Finset ℕ := Finset.range (l + 1) \ A
  have hlow_nn : ∀ i < a, 0 ≤ -d i := fun i hi ↦ by
    have := hypBallModQuermass_sub_nonneg hω n i (hWt i (by omega)).1
      ((hrt_mono i (a - 1) (by omega) (by omega)).trans ha_lo)
    dsimp only [d]; linarith
  have hhigh_nn : ∀ i, a ≤ i → i ≤ k → 0 ≤ d i := fun i hai hik ↦
    hypBallModQuermass_sub_nonneg hω n i (hW l hlk.le).1 (ha_hi.trans (hrt_mono a i hai hik))
  have hD_ge_trunc : ∑ i ∈ Finset.range (l + 1), (Nat.choose k i : ℝ) * d i ≤
      W k - hypBallQuermass ω n k (r l) := by
    rw [deficit_eq_sum_modQuermass_sub hkn hWt (r l),
      ← Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_succ hlk.le))]
    have htail : 0 ≤ ∑ i ∈ Finset.range (k + 1) \ Finset.range (l + 1),
        (Nat.choose k i : ℝ) * d i := Finset.sum_nonneg fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range] at hi
      exact mul_nonneg (Nat.cast_nonneg _) (hhigh_nn i (by omega) (by omega))
    dsimp only [d] at htail ⊢; linarith
  have ha_sub : A ⊆ Finset.range (l + 1) := Finset.range_mono (by omega)
  have hbal : ∑ i ∈ B, (Nat.choose l i : ℝ) * d i = ∑ i ∈ A, (Nat.choose l i : ℝ) * (-d i) := by
    have h0 := deficit_eq_sum_modQuermass_sub (hlk.le.trans hkn)
      (fun i hi ↦ hWt i (hi.trans hlk.le)) (r l)
    rw [(hW l hlk.le).2, sub_self, ← Finset.sum_sdiff ha_sub] at h0
    have hneg := sum_mul_neg A (fun i ↦ (Nat.choose l i : ℝ)) d
    dsimp only [d, A, B] at hneg ⊢; linarith
  set Ra : ℝ := (Nat.choose k a : ℝ) / (Nat.choose l a : ℝ)
  set Ra1 : ℝ := (Nat.choose k (a - 1) : ℝ) / (Nat.choose l (a - 1) : ℝ)
  have hupper_ge : Ra * ∑ i ∈ B, (Nat.choose l i : ℝ) * d i ≤
      ∑ i ∈ B, (Nat.choose k i : ℝ) * d i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [B, A, Finset.mem_sdiff, Finset.mem_range] at hi
    have hcli : (0 : ℝ) < (Nat.choose l i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hcli).mp (choose_div_choose_mono hlk (by omega) (by omega)))
      (hhigh_nn i (by omega) (by omega))
  have hlower_le : ∑ i ∈ A, (Nat.choose k i : ℝ) * (-d i) ≤
      Ra1 * ∑ i ∈ A, (Nat.choose l i : ℝ) * (-d i) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hia : i < a := Finset.mem_range.mp hi
    have hcli : (0 : ℝ) < (Nat.choose l i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hcli).mp (choose_div_choose_mono hlk (by omega) (by omega))) (hlow_nn i hia)
  have htrunc_split : ∑ i ∈ Finset.range (l + 1), (Nat.choose k i : ℝ) * d i =
      ∑ i ∈ B, (Nat.choose k i : ℝ) * d i - ∑ i ∈ A, (Nat.choose k i : ℝ) * (-d i) := by
    rw [← Finset.sum_sdiff ha_sub, sum_mul_neg A]; ring
  have hsum_ge_zero : hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0) ≤
      ∑ i ∈ A, (Nat.choose l i : ℝ) * (-d i) := by
    rw [show hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0) =
        (Nat.choose l 0 : ℝ) * (-d 0) by simp [d, hrt0]]
    exact Finset.single_le_sum (f := fun i ↦ (Nat.choose l i : ℝ) * (-d i))
      (fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) (hlow_nn i (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (by omega : 0 < a))
  have hstep_ge := choose_div_choose_sub_ge ha1 hal hlk
  calc
    ((k : ℝ) - (l : ℝ)) / (l : ℝ) *
        (hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0))
        ≤ (Ra - Ra1) * ∑ i ∈ A, (Nat.choose l i : ℝ) * (-d i) :=
      mul_le_mul hstep_ge hsum_ge_zero
        (by simpa [d, hrt0, neg_sub] using hlow_nn 0 (by omega))
        ((sub_div_pos_of_lt hl1 hlk).le.trans hstep_ge)
    _ = Ra * ∑ i ∈ B, (Nat.choose l i : ℝ) * d i - Ra1 * ∑ i ∈ A, (Nat.choose l i : ℝ) * (-d i) :=
      by rw [hbal]; ring
    _ ≤ ∑ i ∈ Finset.range (l + 1), (Nat.choose k i : ℝ) * d i := by rw [htrunc_split]; linarith
    _ ≤ W k - hypBallQuermass ω n k (r l) := hD_ge_trunc

/-- Monotonicity of the modified radii `rtilde` implies the classical Alexandrov–Fenchel
inequality `hypBallQuermass ω n k (r l) ≤ W k` and `r l ≤ r k` for all `l ≤ k ≤ n`. -/
theorem af_inequality_of_modRadii_mono {ω : ℝ} (hω : 0 < ω) {n k l : ℕ}
    (hlk : l ≤ k) (hkn : k ≤ n) {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j) :
    hypBallQuermass ω n k (r l) ≤ W k ∧ r l ≤ r k := by
  have hD : 0 ≤ W k - hypBallQuermass ω n k (r l) := by
    rcases hlk.eq_or_lt with rfl | hlt
    · rw [(hW l le_rfl).2, sub_self]
    · by_cases hl0 : l = 0
      · subst hl0
        rw [deficit_eq_sum_modQuermass_sub hkn hWt (r 0)]
        exact Finset.sum_nonneg (choose_mul_modQuermass_sub_nonneg hω hW hWt hrt_mono)
      · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
        have hdiff := hypBallModQuermass_sub_nonneg hω n 0 (hW 0 (Nat.zero_le k)).1
          (modRadius_zero_eq_radius_zero hω hW hWt ▸
            (radius_mem_Icc_modRadii hω hlk hkn hW hWt hrt_mono).1)
        exact (mul_nonneg (sub_div_pos_of_lt hl1 hlt).le hdiff).trans
          (hypBallModQuermass_zero_sub_le_deficit hω hl1 hlt hkn hW hWt hrt_mono)
  have hle : hypBallQuermass ω n k (r l) ≤ W k := sub_nonneg.mp hD
  exact ⟨hle, ((strictMonoOn_hypBallQuermass hω n k).le_iff_le
    (hW l hlk).1 (hW k le_rfl).1).mp ((hW k le_rfl).2 ▸ hle)⟩

/-- Master Alexandrov–Fenchel deficit reduction theorem: for `l < k ≤ n`, `ω > 0`, and
`0 < rLo ≤ r 0`, monotonicity of the modified radii `rtilde` implies
`W 1 - f_1(r 0) ≤ afDeficitReductionConst k l rLo * (W k - f_k(r l))`. -/
theorem af_deficit_isoperimetric_reduction {ω : ℝ} (hω : 0 < ω) {n k l : ℕ}
    (hlk : l < k) (hkn : k ≤ n) {rLo : ℝ} (hrLo_pos : 0 < rLo)
    {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrLo : rLo ≤ r 0)
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j) :
    W 1 - hypBallQuermass ω n 1 (r 0) ≤
      afDeficitReductionConst k l rLo * (W k - hypBallQuermass ω n k (r l)) := by
  have hk1 : 1 ≤ k := by omega
  have hrt0 := modRadius_zero_eq_radius_zero hω hW hWt
  let d₀ : ℕ → ℝ := fun i ↦ hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i (r 0)
  have hD10_eq : W 1 - hypBallQuermass ω n 1 (r 0) = d₀ 1 := by
    rw [deficit_eq_sum_modQuermass_sub (hk1.trans hkn) (fun i hi ↦ hWt i (hi.trans hk1)) (r 0)]
    simp [Finset.sum_range_succ, d₀, hrt0]
  have hsum_ge_k : (k : ℝ) * (W 1 - hypBallQuermass ω n 1 (r 0)) ≤
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * d₀ i := by
    simpa [Nat.choose_one_right, hD10_eq] using Finset.single_le_sum
      (choose_mul_modQuermass_sub_nonneg hω hW hWt hrt_mono)
      (Finset.mem_range.mpr (by omega : 1 < k + 1))
  by_cases hl0 : l = 0
  · subst hl0
    rw [afDeficitReductionConst_zero, inv_mul_eq_div,
      le_div_iff₀' (by exact_mod_cast hk1 : (0 : ℝ) < (k : ℝ)),
      deficit_eq_sum_modQuermass_sub hkn hWt (r 0)]
    exact hsum_ge_k
  · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
    have hD10_le_k : W 1 - hypBallQuermass ω n 1 (r 0) ≤
        (k : ℝ) * (W 1 - hypBallQuermass ω n 1 (r 0)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))
        (hD10_eq ▸ hypBallModQuermass_sub_nonneg hω n 1 (hW 0 (Nat.zero_le k)).1
          (hrt0 ▸ hrt_mono 0 1 (Nat.zero_le 1) hk1))
    have hsplit : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * d₀ i =
        (W k - hypBallQuermass ω n k (r l)) + ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
          (hypBallModQuermass ω n i (r l) - hypBallModQuermass ω n i (r 0)) := by
      rw [deficit_eq_sum_modQuermass_sub hkn hWt (r l), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d₀]; ring
    have hr0_le_rl : r 0 ≤ r l := hrt0 ▸ (radius_mem_Icc_modRadii hω hlk.le hkn hW hWt hrt_mono).1
    have hinc : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
          (hypBallModQuermass ω n i (r l) - hypBallModQuermass ω n i (r 0)) ≤
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (Real.exp (-rLo) / Real.sinh rLo) ^ i) *
          (hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hypBallModQuermass_sub_le hω
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hkn) hrLo_pos hrLo hr0_le_rl)
        (Nat.cast_nonneg _)
    have hpos_coef := sub_div_pos_of_lt hl1 hlk
    have hdiff0_le : hypBallModQuermass ω n 0 (r l) - hypBallModQuermass ω n 0 (r 0) ≤
        ((l : ℝ) / ((k : ℝ) - (l : ℝ))) * (W k - hypBallQuermass ω n k (r l)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (hypBallModQuermass_zero_sub_le_deficit hω hl1 hlk hkn hW hWt hrt_mono)
        (inv_pos.mpr hpos_coef).le
      rwa [inv_mul_cancel_left₀ hpos_coef.ne', inv_div] at h1
    rw [afDeficitReductionConst_def, ite_eq_right hl0]
    have hbound :=
      hinc.trans (mul_le_mul_of_nonneg_left hdiff0_le (exp_div_sinh_sum_nonneg k hrLo_pos))
    linarith

/-- Zero-deficit rigidity corollary: if the Alexandrov–Fenchel deficit `W k - f_k(r l)` vanishes
for `l < k ≤ n`, then `W 1 = f_1(r 0)`, `r l = r 0`, and every radius `r i` and modified radius
`rtilde i` for `i ≤ k` equals `r 0`. -/
theorem af_deficit_eq_zero_imp {ω : ℝ} (hω : 0 < ω) {n k l : ℕ}
    (hlk : l < k) (hkn : k ≤ n) {W r rtilde : ℕ → ℝ}
    (hW : ∀ i ≤ k, 0 ≤ r i ∧ W i = hypBallQuermass ω n i (r i))
    (hWt : ∀ i ≤ k, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k → rtilde i ≤ rtilde j)
    (hzero : W k = hypBallQuermass ω n k (r l)) :
    W 1 = hypBallQuermass ω n 1 (r 0) ∧ r l = r 0 ∧
      ∀ i ≤ k, r i = r 0 ∧ rtilde i = r 0 := by
  have hrt0 := modRadius_zero_eq_radius_zero hω hW hWt
  have hrl_eq : r l = r 0 := by
    by_cases hl0 : l = 0
    · simp [hl0]
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hcore := hypBallModQuermass_zero_sub_le_deficit hω hl1 hlk hkn hW hWt hrt_mono
      rw [hzero, sub_self] at hcore
      have hdiff_le := nonpos_of_mul_nonpos_right hcore (sub_div_pos_of_lt hl1 hlk)
      have hdiff_ge := hypBallModQuermass_sub_nonneg hω n 0 (hW 0 (Nat.zero_le k)).1
        (hrt0 ▸ (radius_mem_Icc_modRadii hω hlk.le hkn hW hWt hrt_mono).1)
      exact (strictMonoOn_hypBallModQuermass hω n 0).injOn
        (hW l hlk.le).1 (hW 0 (Nat.zero_le k)).1 (by linarith)
  have hsum0 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
      (hypBallModQuermass ω n i (rtilde i) - hypBallModQuermass ω n i (r 0)) = 0 := by
    rw [← deficit_eq_sum_modQuermass_sub hkn hWt (r 0), ← hrl_eq, hzero, sub_self]
  have hrt_all : ∀ i ≤ k, rtilde i = r 0 := fun i hik ↦ by
    have hzero_i := (Finset.sum_eq_zero_iff_of_nonneg
      (choose_mul_modQuermass_sub_nonneg hω hW hWt hrt_mono)).mp hsum0 i
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    have hc : (0 : ℝ) < (Nat.choose k i : ℝ) := by exact_mod_cast Nat.choose_pos hik
    exact (strictMonoOn_hypBallModQuermass hω n i).injOn (hWt i hik).1 (hW 0 (Nat.zero_le k)).1
      (sub_eq_zero.mp ((mul_eq_zero.mp hzero_i).resolve_left hc.ne'))
  have hr_all : ∀ i ≤ k, r i = r 0 := fun i hik ↦ by
    have hsub := deficit_eq_sum_modQuermass_sub (hik.trans hkn)
      (fun j hj ↦ hWt j (hj.trans hik)) (r 0)
    have hsum_i : ∑ j ∈ Finset.range (i + 1), (Nat.choose i j : ℝ) *
        (hypBallModQuermass ω n j (rtilde j) - hypBallModQuermass ω n j (r 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hrt_all j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hik), sub_self, mul_zero]
    exact (strictMonoOn_hypBallQuermass hω n i).injOn (hW i hik).1 (hW 0 (Nat.zero_le k)).1
      (by rw [← (hW i hik).2]; linarith)
  exact ⟨by rw [(hW 1 (by omega)).2, hr_all 1 (by omega)], hrl_eq,
    fun i hik ↦ ⟨hr_all i hik, hrt_all i hik⟩⟩

/-- Modified Alexandrov–Fenchel equality chain lemma: if modified radii are monotone on
`{0, ..., k + 1}` and `Wtilde (k + 1) = hypBallModQuermass ω n (k + 1) (rtilde l)` for some
`l ≤ k`, then `Wtilde (k + 1) = hypBallModQuermass ω n (k + 1) (rtilde k)` and all intermediate
modified radii coincide. -/
theorem modQuermass_eq_adjacent_of_eq {ω : ℝ} (hω : 0 < ω) {n l k : ℕ} (hlk : l ≤ k)
    {Wtilde rtilde : ℕ → ℝ}
    (hWt : ∀ i ≤ k + 1, 0 ≤ rtilde i ∧ Wtilde i = hypBallModQuermass ω n i (rtilde i))
    (hrt_mono : ∀ i j, i ≤ j → j ≤ k + 1 → rtilde i ≤ rtilde j)
    (heq : Wtilde (k + 1) = hypBallModQuermass ω n (k + 1) (rtilde l)) :
    Wtilde (k + 1) = hypBallModQuermass ω n (k + 1) (rtilde k) ∧
      ∀ i, l ≤ i → i ≤ k + 1 → rtilde i = rtilde l := by
  have hk1_eq : rtilde (k + 1) = rtilde l :=
    (strictMonoOn_hypBallModQuermass hω n (k + 1)).injOn
      (hWt (k + 1) le_rfl).1 (hWt l (by omega)).1 (by rw [← (hWt (k + 1) le_rfl).2, heq])
  have hall : ∀ i, l ≤ i → i ≤ k + 1 → rtilde i = rtilde l := fun i hli hik1 ↦
    le_antisymm (by rw [← hk1_eq]; exact hrt_mono i (k + 1) hik1 le_rfl) (hrt_mono l i hli hik1)
  exact ⟨by rw [heq, hall k hlk (Nat.le_succ k)], hall⟩

/-! ### Non-vacuity and strict-inequality witnesses -/

/-- Concrete zero-deficit witness at `n = 2, k = 2, l = 1, ω = 1, r = 1`: geodesic ball
quermassintegrals satisfy every hypothesis of `af_deficit_isoperimetric_reduction` and
`af_deficit_eq_zero_imp` with both deficits equal to `0`. -/
private theorem af_deficit_zero_witness :
    let W : ℕ → ℝ := fun i ↦ hypBallQuermass 1 2 i 1
    let r : ℕ → ℝ := fun _ ↦ 1
    (∀ i ≤ 2, 0 ≤ r i ∧ W i = hypBallQuermass 1 2 i (r i)) ∧
      (∀ i ≤ 2, 0 ≤ r i ∧ modifiedQuermass W i = hypBallModQuermass 1 2 i (r i)) ∧
      W 2 - hypBallQuermass 1 2 2 (r 1) = 0 ∧
      W 1 - hypBallQuermass 1 2 1 (r 0) = 0 :=
  ⟨fun _ _ ↦ ⟨zero_le_one, rfl⟩, fun _ hi ↦ ⟨zero_le_one, modifiedQuermass_hypBallQuermass 1 hi 1⟩,
    sub_self _, sub_self _⟩

/-- Concrete strict-inequality witness at `n = 2, k = 2, l = 1, ω = 1` with modified radii
`rtilde 0 = 1`, `rtilde 1 = 2`, `rtilde 2 = 3`: both Alexandrov–Fenchel deficits `D_{2,1}` and
`D_{1,0}` are strictly positive and satisfy the master deficit reduction bound. -/
private theorem af_deficit_strict_witness :
    ∃ W r rtilde : ℕ → ℝ,
      rtilde 0 = 1 ∧ rtilde 1 = 2 ∧ rtilde 2 = 3 ∧
      (∀ i ≤ 2, 0 ≤ r i ∧ W i = hypBallQuermass 1 2 i (r i)) ∧
      (∀ i ≤ 2, 0 ≤ rtilde i ∧ modifiedQuermass W i = hypBallModQuermass 1 2 i (rtilde i)) ∧
      (∀ i j, i ≤ j → j ≤ 2 → rtilde i ≤ rtilde j) ∧
      0 < W 2 - hypBallQuermass 1 2 2 (r 1) ∧
      0 < W 1 - hypBallQuermass 1 2 1 (r 0) ∧
      W 1 - hypBallQuermass 1 2 1 (r 0) ≤
        afDeficitReductionConst 2 1 1 * (W 2 - hypBallQuermass 1 2 2 (r 1)) := by
  let rtilde : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
  let Wtilde : ℕ → ℝ := fun i ↦ hypBallModQuermass 1 2 i (rtilde i)
  let W : ℕ → ℝ := unmodifiedTransform Wtilde
  have hrt_pos : ∀ i, 0 < rtilde i := fun i ↦ by dsimp [rtilde]; positivity
  have hex : ∀ i, ∃! x : ℝ, 0 ≤ x ∧ hypBallQuermass 1 2 i x = W i := fun i ↦
    exists_hypBallQuermass_eq one_pos 2 i (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hypBallModQuermass_pos one_pos 2 j (hrt_pos j)).le)
  let r : ℕ → ℝ := fun i ↦ (hex i).choose
  have hr_spec : ∀ i, 0 ≤ r i ∧ W i = hypBallQuermass 1 2 i (r i) := fun i ↦
    ⟨(hex i).choose_spec.1.1, (hex i).choose_spec.1.2.symm⟩
  have hWt : ∀ i ≤ 2, 0 ≤ rtilde i ∧
      modifiedQuermass W i = hypBallModQuermass 1 2 i (rtilde i) :=
    fun i _ ↦ ⟨(hrt_pos i).le, modifiedQuermass_unmodifiedTransform Wtilde i⟩
  have hrt_mono : ∀ i j, i ≤ j → j ≤ 2 → rtilde i ≤ rtilde j := fun i j hij _ ↦ by
    dsimp [rtilde]; exact_mod_cast Nat.add_le_add_right hij 1
  have hr0_eq : r 0 = 1 := by
    have := modRadius_zero_eq_radius_zero one_pos (fun i _ ↦ hr_spec i) hWt
    have h0 : rtilde 0 = 1 := by norm_num [rtilde]
    linarith
  have hD10_pos : 0 < W 1 - hypBallQuermass 1 2 1 (r 0) := by
    have h1 := deficit_eq_sum_modQuermass_sub (n := 2) (k := 1) (by omega)
      (fun i hi ↦ hWt i (by omega)) (r 0)
    rw [hr0_eq] at h1 ⊢
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, rtilde, Nat.cast_zero,
      sub_self] at h1
    rw [h1, show (1 : ℝ) + 1 = 2 by norm_num]
    exact sub_pos.mpr
      (strictMonoOn_hypBallModQuermass one_pos 2 1 zero_le_one (by norm_num) (by norm_num))
  have hr1_gt : 1 < r 1 := by
    have hf1 : hypBallQuermass 1 2 1 1 < hypBallQuermass 1 2 1 (r 1) := by
      rw [← (hr_spec 1).2]; rw [hr0_eq] at hD10_pos; linarith
    exact ((strictMonoOn_hypBallQuermass one_pos 2 1).lt_iff_lt zero_le_one (hr_spec 1).1).mp hf1
  have hD21_pos : 0 < W 2 - hypBallQuermass 1 2 2 (r 1) := by
    have hcore := hypBallModQuermass_zero_sub_le_deficit one_pos (n := 2) (k := 2) (l := 1)
      le_rfl (by omega) le_rfl (fun i _ ↦ hr_spec i) hWt hrt_mono
    have hdiff0 : 0 < hypBallModQuermass 1 2 0 (r 1) - hypBallModQuermass 1 2 0 (r 0) := by
      rw [hr0_eq]
      exact sub_pos.mpr
        (strictMonoOn_hypBallModQuermass one_pos 2 0 zero_le_one (hr_spec 1).1 hr1_gt)
    rw [show (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = 1 by norm_num, one_mul] at hcore
    exact lt_of_lt_of_le hdiff0 hcore
  exact ⟨W, r, rtilde, by norm_num [rtilde], by norm_num [rtilde], by norm_num [rtilde],
    fun i _ ↦ hr_spec i, hWt, hrt_mono, hD21_pos, hD10_pos,
    af_deficit_isoperimetric_reduction one_pos (n := 2) (k := 2) (l := 1) (by omega) le_rfl one_pos
      (fun i _ ↦ hr_spec i) hWt (by linarith [hr0_eq]) hrt_mono⟩

end PaperLib.Geometry.Hyperbolic

end
