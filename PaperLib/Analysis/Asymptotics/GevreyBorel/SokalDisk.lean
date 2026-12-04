module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation

/-!
# Sokal Horodisks, Borel Sausages, and Gevrey-1 Remainder Calculus

This module develops Sokal horodisks (`sokalDisk`), open Borel sausages (`borelSausage`), and
Gevrey-$1$ Taylor remainder bounds (`HasSokalRemainderBound`) on Sokal disks under standard Lean
axioms, including Euclidean disk equivalence, convexity, strip embeddings, coefficient extraction,
equivalence between order-$q$ and order-$(q + 1)$ truncations at fixed $(R, K)$, and explicit
promotion from eventual order $q \ge q_0$ to initial order $0$.

## Main declarations

- `Asymptotics.sokalDisk`, `Asymptotics.sokalDisk_def`, `Asymptotics.mem_sokalDisk_iff`,
  `Asymptotics.isOpen_sokalDisk`, `Asymptotics.isPreconnected_sokalDisk`,
  `Asymptotics.sokalDisk_mono`, `Asymptotics.sokalDisk_eq_ball`,
  `Asymptotics.norm_lt_of_mem_sokalDisk`, `Asymptotics.re_pos_of_mem_sokalDisk`,
  `Asymptotics.ofReal_mem_sokalDisk`: Sokal disk definition and geometric API.
- `Asymptotics.borelSausage`, `Asymptotics.borelSausage_def`, `Asymptotics.mem_borelSausage_iff`,
  `Asymptotics.mem_borelSausage_iff_norm_sub_max`, `Asymptotics.borelSausage_mono`,
  `Asymptotics.isOpen_borelSausage`, `Asymptotics.convex_borelSausage`,
  `Asymptotics.isPreconnected_borelSausage`, `Asymptotics.ball_subset_borelSausage`,
  `Asymptotics.ofReal_mem_borelSausage`, `Asymptotics.halfStrip_subset_borelSausage`,
  `Asymptotics.borelStrip_subset_borelSausage`: open Borel sausage definition and geometry.
- `Asymptotics.HasSokalRemainderBound`, `Asymptotics.hasSokalRemainderBound_def`,
  `Asymptotics.hasSokalRemainderBound_iff`,
  `Asymptotics.coeff_bound_of_hasSokalRemainderBound`,
  `Asymptotics.norm_sub_sum_range_succ_le_of_hasSokalRemainderBound`,
  `Asymptotics.hasSokalRemainderBound_of_succ_sum`, `Asymptotics.sokalZeroConst`,
  `Asymptotics.sokalZeroConst_def`, `Asymptotics.sokalZeroConst_pos`,
  `Asymptotics.hasSokalRemainderBound_zero_of_ge_explicit`,
  `Asymptotics.hasSokalRemainderBound_zero_of_ge`: Gevrey-$1$ remainder bounds, truncation
  equivalence, and order-zero promotion.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### 1. Sokal Disk and Borel Sausage Geometry -/

/-- The Sokal disk $\mathcal{D}_R = \{z \in \mathbb{C} \mid z \ne 0 \text{ and }
R^{-1} < \mathrm{Re}(z^{-1})\}$, defined directly as `laplaceHalfPlane R⁻¹`. -/
noncomputable def sokalDisk (R : ℝ) : Set ℂ := laplaceHalfPlane R⁻¹

/-- Definitional unfolding of `sokalDisk`. -/
lemma sokalDisk_def : sokalDisk = fun R : ℝ ↦ laplaceHalfPlane R⁻¹ := by rfl

/-- Membership characterization for `sokalDisk R`. -/
@[simp, grind =] lemma mem_sokalDisk_iff {R : ℝ} {z : ℂ} :
    z ∈ sokalDisk R ↔ z ≠ 0 ∧ R⁻¹ < (z⁻¹).re := by simp [sokalDisk_def]

/-- `sokalDisk R` is an open subset of $\mathbb{C}$. -/
theorem isOpen_sokalDisk (R : ℝ) : IsOpen (sokalDisk R) :=
  sokalDisk_def ▸ isOpen_laplaceHalfPlane R⁻¹

/-- `sokalDisk R` is preconnected in $\mathbb{C}$. -/
theorem isPreconnected_sokalDisk (R : ℝ) : IsPreconnected (sokalDisk R) :=
  sokalDisk_def ▸ isPreconnected_laplaceHalfPlane R⁻¹

/-- Monotonicity of `sokalDisk R` for $0 < R_1 \le R_2$. -/
theorem sokalDisk_mono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (h : R₁ ≤ R₂) :
    sokalDisk R₁ ⊆ sokalDisk R₂ := sokalDisk_def ▸ laplaceHalfPlane_mono (inv_anti₀ hR₁ h)

/-- For $R > 0$, `sokalDisk R` coincides with the open Euclidean disk $B(R / 2, R / 2)$. -/
theorem sokalDisk_eq_ball {R : ℝ} (hR : 0 < R) :
    sokalDisk R = Metric.ball ((R / 2 : ℝ) : ℂ) (R / 2) := by
  ext z; rw [mem_sokalDisk_iff, Metric.mem_ball, Complex.dist_eq]
  have hsq : ‖z - ((R / 2 : ℝ) : ℂ)‖ < R / 2 ↔
      ‖z - ((R / 2 : ℝ) : ℂ)‖ ^ 2 < (R / 2) ^ 2 :=
    ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ by nlinarith [norm_nonneg (z - ((R / 2 : ℝ) : ℂ)), half_pos hR]⟩
  rw [hsq, Complex.sq_norm, show Complex.normSq (z - ((R / 2 : ℝ) : ℂ)) =
    Complex.normSq z - R * z.re + (R / 2) ^ 2 by simp [Complex.normSq_apply]; ring]
  exact ⟨fun ⟨hz0, hre⟩ ↦ by
      rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hz0), inv_mul_lt_iff₀' hR] at hre
      linarith,
    fun hlt ↦ let hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at hlt
      ⟨hz0, by rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hz0),
        inv_mul_lt_iff₀' hR]; linarith⟩⟩

/-- Every point $z \in \mathrm{sokalDisk}\, R$ ($R > 0$) satisfies $\|z\| < R$. -/
theorem norm_lt_of_mem_sokalDisk {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ sokalDisk R) :
    ‖z‖ < R := by
  rw [sokalDisk_eq_ball hR, Metric.mem_ball, Complex.dist_eq] at hz
  have := norm_add_le (z - ((R / 2 : ℝ) : ℂ)) ((R / 2 : ℝ) : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le] at this
  linarith

/-- Every point $z \in \mathrm{sokalDisk}\, R$ ($R > 0$) has strictly positive real part. -/
theorem re_pos_of_mem_sokalDisk {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ sokalDisk R) :
    0 < z.re := by
  rw [mem_sokalDisk_iff] at hz; have hp : 0 < (z⁻¹).re := (inv_pos.mpr hR).trans hz.2
  rw [Complex.inv_re] at hp; exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hz.1)).mp hp

/-- Every real $x \in (0, R)$ belongs to `sokalDisk R`. -/
theorem ofReal_mem_sokalDisk {R x : ℝ} (hx0 : 0 < x) (hxR : x < R) : (x : ℂ) ∈ sokalDisk R := by
  rw [sokalDisk_eq_ball (hx0.trans hxR), Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- The open Borel sausage $S_\rho = \{t \in \mathbb{C} \mid \exists x \ge 0,\;
\|t - x\| < \rho\}$ of radius $\rho$ around $[0, \infty)$. -/
def borelSausage (ρ : ℝ) : Set ℂ := {t : ℂ | ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < ρ}

/-- Definitional unfolding of `borelSausage`. -/
lemma borelSausage_def :
    borelSausage = fun ρ : ℝ ↦ {t : ℂ | ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < ρ} := by rfl

/-- Membership characterization for `borelSausage ρ`. -/
@[simp, grind =] lemma mem_borelSausage_iff {ρ : ℝ} {t : ℂ} :
    t ∈ borelSausage ρ ↔ ∃ x : ℝ, 0 ≤ x ∧ ‖t - (x : ℂ)‖ < ρ := by rfl

private lemma norm_sub_max_re_zero_le (t : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖t - ((max t.re 0 : ℝ) : ℂ)‖ ≤ ‖t - (x : ℂ)‖ := by
  have hsq : ‖t - ((max t.re 0 : ℝ) : ℂ)‖ ^ 2 ≤ ‖t - (x : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]; simp only [Complex.normSq_apply, Complex.sub_re,
      Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases le_total 0 t.re with hre | hre
    · rw [max_eq_left hre]; nlinarith [sq_nonneg (t.re - x)]
    · rw [max_eq_right hre]; nlinarith
  nlinarith [norm_nonneg (t - ((max t.re 0 : ℝ) : ℂ)), norm_nonneg (t - (x : ℂ))]

/-- Closest-point characterization of `borelSausage ρ` via $x = \max(\mathrm{Re}\, t, 0)$. -/
theorem mem_borelSausage_iff_norm_sub_max {ρ : ℝ} {t : ℂ} :
    t ∈ borelSausage ρ ↔ 0 < ρ ∧ ‖t - ((max t.re 0 : ℝ) : ℂ)‖ < ρ :=
  ⟨fun ⟨_, hx, hlt⟩ ↦ ⟨(norm_nonneg _).trans_lt hlt, (norm_sub_max_re_zero_le t hx).trans_lt hlt⟩,
    fun ⟨_, hlt⟩ ↦ ⟨max t.re 0, le_max_right _ _, hlt⟩⟩

/-- Monotonicity of `borelSausage` in the radius $\rho$. -/
theorem borelSausage_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : borelSausage ρ₁ ⊆ borelSausage ρ₂ :=
  fun _ ⟨x, hx, hlt⟩ ↦ ⟨x, hx, hlt.trans_le h⟩

/-- `borelSausage ρ` is open in $\mathbb{C}$ as $\bigcup_{x \ge 0} B(x, \rho)$. -/
theorem isOpen_borelSausage (ρ : ℝ) : IsOpen (borelSausage ρ) :=
  (show borelSausage ρ = ⋃ x ∈ Ici (0 : ℝ), Metric.ball (x : ℂ) ρ by
    ext t; simp [mem_borelSausage_iff, Metric.mem_ball, Complex.dist_eq]) ▸
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- `borelSausage ρ` is convex over $\mathbb{R}$. -/
theorem convex_borelSausage (ρ : ℝ) : Convex ℝ (borelSausage ρ) := by
  rintro t₁ ⟨x₁, hx₁, h₁⟩ t₂ ⟨x₂, hx₂, h₂⟩ a b ha hb hab
  refine ⟨a * x₁ + b * x₂, add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂), ?_⟩
  rw [show a • t₁ + b • t₂ - ((a * x₁ + b * x₂ : ℝ) : ℂ) =
      a • (t₁ - (x₁ : ℂ)) + b • (t₂ - (x₂ : ℂ)) by push_cast; simp only [Complex.real_smul]; ring]
  rcases ha.eq_or_lt with rfl | hapos
  · rw [zero_add] at hab; subst hab; simpa using h₂
  · exact (norm_add_le _ _).trans_lt (by
      simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← add_mul, hab] using
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hapos)
          (mul_le_mul_of_nonneg_left h₂.le hb))

/-- `borelSausage ρ` is preconnected. -/
theorem isPreconnected_borelSausage (ρ : ℝ) : IsPreconnected (borelSausage ρ) :=
  (convex_borelSausage ρ).isPreconnected

/-- The open disk $B(0, \rho)$ is contained in `borelSausage ρ`. -/
theorem ball_subset_borelSausage (ρ : ℝ) : Metric.ball (0 : ℂ) ρ ⊆ borelSausage ρ :=
  fun _ ht ↦ ⟨0, le_rfl, by simpa [Metric.mem_ball] using ht⟩

/-- Every nonnegative real $x \ge 0$ lies in `borelSausage ρ` when $\rho > 0$. -/
theorem ofReal_mem_borelSausage {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    (x : ℂ) ∈ borelSausage ρ := ⟨x, hx, by simpa using hρ⟩

/-- The right half-strip $\{t \in \mathbb{C} \mid 0 \le \mathrm{Re}\, t \text{ and }
|\mathrm{Im}\, t| < \rho\}$ is contained in `borelSausage ρ`. -/
theorem halfStrip_subset_borelSausage (ρ : ℝ) :
    {t : ℂ | 0 ≤ t.re ∧ |t.im| < ρ} ⊆ borelSausage ρ := fun t ⟨hre, him⟩ ↦ ⟨t.re, hre, by
  simpa [show t - (t.re : ℂ) = (t.im : ℂ) * Complex.I by apply Complex.ext <;> simp] using him⟩

/-- For $0 < \delta$ and $\sqrt{2}\,\delta \le \rho$, `borelStrip δ ⊆ borelSausage ρ`. -/
theorem borelStrip_subset_borelSausage {δ ρ : ℝ} (hδ0 : 0 < δ) (h : Real.sqrt 2 * δ ≤ ρ) :
    borelStrip δ ⊆ borelSausage ρ := by
  intro t ht; rw [mem_borelStrip_iff] at ht
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  rcases le_or_gt 0 t.re with hre | hre
  · exact halfStrip_subset_borelSausage ρ ⟨hre, ht.2.trans (by nlinarith)⟩
  · refine ⟨0, le_rfl, ?_⟩; simp only [Complex.ofReal_zero, sub_zero]
    have : t.re ^ 2 < δ ^ 2 := by nlinarith [ht.1]
    have : t.im ^ 2 < δ ^ 2 := by nlinarith [abs_lt.mp ht.2]
    have : 2 * δ ^ 2 ≤ ρ ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt zero_le_two] using pow_le_pow_left₀ (by positivity) h 2
    have : ‖t‖ ^ 2 < ρ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith
    nlinarith [norm_nonneg t, show 0 < ρ by nlinarith]

/-! ### 2. Sokal Gevrey-1 Remainder Bounds and Equivalence of Truncations -/

/-- Gevrey-$1$ Taylor remainder bound on `sokalDisk R`: for every order $q \ge q_0$ and every
$z \in \mathrm{sokalDisk}\, R$, $\|f(z) - \sum_{k < q} c_k z^k\| \le C K^q \|z\|^q q!$. -/
def HasSokalRemainderBound (R C K : ℝ) (q₀ : ℕ) (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ q ≥ q₀, ∀ z ∈ sokalDisk R,
    ‖f z - ∑ k ∈ Finset.range q, c k * z ^ k‖ ≤ C * K ^ q * ‖z‖ ^ q * (q.factorial : ℝ)

/-- Definitional unfolding of `HasSokalRemainderBound`. -/
lemma hasSokalRemainderBound_def :
    HasSokalRemainderBound = fun R C K q₀ f c ↦ ∀ q ≥ q₀, ∀ z ∈ sokalDisk R,
      ‖f z - ∑ k ∈ Finset.range q, c k * z ^ k‖ ≤
        C * K ^ q * ‖z‖ ^ q * (q.factorial : ℝ) := by rfl

/-- Characterization of `HasSokalRemainderBound`. -/
@[simp, grind =] lemma hasSokalRemainderBound_iff {R C K : ℝ} {q₀ : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ} :
    HasSokalRemainderBound R C K q₀ f c ↔ ∀ q ≥ q₀, ∀ z ∈ sokalDisk R,
      ‖f z - ∑ k ∈ Finset.range q, c k * z ^ k‖ ≤
        C * K ^ q * ‖z‖ ^ q * (q.factorial : ℝ) := by rfl

/-- Extracting the sharp Gevrey-$1$ coefficient bound $\|c_q\| \le C K^q q!$ ($q \ge q_0$)
from `HasSokalRemainderBound` by letting $z = x \to 0^+$ in `sokalDisk R`. -/
theorem coeff_bound_of_hasSokalRemainderBound {R C K : ℝ} {q₀ : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hf : HasSokalRemainderBound R C K q₀ f c)
    {q : ℕ} (hq : q₀ ≤ q) : ‖c q‖ ≤ C * K ^ q * (q.factorial : ℝ) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let A : ℝ := C * K ^ (q + 1) * ((q + 1).factorial : ℝ)
  let x : ℝ := min (R / 2) (ε / (2 * (A + 1)))
  have hx0 : 0 < x := lt_min (half_pos hR) (by positivity)
  have hmem : (x : ℂ) ∈ sokalDisk R :=
    ofReal_mem_sokalDisk hx0 ((min_le_left _ _).trans_lt (half_lt_self hR))
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h1 := hf q hq (x : ℂ) hmem
  have h2 := hf (q + 1) (hq.trans (Nat.le_succ q)) (x : ℂ) hmem
  rw [hnx] at h1 h2
  have hmul : ‖c q‖ * x ^ q ≤ (C * K ^ q * (q.factorial : ℝ) + A * x) * x ^ q := by
    rw [show ‖c q‖ * x ^ q = ‖c q * (x : ℂ) ^ q‖ by rw [norm_mul, norm_pow, hnx],
      show c q * (x : ℂ) ^ q = (f (x : ℂ) - ∑ k ∈ Finset.range q, c k * (x : ℂ) ^ k) -
        (f (x : ℂ) - ∑ k ∈ Finset.range (q + 1), c k * (x : ℂ) ^ k) by
          rw [Finset.sum_range_succ]; ring]
    exact (norm_sub_le _ _).trans
      ((add_le_add h1 h2).trans_eq (by dsimp [A]; rw [pow_succ x q]; ring))
  have hAx : A * x < ε := (mul_le_mul (by linarith) (min_le_right _ _) hx0.le (by positivity)
    ).trans_lt ((by field_simp [show (A + 1 : ℝ) ≠ 0 by positivity] :
      (A + 1) * (ε / (2 * (A + 1))) = ε / 2).trans_lt (half_lt_self hε))
  linarith [le_of_mul_le_mul_right hmul (pow_pos hx0 q)]

/-- Forward comparison from `range q` to `range (q + 1)` remainder bounds on `sokalDisk R` with
the exact same constants $R$ and $K$. -/
theorem norm_sub_sum_range_succ_le_of_hasSokalRemainderBound {R C K : ℝ} {q₀ : ℕ}
    {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K)
    (hf : HasSokalRemainderBound R C K q₀ f c) {q : ℕ} (hq : q₀ ≤ q)
    {z : ℂ} (hz : z ∈ sokalDisk R) :
    ‖f z - ∑ k ∈ Finset.range (q + 1), c k * z ^ k‖ ≤
      2 * C * K ^ q * ‖z‖ ^ q * (q.factorial : ℝ) := by
  have hc := coeff_bound_of_hasSokalRemainderBound hR hC hK hf hq
  rw [Finset.sum_range_succ, ← sub_sub]; exact ((norm_sub_le _ _).trans (add_le_add (hf q hq z hz)
    ((by simp [norm_pow] : ‖c q * z ^ q‖ = ‖c q‖ * ‖z‖ ^ q).trans_le
      (mul_le_mul_of_nonneg_right hc (by positivity))))).trans_eq (by ring)

/-- Converse comparison from `range (q + 1)` remainder bounds to `HasSokalRemainderBound` on
`sokalDisk R`, preserving the exact radius $R$ and Gevrey constant $K$. -/
theorem hasSokalRemainderBound_of_succ_sum {R C K : ℝ} {q₀ : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K)
    (hsucc : ∀ q ≥ q₀, ∀ z ∈ sokalDisk R, ‖f z - ∑ k ∈ Finset.range (q + 1), c k * z ^ k‖ ≤
        C * K ^ q * ‖z‖ ^ q * (q.factorial : ℝ)) :
    HasSokalRemainderBound R (C * (2 / (K * R) + 2)) K (q₀ + 1) f c := by
  intro q hq z hz; obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hp : q₀ ≤ p := by omega
  let z₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ sokalDisk R := ofReal_mem_sokalDisk (half_pos hR) (half_lt_self hR)
  have hnz₀ : ‖z₀‖ = R / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le]
  have h1 := hsucc p hp z₀ hz₀; have h2 := hsucc (p + 1) (hp.trans (Nat.le_succ p)) z₀ hz₀
  rw [hnz₀] at h1 h2
  have hmul : ‖c (p + 1)‖ * (R / 2) ^ (p + 1) ≤ C * K ^ p * (R / 2) ^ p * (p.factorial : ℝ) +
      C * K ^ (p + 1) * (R / 2) ^ (p + 1) * ((p + 1).factorial : ℝ) := by
    rw [show ‖c (p + 1)‖ * (R / 2) ^ (p + 1) = ‖c (p + 1) * z₀ ^ (p + 1)‖ by
        rw [norm_mul, norm_pow, hnz₀],
      show c (p + 1) * z₀ ^ (p + 1) = (f z₀ - ∑ k ∈ Finset.range (p + 1), c k * z₀ ^ k) -
        (f z₀ - ∑ k ∈ Finset.range (p + 2), c k * z₀ ^ k) by
          rw [Finset.sum_range_succ (n := p + 1)]; ring]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hfac : (p.factorial : ℝ) ≤ ((p + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ p)
  have hrhs : C * K ^ p * (R / 2) ^ p * (p.factorial : ℝ) +
      C * K ^ (p + 1) * (R / 2) ^ (p + 1) * ((p + 1).factorial : ℝ) ≤
      (C * (2 / (K * R) + 1) * K ^ (p + 1) * ((p + 1).factorial : ℝ)) * (R / 2) ^ (p + 1) :=
    (le_of_eq (by rfl)).trans ((by gcongr : _ ≤ C * K ^ p * (R / 2) ^ p *
      ((p + 1).factorial : ℝ) + _).trans_eq (by
        rw [pow_succ K p, pow_succ (R / 2) p]; field_simp [hK.ne', hR.ne']))
  have hc_bd := le_of_mul_le_mul_right (hmul.trans hrhs) (pow_pos (half_pos hR) (p + 1))
  rw [show f z - ∑ k ∈ Finset.range (p + 1), c k * z ^ k =
    (f z - ∑ k ∈ Finset.range (p + 2), c k * z ^ k) + c (p + 1) * z ^ (p + 1) by
      rw [Finset.sum_range_succ (n := p + 1)]; ring]
  exact ((norm_add_le _ _).trans (add_le_add (hsucc (p + 1) (hp.trans (Nat.le_succ p)) z hz)
    ((by simp [norm_pow] : ‖c (p + 1) * z ^ (p + 1)‖ = ‖c (p + 1)‖ * ‖z‖ ^ (p + 1)
      ).trans_le (mul_le_mul_of_nonneg_right hc_bd (by positivity))))).trans_eq (by ring)

/-- Explicit positive constant for promoting `HasSokalRemainderBound R C K q₀ f c` and a
finite-prefix bound `∀ k < q₀, ‖c k‖ ≤ B₀` to order zero. -/
noncomputable def sokalZeroConst (R C K B₀ : ℝ) (q₀ : ℕ) : ℝ :=
  C * (max 1 (K * R)) ^ q₀ * (q₀.factorial : ℝ) +
    (q₀ : ℝ) * B₀ * (max 1 R) ^ q₀ * (max 1 K⁻¹) ^ q₀ + 1

/-- Definitional unfolding of `sokalZeroConst`. -/
lemma sokalZeroConst_def :
    sokalZeroConst = fun (R C K B₀ : ℝ) (q₀ : ℕ) ↦
      C * (max 1 (K * R)) ^ q₀ * (q₀.factorial : ℝ) +
        (q₀ : ℝ) * B₀ * (max 1 R) ^ q₀ * (max 1 K⁻¹) ^ q₀ + 1 := by rfl

/-- Positivity of `sokalZeroConst R C K B₀ q₀` whenever $C \ge 0$ and $B_0 \ge 0$. -/
theorem sokalZeroConst_pos {R C K B₀ : ℝ} {q₀ : ℕ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) :
    0 < sokalZeroConst R C K B₀ q₀ := by
  have := zero_le_one.trans (le_max_left 1 (K * R))
  have := zero_le_one.trans (le_max_left 1 R); have := zero_le_one.trans (le_max_left 1 K⁻¹)
  rw [sokalZeroConst_def]; positivity

/-- Explicit-constant promotion of `HasSokalRemainderBound R C K q₀ f c` and a finite-prefix
bound `∀ k < q₀, ‖c k‖ ≤ B₀` to `HasSokalRemainderBound R (sokalZeroConst R C K B₀ q₀) K 0 f c`. -/
theorem hasSokalRemainderBound_zero_of_ge_explicit {R C K B₀ : ℝ} {q₀ : ℕ}
    {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hB₀ : 0 ≤ B₀)
    (hf : HasSokalRemainderBound R C K q₀ f c) (hc : ∀ k < q₀, ‖c k‖ ≤ B₀) :
    HasSokalRemainderBound R (sokalZeroConst R C K B₀ q₀) K 0 f c := by
  intro q _ z hz; have hzR : ‖z‖ < R := norm_lt_of_mem_sokalDisk hR hz
  have h1KR : (1 : ℝ) ≤ max 1 (K * R) := le_max_left _ _
  have h1R : (1 : ℝ) ≤ max 1 R := le_max_left _ _; have h1K : (1 : ℝ) ≤ max 1 K⁻¹ := le_max_left _ _
  by_cases hq : q₀ ≤ q
  · have hc1 : C ≤ C * ((max 1 (K * R)) ^ q₀ * (q₀.factorial : ℝ)) := le_mul_of_one_le_right hC
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1KR) (by exact_mod_cast q₀.factorial_pos))
    have hC_le : C ≤ sokalZeroConst R C K B₀ q₀ := by
      rw [sokalZeroConst_def]; linarith [show (0 : ℝ) ≤
        (q₀ : ℝ) * B₀ * (max 1 R) ^ q₀ * (max 1 K⁻¹) ^ q₀ + 1 by positivity]
    exact (hf q hq z hz).trans (by gcongr)
  · have hq_lt : q < q₀ := Nat.lt_of_not_ge hq
    have hqfac : (1 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
    have hsub_eq : q + (q₀ - q) = q₀ := Nat.add_sub_of_le hq_lt.le
    let P : ℝ := K ^ q * ‖z‖ ^ q * (q.factorial : ℝ)
    have hrem₀ : ‖f z - ∑ k ∈ Finset.range q₀, c k * z ^ k‖ ≤
        (C * (max 1 (K * R)) ^ q₀ * (q₀.factorial : ℝ)) * P := by
      have hz_pow : ‖z‖ ^ q₀ ≤ ‖z‖ ^ q * R ^ (q₀ - q) :=
        (by nth_rw 1 [← hsub_eq]; rw [pow_add] :
          ‖z‖ ^ q₀ = ‖z‖ ^ q * ‖z‖ ^ (q₀ - q)).trans_le (by gcongr)
      have hKR_pow : K ^ (q₀ - q) * R ^ (q₀ - q) ≤ (max 1 (K * R)) ^ q₀ :=
        (mul_pow K R _ ▸ pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ h1KR (Nat.sub_le q₀ q))
      refine ((hf q₀ le_rfl z hz).trans ?_).trans (by dsimp [P]; gcongr :
        C * (K ^ (q₀ - q) * R ^ (q₀ - q)) * (q₀.factorial : ℝ) * (K ^ q * ‖z‖ ^ q * 1) ≤ _)
      rw [show K ^ q₀ = K ^ q * K ^ (q₀ - q) by rw [← pow_add, hsub_eq]]
      exact (by gcongr : _ ≤ C * (K ^ q * K ^ (q₀ - q)) * (‖z‖ ^ q * R ^ (q₀ - q)) *
        (q₀.factorial : ℝ)).trans_eq (by ring)
    have hKq : (1 : ℝ) ≤ (max 1 K⁻¹) ^ q₀ * K ^ q :=
      (by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero q hK.ne')] : (1 : ℝ) = (K⁻¹) ^ q * K ^ q
      ).trans_le (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (inv_nonneg.mpr hK.le)
        (le_max_right _ _) q).trans (pow_le_pow_right₀ h1K hq_lt.le)) (by positivity))
    have hterm : ∀ k ∈ Finset.Ico q q₀,
        ‖c k * z ^ k‖ ≤ (B₀ * (max 1 R) ^ q₀ * (max 1 K⁻¹) ^ q₀) * P := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [norm_mul, norm_pow]
      have hzk : ‖z‖ ^ k ≤ ‖z‖ ^ q * (max 1 R) ^ q₀ :=
        (by conv_lhs => rw [← Nat.add_sub_of_le hk.1, pow_add] :
          ‖z‖ ^ k = ‖z‖ ^ q * ‖z‖ ^ (k - q)).trans_le
          (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) hzR.le _).trans
            ((pow_le_pow_left₀ hR.le (le_max_right _ _) _).trans
              (pow_le_pow_right₀ h1R (by omega)))) (by positivity))
      exact ((mul_le_mul (hc k hk.2) hzk (by positivity) hB₀).trans_eq (by ring :
        _ = B₀ * (max 1 R) ^ q₀ * ‖z‖ ^ q * 1 * 1)).trans ((by gcongr : _ ≤ B₀ * (max 1 R) ^ q₀ *
          ‖z‖ ^ q * ((max 1 K⁻¹) ^ q₀ * K ^ q) * (q.factorial : ℝ)).trans_eq (by dsimp [P]; ring))
    have hsum_ico : ‖∑ k ∈ Finset.Ico q q₀, c k * z ^ k‖ ≤
        ((q₀ : ℝ) * B₀ * (max 1 R) ^ q₀ * (max 1 K⁻¹) ^ q₀) * P :=
      ((norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum hterm)).trans
        ((mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le q₀ q :
          ((Finset.Ico q q₀).card : ℝ) ≤ q₀) (by dsimp [P]; positivity)).trans_eq (by ring))
    rw [show f z - ∑ k ∈ Finset.range q, c k * z ^ k =
      (f z - ∑ k ∈ Finset.range q₀, c k * z ^ k) + ∑ k ∈ Finset.Ico q q₀, c k * z ^ k by
        linear_combination -(Finset.sum_range_add_sum_Ico (fun k ↦ c k * z ^ k) hq_lt.le)]
    have hnn : 0 ≤ P := by dsimp [P]; positivity
    exact (norm_add_le _ _).trans ((add_le_add hrem₀ hsum_ico).trans
      (by dsimp [P]; rw [sokalZeroConst_def]; nlinarith))

/-- Promoting `HasSokalRemainderBound R C K q₀ f c` and a finite-prefix bound
`∀ k < q₀, ‖c k‖ ≤ B₀` to `HasSokalRemainderBound R C' K 0 f c` with an explicit positive constant
$C'$ depending only on $(R, C, K, B_0, q_0)$. -/
theorem hasSokalRemainderBound_zero_of_ge {R C K B₀ : ℝ} {q₀ : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : 0 < R) (hC : 0 ≤ C) (hK : 0 < K) (hB₀ : 0 ≤ B₀)
    (hf : HasSokalRemainderBound R C K q₀ f c) (hc : ∀ k < q₀, ‖c k‖ ≤ B₀) :
    ∃ C' > 0, HasSokalRemainderBound R C' K 0 f c :=
  ⟨sokalZeroConst R C K B₀ q₀, sokalZeroConst_pos hC hB₀,
    hasSokalRemainderBound_zero_of_ge_explicit hR hC hK hB₀ hf hc⟩

end Asymptotics
