module
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDyadic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dyadic Cell Centers, Disjoint Blaschke Bounds, MMP Packing, and Stopping-Time Contours

Building on `PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDyadic`, this module provides:
1. `Complex.dyadicCellCenter`, its membership in `Complex.dyadicCellTop`, injectivity on valid
   cells, and containment of $\overline{D_{\mathrm{ph}}}(w_{n,k}, 1/20)$ in $T(n, k)$ ($n \ge 1$).
2. Disjoint-dyadic finite Blaschke lower bound `Complex.blaschkeDisjointLower` on $\rho = 1/20$.
3. MMP dyadic packing lemma `Complex.sum_dyadic_le_half_of_sup_lt_pow` with `Complex.mPack`.
4. Alternating stopping tree (`Complex.cellInside`, `Complex.contourInsideCells`,
   `Complex.contourBoundaryCells`) and Carleson bound `sum_contourBoundaryCells_dyadicSub_le`.
-/
@[expose] public section
open Set Metric Filter
open scoped ComplexConjugate Topology
namespace Complex
section DyadicCellCenters
private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  have := Finset.card_insert_le a {b, c}; have := Finset.card_insert_le b {c}; simp at *; omega
private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {g : α → ℝ} (hg : ∀ x ∈ s₁ ∪ s₂, 0 ≤ g x) :
    ∑ x ∈ s₁ ∪ s₂, g x ≤ ∑ x ∈ s₁, g x + ∑ x ∈ s₂, g x := by
  have := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := g)
  have : 0 ≤ ∑ x ∈ s₁ ∩ s₂, g x := Finset.sum_nonneg fun x hx ↦
    hg x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith
private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {g : β → ℝ} (hg : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_nonneg (s₁ := t a) (s₂ := s.biUnion t) (g := g) fun b hb ↦ by
      rcases Finset.mem_union.mp hb with hba | hbs
      · exact hg a (Finset.mem_insert_self a s) b hba
      · obtain ⟨a', ha', hba'⟩ := Finset.mem_biUnion.mp hbs
        exact hg a' (Finset.mem_insert_of_mem ha') b hba'
    linarith [ih fun a' ha' b hb ↦ hg a' (Finset.mem_insert_of_mem ha') b hb]
private lemma sum_pow_half_Icc_le (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ a := by
  have hclosed : ∀ k : ℕ, ∑ m ∈ Finset.Icc a (a + k), (1 / 2 : ℝ) ^ m =
      2 * (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (a + k) := fun k ↦ by
    induction k with
    | zero => simp; ring
    | succ r ihr =>
      rw [show Finset.Icc a (a + (r + 1)) = insert (a + (r + 1)) (Finset.Icc a (a + r)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ihr, show a + (r + 1) = (a + r) + 1 by omega, pow_succ]; ring
  by_cases hab : a ≤ b
  · rw [← Nat.add_sub_cancel' hab, hclosed (b - a)]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (a + (b - a)) by positivity]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity
private lemma sum_pow_half_range_le (M : ℕ) : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le m, (Finset.mem_range.mp hm).le⟩)
    fun _ _ _ ↦ by positivity).trans (by simpa using sum_pow_half_Icc_le 0 M)
private lemma two_pow_mul_half_pow (n : ℕ) : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
private lemma dyadicRadGen_eq_of_bounds {z : ℂ} {n : ℕ} (hz : ‖z‖ < 1)
    (hlo : (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖) (hhi : 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n) :
    dyadicRadGen z = n := by
  have hb := dyadicRadGen_bounds hz; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hb.1, pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : dyadicRadGen z + 1 ≤ n)]
  · linarith [hb.2, pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : n + 1 ≤ dyadicRadGen z)]
private lemma dyadicAngIdx_eq_of_bounds {n k : ℕ} {z : ℂ}
    (hlo : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ dyadicAngle z)
    (hhi : dyadicAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) : dyadicAngIdx n z = k := by
  rw [dyadicAngIdx_def, Nat.floor_eq_iff (mul_nonneg (by positivity) (dyadicAngle_mem_Ico z).1)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]] at hlo hhi
  exact ⟨by linarith [(mul_inv_le_iff₀ h2pos).mp hlo], by linarith [(lt_mul_inv_iff₀ h2pos).mp hhi]⟩
private noncomputable def torusDist (u v : ℝ) : ℝ := min |u - v| (1 - |u - v|)
private lemma torusDist_nonneg {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
    0 ≤ torusDist u v := by
  have : |u - v| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩
  exact le_min (abs_nonneg _) (by linarith)
private lemma torusDist_le_half (u v : ℝ) : torusDist u v ≤ 1 / 2 := by
  dsimp only [torusDist]; by_cases h : |u - v| ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)
private lemma two_mul_torusDist_le_norm_sub {z w : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hw : 1 / 2 ≤ ‖w‖) :
    2 * torusDist (dyadicAngle z) (dyadicAngle w) ≤ ‖z - w‖ := by
  let tz := dyadicAngle z; let tw := dyadicAngle w; let φ : ℝ := 2 * Real.pi * (tz - tw)
  have hfac : z - w = Complex.exp (((2 * Real.pi * tw - Real.pi : ℝ) : ℂ) * Complex.I) *
      ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - (‖w‖ : ℂ)) := by
    conv_lhs => rw [eq_norm_mul_exp_dyadicAngle z, eq_norm_mul_exp_dyadicAngle w]
    rw [mul_sub]; congr 1
    · rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp only [φ, tz, tw]; push_cast; ring
    · rw [mul_comm]
  have hnorm_sq : ‖z - w‖ ^ 2 = (‖z‖ - ‖w‖) ^ 2 + 4 * ‖z‖ * ‖w‖ * (Real.sin (φ / 2)) ^ 2 := by
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im,
      Complex.cos_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have hcos : Real.cos φ = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (φ / 2); rw [mul_div_cancel₀ φ (by norm_num)] at h2
      linarith [Real.cos_sq_add_sin_sq (φ / 2)]
    linear_combination ‖z‖ ^ 2 * Real.cos_sq_add_sin_sq φ - 2 * ‖z‖ * ‖w‖ * hcos
  let x : ℝ := torusDist tz tw
  have hx_nn := torusDist_nonneg (dyadicAngle_mem_Ico z) (dyadicAngle_mem_Ico w)
  have hx_le := torusDist_le_half tz tw; have hsin_ge : 2 * x ≤ |Real.sin (φ / 2)| := by
    have habs_sin : |Real.sin (φ / 2)| = |Real.sin (Real.pi * |tz - tw|)| := by
      rw [show φ / 2 = Real.pi * (tz - tw) by dsimp only [φ]; ring]
      rcases le_total tw tz with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
          show Real.pi * (tz - tw) = -(Real.pi * (tw - tz)) by ring, Real.sin_neg, abs_neg]
    have hsin_eq : Real.sin (Real.pi * |tz - tw|) = Real.sin (Real.pi * x) := by
      dsimp only [x, torusDist]; by_cases h : |tz - tw| ≤ 1 - |tz - tw|
      · simp [min_eq_left h]
      · simp only [min_eq_right (le_of_not_ge h)]; rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [habs_sin, hsin_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos]))]
    have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith [Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [Real.pi_ne_zero]
    linarith
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_; rw [hnorm_sq]
  have h1 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hsin_ge; rw [sq_abs] at h1
  have : 1 ≤ 4 * ‖z‖ * ‖w‖ := by nlinarith
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), sq_nonneg (Real.sin (φ / 2))]
/-- Center point $w_{n,k}$ of the dyadic top-half $T(n, k)$ in $B(0, 1)$. -/
noncomputable def dyadicCellCenter (n k : ℕ) : ℂ :=
  if n = 0 then 0 else ((1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
    Complex.exp (((-Real.pi + 2 * Real.pi * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
      Complex.I)
/-- Explicit formula for `Complex.dyadicCellCenter`. -/
theorem dyadicCellCenter_def (n k : ℕ) :
    dyadicCellCenter n k = if n = 0 then 0 else ((1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
      Complex.exp (((-Real.pi + 2 * Real.pi * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
        Complex.I) := rfl
/-- Evaluation of `Complex.dyadicCellCenter` at generation $0$. -/
@[simp] theorem dyadicCellCenter_zero (k : ℕ) : dyadicCellCenter 0 k = 0 := by
  simp [dyadicCellCenter_def]
/-- Explicit polar formula for `Complex.dyadicCellCenter` at generation $n \ge 1$. -/
theorem dyadicCellCenter_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dyadicCellCenter n k = ((1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
      Complex.exp (((-Real.pi + 2 * Real.pi * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
        Complex.I) := by
  have hne : n ≠ 0 := by omega
  simp only [dyadicCellCenter_def, hne, ↓reduceIte]
private lemma norm_dyadicCellCenter_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ‖dyadicCellCenter n k‖ = 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [dyadicCellCenter_of_pos hn k, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq
    (pow_one _)
  exact Complex.norm_of_nonneg (by linarith)
private lemma dyadicAngle_dyadicCellCenter_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2 ^ n) :
    dyadicAngle (dyadicCellCenter n k) = ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n := by
  let r : ℝ := 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
  let θ : ℝ := -Real.pi + 2 * Real.pi * ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n
  have : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq
    (pow_one _)
  have hkr : (k : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hk
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have : 0 < ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n := by positivity
  have : ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n < 1 := by nlinarith [two_pow_mul_half_pow n]
  have hθ_gt : -Real.pi < θ := by dsimp only [θ]; nlinarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi := by dsimp only [θ]; nlinarith [Real.pi_pos]
  have harg : Complex.arg (dyadicCellCenter n k) = θ := by
    rw [dyadicCellCenter_of_pos hn k]
    change Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ
    rw [Complex.arg_real_mul _ (by dsimp only [r]; linarith), Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hθ_gt, hθ_lt.le⟩
  classical
  rw [dyadicAngle_def, harg]; simp only [hθ_lt.ne, ↓reduceIte]
  dsimp only [θ]; field_simp [Real.pi_ne_zero]; ring
/-- Every dyadic cell center lies in the open unit disc $B(0, 1)$. -/
theorem dyadicCellCenter_mem_ball (n k : ℕ) : dyadicCellCenter n k ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_dyadicCellCenter_of_pos hn k]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
/-- Boundary-distance upper bound $1 - \|w_{n,k}\| \le 2^{-n}$ for every dyadic cell center. -/
theorem one_sub_norm_dyadicCellCenter_le (n k : ℕ) :
    1 - ‖dyadicCellCenter n k‖ ≤ (1 / 2 : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_dyadicCellCenter_of_pos hn k]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
/-- Every valid dyadic cell center $w_{n,k}$ ($k < 2^n$) belongs to $T(n, k)$. -/
theorem dyadicCellCenter_mem_dyadicCellTop {n k : ℕ} (hk : k < 2 ^ n) :
    dyadicCellCenter n k ∈ dyadicCellTop n k := by
  rw [mem_dyadicCellTop_iff]; refine ⟨dyadicCellCenter_mem_ball n k, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact dyadicRadGen_eq_of_bounds (by simp) (by norm_num) (by norm_num)
    · refine dyadicRadGen_eq_of_bounds (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball n k)) ?_
        (one_sub_norm_dyadicCellCenter_le n k)
      rw [norm_dyadicCellCenter_of_pos hn k, pow_succ]
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := (dyadicAngIdx_bounds 0 (dyadicCellCenter 0 k)).1; simp at hk; omega
    · refine dyadicAngIdx_eq_of_bounds ?_ ?_ <;>
        (rw [dyadicAngle_dyadicCellCenter_of_pos hn hk];
          nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity])
/-- Injectivity of `Complex.dyadicCellCenter` on valid dyadic cells $(n, k)$ with $k < 2^n$. -/
theorem dyadicCellCenter_injOn :
    ∀ p q : ℕ × ℕ, p.2 < 2 ^ p.1 → q.2 < 2 ^ q.1 →
      dyadicCellCenter p.1 p.2 = dyadicCellCenter q.1 q.2 → p = q := by
  intro p q hp hq heq
  have hpT := (mem_dyadicCellTop_iff.mp (dyadicCellCenter_mem_dyadicCellTop hp)).2
  have hqT := (mem_dyadicCellTop_iff.mp (dyadicCellCenter_mem_dyadicCellTop hq)).2
  have h1 : p.1 = q.1 := by rw [← hpT.1, heq, hqT.1]
  exact Prod.ext h1 (by rw [← hpT.2, heq, h1, hqT.2])

private lemma dist_and_angle_of_pseudoHyperbolic_le_one_div_twenty {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < 2 ^ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ : TauCeti.pseudoHyperbolicExpr z (dyadicCellCenter n k) ≤ 1 / 20) :
    z ∈ dyadicCellTop n k ∧
      |dyadicAngle z - ((k : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ n| ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  set w := dyadicCellCenter n k; set ph : ℝ := (1 / 2 : ℝ) ^ n
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball n k)
  have hw_norm := norm_dyadicCellCenter_of_pos hn k; have hp_pos : 0 < ph := by positivity
  have h12 : ph ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (by simp)
  let u := discMobius w z; have hu_le : ‖u‖ ≤ 1 / 20 := by
    dsimp only [u]; rwa [norm_discMobius, TauCeti.pseudoHyperbolicExpr_comm]
  have hden_ne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (by linarith) hw_lt
  have hzw_eq : z - w = (-u * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) / (1 - conj w * u) := by
    rw [(discMobius_invol hw_lt hz_lt.le).symm, discMobius_def, div_sub' hden_ne]
    congr 1; push_cast; rw [← Complex.mul_conj']; ring
  have hden_ge : 19 / 20 ≤ ‖1 - conj w * u‖ := by
    have htri := norm_sub_le (1 - conj w * u) (-(conj w * u))
    rw [show (1 - conj w * u) - (-(conj w * u)) = 1 by ring,
      norm_one, norm_neg, norm_mul, Complex.norm_conj] at htri
    nlinarith [norm_nonneg w, norm_nonneg u]
  have hzw_le : ‖z - w‖ ≤ (3 / 38 : ℝ) * ph := by
    rw [hzw_eq, norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg (by nlinarith [norm_nonneg w])]
    have hnum := mul_le_mul hu_le (by nlinarith [norm_nonneg w] : 1 - ‖w‖ ^ 2 ≤ (3 / 2 : ℝ) * ph)
      (by nlinarith [norm_nonneg w]) (by norm_num)
    calc ‖u‖ * (1 - ‖w‖ ^ 2) / ‖1 - conj w * u‖ ≤ (1 / 20 : ℝ) * ((3 / 2 : ℝ) * ph) / (19 / 20) :=
          (div_le_div_of_nonneg_right hnum (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge)
      _ = (3 / 38 : ℝ) * ph := by ring
  have hnorm_diff_lr := abs_le.mp ((abs_norm_sub_norm_le z w).trans hzw_le)
  have hrad : dyadicRadGen z = n :=
    dyadicRadGen_eq_of_bounds hz_lt (by rw [pow_succ]; linarith) (by linarith)
  have htd_le : torusDist (dyadicAngle z) (dyadicAngle w) ≤ (3 / 76 : ℝ) * ph := by
    linarith [two_mul_torusDist_le_norm_sub (z := z) (w := w) (by linarith) (by linarith)]
  have htw_eq : dyadicAngle w = ((k : ℝ) + 1 / 2) * ph := dyadicAngle_dyadicCellCenter_of_pos hn hk
  have htz := dyadicAngle_mem_Ico z; have hkr : (k : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hk
  have hwrap : (1 / 2 : ℝ) * ph ≤ 1 - |dyadicAngle z - dyadicAngle w| := by
    rw [htw_eq]
    have : (1 / 2 : ℝ) * ph ≤ ((k : ℝ) + 1 / 2) * ph := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have : ((k : ℝ) + 1 / 2) * ph ≤ 1 - (1 / 2 : ℝ) * ph := by nlinarith [two_pow_mul_half_pow n]
    have : |dyadicAngle z - ((k : ℝ) + 1 / 2) * ph| ≤ 1 - (1 / 2 : ℝ) * ph :=
      abs_sub_le_iff.mpr ⟨by linarith [htz.2], by linarith [htz.1]⟩
    linarith
  have hang : |dyadicAngle z - ((k : ℝ) + 1 / 2) * ph| ≤ (1 / 4 : ℝ) * ph := by
    rw [← htw_eq]; dsimp only [torusDist] at htd_le
    rcases min_cases |dyadicAngle z - dyadicAngle w| (1 - |dyadicAngle z - dyadicAngle w|) with
      ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
  have hang_lr := abs_sub_le_iff.mp hang; exact ⟨mem_dyadicCellTop_iff.mpr
    ⟨hz, hrad, dyadicAngIdx_eq_of_bounds (by linarith) (by linarith)⟩, hang⟩
/-- For every valid dyadic cell $(n, k)$ with $n \ge 1$, the closed pseudohyperbolic ball of
radius $1/20$ around `Complex.dyadicCellCenter n k` is contained in `Complex.dyadicCellTop n k`. -/
theorem closedBall_pseudoHyperbolic_subset_dyadicCellTop {n k : ℕ} (hn : 1 ≤ n) (hk : k < 2 ^ n)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ : TauCeti.pseudoHyperbolicExpr z (dyadicCellCenter n k) ≤ 1 / 20) :
    z ∈ dyadicCellTop n k := (dist_and_angle_of_pseudoHyperbolic_le_one_div_twenty hn hk hz hρ).1
end DyadicCellCenters
section DisjointDyadicBlaschke
private lemma div_eq_of_lt_mul {a D k : ℕ} (hD : 0 < D) (h1 : k * D ≤ a) (h2 : a < (k + 1) * D) :
    a / D = k := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr h2))
  ((Nat.le_div_iff_mul_le hD).mpr h1)
private lemma exp_neg_half_le_pseudoHyperbolicExpr {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hne : z ≠ w) : Real.exp (-(1 / 2 : ℝ) * ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2)) ≤
      TauCeti.pseudoHyperbolicExpr z w := by
  set x : ℝ := (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2
  have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hρ_pos : 0 < TauCeti.pseudoHyperbolicExpr z w := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    exact div_pos hzw_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw)
  have hinv_eq : (TauCeti.pseudoHyperbolicExpr z w ^ 2)⁻¹ = 1 + x := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow, inv_div]
    have := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
    dsimp only [x]; field_simp [pow_ne_zero 2 hzw_pos.ne']; linarith
  have hexp_le : Real.exp (-x) ≤ TauCeti.pseudoHyperbolicExpr z w ^ 2 := by
    have hle := inv_anti₀ (hinv_eq ▸ inv_pos.mpr (pow_pos hρ_pos 2))
      (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x)
    rw [Real.exp_neg]; rwa [← hinv_eq, inv_inv] at hle
  exact (sq_le_sq₀ (Real.exp_pos _).le hρ_pos.le).mp
    (by rw [← Real.exp_nat_mul]; convert hexp_le using 2; ring)
private lemma not_mem_dyadicInterval_of_incomp {p q : ℕ × ℕ} (hpq : ¬cellSub p q)
    (hqp : ¬cellSub q p) {t : ℝ} (htp_lo : (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 ≤ t)
    (htp_hi : t < ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1) :
    ¬((q.2 : ℝ) * (1 / 2 : ℝ) ^ q.1 ≤ t ∧ t < ((q.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ q.1) := by
  rintro ⟨htq_lo, htq_hi⟩
  have haux : ∀ {a b : ℕ × ℕ}, a.1 ≤ b.1 →
      (a.2 : ℝ) * (1 / 2 : ℝ) ^ a.1 ≤ t → t < ((a.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ a.1 →
      (b.2 : ℝ) * (1 / 2 : ℝ) ^ b.1 ≤ t → t < ((b.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ b.1 →
      cellSub b a := fun {a b} hab ha1 ha2 hb1 hb2 ↦ by
    rw [cellSub_iff]; refine ⟨hab, ?_⟩; set D : ℕ := 2 ^ (b.1 - a.1)
    have hpow : (1 / 2 : ℝ) ^ a.1 = (D : ℝ) * (1 / 2 : ℝ) ^ b.1 := by
      have h2 : (D : ℝ) * (1 / 2 : ℝ) ^ (b.1 - a.1) = 1 := by
        dsimp only [D]; push_cast; exact two_pow_mul_half_pow _
      rw [show (1 / 2 : ℝ) ^ b.1 = (1 / 2 : ℝ) ^ a.1 * (1 / 2 : ℝ) ^ (b.1 - a.1) by
        rw [← pow_add, Nat.add_sub_cancel' hab], ← mul_assoc, mul_comm (D : ℝ), mul_assoc, h2,
        mul_one]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ b.1 := by positivity
    have : a.2 * D < b.2 + 1 := by
      exact_mod_cast (by rw [hpow] at ha1; nlinarith : (a.2 : ℝ) * (D : ℝ) < (b.2 : ℝ) + 1)
    have hhi : b.2 < (a.2 + 1) * D := by
      exact_mod_cast (by rw [hpow] at ha2; nlinarith : (b.2 : ℝ) < ((a.2 : ℝ) + 1) * (D : ℝ))
    exact div_eq_of_lt_mul (by positivity) (by omega) hhi
  rcases le_total p.1 q.1 with hle | hle
  · exact hqp (haux hle htp_lo htp_hi htq_lo htq_hi)
  · exact hpq (haux hle htq_lo htq_hi htp_lo htp_hi)
private lemma torusDist_ge_of_outside_dyadicInterval {a : ℕ × ℕ} {t s c : ℝ} (ha : a.2 < 2 ^ a.1)
    (hc_pos : 0 < c) (ht_lo : ((a.2 : ℝ) + c) * (1 / 2 : ℝ) ^ a.1 ≤ t)
    (ht_hi : t ≤ ((a.2 : ℝ) + 1 - c) * (1 / 2 : ℝ) ^ a.1) (hs : s ∈ Ico (0 : ℝ) 1)
    (hs_out : ¬((a.2 : ℝ) * (1 / 2 : ℝ) ^ a.1 ≤ s ∧ s < ((a.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ a.1)) :
    c * (1 / 2 : ℝ) ^ a.1 ≤ torusDist t s := by
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ a.1 := by positivity
  have := two_pow_mul_half_pow a.1; have : (a.2 : ℝ) + 1 ≤ (2 ^ a.1 : ℝ) := by exact_mod_cast ha
  have habs_ge : c * (1 / 2 : ℝ) ^ a.1 ≤ |t - s| := by
    by_cases hlt : s < (a.2 : ℝ) * (1 / 2 : ℝ) ^ a.1
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · push Not at hlt
      have : ((a.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ a.1 ≤ s := by
        by_contra hlt2; push Not at hlt2; exact hs_out ⟨hlt, hlt2⟩
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
  have : c * (1 / 2 : ℝ) ^ a.1 ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) a.2]
  have : c * (1 / 2 : ℝ) ^ a.1 ≤ 1 - t := by nlinarith
  have : |t - s| ≤ 1 - c * (1 / 2 : ℝ) ^ a.1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact le_min habs_ge (by linarith)
private lemma sum_shell_le_three_boxes {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {m : ℕ} (z : ℂ)
    (hS_valid : ∀ q ∈ S, 1 ≤ q.1 ∧ q.2 < 2 ^ q.1)
    (hS_incomp : ∀ a ∈ S, ∀ b ∈ S, cellSub a b → a = b)
    (hS_td : ∀ q ∈ S,
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q.1 ≤
        torusDist (dyadicAngle z) (((q.2 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ q.1) ∧
      torusDist (dyadicAngle z) (((q.2 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ q.1) <
        (1 / 2 : ℝ) * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p.1)) :
    ∑ q ∈ S, (1 / 2 : ℝ) ^ q.1 ≤ 3 * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p.1 := by
  classical
  by_cases hpm : p.1 ≤ m
  · have hle1 : ∑ q ∈ S, (1 / 2 : ℝ) ^ q.1 ≤ 1 := by
      simpa using dyadic_disjoint_sum_le (n := 0) (k := 0)
        (fun q hq ↦ (cellSub_iff _ _).mpr ⟨Nat.zero_le _,
          by rw [Nat.sub_zero]; exact Nat.div_eq_of_lt (hS_valid q hq).2⟩) hS_incomp
    have : (2 : ℝ) ^ p.1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hpm
    nlinarith [two_pow_mul_half_pow p.1, show (0 : ℝ) < (1 / 2 : ℝ) ^ p.1 by positivity]
  · push Not at hpm; let r : ℕ := p.1 - m
    have hpow_r : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p.1 = (1 / 2 : ℝ) ^ r := by
      rw [show (1 / 2 : ℝ) ^ p.1 = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ r by
        rw [← pow_add, Nat.add_sub_cancel' hpm.le], ← mul_assoc, two_pow_mul_half_pow m, one_mul]
    let kz := dyadicAngIdx r z; let N := 2 ^ r
    have hbz := dyadicAngIdx_bounds r z; have hkz_lt : kz < N := hbz.1
    let C3 : Finset ℕ := {kz, (kz + 1) % N, (kz + N - 1) % N}
    have hcov : S ⊆ C3.biUnion fun c ↦ S.filter fun q ↦ cellSub q (r, c) := fun q hqS ↦ by
      have htd := hS_td q hqS; rw [hpow_r] at htd; have hr_lt_q : r < q.1 := by
        by_contra hle; push Not at hle
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle]
      let kq := q.2 / 2 ^ (q.1 - r); have hkq_lt : kq < N := by
        dsimp only [kq, N]
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (q.1 - r)), ← pow_add,
          Nat.add_sub_cancel' hr_lt_q.le]; exact (hS_valid q hqS).2
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNr : (N : ℝ) * (1 / 2 : ℝ) ^ r = 1 := by
        dsimp only [N]; push_cast; exact two_pow_mul_half_pow r
      set tq := ((q.2 : ℝ) + 1 / 2) * (1 / 2 : ℝ) ^ q.1
      set nz := (N : ℝ) * dyadicAngle z; set nq := (N : ℝ) * tq
      have hnz : (kz : ℝ) ≤ nz ∧ nz < (kz : ℝ) + 1 :=
        ⟨by nlinarith [hbz.2.1, hNr], by nlinarith [hbz.2.2, hNr]⟩
      have hD_pow : (N : ℝ) * (1 / 2 : ℝ) ^ q.1 = (1 / 2 : ℝ) ^ (q.1 - r) := by
        rw [show (1 / 2 : ℝ) ^ q.1 = (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (q.1 - r) by
          rw [← pow_add, Nat.add_sub_cancel' hr_lt_q.le], ← mul_assoc, hNr, one_mul]
      have hnq : (kq : ℝ) ≤ nq ∧ nq < (kq : ℝ) + 1 := by
        have h2q := two_pow_mul_half_pow (q.1 - r)
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (q.1 - r) := by positivity
        have h1 : ((kq * 2 ^ (q.1 - r) : ℕ) : ℝ) ≤ (q.2 : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self q.2 (2 ^ (q.1 - r))
        have h2 : ((q.2 + 1 : ℕ) : ℝ) ≤ (((kq + 1) * 2 ^ (q.1 - r) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt
            ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (q.1 - r))).mp (Nat.lt_succ_self kq))
        push_cast at h1 h2; dsimp only [nq, tq]
        rw [mul_comm ((q.2 : ℝ) + _), ← mul_assoc, hD_pow]; exact ⟨by nlinarith, by nlinarith⟩
      have hmin_lt : min |nz - nq| ((N : ℝ) - |nz - nq|) < 1 := by
        have hmul := mul_lt_mul_of_pos_left
          (by linarith [htd.2, show (0 : ℝ) < (1 / 2 : ℝ) ^ r by positivity] :
            torusDist (dyadicAngle z) tq < (1 / 2 : ℝ) ^ r) hN_pos
        dsimp only [torusDist] at hmul
        rwa [hNr, mul_min_of_nonneg _ _ hN_pos.le, mul_sub, mul_one,
          show (N : ℝ) * |dyadicAngle z - tq| = |nz - nq| by
            rw [← abs_of_pos hN_pos, ← abs_mul, mul_sub]] at hmul
      have hkq_mem : kq ∈ C3 := by
        simp only [C3, Finset.mem_insert, Finset.mem_singleton]
        rcases min_lt_iff.mp hmin_lt with h1 | h2
        · have hlr := abs_sub_lt_iff.mp h1
          have hlt1 : kq < kz + 2 := by exact_mod_cast (by linarith : (kq : ℝ) < (kz : ℝ) + 2)
          have hlt2 : kz < kq + 2 := by exact_mod_cast (by linarith : (kz : ℝ) < (kq : ℝ) + 2)
          rcases (by omega : kq = kz ∨ kq = kz + 1 ∨ kz = kq + 1) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by rw [← h, Nat.mod_eq_of_lt hkq_lt]))
          · exact Or.inr (Or.inr (by
              rw [show kz + N - 1 = kq + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkq_lt]))
        · rcases lt_abs.mp (by linarith : (N : ℝ) - 1 < |nz - nq|) with h3 | h3
          · have : N + kq < kz + 2 := by exact_mod_cast (by linarith : (N : ℝ) + kq < kz + 2)
            exact Or.inr (Or.inl (by
              rw [show kz + 1 = N by linarith, Nat.mod_self, show kq = 0 by linarith]))
          · have : N + kz < kq + 2 := by exact_mod_cast (by linarith : (N : ℝ) + kz < kq + 2)
            exact Or.inr (Or.inr (by rw [show kz + N - 1 = kq by omega, Nat.mod_eq_of_lt hkq_lt]))
      exact Finset.mem_biUnion.mpr ⟨kq, hkq_mem,
        Finset.mem_filter.mpr ⟨hqS, (cellSub_iff _ _).mpr ⟨hr_lt_q.le, rfl⟩⟩⟩
    rw [show 3 * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p.1 = 3 * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p.1) by ring,
      hpow_r]
    calc ∑ q ∈ S, (1 / 2 : ℝ) ^ q.1
        ≤ ∑ q ∈ C3.biUnion (fun c ↦ S.filter fun q ↦ cellSub q (r, c)), (1 / 2 : ℝ) ^ q.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ c ∈ C3, ∑ q ∈ S.filter (fun q ↦ cellSub q (r, c)), (1 / 2 : ℝ) ^ q.1 :=
          sum_biUnion_le_nonneg fun _ _ _ _ ↦ by positivity
      _ ≤ ∑ _c ∈ C3, (1 / 2 : ℝ) ^ r := Finset.sum_le_sum fun c _ ↦
          dyadic_disjoint_sum_le (fun q hq ↦ (Finset.mem_filter.mp hq).2)
            (fun a ha b hb ↦ hS_incomp a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      _ = (C3.card : ℝ) * (1 / 2 : ℝ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / 2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_triple_le _ _ _) (by positivity)
/-- Explicit absolute positive lower bound $\frac{1}{20} e^{-48}$ for the finite Blaschke product
associated to a pairwise disjoint dyadic family on $\rho(z, w_p) = 1/20$. -/
noncomputable def blaschkeDisjointLower : ℝ := (1 / 20 : ℝ) * Real.exp (-48)
/-- Explicit formula for `Complex.blaschkeDisjointLower`. -/
theorem blaschkeDisjointLower_def : blaschkeDisjointLower = (1 / 20 : ℝ) * Real.exp (-48) := rfl
/-- Positivity of `Complex.blaschkeDisjointLower`. -/
theorem blaschkeDisjointLower_pos : 0 < blaschkeDisjointLower := by
  rw [blaschkeDisjointLower_def]; positivity
/-- Uniform lower bound for a disjoint-dyadic finite Blaschke product on $\rho(z, w_p) = 1/20$. -/
theorem blaschkeDisjointLower_le_prod_pseudoHyperbolicExpr
    {F : Finset (ℕ × ℕ)} (hF_valid : ∀ q ∈ F, 1 ≤ q.1 ∧ q.2 < 2 ^ q.1)
    (hF_disj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬cellSub a b ∧ ¬cellSub b a)
    {p : ℕ × ℕ} (hp : p ∈ F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hρ : TauCeti.pseudoHyperbolicExpr z (dyadicCellCenter p.1 p.2) = 1 / 20) :
    blaschkeDisjointLower ≤
      ∏ q ∈ F, TauCeti.pseudoHyperbolicExpr z (dyadicCellCenter q.1 q.2) := by
  classical
  let wc : ℕ × ℕ → ℂ := fun q ↦ dyadicCellCenter q.1 q.2
  let ph : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n; have hp_v := hF_valid p hp
  have hloc := dist_and_angle_of_pseudoHyperbolic_le_one_div_twenty hp_v.1 hp_v.2 hz hρ.le
  have hzT := hloc.1; have hz_ang := abs_sub_le_iff.mp hloc.2
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr := dyadicRadGen_bounds hz_lt; rw [(mem_dyadicCellTop_iff.mp hzT).2.1] at hzr
  have h12_p : ph p.1 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp_v.1).trans_eq (pow_one _)
  have hz_ge_half : 1 / 2 ≤ ‖z‖ := by linarith [hzr.2]
  set tz := dyadicAngle z; have hp_pos : 0 < ph p.1 := by positivity
  let F' := F.erase p; let r0 : ℝ := (1 / 4 : ℝ) * ph p.1
  let ang : ℕ × ℕ → ℝ := fun q ↦ dyadicAngle (wc q); have hq_bounds : ∀ q ∈ F',
      r0 ≤ torusDist tz (ang q) ∧ (1 / 2 : ℝ) * ph q.1 ≤ torusDist tz (ang q) := by
    intro q hq; have hq_mem := Finset.mem_erase.mp hq; have hq_v := hF_valid q hq_mem.2
    have hdisj_qp := hF_disj q hq_mem.2 p hp hq_mem.1
    have htq_eq : ang q = ((q.2 : ℝ) + 1 / 2) * ph q.1 :=
      dyadicAngle_dyadicCellCenter_of_pos hq_v.1 hq_v.2
    have hq_pos : 0 < ph q.1 := by positivity
    refine ⟨torusDist_ge_of_outside_dyadicInterval hp_v.2 (by norm_num) (by linarith) (by linarith)
      (dyadicAngle_mem_Ico _) (not_mem_dyadicInterval_of_incomp hdisj_qp.1 hdisj_qp.2
        (t := ang q) (by rw [htq_eq]; nlinarith) (by rw [htq_eq]; nlinarith)), ?_⟩
    rw [show torusDist tz (ang q) = torusDist (ang q) tz by dsimp [torusDist]; rw [abs_sub_comm]]
    exact torusDist_ge_of_outside_dyadicInterval hq_v.2 (by norm_num) (by rw [htq_eq])
      (by rw [htq_eq]; ring_nf; exact le_rfl) (dyadicAngle_mem_Ico z)
      (not_mem_dyadicInterval_of_incomp hdisj_qp.2 hdisj_qp.1 (t := tz)
        (by nlinarith) (by nlinarith))
  let S : ℕ → Finset (ℕ × ℕ) := fun m ↦ F'.filter fun q ↦
    (2 : ℝ) ^ m * r0 ≤ torusDist tz (ang q) ∧ torusDist tz (ang q) < (2 : ℝ) ^ (m + 1) * r0
  let xTerm : ℕ × ℕ → ℝ := fun q ↦ (1 - ‖z‖ ^ 2) * (1 - ‖wc q‖ ^ 2) / ‖z - wc q‖ ^ 2
  have hx_nn : ∀ q ∈ F', 0 ≤ xTerm q := fun q _ ↦ by
    have hw_lt := mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball q.1 q.2)
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg z])
      (by nlinarith [norm_nonneg (wc q)])) (sq_nonneg _)
  have hcov : F' ⊆ (Finset.range (p.1 + 2)).biUnion S := fun q hq ↦ by
    have hd_top : torusDist tz (ang q) < (2 : ℝ) ^ (p.1 + 1 + 1) * r0 := by
      have : (2 : ℝ) ^ (p.1 + 1 + 1) * r0 = 1 := by
        dsimp only [r0, ph]; rw [show p.1 + 1 + 1 = p.1 + 2 by omega, pow_add]
        linear_combination two_pow_mul_half_pow p.1
      linarith [torusDist_le_half tz (ang q)]
    have hex : ∃ m : ℕ, torusDist tz (ang q) < (2 : ℝ) ^ (m + 1) * r0 := ⟨p.1 + 1, hd_top⟩
    let m0 := Nat.find hex; have hm0_ge : (2 : ℝ) ^ m0 * r0 ≤ torusDist tz (ang q) := by
      rcases Nat.eq_zero_or_pos m0 with h0 | hpos
      · simpa [h0] using (hq_bounds q hq).1
      · have hmin := Nat.find_min hex (show m0 - 1 < m0 by omega)
        push Not at hmin; rwa [Nat.sub_add_cancel hpos] at hmin
    have := Nat.find_min' hex hd_top
    exact Finset.mem_biUnion.mpr ⟨m0, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hq, hm0_ge, Nat.find_spec hex⟩⟩
  have hSm_sum : ∀ m ∈ Finset.range (p.1 + 2), ∑ q ∈ S m, xTerm q ≤ 48 * ph m := by
    intro m _; have hS_len : ∑ q ∈ S m, ph q.1 ≤ 3 * (2 : ℝ) ^ m * ph p.1 := by
      refine sum_shell_le_three_boxes z
        (fun q hq ↦ hF_valid q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
        (fun a ha b hb hab ↦ by
          by_contra hne; exact (hF_disj a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
            b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) hne).1 hab) fun q hq ↦ ?_
      have hqf := Finset.mem_filter.mp hq; have hqv := hF_valid q (Finset.mem_of_mem_erase hqf.1)
      rw [← dyadicAngle_dyadicCellCenter_of_pos hqv.1 hqv.2]; refine ⟨(hq_bounds q hqf.1).2, ?_⟩
      have hlt := hqf.2.2; dsimp only [r0] at hlt; rw [pow_succ] at hlt; linarith
    have hterm_le : ∀ q ∈ S m, xTerm q ≤ (16 / ((2 : ℝ) ^ m) ^ 2 / ph p.1) * ph q.1 := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq; have hqv := hF_valid q (Finset.mem_of_mem_erase hqf.1)
      have hw_lt : ‖wc q‖ < 1 := mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball q.1 q.2)
      have h12_q : ph q.1 ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hqv.1).trans_eq (pow_one _)
      have hw_half : 1 / 2 ≤ ‖wc q‖ := by linarith [norm_dyadicCellCenter_of_pos hqv.1 q.2]
      have hdist_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ m * ph p.1 ≤ ‖z - wc q‖ := by
        have htd_ge := hqf.2.1; dsimp only [r0] at htd_ge
        linarith [two_mul_torusDist_le_norm_sub hz_ge_half hw_half]
      have hnum_le : (1 - ‖z‖ ^ 2) * (1 - ‖wc q‖ ^ 2) ≤ 4 * ph p.1 * ph q.1 := by
        have h1 : 1 - ‖z‖ ^ 2 ≤ 2 * ph p.1 := by nlinarith [norm_nonneg z, hzr.2]
        have h2 : 1 - ‖wc q‖ ^ 2 ≤ 2 * ph q.1 := by
          nlinarith [norm_nonneg (wc q), one_sub_norm_dyadicCellCenter_le q.1 q.2]
        linarith [mul_le_mul h1 h2 (by nlinarith [norm_nonneg (wc q)]) (by positivity)]
      calc xTerm q ≤ (4 * ph p.1 * ph q.1) / ((1 / 2 : ℝ) * (2 : ℝ) ^ m * ph p.1) ^ 2 :=
            (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) hdist_ge 2))
        _ = (16 / ((2 : ℝ) ^ m) ^ 2 / ph p.1) * ph q.1 := by
            field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, hp_pos.ne']; ring
    calc ∑ q ∈ S m, xTerm q ≤ (16 / ((2 : ℝ) ^ m) ^ 2 / ph p.1) * ∑ q ∈ S m, ph q.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ (16 / ((2 : ℝ) ^ m) ^ 2 / ph p.1) * (3 * (2 : ℝ) ^ m * ph p.1) :=
          mul_le_mul_of_nonneg_left hS_len (by positivity)
      _ = 48 * ph m := by
          dsimp only [ph]; rw [show (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ by rw [one_div, inv_pow]]
          field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, hp_pos.ne']; ring
  have hsum_x : ∑ q ∈ F', xTerm q ≤ 96 := calc
    ∑ q ∈ F', xTerm q ≤ ∑ q ∈ (Finset.range (p.1 + 2)).biUnion S, xTerm q :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun q hq _ ↦ by
          obtain ⟨_, _, hqm⟩ := Finset.mem_biUnion.mp hq; exact hx_nn q (Finset.mem_filter.mp hqm).1
    _ ≤ ∑ m ∈ Finset.range (p.1 + 2), ∑ q ∈ S m, xTerm q :=
        sum_biUnion_le_nonneg fun _ _ q hq ↦ hx_nn q (Finset.mem_filter.mp hq).1
    _ ≤ 48 * ∑ m ∈ Finset.range (p.1 + 2), ph m := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hSm_sum
    _ ≤ 96 := by linarith [sum_pow_half_range_le (p.1 + 2)]
  have hprod_F' : Real.exp (-48) ≤ ∏ q ∈ F', TauCeti.pseudoHyperbolicExpr z (wc q) := calc
    Real.exp (-48) ≤ Real.exp (-(1 / 2 : ℝ) * ∑ q ∈ F', xTerm q) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ∏ q ∈ F', Real.exp (-(1 / 2 : ℝ) * xTerm q) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ q ∈ F', TauCeti.pseudoHyperbolicExpr z (wc q) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun q hq ↦ by
          have hq_mem := Finset.mem_erase.mp hq; have hne : z ≠ wc q := fun heq ↦ by
            dsimp only [wc] at heq
            have hqT := heq ▸ dyadicCellCenter_mem_dyadicCellTop (hF_valid q hq_mem.2).2
            have hp_r := (mem_dyadicCellTop_iff.mp hzT).2
            have hq_r := (mem_dyadicCellTop_iff.mp hqT).2
            have h1 : q.1 = p.1 := by rw [← hq_r.1, hp_r.1]
            exact hq_mem.1 (Prod.ext h1 (by rw [← hq_r.2, h1, hp_r.2]))
          exact exp_neg_half_le_pseudoHyperbolicExpr hz_lt
            (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball q.1 q.2)) hne
  rw [← Finset.mul_prod_erase F _ hp, hρ, blaschkeDisjointLower_def]
  exact mul_le_mul_of_nonneg_left hprod_F' (by norm_num)
end DisjointDyadicBlaschke
section MMPPacking
/-- Explicit absolute exponent used in the Maximum Modulus Principle dyadic packing lemma. -/
def mPack : ℕ := 90000
/-- Definitional formula for `Complex.mPack`. -/
theorem mPack_def : mPack = 90000 := rfl
/-- `Complex.mPack` is at least $2$. -/
theorem two_le_mPack : 2 ≤ mPack := by rw [mPack_def]; norm_num
private lemma one_sub_pseudoHyperbolicExpr_sq_ge_of_dyadicSub {n₀ k₀ : ℕ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ dyadicCellTop n₀ k₀) {q : ℕ × ℕ} (hsub : cellSub q (n₀, k₀))
    (hgt : n₀ < q.1) (hq_v : q.2 < 2 ^ q.1) :
    (1 / 400 : ℝ) * ((1 / 2 : ℝ) ^ q.1 / (1 / 2 : ℝ) ^ n₀) ≤
      1 - TauCeti.pseudoHyperbolicExpr z₀ (dyadicCellCenter q.1 q.2) ^ 2 := by
  set w := dyadicCellCenter q.1 q.2; have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.1
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball q.1 q.2)
  have hz₀r := dyadicRadGen_bounds hz₀_lt; rw [(mem_dyadicCellTop_iff.mp hz₀).2.1] at hz₀r
  have hwQ : w ∈ dyadicCarlesonBox n₀ k₀ := by
    rw [mem_dyadicCarlesonBox_iff_dyadicSub (dyadicCellCenter_mem_ball q.1 q.2)]
    have hw_r := (mem_dyadicCellTop_iff.mp (dyadicCellCenter_mem_dyadicCellTop hq_v)).2
    rwa [hw_r.1, hw_r.2]
  have hdist :=
    norm_sub_le_of_mem_dyadicCarlesonBox (dyadicCellTop_subset_dyadicCarlesonBox n₀ k₀ hz₀) hwQ
  have hden_le : ‖1 - conj w * z₀‖ ≤ 11 * (1 / 2 : ℝ) ^ n₀ := by
    have hident : 1 - conj w * z₀ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) + conj w * (w - z₀) := by
      push_cast; rw [← Complex.mul_conj']; ring
    have := (one_sub_norm_dyadicCellCenter_le q.1 q.2).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le)
    calc ‖1 - conj w * z₀‖ ≤ ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ + ‖conj w * (w - z₀)‖ :=
          hident ▸ norm_add_le _ _
      _ = (1 - ‖w‖ ^ 2) + ‖w‖ * ‖z₀ - w‖ := by
          rw [Complex.norm_of_nonneg (by nlinarith [norm_nonneg w]), norm_mul, Complex.norm_conj,
            norm_sub_rev]
      _ ≤ 11 * (1 / 2 : ℝ) ^ n₀ := by nlinarith [norm_nonneg w, norm_nonneg (z₀ - w)]
  have hnum_ge : (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ q.1 ≤
      (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hz1 := hz₀r.1; rw [pow_succ] at hz1
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n₀ ≤ 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have h2 : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ q.1 ≤ 1 - ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w, norm_dyadicCellCenter_of_pos (by omega : 1 ≤ q.1) q.2]
    linarith [mul_le_mul h1 h2 (by positivity) (by nlinarith [norm_nonneg z₀])]
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz₀_lt.le hw_lt
  rw [one_sub_pseudoHyperbolicExpr_sq hz₀_lt hw_lt]
  have hn0_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ := by positivity
  calc (1 / 400 : ℝ) * ((1 / 2 : ℝ) ^ q.1 / (1 / 2 : ℝ) ^ n₀)
      ≤ ((3 / 8 : ℝ) * (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ q.1) / (11 * (1 / 2 : ℝ) ^ n₀) ^ 2 := by
        rw [show ((3 / 8 : ℝ) * (1 / 2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ q.1) / (11 * (1 / 2 : ℝ) ^ n₀) ^ 2
          = (3 / 968 : ℝ) * ((1 / 2 : ℝ) ^ q.1 / (1 / 2 : ℝ) ^ n₀) by
          field_simp [hn0_pos.ne']; ring]
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q.1 / (1 / 2 : ℝ) ^ n₀ by positivity]
    _ ≤ (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj w * z₀‖ ^ 2 :=
        (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg z₀])
            (by nlinarith [norm_nonneg w])) (pow_pos hden_pos 2)
            (pow_le_pow_left₀ hden_pos.le hden_le 2))
private lemma norm_le_prod_pow_of_disjoint_lt {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1)
    {F : Finset (ℕ × ℕ)} (hF_valid : ∀ q ∈ F, 1 ≤ q.1 ∧ q.2 < 2 ^ q.1)
    (hF_disj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬cellSub a b ∧ ¬cellSub b a) {N₂ : ℕ}
    (hF_lt : ∀ q ∈ F, ∀ z (hz : z ∈ dyadicCellTop q.1 q.2),
      ‖f.1 ⟨z, hz.1⟩‖ < blaschkeDisjointLower ^ N₂) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hz₀_out : ∀ q ∈ F, 1 / 20 < TauCeti.pseudoHyperbolicExpr z₀ (dyadicCellCenter q.1 q.2)) :
    ‖f.1 ⟨z₀, hz₀⟩‖ ≤
      (∏ q ∈ F, TauCeti.pseudoHyperbolicExpr z₀ (dyadicCellCenter q.1 q.2)) ^ N₂ := by
  let wc : ℕ × ℕ → ℂ := fun q ↦ dyadicCellCenter q.1 q.2
  let ρ : ℂ → ℂ → ℝ := TauCeti.pseudoHyperbolicExpr
  let BF : ℂ → ℂ := fun z ↦ ∏ q ∈ F, (z - wc q) / (1 - conj (wc q) * z)
  have hBF_norm : ∀ z : ℂ, ‖BF z‖ = ∏ q ∈ F, ρ z (wc q) := fun z ↦ by
    dsimp only [BF, ρ]; rw [norm_prod]
    exact Finset.prod_congr rfl fun q _ ↦ (TauCeti.pseudoHyperbolicExpr_def z _).symm
  have hBF_diff : DifferentiableOn ℂ BF (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_finsetProd fun q _ ↦
      DifferentiableOn.div (differentiableOn_id.sub (differentiableOn_const _))
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (dyadicCellCenter_mem_ball _ _)
  have hρ_cont : ∀ q ∈ F, ContinuousOn (fun z : ℂ ↦ ρ z (wc q)) (closedBall (0 : ℂ) 1) :=
    fun q _ ↦ by
      simp_rw [ρ, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦
        (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hz)
          (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball _ _))).ne'
  have hρ_one : ∀ q ∈ F, ∀ z : ℂ, ‖z‖ = 1 → ρ z (wc q) = 1 := fun q _ z hz1 ↦ by
    have hw_lt : ‖wc q‖ < 1 := mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball q.1 q.2)
    have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1.le hw_lt
    have hsq : ‖z - wc q‖ ^ 2 = ‖1 - conj (wc q) * z‖ ^ 2 := by
      have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (wc q); rw [hz1] at h; linarith
    dsimp only [ρ]; rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      (sq_eq_sq₀ (norm_nonneg _) hden.le).mp hsq, div_self hden.ne']
  have hBF_cont : ContinuousOn (fun z : ℂ ↦ ‖BF z‖ ^ N₂) (closedBall (0 : ℂ) 1) := by
    simp_rw [hBF_norm]; exact (continuousOn_finsetProd F hρ_cont).pow N₂
  let H : ℂ → ℂ := fun z ↦ bcfZeroExtend f.1 z / (BF z) ^ N₂; have hHz₀_le : ‖H z₀‖ ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    let K : Set ℂ := closedBall (0 : ℂ) 1 ∩ (fun z : ℂ ↦ ‖BF z‖ ^ N₂) ⁻¹' Iic (1 / (1 + ε))
    have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hBF_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
    obtain ⟨R, hR_gt, hR_lt1, hR_ge⟩ :
        ∃ R : ℝ, ‖z₀‖ < R ∧ R < 1 ∧ ∀ w : ℂ, ‖w‖ = R → 1 / (1 + ε) ≤ ‖BF w‖ ^ N₂ := by
      by_cases hK : K.Nonempty
      · obtain ⟨z₁, hz₁K, hz₁max⟩ := hK_cpt.exists_isMaxOn hK continuous_norm.continuousOn
        have hz₁_lt1 : ‖z₁‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz₁K.1) fun h1 ↦ by
          have h1b : ‖BF z₁‖ ^ N₂ = 1 := by
            rw [hBF_norm, Finset.prod_eq_one fun q hq ↦ hρ_one q hq z₁ h1, one_pow]
          have hle : 1 ≤ 1 / (1 + ε) := by simpa [h1b] using hz₁K.2
          rw [le_div_iff₀ (by linarith)] at hle; linarith
        have hm_lt1 : max ‖z₀‖ ‖z₁‖ < 1 := max_lt hz₀_lt hz₁_lt1
        refine ⟨(max ‖z₀‖ ‖z₁‖ + 1) / 2, by linarith [le_max_left ‖z₀‖ ‖z₁‖], by linarith,
          fun w hw ↦ by
            by_contra hlt; push Not at hlt
            have : ‖w‖ ≤ ‖z₁‖ := hz₁max ⟨mem_closedBall_zero_iff.mpr (by linarith), hlt.le⟩
            linarith [le_max_right ‖z₀‖ ‖z₁‖]⟩
      · refine ⟨(‖z₀‖ + 1) / 2, by linarith, by linarith, fun w hw ↦ by
          by_contra hlt; push Not at hlt
          exact hK ⟨w, mem_closedBall_zero_iff.mpr (by linarith), hlt.le⟩⟩
    let D : ℕ × ℕ → Set ℂ := fun q ↦ {z ∈ ball (0 : ℂ) 1 | ρ z (wc q) ≤ 1 / 20}
    let O : ℕ × ℕ → Set ℂ := fun q ↦ {z ∈ ball (0 : ℂ) 1 | ρ z (wc q) < 1 / 20}
    have hD_closed : ∀ q ∈ F, IsClosed (D q) := fun q hq ↦ by
      have heq : D q = closedBall (0 : ℂ) 1 ∩ (fun z : ℂ ↦ ρ z (wc q)) ⁻¹' Iic (1 / 20) := by
        ext z; simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff,
          mem_ball_zero_iff, Set.mem_preimage, Set.mem_Iic]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 fun h ↦ by linarith [hρ_one q hq z h], h2⟩⟩
      exact heq ▸ (hρ_cont q hq).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    have hO_open : ∀ q ∈ F, IsOpen (O q) := fun q hq ↦
      ((hρ_cont q hq).mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
    let U : Set ℂ := ball (0 : ℂ) R \ ⋃ q ∈ F, D q
    have hU_open : IsOpen U := isOpen_ball.sdiff (isClosed_biUnion_finset hD_closed)
    have hcl_sub : closure U ⊆ closedBall (0 : ℂ) R \ ⋃ q ∈ F, O q := fun z hzcl ↦
      ⟨closure_minimal (Set.sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall hzcl,
        fun hmem ↦ by
          obtain ⟨q, hqF, hzO⟩ := Set.mem_iUnion₂.mp hmem
          have hdisj : Disjoint U (O q) := Set.disjoint_left.mpr fun w hwU hwO ↦
            hwU.2 (Set.mem_iUnion₂.mpr ⟨q, hqF, hwO.1, hwO.2.le⟩)
          exact Set.disjoint_left.mp (hdisj.closure_left (hO_open q hqF)) hzcl hzO⟩
    have hcl_ball : closure U ⊆ ball (0 : ℂ) 1 := fun z hzcl ↦
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hcl_sub hzcl).1).trans_lt hR_lt1)
    have hH_diff_cl : DiffContOnCl ℂ H U := by
      have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1 \ ⋃ q ∈ F, O q) :=
        DifferentiableOn.div (f.2.mono Set.sdiff_subset) ((hBF_diff.pow N₂).mono Set.sdiff_subset)
          fun z hz ↦ pow_ne_zero N₂ (by
            rw [← norm_ne_zero_iff, hBF_norm]; refine (Finset.prod_pos fun q hqF ↦ ?_).ne'
            by_contra hle; push Not at hle
            exact hz.2 (Set.mem_iUnion₂.mpr ⟨q, hqF, hz.1, by linarith⟩))
      have hsub_dom : closure U ⊆ ball (0 : ℂ) 1 \ ⋃ q ∈ F, O q :=
        fun z hzcl ↦ ⟨hcl_ball hzcl, (hcl_sub hzcl).2⟩
      exact ⟨hH_diff.mono (subset_closure.trans hsub_dom), hH_diff.continuousOn.mono hsub_dom⟩
    have hz₀_U : z₀ ∈ U := ⟨mem_ball_zero_iff.mpr hR_gt,
      fun hmem ↦ by obtain ⟨q, hqF, _, hle⟩ := Set.mem_iUnion₂.mp hmem; linarith [hz₀_out q hqF]⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset Set.sdiff_subset) hH_diff_cl (fun w hw ↦ ?_) (subset_closure hz₀_U)
    have hw_cl := hw.1; have hw_notU : w ∉ U := by have h := hw.2; rwa [hU_open.interior_eq] at h
    have hw_ball := hcl_ball hw_cl
    by_cases hw_in_ball : w ∈ ball (0 : ℂ) R
    · obtain ⟨p, hpF, _, hp_le⟩ := Set.mem_iUnion₂.mp
        (by by_contra hnot; exact hw_notU ⟨hw_in_ball, hnot⟩ : w ∈ ⋃ q ∈ F, D q)
      have hp_ge : 1 / 20 ≤ ρ w (wc p) := by
        by_contra hlt; push Not at hlt
        exact (hcl_sub hw_cl).2 (Set.mem_iUnion₂.mpr ⟨p, hpF, hw_ball, hlt⟩)
      have hB_ge : blaschkeDisjointLower ≤ ‖BF w‖ := hBF_norm w ▸
        blaschkeDisjointLower_le_prod_pseudoHyperbolicExpr hF_valid hF_disj hpF hw_ball
          (le_antisymm hp_le hp_ge)
      have hfw_lt : ‖bcfZeroExtend f.1 w‖ < blaschkeDisjointLower ^ N₂ := by
        rw [bcfZeroExtend_of_mem f.1 hw_ball]
        exact hF_lt p hpF w (closedBall_pseudoHyperbolic_subset_dyadicCellTop
          (hF_valid p hpF).1 (hF_valid p hpF).2 hw_ball hp_le)
      have hBN_pos : 0 < ‖BF w‖ ^ N₂ := pow_pos (lt_of_lt_of_le blaschkeDisjointLower_pos hB_ge) N₂
      have : ‖bcfZeroExtend f.1 w‖ ≤ ‖BF w‖ ^ N₂ :=
        hfw_lt.le.trans (pow_le_pow_left₀ blaschkeDisjointLower_pos.le hB_ge N₂)
      dsimp only [H]; rw [norm_div, norm_pow, div_le_iff₀ hBN_pos]; nlinarith
    · have hBN_ge : 1 / (1 + ε) ≤ ‖BF w‖ ^ N₂ := hR_ge w (le_antisymm
        (mem_closedBall_zero_iff.mp (hcl_sub hw_cl).1)
        (not_lt.mp (by simpa [mem_ball_zero_iff] using hw_in_ball)))
      dsimp only [H]; rw [norm_div, norm_pow, div_le_iff₀ (lt_of_lt_of_le (by positivity) hBN_ge)]
      calc ‖bcfZeroExtend f.1 w‖ ≤ 1 := (norm_bcfZeroExtend_le_norm f w).trans hf
        _ = (1 + ε) * (1 / (1 + ε)) := by field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
        _ ≤ (1 + ε) * ‖BF w‖ ^ N₂ := mul_le_mul_of_nonneg_left hBN_ge (by linarith)
  have hprod_pos : 0 < ∏ q ∈ F, ρ z₀ (wc q) :=
    Finset.prod_pos fun q hq ↦ lt_trans (by norm_num) (hz₀_out q hq)
  dsimp only [H] at hHz₀_le; rwa [norm_div, norm_pow, hBF_norm, bcfZeroExtend_of_mem f.1 hz₀,
    div_le_one (pow_pos hprod_pos N₂)] at hHz₀_le

/-- **Maximum Modulus Principle dyadic packing lemma**: if $\|f\| \le 1$, $\beta \in (0, 1/4]$,
$\|f(z_0)\| \ge \beta$ at some $z_0 \in T(n_0, k_0)$, and $\|f\| < \beta^{\mathrm{mPack}}$ on
every cell of a pairwise disjoint family $F$ of proper subboxes of $(n_0, k_0)$, then
$\sum_{q \in F} 2^{-q_1} \le \frac{1}{2} 2^{-n_0}$. -/
theorem sum_dyadic_le_half_of_sup_lt_pow
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) {n₀ k₀ : ℕ} (_hk₀ : k₀ < 2 ^ n₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ dyadicCellTop n₀ k₀) (hfz₀ : β ≤ ‖f.1 ⟨z₀, hz₀.1⟩‖)
    {F : Finset (ℕ × ℕ)} (hF_sub : ∀ q ∈ F, cellSub q (n₀, k₀) ∧ n₀ < q.1 ∧ q.2 < 2 ^ q.1)
    (hF_disj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬cellSub a b ∧ ¬cellSub b a)
    (hF_lt : ∀ q ∈ F, ∀ z (hz : z ∈ dyadicCellTop q.1 q.2), ‖f.1 ⟨z, hz.1⟩‖ < β ^ mPack) :
    ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n₀ := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | _
  · simp
  have hlog_gt1 : 1 < Real.log (1 / β) := by
    have he4 : Real.exp 1 < 1 / β := lt_of_lt_of_le
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4))
      ((le_div_iff₀ hβ0).mpr (by linarith))
    simpa using Real.log_lt_log (Real.exp_pos 1) he4
  let N₂ : ℕ := Nat.floor (1600 * Real.log (1 / β)) + 1
  have hN₂_gt : 1600 * Real.log (1 / β) < (N₂ : ℝ) := by
    dsimp only [N₂]; push_cast; exact Nat.lt_floor_add_one _
  have hN₂_le : (N₂ : ℝ) ≤ 1601 * Real.log (1 / β) := by
    dsimp only [N₂]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 1600 * Real.log (1 / β))]
  have hδ_ge : Real.exp (-53) ≤ blaschkeDisjointLower := by
    rw [blaschkeDisjointLower_def]
    have h20 : (20 : ℝ) ≤ Real.exp 5 := calc
      (20 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (-53) = Real.exp (-5) * Real.exp (-48) := by rw [← Real.exp_add]; norm_num
      _ ≤ (1 / 20 : ℝ) * Real.exp (-48) := mul_le_mul_of_nonneg_right
          (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h20) (Real.exp_pos _).le
  have hpow_le : β ^ mPack ≤ blaschkeDisjointLower ^ N₂ := by
    have h1 : β ^ mPack = Real.exp (-(mPack : ℝ) * Real.log (1 / β)) := by
      rw [← Real.exp_log (pow_pos hβ0 mPack), Real.log_pow, Real.log_div one_ne_zero hβ0.ne',
        Real.log_one, zero_sub]; congr 1; ring
    have h2 : Real.exp (-53 * (N₂ : ℝ)) ≤ blaschkeDisjointLower ^ N₂ :=
      (show Real.exp (-53 * (N₂ : ℝ)) = Real.exp (-53) ^ N₂ by
        rw [← Real.exp_nat_mul]; ring_nf) ▸ pow_le_pow_left₀ (Real.exp_pos _).le hδ_ge N₂
    have hexp : -(mPack : ℝ) * Real.log (1 / β) ≤ -53 * (N₂ : ℝ) := by
      rw [mPack_def]; push_cast; nlinarith
    exact (h1.symm ▸ Real.exp_le_exp.mpr hexp).trans h2
  have hz₀_out : ∀ q ∈ F, 1 / 20 < TauCeti.pseudoHyperbolicExpr z₀ (dyadicCellCenter q.1 q.2) := by
    intro q hq; by_contra hle; push Not at hle; have hqgt := (hF_sub q hq).2.1
    have hz₀q := closedBall_pseudoHyperbolic_subset_dyadicCellTop (by omega)
      (hF_sub q hq).2.2 hz₀.1 hle
    have := (mem_dyadicCellTop_iff.mp hz₀).2.1; have := (mem_dyadicCellTop_iff.mp hz₀q).2.1; omega
  have hprod_ge := hfz₀.trans (norm_le_prod_pow_of_disjoint_lt hf
    (fun q hq ↦ ⟨by have := (hF_sub q hq).2.1; omega, (hF_sub q hq).2.2⟩) hF_disj
    (fun q hq z hz ↦ (hF_lt q hq z hz).trans_le hpow_le) hz₀.1 hz₀_out)
  let ρq : ℕ × ℕ → ℝ := fun q ↦ TauCeti.pseudoHyperbolicExpr z₀ (dyadicCellCenter q.1 q.2)
  have hprod_pos : ∀ q ∈ F, 0 < ρq q := fun q hq ↦ lt_trans (by norm_num) (hz₀_out q hq)
  have hlog_sum : ∑ q ∈ F, (1 - ρq q ^ 2) ≤ 2 * Real.log (1 / β) / (N₂ : ℝ) := by
    have hsum1 : ∑ q ∈ F, (1 - ρq q ^ 2) ≤ 2 * ∑ q ∈ F, (-Real.log (ρq q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
      have h1 := Real.log_le_sub_one_of_pos (pow_pos (hprod_pos q hq) 2)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlog_prod : ∑ q ∈ F, (-Real.log (ρq q)) ≤ Real.log (1 / β) / (N₂ : ℝ) := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun q hq ↦ (hprod_pos q hq).ne')]
      have h1 := Real.log_le_log hβ0 hprod_ge; rw [Real.log_pow] at h1
      rw [Real.log_div one_ne_zero hβ0.ne', Real.log_one, zero_sub,
        le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_prod (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_div_assoc] at hmul; exact hsum1.trans hmul
  have hgeom_sum :
      (1 / 400 : ℝ) * ((∑ q ∈ F, (1 / 2 : ℝ) ^ q.1) / (1 / 2 : ℝ) ^ n₀) ≤
        ∑ q ∈ F, (1 - ρq q ^ 2) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq ↦ one_sub_pseudoHyperbolicExpr_sq_ge_of_dyadicSub hz₀
      (hF_sub q hq).1 (hF_sub q hq).2.1 (hF_sub q hq).2.2
  have : 2 * Real.log (1 / β) / (N₂ : ℝ) ≤ 1 / 800 :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (by linarith)
  exact (div_le_iff₀ (by positivity)).mp (by linarith)
end MMPPacking
section StoppingTreeAndCarleson
/-- Decidability of the dyadic descendant relation `Complex.cellSub`. -/
instance instDecidableCellSub (p q : ℕ × ℕ) : Decidable (cellSub p q) :=
  decidable_of_iff (q.1 ≤ p.1 ∧ p.2 / 2 ^ (p.1 - q.1) = q.2) (cellSub_iff p q).symm
private lemma dyadicSub_refl_aux (p : ℕ × ℕ) : cellSub p p := by rw [cellSub_iff]; simp
private lemma dyadicSub_trans_aux {p q r : ℕ × ℕ} (hpq : cellSub p q) (hqr : cellSub q r) :
    cellSub p r := by
  rw [cellSub_iff] at hpq hqr ⊢; exact ⟨hqr.1.trans hpq.1, by
    rw [show p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      hpq.2, hqr.2]⟩
private lemma dyadicSub_eq_of_fst_eq {p q : ℕ × ℕ} (hpq : cellSub p q) (h1 : p.1 = q.1) :
    p = q := by
  have hd := ((cellSub_iff p q).mp hpq).2; rw [h1, Nat.sub_self, pow_zero, Nat.div_one] at hd
  exact Prod.ext h1 hd
/-- Finite set of all valid dyadic cells $(n, k)$ with $n \le N$ and $k < 2^n$. -/
def dyadicCellsUpTo (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).biUnion fun n ↦
    (Finset.range (2 ^ n)).map ⟨fun k ↦ (n, k), fun _ _ h ↦ congrArg Prod.snd h⟩
/-- Membership characterization for `Complex.dyadicCellsUpTo`. -/
@[simp] theorem mem_dyadicCellsUpTo_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ dyadicCellsUpTo N ↔ p.1 ≤ N ∧ p.2 < 2 ^ p.1 := by
  rcases p with ⟨n, k⟩; simp only [dyadicCellsUpTo, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_map]
  exact ⟨fun ⟨_, hm, _, hj, heq⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨by omega, hj⟩,
    fun ⟨hn, hk⟩ ↦ ⟨n, Nat.lt_succ_iff.mpr hn, k, hk, rfl⟩⟩
/-- Alternating dyadic stopping-time indicator `cellInside f β n k`: at generation $0$ (or when
the parent is inside), a cell stays inside iff $\|f\| < \beta$ on $T(n, k)$; when the parent is
outside, a cell re-enters iff $\|f\| < \beta^{\mathrm{mPack}}$ on $T(n, k)$. -/
noncomputable def cellInside (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) : ℕ → ℕ → Bool
  | 0, k => by classical exact decide (¬∃ (z : ℂ) (hz : z ∈ dyadicCellTop 0 k), β ≤ ‖f.1 ⟨z, hz.1⟩‖)
  | n + 1, k => by
    classical
    exact if cellInside f β n (k / 2) then
      decide (¬∃ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), β ≤ ‖f.1 ⟨z, hz.1⟩‖)
    else decide (∀ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), ‖f.1 ⟨z, hz.1⟩‖ < β ^ mPack)
/-- Generation-$0$ characterization of `Complex.cellInside`. -/
theorem cellInside_zero_eq_true_iff (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (k : ℕ) :
    cellInside f β 0 k = true ↔
      ∀ (z : ℂ) (hz : z ∈ dyadicCellTop 0 k), ‖f.1 ⟨z, hz.1⟩‖ < β := by
  classical
  change decide (¬∃ (z : ℂ) (hz : z ∈ dyadicCellTop 0 k), β ≤ ‖f.1 ⟨z, hz.1⟩‖) = true ↔ _
  rw [decide_eq_true_eq]; push Not; rfl
/-- Successor-generation characterization of `Complex.cellInside`. -/
theorem cellInside_succ_eq_true_iff (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (n k : ℕ) :
    cellInside f β (n + 1) k = true ↔
      if cellInside f β n (k / 2) = true then
        ∀ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), ‖f.1 ⟨z, hz.1⟩‖ < β
      else ∀ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), ‖f.1 ⟨z, hz.1⟩‖ < β ^ mPack := by
  classical
  change (if cellInside f β n (k / 2) then
      decide (¬∃ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), β ≤ ‖f.1 ⟨z, hz.1⟩‖)
    else decide (∀ (z : ℂ) (hz : z ∈ dyadicCellTop (n + 1) k), ‖f.1 ⟨z, hz.1⟩‖ < β ^ mPack)) =
    true ↔ _
  cases hpar : cellInside f β n (k / 2)
  · simp [decide_eq_true_eq]
  · simp only [↓reduceIte, decide_eq_true_eq]; push Not; rfl
/-- Finite set of inside dyadic cells up to depth $N$ for `(f, β)`. -/
noncomputable def contourInsideCells (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (N : ℕ) :
    Finset (ℕ × ℕ) := (dyadicCellsUpTo N).filter fun p ↦ cellInside f β p.1 p.2 = true
/-- Membership characterization for `Complex.contourInsideCells`. -/
@[simp] theorem mem_contourInsideCells_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ}
    {p : ℕ × ℕ} : p ∈ contourInsideCells f β N ↔
      p.1 ≤ N ∧ p.2 < 2 ^ p.1 ∧ cellInside f β p.1 p.2 = true := by
  simp [contourInsideCells, and_assoc]
/-- Every point in an inside cell satisfies $\|f(z)\| < \beta$. -/
theorem norm_lt_of_mem_contourInsideCells {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ contourInsideCells f β N)
    {z : ℂ} (hz : z ∈ dyadicCellTop p.1 p.2) : ‖f.1 ⟨z, hz.1⟩‖ < β := by
  have htr : cellInside f β p.1 p.2 = true := (mem_contourInsideCells_iff.mp hp).2.2
  rcases p with ⟨n, k⟩; cases n with
  | zero => exact (cellInside_zero_eq_true_iff f β k).mp htr z hz
  | succ m =>
    have hsucc := (cellInside_succ_eq_true_iff f β m k).mp htr
    cases hpar : cellInside f β m (k / 2) <;>
      simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hsucc
    · exact (hsucc z hz).trans_le ((pow_le_pow_of_le_one hβ0.le hβ1
        (by have := two_le_mPack; omega : 1 ≤ mPack)).trans_eq (pow_one β))
    · exact hsucc z hz
/-- Every valid cell up to depth $N$ outside `Complex.contourInsideCells` contains a point with
$\beta^{\mathrm{mPack}} \le \|f(z)\|$. -/
theorem exists_norm_ge_pow_of_not_mem_contourInsideCells
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {N n k : ℕ} (hn : n ≤ N) (hk : k < 2 ^ n) (hnot : (n, k) ∉ contourInsideCells f β N) :
    ∃ (z : ℂ) (hz : z ∈ dyadicCellTop n k), β ^ mPack ≤ ‖f.1 ⟨z, hz.1⟩‖ := by
  have hfalse : cellInside f β n k ≠ true := fun htr ↦
    hnot (mem_contourInsideCells_iff.mpr ⟨hn, hk, htr⟩)
  have hpow : β ^ mPack ≤ β := (pow_le_pow_of_le_one hβ0.le hβ1
    (by have := two_le_mPack; omega : 1 ≤ mPack)).trans_eq (pow_one β)
  cases n with
  | zero =>
    simp only [ne_eq, cellInside_zero_eq_true_iff, not_forall, not_lt] at hfalse
    obtain ⟨z, hz, hge⟩ := hfalse; exact ⟨z, hz, hpow.trans hge⟩
  | succ m =>
    simp only [ne_eq, cellInside_succ_eq_true_iff] at hfalse
    cases hpar : cellInside f β m (k / 2) <;>
      simp only [hpar, Bool.false_eq_true, ↓reduceIte, not_forall, not_lt] at hfalse <;>
      obtain ⟨z, hz, hge⟩ := hfalse
    · exact ⟨z, hz, hge⟩
    · exact ⟨z, hz, hpow.trans hge⟩
/-- Adjacency relation on dyadic cells matching smooth-bump overlap (same generation or differing
by $1$, within angular distance $\le 1$ modulo $2^n$). -/
def dyadicCellsAdjacent (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 ∨ (q.2 + 1) % 2 ^ p.1 = p.2)) ∨
  (p.1 = q.1 + 1 ∧
    (p.2 / 2 = q.2 ∨ (p.2 / 2 + 1) % 2 ^ q.1 = q.2 ∨ (q.2 + 1) % 2 ^ q.1 = p.2 / 2)) ∨
  (q.1 = p.1 + 1 ∧
    (q.2 / 2 = p.2 ∨ (q.2 / 2 + 1) % 2 ^ p.1 = p.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 / 2))
/-- Explicit propositional formula for `Complex.dyadicCellsAdjacent`. -/
theorem dyadicCellsAdjacent_iff (p q : ℕ × ℕ) :
    dyadicCellsAdjacent p q ↔
      (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 ∨ (q.2 + 1) % 2 ^ p.1 = p.2)) ∨
      (p.1 = q.1 + 1 ∧
        (p.2 / 2 = q.2 ∨ (p.2 / 2 + 1) % 2 ^ q.1 = q.2 ∨ (q.2 + 1) % 2 ^ q.1 = p.2 / 2)) ∨
      (q.1 = p.1 + 1 ∧
        (q.2 / 2 = p.2 ∨ (q.2 / 2 + 1) % 2 ^ p.1 = p.2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 / 2)) := Iff.rfl
/-- Decidability of `Complex.dyadicCellsAdjacent`. -/
instance instDecidableDyadicCellsAdjacent (p q : ℕ × ℕ) : Decidable (dyadicCellsAdjacent p q) :=
  decidable_of_iff _ (dyadicCellsAdjacent_iff p q).symm
/-- Symmetry of `Complex.dyadicCellsAdjacent`. -/
theorem dyadicCellsAdjacent_symm {p q : ℕ × ℕ} (h : dyadicCellsAdjacent p q) :
    dyadicCellsAdjacent q p := by
  rw [dyadicCellsAdjacent_iff] at h ⊢; rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2.symm⟩
  · exact Or.inl ⟨h1.symm, Or.inr (Or.inr (h1 ▸ h2))⟩
  · exact Or.inl ⟨h1.symm, Or.inr (Or.inl (h1 ▸ h2))⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
/-- Boundary cells of the stopping-time contour up to depth $N$: inside rim cells at depth $N$
together with all cells adjacent to a cell of opposite inside/outside status. -/
noncomputable def contourBoundaryCells (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (N : ℕ) :
    Finset (ℕ × ℕ) :=
  (dyadicCellsUpTo N).filter fun p ↦ (p.1 = N ∧ cellInside f β p.1 p.2 = true) ∨
    ∃ q ∈ dyadicCellsUpTo N,
      dyadicCellsAdjacent p q ∧ cellInside f β p.1 p.2 ≠ cellInside f β q.1 q.2
/-- Membership characterization for `Complex.contourBoundaryCells`. -/
theorem mem_contourBoundaryCells_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ}
    {p : ℕ × ℕ} : p ∈ contourBoundaryCells f β N ↔ p ∈ dyadicCellsUpTo N ∧
      ((p.1 = N ∧ cellInside f β p.1 p.2 = true) ∨ ∃ q ∈ dyadicCellsUpTo N,
        dyadicCellsAdjacent p q ∧ cellInside f β p.1 p.2 ≠ cellInside f β q.1 q.2) := by
  simp [contourBoundaryCells]
/-- Any valid cell adjacent to another valid cell of opposite `cellInside` status belongs to
`Complex.contourBoundaryCells`. -/
theorem mem_contourBoundaryCells_of_adjacent_ne {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ}
    {N : ℕ} {p q : ℕ × ℕ} (hp : p ∈ dyadicCellsUpTo N) (hq : q ∈ dyadicCellsUpTo N)
    (hadj : dyadicCellsAdjacent p q) (hne : cellInside f β p.1 p.2 ≠ cellInside f β q.1 q.2) :
    p ∈ contourBoundaryCells f β N :=
  mem_contourBoundaryCells_iff.mpr ⟨hp, Or.inr ⟨q, hq, hadj, hne⟩⟩
/-- Any inside cell at the outer rim $n = N$ belongs to `Complex.contourBoundaryCells`. -/
theorem mem_contourBoundaryCells_of_rim {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ}
    {p : ℕ × ℕ} (hp : p ∈ contourInsideCells f β N) (hN : p.1 = N) :
    p ∈ contourBoundaryCells f β N := by
  have h := mem_contourInsideCells_iff.mp hp
  exact mem_contourBoundaryCells_iff.mpr
    ⟨mem_dyadicCellsUpTo_iff.mpr ⟨h.1, h.2.1⟩, Or.inl ⟨hN, h.2.2⟩⟩

private def dyadicAnc (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (t, p.2 / 2 ^ (p.1 - t))
private lemma dyadicSub_dyadicAnc {t : ℕ} {p : ℕ × ℕ} (ht : t ≤ p.1) :
    cellSub p (dyadicAnc t p) := (cellSub_iff _ _).mpr ⟨ht, rfl⟩
private lemma dyadicAnc_valid {t : ℕ} {p : ℕ × ℕ} (ht : t ≤ p.1) (hp : p.2 < 2 ^ p.1) :
    (dyadicAnc t p).2 < 2 ^ t := by
  dsimp only [dyadicAnc]
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (p.1 - t)), ← pow_add, Nat.add_sub_cancel' ht]
  exact hp
private lemma dyadicAnc_sub_of_sub {t : ℕ} {p q : ℕ × ℕ} (hq : q.1 ≤ t) (ht : t ≤ p.1)
    (hsub : cellSub p q) : cellSub (dyadicAnc t p) q := by
  rw [cellSub_iff] at hsub ⊢; exact ⟨hq, by
    dsimp only [dyadicAnc]
    rw [Nat.div_div_eq_div_mul, ← pow_add, show p.1 - t + (t - q.1) = p.1 - q.1 by omega, hsub.2]⟩
private lemma dyadicAnc_eq_of_sub {p q : ℕ × ℕ} (hsub : cellSub p q) : dyadicAnc q.1 p = q :=
  Prod.ext rfl ((cellSub_iff p q).mp hsub).2
private lemma dyadicAnc_parent {t : ℕ} {p : ℕ × ℕ} (ht : 1 ≤ t) (htp : t ≤ p.1) :
    ((dyadicAnc t p).1 - 1, (dyadicAnc t p).2 / 2) = dyadicAnc (t - 1) p :=
  Prod.ext rfl (by
    dsimp only [dyadicAnc]
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show p.1 - t + 1 = p.1 - (t - 1) by omega])
private def isFlipCell (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ cellInside f β p.1 p.2 ≠ cellInside f β (p.1 - 1) (p.2 / 2)
private noncomputable def strictFlipsBelow (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (β : ℝ) (N : ℕ)
    (p : ℕ × ℕ) : Finset (ℕ × ℕ) := by
  classical exact (dyadicCellsUpTo N).filter fun q ↦ cellSub q p ∧ p.1 < q.1 ∧ isFlipCell f β q
private lemma mem_strictFlipsBelow_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ}
    {p q : ℕ × ℕ} : q ∈ strictFlipsBelow f β N p ↔
      q ∈ dyadicCellsUpTo N ∧ cellSub q p ∧ p.1 < q.1 ∧ isFlipCell f β q := by
  classical simp [strictFlipsBelow]
private lemma cellInside_eq_along_no_flip {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ}
    {p r : ℕ × ℕ} (hsub : cellSub r p) (hgt : p.1 < r.1)
    (hno : ∀ t, p.1 < t → t < r.1 → ¬isFlipCell f β (dyadicAnc t r)) :
    cellInside f β (r.1 - 1) (r.2 / 2) = cellInside f β p.1 p.2 := by
  have hstep : ∀ d : ℕ, p.1 + d < r.1 →
      cellInside f β (p.1 + d) (dyadicAnc (p.1 + d) r).2 = cellInside f β p.1 p.2 := fun d ↦ by
    induction d with
    | zero =>
      intro _; have h2 := congrArg Prod.snd (dyadicAnc_eq_of_sub hsub)
      simpa using congrArg (cellInside f β p.1) h2
    | succ k ih =>
      intro hk; have hnot := hno (p.1 + (k + 1)) (by omega) hk
      dsimp only [isFlipCell, dyadicAnc] at hnot; push Not at hnot; have heq := hnot (by omega)
      have hdiv : r.2 / 2 ^ (r.1 - (p.1 + (k + 1))) / 2 = r.2 / 2 ^ (r.1 - (p.1 + k)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ,
          show r.1 - (p.1 + (k + 1)) + 1 = r.1 - (p.1 + k) by omega]
      rw [show p.1 + (k + 1) - 1 = p.1 + k by omega, hdiv] at heq; exact heq.trans (ih (by omega))
  have hfinal := hstep (r.1 - 1 - p.1) (by omega)
  rw [show p.1 + (r.1 - 1 - p.1) = r.1 - 1 by omega] at hfinal
  simpa [dyadicAnc, show r.1 - (r.1 - 1) = 1 by omega] using hfinal
private lemma flip_decomp {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ} {p : ℕ × ℕ} :
    let F := strictFlipsBelow f β N p; let M := F.filter fun r ↦ ∀ q ∈ F, cellSub r q → r = q
    (∀ r ∈ M, cellSub r p ∧ p.1 < r.1 ∧ r.2 < 2 ^ r.1 ∧
      cellInside f β (r.1 - 1) (r.2 / 2) = cellInside f β p.1 p.2 ∧
      cellInside f β r.1 r.2 ≠ cellInside f β p.1 p.2) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬cellSub a b ∧ ¬cellSub b a) ∧
    ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1 ≤
      ∑ r ∈ M, ((1 / 2 : ℝ) ^ r.1 + ∑ q ∈ strictFlipsBelow f β N r, (1 / 2 : ℝ) ^ q.1) := by
  classical
  intro F M
  have hM_props : ∀ r ∈ M, cellSub r p ∧ p.1 < r.1 ∧ r.2 < 2 ^ r.1 ∧
      cellInside f β (r.1 - 1) (r.2 / 2) = cellInside f β p.1 p.2 ∧
      cellInside f β r.1 r.2 ≠ cellInside f β p.1 p.2 := fun r hrM ↦ by
    have hrf := Finset.mem_filter.mp hrM; have hrF := mem_strictFlipsBelow_iff.mp hrf.1
    have hrU := mem_dyadicCellsUpTo_iff.mp hrF.1
    have hpar_eq := cellInside_eq_along_no_flip hrF.2.1 hrF.2.2.1 fun t hpt htr hflip ↦ by
      have hancF : dyadicAnc t r ∈ F := mem_strictFlipsBelow_iff.mpr
        ⟨mem_dyadicCellsUpTo_iff.mpr
          ⟨by dsimp only [dyadicAnc]; omega, dyadicAnc_valid htr.le hrU.2⟩,
          dyadicAnc_sub_of_sub hpt.le htr.le hrF.2.1, hpt, hflip⟩
      have h1 := congrArg Prod.fst (hrf.2 (dyadicAnc t r) hancF (dyadicSub_dyadicAnc htr.le))
      dsimp only [dyadicAnc] at h1; omega
    exact ⟨hrF.2.1, hrF.2.2.1, hrU.2, hpar_eq, hpar_eq ▸ hrF.2.2.2.2⟩
  have hM_disj : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬cellSub a b ∧ ¬cellSub b a := fun a ha b hb hab ↦
    ⟨fun h ↦ hab ((Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1 h),
      fun h ↦ hab ((Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1 h).symm⟩
  have hF_cov : F ⊆ M.biUnion fun r ↦ insert r (strictFlipsBelow f β N r) := fun q hqF ↦ by
    obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (F.filter fun r ↦ cellSub q r) Prod.fst
      ⟨q, Finset.mem_filter.mpr ⟨hqF, dyadicSub_refl_aux q⟩⟩
    rw [Finset.mem_filter] at hr_mem
    have hrM : r ∈ M := Finset.mem_filter.mpr ⟨hr_mem.1, fun s hs hrs ↦ dyadicSub_eq_of_fst_eq hrs
      (le_antisymm (hr_min s (Finset.mem_filter.mpr ⟨hs, dyadicSub_trans_aux hr_mem.2 hrs⟩))
        ((cellSub_iff r s).mp hrs).1)⟩
    refine Finset.mem_biUnion.mpr ⟨r, hrM, ?_⟩
    by_cases hqr : q = r
    · rw [hqr]; exact Finset.mem_insert_self r _
    · have hq_info := mem_strictFlipsBelow_iff.mp hqF
      have hlt : r.1 < q.1 := lt_of_le_of_ne ((cellSub_iff q r).mp hr_mem.2).1
        fun heq ↦ hqr (dyadicSub_eq_of_fst_eq hr_mem.2 heq.symm)
      exact Finset.mem_insert_of_mem
        (mem_strictFlipsBelow_iff.mpr ⟨hq_info.1, hr_mem.2, hlt, hq_info.2.2.2⟩)
  refine ⟨hM_props, hM_disj, ?_⟩
  calc ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1
      ≤ ∑ q ∈ M.biUnion (fun r ↦ insert r (strictFlipsBelow f β N r)), (1 / 2 : ℝ) ^ q.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_cov fun _ _ _ ↦ by positivity
    _ ≤ ∑ r ∈ M, ∑ q ∈ insert r (strictFlipsBelow f β N r), (1 / 2 : ℝ) ^ q.1 :=
        sum_biUnion_le_nonneg fun _ _ _ _ ↦ by positivity
    _ = ∑ r ∈ M, ((1 / 2 : ℝ) ^ r.1 + ∑ q ∈ strictFlipsBelow f β N r, (1 / 2 : ℝ) ^ q.1) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_insert fun hm ↦ by
          have := (mem_strictFlipsBelow_iff.mp hm).2.2.1; omega
private lemma sum_strictFlipsBelow_le {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (N : ℕ) :
    ∀ d : ℕ, ∀ p : ℕ × ℕ, N - p.1 ≤ d → p.2 < 2 ^ p.1 →
      (cellInside f β p.1 p.2 = false →
        (∃ (z : ℂ) (hz : z ∈ dyadicCellTop p.1 p.2), β ≤ ‖f.1 ⟨z, hz.1⟩‖) →
        ∑ q ∈ strictFlipsBelow f β N p, (1 / 2 : ℝ) ^ q.1 ≤ 2 * (1 / 2 : ℝ) ^ p.1) ∧
      (cellInside f β p.1 p.2 = true →
        ∑ q ∈ strictFlipsBelow f β N p, (1 / 2 : ℝ) ^ q.1 ≤ 3 * (1 / 2 : ℝ) ^ p.1) ∧
      (∑ q ∈ strictFlipsBelow f β N p, (1 / 2 : ℝ) ^ q.1 ≤ 4 * (1 / 2 : ℝ) ^ p.1) := by
  classical
  intro d; induction d with
  | zero =>
    intro p hp _; have hemp : strictFlipsBelow f β N p = ∅ := by
      ext q; simp only [mem_strictFlipsBelow_iff, mem_dyadicCellsUpTo_iff, Finset.notMem_empty,
        iff_false]; rintro ⟨⟨hqN, _⟩, _, hgt, _⟩; omega
    rw [hemp, Finset.sum_empty]
    exact ⟨fun _ _ ↦ by positivity, fun _ ↦ by positivity, by positivity⟩
  | succ k ih =>
    intro p hpk hpv; have hdec := flip_decomp (f := f) (β := β) (N := N) (p := p)
    set F := strictFlipsBelow f β N p; set M := F.filter fun r ↦ ∀ q ∈ F, cellSub r q → r = q
    have hM_le1 : ∑ r ∈ M, (1 / 2 : ℝ) ^ r.1 ≤ (1 / 2 : ℝ) ^ p.1 :=
      dyadic_disjoint_sum_le (fun r hr ↦ (hdec.1 r hr).1)
        (fun a ha b hb hab ↦ by by_contra hne; exact (hdec.2.1 a ha b hb hne).1 hab)
    have hfalse_tr : cellInside f β p.1 p.2 = false → ∀ r ∈ M, cellInside f β r.1 r.2 = true :=
      fun hp_f r hrM ↦ by
        cases hval : cellInside f β r.1 r.2
        · exact absurd (hval.trans hp_f.symm) (hdec.1 r hrM).2.2.2.2
        · rfl
    have htrue : cellInside f β p.1 p.2 = true →
        ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1 ≤ 3 * (1 / 2 : ℝ) ^ p.1 := fun hp_true ↦ calc
      ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1 ≤ 3 * ∑ r ∈ M, (1 / 2 : ℝ) ^ r.1 := by
        rw [Finset.mul_sum]; exact hdec.2.2.trans (Finset.sum_le_sum fun r hrM ↦ by
          have hrp := hdec.1 r hrM
          have hr_f : cellInside f β r.1 r.2 = false := by
            cases hval : cellInside f β r.1 r.2
            · rfl
            · exact absurd (hval.trans hp_true.symm) hrp.2.2.2.2
          have hex_z : ∃ (z : ℂ) (hz : z ∈ dyadicCellTop r.1 r.2), β ≤ ‖f.1 ⟨z, hz.1⟩‖ := by
            obtain ⟨m, hm⟩ : ∃ m, r.1 = m + 1 := ⟨r.1 - 1, by omega⟩
            have hpar_m : cellInside f β m (r.2 / 2) = true := by
              simpa [hm] using hrp.2.2.2.1.trans hp_true
            have hnot_t : cellInside f β (m + 1) r.2 ≠ true := by rw [← hm, hr_f]; decide
            simp only [ne_eq, cellInside_succ_eq_true_iff, hpar_m, ↓reduceIte, not_forall,
              not_lt] at hnot_t
            simpa [hm] using hnot_t
          linarith [(ih r (by omega) hrp.2.2.1).1 hr_f hex_z])
      _ ≤ 3 * (1 / 2 : ℝ) ^ p.1 := by linarith
    have h4 : cellInside f β p.1 p.2 = false →
        ∑ q ∈ F, (1 / 2 : ℝ) ^ q.1 ≤ 4 * ∑ r ∈ M, (1 / 2 : ℝ) ^ r.1 := fun hp_f ↦ by
      rw [Finset.mul_sum]; exact hdec.2.2.trans (Finset.sum_le_sum fun r hrM ↦ by
        have hrp := hdec.1 r hrM; linarith [(ih r (by omega) hrp.2.2.1).2.1 (hfalse_tr hp_f r hrM)])
    refine ⟨fun hp_f ⟨z₀, hz₀, hfz₀⟩ ↦ ?_, htrue, ?_⟩
    · have hM_lt : ∀ r ∈ M, ∀ z (hz : z ∈ dyadicCellTop r.1 r.2), ‖f.1 ⟨z, hz.1⟩‖ < β ^ mPack := by
        intro r hrM z hz; have hrp := hdec.1 r hrM
        obtain ⟨m, hm⟩ : ∃ m, r.1 = m + 1 := ⟨r.1 - 1, by omega⟩
        have hpar_m : cellInside f β m (r.2 / 2) = false := by
          simpa [hm] using hrp.2.2.2.1.trans hp_f
        have hsucc := (cellInside_succ_eq_true_iff f β m r.2).mp (hm ▸ hfalse_tr hp_f r hrM)
        simp only [hpar_m, Bool.false_eq_true, ↓reduceIte] at hsucc; exact hsucc z (hm ▸ hz)
      have hM_half := sum_dyadic_le_half_of_sup_lt_pow hf hβ0 hβ1 hpv hz₀ hfz₀
        (fun r hr ↦ ⟨(hdec.1 r hr).1, (hdec.1 r hr).2.1, (hdec.1 r hr).2.2.1⟩) hdec.2.1 hM_lt
      linarith [h4 hp_f]
    · cases hval : cellInside f β p.1 p.2
      · linarith [h4 hval]
      · linarith [htrue hval, show (0 : ℝ) < (1 / 2 : ℝ) ^ p.1 by positivity]
private lemma sum_pow_half_const_le {S : Finset (ℕ × ℕ)} {m k : ℕ}
    (h1 : ∀ x ∈ S, x.1 = m) (hc : S.card ≤ k) :
    ∑ x ∈ S, (1 / 2 : ℝ) ^ x.1 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ m := by
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
private def seamCore (N : ℕ) (w : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc w.1 N).biUnion fun m ↦ {(m, w.2 * 2 ^ (m - w.1)), (m, (w.2 + 1) * 2 ^ (m - w.1) - 1)}
private lemma sum_seamCore_le (N : ℕ) (w : ℕ × ℕ) :
    ∑ x ∈ seamCore N w, (1 / 2 : ℝ) ^ x.1 ≤ 4 * (1 / 2 : ℝ) ^ w.1 := by
  have h1 := sum_biUnion_le_nonneg (s := Finset.Icc w.1 N)
    (t := fun m ↦ ({(m, w.2 * 2 ^ (m - w.1)), (m, (w.2 + 1) * 2 ^ (m - w.1) - 1)} : Finset (ℕ × ℕ)))
    (g := fun x ↦ (1 / 2 : ℝ) ^ x.1) (fun _ _ _ _ ↦ by positivity)
  have h2 : ∑ m ∈ Finset.Icc w.1 N, ∑ x ∈ ({(m, w.2 * 2 ^ (m - w.1)),
      (m, (w.2 + 1) * 2 ^ (m - w.1) - 1)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ) ^ x.1 ≤
      2 * ∑ m ∈ Finset.Icc w.1 N, (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    simpa using sum_pow_half_const_le (m := m) (k := 2)
      (S := {(m, w.2 * 2 ^ (m - w.1)), (m, (w.2 + 1) * 2 ^ (m - w.1) - 1)})
      (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                     rcases hx with rfl | rfl <;> rfl)
      (by have := Finset.card_insert_le (m, w.2 * 2 ^ (m - w.1))
            {(m, (w.2 + 1) * 2 ^ (m - w.1) - 1)}; simp at this; omega)
  change ∑ x ∈ (Finset.Icc w.1 N).biUnion _, _ ≤ _; linarith [sum_pow_half_Icc_le w.1 N]
private def horizTri (m k : ℕ) : Finset (ℕ × ℕ) :=
  {(m, k), (m, (k + 1) % 2 ^ m), (m, (k + 2 ^ m - 1) % 2 ^ m)}
private lemma sum_horizTri_le (m k : ℕ) :
    ∑ y ∈ horizTri m k, (1 / 2 : ℝ) ^ y.1 ≤ 3 * (1 / 2 : ℝ) ^ m := by
  simpa using sum_pow_half_const_le (S := horizTri m k) (m := m) (k := 3) (fun y hy ↦ by
    simp only [horizTri, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> rfl) (card_triple_le _ _ _)
private lemma prev_mod_eq_of_next_mod {M a b : ℕ} (ha : a < M) (h : (a + 1) % M = b) :
    (b + M - 1) % M = a := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha) with hlt | heq
  · rw [Nat.succ_eq_add_one] at hlt; rw [Nat.mod_eq_of_lt hlt] at h
    rw [show b + M - 1 = a + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [Nat.succ_eq_add_one] at heq; rw [heq, Nat.mod_self] at h
    rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
private lemma mem_horizTri_of_rel {m a b : ℕ} (ha : a < 2 ^ m)
    (h : a = b ∨ (a + 1) % 2 ^ m = b ∨ (b + 1) % 2 ^ m = a) : (m, a) ∈ horizTri m b := by
  simp only [horizTri, Finset.mem_insert, Finset.mem_singleton]; rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Prod.ext rfl (prev_mod_eq_of_next_mod ha h).symm))
  · exact Or.inr (Or.inl (Prod.ext rfl h.symm))
private def adjBall (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  horizTri x.1 x.2 ∪ (if x.1 = 0 then ∅ else horizTri (x.1 - 1) (x.2 / 2)) ∪
    (horizTri x.1 x.2).biUnion fun y ↦ {(y.1 + 1, 2 * y.2), (y.1 + 1, 2 * y.2 + 1)}
private lemma sum_adjBall_le (x : ℕ × ℕ) :
    ∑ y ∈ adjBall x, (1 / 2 : ℝ) ^ y.1 ≤ 12 * (1 / 2 : ℝ) ^ x.1 := by
  let s0 := horizTri x.1 x.2
  let sUp : Finset (ℕ × ℕ) := if x.1 = 0 then ∅ else horizTri (x.1 - 1) (x.2 / 2)
  let sDn := s0.biUnion fun y ↦ {(y.1 + 1, 2 * y.2), (y.1 + 1, 2 * y.2 + 1)}
  have hs0 := sum_horizTri_le x.1 x.2
  have hsDn : ∑ y ∈ sDn, (1 / 2 : ℝ) ^ y.1 ≤ ∑ y ∈ s0, (1 / 2 : ℝ) ^ y.1 :=
    (sum_biUnion_le_nonneg (s := s0)
      (t := fun y : ℕ × ℕ ↦ ({(y.1 + 1, 2 * y.2), (y.1 + 1, 2 * y.2 + 1)} : Finset (ℕ × ℕ)))
      (g := fun y ↦ (1 / 2 : ℝ) ^ y.1) (fun _ _ _ _ ↦ by positivity)).trans
      (Finset.sum_le_sum fun (y : ℕ × ℕ) _ ↦ by
        rw [Finset.sum_pair (by intro h; simp at h), pow_succ]; ring_nf; exact le_rfl)
  have hsUp : ∑ y ∈ sUp, (1 / 2 : ℝ) ^ y.1 ≤ 6 * (1 / 2 : ℝ) ^ x.1 := by
    by_cases hx0 : x.1 = 0
    · simp only [sUp, hx0, ↓reduceIte, Finset.sum_empty]; positivity
    · have := sum_horizTri_le (x.1 - 1) (x.2 / 2)
      have : (1 / 2 : ℝ) ^ (x.1 - 1) = 2 * (1 / 2 : ℝ) ^ x.1 := by
        conv_rhs => rw [show x.1 = (x.1 - 1) + 1 by omega, pow_succ]
        ring
      simp only [sUp, hx0, ↓reduceIte]; linarith
  change ∑ y ∈ s0 ∪ sUp ∪ sDn, (1 / 2 : ℝ) ^ y.1 ≤ 12 * (1 / 2 : ℝ) ^ x.1
  linarith [sum_union_le_nonneg (s₁ := s0 ∪ sUp) (s₂ := sDn) (g := fun y ↦ (1 / 2 : ℝ) ^ y.1)
    (fun _ _ ↦ by positivity), sum_union_le_nonneg (s₁ := s0) (s₂ := sUp)
    (g := fun y ↦ (1 / 2 : ℝ) ^ y.1) (fun _ _ ↦ by positivity)]
private lemma mem_adjBall_of_adj {p q : ℕ × ℕ} (hp : p.2 < 2 ^ p.1)
    (h : dyadicCellsAdjacent p q) : p ∈ adjBall q := by
  dsimp only [adjBall]; rw [dyadicCellsAdjacent_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rcases p with ⟨pn, pk⟩; dsimp only at h1 h2 hp; subst h1; exact mem_horizTri_of_rel hp h2
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(q.1, p.2 / 2),
      mem_horizTri_of_rel
        (by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ, ← h1]; exact hp) h2, ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.mod_two_eq_zero_or_one p.2 with hmod | hmod
    · exact Or.inl (Prod.ext (by omega) (by omega))
    · exact Or.inr (Prod.ext (by omega) (by omega))
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    have hq0 : q.1 ≠ 0 := by omega
    simp only [hq0, ↓reduceIte]
    have hrel : p.2 = q.2 / 2 ∨ (p.2 + 1) % 2 ^ p.1 = q.2 / 2 ∨ (q.2 / 2 + 1) % 2 ^ p.1 = p.2 := by
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h2)
    rcases p with ⟨pn, pk⟩; dsimp only at *
    have hpn : pn = q.1 - 1 := by omega
    subst hpn; exact mem_horizTri_of_rel hp hrel
private def adjHalo (N : ℕ) (w : ℕ × ℕ) : Finset (ℕ × ℕ) := (seamCore N w).biUnion adjBall
private lemma sum_adjHalo_le (N : ℕ) (w : ℕ × ℕ) :
    ∑ y ∈ adjHalo N w, (1 / 2 : ℝ) ^ y.1 ≤ 48 * (1 / 2 : ℝ) ^ w.1 := calc
  ∑ y ∈ adjHalo N w, (1 / 2 : ℝ) ^ y.1 ≤ ∑ x ∈ seamCore N w, ∑ y ∈ adjBall x, (1 / 2 : ℝ) ^ y.1 :=
    sum_biUnion_le_nonneg fun _ _ _ _ ↦ by positivity
  _ ≤ 12 * ∑ x ∈ seamCore N w, (1 / 2 : ℝ) ^ x.1 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ sum_adjBall_le x
  _ ≤ 48 * (1 / 2 : ℝ) ^ w.1 := by linarith [sum_seamCore_le N w]
private lemma eq_right_seam_of_horiz_next {t m k a b : ℕ} (htm : t ≤ m) (hk : k < 2 ^ t)
    (hnext : (a + 1) % 2 ^ m = b) (hdiv_a : a / 2 ^ (m - t) = k)
    (hdiv_b : b / 2 ^ (m - t) ≠ k) : a = (k + 1) * 2 ^ (m - t) - 1 := by
  set D := 2 ^ (m - t); have hD : 0 < D := by positivity
  have := hdiv_a ▸ Nat.div_mul_le_self a D
  have : a < (k + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (by omega)
  by_contra hne; have : (k + 1) * D ≤ 2 ^ m := (Nat.mul_le_mul_right D hk).trans_eq
    (by dsimp only [D]; rw [← pow_add, Nat.add_sub_cancel' htm])
  have : b = a + 1 := by rw [← hnext, Nat.mod_eq_of_lt (by omega)]
  exact hdiv_b (div_eq_of_lt_mul hD (by omega) (by omega))
private lemma eq_left_seam_of_horiz_prev {t m k a b : ℕ} (hb : b < 2 ^ m)
    (hprev : (b + 1) % 2 ^ m = a) (hdiv_a : a / 2 ^ (m - t) = k)
    (hdiv_b : b / 2 ^ (m - t) ≠ k) : a = k * 2 ^ (m - t) := by
  set D := 2 ^ (m - t); have hD : 0 < D := by positivity
  have := hdiv_a ▸ Nat.div_mul_le_self a D
  have : a < (k + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (by omega)
  by_contra hne; have hb1_lt : b + 1 < 2 ^ m := by
    by_contra hge; have : (b + 1) % 2 ^ m = 0 := by rw [show b + 1 = 2 ^ m by omega, Nat.mod_self]
    omega
  have : b + 1 = a := by rwa [Nat.mod_eq_of_lt hb1_lt] at hprev
  exact hdiv_b (div_eq_of_lt_mul hD (by omega) (by omega))
private lemma mem_seamCore_of_horiz_anc_ne {N t : ℕ} {u v : ℕ × ℕ} (huN : u.1 ≤ N)
    (htu : t ≤ u.1) (huv1 : u.1 = v.1) (hu_v : u.2 < 2 ^ u.1) (hv_v : v.2 < 2 ^ v.1)
    (hhor : (u.2 + 1) % 2 ^ u.1 = v.2 ∨ (v.2 + 1) % 2 ^ u.1 = u.2)
    (hne : dyadicAnc t u ≠ dyadicAnc t v) : u ∈ seamCore N (dyadicAnc t u) := by
  have hdiv_ne : u.2 / 2 ^ (u.1 - t) ≠ v.2 / 2 ^ (u.1 - t) := fun heq ↦
    hne (by dsimp only [dyadicAnc]; rw [← huv1, heq])
  refine Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_Icc.mpr ⟨htu, huN⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hhor with hnext | hprev
  · exact Or.inr (Prod.ext rfl (eq_right_seam_of_horiz_next htu (dyadicAnc_valid htu hu_v)
      hnext rfl hdiv_ne.symm))
  · exact Or.inl (Prod.ext rfl (eq_left_seam_of_horiz_prev (huv1 ▸ hv_v) hprev rfl hdiv_ne.symm))
private lemma mem_seamCore_of_horiz_ne {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {β : ℝ} {N : ℕ}
    {Q₀ u v : ℕ × ℕ} (huU : u ∈ dyadicCellsUpTo N) (hvU : v ∈ dyadicCellsUpTo N)
    (huQ : cellSub u Q₀) (huv1 : u.1 = v.1)
    (hhor : (u.2 + 1) % 2 ^ u.1 = v.2 ∨ (v.2 + 1) % 2 ^ u.1 = u.2)
    (hne : cellInside f β u.1 u.2 ≠ cellInside f β v.1 v.2) :
    u ∈ seamCore N Q₀ ∨ ∃ w ∈ strictFlipsBelow f β N Q₀, u ∈ seamCore N w ∨ v ∈ seamCore N w := by
  classical
  let ins : ℕ × ℕ → Bool := fun x ↦ cellInside f β x.1 x.2
  have hu_info := mem_dyadicCellsUpTo_iff.mp huU; have hv_info := mem_dyadicCellsUpTo_iff.mp hvU
  have hQ0_le : Q₀.1 ≤ u.1 := ((cellSub_iff u Q₀).mp huQ).1
  let S : Finset ℕ := (Finset.Icc Q₀.1 u.1).filter fun t ↦
    ∀ s ∈ Finset.Icc t u.1, ins (dyadicAnc s u) = ins u ∧ ins (dyadicAnc s v) = ins v
  have hu_mem_S : u.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ0_le, le_rfl⟩,
    fun s hs ↦ by
      have : s = u.1 := le_antisymm (Finset.mem_Icc.mp hs).2 (Finset.mem_Icc.mp hs).1
      subst this; simp [ins, dyadicAnc, huv1]⟩
  let t0 : ℕ := S.min' ⟨u.1, hu_mem_S⟩
  have ht0_f := Finset.mem_filter.mp (Finset.min'_mem S ⟨u.1, hu_mem_S⟩)
  have ht0_icc := Finset.mem_Icc.mp ht0_f.1
  have ht0_eq := ht0_f.2 t0 (Finset.mem_Icc.mpr ⟨le_rfl, ht0_icc.2⟩)
  have hanc_ne : dyadicAnc t0 u ≠ dyadicAnc t0 v := fun heq ↦ by
    have h1 := congrArg ins heq; rw [ht0_eq.1, ht0_eq.2] at h1; exact hne h1
  have hu_core :=
    mem_seamCore_of_horiz_anc_ne hu_info.1 ht0_icc.2 huv1 hu_info.2 hv_info.2 hhor hanc_ne
  have hv_core := mem_seamCore_of_horiz_anc_ne (huv1 ▸ hu_info.1) (huv1 ▸ ht0_icc.2) huv1.symm
    hv_info.2 hu_info.2 (huv1 ▸ hhor.symm) hanc_ne.symm
  rcases eq_or_lt_of_le ht0_icc.1 with hteq | htgt
  · exact Or.inl ((hteq ▸ dyadicAnc_eq_of_sub huQ) ▸ hu_core)
  · have hfail : ¬(ins (dyadicAnc (t0 - 1) u) = ins u ∧ ins (dyadicAnc (t0 - 1) v) = ins v) :=
      fun hok ↦ by
        have := Finset.min'_le S (t0 - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun s hs ↦ by
            rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs).1 with rfl | hgt
            · exact hok
            · exact ht0_f.2 s (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hs).2⟩)⟩)
        omega
    have hpar_u := dyadicAnc_parent (t := t0) (p := u) (by omega) ht0_icc.2
    have hpar_v := dyadicAnc_parent (t := t0) (p := v) (by omega) (huv1 ▸ ht0_icc.2)
    have hmk : ∀ {x : ℕ × ℕ}, x.1 = u.1 → x.2 < 2 ^ x.1 → cellSub (dyadicAnc t0 x) Q₀ →
        ins (dyadicAnc t0 x) ≠ ins ((dyadicAnc t0 x).1 - 1, (dyadicAnc t0 x).2 / 2) →
        dyadicAnc t0 x ∈ strictFlipsBelow f β N Q₀ := fun {x} hx1 hxv hxQ hfx ↦
      mem_strictFlipsBelow_iff.mpr ⟨mem_dyadicCellsUpTo_iff.mpr
        ⟨by dsimp [dyadicAnc]; omega, dyadicAnc_valid (hx1 ▸ ht0_icc.2) hxv⟩,
        hxQ, by dsimp [dyadicAnc]; omega, ⟨by dsimp [dyadicAnc]; omega, hfx⟩⟩
    by_cases hfu : ins (dyadicAnc t0 u) ≠ ins ((dyadicAnc t0 u).1 - 1, (dyadicAnc t0 u).2 / 2)
    · exact Or.inr ⟨dyadicAnc t0 u,
        hmk rfl hu_info.2 (dyadicAnc_sub_of_sub htgt.le ht0_icc.2 huQ) hfu, Or.inl hu_core⟩
    · push Not at hfu
      have hfv : ins (dyadicAnc t0 v) ≠ ins ((dyadicAnc t0 v).1 - 1, (dyadicAnc t0 v).2 / 2) :=
        fun hfv_eq ↦ hfail ⟨by rw [← congrArg ins hpar_u, ← hfu, ht0_eq.1],
          by rw [← congrArg ins hpar_v, ← hfv_eq, ht0_eq.2]⟩
      by_cases hvQ : cellSub (dyadicAnc t0 v) Q₀
      · exact Or.inr ⟨dyadicAnc t0 v, hmk huv1.symm hv_info.2 hvQ hfv, Or.inr hv_core⟩
      · have hanc_Q0_ne : dyadicAnc Q₀.1 u ≠ dyadicAnc Q₀.1 v := fun heq ↦
          hvQ (dyadicAnc_sub_of_sub htgt.le (huv1 ▸ ht0_icc.2)
            ((heq.symm.trans (dyadicAnc_eq_of_sub huQ)) ▸ dyadicSub_dyadicAnc (huv1 ▸ hQ0_le)))
        exact Or.inl ((dyadicAnc_eq_of_sub huQ) ▸
          mem_seamCore_of_horiz_anc_ne hu_info.1 hQ0_le huv1 hu_info.2 hv_info.2 hhor hanc_Q0_ne)
/-- Explicit absolute Carleson packing constant for `Complex.contourBoundaryCells`. -/
def suarezCarlesonConst : ℝ := 250
/-- Definitional formula for `Complex.suarezCarlesonConst`. -/
theorem contourCarlesonConst_def : suarezCarlesonConst = 250 := rfl
/-- Positivity of `Complex.suarezCarlesonConst`. -/
theorem contourCarlesonConst_pos : 0 < suarezCarlesonConst := by
  rw [contourCarlesonConst_def]; norm_num
/-- **Absolute dyadic Carleson packing bound for the stopping-time contour**: for $\|f\| \le 1$,
$\beta \in (0, 1/4]$, every depth $N$, and every valid dyadic Carleson box $(n_0, k_0)$, the total
boundary-cell weight inside $(n_0, k_0)$ is bounded by `suarezCarlesonConst * 2^{-n_0}`. -/
theorem sum_contourBoundaryCells_dyadicSub_le
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : ‖f‖ ≤ 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (N : ℕ) {n₀ k₀ : ℕ} (hk₀ : k₀ < 2 ^ n₀) :
    ∑ q ∈ (contourBoundaryCells f β N).filter (fun q ↦ cellSub q (n₀, k₀)),
      (1 / 2 : ℝ) ^ q.1 ≤ suarezCarlesonConst * (1 / 2 : ℝ) ^ n₀ := by
  classical
  let Q₀ : ℕ × ℕ := (n₀, k₀); let B := (contourBoundaryCells f β N).filter fun p ↦ cellSub p Q₀
  let Rim := (dyadicCellsUpTo N).filter fun p ↦ cellSub p Q₀ ∧ p.1 = N
  let Flips := strictFlipsBelow f β N Q₀; let Cov := Rim ∪ adjHalo N Q₀ ∪ Flips.biUnion (adjHalo N)
  have hself_core : ∀ {w : ℕ × ℕ}, w.1 ≤ N → w ∈ seamCore N w := fun {w} hwN ↦
    Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_Icc.mpr ⟨le_rfl, hwN⟩, by simp⟩
  have hcov : B ⊆ Cov := fun p hpB ↦ by
    have hpf := Finset.mem_filter.mp hpB; have hp_bnd := mem_contourBoundaryCells_iff.mp hpf.1
    have hpU := hp_bnd.1; have hp_info := mem_dyadicCellsUpTo_iff.mp hpU
    have hpQ := hpf.2; have hQ0_le : n₀ ≤ p.1 := ((cellSub_iff p Q₀).mp hpQ).1
    have hp_self : p ∈ adjBall p := mem_adjBall_of_adj hp_info.2
      ((dyadicCellsAdjacent_iff p p).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hmem_pair : ∀ {u v : ℕ × ℕ}, p ∈ adjBall u → p ∈ adjBall v →
        (u ∈ seamCore N Q₀ ∨ ∃ w ∈ Flips, u ∈ seamCore N w ∨ v ∈ seamCore N w) → p ∈ Cov := by
      rintro u v hpu hpv (hQ | ⟨w, hw, huW | hvW⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hQ, hpu⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_biUnion.mpr ⟨u, huW, hpu⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_biUnion.mpr ⟨v, hvW, hpv⟩⟩)
    rcases hp_bnd.2 with ⟨hpN, _⟩ | ⟨q, hqU, hadj, hne⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpU, hpQ, hpN⟩))
    · have hq_info := mem_dyadicCellsUpTo_iff.mp hqU
      have hpq_ball : p ∈ adjBall q := mem_adjBall_of_adj hp_info.2 hadj
      rcases eq_or_lt_of_le hQ0_le with hpeq | hpgt
      · exact hmem_pair hp_self hp_self
          (Or.inl (dyadicSub_eq_of_fst_eq hpQ hpeq.symm ▸ hself_core (by omega)))
      · by_cases hp_fl : isFlipCell f β p
        · exact hmem_pair hp_self hp_self (Or.inr ⟨p,
            mem_strictFlipsBelow_iff.mpr ⟨hpU, hpQ, hpgt, hp_fl⟩, Or.inl (hself_core hp_info.1)⟩)
        · by_cases hq_fl : n₀ < q.1 ∧ cellSub q Q₀ ∧ isFlipCell f β q
          · exact hmem_pair hpq_ball hpq_ball (Or.inr ⟨q,
              mem_strictFlipsBelow_iff.mpr ⟨hqU, hq_fl.2.1, hq_fl.1, hq_fl.2.2⟩,
              Or.inl (hself_core hq_info.1)⟩)
          · have hpar_ok : ∀ {x : ℕ × ℕ}, x ∈ dyadicCellsUpTo N → 1 ≤ x.1 →
                (x.1 - 1, x.2 / 2) ∈ dyadicCellsUpTo N := fun {x} hx hx1 ↦ by
              have hi := mem_dyadicCellsUpTo_iff.mp hx
              exact mem_dyadicCellsUpTo_iff.mpr ⟨by omega, by
                simpa [dyadicAnc, show x.1 - (x.1 - 1) = 1 by omega] using
                  dyadicAnc_valid (t := x.1 - 1) (p := x) (by omega) hi.2⟩
            rw [dyadicCellsAdjacent_iff] at hadj
            rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd (by rw [h1, h2]) hne
            · exact hmem_pair hp_self hpq_ball (mem_seamCore_of_horiz_ne hpU hqU hpQ h1 h2 hne)
            · have hp_eq_par : cellInside f β p.1 p.2 = cellInside f β (p.1 - 1) (p.2 / 2) := by
                dsimp only [isFlipCell] at hp_fl; push Not at hp_fl; exact hp_fl (by omega)
              rcases h2 with hpar | hhor
              · exact absurd (by rw [hp_eq_par, show p.1 - 1 = q.1 by omega, hpar]) hne
              · let u : ℕ × ℕ := (p.1 - 1, p.2 / 2)
                have huQ : cellSub u Q₀ := by
                  simpa [u, dyadicAnc, show p.1 - (p.1 - 1) = 1 by omega] using
                    dyadicAnc_sub_of_sub (t := p.1 - 1) (p := p) (q := Q₀)
                      (by dsimp only [Q₀]; omega) (by omega) hpQ
                have hpu : p ∈ adjBall u := mem_adjBall_of_adj hp_info.2
                  ((dyadicCellsAdjacent_iff p u).mpr
                    (Or.inr (Or.inl ⟨by dsimp only [u]; omega, Or.inl rfl⟩)))
                exact hmem_pair hpu hpq_ball (mem_seamCore_of_horiz_ne (hpar_ok hpU (by omega))
                  hqU huQ (by dsimp only [u]; omega)
                  (by dsimp only [u]; rwa [show p.1 - 1 = q.1 by omega])
                  (by dsimp only [u]; rw [← hp_eq_par]; exact hne))
            · let v : ℕ × ℕ := (q.1 - 1, q.2 / 2); have hv1 : p.1 = v.1 := by dsimp [v]; omega
              have hvU := hpar_ok hqU (by omega)
              have hqv : cellSub q v := (cellSub_iff _ _).mpr ⟨by dsimp [v]; omega,
                by dsimp [v]; rw [show q.1 - (q.1 - 1) = 1 by omega, pow_one]⟩
              have hq_eq : cellSub v Q₀ → cellInside f β q.1 q.2 = cellInside f β v.1 v.2 :=
                fun hvQ ↦ by
                  dsimp only [isFlipCell] at hq_fl; push Not at hq_fl
                  exact hq_fl (by omega) (dyadicSub_trans_aux hqv hvQ) (by omega)
              rcases h2 with hpar | hhor
              · have hvp : v = p := Prod.ext hv1.symm hpar
                exact absurd (by rw [hq_eq (hvp ▸ hpQ), hvp]) hne
              · have hpv_ball : p ∈ adjBall v := mem_adjBall_of_adj hp_info.2
                  ((dyadicCellsAdjacent_iff p v).mpr (Or.inl ⟨hv1, Or.inr hhor.symm⟩))
                by_cases hvQ : cellSub v Q₀
                · exact hmem_pair hp_self hpv_ball
                    (mem_seamCore_of_horiz_ne hpU hvU hpQ hv1 hhor.symm (hq_eq hvQ ▸ hne))
                · have hanc_ne : dyadicAnc n₀ p ≠ dyadicAnc n₀ v := fun heq ↦
                    hvQ ((heq.symm.trans (dyadicAnc_eq_of_sub hpQ)) ▸
                      dyadicSub_dyadicAnc (by omega))
                  exact hmem_pair hp_self hp_self (Or.inl ((dyadicAnc_eq_of_sub hpQ) ▸
                    mem_seamCore_of_horiz_anc_ne hp_info.1 hQ0_le hv1
                      hp_info.2 (mem_dyadicCellsUpTo_iff.mp hvU).2 hhor.symm hanc_ne))
  have hRim_le : ∑ p ∈ Rim, (1 / 2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) ^ n₀ :=
    dyadic_disjoint_sum_le (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) fun a ha b hb hab ↦
      dyadicSub_eq_of_fst_eq hab
        ((Finset.mem_filter.mp ha).2.2.trans (Finset.mem_filter.mp hb).2.2.symm)
  have hBiUnion_le : ∑ x ∈ Flips.biUnion (adjHalo N), (1 / 2 : ℝ) ^ x.1 ≤
      192 * (1 / 2 : ℝ) ^ n₀ := calc
    ∑ x ∈ Flips.biUnion (adjHalo N), (1 / 2 : ℝ) ^ x.1 ≤
        ∑ w ∈ Flips, ∑ x ∈ adjHalo N w, (1 / 2 : ℝ) ^ x.1 :=
      sum_biUnion_le_nonneg fun _ _ _ _ ↦ by positivity
    _ ≤ 48 * ∑ w ∈ Flips, (1 / 2 : ℝ) ^ w.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ sum_adjHalo_le N w
    _ ≤ 192 * (1 / 2 : ℝ) ^ n₀ := by
      linarith [(sum_strictFlipsBelow_le hf hβ0 hβ1 N (N - Q₀.1) Q₀ le_rfl hk₀).2.2]
  rw [contourCarlesonConst_def]
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hcov (f := fun x ↦ (1 / 2 : ℝ) ^ x.1)
    (fun _ _ _ ↦ by positivity), sum_union_le_nonneg (s₁ := Rim ∪ adjHalo N Q₀)
    (s₂ := Flips.biUnion (adjHalo N)) (g := fun x ↦ (1 / 2 : ℝ) ^ x.1) (fun _ _ ↦ by positivity),
    sum_union_le_nonneg (s₁ := Rim) (s₂ := adjHalo N Q₀) (g := fun x ↦ (1 / 2 : ℝ) ^ x.1)
    (fun _ _ ↦ by positivity), sum_adjHalo_le N Q₀, show (0 : ℝ) < (1 / 2 : ℝ) ^ n₀ by positivity]
end StoppingTreeAndCarleson
end Complex
