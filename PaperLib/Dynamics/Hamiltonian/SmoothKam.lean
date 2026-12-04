module

public import PaperLib.Dynamics.Hamiltonian.KamNewtonStep
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth ($C^\infty$) KAM Invariant Torus Proof

Iterates the smoothed Nash–Moser KAM Newton step from
`PaperLib.Dynamics.Hamiltonian.KamNewtonStep` along the super-exponential cutoff sequence
$t_{m+1} = t_m^{3/2}$, $N_m = \lfloor t_m \rfloor$, establishes $C^\infty$ convergence via an
inductive decay bootstrap on the invariance residual, and verifies all conditions of
`Dynamics.IsQuasiperiodicInvariantTorus` in `Dynamics.kam_smooth_invariant_torus_proof`.
-/

@[expose] public section

namespace Dynamics

open Set Filter Metric
open scoped Topology

section SmoothKam

/-! ### Elementary power and cutoff-sequence helpers -/

private lemma real_pow_mul_inv_pow_le {t : ℝ} {a b c : ℕ} (ht : 1 ≤ t) (h : a + c ≤ b) :
    t ^ a * (t ^ b)⁻¹ ≤ (t ^ c)⁻¹ := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : t ^ a * t ^ c ≤ t ^ b := by rw [← pow_add]; exact pow_le_pow_right₀ ht h
  have h2 : t ^ a * (t ^ b)⁻¹ * t ^ c ≤ 1 :=
    calc t ^ a * (t ^ b)⁻¹ * t ^ c
        = (t ^ a * t ^ c) * (t ^ b)⁻¹ := by ring
      _ ≤ t ^ b * (t ^ b)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ htpos.ne')
  rw [inv_eq_one_div (t ^ c), le_div_iff₀ (pow_pos htpos _)]
  exact h2

private lemma real_pow_mul_inv_pow_le_div {t : ℝ} {a b c : ℕ} (ht : 1 ≤ t) (h : a + c + 1 ≤ b) :
    t ^ a * (t ^ b)⁻¹ ≤ t⁻¹ * (t ^ c)⁻¹ := by
  have h1 := real_pow_mul_inv_pow_le (a := a) (b := b) (c := c + 1) ht h
  rw [pow_succ', mul_inv] at h1
  exact h1

private lemma real_pow_mul_inv_pow_le_mul {t : ℝ} {a b c : ℕ} (ht : 1 ≤ t) (h : a + 1 ≤ b + c) :
    t ^ a * (t ^ b)⁻¹ ≤ t⁻¹ * t ^ c := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : t ^ a * t ≤ t ^ b * t ^ c := by
    rw [← pow_succ, ← pow_add]; exact pow_le_pow_right₀ ht h
  have h2 : t ^ a * (t ^ b)⁻¹ * t ≤ t ^ c :=
    calc t ^ a * (t ^ b)⁻¹ * t
        = (t ^ a * t) * (t ^ b)⁻¹ := by ring
      _ ≤ (t ^ b * t ^ c) * (t ^ b)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = t ^ c * (t ^ b * (t ^ b)⁻¹) := by ring
      _ = t ^ c := by rw [mul_inv_cancel₀ (pow_ne_zero _ htpos.ne'), mul_one]
  calc t ^ a * (t ^ b)⁻¹
      = (t ^ a * (t ^ b)⁻¹ * t) * t⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
    _ ≤ t ^ c * t⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = t⁻¹ * t ^ c := mul_comm _ _

private noncomputable def tSeq (T₀ : ℝ) : ℕ → ℝ
  | 0 => T₀
  | m + 1 => tSeq T₀ m * Real.sqrt (tSeq T₀ m)

private noncomputable def nSeq (T₀ : ℝ) (m : ℕ) : ℕ := ⌊tSeq T₀ m⌋₊

private lemma tSeq_ge_16 {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) : 16 ≤ tSeq T₀ m := by
  induction m with
  | zero => exact hT₀
  | succ m ih =>
    have hsq : 4 ≤ Real.sqrt (tSeq T₀ m) := by
      have h4 : Real.sqrt (4 ^ 2 : ℝ) ≤ Real.sqrt (tSeq T₀ m) :=
        Real.sqrt_le_sqrt (by linarith only [ih])
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at h4
    change 16 ≤ tSeq T₀ m * Real.sqrt (tSeq T₀ m)
    nlinarith only [ih, hsq]

private lemma tSeq_ge_T₀_mul_four_pow {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) :
    T₀ * (4 : ℝ) ^ m ≤ tSeq T₀ m := by
  induction m with
  | zero => simp [tSeq]
  | succ m ih =>
    have h16 := tSeq_ge_16 hT₀ m
    have hsq : 4 ≤ Real.sqrt (tSeq T₀ m) := by
      have h4 : Real.sqrt (4 ^ 2 : ℝ) ≤ Real.sqrt (tSeq T₀ m) :=
        Real.sqrt_le_sqrt (by linarith only [h16])
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at h4
    change T₀ * (4 : ℝ) ^ (m + 1) ≤ tSeq T₀ m * Real.sqrt (tSeq T₀ m)
    rw [pow_succ]
    calc T₀ * ((4 : ℝ) ^ m * 4) = (T₀ * (4 : ℝ) ^ m) * 4 := by ring
      _ ≤ tSeq T₀ m * Real.sqrt (tSeq T₀ m) :=
          mul_le_mul ih hsq (by norm_num) (by linarith only [h16])

private lemma tSeq_ge_T₀ {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) : T₀ ≤ tSeq T₀ m := by
  have h1 := tSeq_ge_T₀_mul_four_pow hT₀ m
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith only [hT₀, h1, h4]

private lemma tSeq_mono {T₀ : ℝ} (hT₀ : 16 ≤ T₀) : Monotone (tSeq T₀) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have h16 := tSeq_ge_16 hT₀ m
  have hsq : 1 ≤ Real.sqrt (tSeq T₀ m) := by
    have h1 : Real.sqrt (1 ^ 2 : ℝ) ≤ Real.sqrt (tSeq T₀ m) :=
      Real.sqrt_le_sqrt (by linarith only [h16])
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h1
  change tSeq T₀ m ≤ tSeq T₀ m * Real.sqrt (tSeq T₀ m)
  exact le_mul_of_one_le_right (by linarith only [h16]) hsq

private lemma tSeq_succ_sq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) :
    (tSeq T₀ (m + 1)) ^ 2 = (tSeq T₀ m) ^ 3 := by
  have hnn : 0 ≤ tSeq T₀ m := by linarith only [tSeq_ge_16 hT₀ m]
  change (tSeq T₀ m * Real.sqrt (tSeq T₀ m)) ^ 2 = (tSeq T₀ m) ^ 3
  rw [mul_pow, Real.sq_sqrt hnn]
  ring

private lemma tSeq_succ_pow_two_mul {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m k : ℕ) :
    (tSeq T₀ (m + 1)) ^ (2 * k) = (tSeq T₀ m) ^ (3 * k) := by
  rw [pow_mul, tSeq_succ_sq hT₀ m, ← pow_mul]

private lemma tSeq_pow_three_le_sq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) {j m : ℕ} (hjm : j < m) :
    (tSeq T₀ j) ^ 3 ≤ (tSeq T₀ m) ^ 2 := by
  rw [← tSeq_succ_sq hT₀ j]
  exact pow_le_pow_left₀ (by linarith only [tSeq_ge_16 hT₀ (j + 1)]) (tSeq_mono hT₀ hjm) 2

private lemma nSeq_le_tSeq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) :
    (nSeq T₀ m : ℝ) ≤ tSeq T₀ m :=
  Nat.floor_le (by linarith only [tSeq_ge_16 hT₀ m])

private lemma half_tSeq_le_nSeq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) :
    tSeq T₀ m / 2 ≤ (nSeq T₀ m : ℝ) := by
  have h16 := tSeq_ge_16 hT₀ m
  have hlt := Nat.sub_one_lt_floor (tSeq T₀ m)
  change tSeq T₀ m / 2 ≤ (⌊tSeq T₀ m⌋₊ : ℝ)
  linarith only [h16, hlt]

private lemma one_le_nSeq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) : 1 ≤ nSeq T₀ m := by
  have h16 := tSeq_ge_16 hT₀ m
  have hhalf := half_tSeq_le_nSeq hT₀ m
  have hpos : (1 : ℝ) ≤ (nSeq T₀ m : ℝ) := by linarith only [h16, hhalf]
  exact_mod_cast hpos

private lemma inv_nSeq_pow_le {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m p : ℕ) :
    ((nSeq T₀ m : ℝ) ^ p)⁻¹ ≤ (2 : ℝ) ^ p * ((tSeq T₀ m) ^ p)⁻¹ := by
  have htpos : 0 < tSeq T₀ m := by linarith only [tSeq_ge_16 hT₀ m]
  have hhalf := half_tSeq_le_nSeq hT₀ m
  have hpow : (tSeq T₀ m / 2) ^ p ≤ (nSeq T₀ m : ℝ) ^ p :=
    pow_le_pow_left₀ (by positivity) hhalf p
  have hinv : ((nSeq T₀ m : ℝ) ^ p)⁻¹ ≤ ((tSeq T₀ m / 2) ^ p)⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) p) hpow
  refine hinv.trans_eq ?_
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma inv_tSeq_sq_le_geom {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (m : ℕ) :
    ((tSeq T₀ m) ^ 2)⁻¹ ≤ (T₀ ^ 2)⁻¹ * (1 / 16 : ℝ) ^ m := by
  have hTpos : 0 < T₀ := by linarith only [hT₀]
  have hlb := tSeq_ge_T₀_mul_four_pow hT₀ m
  have hsq : (T₀ * (4 : ℝ) ^ m) ^ 2 ≤ (tSeq T₀ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlb 2
  have hinv : ((tSeq T₀ m) ^ 2)⁻¹ ≤ ((T₀ * (4 : ℝ) ^ m) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) 2) hsq
  refine hinv.trans_eq ?_
  have h16 : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, h16, mul_inv, one_div, inv_pow]

private lemma summable_inv_tSeq_sq {T₀ : ℝ} (hT₀ : 16 ≤ T₀) :
    Summable fun m ↦ ((tSeq T₀ m) ^ 2)⁻¹ := by
  have hg : Summable fun m : ℕ ↦ (T₀ ^ 2)⁻¹ * (1 / 16 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hg fun m ↦ ?_
  rw [Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  exact inv_tSeq_sq_le_geom hT₀ m

private lemma tsum_inv_tSeq_sq_le {T₀ : ℝ} (hT₀ : 16 ≤ T₀) :
    ∑' m, ((tSeq T₀ m) ^ 2)⁻¹ ≤ 2 / T₀ ^ 2 := by
  have hg : Summable fun m : ℕ ↦ (T₀ ^ 2)⁻¹ * (1 / 16 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := (summable_inv_tSeq_sq hT₀).tsum_le_tsum (inv_tSeq_sq_le_geom hT₀) hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  have hT2 : 0 ≤ (T₀ ^ 2)⁻¹ := by positivity
  calc ∑' m, ((tSeq T₀ m) ^ 2)⁻¹
      ≤ (T₀ ^ 2)⁻¹ * (1 - (1 / 16 : ℝ))⁻¹ := hle
    _ ≤ (T₀ ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by norm_num) hT2
    _ = 2 / T₀ ^ 2 := by ring

private lemma sum_range_inv_tSeq_sq_le {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((tSeq T₀ m) ^ 2)⁻¹ ≤ 2 / T₀ ^ 2 :=
  ((summable_inv_tSeq_sq hT₀).sum_le_tsum (Finset.range M) fun _ _ ↦
    inv_nonneg.2 (sq_nonneg _)).trans (tsum_inv_tSeq_sq_le hT₀)

private lemma exists_tSeq_ge {T₀ : ℝ} (hT₀ : 16 ≤ T₀) (B : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, B ≤ tSeq T₀ m := by
  obtain ⟨M, hM⟩ := exists_nat_gt B
  refine ⟨M, fun m hm ↦ ?_⟩
  have h4m : (m : ℝ) ≤ (4 : ℝ) ^ m := by
    clear hm
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith only [ih, h1]
  have hge := tSeq_ge_T₀_mul_four_pow hT₀ m
  have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
  nlinarith only [hT₀, hM, hMm, h4m, hge]

/-! ### Newton iteration sequences -/

variable {ι : Type*} [Fintype ι]

private noncomputable def wSeq (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι)
    (ε T₀ : ℝ) : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => 0
  | m + 1 =>
    wSeq h f I₀ ω ε T₀ m + newtonStep h f I₀ ω ε (nSeq T₀ m) (wSeq h f I₀ ω ε T₀ m)

private noncomputable def dwSeq (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι)
    (ε T₀ : ℝ) (m : ℕ) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  newtonStep h f I₀ ω ε (nSeq T₀ m) (wSeq h f I₀ ω ε T₀ m)

private lemma wSeq_eq_sum_dwSeq (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι)
    (ε T₀ : ℝ) (m : ℕ) (φ : EuclideanSpace ℝ ι) :
    wSeq h f I₀ ω ε T₀ m φ = ∑ j ∈ Finset.range m, dwSeq h f I₀ ω ε T₀ j φ := by
  induction m with
  | zero => simp [wSeq]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma fderiv_wSeq_eq_sum (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι)
    (ε T₀ : ℝ) (m : ℕ) (φ : EuclideanSpace ℝ ι) :
    fderiv ℝ (wSeq h f I₀ ω ε T₀ m) φ =
      ∑ j ∈ Finset.range m, fderiv ℝ (dwSeq h f I₀ ω ε T₀ j) φ := by
  have hdiff : ∀ k, Differentiable ℝ (wSeq h f I₀ ω ε T₀ k) := by
    intro k
    induction k with
    | zero => exact differentiable_const _
    | succ k ih =>
      exact ih.add ((contDiff_newtonStep h f I₀ ω ε (nSeq T₀ k) _).differentiable (by simp))
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    exact (hasFDerivAt_const (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) φ).fderiv
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact fderiv_add (hdiff m φ)
      ((contDiff_newtonStep h f I₀ ω ε (nSeq T₀ m) _).differentiable (by simp) φ)

private lemma cNorm_wSeq_le_sum (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι)
    (ε T₀ : ℝ) (k m : ℕ) :
    cNorm k (wSeq h f I₀ ω ε T₀ m) ≤
      ∑ j ∈ Finset.range m, cNorm k (dwSeq h f I₀ ω ε T₀ j) := by
  have hsb : ∀ n, IsSmoothBounded (wSeq h f I₀ ω ε T₀ n) := by
    intro n
    induction n with
    | zero => exact isSmoothBounded_const 0
    | succ n ih => exact ih.add (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ n) _)
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    change cNorm k (fun _ : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≤ 0
    rw [cNorm_const, norm_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (cNorm_add_le k (hsb m) (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) _)).trans
      (add_le_add ih le_rfl)

/-! ### Main smooth ($C^\infty$) KAM invariant torus theorem -/

/-- Pure-proof under standard Lean axioms of `Dynamics.kam_smooth_invariant_torus`. -/
theorem kam_smooth_invariant_torus_proof
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hD I₀ hI₀
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  let ω := gradient h I₀
  let n := Fintype.card ι
  let τ₀ := Nat.ceil τ
  let L₀ := 2 * τ₀ + 3 * n
  let K₀ := 4 * τ₀ + 6 * n + 2
  let α₀ := 6 * K₀
  let q₀ := 24 * K₀
  let s₀ := 36 * K₀
  obtain ⟨η₂, ε₁, C_init, C_quad, C_step, C_err, hη₂_pos, hη₂_le, hε₁_pos, _,
    hCinit0, hCquad0, hCstep0, hCerr0, hinit, hstep⟩ :=
    exists_kam_newton_step_bounds hD hh hI₀ hnd hdioph hr₀_pos hr₀_sub hf_per hf_sm
  let ρ : ℝ := min η₂ (min (δ / 4) (r₀ / 4))
  have hρ_pos : 0 < ρ := lt_min hη₂_pos (lt_min (by positivity) (by positivity))
  have hρ_η₂ : ρ ≤ η₂ := min_le_left _ _
  have hρ_δ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_r₀ : ρ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let T₀ : ℝ := max 16 (max (2 * C_step 2 / ρ) (max (2 * C_quad)
    (max (4 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀)) (2 * C_step (s₀ + 2)))))
  have hT₀_16 : 16 ≤ T₀ := le_max_left _ _
  have hT₀_pos : 0 < T₀ := by linarith only [hT₀_16]
  have hT₀_step2 : 2 * C_step 2 / ρ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_quad : 2 * C_quad ≤ T₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_tail : 4 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀) ≤ T₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hT₀_hi : 2 * C_step (s₀ + 2) ≤ T₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hC2_sum_le_ρ : C_step 2 * (2 / T₀ ^ 2) ≤ ρ := by
    have h1 : 2 * C_step 2 ≤ T₀ * ρ := (div_le_iff₀ hρ_pos).1 hT₀_step2
    have hTsq : T₀ ≤ T₀ ^ 2 := by nlinarith only [hT₀_16]
    have h2 : 2 * C_step 2 ≤ T₀ ^ 2 * ρ := h1.trans (mul_le_mul_of_nonneg_right hTsq hρ_pos.le)
    rw [show C_step 2 * (2 / T₀ ^ 2) = (2 * C_step 2) / T₀ ^ 2 by ring,
      div_le_iff₀ (pow_pos hT₀_pos 2)]
    linarith only [h2]
  let ε₀ : ℝ := min ε₁ (1 / ((C_init + 1) * T₀ ^ α₀))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε₁ : |ε| ≤ ε₁ := hε.le.trans (min_le_left _ _)
  have hE₀ : cNorm 0 (resError h f I₀ ω ε 0) ≤ (T₀ ^ α₀)⁻¹ := by
    have hε_bd : |ε| ≤ ((C_init + 1) * T₀ ^ α₀)⁻¹ := by
      simpa only [one_div] using hε.le.trans (min_le_right _ _)
    calc cNorm 0 (resError h f I₀ ω ε 0)
        ≤ C_init * |ε| := hinit ε
      _ ≤ (C_init + 1) * ((C_init + 1) * T₀ ^ α₀)⁻¹ :=
          mul_le_mul (by linarith only) hε_bd (abs_nonneg _) (by linarith only [hCinit0])
      _ = (T₀ ^ α₀)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  let W := wSeq h f I₀ ω ε T₀
  let dW := dwSeq h f I₀ ω ε T₀
  -- Step 1: Base Nash–Moser induction establishing C² control, residual decay, and C^{s₀+2} growth
  have hbase : ∀ m : ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (W m) ∧ IsTwoPiPeriodic (W m) ∧
      cNorm 0 (resError h f I₀ ω ε (W m)) ≤ ((tSeq T₀ m) ^ α₀)⁻¹ ∧
      cNorm (s₀ + 2) (W m) ≤ (tSeq T₀ m) ^ q₀ ∧
      cNorm 2 (W m) ≤ C_step 2 * ∑ j ∈ Finset.range m, ((tSeq T₀ j) ^ 2)⁻¹ := by
    intro m
    induction m with
    | zero =>
      refine ⟨contDiff_const, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
      · simpa only [W, wSeq, tSeq] using hE₀
      · change cNorm (s₀ + 2) (fun _ : EuclideanSpace ℝ ι ↦ (0 : _)) ≤ T₀ ^ q₀
        rw [cNorm_const, norm_zero]; positivity
      · rw [Finset.sum_range_zero, mul_zero]
        change cNorm 2 (fun _ : EuclideanSpace ℝ ι ↦ (0 : _)) ≤ 0
        rw [cNorm_const, norm_zero]
    | succ m ih =>
      obtain ⟨hw_sm, hw_per, hEm, hhim, hw2m⟩ := ih
      have ht16 := tSeq_ge_16 hT₀_16 m
      have ht1 : 1 ≤ tSeq T₀ m := by linarith only [ht16]
      have htpos : 0 < tSeq T₀ m := by linarith only [ht16]
      have ht_ge_T₀ := tSeq_ge_T₀ hT₀_16 m
      have hw2_ρ : cNorm 2 (W m) ≤ ρ :=
        hw2m.trans <| (mul_le_mul_of_nonneg_left (sum_range_inv_tSeq_sq_le hT₀_16 m)
          (hCstep0 2)).trans hC2_sum_le_ρ
      obtain ⟨hdw_sm, hdw_per, hdw_k, hres_next⟩ :=
        hstep ε hε₁ (nSeq T₀ m) (one_le_nSeq hT₀_16 m) (W m) hw_sm hw_per (hw2_ρ.trans hρ_η₂)
      have hdw_k_t : ∀ k, cNorm k (dW m) ≤
          C_step k * (tSeq T₀ m) ^ (k + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹ := fun k ↦ by
        have h1 := hdw_k k
        have hNp : ((nSeq T₀ m : ℝ) ^ (k + L₀)) ≤ (tSeq T₀ m) ^ (k + L₀) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (nSeq_le_tSeq hT₀_16 m) _
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hNp (hCstep0 k)) hEm
          (cNorm_nonneg _ _) (by have := hCstep0 k; positivity))
      have hdw2 : cNorm 2 (dW m) ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ := by
        have hp := real_pow_mul_inv_pow_le (a := 2 + L₀) (b := α₀) (c := 2) ht1 (by omega)
        calc cNorm 2 (dW m)
            ≤ C_step 2 * ((tSeq T₀ m) ^ (2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹) := by
              simpa only [mul_assoc] using hdw_k_t 2
          _ ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (hCstep0 2)
      have hdw0_r₀ : cNorm 0 (dW m) ≤ r₀ / 2 := by
        have h1 : ((tSeq T₀ m) ^ 2)⁻¹ ≤ 2 / T₀ ^ 2 := by
          have hsq : T₀ ^ 2 ≤ (tSeq T₀ m) ^ 2 := pow_le_pow_left₀ hT₀_pos.le ht_ge_T₀ 2
          have hinv : ((tSeq T₀ m) ^ 2)⁻¹ ≤ (T₀ ^ 2)⁻¹ := inv_anti₀ (pow_pos hT₀_pos 2) hsq
          linarith only [hinv, show (0 : ℝ) ≤ (T₀ ^ 2)⁻¹ by positivity,
            show (2 : ℝ) / T₀ ^ 2 = 2 * (T₀ ^ 2)⁻¹ by ring]
        calc cNorm 0 (dW m) ≤ cNorm 2 (dW m) := cNorm_mono (by norm_num) _
          _ ≤ C_step 2 * (2 / T₀ ^ 2) := hdw2.trans (mul_le_mul_of_nonneg_left h1 (hCstep0 2))
          _ ≤ ρ := hC2_sum_le_ρ
          _ ≤ r₀ / 2 := by linarith only [hρ_r₀, hr₀_pos]
      have ht_next_α : (tSeq T₀ (m + 1)) ^ α₀ = (tSeq T₀ m) ^ (9 * K₀) := by
        have h1 := tSeq_succ_pow_two_mul hT₀_16 m (3 * K₀)
        have ha : 2 * (3 * K₀) = α₀ := by omega
        have hb : 3 * (3 * K₀) = 9 * K₀ := by omega
        rwa [ha, hb] at h1
      have ht_next_q : (tSeq T₀ (m + 1)) ^ q₀ = (tSeq T₀ m) ^ (36 * K₀) := by
        have h1 := tSeq_succ_pow_two_mul hT₀_16 m (12 * K₀)
        have ha : 2 * (12 * K₀) = q₀ := by omega
        have hb : 3 * (12 * K₀) = 36 * K₀ := by omega
        rwa [ha, hb] at h1
      have hE_next : cNorm 0 (resError h f I₀ ω ε (W (m + 1))) ≤ ((tSeq T₀ (m + 1)) ^ α₀)⁻¹ := by
        rw [ht_next_α]
        have hr := hres_next hdw0_r₀ s₀ (by omega)
        have hq_term : C_quad * (nSeq T₀ m : ℝ) ^ K₀ *
            (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2 ≤
            (1 / 2 : ℝ) * ((tSeq T₀ m) ^ (9 * K₀))⁻¹ := by
          have hNp : (nSeq T₀ m : ℝ) ^ K₀ ≤ (tSeq T₀ m) ^ K₀ :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (nSeq_le_tSeq hT₀_16 m) _
          have hsq : (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2 ≤ ((tSeq T₀ m) ^ (2 * α₀))⁻¹ := by
            have h1 := pow_le_pow_left₀ (cNorm_nonneg _ _) hEm 2
            rwa [inv_pow, ← pow_mul, mul_comm α₀ 2] at h1
          have hp := real_pow_mul_inv_pow_le_div (a := K₀) (b := 2 * α₀) (c := 9 * K₀)
            ht1 (by omega)
          have hC_inv : C_quad * (tSeq T₀ m)⁻¹ ≤ 1 / 2 := by
            have : C_quad ≤ (1 / 2 : ℝ) * tSeq T₀ m := by linarith only [hT₀_quad, ht_ge_T₀]
            rw [← div_eq_mul_inv, div_le_iff₀ htpos]; linarith only [this]
          calc C_quad * (nSeq T₀ m : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2
              ≤ C_quad * (tSeq T₀ m) ^ K₀ * ((tSeq T₀ m) ^ (2 * α₀))⁻¹ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hNp hCquad0) hsq (sq_nonneg _) (by positivity)
            _ = C_quad * ((tSeq T₀ m) ^ K₀ * ((tSeq T₀ m) ^ (2 * α₀))⁻¹) := by ring
            _ ≤ C_quad * ((tSeq T₀ m)⁻¹ * ((tSeq T₀ m) ^ (9 * K₀))⁻¹) :=
                mul_le_mul_of_nonneg_left hp hCquad0
            _ = (C_quad * (tSeq T₀ m)⁻¹) * ((tSeq T₀ m) ^ (9 * K₀))⁻¹ := by ring
            _ ≤ (1 / 2 : ℝ) * ((tSeq T₀ m) ^ (9 * K₀))⁻¹ :=
                mul_le_mul_of_nonneg_right hC_inv (by positivity)
        have ht_term : C_err s₀ * ((nSeq T₀ m : ℝ) ^ (s₀ - K₀))⁻¹ * (1 + cNorm (s₀ + 2) (W m)) ≤
            (1 / 2 : ℝ) * ((tSeq T₀ m) ^ (9 * K₀))⁻¹ := by
          have h1q : 1 + cNorm (s₀ + 2) (W m) ≤ 2 * (tSeq T₀ m) ^ q₀ := by
            have h1 : (1 : ℝ) ≤ (tSeq T₀ m) ^ q₀ := one_le_pow₀ ht1
            linarith only [hhim, h1]
          have hinv := inv_nSeq_pow_le hT₀_16 m (s₀ - K₀)
          have hp := real_pow_mul_inv_pow_le_div (a := q₀) (b := s₀ - K₀) (c := 9 * K₀)
            ht1 (by omega)
          have hC_inv : (2 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀)) * (tSeq T₀ m)⁻¹ ≤ 1 / 2 := by
            have : 2 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀) ≤ (1 / 2 : ℝ) * tSeq T₀ m := by
              linarith only [hT₀_tail, ht_ge_T₀]
            rw [← div_eq_mul_inv, div_le_iff₀ htpos]; linarith only [this]
          calc C_err s₀ * ((nSeq T₀ m : ℝ) ^ (s₀ - K₀))⁻¹ * (1 + cNorm (s₀ + 2) (W m))
              ≤ C_err s₀ * ((2 : ℝ) ^ (s₀ - K₀) * ((tSeq T₀ m) ^ (s₀ - K₀))⁻¹) *
                  (2 * (tSeq T₀ m) ^ q₀) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv (hCerr0 s₀)) h1q
                  (by linarith only [cNorm_nonneg (s₀ + 2) (W m)])
                  (by have := hCerr0 s₀; positivity)
            _ = (2 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀)) *
                  ((tSeq T₀ m) ^ q₀ * ((tSeq T₀ m) ^ (s₀ - K₀))⁻¹) := by ring
            _ ≤ (2 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀)) *
                  ((tSeq T₀ m)⁻¹ * ((tSeq T₀ m) ^ (9 * K₀))⁻¹) :=
                mul_le_mul_of_nonneg_left hp (by have := hCerr0 s₀; positivity)
            _ = ((2 * C_err s₀ * (2 : ℝ) ^ (s₀ - K₀)) * (tSeq T₀ m)⁻¹) *
                  ((tSeq T₀ m) ^ (9 * K₀))⁻¹ := by ring
            _ ≤ (1 / 2 : ℝ) * ((tSeq T₀ m) ^ (9 * K₀))⁻¹ :=
                mul_le_mul_of_nonneg_right hC_inv (by positivity)
        exact hr.trans ((add_le_add hq_term ht_term).trans_eq (by ring))
      have hhi_next : cNorm (s₀ + 2) (W (m + 1)) ≤ (tSeq T₀ (m + 1)) ^ q₀ := by
        rw [ht_next_q]
        have hadd := cNorm_add_le (s₀ + 2) (hw_per.isSmoothBounded hw_sm)
          (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m))
        have h1 : (tSeq T₀ m) ^ q₀ ≤ (1 / 2 : ℝ) * (tSeq T₀ m) ^ (36 * K₀) := by
          have hpow : (tSeq T₀ m) ^ (q₀ + 1) ≤ (tSeq T₀ m) ^ (36 * K₀) :=
            pow_le_pow_right₀ ht1 (by omega)
          rw [pow_succ] at hpow
          nlinarith only [ht16, hpow, pow_nonneg htpos.le q₀]
        have h2 : cNorm (s₀ + 2) (dW m) ≤ (1 / 2 : ℝ) * (tSeq T₀ m) ^ (36 * K₀) := by
          have hp := real_pow_mul_inv_pow_le_mul (a := s₀ + 2 + L₀) (b := α₀) (c := 36 * K₀)
            ht1 (by omega)
          have hC_inv : C_step (s₀ + 2) * (tSeq T₀ m)⁻¹ ≤ 1 / 2 := by
            have : C_step (s₀ + 2) ≤ (1 / 2 : ℝ) * tSeq T₀ m := by linarith only [hT₀_hi, ht_ge_T₀]
            rw [← div_eq_mul_inv, div_le_iff₀ htpos]; linarith only [this]
          calc cNorm (s₀ + 2) (dW m)
              ≤ C_step (s₀ + 2) * ((tSeq T₀ m) ^ (s₀ + 2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹) := by
                simpa only [mul_assoc] using hdw_k_t (s₀ + 2)
            _ ≤ C_step (s₀ + 2) * ((tSeq T₀ m)⁻¹ * (tSeq T₀ m) ^ (36 * K₀)) :=
                mul_le_mul_of_nonneg_left hp (hCstep0 (s₀ + 2))
            _ = (C_step (s₀ + 2) * (tSeq T₀ m)⁻¹) * (tSeq T₀ m) ^ (36 * K₀) := by ring
            _ ≤ (1 / 2 : ℝ) * (tSeq T₀ m) ^ (36 * K₀) :=
                mul_le_mul_of_nonneg_right hC_inv (by positivity)
        exact hadd.trans ((add_le_add (hhim.trans h1) h2).trans_eq (by ring))
      have hw2_next : cNorm 2 (W (m + 1)) ≤
          C_step 2 * ∑ j ∈ Finset.range (m + 1), ((tSeq T₀ j) ^ 2)⁻¹ := by
        rw [Finset.sum_range_succ, mul_add]
        have hadd := cNorm_add_le 2 (hw_per.isSmoothBounded hw_sm)
          (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m))
        exact hadd.trans (add_le_add hw2m hdw2)
      exact ⟨hw_sm.add hdw_sm, fun φ k ↦ by simp [W, wSeq, hw_per φ k],
        hE_next, hhi_next, hw2_next⟩
  -- Step 2: Uniform step inequalities for all m
  have hw2_all : ∀ m, cNorm 2 (W m) ≤ ρ := fun m ↦
    (hbase m).2.2.2.2.trans <|
      (mul_le_mul_of_nonneg_left (sum_range_inv_tSeq_sq_le hT₀_16 m) (hCstep0 2)).trans hC2_sum_le_ρ
  have hstep_all : ∀ m,
      (∀ k, cNorm k (dW m) ≤ C_step k * (tSeq T₀ m) ^ (k + L₀) *
        cNorm 0 (resError h f I₀ ω ε (W m))) ∧
      (∀ s, K₀ ≤ s → cNorm 0 (resError h f I₀ ω ε (W (m + 1))) ≤
        C_quad * (tSeq T₀ m) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2 +
        C_err s * (2 : ℝ) ^ (s - K₀) * ((tSeq T₀ m) ^ (s - K₀))⁻¹ *
          (1 + cNorm (s + 2) (W m))) := by
    intro m
    obtain ⟨hw_sm, hw_per, hEm, _, _⟩ := hbase m
    obtain ⟨_, _, hdw_k, hres_next⟩ :=
      hstep ε hε₁ (nSeq T₀ m) (one_le_nSeq hT₀_16 m) (W m) hw_sm hw_per ((hw2_all m).trans hρ_η₂)
    have ht1 : 1 ≤ tSeq T₀ m := by linarith only [tSeq_ge_16 hT₀_16 m]
    have hdk : ∀ k, cNorm k (dW m) ≤
        C_step k * (tSeq T₀ m) ^ (k + L₀) * cNorm 0 (resError h f I₀ ω ε (W m)) := fun k ↦
      (hdw_k k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (nSeq_le_tSeq hT₀_16 m) _) (hCstep0 k))
        (cNorm_nonneg _ _))
    have hdw0_r₀ : cNorm 0 (dW m) ≤ r₀ / 2 := by
      have hp := real_pow_mul_inv_pow_le (a := 2 + L₀) (b := α₀) (c := 2) ht1 (by omega)
      have hdw2 : cNorm 2 (dW m) ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ :=
        calc cNorm 2 (dW m)
            ≤ C_step 2 * (tSeq T₀ m) ^ (2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹ :=
              (hdk 2).trans (mul_le_mul_of_nonneg_left hEm (by have := hCstep0 2; positivity))
          _ = C_step 2 * ((tSeq T₀ m) ^ (2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹) := by ring
          _ ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (hCstep0 2)
      have hinv : ((tSeq T₀ m) ^ 2)⁻¹ ≤ 2 / T₀ ^ 2 := by
        have h1 := inv_anti₀ (pow_pos hT₀_pos 2)
          (pow_le_pow_left₀ hT₀_pos.le (tSeq_ge_T₀ hT₀_16 m) 2)
        linarith only [h1, show (0 : ℝ) ≤ (T₀ ^ 2)⁻¹ by positivity,
          show (2 : ℝ) / T₀ ^ 2 = 2 * (T₀ ^ 2)⁻¹ by ring]
      calc cNorm 0 (dW m) ≤ cNorm 2 (dW m) := cNorm_mono (by norm_num) _
        _ ≤ C_step 2 * (2 / T₀ ^ 2) := hdw2.trans (mul_le_mul_of_nonneg_left hinv (hCstep0 2))
        _ ≤ ρ := hC2_sum_le_ρ
        _ ≤ r₀ / 2 := by linarith only [hρ_r₀, hr₀_pos]
    refine ⟨hdk, fun s hs ↦ ?_⟩
    have hr := hres_next hdw0_r₀ s hs
    have hq : C_quad * (nSeq T₀ m : ℝ) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2 ≤
        C_quad * (tSeq T₀ m) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W m))) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (nSeq_le_tSeq hT₀_16 m) _) hCquad0) (sq_nonneg _)
    have ht : C_err s * ((nSeq T₀ m : ℝ) ^ (s - K₀))⁻¹ * (1 + cNorm (s + 2) (W m)) ≤
        C_err s * (2 : ℝ) ^ (s - K₀) * ((tSeq T₀ m) ^ (s - K₀))⁻¹ *
          (1 + cNorm (s + 2) (W m)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_nSeq_pow_le hT₀_16 m (s - K₀)) (hCerr0 s))
        (show (0 : ℝ) ≤ 1 + cNorm (s + 2) (W m) by linarith only [cNorm_nonneg (s + 2) (W m)])
      simpa only [mul_assoc] using h1
    exact hr.trans (add_le_add hq ht)
  -- Step 3: Polynomial high-norm growth for arbitrary Sobolev/C^s order
  have hhi_growth : ∀ (s r : ℕ), s + 2 + L₀ ≤ 3 * r → ∀ m : ℕ,
      cNorm (s + 2) (W m) ≤ (2 * C_step (s + 2) / T₀ ^ 2) * (tSeq T₀ m) ^ (2 * r) := by
    intro s r hsr m
    have hsum_le : ∑ j ∈ Finset.range m, cNorm (s + 2) (dW j) ≤
        ∑ j ∈ Finset.range m, (C_step (s + 2) * (tSeq T₀ m) ^ (2 * r)) * ((tSeq T₀ j) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have htj1 : 1 ≤ tSeq T₀ j := by linarith only [tSeq_ge_16 hT₀_16 j]
      have hpow_j : (tSeq T₀ j) ^ (s + 2 + L₀) ≤ (tSeq T₀ m) ^ (2 * r) :=
        calc (tSeq T₀ j) ^ (s + 2 + L₀)
            ≤ (tSeq T₀ j) ^ (3 * r) := pow_le_pow_right₀ htj1 hsr
          _ = ((tSeq T₀ j) ^ 3) ^ r := by rw [pow_mul]
          _ ≤ ((tSeq T₀ m) ^ 2) ^ r :=
              pow_le_pow_left₀ (by positivity) (tSeq_pow_three_le_sq hT₀_16 hjm) r
          _ = (tSeq T₀ m) ^ (2 * r) := by rw [← pow_mul]
      have hinv_j : ((tSeq T₀ j) ^ α₀)⁻¹ ≤ ((tSeq T₀ j) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith only [htj1]) 2) (pow_le_pow_right₀ htj1 (by omega))
      calc cNorm (s + 2) (dW j)
          ≤ C_step (s + 2) * (tSeq T₀ j) ^ (s + 2 + L₀) * ((tSeq T₀ j) ^ α₀)⁻¹ :=
            ((hstep_all j).1 (s + 2)).trans
              (mul_le_mul_of_nonneg_left (hbase j).2.2.1 (by have := hCstep0 (s + 2); positivity))
        _ ≤ C_step (s + 2) * (tSeq T₀ m) ^ (2 * r) * ((tSeq T₀ j) ^ 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_j (hCstep0 (s + 2))) hinv_j
              (by positivity)
              (by have := hCstep0 (s + 2); have := tSeq_ge_16 hT₀_16 m; positivity)
    calc cNorm (s + 2) (W m)
        ≤ ∑ j ∈ Finset.range m, cNorm (s + 2) (dW j) := cNorm_wSeq_le_sum h f I₀ ω ε T₀ (s + 2) m
      _ ≤ (C_step (s + 2) * (tSeq T₀ m) ^ (2 * r)) *
            ∑ j ∈ Finset.range m, ((tSeq T₀ j) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; exact hsum_le
      _ ≤ (C_step (s + 2) * (tSeq T₀ m) ^ (2 * r)) * (2 / T₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_tSeq_sq_le hT₀_16 m)
            (by have := hCstep0 (s + 2); have := tSeq_ge_16 hT₀_16 m; positivity)
      _ = (2 * C_step (s + 2) / T₀ ^ 2) * (tSeq T₀ m) ^ (2 * r) := by ring
  -- Step 4: C^∞ bootstrap — residual decays faster than every power of t_m
  have hboot : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      cNorm 0 (resError h f I₀ ω ε (W m)) ≤ ((tSeq T₀ m) ^ (α₀ + 2 * k))⁻¹ := by
    intro k
    induction k with
    | zero => exact ⟨0, fun m _ ↦ by simpa only [mul_zero, add_zero] using (hbase m).2.2.1⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      let β := 3 * K₀ + k
      let r := 3 * β + 4 + K₀ + L₀ + 2
      let s := 3 * r - 2 - L₀
      have hsr : s + 2 + L₀ = 3 * r := by omega
      have hKs : K₀ ≤ s := by omega
      let C_hi := 2 * C_step (s + 2) / T₀ ^ 2
      have hChi0 : 0 ≤ C_hi := by have := hCstep0 (s + 2); positivity
      let B := max (2 * C_quad) (2 * C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi))
      obtain ⟨M_B, hMB⟩ := exists_tSeq_ge hT₀_16 B
      refine ⟨max M M_B + 1, fun m hm ↦ ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hjM : M ≤ j := by omega
      have hjB : M_B ≤ j := by omega
      have htj16 := tSeq_ge_16 hT₀_16 j
      have htj1 : 1 ≤ tSeq T₀ j := by linarith only [htj16]
      have htjpos : 0 < tSeq T₀ j := by linarith only [htj16]
      have htjB : B ≤ tSeq T₀ j := hMB j hjB
      have hEj : cNorm 0 (resError h f I₀ ω ε (W j)) ≤ ((tSeq T₀ j) ^ (2 * β))⁻¹ := by
        have h1 := hM j hjM
        have he : α₀ + 2 * k = 2 * β := by omega
        rwa [he] at h1
      have ht_next : (tSeq T₀ (j + 1)) ^ (α₀ + 2 * (k + 1)) = (tSeq T₀ j) ^ (3 * β + 3) := by
        have h1 := tSeq_succ_pow_two_mul hT₀_16 j (β + 1)
        have ha : 2 * (β + 1) = α₀ + 2 * (k + 1) := by omega
        have hb : 3 * (β + 1) = 3 * β + 3 := by omega
        rwa [ha, hb] at h1
      rw [ht_next]
      have hq_term : C_quad * (tSeq T₀ j) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W j))) ^ 2 ≤
          (1 / 2 : ℝ) * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ := by
        have hsq : (cNorm 0 (resError h f I₀ ω ε (W j))) ^ 2 ≤ ((tSeq T₀ j) ^ (4 * β))⁻¹ := by
          have h1 := pow_le_pow_left₀ (cNorm_nonneg _ _) hEj 2
          have he : 2 * β * 2 = 4 * β := by omega
          rwa [inv_pow, ← pow_mul, he] at h1
        have hp := real_pow_mul_inv_pow_le_div (a := K₀) (b := 4 * β) (c := 3 * β + 3)
          htj1 (by omega)
        have hCq : C_quad * (tSeq T₀ j)⁻¹ ≤ 1 / 2 := by
          have : 2 * C_quad ≤ tSeq T₀ j := (le_max_left _ _).trans htjB
          rw [← div_eq_mul_inv, div_le_iff₀ htjpos]; linarith only [this]
        calc C_quad * (tSeq T₀ j) ^ K₀ * (cNorm 0 (resError h f I₀ ω ε (W j))) ^ 2
            ≤ C_quad * (tSeq T₀ j) ^ K₀ * ((tSeq T₀ j) ^ (4 * β))⁻¹ :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = C_quad * ((tSeq T₀ j) ^ K₀ * ((tSeq T₀ j) ^ (4 * β))⁻¹) := by ring
          _ ≤ C_quad * ((tSeq T₀ j)⁻¹ * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹) :=
              mul_le_mul_of_nonneg_left hp hCquad0
          _ = (C_quad * (tSeq T₀ j)⁻¹) * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ := by ring
          _ ≤ (1 / 2 : ℝ) * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ :=
              mul_le_mul_of_nonneg_right hCq (by positivity)
      have ht_term : C_err s * (2 : ℝ) ^ (s - K₀) * ((tSeq T₀ j) ^ (s - K₀))⁻¹ *
          (1 + cNorm (s + 2) (W j)) ≤ (1 / 2 : ℝ) * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ := by
        have hhi := hhi_growth s r hsr.le j
        have h1hi : 1 + cNorm (s + 2) (W j) ≤ (1 + C_hi) * (tSeq T₀ j) ^ (2 * r) := by
          have h1 : (1 : ℝ) ≤ (tSeq T₀ j) ^ (2 * r) := one_le_pow₀ htj1
          nlinarith only [hhi, h1]
        have hp := real_pow_mul_inv_pow_le_div (a := 2 * r) (b := s - K₀) (c := 3 * β + 3)
          htj1 (by omega)
        have hCt : (C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi)) * (tSeq T₀ j)⁻¹ ≤ 1 / 2 := by
          have : 2 * C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi) ≤ tSeq T₀ j :=
            (le_max_right _ _).trans htjB
          rw [← div_eq_mul_inv, div_le_iff₀ htjpos]; linarith only [this]
        calc C_err s * (2 : ℝ) ^ (s - K₀) * ((tSeq T₀ j) ^ (s - K₀))⁻¹ *
              (1 + cNorm (s + 2) (W j))
            ≤ C_err s * (2 : ℝ) ^ (s - K₀) * ((tSeq T₀ j) ^ (s - K₀))⁻¹ *
              ((1 + C_hi) * (tSeq T₀ j) ^ (2 * r)) :=
              mul_le_mul_of_nonneg_left h1hi (by have := hCerr0 s; positivity)
          _ = (C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi)) *
              ((tSeq T₀ j) ^ (2 * r) * ((tSeq T₀ j) ^ (s - K₀))⁻¹) := by ring
          _ ≤ (C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi)) *
              ((tSeq T₀ j)⁻¹ * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹) :=
              mul_le_mul_of_nonneg_left hp (by have := hCerr0 s; positivity)
          _ = ((C_err s * (2 : ℝ) ^ (s - K₀) * (1 + C_hi)) * (tSeq T₀ j)⁻¹) *
              ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ := by ring
          _ ≤ (1 / 2 : ℝ) * ((tSeq T₀ j) ^ (3 * β + 3))⁻¹ :=
              mul_le_mul_of_nonneg_right hCt (by positivity)
      exact ((hstep_all j).2 s hKs).trans (by linarith only [hq_term, ht_term])
  -- Step 5: Summability of all C^k norms and smooth limit w = ∑' m, dW m
  have hsum_cNorm : ∀ k : ℕ, Summable fun m ↦ cNorm k (dW m) := by
    intro k
    obtain ⟨M, hM⟩ := hboot k
    rw [← summable_nat_add_iff M]
    have hg : Summable fun m ↦ C_step k * ((tSeq T₀ (m + M)) ^ 2)⁻¹ :=
      ((summable_nat_add_iff M).2 (summable_inv_tSeq_sq hT₀_16)).mul_left (C_step k)
    refine Summable.of_norm_bounded hg fun m ↦ ?_
    rw [Real.norm_of_nonneg (cNorm_nonneg _ _)]
    have ht1 : 1 ≤ tSeq T₀ (m + M) := by linarith only [tSeq_ge_16 hT₀_16 (m + M)]
    have hp := real_pow_mul_inv_pow_le (a := k + L₀) (b := α₀ + 2 * k) (c := 2) ht1 (by omega)
    calc cNorm k (dW (m + M))
        ≤ C_step k * (tSeq T₀ (m + M)) ^ (k + L₀) * ((tSeq T₀ (m + M)) ^ (α₀ + 2 * k))⁻¹ :=
          ((hstep_all (m + M)).1 k).trans
            (mul_le_mul_of_nonneg_left (hM (m + M) (Nat.le_add_left M m))
              (by have := hCstep0 k; positivity))
      _ = C_step k * ((tSeq T₀ (m + M)) ^ (k + L₀) * ((tSeq T₀ (m + M)) ^ (α₀ + 2 * k))⁻¹) := by
          ring
      _ ≤ C_step k * ((tSeq T₀ (m + M)) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (hCstep0 k)
  let w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun φ ↦ ∑' m, dW m φ
  let u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun φ ↦ (w φ).1
  let v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun φ ↦ (w φ).2
  have hw_sm : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_tsum (fun m ↦ contDiff_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m))
      (fun k _ ↦ hsum_cNorm k)
      (fun k m φ _ ↦ norm_iteratedFDeriv_le_cNorm le_rfl
        ((isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)).2 k) φ)
  have hw_per : IsTwoPiPeriodic w := fun φ k ↦
    tsum_congr fun m ↦ isTwoPiPeriodic_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m) φ k
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := hw_sm.fst
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := hw_sm.snd
  have hu_per : IsTwoPiPeriodic u := fun φ k ↦ congrArg Prod.fst (hw_per φ k)
  have hv_per : IsTwoPiPeriodic v := fun φ k ↦ congrArg Prod.snd (hw_per φ k)
  have hsum_val : ∀ φ, Summable fun m ↦ dW m φ := fun φ ↦
    Summable.of_norm_bounded (hsum_cNorm 0) fun m ↦
      norm_apply_le_cNorm_zero (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ
  have hsum_fd : ∀ φ, Summable fun m ↦ fderiv ℝ (dW m) φ := fun φ ↦
    Summable.of_norm_bounded (hsum_cNorm 1) fun m ↦
      norm_fderiv_le_cNorm_one (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ
  have hfd_w : ∀ φ, fderiv ℝ w φ = ∑' m, fderiv ℝ (dW m) φ := fun φ ↦
    fderiv_tsum_apply (hsum_cNorm 1)
      (fun m ↦ (contDiff_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)).differentiable (by simp))
      (fun m x ↦ norm_fderiv_le_cNorm_one
        (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) x)
      (hsum_val 0) φ
  -- Step 6: Uniform C¹ smallness of w and domain containment
  have htsum_c2 : ∑' m, cNorm 2 (dW m) ≤ ρ := by
    have hbd : ∀ m, cNorm 2 (dW m) ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ := fun m ↦ by
      have ht1 : 1 ≤ tSeq T₀ m := by linarith only [tSeq_ge_16 hT₀_16 m]
      have hp := real_pow_mul_inv_pow_le (a := 2 + L₀) (b := α₀) (c := 2) ht1 (by omega)
      calc cNorm 2 (dW m)
          ≤ C_step 2 * (tSeq T₀ m) ^ (2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹ :=
            ((hstep_all m).1 2).trans (mul_le_mul_of_nonneg_left (hbase m).2.2.1
              (by have := hCstep0 2; positivity))
        _ = C_step 2 * ((tSeq T₀ m) ^ (2 + L₀) * ((tSeq T₀ m) ^ α₀)⁻¹) := by ring
        _ ≤ C_step 2 * ((tSeq T₀ m) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hp (hCstep0 2)
    have h1 := (hsum_cNorm 2).tsum_le_tsum hbd ((summable_inv_tSeq_sq hT₀_16).mul_left (C_step 2))
    rw [tsum_mul_left] at h1
    exact h1.trans <| (mul_le_mul_of_nonneg_left (tsum_inv_tSeq_sq_le hT₀_16) (hCstep0 2)).trans
      hC2_sum_le_ρ
  have hw_norm_le : ∀ φ, ‖w φ‖ ≤ ρ := fun φ ↦ by
    have hsn : Summable fun m ↦ ‖dW m φ‖ :=
      Summable.of_norm_bounded (hsum_cNorm 2) fun m ↦ by
        rw [norm_norm]
        exact norm_apply_le_cNorm (k := 2)
          (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ
    exact (norm_tsum_le_tsum_norm hsn).trans <|
      (hsn.tsum_le_tsum (fun m ↦ norm_apply_le_cNorm (k := 2)
        (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ) (hsum_cNorm 2)).trans htsum_c2
  have hfd_norm_le : ∀ φ, ‖fderiv ℝ w φ‖ ≤ ρ := fun φ ↦ by
    rw [hfd_w φ]
    have hsn : Summable fun m ↦ ‖fderiv ℝ (dW m) φ‖ :=
      Summable.of_norm_bounded (hsum_cNorm 2) fun m ↦ by
        rw [norm_norm]
        exact (norm_fderiv_le_cNorm_one
          (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ).trans
          (cNorm_mono (by norm_num) _)
    exact (norm_tsum_le_tsum_norm hsn).trans <|
      (hsn.tsum_le_tsum (fun m ↦ (norm_fderiv_le_cNorm_one
        (isSmoothBounded_newtonStep h f I₀ ω ε (nSeq T₀ m) (W m)) φ).trans
        (cNorm_mono (by norm_num) _)) (hsum_cNorm 2)).trans htsum_c2
  have hvD : ∀ φ, I₀ + v φ ∈ D := fun φ ↦ hr₀_sub <| by
    have h1 : ‖v φ‖ ≤ r₀ :=
      (norm_snd_le (w φ)).trans ((hw_norm_le φ).trans (by linarith only [hρ_r₀, hr₀_pos]))
    simpa [Metric.mem_closedBall, dist_eq_norm] using h1
  -- Step 7: Pass resError(W m) → 0 to obtain exact invariance of the limit torus
  have hres_zero : ∀ φ, resError h f I₀ ω ε w φ = 0 := fun φ ↦ by
    have ht_w : Tendsto (fun m ↦ W m φ) atTop (𝓝 (w φ)) := by
      have hEq : (fun m ↦ W m φ) = fun m ↦ ∑ j ∈ Finset.range m, dW j φ :=
        funext fun m ↦ wSeq_eq_sum_dwSeq h f I₀ ω ε T₀ m φ
      rw [hEq]
      exact (hsum_val φ).hasSum.tendsto_sum_nat
    have ht_fd : Tendsto (fun m ↦ fderiv ℝ (W m) φ) atTop (𝓝 (fderiv ℝ w φ)) := by
      have hEq : (fun m ↦ fderiv ℝ (W m) φ) =
          fun m ↦ ∑ j ∈ Finset.range m, fderiv ℝ (dW j) φ :=
        funext fun m ↦ fderiv_wSeq_eq_sum h f I₀ ω ε T₀ m φ
      rw [hEq, hfd_w φ]
      exact (hsum_fd φ).hasSum.tendsto_sum_nat
    have ht_L : Tendsto (fun m ↦ frameL (W m) φ ω) atTop (𝓝 (frameL w φ ω)) := by
      have h1 : Tendsto (fun m ↦ flatFrameL (ι := ι) ω + fderiv ℝ (W m) φ ω) atTop
          (𝓝 (flatFrameL (ι := ι) ω + fderiv ℝ w φ ω)) :=
        tendsto_const_nhds.add
          (((ContinuousLinearMap.apply ℝ
            (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ω).continuous.tendsto _).comp ht_fd)
      simpa only [frameL_def, add_apply] using h1
    have ht_K : Tendsto (fun m ↦ torusMap I₀ (W m) φ) atTop (𝓝 (torusMap I₀ w φ)) := by
      have h1 : Tendsto (fun m ↦ (φ + (W m φ).1, I₀ + (W m φ).2)) atTop
          (𝓝 (φ + (w φ).1, I₀ + (w φ).2)) :=
        ((continuous_const.add continuous_fst).prodMk
          (continuous_const.add continuous_snd)).continuousAt.tendsto.comp ht_w
      simpa only [torusMap_apply] using h1
    have hX_cont : ContinuousAt (perturbedField h f ε) (torusMap I₀ w φ) :=
      ((contDiffOn_perturbedField hD hh hf_sm ε).contDiffAt
        ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hvD φ⟩)).continuousAt
    have ht_res_lim : Tendsto (fun m ↦ resError h f I₀ ω ε (W m) φ) atTop
        (𝓝 (resError h f I₀ ω ε w φ)) := by
      simpa only [resError_def, Function.comp_apply] using ht_L.sub (hX_cont.tendsto.comp ht_K)
    have ht_res_zero : Tendsto (fun m ↦ resError h f I₀ ω ε (W m) φ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hgeom : Tendsto (fun m : ℕ ↦ (T₀ ^ 2)⁻¹ * (1 / 16 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (T₀ ^ 2)⁻¹
      refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
      have hw_sm := (hbase m).1
      have hw_per := (hbase m).2.1
      have hsb_m := hw_per.isSmoothBounded hw_sm
      have hwD_m : ∀ ψ, I₀ + (W m ψ).2 ∈ D := fun ψ ↦ hr₀_sub <| by
        have h2 : ‖(W m ψ).2‖ ≤ r₀ / 2 := (norm_snd_le (W m ψ)).trans
          ((norm_apply_le_cNorm (k := 2) hsb_m ψ).trans
            ((hw2_all m).trans (by linarith only [hρ_r₀, hr₀_pos])))
        simpa [Metric.mem_closedBall, dist_eq_norm] using
          show ‖(W m ψ).2‖ ≤ r₀ by linarith only [h2, norm_nonneg (W m ψ).2]
      have hE_sb : IsSmoothBounded (resError h f I₀ ω ε (W m)) := by
        have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ (W m)) :=
          (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
        have hX_sm := contDiffOn_perturbedField hD hh hf_sm ε
        have hE_sm : ContDiff ℝ (⊤ : ℕ∞) (resError h f I₀ ω ε (W m)) := by
          have h1 : resError h f I₀ ω ε (W m) = (fun x ↦ frameL (W m) x ω) -
              (perturbedField h f ε ∘ torusMap I₀ (W m)) := by
            funext x; exact resError_def h f I₀ ω ε (W m) x
          rw [h1]
          exact ((contDiff_frameL hw_sm).clm_apply contDiff_const).sub
            (hX_sm.comp_contDiff hK_sm fun x ↦ ⟨mem_univ _, hwD_m x⟩)
        have hE_per : IsTwoPiPeriodic (resError h f I₀ ω ε (W m)) := fun ψ k ↦ by
          have hsh : torusMap I₀ (W m) (ψ + twoPiLatticeVec k) =
              ((ψ + (W m ψ).1) + twoPiLatticeVec k, I₀ + (W m ψ).2) := by
            ext <;> simp [torusMap_apply, hw_per ψ k]; abel
          simp only [resError_def, isTwoPiPeriodic_frameL hw_per ψ k, hsh]
          rw [isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε _ _ (hwD_m ψ) k]; rfl
        exact hE_per.isSmoothBounded hE_sm
      have ht1 : 1 ≤ tSeq T₀ m := by linarith only [tSeq_ge_16 hT₀_16 m]
      have hinv2 : ((tSeq T₀ m) ^ α₀)⁻¹ ≤ ((tSeq T₀ m) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith only [ht1]) 2) (pow_le_pow_right₀ ht1 (by omega))
      exact (norm_apply_le_cNorm_zero hE_sb φ).trans
        (((hbase m).2.2.1.trans hinv2).trans (inv_tSeq_sq_le_geom hT₀_16 m))
    exact tendsto_nhds_unique ht_res_lim ht_res_zero
  -- Step 8: Assemble IsQuasiperiodicInvariantTorus
  have hinv : ∀ φ, fderiv ℝ (torusEmbedding I₀ u v) φ ω =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (perturbedHamiltonian h f ε) (torusEmbedding I₀ u v φ) := fun φ ↦ by
    have h0 := hres_zero φ
    rw [resError_def, sub_eq_zero, ← fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) φ,
      torusMap_eq_torusEmbedding] at h0
    exact h0
  have hH_sm : ContDiffOn ℝ (⊤ : ℕ∞) (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) := by
    have hfun : perturbedHamiltonian h f ε = fun y ↦ h y.2 + ε * f y :=
      funext (perturbedHamiltonian_def h f ε)
    rw [hfun]
    exact (hh.comp (contDiffOn_snd (s := (Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D))
      fun _ hx ↦ hx.2).add (contDiffOn_const.mul hf_sm)
  refine ⟨u, v, hu_sm, hv_sm, isQuasiperiodicInvariantTorus_iff.2
    ⟨hu_per, hv_per, hu_sm.differentiable (by simp), hv_sm.differentiable (by simp),
      hvD, ?_, isIsotropic_of_hamiltonian_invariance hD hH_sm hdioph hu_sm hv_sm hu_per hv_per
        hvD hinv, ?_⟩⟩
  · intro φ
    have hu_lt : ‖u φ‖ < δ := (norm_fst_le (w φ)).trans_lt
      ((hw_norm_le φ).trans_lt (by linarith only [hρ_δ, hδ]))
    have hv_lt : ‖v φ‖ < δ := (norm_snd_le (w φ)).trans_lt
      ((hw_norm_le φ).trans_lt (by linarith only [hρ_δ, hδ]))
    have hfdu_eq : fderiv ℝ u φ =
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
          (fderiv ℝ w φ) := ((hw_sm.differentiable (by simp) φ).hasFDerivAt.fst).fderiv
    have hfdv_eq : fderiv ℝ v φ =
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp
          (fderiv ℝ w φ) := ((hw_sm.differentiable (by simp) φ).hasFDerivAt.snd).fderiv
    have hfdu_le : ‖fderiv ℝ u φ‖ ≤ ‖fderiv ℝ w φ‖ := by
      rw [hfdu_eq]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦
        (norm_fst_le (fderiv ℝ w φ a)).trans ((fderiv ℝ w φ).le_opNorm a)
    have hfdv_le : ‖fderiv ℝ v φ‖ ≤ ‖fderiv ℝ w φ‖ := by
      rw [hfdv_eq]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦
        (norm_snd_le (fderiv ℝ w φ a)).trans ((fderiv ℝ w φ).le_opNorm a)
    exact ⟨hu_lt, hv_lt, hfdu_le.trans_lt ((hfd_norm_le φ).trans_lt (by linarith only [hρ_δ, hδ])),
      hfdv_le.trans_lt ((hfd_norm_le φ).trans_lt (by linarith only [hρ_δ, hδ]))⟩
  · intro φ t
    have hK_diff : Differentiable ℝ (torusEmbedding I₀ u v) :=
      (differentiable_id.add (hu_sm.differentiable (by simp))).prodMk
        (differentiable_const I₀ |>.add (hv_sm.differentiable (by simp)))
    have hline : HasDerivAt (fun s : ℝ ↦ φ + s • ω) ω t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const ω).const_add φ
    have hcomp := (hK_diff (φ + t • ω)).hasFDerivAt.comp_hasDerivAt t hline
    simpa only [Function.comp_def, hinv (φ + t • ω)] using hcomp

end SmoothKam

end Dynamics
