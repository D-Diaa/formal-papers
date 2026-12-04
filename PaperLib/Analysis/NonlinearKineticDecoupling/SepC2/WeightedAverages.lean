module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.ModelPhaseGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.MultilinearKakeya

/-!
# Critical Decoupling Exponents, Weighted Cube Averages, and Rescaled Kakeya

Under standard Lean axioms, analytic infrastructure supporting Bourgain–Demeter ball inflation:

* Critical and intermediate exponents `critExp k = 2(k + 3)/(k + 1)`,
  `midExp k = 2(k + 3)/(k + 2)`, and polynomial decay exponent `ballDecayExp k = 2(k + 2)^2`,
  together with exact log-convexity and Multilinear Kakeya algebraic identities.
* Polynomially weighted $L^r$ cube averages `weightedCubeAvg E c R r g`, sharp constant-$1$
  log-convexity `midExp k` between `2` and `critExp k`, and Jensen monotonicity.
* Weighted local $L^2$ orthogonality on `sepPolyWt E c R` (derived from
  `LocalConstancy.lintegral_norm_sq_sum_cube_le` via lattice shift-averaging), plus its
  specialization to partial cube tilings.
* Affine-box disjoint-sum integration (`sum_setLIntegral_affine_intCubes_le`), rescaled
  transverse Multilinear Kakeya (`multilinearKakeya_radius`), and elementary `ENNReal` power/sum
  and `Nat.clog` bounds.

## Main declarations

* Exponents and `ENNReal` / `Nat.clog` inequalities:
  `MeasureTheory.critExp`, `MeasureTheory.critExp_def`,
  `MeasureTheory.midExp`, `MeasureTheory.midExp_def`,
  `MeasureTheory.ballDecayExp`, `MeasureTheory.ballDecayExp_def`,
  `MeasureTheory.midExp_inv_avg`, `MeasureTheory.critExp_div_midExp_mul_dim`,
  `MeasureTheory.midExp_pigeonhole_exp`, `MeasureTheory.midExp_half_div_eq`,
  `MeasureTheory.ennreal_tsum_pi_prod`, `MeasureTheory.ennreal_finset_sum_rpow_le`,
  `MeasureTheory.ennreal_tsum_mul_le_l2`, `MeasureTheory.ennreal_tsum_fin_prod_le`,
  `MeasureTheory.ennreal_tsum_finset_sum_rpow_le`, `MeasureTheory.clog_add_one_le_rpow`.
* Weighted cube averages and local $L^2$ orthogonality:
  `MeasureTheory.weightedCubeAvg`, `MeasureTheory.weightedCubeAvg_def`,
  `MeasureTheory.weightedCubeAvg_rpow`, `MeasureTheory.weightedCubeAvg_midExp_le`,
  `MeasureTheory.linteg_sepPolyWt_le`, `MeasureTheory.weightedCubeAvg_mono_exp_uniform`,
  `MeasureTheory.weightedCubeAvg_mono_exp`,
  `MeasureTheory.lintegral_norm_sq_sum_polyWeight_le`,
  `MeasureTheory.weightedCubeAvg_sq_sum_le_of_tiling`.
* Affine dual-box integration and rescaled Multilinear Kakeya:
  `MeasureTheory.setLIntegral_comp_affine_adjoint`,
  `MeasureTheory.sum_setLIntegral_affine_intCubes_le`,
  `MeasureTheory.multilinearKakeya_radius`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Exponents and Elementary `ENNReal` Bounds -/

section ExponentsAndHelpers

/-- Critical decoupling exponent `2 * (k + 3) / (k + 1)` for a `(k + 1)`-dimensional hypersurface
in `ℝ^{k + 2}`. -/
noncomputable def critExp (k : ℕ) : ℝ := 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ)

/-- Definitional formula for the critical decoupling exponent `critExp k`. -/
lemma critExp_def (k : ℕ) : critExp k = 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) := rfl

/-- Intermediate ball-inflation exponent `2 * (k + 3) / (k + 2)`. -/
noncomputable def midExp (k : ℕ) : ℝ := 2 * ((k + 1 : ℝ) + 2) / ((k + 1 : ℝ) + 1)

/-- Definitional formula for the intermediate ball-inflation exponent `midExp k`. -/
lemma midExp_def (k : ℕ) : midExp k = 2 * ((k + 1 : ℝ) + 2) / ((k + 1 : ℝ) + 1) := rfl

/-- Polynomial weight decay exponent `2 * (k + 2)^2`, chosen strictly above `(k + 1) * (k + 2)` and
`(k + 2)^2` so all ball-inflation tails and shifted Kakeya sums converge uniformly. -/
def ballDecayExp (k : ℕ) : ℝ := 2 * ((k + 2 : ℝ) ^ 2)

/-- Definitional formula for the polynomial weight decay exponent `ballDecayExp k`. -/
lemma ballDecayExp_def (k : ℕ) : ballDecayExp k = 2 * ((k + 2 : ℝ) ^ 2) := rfl

/-- Critical decoupling exponent at `k = 0` (planar curves) equals `6`. -/
@[simp]
lemma critExp_zero : critExp 0 = 6 := by rw [critExp_def]; norm_num

/-- Intermediate ball-inflation exponent at `k = 0` equals `3`. -/
@[simp]
lemma midExp_zero : midExp 0 = 3 := by rw [midExp_def]; norm_num

/-- Polynomial weight decay exponent at `k = 0` equals `8`. -/
@[simp]
lemma ballDecayExp_zero : ballDecayExp 0 = 8 := by rw [ballDecayExp_def]; norm_num

/-- The critical decoupling exponent `critExp k` is strictly greater than `2`. -/
lemma critExp_gt_two (k : ℕ) : 2 < critExp k := by
  rw [critExp_def]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
  linarith

/-- Strict positivity of `critExp k`. -/
lemma critExp_pos (k : ℕ) : 0 < critExp k := by linarith [critExp_gt_two k]

/-- Upper bound `critExp k ≤ 6` for every `k : ℕ`. -/
lemma critExp_le_six (k : ℕ) : critExp k ≤ 6 := by
  rw [critExp_def]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- The intermediate ball-inflation exponent `midExp k` is strictly greater than `2`. -/
lemma midExp_gt_two (k : ℕ) : 2 < midExp k := by
  rw [midExp_def]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ) + 1)]
  linarith

/-- Strict positivity of `midExp k`. -/
lemma midExp_pos (k : ℕ) : 0 < midExp k := by linarith [midExp_gt_two k]

/-- Upper bound `midExp k ≤ 3` for every `k : ℕ`. -/
lemma midExp_le_three (k : ℕ) : midExp k ≤ 3 := by
  rw [midExp_def]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ) + 1)]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Strict ordering `midExp k < critExp k` between the intermediate and critical exponents. -/
lemma midExp_lt_critExp (k : ℕ) : midExp k < critExp k := by
  rw [midExp_def, critExp_def]
  have h1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (k + 1 : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- Log-convexity identity showing `1 / midExp k` is the midpoint of `1 / 2` and `1 / critExp k`.
-/
lemma midExp_inv_avg (k : ℕ) :
    1 / midExp k = (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / critExp k) := by
  rw [midExp_def, critExp_def]
  field_simp
  ring

/-- Dimension-scaling ratio `critExp k / (midExp k * (k + 2)) = 1 / (k + 1)` for Multilinear
Kakeya. -/
lemma critExp_div_midExp_mul_dim (k : ℕ) :
    critExp k / (midExp k * (k + 2 : ℝ)) = 1 / (k + 1 : ℝ) := by
  rw [midExp_def, critExp_def]
  field_simp
  ring

/-- Exponent matching identity used in the ball-inflation pigeonholing step. -/
lemma midExp_pigeonhole_exp (k : ℕ) :
    (midExp k / 2 - 1) / (k + 1 : ℝ) =
      (1 / 2 - 1 / midExp k) * critExp k / (k + 2 : ℝ) := by
  rw [midExp_def, critExp_def]
  field_simp
  ring

/-- Ratio identity `(midExp k / 2) / (k + 1) = critExp k / (2 * (k + 2))`. -/
lemma midExp_half_div_eq (k : ℕ) :
    (midExp k / 2) / (k + 1 : ℝ) = critExp k / (2 * (k + 2 : ℝ)) := by
  rw [midExp_def, critExp_def]
  field_simp
  ring

/-- Strict positivity of the polynomial decay exponent `ballDecayExp k`. -/
lemma ballDecayExp_pos (k : ℕ) : 0 < ballDecayExp k := by
  rw [ballDecayExp_def]; positivity

/-- The ambient dimension `k + 2` is strictly smaller than `ballDecayExp k`. -/
lemma dim_lt_ballDecayExp (k : ℕ) : (k + 2 : ℝ) < ballDecayExp k := by
  rw [ballDecayExp_def]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- The ambient dimension `k + 2` is strictly smaller than `ballDecayExp k / (k + 1)`. -/
lemma dim_lt_ballDecayExp_div (k : ℕ) :
    (k + 2 : ℝ) < ballDecayExp k / (k + 1 : ℝ) := by
  rw [ballDecayExp_def]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Distributing a nonnegative real exponent across a finite product in `ℝ≥0∞`. -/
lemma sepC2_finset_prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

/-- Swapping a `tsum` and a finite `Finset.sum` in `ℝ≥0∞`. -/
lemma sepC2_tsum_finset_sum {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    ∑' x : α, ∑ i ∈ s, f x i = ∑ i ∈ s, ∑' x : α, f x i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

/-- Product-of-`tsum` identity over `Fin n → α` in `ℝ≥0∞`. -/
theorem ennreal_tsum_pi_prod {α : Type*} :
    ∀ {n : ℕ} (g : Fin n → α → ℝ≥0∞),
      ∑' m : Fin n → α, ∏ i : Fin n, g i (m i) = ∏ i : Fin n, ∑' a : α, g i a
  | 0, g => by
    rw [tsum_eq_single (fun i ↦ Fin.elim0 i)
      (fun m hm ↦ absurd (funext fun i ↦ Fin.elim0 i) hm)]
    simp
  | n + 1, g => by
    let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)
    rw [← e.tsum_eq]
    simp_rw [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennreal_tsum_pi_prod (fun i a ↦ g i.succ a)]

/-- Elementary finite-sum `rpow` upper bound `(∑ i ∈ s, a i) ^ r ≤ (#s) ^ r * ∑ i ∈ s, a i ^ r`
for all `r > 0` in `ℝ≥0∞`. -/
theorem ennreal_finset_sum_rpow_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) :
    (∑ i ∈ s, a i) ^ r ≤ ENNReal.ofReal ((s.card : ℝ) ^ r) * ∑ i ∈ s, a i ^ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hr]
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image a hs
  have hsum : ∑ i ∈ s, a i ≤ (s.card : ℝ≥0∞) * a i₀ := by
    calc ∑ i ∈ s, a i ≤ ∑ _ ∈ s, a i₀ := Finset.sum_le_sum fun i hi ↦ hmax i hi
      _ = (s.card : ℝ≥0∞) * a i₀ := by simp
  calc (∑ i ∈ s, a i) ^ r
      ≤ ((s.card : ℝ≥0∞) * a i₀) ^ r := ENNReal.rpow_le_rpow hsum hr.le
    _ = ENNReal.ofReal ((s.card : ℝ) ^ r) * a i₀ ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
          show (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) from (ENNReal.ofReal_natCast _).symm,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hr.le]
    _ ≤ ENNReal.ofReal ((s.card : ℝ) ^ r) * ∑ i ∈ s, a i ^ r :=
        mul_le_mul_right
          (Finset.single_le_sum (f := fun i ↦ a i ^ r) (fun _ _ ↦ zero_le) hi₀) _

/-- Cauchy–Schwarz inequality for `tsum` in `ℝ≥0∞`:
`∑' i, a i * b i ≤ (∑' i, a i ^ 2) ^ (1/2) * (∑' i, b i ^ 2) ^ (1/2)`. -/
theorem ennreal_tsum_mul_le_l2 {α : Type*} (a b : α → ℝ≥0∞) :
    ∑' i, a i * b i ≤
      (∑' i, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (∑' i, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hfin : ∀ s : Finset α, ∑ i ∈ s, a i * b i ≤
      (∑' i, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (∑' i, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := fun s ↦ by
    have hcs : ∑ i ∈ s, a i * b i ≤
        (∑ i ∈ s, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, b i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hpq : Real.HolderConjugate (2 : ℝ) 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      simpa only [one_div] using ENNReal.inner_le_Lp_mul_Lq s a b hpq
    exact hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
      (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity)))
  rw [tsum_eq_iSup_sum]
  exact iSup_le hfin

/-- Generalized Hölder inequality for `Fin m`-indexed products summed over a countable type in
`ℝ≥0∞`: `∑' x, ∏ j : Fin m, a j x ≤ ∏ j : Fin m, (∑' x, a j x ^ (m : ℝ)) ^ (1 / (m : ℝ))`. -/
theorem ennreal_tsum_fin_prod_le {α : Type*} {m : ℕ} (hm : 0 < m)
    (a : Fin m → α → ℝ≥0∞) :
    ∑' x, ∏ j : Fin m, a j x ≤
      ∏ j : Fin m, (∑' x, a j x ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
  have hfin : ∀ s : Finset α, ∑ x ∈ s, ∏ j : Fin m, a j x ≤
      ∏ j : Fin m, (∑' x, a j x ^ (m : ℝ)) ^ (1 / (m : ℝ)) := fun s ↦ by
    have hstep : ∀ (t : Finset (Fin m)), t.Nonempty →
        ∀ (b : Fin m → α → ℝ≥0∞),
          ∑ x ∈ s, ∏ j ∈ t, b j x ≤
            ∏ j ∈ t, (∑ x ∈ s, b j x ^ (t.card : ℝ)) ^ (1 / (t.card : ℝ)) := by
      intro t ht
      induction t using Finset.induction with
      | empty => exact absurd ht Finset.not_nonempty_empty
      | insert j₀ t hj₀ ih =>
        intro b
        rcases t.eq_empty_or_nonempty with rfl | ht_ne
        · simp
        · have ht_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht_ne.card_pos
          let p₁ : ℝ := ((t.card : ℝ) + 1)
          let q₁ : ℝ := ((t.card : ℝ) + 1) / (t.card : ℝ)
          have hq₁_pos : 0 < q₁ := div_pos (by positivity) ht_pos
          have hpq : p₁.HolderConjugate q₁ := Real.holderConjugate_iff.mpr
            ⟨by dsimp [p₁]; linarith, by dsimp [p₁, q₁]; field_simp [ht_pos.ne']; ring⟩
          have hcard : ((insert j₀ t).card : ℝ) = (t.card : ℝ) + 1 := by
            rw [Finset.card_insert_of_notMem hj₀]; push_cast; rfl
          have h1 := ENNReal.inner_le_Lp_mul_Lq s (fun x ↦ b j₀ x)
            (fun x ↦ ∏ j ∈ t, b j x) hpq
          have h2 : ∑ x ∈ s, (∏ j ∈ t, b j x) ^ q₁ ≤
              ∏ j ∈ t, (∑ x ∈ s, (b j x ^ q₁) ^ (t.card : ℝ)) ^ (1 / (t.card : ℝ)) := by
            have heq : ∀ x, (∏ j ∈ t, b j x) ^ q₁ = ∏ j ∈ t, (b j x ^ q₁) := fun x ↦
              sepC2_finset_prod_rpow t (fun j ↦ b j x) hq₁_pos.le
            simp_rw [heq]
            exact ih ht_ne (fun j x ↦ b j x ^ q₁)
          have h2pow := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / q₁)
          rw [sepC2_finset_prod_rpow t _ (by positivity)] at h2pow
          have h2simp : ∏ j ∈ t,
                ((∑ x ∈ s, (b j x ^ q₁) ^ (t.card : ℝ)) ^ (1 / (t.card : ℝ))) ^ (1 / q₁) =
              ∏ j ∈ t, (∑ x ∈ s, b j x ^ p₁) ^ (1 / p₁) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← ENNReal.rpow_mul,
              show (1 / (t.card : ℝ)) * (1 / q₁) = 1 / p₁ by
                dsimp [p₁, q₁]; field_simp [ht_pos.ne']]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← ENNReal.rpow_mul,
              show q₁ * (t.card : ℝ) = p₁ by dsimp [p₁, q₁]; field_simp [ht_pos.ne']]
          rw [h2simp] at h2pow
          calc ∑ x ∈ s, ∏ j ∈ insert j₀ t, b j x
              = ∑ x ∈ s, b j₀ x * ∏ j ∈ t, b j x :=
                Finset.sum_congr rfl fun x _ ↦ Finset.prod_insert hj₀
            _ ≤ (∑ x ∈ s, b j₀ x ^ p₁) ^ (1 / p₁) *
                  (∑ x ∈ s, (∏ j ∈ t, b j x) ^ q₁) ^ (1 / q₁) := h1
            _ ≤ (∑ x ∈ s, b j₀ x ^ p₁) ^ (1 / p₁) *
                  ∏ j ∈ t, (∑ x ∈ s, b j x ^ p₁) ^ (1 / p₁) := mul_le_mul_right h2pow _
            _ = ∏ j ∈ insert j₀ t, (∑ x ∈ s, b j x ^ ((insert j₀ t).card : ℝ)) ^
                  (1 / ((insert j₀ t).card : ℝ)) := by
                rw [Finset.prod_insert hj₀, hcard]
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hb := hstep Finset.univ hne a
    simp only [Finset.card_univ, Fintype.card_fin] at hb
    exact hb.trans (Finset.prod_le_prod fun j _ ↦
      ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
  rw [tsum_eq_iSup_sum]
  exact iSup_le hfin

/-- Minkowski's inequality for `ℓ^r` (`r ≥ 1`) with finite inner sum and countable outer `tsum` in
`ℝ≥0∞`: `(∑' x, (∑ i ∈ s, a i x) ^ r) ^ (1/r) ≤ ∑ i ∈ s, (∑' x, a i x ^ r) ^ (1/r)`. -/
theorem ennreal_tsum_finset_sum_rpow_le {α ι : Type*} (s : Finset ι)
    (a : ι → α → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑' x, (∑ i ∈ s, a i x) ^ r) ^ (1 / r) ≤
      ∑ i ∈ s, (∑' x, a i x ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have htri : ∀ f g : α → ℝ≥0∞,
      (∑' x, (f x + g x) ^ r) ^ (1 / r) ≤
        (∑' x, f x ^ r) ^ (1 / r) + (∑' x, g x ^ r) ^ (1 / r) := fun f g ↦ by
    have hfin : ∀ t : Finset α,
        (∑ x ∈ t, (f x + g x) ^ r) ^ (1 / r) ≤
          (∑' x, f x ^ r) ^ (1 / r) + (∑' x, g x ^ r) ^ (1 / r) := fun t ↦ by
      have h1 := ENNReal.Lp_add_le t f g hr
      exact h1.trans (add_le_add
        (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity))
        (ENNReal.rpow_le_rpow (sum_le_tsum t) (by positivity)))
    have hpow : ∑' x, (f x + g x) ^ r ≤
        ((∑' x, f x ^ r) ^ (1 / r) + (∑' x, g x ^ r) ^ (1 / r)) ^ r := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun t ↦ ?_
      have ht := ENNReal.rpow_le_rpow (hfin t) hr0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at ht
    have hrt := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / r)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one] at hrt
  classical
  induction s using Finset.induction with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (htri (a i) (fun x ↦ ∑ j ∈ s, a j x)).trans (add_le_add le_rfl ih)

/-- Elementary `log`-vs-`rpow` bound: for every `ε > 0`, there is `C > 0` such that
`1 + Nat.clog 2 m ≤ C * m ^ ε` for all `m ≥ 1`. -/
theorem clog_add_one_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((Nat.clog 2 m + 1 : ℕ) : ℝ) ≤ C * (m : ℝ) ^ ε := by
  let C : ℝ := 2 + 1 / (Real.log 2 * ε)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hme_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm_ge1 hε.le
  have hclog : (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm_gt1
    · simp
    · have hprev : (2 : ℕ) ^ (Nat.clog 2 m - 1) < m := by
        have hpos : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two hm_gt1
        have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := Nat.sub_lt hpos Nat.zero_lt_one
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).mp hlt
      have hprev_r : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hprev
      have hlog_le : Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hprev_r.le
      rw [Real.log_pow] at hlog_le
      have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr hlog_le
      have hpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos one_lt_two hm_gt1
      rw [Nat.cast_sub hpos, Nat.cast_one] at hdiv
      linarith
  have hlog_rpow : Real.log (m : ℝ) ≤ (m : ℝ) ^ ε / ε := by
    have h1 := Real.log_le_self (Real.rpow_pos_of_pos hm_pos ε).le
    rw [Real.log_rpow hm_pos] at h1
    exact (le_div_iff₀ hε).mpr (by linarith)
  have hdiv2 : Real.log (m : ℝ) / Real.log 2 ≤ (1 / (Real.log 2 * ε)) * (m : ℝ) ^ ε := by
    calc Real.log (m : ℝ) / Real.log 2
        ≤ ((m : ℝ) ^ ε / ε) / Real.log 2 := div_le_div_of_nonneg_right hlog_rpow hlog2.le
      _ = (1 / (Real.log 2 * ε)) * (m : ℝ) ^ ε := by ring
  push_cast
  calc (Nat.clog 2 m : ℝ) + 1 ≤ Real.log (m : ℝ) / Real.log 2 + 2 := by linarith
    _ ≤ (1 / (Real.log 2 * ε)) * (m : ℝ) ^ ε + 2 * (m : ℝ) ^ ε := by nlinarith
    _ = C * (m : ℝ) ^ ε := by dsimp [C]; ring

end ExponentsAndHelpers

/-! ### Section 2: Weighted Cube Averages, Log-Convexity, and Jensen Monotonicity -/

section WeightedAverages

/-- Polynomially weighted $L^r$ average over the cube `hypersurfaceCube c R`:
`(R^{-n} ∫ ‖g x‖^r sepPolyWt E c R x dx)^{1 / r}` in `ℝ≥0∞`. -/
noncomputable def weightedCubeAvg {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R r : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (R ^ (-(n : ℝ))) *
    ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c R x)) ^ (1 / r)

/-- Definitional formula for the polynomially weighted $L^r$ cube average `weightedCubeAvg`. -/
lemma weightedCubeAvg_def {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R r : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedCubeAvg E c R r g =
      (ENNReal.ofReal (R ^ (-(n : ℝ))) *
        ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c R x)) ^ (1 / r) :=
  rfl

/-- Raising `weightedCubeAvg E c R r g` to the `r`-th power (`r > 0`) recovers the normalized
weighted integral. -/
lemma weightedCubeAvg_rpow {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {r : ℝ} (hr : 0 < r) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedCubeAvg E c R r g ^ r =
      ENNReal.ofReal (R ^ (-(n : ℝ))) *
        ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c R x) := by
  rw [weightedCubeAvg_def, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- Exact constant-`1` log-convexity of `weightedCubeAvg` at the intermediate exponent `midExp k`
between `2` and `critExp k`. -/
theorem weightedCubeAvg_midExp_le {k : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin (k + 2)))
    {R : ℝ} (hR : 0 < R) (g : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
    (hg : Measurable g) :
    weightedCubeAvg E c R (midExp k) g ≤
      weightedCubeAvg E c R 2 g ^ ((1 : ℝ) / 2) *
        weightedCubeAvg E c R (critExp k) g ^ ((1 : ℝ) / 2) := by
  let q : ℝ := midExp k
  let p : ℝ := critExp k
  have hq : 0 < q := midExp_pos k
  have hp : 0 < p := critExp_pos k
  have hq3 : q ≤ 3 := midExp_le_three k
  have hqp : q < p := midExp_lt_critExp k
  let r₁ : ℝ := 4 / q
  let r₂ : ℝ := 2 * p / q
  have hr₁ : 1 < r₁ := (one_lt_div hq).mpr (by linarith)
  have hr₂ : 1 < r₂ := (one_lt_div hq).mpr (by linarith)
  have hconj : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.mpr
    ⟨hr₁, by
      have havg : 1 / q = (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / p) := midExp_inv_avg k
      dsimp only [r₁, r₂]
      field_simp [hq.ne', hp.ne'] at havg ⊢
      linarith⟩
  let w : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (sepPolyWt E c R x)
  have hw_meas : Measurable w := measurable_ofReal_polyWeight hR c
  let f₁ : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ :=
    fun x ↦ (‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁)
  let f₂ : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ :=
    fun x ↦ (‖g x‖ₑ ^ p * w x) ^ (1 / r₂)
  have hf₁ : AEMeasurable f₁ volume :=
    ((hg.eNorm.pow_const 2).mul hw_meas).pow_const (1 / r₁) |>.aemeasurable
  have hf₂ : AEMeasurable f₂ volume :=
    ((hg.eNorm.pow_const p).mul hw_meas).pow_const (1 / r₂) |>.aemeasurable
  have hpt : ∀ x, ‖g x‖ₑ ^ q * w x = f₁ x * f₂ x := fun x ↦ by
    dsimp only [f₁, f₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    calc ‖g x‖ₑ ^ q * w x
        = (‖g x‖ₑ ^ (2 * (1 / r₁)) * ‖g x‖ₑ ^ (p * (1 / r₂))) *
            (w x ^ (1 / r₁) * w x ^ (1 / r₂)) := by
          rw [← ENNReal.rpow_add_of_nonneg (y := 2 * (1 / r₁)) (z := p * (1 / r₂))
              (by positivity) (by positivity),
            ← ENNReal.rpow_add_of_nonneg (y := 1 / r₁) (z := 1 / r₂)
              (by positivity) (by positivity),
            show (1 / r₁) + (1 / r₂) = 1 by
              simpa only [one_div] using hconj.inv_add_inv_eq_one,
            ENNReal.rpow_one,
            show 2 * (1 / r₁) + p * (1 / r₂) = q by
              dsimp [r₁, r₂]; field_simp [hq.ne', hp.ne']; ring]
      _ = ‖g x‖ₑ ^ (2 * (1 / r₁)) * w x ^ (1 / r₁) *
            (‖g x‖ₑ ^ (p * (1 / r₂)) * w x ^ (1 / r₂)) := by ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf₁ hf₂
  have hf₁_pow : ∀ x, f₁ x ^ r₁ = ‖g x‖ₑ ^ (2 : ℝ) * w x := fun x ↦ by
    dsimp only [f₁]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hf₂_pow : ∀ x, f₂ x ^ r₂ = ‖g x‖ₑ ^ p * w x := fun x ↦ by
    dsimp only [f₂]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hhold' : ∫⁻ x, ‖g x‖ₑ ^ q * w x ≤
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁) *
        (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂) := by
    have h1 : (∫⁻ x, (f₁ * f₂) x) = ∫⁻ x, ‖g x‖ₑ ^ q * w x :=
      lintegral_congr fun x ↦ (hpt x).symm
    have h2 : (∫⁻ x, f₁ x ^ r₁) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x := lintegral_congr hf₁_pow
    have h3 : (∫⁻ x, f₂ x ^ r₂) = ∫⁻ x, ‖g x‖ₑ ^ p * w x := lintegral_congr hf₂_pow
    rwa [h1, h2, h3] at hhold
  let V : ℝ≥0∞ := ENNReal.ofReal (R ^ (-((k + 2 : ℕ) : ℝ)))
  have hV_split : V = V ^ (1 / r₁) * V ^ (1 / r₂) := by
    rw [← ENNReal.rpow_add_of_nonneg (y := 1 / r₁) (z := 1 / r₂)
        (by positivity) (by positivity),
      show (1 / r₁) + (1 / r₂) = 1 by
        simpa only [one_div] using hconj.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hpow : V * ∫⁻ x, ‖g x‖ₑ ^ q * w x ≤
      (V * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁) *
        (V * ∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂) := by
    calc V * ∫⁻ x, ‖g x‖ₑ ^ q * w x
        ≤ V * ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁) *
            (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂)) := mul_le_mul_right hhold' V
      _ = (V ^ (1 / r₁) * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁)) *
            (V ^ (1 / r₂) * (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂)) := by
          conv_lhs => rw [hV_split]
          ring
      _ = (V * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁) *
            (V * ∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  calc weightedCubeAvg E c R q g
      = (V * ∫⁻ x, ‖g x‖ₑ ^ q * w x) ^ (1 / q) := rfl
    _ ≤ ((V * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁) *
          (V * ∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hpow (by positivity)
    _ = ((V * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * w x) ^ (1 / r₁)) ^ (1 / q) *
          ((V * ∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / r₂)) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = weightedCubeAvg E c R 2 g ^ ((1 : ℝ) / 2) *
          weightedCubeAvg E c R p g ^ ((1 : ℝ) / 2) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / r₁) * (1 / q) = (1 / 2 : ℝ) * (1 / 2) by
            dsimp [r₁]; field_simp [hq.ne']; ring,
          show (1 / r₂) * (1 / q) = (1 / p) * (1 / 2) by
            dsimp [r₂]; field_simp [hq.ne', hp.ne'],
          ENNReal.rpow_mul, ENNReal.rpow_mul]
        rfl

/-- Total mass of `R^{-n} sepPolyWt E c R` is bounded uniformly in `c` and `R > 0` whenever
`E > n`. -/
theorem linteg_sepPolyWt_le {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ENNReal.ofReal (R ^ (-(n : ℝ))) * ∫⁻ x, ENNReal.ofReal (sepPolyWt E c R x) ≤
        ENNReal.ofReal C := by
  have hE0 : 0 ≤ E := le_trans (Nat.cast_nonneg n) hE.le
  obtain ⟨C₀, hC₀, hsum⟩ := tsum_polyWeight_intLattice_le (n := n) hE
  have hsum0 : ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) ≤
      ENNReal.ofReal C₀ := by
    simpa only [zero_sub, norm_neg] using hsum 0
  let C : ℝ := (1 + Real.sqrt n) ^ E * C₀
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun c R hR ↦ ?_⟩
  have h1 := lintegral_mul_decay_le_tsum_cube hE0 hR c (fun _ ↦ (1 : ℝ≥0∞))
  simp only [one_mul, setLIntegral_one, volume_hypersurfaceCube c hR.le] at h1
  have hmul_cancel : ENNReal.ofReal (R ^ (-(n : ℝ))) * ENNReal.ofReal (R ^ n) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast R n,
      ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal (R ^ (-(n : ℝ))) * ∫⁻ x, ENNReal.ofReal (sepPolyWt E c R x)
      ≤ ENNReal.ofReal (R ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              ENNReal.ofReal (R ^ n)) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
          (∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E))) *
          (ENNReal.ofReal (R ^ (-(n : ℝ))) * ENNReal.ofReal (R ^ n)) := by
        rw [ENNReal.tsum_mul_right]; ring
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
          ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) := by
        rw [hmul_cancel, mul_one]
    _ ≤ ENNReal.ofReal ((1 + Real.sqrt n) ^ E) * ENNReal.ofReal C₀ :=
        mul_le_mul_right hsum0 _
    _ = ENNReal.ofReal C := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- Uniform Jensen monotonicity of `weightedCubeAvg`: for `E > n`, there exists a uniform base
`C_w(n, E) > 0` independent of `r₁, r₂, c, R, g` such that for all `0 < r₁ ≤ r₂`,
`weightedCubeAvg E c R r₁ g ≤ C_w ^ (1 / r₁ - 1 / r₂) * weightedCubeAvg E c R r₂ g`. -/
theorem weightedCubeAvg_mono_exp_uniform {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      ∀ (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        ∀ (g : EuclideanSpace ℝ (Fin n) → ℂ), Measurable g →
          weightedCubeAvg E c R r₁ g ≤
            ENNReal.ofReal (C_w ^ (1 / r₁ - 1 / r₂)) * weightedCubeAvg E c R r₂ g := by
  obtain ⟨C_w, hC_w, hw_mass⟩ := linteg_sepPolyWt_le (n := n) hE
  refine ⟨C_w, hC_w, fun {r₁ r₂} hr₁ hle c R hR g hg ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
  let s : ℝ := r₂ / r₁
  let s' : ℝ := r₂ / (r₂ - r₁)
  have hs : 1 < s := (one_lt_div hr₁).mpr hlt
  have hconj : s.HolderConjugate s' := Real.holderConjugate_iff.mpr
    ⟨hs, by dsimp [s, s']; field_simp [hr₂.ne', (sub_pos.mpr hlt).ne']; ring⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (sepPolyWt E c R x)
  have hw_meas : Measurable w := measurable_ofReal_polyWeight hR c
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ (‖g x‖ₑ ^ r₂ * w x) ^ (1 / s)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ w x ^ (1 / s')
  have hf₁ : AEMeasurable f₁ volume :=
    (((hg.eNorm.pow_const r₂).mul hw_meas).pow_const (1 / s)).aemeasurable
  have hf₂ : AEMeasurable f₂ volume := (hw_meas.pow_const (1 / s')).aemeasurable
  have hpt : ∀ x, ‖g x‖ₑ ^ r₁ * w x = f₁ x * f₂ x := fun x ↦ by
    dsimp only [f₁, f₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show r₂ * (1 / s) = r₁ by dsimp [s]; field_simp [hr₁.ne', hr₂.ne'],
      mul_assoc, ← ENNReal.rpow_add_of_nonneg (y := 1 / s) (z := 1 / s')
        (by positivity) (by positivity),
      show (1 / s) + (1 / s') = 1 by simpa only [one_div] using hconj.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf₁ hf₂
  have hf₁_pow : ∀ x, f₁ x ^ s = ‖g x‖ₑ ^ r₂ * w x := fun x ↦ by
    dsimp only [f₁]; rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hf₂_pow : ∀ x, f₂ x ^ s' = w x := fun x ↦ by
    dsimp only [f₂]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : s' ≠ 0), ENNReal.rpow_one]
  have hhold' : ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x ≤
      (∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s) * (∫⁻ x, w x) ^ (1 / s') := by
    have h1 : (∫⁻ x, (f₁ * f₂) x) = ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x :=
      lintegral_congr fun x ↦ (hpt x).symm
    have h2 : (∫⁻ x, f₁ x ^ s) = ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x := lintegral_congr hf₁_pow
    have h3 : (∫⁻ x, f₂ x ^ s') = ∫⁻ x, w x := lintegral_congr hf₂_pow
    rwa [h1, h2, h3] at hhold
  let V : ℝ≥0∞ := ENNReal.ofReal (R ^ (-(n : ℝ)))
  have hV_split : V = V ^ (1 / s) * V ^ (1 / s') := by
    rw [← ENNReal.rpow_add_of_nonneg (y := 1 / s) (z := 1 / s')
        (by positivity) (by positivity),
      show (1 / s) + (1 / s') = 1 by simpa only [one_div] using hconj.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hpow : V * ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x ≤
      (V * ∫⁻ x, w x) ^ (1 / s') * (V * ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s) := by
    calc V * ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x
        ≤ V * ((∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s) * (∫⁻ x, w x) ^ (1 / s')) :=
          mul_le_mul_right hhold' V
      _ = (V ^ (1 / s') * (∫⁻ x, w x) ^ (1 / s')) *
            (V ^ (1 / s) * (∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s)) := by
          conv_lhs => rw [hV_split]
          ring
      _ = (V * ∫⁻ x, w x) ^ (1 / s') * (V * ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hpow2 : V * ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x ≤
      ENNReal.ofReal C_w ^ (1 / s') * (V * ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s) :=
    hpow.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (hw_mass c hR) (by positivity)) _)
  calc weightedCubeAvg E c R r₁ g
      = (V * ∫⁻ x, ‖g x‖ₑ ^ r₁ * w x) ^ (1 / r₁) := rfl
    _ ≤ (ENNReal.ofReal C_w ^ (1 / s') *
          (V * ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s)) ^ (1 / r₁) :=
        ENNReal.rpow_le_rpow hpow2 (by positivity)
    _ = (ENNReal.ofReal C_w ^ (1 / s')) ^ (1 / r₁) *
          ((V * ∫⁻ x, ‖g x‖ₑ ^ r₂ * w x) ^ (1 / s)) ^ (1 / r₁) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (C_w ^ (1 / r₁ - 1 / r₂)) * weightedCubeAvg E c R r₂ g := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / s') * (1 / r₁) = 1 / r₁ - 1 / r₂ by
            dsimp [s']; field_simp [hr₁.ne', hr₂.ne', (sub_pos.mpr hlt).ne'],
          show (1 / s) * (1 / r₁) = 1 / r₂ by dsimp [s]; field_simp [hr₁.ne', hr₂.ne'],
          ENNReal.ofReal_rpow_of_pos hC_w]
        rfl

/-- Jensen monotonicity of `weightedCubeAvg`: for `0 < r₁ ≤ r₂` and `E > n`, there exists
`C(n, E, r₁, r₂) > 0` independent of `c`, `R > 0`, and `g` such that
`weightedCubeAvg E c R r₁ g ≤ C * weightedCubeAvg E c R r₂ g`. -/
theorem weightedCubeAvg_mono_exp {n : ℕ} {E r₁ r₂ : ℝ} (hE : (n : ℝ) < E)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℂ), Measurable g →
        weightedCubeAvg E c R r₁ g ≤ ENNReal.ofReal C * weightedCubeAvg E c R r₂ g := by
  obtain ⟨C_w, hC_w, hunif⟩ := weightedCubeAvg_mono_exp_uniform (n := n) hE
  exact ⟨C_w ^ (1 / r₁ - 1 / r₂), Real.rpow_pos_of_pos hC_w _,
    fun c R hR g hg ↦ hunif hr₁ hle c hR g hg⟩

/-- Weighted local $L^2$ orthogonality on `sepPolyWt E c R`: if the `1 / (2 R)`-thickenings of
`tsupport (𝓕 (f i))` have overlap at most `M`, then the weighted $L^2$ norm of `∑ i ∈ S, f i` is
bounded by `C(n, E) * M` times the sum of weighted $L^2$ norms with the exact same weight. -/
theorem lintegral_norm_sq_sum_polyWeight_le {n : ℕ} {E : ℝ} (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} (S : Finset ι) (M : ℕ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        ∀ (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
          (∀ (ξ : EuclideanSpace ℝ (Fin n)) (T : Finset ι), T ⊆ S →
            (∀ i ∈ T, ξ ∈ Metric.thickening (1 / (2 * R))
              (tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin n) → ℂ)))) → T.card ≤ M) →
          ∫⁻ x, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) ≤
            ENNReal.ofReal (C * (M : ℝ)) *
              ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := by
  let E₂ : ℝ := E + ((n : ℝ) + 1)
  obtain ⟨C₁, hC₁, hcube⟩ := lintegral_norm_sq_sum_cube_le (n := n) E₂
  obtain ⟨C₂, hC₂, hlat⟩ := tsum_polyWeight_intLattice_le (n := n) (E := (n : ℝ) + 1) (by linarith)
  let C : ℝ := (1 + Real.sqrt n) ^ E * C₁ * C₂
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun S M c R hR f hov ↦ ?_⟩
  have hshift := lintegral_mul_decay_le_tsum_cube hE hR c
    (fun x ↦ ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ))
  have htrans : ∀ m : Fin n → ℤ,
      ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, f i (x + R • sepIV m)‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) := fun m ↦ by
    let a := R • sepIV m
    have hpre : (fun x ↦ x + a) ⁻¹' hypersurfaceCube (c + a) R = hypersurfaceCube c R := by
      ext x; simp only [Set.mem_preimage, mem_hypersurfaceCube_iff, WithLp.ofLp_add, Pi.add_apply]
      exact forall_congr' fun i ↦ by rw [add_sub_add_right_eq_sub]
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
    have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight a)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ))
      (hypersurfaceCube (c + a) R)
    simpa only [hpre] using h1
  have hweight_sum : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
        ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (sepPolyWt E c R x) := fun x ↦ by
    let u : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x - c)
    have hterm : ∀ m : Fin n → ℤ,
        ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
          ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x) ≤
        ENNReal.ofReal (sepPolyWt E c R x) *
          ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-((n : ℝ) + 1))) := fun m ↦ by
      have hw_nn : 0 ≤ sepPolyWt E c R x := by
        rw [sepPolyWt_apply]; exact Real.rpow_nonneg (by positivity) _
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hw_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff_norm : ‖x - (c + R • sepIV m)‖ / R = ‖u - sepIV m‖ := by
        have hsub : x - (c + R • sepIV m) = R • (u - sepIV m) := by
          dsimp [u]; rw [smul_sub, smul_inv_smul₀ hR.ne']; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_div_cancel_left₀ _ hR.ne']
      have hu_norm : ‖x - c‖ / R = ‖u‖ := by
        dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
      rw [sepPolyWt_apply, sepPolyWt_apply, hdiff_norm, hu_norm]
      have htri : 1 + ‖u‖ ≤ (1 + ‖sepIV m‖) * (1 + ‖u - sepIV m‖) := by
        have h1 : ‖u‖ ≤ ‖sepIV m‖ + ‖u - sepIV m‖ := by
          simpa [add_sub_cancel] using norm_add_le (sepIV m) (u - sepIV m)
        nlinarith [norm_nonneg (sepIV m), norm_nonneg (u - sepIV m)]
      have hpowE : (1 + ‖sepIV m‖) ^ (-E) * (1 + ‖u - sepIV m‖) ^ (-E) ≤
          (1 + ‖u‖) ^ (-E) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) htri (by linarith)
      have hsplit : (1 + ‖u - sepIV m‖) ^ (-E₂) =
          (1 + ‖u - sepIV m‖) ^ (-E) * (1 + ‖u - sepIV m‖) ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; dsimp [E₂]; ring
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpowE (by positivity)
    calc ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
            ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x)
        ≤ ∑' m : Fin n → ℤ, ENNReal.ofReal (sepPolyWt E c R x) *
            ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-((n : ℝ) + 1))) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (sepPolyWt E c R x) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-((n : ℝ) + 1))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (sepPolyWt E c R x) * ENNReal.ofReal C₂ :=
          mul_le_mul_right (hlat u) _
      _ = ENNReal.ofReal C₂ * ENNReal.ofReal (sepPolyWt E c R x) := mul_comm _ _
  calc ∫⁻ x, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x)
      ≤ ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
          ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
            ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) := by
        simpa only [htrans] using hshift
    _ ≤ ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
          ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
            (ENNReal.ofReal (C₁ * (M : ℝ)) *
              ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x)) := by
        refine mul_le_mul_right (tsum_le_tsum fun m ↦ mul_le_mul_right ?_ _) _
        exact hcube S M (c + R • sepIV m) hR f hov
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) * ENNReal.ofReal (C₁ * (M : ℝ)) *
          ∑' m : Fin n → ℤ, ∑ i ∈ S,
            ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x) := by
        rw [mul_assoc]; congr 1
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [← mul_assoc, mul_comm (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E))), mul_assoc,
          Finset.mul_sum, Finset.mul_sum]
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (C₁ * (M : ℝ))) *
          ∑ i ∈ S, ∑' m : Fin n → ℤ,
            ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
              (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
                ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x)) := by
        rw [← ENNReal.ofReal_mul (by positivity), sepC2_tsum_finset_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun m ↦ ?_
        have hm : Measurable (fun x ↦ ‖f i x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x)) :=
          ((f i).continuous.eNorm.measurable.pow_const 2).mul
            (measurable_ofReal_polyWeight hR (c + R • sepIV m))
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun x ↦ by ring
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (C₁ * (M : ℝ))) *
          ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmt : ∀ m : Fin n → ℤ, AEMeasurable (fun x ↦ ‖f i x‖ₑ ^ (2 : ℝ) *
            (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              ENNReal.ofReal (sepPolyWt E₂ (c + R • sepIV m) R x))) volume := fun m ↦
          (((f i).continuous.eNorm.measurable.pow_const 2).mul
            (measurable_const.mul
              (measurable_ofReal_polyWeight hR (c + R • sepIV m)))).aemeasurable
        rw [← lintegral_tsum hmt]
        exact lintegral_congr fun x ↦ ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (C₁ * (M : ℝ))) *
          ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
            (ENNReal.ofReal C₂ * ENNReal.ofReal (sepPolyWt E c R x)) := by
        gcongr with i hi; exact hweight_sum _
    _ = ENNReal.ofReal (C * (M : ℝ)) *
          ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := by
        have hpull : ∀ i ∈ S,
            ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) *
                (ENNReal.ofReal C₂ * ENNReal.ofReal (sepPolyWt E c R x)) =
              ENNReal.ofReal C₂ *
                ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := fun i _ ↦ by
          have hmc : Measurable (fun x ↦ ‖f i x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (sepPolyWt E c R x)) :=
            ((f i).continuous.eNorm.measurable.pow_const 2).mul (measurable_ofReal_polyWeight hR c)
          rw [← lintegral_const_mul _ hmc]
          exact lintegral_congr fun x ↦ by ring
        rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [C]; ring

/-- Specialization of weighted local $L^2$ orthogonality to a partial cube tiling at scale `r`
with spatial weight radius `R ≥ r⁻¹` (so `1 / (2 R) ≤ r / 2`). -/
theorem weightedCubeAvg_sq_sum_le_of_tiling {k : ℕ} {E A : ℝ} (hE : 0 ≤ E) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r R : ℝ), 0 < r → r⁻¹ ≤ R →
        ∀ (S : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
          IsPartialCubeTiling (k + 1) r S →
          ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
            (∀ θ ∈ S, ∀ ξ ∈ tsupport (𝓕 (f θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)),
              hypersurfaceHorizProj ξ ∈ hypersurfaceCube θ (A * r)) →
            ∀ (c : EuclideanSpace ℝ (Fin (k + 2))),
              weightedCubeAvg E c R 2 (fun x ↦ ∑ θ ∈ S, f θ x) ^ (2 : ℝ) ≤
                ENNReal.ofReal C *
                  ∑ θ ∈ S, weightedCubeAvg E c R 2 (f θ) ^ (2 : ℝ) := by
  obtain ⟨C₀, hC₀, horth⟩ := lintegral_norm_sq_sum_polyWeight_le (n := k + 2) hE
  let M_ov : ℕ := ⌈(A + 2 : ℝ) ^ (k + 1)⌉₊
  have hM_pos : 0 < (M_ov : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  refine ⟨C₀ * (M_ov : ℝ), mul_pos hC₀ hM_pos, fun r R hr hR S hS f hsupp c ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (inv_pos.mpr hr) hR
  have hrad : 1 / (2 * R) ≤ r / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have h1 : 1 ≤ R * r := (inv_le_iff_one_le_mul₀ hr).mp hR
    linarith
  have hov : ∀ (ξ : EuclideanSpace ℝ (Fin (k + 2)))
      (T : Finset (EuclideanSpace ℝ (Fin (k + 1)))), T ⊆ S →
      (∀ θ ∈ T, ξ ∈ Metric.thickening (1 / (2 * R))
        (tsupport (𝓕 (f θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)))) → T.card ≤ M_ov := by
    intro ξ T hTS hT
    have hinter : ∀ θ ∈ T, (hypersurfaceCube θ (A * r) ∩
        hypersurfaceCube (hypersurfaceHorizProj ξ) r).Nonempty := fun θ hθ ↦ by
      obtain ⟨ζ, hζ_supp, hζ_dist⟩ := Metric.mem_thickening_iff.mp (hT θ hθ)
      refine ⟨hypersurfaceHorizProj ζ, hsupp θ (hTS hθ) ζ hζ_supp, ?_⟩
      rw [mem_hypersurfaceCube_iff]
      intro i
      have hcoord : |ζ i.castSucc - ξ i.castSucc| ≤ ‖ζ - ξ‖ := by
        simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (ζ - ξ) i.castSucc
      have hdist_le : ‖ζ - ξ‖ < 1 / (2 * R) := by
        simpa [dist_eq_norm, norm_sub_rev] using hζ_dist
      simpa only [hypersurfaceHorizProj_apply] using hcoord.trans (hdist_le.le.trans hrad)
    have hcard := hS.card_filter_inter_cube_le (by linarith) hr.le (hypersurfaceHorizProj ξ) T hTS
      hinter
    have hsimp : (r + (A + 1) * r) / r = A + 2 := by field_simp [hr.ne']; ring
    rw [hsimp] at hcard
    exact_mod_cast hcard.trans (Nat.le_ceil ((A + 2 : ℝ) ^ (k + 1)))
  rw [weightedCubeAvg_rpow E c R zero_lt_two]
  simp_rw [weightedCubeAvg_rpow E c R zero_lt_two]
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_right (horth S M_ov c hR_pos f hov) _

end WeightedAverages

/-! ### Section 3: Affine Dual-Box Integration and Rescaled Multilinear Kakeya -/

section AffineAndKakeya

private lemma det_cle_ne_zero' {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  intro h0
  have hmul : LinearMap.det L.symm.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

/-- Lebesgue change of variables for the affine adjoint map `w ↦ x₀ + adjointCLE L w` on a
measurable set `S`. -/
lemma setLIntegral_comp_affine_adjoint {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w in S, h (x₀ + adjointCLE L w) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
        ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' S, h z := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (adjointCLE L).toLinearMap
  have hdetA : LinearMap.det A = LinearMap.det L.toLinearMap :=
    det_adjoint_eq L.toContinuousLinearMap
  have hdet_ne : LinearMap.det A ≠ 0 := by rw [hdetA]; exact det_cle_ne_zero' L
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦ x₀ + adjointCLE L w
  have hΦ_emb : MeasurableEmbedding Φ :=
    ((adjointCLE L).toHomeomorph.trans (Homeomorph.addLeft x₀)).measurableEmbedding
  have hIm : MeasurableSet (Φ '' S) := hΦ_emb.measurableSet_image.mpr hS
  have hind : ∀ w, (Φ '' S).indicator h (Φ w) = S.indicator (fun u ↦ h (Φ u)) w := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem Φ hw), Set.indicator_of_mem hw]
    · have hnot : Φ w ∉ Φ '' S := fun ⟨u, hu, huw⟩ ↦ hw (hΦ_emb.injective huw ▸ hu)
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw]
  rw [← lintegral_indicator hS, ← lintegral_indicator hIm]
  have hLHS : ∫⁻ w, S.indicator (fun w ↦ h (x₀ + adjointCLE L w)) w =
      ∫⁻ w, (Φ '' S).indicator h (Φ w) := lintegral_congr fun w ↦ (hind w).symm
  rw [hLHS]
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := (Φ '' S).indicator h
  have hG : Measurable G := hh.indicator hIm
  have hmap : Measure.map A (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have h1 : ∫⁻ w, G (x₀ + A w) = ∫⁻ z, G (x₀ + z) ∂(Measure.map A volume) :=
    (lintegral_map (hG.comp (measurable_const_add x₀)) (adjointCLE L).continuous.measurable).symm
  have h2 : ∫⁻ z, G (x₀ + z) ∂(Measure.map A volume) =
      ENNReal.ofReal |LinearMap.det A|⁻¹ * ∫⁻ z, G (x₀ + z) := by
    rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_inv]
  have h3 : ∫⁻ z, G (x₀ + z) = ∫⁻ z, G z := lintegral_add_left_eq_self G x₀
  calc ∫⁻ w, G (Φ w) = ∫⁻ w, G (x₀ + A w) := rfl
    _ = ENNReal.ofReal |LinearMap.det A|⁻¹ * ∫⁻ z, G z := by rw [h1, h2, h3]
    _ = ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ∫⁻ z, G z := by rw [hdetA]

/-- Summing a nonnegative measurable function over a finite family of shifted dual affine unit boxes
`x₀ + adjointCLE L (Q(sepIV (m + u), 1))` (`m ∈ M`) is bounded by its global integral. -/
theorem sum_setLIntegral_affine_intCubes_le {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : Finset (Fin n → ℤ)) (u : Fin n → ℤ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : Measurable h) :
    ∑ m ∈ M, ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1, h z ≤
      ∫⁻ z, h z := by
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (det_cle_ne_zero' L)
  let H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w ↦ h (x₀ + adjointCLE L w)
  have hH : Measurable H := hh.comp (continuous_const.add (adjointCLE L).continuous).measurable
  have hbox_eq : ∀ m : Fin n → ℤ,
      ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1, h z =
        ENNReal.ofReal |LinearMap.det L.toLinearMap| *
          ∫⁻ w in interior (hypersurfaceCube (sepIV (m + u)) 1), H w := fun m ↦ by
    have hcov := setLIntegral_comp_affine_adjoint L x₀
      (isClosed_hypersurfaceCube (sepIV (m + u)) 1).measurableSet hh
    have hmul : ENNReal.ofReal |LinearMap.det L.toLinearMap| *
        ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hdet_pos.le, mul_inv_cancel₀ hdet_pos.ne', ENNReal.ofReal_one]
    have hdiff_zero : volume (hypersurfaceCube (sepIV (m + u)) 1 \
        interior (hypersurfaceCube (sepIV (m + u)) 1)) = 0 := by
      rw [measure_sdiff interior_subset isOpen_interior.nullMeasurableSet
        (by rw [volume_interior_hypersurfaceCube _ zero_le_one]; exact ENNReal.ofReal_ne_top),
        volume_hypersurfaceCube _ zero_le_one, volume_interior_hypersurfaceCube _ zero_le_one,
        tsub_self]
    have hint_eq : ∫⁻ w in hypersurfaceCube (sepIV (m + u)) 1, H w =
        ∫⁻ w in interior (hypersurfaceCube (sepIV (m + u)) 1), H w := by
      have hunion : hypersurfaceCube (sepIV (m + u)) 1 =
          interior (hypersurfaceCube (sepIV (m + u)) 1) ∪
            (hypersurfaceCube (sepIV (m + u)) 1 \
              interior (hypersurfaceCube (sepIV (m + u)) 1)) :=
        (Set.union_sdiff_cancel interior_subset).symm
      conv_lhs => rw [hunion]
      rw [lintegral_union
        ((isClosed_hypersurfaceCube _ _).measurableSet.diff isOpen_interior.measurableSet)
        disjoint_sdiff_self_right, setLIntegral_measure_zero _ _ hdiff_zero, add_zero]
    calc ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1, h z
        = ENNReal.ofReal |LinearMap.det L.toLinearMap| *
            (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
              ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) ''
                hypersurfaceCube (sepIV (m + u)) 1, h z) := by
            rw [← mul_assoc, hmul, one_mul]
      _ = ENNReal.ofReal |LinearMap.det L.toLinearMap| *
            ∫⁻ w in hypersurfaceCube (sepIV (m + u)) 1, H w := by rw [← hcov]
      _ = ENNReal.ofReal |LinearMap.det L.toLinearMap| *
            ∫⁻ w in interior (hypersurfaceCube (sepIV (m + u)) 1), H w := by rw [hint_eq]
  have hdisj : Set.PairwiseDisjoint (M : Set (Fin n → ℤ))
      (fun m ↦ interior (hypersurfaceCube (sepIV (m + u)) 1)) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hmu_ne : m₁ + u ≠ m₂ + u := fun heq ↦ hne (add_right_cancel heq)
    have ⟨i, hi⟩ : ∃ i : Fin n, (m₁ + u) i ≠ (m₂ + u) i := by
      by_contra hall; push Not at hall; exact hmu_ne (funext hall)
    dsimp only at hw₁ hw₂
    rw [interior_hypersurfaceCube_eq] at hw₁ hw₂
    have h1 := hw₁ i
    have h2 := hw₂ i
    simp only [sepIV_apply] at h1 h2
    have hdiff : |(↑((m₁ + u) i) : ℝ) - (↑((m₂ + u) i) : ℝ)| < 1 := by
      have htri := abs_add_le ((↑((m₁ + u) i) : ℝ) - w i) (w i - (↑((m₂ + u) i) : ℝ))
      rw [sub_add_sub_cancel, abs_sub_comm (↑((m₁ + u) i) : ℝ) (w i)] at htri
      linarith
    have hint_ge : (1 : ℝ) ≤ |(↑((m₁ + u) i) : ℝ) - (↑((m₂ + u) i) : ℝ)| := by
      have hne_z : (m₁ + u) i - (m₂ + u) i ≠ 0 := sub_ne_zero.mpr hi
      have h1_z : (1 : ℤ) ≤ |(m₁ + u) i - (m₂ + u) i| := Int.one_le_abs hne_z
      exact_mod_cast h1_z
    linarith
  have hglob := setLIntegral_comp_affine_adjoint L x₀ MeasurableSet.univ hh
  have hsurj : (fun w ↦ x₀ + adjointCLE L w) '' Set.univ = Set.univ := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(adjointCLE L).symm (z - x₀), by rw [(adjointCLE L).apply_symm_apply, add_sub_cancel]⟩
  rw [hsurj, Measure.restrict_univ] at hglob
  have hmul : ENNReal.ofReal |LinearMap.det L.toLinearMap| *
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hdet_pos.le, mul_inv_cancel₀ hdet_pos.ne', ENNReal.ofReal_one]
  calc ∑ m ∈ M, ∫⁻ z in (fun w ↦ x₀ + adjointCLE L w) ''
          hypersurfaceCube (sepIV (m + u)) 1, h z
      = ENNReal.ofReal |LinearMap.det L.toLinearMap| *
          ∑ m ∈ M, ∫⁻ w in interior (hypersurfaceCube (sepIV (m + u)) 1), H w := by
        simp_rw [hbox_eq, ← Finset.mul_sum]
    _ = ENNReal.ofReal |LinearMap.det L.toLinearMap| *
          ∫⁻ w in ⋃ m ∈ M, interior (hypersurfaceCube (sepIV (m + u)) 1), H w := by
        congr 1
        exact (lintegral_biUnion_finset hdisj
          (fun _ _ ↦ isOpen_interior.measurableSet) H).symm
    _ ≤ ENNReal.ofReal |LinearMap.det L.toLinearMap| * ∫⁻ w, H w :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = ∫⁻ z, h z := by rw [hglob, ← mul_assoc, hmul, one_mul]

/-- **Rescaled Transverse Multilinear Kakeya Inequality**: scales `multilinearKakeya_general` from
unit radius to arbitrary tube radius `R > 0` inside a cube of side `S ≥ R`. -/
theorem multilinearKakeya_radius (d : ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R S : ℝ), 0 < R → R ≤ S →
      ∀ (ι : Fin (d + 2) → Type) [∀ j, Fintype (ι j)]
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (d + 2)))
        (w : ∀ j, ι j → ℝ≥0∞),
        (∀ j k, ‖v j k‖ = 1) →
        (∀ k : ∀ j, ι j, ν ≤ |(Matrix.of fun i j ↦ v j (k j) i).det|) →
        ∀ c₀ : EuclideanSpace ℝ (Fin (d + 2)),
          ∫⁻ x in hypersurfaceCube c₀ S,
            ∏ j : Fin (d + 2),
              (∑ k : ι j, w j k * (infTube (a j k) (v j k) R).indicator 1 x) ^
                (1 / (d + 1 : ℝ)) ≤
            ENNReal.ofReal (C * R ^ (d + 2) * (S / R) ^ ε) *
              ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
  obtain ⟨C, hC, hMK⟩ := multilinearKakeya_general d hε hν
  refine ⟨C, hC, fun R S hR hRS ι _ a v w hv_norm hdet c₀ ↦ ?_⟩
  let Llin : EuclideanSpace ℝ (Fin (d + 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    { toFun := (R • ·)
      invFun := (R⁻¹ • ·)
      map_add' := smul_add R
      map_smul' := fun c x ↦ smul_comm R c x
      left_inv := inv_smul_smul₀ hR.ne'
      right_inv := smul_inv_smul₀ hR.ne' }
  let L : EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    Llin.toContinuousLinearEquiv
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin (d + 2)), L x = R • x := fun _ ↦ rfl
  have hdetL : LinearMap.det L.toLinearMap = R ^ (d + 2) := by
    have hsm : L.toLinearMap = R • LinearMap.id := by ext x; simp [hL_apply]
    rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hadjL : ∀ y : EuclideanSpace ℝ (Fin (d + 2)), adjointCLE L y = R • y := fun y ↦ by
    apply ext_inner_left ℝ
    intro u
    rw [adjointCLE_apply, ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    change inner ℝ (R • u) y = R * inner ℝ u y
    rw [real_inner_smul_left]
  let Q₁ : Set (EuclideanSpace ℝ (Fin (d + 2))) := hypersurfaceCube (R⁻¹ • c₀) (S / R)
  have hIm : (fun y ↦ (0 : EuclideanSpace ℝ (Fin (d + 2))) + adjointCLE L y) '' Q₁ =
      hypersurfaceCube c₀ S := by
    ext x
    simp only [Set.mem_image, zero_add, hadjL, Q₁, mem_hypersurfaceCube_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have hi := hy i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hsub : R * y i - c₀ i = R * (y i - R⁻¹ * c₀ i) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      rw [hsub, abs_mul, abs_of_pos hR]
      calc R * |y i - R⁻¹ * c₀ i| ≤ R * (S / R / 2) := mul_le_mul_of_nonneg_left hi hR.le
        _ = S / 2 := by field_simp [hR.ne']
    · intro hx
      refine ⟨R⁻¹ • x, fun i ↦ ?_, by simp [smul_inv_smul₀ hR.ne']⟩
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR]
      have hi := hx i
      calc |x i - c₀ i| ≤ S / 2 := hi
        _ = R * (S / R / 2) := by field_simp [hR.ne']
  let G : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞ := fun x ↦
    ∏ j : Fin (d + 2),
      (∑ k : ι j, w j k * (infTube (a j k) (v j k) R).indicator 1 x) ^ (1 / (d + 1 : ℝ))
  have hG_meas : Measurable G :=
    Finset.measurable_prod _ fun j _ ↦
      (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.indicator
          (measurableSet_infTube (hv_norm j k)))).pow_const _
  have hcov := setLIntegral_comp_affine_adjoint L 0
    (isClosed_hypersurfaceCube (R⁻¹ • c₀) (S / R)).measurableSet hG_meas
  rw [hIm, hdetL, abs_of_pos (pow_pos hR _)] at hcov
  have htube_eq : ∀ j k (y : EuclideanSpace ℝ (Fin (d + 2))),
      (infTube (a j k) (v j k) R).indicator
          (1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞) (R • y) =
        (infTube (R⁻¹ • a j k) (v j k) 1).indicator
          (1 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ≥0∞) y := fun j k y ↦ by
    have hiff : R • y ∈ infTube (a j k) (v j k) R ↔ y ∈ infTube (R⁻¹ • a j k) (v j k) 1 := by
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t / R, ?_⟩
        have hsub : R • y - (a j k + t • v j k) = R • (y - (R⁻¹ • a j k + (t / R) • v j k)) := by
          rw [smul_sub, smul_add, smul_inv_smul₀ hR.ne', smul_smul, mul_div_cancel₀ _ hR.ne']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at ht
        nlinarith
      · rintro ⟨t, ht⟩
        refine ⟨R * t, ?_⟩
        have hsub : R • y - (a j k + (R * t) • v j k) = R • (y - (R⁻¹ • a j k + t • v j k)) := by
          rw [smul_sub, smul_add, smul_inv_smul₀ hR.ne', smul_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        nlinarith
    by_cases hy : y ∈ infTube (R⁻¹ • a j k) (v j k) 1
    · simp [hy, hiff.mpr hy]
    · simp [hy, mt hiff.mp hy]
  have hG_comp : ∀ y : EuclideanSpace ℝ (Fin (d + 2)),
      G (0 + adjointCLE L y) =
        ∏ j : Fin (d + 2),
          (∑ k : ι j, w j k * (infTube (R⁻¹ • a j k) (v j k) 1).indicator 1 y) ^
            (1 / (d + 1 : ℝ)) := fun y ↦ by
    simp only [G, zero_add, hadjL, htube_eq]
  have hmul : ENNReal.ofReal (R ^ (d + 2)) * ENNReal.ofReal (R ^ (d + 2))⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (pow_pos hR _).le, mul_inv_cancel₀ (pow_pos hR _).ne',
      ENNReal.ofReal_one]
  have hMK_app := hMK (S / R) ((one_le_div hR).mpr hRS) ι
    (fun j k ↦ R⁻¹ • a j k) v w hv_norm hdet (R⁻¹ • c₀)
  calc ∫⁻ x in hypersurfaceCube c₀ S, G x
      = ENNReal.ofReal (R ^ (d + 2)) *
          (ENNReal.ofReal (R ^ (d + 2))⁻¹ * ∫⁻ x in hypersurfaceCube c₀ S, G x) := by
        rw [← mul_assoc, hmul, one_mul]
    _ = ENNReal.ofReal (R ^ (d + 2)) * ∫⁻ y in Q₁, G (0 + adjointCLE L y) := by rw [← hcov]
    _ = ENNReal.ofReal (R ^ (d + 2)) *
          ∫⁻ y in Q₁, ∏ j : Fin (d + 2),
            (∑ k : ι j, w j k * (infTube (R⁻¹ • a j k) (v j k) 1).indicator 1 y) ^
              (1 / (d + 1 : ℝ)) := by simp_rw [hG_comp]
    _ ≤ ENNReal.ofReal (R ^ (d + 2)) *
          (ENNReal.ofReal (C * (S / R) ^ ε) *
            ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ))) :=
        mul_le_mul_right hMK_app _
    _ = ENNReal.ofReal (C * R ^ (d + 2) * (S / R) ^ ε) *
          ∏ j : Fin (d + 2), (∑ k : ι j, w j k) ^ (1 / (d + 1 : ℝ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hR _).le]
        congr 2; ring

end AffineAndKakeya

end MeasureTheory
