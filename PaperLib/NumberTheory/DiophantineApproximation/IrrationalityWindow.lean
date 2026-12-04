module

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Reciprocal, Möbius Invariance, and Scaled Dirichlet Windows for Irrationality Type

This module extends `Real.IsIrrationalOfType` (from
`PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType`) with:

- exact invariance of irrationality type under multiplicative inversion and nonsingular rational
  Möbius transformations $\alpha \mapsto (a\alpha + b) / (c\alpha + d)$ ($a d - b c \ne 0$);
- uniform positive-constant lower bounds $c k^{-(t + \delta)} \le \|k\alpha\|_{\mathbb{Z}}$ for
  all integers $k \ge 1$ and every $\delta > 0$;
- scaled and multiplicative Dirichlet denominator-window theorems producing coprime rational
  approximations $a / q$ to $\alpha w / d$ and $\alpha w$ with $1 \le q \le K$,
  $(K / d)^{1/t - \varepsilon} w^{-1} < q$, and $|\alpha w / d - a / q| \le (q K)^{-1}$.

## Main declarations

- `Real.isIrrationalOfType_inv_iff`, `Real.IsIrrationalOfType.inv`: reciprocal invariance of
  irrationality type.
- `Real.isIrrationalOfType_mul_add_div_mul_add_iff`: nonsingular rational Möbius invariance of
  irrationality type.
- `Real.exists_pos_mul_rpow_le_distInt_of_isIrrationalOfType`: uniform power lower bound on
  $\|k\alpha\|_{\mathbb{Z}}$ for all $k \ge 1$.
- `Real.exists_coprime_rat_approx_div_mul_of_isIrrationalOfType`,
  `Real.exists_coprime_rat_approx_mul_of_isIrrationalOfType`: scaled and multiplicative Dirichlet
  denominator-window approximations for irrationals of finite type $t \ge 1$.
- `Real.isIrrationalOfType_inv_sqrt_two`: concrete witness that $(\sqrt{2})^{-1}$ is irrational of
  type $1$.
-/

public section

namespace Real

/-! ### Reciprocal and rational Möbius invariance -/

/-- Reciprocal invariance of irrationality type: $\alpha^{-1}$ is irrational of type $t$ if and
only if $\alpha$ is irrational of type $t$. -/
theorem isIrrationalOfType_inv_iff {α t : ℝ} :
    IsIrrationalOfType α⁻¹ t ↔ IsIrrationalOfType α t := by
  rw [isIrrationalOfType_iff_irrationalityExponent_eq,
    isIrrationalOfType_iff_irrationalityExponent_eq,
    irrational_inv_iff, TauCeti.irrationalityExponent_inv]

/-- If $\alpha$ is irrational of type $t$, then $\alpha^{-1}$ is also irrational of type $t$. -/
theorem IsIrrationalOfType.inv {α t : ℝ} (h : IsIrrationalOfType α t) :
    IsIrrationalOfType α⁻¹ t :=
  isIrrationalOfType_inv_iff.mpr h

/-- Nonsingular rational Möbius invariance of irrationality type: for all $a, b, c, d \in
\mathbb{Q}$ with $a d - b c \ne 0$, the image $(a\alpha + b) / (c\alpha + d)$ is irrational of
type $t$ if and only if $\alpha$ is irrational of type $t$. -/
theorem isIrrationalOfType_mul_add_div_mul_add_iff {α t : ℝ} {a b c d : ℚ}
    (hdet : a * d - b * c ≠ 0) :
    IsIrrationalOfType ((a * α + b) / (c * α + d)) t ↔ IsIrrationalOfType α t := by
  rw [isIrrationalOfType_iff_irrationalityExponent_eq,
    isIrrationalOfType_iff_irrationalityExponent_eq,
    TauCeti.irrationalityExponent_mul_add_div_mul_add α hdet]
  refine and_congr_left fun _ ↦ ⟨fun hmob ↦ ?_, fun hα ↦ ?_⟩
  · by_contra hα
    obtain ⟨r, rfl⟩ := not_not.mp hα
    have hrat : ((a : ℝ) * (r : ℝ) + b) / ((c : ℝ) * (r : ℝ) + d) =
        (((a * r + b) / (c * r + d) : ℚ) : ℝ) := by
      push_cast
      rfl
    exact Rat.not_irrational _ (hrat ▸ hmob)
  · rw [← TauCeti.two_le_irrationalityExponent_iff,
      TauCeti.irrationalityExponent_mul_add_div_mul_add α hdet,
      TauCeti.two_le_irrationalityExponent_iff]
    exact hα

/-! ### Uniform nearest-integer distance lower bound -/

/-- Uniform power lower bound on $\|k\alpha\|_{\mathbb{Z}}$ for irrationals of finite type
$t \ge 1$: for every $\delta > 0$, there exists a constant $c > 0$ such that
$c k^{-(t + \delta)} \le \|k\alpha\|_{\mathbb{Z}}$ for all integers $k \ge 1$. -/
theorem exists_pos_mul_rpow_le_distInt_of_isIrrationalOfType {α t δ : ℝ}
    (hα : IsIrrationalOfType α t) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ (-(t + δ)) ≤ distInt ((k : ℝ) * α) := by
  classical
  obtain ⟨M, _, hM⟩ := hα.hasIrrationalityExponentBound δ hδ
  let S : Finset ℝ :=
    insert 1 ((Finset.Icc 1 ⌊M⌋₊).image fun k : ℕ ↦ distInt ((k : ℝ) * α) * (k : ℝ) ^ (t + δ))
  let c : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hc_pos : 0 < c := by
    refine (Finset.lt_min'_iff S _).mpr fun r hr ↦ ?_
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr_img
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hdist_pos : 0 < distInt ((k : ℝ) * α) := by
        refine lt_of_le_of_ne (distInt_nonneg _) fun h0 ↦ ?_
        obtain ⟨m, hm⟩ := distInt_eq_zero_iff.mp h0.symm
        exact hα.irrational.ne_rat ((m : ℚ) / (k : ℚ)) <| by
          push_cast
          exact (eq_div_iff hk_pos.ne').mpr (by linarith)
      exact mul_pos hdist_pos (Real.rpow_pos_of_pos hk_pos _)
  have hc_le_one : c ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
  refine ⟨c, hc_pos, fun k hk1 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  by_cases hkM : (k : ℝ) < M
  · have hk_mem : k ∈ Finset.Icc 1 ⌊M⌋₊ := Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hkM.le⟩
    have hc_le : c ≤ distInt ((k : ℝ) * α) * (k : ℝ) ^ (t + δ) :=
      Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk_mem))
    have hpow_pos : 0 < (k : ℝ) ^ (-(t + δ)) := Real.rpow_pos_of_pos hk_pos _
    calc c * (k : ℝ) ^ (-(t + δ))
        ≤ (distInt ((k : ℝ) * α) * (k : ℝ) ^ (t + δ)) * (k : ℝ) ^ (-(t + δ)) :=
          mul_le_mul_of_nonneg_right hc_le hpow_pos.le
      _ = distInt ((k : ℝ) * α) * ((k : ℝ) ^ (t + δ) * (k : ℝ) ^ (-(t + δ))) := mul_assoc _ _ _
      _ = distInt ((k : ℝ) * α) := by
          rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  · push Not at hkM
    let a : ℤ := round ((k : ℝ) * α)
    have hne : ((a : ℤ) : ℝ) / ((k : ℤ) : ℝ) ≠ α := by
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
        (hα.irrational.ne_rat ((a : ℚ) / (k : ℚ))).symm
    have hlow := hM a (k : ℤ) (by exact_mod_cast hkM) hne
    rw [Int.cast_natCast] at hlow
    have hdist_eq : distInt ((k : ℝ) * α) = (k : ℝ) * |α - (a : ℝ) / (k : ℝ)| := by
      rw [distInt_def]
      calc |(k : ℝ) * α - (a : ℝ)|
          = |(k : ℝ) * (α - (a : ℝ) / (k : ℝ))| := by congr 1; field_simp [hk_pos.ne']
        _ = |(k : ℝ)| * |α - (a : ℝ) / (k : ℝ)| := abs_mul _ _
        _ = (k : ℝ) * |α - (a : ℝ) / (k : ℝ)| := by rw [abs_of_pos hk_pos]
    have hpow_eq : (k : ℝ) * (k : ℝ) ^ (-(t + 1) - δ) = (k : ℝ) ^ (-(t + δ)) := by
      calc (k : ℝ) * (k : ℝ) ^ (-(t + 1) - δ)
          = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(t + 1) - δ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ (1 + (-(t + 1) - δ)) := (Real.rpow_add hk_pos _ _).symm
        _ = (k : ℝ) ^ (-(t + δ)) := by ring_nf
    calc c * (k : ℝ) ^ (-(t + δ))
        ≤ 1 * (k : ℝ) ^ (-(t + δ)) :=
          mul_le_mul_of_nonneg_right hc_le_one (Real.rpow_nonneg hk_pos.le _)
      _ = (k : ℝ) * (k : ℝ) ^ (-(t + 1) - δ) := by rw [one_mul, hpow_eq]
      _ ≤ (k : ℝ) * |α - (a : ℝ) / (k : ℝ)| := mul_le_mul_of_nonneg_left hlow.le hk_pos.le
      _ = distInt ((k : ℝ) * α) := hdist_eq.symm

/-! ### Scaled and multiplicative Dirichlet denominator-window theorems -/

private lemma exists_coprime_rat_approx_dirichlet (α : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ Q ∧ |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  have hn_pos : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq1
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hQ_lt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_natCast] using r.reduced
  refine ⟨r.num, r.den, hq1, hcop,
    (by exact_mod_cast hr_den : (r.den : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans (Nat.floor_le hQ_pos.le), ?_⟩
  rw [← Rat.cast_def]
  refine hr_approx.trans ?_
  rw [one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

/-- Scaled Dirichlet denominator-window theorem for irrationals of finite type $t \ge 1$: for
every $\varepsilon > 0$ there exists $K_0 \ge 2$ (depending only on $\alpha$, $t$, and
$\varepsilon$) such that for all integers $d, w \ge 1$ and every real $K \ge d K_0$ there exist
coprime $a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $1 \le q$,
$(K / d)^{1/t - \varepsilon} w^{-1} < q \le K$, and
$|\alpha w / d - a / q| \le 1 / (q K)$. -/
theorem exists_coprime_rat_approx_div_mul_of_isIrrationalOfType {α t ε : ℝ}
    (hα : IsIrrationalOfType α t) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 2 ≤ K₀ ∧ ∀ (d w : ℕ), 1 ≤ d → 1 ≤ w → ∀ K : ℝ, (d : ℝ) * K₀ ≤ K →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        (K / (d : ℝ)) ^ (1 / t - ε) * (w : ℝ)⁻¹ < (q : ℝ) ∧ (q : ℝ) ≤ K ∧
        |α * (w : ℝ) / (d : ℝ) - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
  have ht : 1 ≤ t := hα.one_le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let ε' : ℝ := min ε (1 / (2 * t))
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / (2 * t) := min_le_right _ _
  let γ : ℝ := 1 / t - ε'
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have hsub : (0 : ℝ) < 1 / t - 1 / (2 * t) := by
      rw [show 1 / t - 1 / (2 * t) = 1 / (2 * t) by field_simp; ring]
      positivity
    linarith
  have hγ_lt : γ < 1 / t := sub_lt_self _ hε'_pos
  let δ : ℝ := 1 / γ - t
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [sub_pos, lt_div_iff₀ hγ_pos]
    calc t * γ < t * (1 / t) := mul_lt_mul_of_pos_left hγ_lt ht_pos
      _ = 1 := mul_one_div_cancel ht_pos.ne'
  obtain ⟨M, _, hM⟩ := hα.hasIrrationalityExponentBound δ hδ_pos
  let K₀ : ℝ := max 2 (1 + ∑ k ∈ Finset.Icc 1 ⌊M⌋₊, (distInt ((k : ℝ) * α))⁻¹)
  refine ⟨K₀, le_max_left _ _, fun d w hd hw K hK ↦ ?_⟩
  have hK₀_two : 2 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hK_two : 2 ≤ K := by nlinarith
  have hK_one : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have hKd_one : 1 ≤ K / (d : ℝ) := by
    rw [one_le_div hd_pos]
    calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * K₀ := by gcongr; linarith
      _ ≤ K := hK
  have hKd_pos : 0 < K / (d : ℝ) := by positivity
  obtain ⟨a, q, hq1, hcop, hqK, happrox⟩ :=
    exists_coprime_rat_approx_dirichlet (α * (w : ℝ) / (d : ℝ)) hK_one
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let m : ℕ := q * w
  have hm1 : 1 ≤ m := Nat.mul_pos hq1 hw
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hM_le_m : M ≤ (m : ℝ) := by
    by_contra! hm_lt_M
    have hm_mem : m ∈ Finset.Icc 1 ⌊M⌋₊ :=
      Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_lt_M.le⟩
    have hdist_pos : 0 < distInt ((m : ℝ) * α) := by
      refine lt_of_le_of_ne (distInt_nonneg _) fun h0 ↦ ?_
      obtain ⟨r, hr⟩ := distInt_eq_zero_iff.mp h0.symm
      exact hα.irrational.ne_rat ((r : ℚ) / (m : ℚ)) <| by
        push_cast
        exact (eq_div_iff hm_pos.ne').mpr (by linarith)
    have hinv_le : (distInt ((m : ℝ) * α))⁻¹ ≤
        ∑ k ∈ Finset.Icc 1 ⌊M⌋₊, (distInt ((k : ℝ) * α))⁻¹ :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (distInt ((k : ℝ) * α))⁻¹)
        (fun k _ ↦ inv_nonneg.mpr (distInt_nonneg _)) hm_mem
    have hinv_lt_K₀ : (distInt ((m : ℝ) * α))⁻¹ < K₀ :=
      lt_of_le_of_lt hinv_le (lt_of_lt_of_le (lt_one_add _) (le_max_right _ _))
    have h1K₀_lt : 1 / K₀ < distInt ((m : ℝ) * α) := by
      rw [one_div, inv_lt_comm₀ hK₀_pos hdist_pos]
      exact hinv_lt_K₀
    have hdist_le : distInt ((m : ℝ) * α) ≤ 1 / K₀ := by
      calc distInt ((m : ℝ) * α)
          = distInt ((q : ℝ) * (w : ℝ) * α) := by push_cast [m]; ring_nf
        _ ≤ |(q : ℝ) * (w : ℝ) * α - (((d : ℤ) * a : ℤ) : ℝ)| :=
            distInt_le_abs_sub_int _ ((d : ℤ) * a)
        _ = (q : ℝ) * (d : ℝ) * |α * (w : ℝ) / (d : ℝ) - (a : ℝ) / (q : ℝ)| := by
            rw [← abs_of_pos (mul_pos hq_pos hd_pos), ← abs_mul]
            congr 1
            push_cast
            field_simp [hq_pos.ne', hd_pos.ne']
        _ ≤ (q : ℝ) * (d : ℝ) * (1 / ((q : ℝ) * K)) :=
            mul_le_mul_of_nonneg_left happrox (mul_pos hq_pos hd_pos).le
        _ = (d : ℝ) / K := by field_simp [hq_pos.ne', hK_pos.ne']
        _ ≤ 1 / K₀ := by
            rw [div_le_div_iff₀ hK_pos hK₀_pos]
            linarith
    linarith
  have hne : (((d : ℤ) * a : ℤ) : ℝ) / ((m : ℤ) : ℝ) ≠ α := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
      (hα.irrational.ne_rat ((((d : ℤ) * a : ℤ) : ℚ) / (m : ℚ))).symm
  have hlow := hM ((d : ℤ) * a) (m : ℤ) (by exact_mod_cast hM_le_m) hne
  rw [Int.cast_natCast] at hlow
  have hup : |α - (((d : ℤ) * a : ℤ) : ℝ) / (m : ℝ)| ≤ (d : ℝ) / ((m : ℝ) * K) := by
    have hmul : |α - (((d : ℤ) * a : ℤ) : ℝ) / (m : ℝ)| =
        ((d : ℝ) / (w : ℝ)) * |α * (w : ℝ) / (d : ℝ) - (a : ℝ) / (q : ℝ)| := by
      rw [← abs_of_pos (div_pos hd_pos hw_pos), ← abs_mul]
      congr 1
      push_cast [m]
      field_simp [hd_pos.ne', hw_pos.ne', hq_pos.ne']
    calc |α - (((d : ℤ) * a : ℤ) : ℝ) / (m : ℝ)|
        = ((d : ℝ) / (w : ℝ)) * |α * (w : ℝ) / (d : ℝ) - (a : ℝ) / (q : ℝ)| := hmul
      _ ≤ ((d : ℝ) / (w : ℝ)) * (1 / ((q : ℝ) * K)) :=
          mul_le_mul_of_nonneg_left happrox (div_pos hd_pos hw_pos).le
      _ = (d : ℝ) / ((m : ℝ) * K) := by
          push_cast [m]
          field_simp [hw_pos.ne', hq_pos.ne', hK_pos.ne']
  have hlt : (m : ℝ) ^ (-(t + 1) - δ) < (d : ℝ) / ((m : ℝ) * K) := hlow.trans_le hup
  have hKd_lt : K / (d : ℝ) < (m : ℝ) ^ (t + δ) := by
    have hmpow_pos : 0 < (m : ℝ) ^ (t + 1 + δ) := Real.rpow_pos_of_pos hm_pos _
    have hmK_pos : 0 < (m : ℝ) * K / (d : ℝ) := by positivity
    rw [show -(t + 1) - δ = -(t + 1 + δ) by ring, Real.rpow_neg hm_pos.le,
      show (d : ℝ) / ((m : ℝ) * K) = ((m : ℝ) * K / (d : ℝ))⁻¹ by
        field_simp [hm_pos.ne', hK_pos.ne', hd_pos.ne'],
      inv_lt_inv₀ hmpow_pos hmK_pos] at hlt
    have hsplit : (m : ℝ) ^ (t + 1 + δ) = (m : ℝ) * (m : ℝ) ^ (t + δ) := by
      rw [show t + 1 + δ = (t + δ) + 1 by ring, Real.rpow_add_one hm_pos.ne', mul_comm]
    rw [hsplit, show (m : ℝ) * K / (d : ℝ) = (m : ℝ) * (K / (d : ℝ)) by ring] at hlt
    exact lt_of_mul_lt_mul_left hlt hm_pos.le
  have htd : t + δ = 1 / γ := by dsimp [δ]; ring
  have hpow_lt : (K / (d : ℝ)) ^ γ < (m : ℝ) := by
    have h1 := Real.rpow_lt_rpow hKd_pos.le (htd ▸ hKd_lt) hγ_pos
    rwa [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h1
  have hpow_le : (K / (d : ℝ)) ^ (1 / t - ε) ≤ (K / (d : ℝ)) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hKd_one (by dsimp [γ]; linarith)
  have hlt_qw : (K / (d : ℝ)) ^ (1 / t - ε) < (q : ℝ) * (w : ℝ) := by
    have hm_eq : (m : ℝ) = (q : ℝ) * (w : ℝ) := by push_cast [m]; rfl
    exact hpow_le.trans_lt (hm_eq ▸ hpow_lt)
  refine ⟨a, q, hq1, hcop, ?_, hqK, happrox⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ hw_pos]
  exact hlt_qw

/-- Multiplicative Dirichlet denominator-window specialization ($d = 1$) for irrationals of finite
type $t \ge 1$: for every $\varepsilon > 0$ there exists $K_0 \ge 2$ (depending only on $\alpha$,
$t$, and $\varepsilon$) such that for every integer $w \ge 1$ and every real $K \ge K_0$ there
exist coprime $a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $1 \le q$,
$K^{1/t - \varepsilon} w^{-1} < q \le K$, and $|\alpha w - a / q| \le 1 / (q K)$. -/
theorem exists_coprime_rat_approx_mul_of_isIrrationalOfType {α t ε : ℝ}
    (hα : IsIrrationalOfType α t) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 2 ≤ K₀ ∧ ∀ w : ℕ, 1 ≤ w → ∀ K : ℝ, K₀ ≤ K →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
        K ^ (1 / t - ε) * (w : ℝ)⁻¹ < (q : ℝ) ∧ (q : ℝ) ≤ K ∧
        |α * (w : ℝ) - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
  obtain ⟨K₀, hK₀, h⟩ := exists_coprime_rat_approx_div_mul_of_isIrrationalOfType hα hε
  refine ⟨K₀, hK₀, fun w hw K hK ↦ ?_⟩
  simpa using h 1 w le_rfl hw K (by simpa using hK)

/-! ### Concrete non-vacuity witness -/

/-- Concrete positive witness: $(\sqrt{2})^{-1}$ is an irrational number of type $1$. -/
theorem isIrrationalOfType_inv_sqrt_two : IsIrrationalOfType (√2)⁻¹ 1 :=
  isIrrationalOfType_sqrt_two.inv

end Real
