module

public import PaperLib.Analysis.Polynomial.CriticalValues.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import PaperLib.Analysis.Polynomial.CriticalValues.Jacobian

/-!
# Properness, Surjectivity, Chandler Davis's Theorem, and Converse Degree Bounds

Completes the global existence theory for polynomials with prescribed alternating critical values:

1. **Positive orthant, middle-half coercivity, non-collision, and relative closedness**: defines
   `PaperLib.Polynomial.PosOrthant m = {d : Fin m → ℝ | ∀ i, 0 < d i}`, proves openness,
   convexity, and connectedness of `PosOrthant m`, establishes the quantitative middle-half
   subinterval lower bound `mul_pow_le_criticalIncrement` and largest-gap coercivity estimate
   `exists_gap_and_pow_le_criticalIncrement`, proves non-collision of monotone cluster points
   `mem_orderedPosChamber_of_monotone_cons_zero`, and deduces sequential properness and relative
   closedness `closure_image_criticalIncrement_inter_posOrthant`.
2. **Global surjectivity of the critical increment map**: combines openness
   (`isOpen_image_criticalIncrement_orderedPosChamber`), relative closedness in `PosOrthant m`,
   nonemptiness, and connectedness of `PosOrthant m` to prove
   `image_criticalIncrement_orderedPosChamber_eq_posOrthant` and
   `exists_mem_orderedPosChamber_criticalIncrement_eq`.
3. **Chandler Davis's Critical Values Theorem**: proves both the interior critical-values form
   `exists_polynomial_with_interior_critical_values` (prescribing `m + 1` alternating critical
   values of a degree-`(m + 2)` polynomial with `m + 1` simple real critical points) and the full
   `(M + 2)`-point endpoint-extended form `exists_polynomial_with_alternating_critical_values`
   (valid for all `M : ℕ`, including `M = 0`, simultaneously interpolating two exterior non-critical
   endpoint values via asymptotic limits as `t → ±∞` and the Intermediate Value Theorem).
4. **Converse alternating-value degree lower bound and sharpness**: proves via the Mean Value
   Theorem, the Intermediate Value Theorem, and root-count bounds on `p.derivative` both the
   peak/valley formulation `natDegree_ge_of_alternating_eval` and the signed-increment formulation
   `natDegree_ge_of_alternating_sign_eval`, deduces degree optimality
   `natDegree_ge_succ_of_eval_eq_alternating` in Chandler Davis's theorem, and provides concrete
   sharpness and hypothesis-necessity witnesses.

## Main definitions

- `PaperLib.Polynomial.PosOrthant`

## Main results

- `PaperLib.Polynomial.isOpen_posOrthant`, `PaperLib.Polynomial.convex_posOrthant`,
  `PaperLib.Polynomial.isConnected_posOrthant`
- `PaperLib.Polynomial.mul_pow_le_criticalIncrement`,
  `PaperLib.Polynomial.exists_gap_and_pow_le_criticalIncrement`,
  `PaperLib.Polynomial.mem_orderedPosChamber_of_monotone_cons_zero`,
  `PaperLib.Polynomial.mem_image_criticalIncrement_of_tendsto`,
  `PaperLib.Polynomial.closure_image_criticalIncrement_inter_posOrthant`
- `PaperLib.Polynomial.image_criticalIncrement_orderedPosChamber_eq_posOrthant`,
  `PaperLib.Polynomial.exists_mem_orderedPosChamber_criticalIncrement_eq`
- `PaperLib.Polynomial.exists_polynomial_with_interior_critical_values`,
  `PaperLib.Polynomial.exists_polynomial_with_alternating_critical_values`
- `PaperLib.Polynomial.natDegree_ge_of_alternating_eval`,
  `PaperLib.Polynomial.natDegree_ge_of_alternating_sign_eval`,
  `PaperLib.Polynomial.natDegree_ge_succ_of_eval_eq_alternating`
- `PaperLib.Polynomial.natDegree_X_sq_alternating_sharp`,
  `PaperLib.Polynomial.exists_strictMono_eval_lt_natDegree_without_alternation`

## References

- C. Davis, *Extrema of a polynomial*, Amer. Math. Monthly 64 (1957), 679–680.
- R. Thom, *L'équivalence d'une fonction différentiable et d'un polynome*, Topology 3 (1965),
  297–307, DOI: 10.1016/0040-9383(65)90079-0.
- J. Mycielski, *Polynomials with preassigned values at their branching points*, Amer. Math.
  Monthly 77 (1970), 853–855.
- A. F. Beardon, T. K. Carne, and T. W. Ng, *The Critical Values of a Polynomial*,
  Constructive Approximation 18 (2002), 343–354, DOI: 10.1007/s00365-002-0506-1.
-/

public section

open scoped Topology

namespace PaperLib.Polynomial

open _root_.Filter PaperLib.Filter _root_.Polynomial

/-! ### 1. Positive orthant, middle-half coercivity, non-collision, and relative closedness -/

section CoercivityAndClosedness

/-- Open positive orthant `(0, ∞)^m = {d : Fin m → ℝ | ∀ i, 0 < d i}`. -/
def PosOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  {d | ∀ i, 0 < d i}

theorem posOrthant_def (m : ℕ) :
    PosOrthant m = {d | ∀ i, 0 < d i} := by
  rfl

@[grind =]
theorem mem_posOrthant_iff {m : ℕ} {d : Fin m → ℝ} :
    d ∈ PosOrthant m ↔ ∀ i, 0 < d i := by
  rfl

/-- `PosOrthant m` is an open subset of `Fin m → ℝ`. -/
theorem isOpen_posOrthant (m : ℕ) : IsOpen (PosOrthant m) := by
  have heq : PosOrthant m = ⋂ i : Fin m, {d : Fin m → ℝ | 0 < d i} := by
    ext d
    simp [mem_posOrthant_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- `PosOrthant m` is a convex subset of `Fin m → ℝ`. -/
theorem convex_posOrthant (m : ℕ) : Convex ℝ (PosOrthant m) := by
  intro x hx y hy a b ha hb hab i
  rw [mem_posOrthant_iff] at hx hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy i
  · have hax : 0 < a * x i := mul_pos ha_pos (hx i)
    have hby : 0 ≤ b * y i := mul_nonneg hb (hy i).le
    linarith

/-- `PosOrthant m` is nonempty for every `m : ℕ`. -/
theorem nonempty_posOrthant (m : ℕ) : (PosOrthant m).Nonempty := by
  exact ⟨fun _ ↦ 1, mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one⟩

/-- `PosOrthant m` is connected in `Fin m → ℝ`. -/
theorem isConnected_posOrthant (m : ℕ) : IsConnected (PosOrthant m) :=
  (convex_posOrthant m).isConnected (nonempty_posOrthant m)

/-- `criticalIncrement` maps `OrderedPosChamber m` into `PosOrthant m`. -/
theorem image_criticalIncrement_orderedPosChamber_subset_posOrthant (m : ℕ) :
    criticalIncrement '' OrderedPosChamber m ⊆ PosOrthant m := by
  rintro _ ⟨u, hu, rfl⟩ i
  exact criticalIncrement_pos_of_mem_orderedPosChamber hu i

/-- Telescoping sum of consecutive differences along `Fin (k + 1)`. -/
private theorem sum_succ_sub_castSucc {k : ℕ} (z : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (z i.succ - z i.castSucc) = z (Fin.last k) - z 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hinit := ih (fun j : Fin (k + 1) ↦ z j.castSucc)
    have hcast :
        (∑ i : Fin k, (z i.castSucc.succ - z i.castSucc.castSucc)) =
          ∑ i : Fin k, (z i.succ.castSucc - z i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rfl
    rw [hcast, hinit]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Quantitative middle-half subinterval lower bound: for `u ∈ OrderedPosChamber m` and any
subinterval index `i : Fin m` of length `h = y_{i + 1} - y_i` (`y = Fin.cons 0 u`),
`((m : ℝ) + 2) * (h / 2) * (h / 4) ^ (m + 1) ≤ criticalIncrement u i`. -/
theorem mul_pow_le_criticalIncrement {m : ℕ} {u : Fin m → ℝ} (hu : u ∈ OrderedPosChamber m)
    (i : Fin m) :
    ((m : ℝ) + 2) *
        ((Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ -
            Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc) / 2) *
        ((Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ -
            Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc) / 4) ^ (m + 1) ≤
      criticalIncrement u i := by
  let y : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 u
  have hy : StrictMono y := strictMono_cons_zero_of_mem_orderedPosChamber hu
  let a : ℝ := y i.castSucc
  let b : ℝ := y i.succ
  let h : ℝ := b - a
  have hh_pos : 0 < h := sub_pos.mpr (hy Fin.castSucc_lt_succ)
  let c : ℝ := a + h / 4
  let d : ℝ := b - h / 4
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcd : c ≤ d := by dsimp [c, d, h]; linarith
  have hdb : d ≤ b := by dsimp [d]; linarith
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m - (i : ℕ)) * (nodalDerivPoly y).eval t
  have hg_cont : Continuous g := continuous_const.mul (nodalDerivPoly y).continuous
  have hg_abs : ∀ {t : ℝ}, t ∈ Set.Icc a b →
      g t = ((m : ℝ) + 2) * ∏ k : Fin (m + 1), |t - y k| := by
    intro t ht
    have heq := mul_eval_nodalDerivPoly_eq_abs_of_mem_Icc hy.monotone i ht
    have hm_cast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by
      push_cast
      ring
    rw [← hm_cast]
    exact heq
  have hg_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] g := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    change 0 ≤ g t
    rw [hg_abs ⟨ht.1.le, ht.2⟩]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦ abs_nonneg _)
  have hmono_int : (∫ t in c..d, g t) ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_interval hac hcd hdb hg_ae (hg_cont.intervalIntegrable a b)
  have hlower_mid : ∀ t ∈ Set.Icc c d, ((m : ℝ) + 2) * (h / 4) ^ (m + 1) ≤ g t := by
    intro t ht
    rw [hg_abs ⟨hac.trans ht.1, ht.2.trans hdb⟩]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow : (h / 4) ^ (m + 1) = ∏ _k : Fin (m + 1), (h / 4) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
    rcases le_or_gt k i.castSucc with hk | hk
    · have hyk : y k ≤ a := hy.monotone hk
      have hdiff : h / 4 ≤ t - y k := by
        have htc : a + h / 4 ≤ t := ht.1
        linarith
      exact hdiff.trans (le_abs_self _)
    · have hge : i.succ ≤ k := Fin.le_def.mpr (by
        have hk' : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp hk
        simp [Fin.val_succ]
        omega)
      have hyk : b ≤ y k := hy.monotone hge
      have hdiff : h / 4 ≤ y k - t := by
        have htd : t ≤ b - h / 4 := ht.2
        linarith
      exact hdiff.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hconst_int :
      ((m : ℝ) + 2) * (h / 2) * (h / 4) ^ (m + 1) ≤ ∫ t in c..d, g t := by
    have hint := intervalIntegral.integral_mono_on hcd
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hg_cont.intervalIntegrable c d) hlower_mid
    have hlen : d - c = h / 2 := by dsimp [c, d, h]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hint
    linarith
  rw [criticalIncrement_apply_eq_integral_mul]
  exact hconst_int.trans hmono_int

/-- Largest-gap coercivity bound (`0 < m`): for any `u ∈ OrderedPosChamber m`, there exists a
subinterval index `i : Fin m` of length at least `u_{m - 1} / m` satisfying
`(((m : ℝ) + 2) / (2 * 4 ^ (m + 1) * (m : ℝ) ^ (m + 2))) * u_{m - 1} ^ (m + 2) ≤
criticalIncrement u i`. -/
theorem exists_gap_and_pow_le_criticalIncrement {m : ℕ} (hm : 0 < m) {u : Fin m → ℝ}
    (hu : u ∈ OrderedPosChamber m) :
    let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    ∃ i : Fin m,
      u lastIdx / (m : ℝ) ≤
          Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ -
            Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc ∧
        (((m : ℝ) + 2) / (2 * (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ (m + 2))) *
            (u lastIdx) ^ (m + 2) ≤
          criticalIncrement u i := by
  intro lastIdx
  let y : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 u
  have hlast_eq : y (Fin.last m) = u lastIdx := by
    have hfin : Fin.last m = lastIdx.succ := Fin.ext (by simp [lastIdx]; omega)
    rw [hfin]
    simp [y]
  have hsum : ∑ i : Fin m, (y i.succ - y i.castSucc) = u lastIdx := by
    rw [sum_succ_sub_castSucc y, hlast_eq]
    simp [y]
  obtain ⟨i, hi_gap⟩ : ∃ i : Fin m, u lastIdx / (m : ℝ) ≤ y i.succ - y i.castSucc := by
    by_contra! hlt
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hlt j
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [mul_div_cancel₀ _ hm_ne] at hsum_lt
    exact lt_irrefl _ hsum_lt
  refine ⟨i, hi_gap, ?_⟩
  have hulast_pos : 0 < u lastIdx := (mem_orderedPosChamber_iff.mp hu).1 lastIdx
  have hgap_nonneg : 0 ≤ u lastIdx / (m : ℝ) := by positivity
  let h : ℝ := y i.succ - y i.castSucc
  have hpow_le : (u lastIdx / (m : ℝ)) ^ (m + 2) ≤ h ^ (m + 2) :=
    pow_le_pow_left₀ hgap_nonneg hi_gap (m + 2)
  have hmid := mul_pow_le_criticalIncrement hu i
  change ((m : ℝ) + 2) * (h / 2) * (h / 4) ^ (m + 1) ≤ criticalIncrement u i at hmid
  have halg₁ :
      (((m : ℝ) + 2) / (2 * (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ (m + 2))) *
          (u lastIdx) ^ (m + 2) =
        (((m : ℝ) + 2) / (2 * (4 : ℝ) ^ (m + 1))) * (u lastIdx / (m : ℝ)) ^ (m + 2) := by
    rw [div_pow, div_mul_eq_div_div]
    ring
  have halg₂ :
      (((m : ℝ) + 2) / (2 * (4 : ℝ) ^ (m + 1))) * h ^ (m + 2) =
        ((m : ℝ) + 2) * (h / 2) * (h / 4) ^ (m + 1) := by
    rw [div_pow]
    ring
  rw [halg₁]
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans (halg₂.le.trans hmid)

/-- Non-collision of monotone cluster points: if `Fin.cons 0 u` is monotone and
`criticalIncrement u ∈ PosOrthant m`, then `u ∈ OrderedPosChamber m`. -/
theorem mem_orderedPosChamber_of_monotone_cons_zero {m : ℕ} {u : Fin m → ℝ}
    (hmono : Monotone (Fin.cons (α := fun _ ↦ ℝ) 0 u))
    (hpos : criticalIncrement u ∈ PosOrthant m) :
    u ∈ OrderedPosChamber m := by
  rw [← strictMono_cons_zero_iff_mem_orderedPosChamber, Fin.strictMono_iff_lt_succ]
  intro i
  have hle : Fin.cons (α := fun _ ↦ ℝ) 0 u i.castSucc ≤
      Fin.cons (α := fun _ ↦ ℝ) 0 u i.succ :=
    hmono (Fin.castSucc_le_succ i)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hzero := criticalIncrement_eq_zero_of_cons_eq u i heq.symm
  have hi_pos : 0 < criticalIncrement u i := mem_posOrthant_iff.mp hpos i
  linarith

/-- Sequential properness of `criticalIncrement` over `PosOrthant m`: every sequence in
`OrderedPosChamber m` whose critical increments converge to `d ∈ PosOrthant m` admits a subsequence
converging to a point `u_star ∈ OrderedPosChamber m` with `criticalIncrement u_star = d`. -/
theorem mem_image_criticalIncrement_of_tendsto {m : ℕ} {u : ℕ → Fin m → ℝ} {d : Fin m → ℝ}
    (hu : ∀ n, u n ∈ OrderedPosChamber m)
    (htend : Filter.Tendsto (fun n ↦ criticalIncrement (u n)) Filter.atTop (𝓝 d))
    (hd : d ∈ PosOrthant m) :
    ∃ u_star ∈ OrderedPosChamber m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 u_star)) ∧
        criticalIncrement u_star = d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨u 0, hu 0, ⟨id, strictMono_id, ?_⟩, Subsingleton.elim _ _⟩
    exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  · obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ htend).subset_closedBall 0
    let C : ℝ := ((m : ℝ) + 2) / (2 * (4 : ℝ) ^ (m + 1) * (m : ℝ) ^ (m + 2))
    have hC_pos : 0 < C := by positivity
    let R : ℝ := max 1 (B / C)
    have hu_mem_box : ∀ n, u n ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 R) := by
      intro n k _
      have hun := mem_orderedPosChamber_iff.mp (hu n)
      have hk_pos : 0 < u n k := hun.1 k
      let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      have hk_le_last : u n k ≤ u n lastIdx :=
        hun.2.monotone (Fin.le_def.mpr (by simp [lastIdx]; omega))
      obtain ⟨i, _, hi_bound⟩ := exists_gap_and_pow_le_criticalIncrement hm (hu n)
      have hinc_le_B : criticalIncrement (u n) i ≤ B := by
        have hmem : criticalIncrement (u n) ∈ Metric.closedBall (0 : Fin m → ℝ) B :=
          hB ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact (le_abs_self _).trans ((norm_le_pi_norm (criticalIncrement (u n)) i).trans hmem)
      have hpow_le : (u n lastIdx) ^ (m + 2) ≤ B / C := by
        rw [le_div_iff₀ hC_pos]
        have hcomm : (u n lastIdx) ^ (m + 2) * C = C * (u n lastIdx) ^ (m + 2) := mul_comm _ _
        rw [hcomm]
        exact hi_bound.trans hinc_le_B
      have hlast_le_R : u n lastIdx ≤ R := by
        rcases le_or_gt (u n lastIdx) 1 with hle1 | hgt1
        · exact hle1.trans (le_max_left _ _)
        · have h1_le_pow : u n lastIdx ≤ (u n lastIdx) ^ (m + 2) := by
            simpa using pow_le_pow_right₀ hgt1.le (show 1 ≤ m + 2 by omega)
          exact (h1_le_pow.trans hpow_le).trans (le_max_right _ _)
      exact ⟨hk_pos.le, hk_le_last.trans hlast_le_R⟩
    have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) R)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨u_star, _, φ, hφ_mono, hφ_tend⟩ := hcompact.tendsto_subseq hu_mem_box
    have hcons_tend : Filter.Tendsto (fun r ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (u (φ r)))
        Filter.atTop (𝓝 (Fin.cons (α := fun _ ↦ ℝ) 0 u_star)) := by
      simpa [Function.comp_def, consZeroCLM_apply] using
        (consZeroCLM m).continuous.tendsto u_star |>.comp hφ_tend
    have hmono_star : Monotone (Fin.cons (α := fun _ ↦ ℝ) 0 u_star) := by
      intro a b hab
      refine le_of_tendsto_of_tendsto
        ((continuous_apply a).tendsto _ |>.comp hcons_tend)
        ((continuous_apply b).tendsto _ |>.comp hcons_tend)
        (Filter.Eventually.of_forall fun r ↦ ?_)
      exact (strictMono_cons_zero_of_mem_orderedPosChamber (hu (φ r))).monotone hab
    have hinc_eq : criticalIncrement u_star = d := by
      refine tendsto_nhds_unique ?_ (htend.comp hφ_mono.tendsto_atTop)
      exact (continuous_criticalIncrement.tendsto u_star).comp hφ_tend
    have hu_star_mem : u_star ∈ OrderedPosChamber m :=
      mem_orderedPosChamber_of_monotone_cons_zero hmono_star (hinc_eq ▸ hd)
    exact ⟨u_star, hu_star_mem, ⟨φ, hφ_mono, hφ_tend⟩, hinc_eq⟩

/-- Relative closedness of `criticalIncrement '' OrderedPosChamber m` inside `PosOrthant m`. -/
theorem closure_image_criticalIncrement_inter_posOrthant (m : ℕ) :
    closure (criticalIncrement '' OrderedPosChamber m) ∩ PosOrthant m =
      criticalIncrement '' OrderedPosChamber m := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter subset_closure
      (image_criticalIncrement_orderedPosChamber_subset_posOrthant m))
  rintro d ⟨hd_cl, hd_pos⟩
  rw [mem_closure_iff_seq_limit] at hd_cl
  obtain ⟨y, hy_mem, hy_tend⟩ := hd_cl
  choose u hu_mem hu_eq using hy_mem
  have htend : Filter.Tendsto (fun n ↦ criticalIncrement (u n)) Filter.atTop (𝓝 d) := by
    simpa [hu_eq] using hy_tend
  obtain ⟨u_star, hu_star_mem, _, hinc_eq⟩ :=
    mem_image_criticalIncrement_of_tendsto hu_mem htend hd_pos
  exact ⟨u_star, hu_star_mem, hinc_eq⟩

end CoercivityAndClosedness

/-! ### 2. Global surjectivity onto `PosOrthant m` -/

section Surjectivity

/-- Global surjectivity of the critical increment map onto the positive orthant:
`criticalIncrement '' OrderedPosChamber m = PosOrthant m`. -/
theorem image_criticalIncrement_orderedPosChamber_eq_posOrthant (m : ℕ) :
    criticalIncrement '' OrderedPosChamber m = PosOrthant m := by
  let U : Set (Fin m → ℝ) := criticalIncrement '' OrderedPosChamber m
  have hU_sub : U ⊆ PosOrthant m :=
    image_criticalIncrement_orderedPosChamber_subset_posOrthant m
  refine Set.Subset.antisymm hU_sub ?_
  have hU_open : IsOpen U := isOpen_image_criticalIncrement_orderedPosChamber m
  have hV_open : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have hdisj : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
  have hcover : PosOrthant m ⊆ U ∪ (closure U)ᶜ := by
    intro d hd
    by_cases hd_cl : d ∈ closure U
    · left
      change d ∈ criticalIncrement '' OrderedPosChamber m
      rw [← closure_image_criticalIncrement_inter_posOrthant m]
      exact ⟨hd_cl, hd⟩
    · exact Or.inr hd_cl
  have hne : (PosOrthant m ∩ U).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := nonempty_orderedPosChamber m
    exact ⟨criticalIncrement u₀, hU_sub ⟨u₀, hu₀, rfl⟩, ⟨u₀, hu₀, rfl⟩⟩
  exact (isConnected_posOrthant m).isPreconnected.subset_left_of_subset_union
    hU_open hV_open hdisj hcover hne

/-- Every strictly positive increment vector `d : Fin m → ℝ` is realized by some
`u ∈ OrderedPosChamber m`. -/
theorem exists_mem_orderedPosChamber_criticalIncrement_eq {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃ u ∈ OrderedPosChamber m, criticalIncrement u = d := by
  have hmem : d ∈ criticalIncrement '' OrderedPosChamber m := by
    rw [image_criticalIncrement_orderedPosChamber_eq_posOrthant]
    exact hd
  rcases hmem with ⟨u, hu, hdu⟩
  exact ⟨u, hu, hdu⟩

end Surjectivity

/-! ### 3. Chandler Davis's Polynomial Critical Values Theorem -/

section ChandlerDavis

/-- Monic interior-critical-values helper: given `v : Fin (m + 1) → ℝ` satisfying the monic
alternating orientation `0 < (-1) ^ (m - i) * (v (i + 1) - v i)`, constructs a monic
degree-`(m + 2)` polynomial `nodalAntideriv y + C (v 0)` with `y 0 = 0`, `StrictMono y`, and exact
critical values `v`. -/
private theorem exists_nodalAntideriv_add_C_with_interior_values {m : ℕ}
    (v : Fin (m + 1) → ℝ)
    (hv : ∀ i : Fin m, 0 < (-1 : ℝ) ^ (m - (i : ℕ)) * (v i.succ - v i.castSucc)) :
    ∃ y : Fin (m + 1) → ℝ,
      y 0 = 0 ∧
      StrictMono y ∧
      ∀ k : Fin (m + 1), (nodalAntideriv y + C (v 0)).eval (y k) = v k := by
  let d : Fin m → ℝ := fun i ↦ (-1 : ℝ) ^ (m - (i : ℕ)) * (v i.succ - v i.castSucc)
  obtain ⟨u, hu, hdu⟩ := exists_mem_orderedPosChamber_criticalIncrement_eq hv
  let y : Fin (m + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 u
  have hy : StrictMono y := strictMono_cons_zero_of_mem_orderedPosChamber hu
  refine ⟨y, by simp [y], hy, fun k ↦ ?_⟩
  induction k using Fin.induction with
  | zero =>
    simp [y]
  | succ i ih =>
    have hinc := congr_fun hdu i
    rw [criticalIncrement_apply] at hinc
    have hpow : (-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ)) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hstep :
        (nodalAntideriv y).eval (y i.succ) - (nodalAntideriv y).eval (y i.castSucc) =
          v i.succ - v i.castSucc := by
      calc
        (nodalAntideriv y).eval (y i.succ) - (nodalAntideriv y).eval (y i.castSucc)
          = ((-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ))) *
              ((nodalAntideriv y).eval (y i.succ) -
                (nodalAntideriv y).eval (y i.castSucc)) := by rw [hpow, one_mul]
        _ = (-1 : ℝ) ^ (m - (i : ℕ)) *
              ((-1 : ℝ) ^ (m - (i : ℕ)) *
                ((nodalAntideriv y).eval (y i.succ) -
                  (nodalAntideriv y).eval (y i.castSucc))) := by ring
        _ = (-1 : ℝ) ^ (m - (i : ℕ)) * d i := by rw [hinc]
        _ = ((-1 : ℝ) ^ (m - (i : ℕ)) * (-1 : ℝ) ^ (m - (i : ℕ))) *
              (v i.succ - v i.castSucc) := by dsimp [d]; ring
        _ = v i.succ - v i.castSucc := by rw [hpow, one_mul]
    simp only [eval_add, eval_C] at ih ⊢
    linarith

/-- Parity reduction from `±(-1)^i` alternation to the monic orientation `(-1)^(N - i)` on `f` or
`-f`. -/
private theorem monic_orientation_or_neg {N : ℕ} (f : Fin (N + 2) → ℝ)
    (hf : (∀ i : Fin (N + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc)) ∨
      (∀ i : Fin (N + 1), 0 < -((-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc)))) :
    (∀ i : Fin (N + 1), 0 < (-1 : ℝ) ^ (N - (i : ℕ)) * (f i.succ - f i.castSucc)) ∨
      (∀ i : Fin (N + 1),
        0 < (-1 : ℝ) ^ (N - (i : ℕ)) * ((-f i.succ) - (-f i.castSucc))) := by
  have hpow_rel : ∀ i : Fin (N + 1),
      (-1 : ℝ) ^ (N - (i : ℕ)) = (-1 : ℝ) ^ N * (-1 : ℝ) ^ (i : ℕ) := by
    intro i
    have hle : (i : ℕ) ≤ N := Nat.le_of_lt_succ i.isLt
    have hadd : (N - (i : ℕ)) + (i : ℕ) = N := Nat.sub_add_cancel hle
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℝ) ^ (N - (i : ℕ))
        = (-1 : ℝ) ^ (N - (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) := by
            rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ (N - (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ)) * (-1 : ℝ) ^ (i : ℕ) := by ring
      _ = (-1 : ℝ) ^ N * (-1 : ℝ) ^ (i : ℕ) := by rw [← pow_add, hadd]
  rcases Nat.even_or_odd N with he | ho
  · rcases hf with hpos | hneg
    · refine Or.inl fun i ↦ ?_
      rw [hpow_rel i, he.neg_one_pow, one_mul]
      exact hpos i
    · refine Or.inr fun i ↦ ?_
      rw [hpow_rel i, he.neg_one_pow, one_mul]
      linarith [hneg i]
  · rcases hf with hpos | hneg
    · refine Or.inr fun i ↦ ?_
      rw [hpow_rel i, ho.neg_one_pow]
      linarith [hpos i]
    · refine Or.inl fun i ↦ ?_
      rw [hpow_rel i, ho.neg_one_pow]
      linarith [hneg i]

/-- **Chandler Davis's Critical Values Theorem (interior critical-values form)**: for any `m : ℕ`
and any tuple `v : Fin (m + 1) → ℝ` of strictly alternating values, there exist a real polynomial
`p` of degree `m + 2` (monic up to sign) and strictly increasing real numbers
`0 = y 0 < y 1 < ... < y m` whose critical set `{t | p'(t) = 0}` is `Set.range y`, with
`p(y k) = v k` and a strict local extremum at every `y k`. -/
theorem exists_polynomial_with_interior_critical_values (m : ℕ) (v : Fin (m + 1) → ℝ)
    (hv : (∀ i : Fin m, 0 < (-1 : ℝ) ^ (i : ℕ) * (v i.succ - v i.castSucc)) ∨
      (∀ i : Fin m, 0 < -((-1 : ℝ) ^ (i : ℕ) * (v i.succ - v i.castSucc)))) :
    ∃ (p : ℝ[X]) (y : Fin (m + 1) → ℝ),
      p.natDegree = m + 2 ∧
      (p.Monic ∨ (-p).Monic) ∧
      y 0 = 0 ∧
      StrictMono y ∧
      (∀ k : Fin (m + 1), p.eval (y k) = v k) ∧
      (∀ t : ℝ, p.derivative.eval t = 0 ↔ t ∈ Set.range y) ∧
      (∀ k : Fin (m + 1), IsStrictLocalExtr (fun t ↦ p.eval t) (y k)) := by
  have aux : ∀ w : Fin (m + 1) → ℝ,
      (∀ i : Fin m, 0 < (-1 : ℝ) ^ (m - (i : ℕ)) * (w i.succ - w i.castSucc)) →
      ∃ (q : ℝ[X]) (y : Fin (m + 1) → ℝ),
        q.natDegree = m + 2 ∧
        q.Monic ∧
        y 0 = 0 ∧
        StrictMono y ∧
        (∀ k : Fin (m + 1), q.eval (y k) = w k) ∧
        (∀ t : ℝ, q.derivative.eval t = 0 ↔ t ∈ Set.range y) ∧
        (∀ k : Fin (m + 1), IsStrictLocalExtr (fun t ↦ q.eval t) (y k)) := by
    intro w hw
    obtain ⟨y, hy0, hy_mono, hy_eval⟩ := exists_nodalAntideriv_add_C_with_interior_values w hw
    let q : ℝ[X] := nodalAntideriv y + C (w 0)
    have hdeg_lt : (C (w 0)).natDegree < (nodalAntideriv y).natDegree := by
      rw [natDegree_C, natDegree_nodalAntideriv]
      omega
    have hq_deg : q.natDegree = m + 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_nodalAntideriv]
    have hq_monic : q.Monic := (monic_nodalAntideriv y).add_of_left
      ((degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos (m + 1)))).trans_eq
        (by rw [degree_eq_natDegree (nodalAntideriv_ne_zero y), natDegree_nodalAntideriv]; rfl))
    refine ⟨q, y, hq_deg, hq_monic, hy0, hy_mono, hy_eval, fun t ↦ ?_, fun k ↦ ?_⟩
    · simp only [q, derivative_add, derivative_C, add_zero, derivative_nodalAntideriv,
        eval_nodalDerivPoly_eq_zero_iff]
    · have hfn : (fun t ↦ q.eval t) = fun t ↦ (nodalAntideriv y).eval t + w 0 := by
        ext t
        simp [q]
      rw [hfn]
      exact (isStrictLocalExtr_eval_nodalAntideriv hy_mono k).add_const (w 0)
  rcases m with _ | m'
  · obtain ⟨q, y, hdeg, hmonic, hy0, hymono, hyeval, hcrit, hextr⟩ :=
      aux v (fun i ↦ Fin.elim0 i)
    exact ⟨q, y, hdeg, Or.inl hmonic, hy0, hymono, hyeval, hcrit, hextr⟩
  · have hshift : ∀ (u₁ u₂ : ℝ) (i : Fin (m' + 1)),
        (-1 : ℝ) ^ (m' + 1 - (i : ℕ)) * ((-u₁) - (-u₂)) =
          (-1 : ℝ) ^ (m' - (i : ℕ)) * (u₁ - u₂) := by
      intro u₁ u₂ i
      have hexp : m' + 1 - (i : ℕ) = (m' - (i : ℕ)) + 1 := by
        have hlt : (i : ℕ) < m' + 1 := i.isLt
        omega
      rw [hexp, pow_succ]
      ring
    rcases monic_orientation_or_neg v hv with hmon | hneg_mon
    · have hneg' : ∀ i : Fin (m' + 1),
          0 < (-1 : ℝ) ^ (m' + 1 - (i : ℕ)) * ((-v i.succ) - (-v i.castSucc)) := by
        intro i
        rw [hshift]
        exact hmon i
      obtain ⟨q, y, hdeg, hmonic, hy0, hymono, hyeval, hcrit, hextr⟩ :=
        aux (fun k ↦ -v k) hneg'
      refine ⟨-q, y, by simpa using hdeg, Or.inr (by simpa using hmonic), hy0, hymono,
        fun k ↦ by simp [hyeval k], fun t ↦ by simp [hcrit t], fun k ↦ ?_⟩
      have hfn : (fun t ↦ (-q).eval t) = fun t ↦ -q.eval t := by
        ext t
        simp
      rw [hfn]
      exact (hextr k).neg
    · have hpos' : ∀ i : Fin (m' + 1),
          0 < (-1 : ℝ) ^ (m' + 1 - (i : ℕ)) * (v i.succ - v i.castSucc) := by
        intro i
        have hi := hneg_mon i
        have hrel := hshift (-v i.succ) (-v i.castSucc) i
        simp only [neg_neg] at hrel
        linarith
      obtain ⟨q, y, hdeg, hmonic, hy0, hymono, hyeval, hcrit, hextr⟩ := aux v hpos'
      exact ⟨q, y, hdeg, Or.inl hmonic, hy0, hymono, hyeval, hcrit, hextr⟩

/-- Monic `(m + 3)`-point helper for Chandler Davis's theorem (`M = m + 1 ≥ 1`). -/
private theorem exists_monic_polynomial_with_alternating_critical_values (m : ℕ)
    (f : Fin (m + 3) → ℝ)
    (hf : ∀ i : Fin (m + 2), 0 < (-1 : ℝ) ^ (m + 1 - (i : ℕ)) * (f i.succ - f i.castSucc)) :
    ∃ (p : ℝ[X]) (y : Fin (m + 3) → ℝ),
      p.natDegree = m + 2 ∧
      StrictMono y ∧
      (∀ i : Fin (m + 3), p.eval (y i) = f i) ∧
      (∀ k : Fin (m + 1), p.derivative.eval (y k.succ.castSucc) = 0) ∧
      (∀ t : ℝ, p.derivative.eval t = 0 ↔ ∃ k : Fin (m + 1), t = y k.succ.castSucc) ∧
      (∀ k : Fin (m + 1), IsStrictLocalExtr (fun t ↦ p.eval t) (y k.succ.castSucc)) ∧
      (∀ i : Fin (m + 2),
        StrictMonoOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ)) ∨
          StrictAntiOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ))) := by
  let v : Fin (m + 1) → ℝ := fun k ↦ f k.succ.castSucc
  have hv : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - (j : ℕ)) * (v j.succ - v j.castSucc) := by
    intro j
    have hj := hf j.castSucc.succ
    have hexp : m + 1 - (j.castSucc.succ : ℕ) = m - (j : ℕ) := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hsucc : j.castSucc.succ.succ = j.succ.succ.castSucc := Fin.ext (by simp)
    have hcast : j.castSucc.succ.castSucc = j.castSucc.succ.castSucc := rfl
    rw [hexp, hsucc] at hj
    exact hj
  obtain ⟨y_int, hy0, hy_int_mono, hy_int_eval⟩ :=
    exists_nodalAntideriv_add_C_with_interior_values v hv
  let p : ℝ[X] := nodalAntideriv y_int + C (v 0)
  have hp_deg : p.natDegree = m + 2 := by
    have hdeg_lt : (C (v 0)).natDegree < (nodalAntideriv y_int).natDegree := by
      rw [natDegree_C, natDegree_nodalAntideriv]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_nodalAntideriv]
  -- Construct right exterior point `y_right > y_int (Fin.last m)`
  have hright_lt : p.eval (y_int (Fin.last m)) < f (Fin.last (m + 2)) := by
    have hlast_step := hf (Fin.last (m + 1))
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.succ_last] at hlast_step
    have hidx : (Fin.last (m + 1)).castSucc = (Fin.last m).succ.castSucc := Fin.ext (by simp)
    rw [hy_int_eval (Fin.last m)]
    change f (Fin.last m).succ.castSucc < f (Fin.last (m + 2))
    rw [← hidx]
    linarith
  have hp_top : Filter.Tendsto (fun t ↦ p.eval t) Filter.atTop Filter.atTop := by
    have hfn : (fun t ↦ p.eval t) = fun t ↦ (nodalAntideriv y_int).eval t + v 0 := by
      ext t
      simp [p]
    rw [hfn]
    exact (tendsto_eval_nodalAntideriv_atTop y_int).atTop_add tendsto_const_nhds
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hp_top.eventually_ge_atTop (f (Fin.last (m + 2))))
  let T : ℝ := max (y_int (Fin.last m) + 1) T₀
  have hT_gt : y_int (Fin.last m) < T := by
    have h1 : y_int (Fin.last m) < y_int (Fin.last m) + 1 := by linarith
    exact h1.trans_le (le_max_left _ _)
  have hpT_ge : f (Fin.last (m + 2)) ≤ p.eval T := hT₀ T (le_max_right _ _)
  obtain ⟨y_right, hy_right_mem, hy_right_eval⟩ := intermediate_value_Icc hT_gt.le
    p.continuous.continuousOn ⟨hright_lt.le, hpT_ge⟩
  have hy_right_gt : y_int (Fin.last m) < y_right := by
    refine lt_of_le_of_ne hy_right_mem.1 fun heq ↦ ?_
    rw [← heq] at hy_right_eval
    linarith
  -- Construct left exterior point `y_left < y_int 0`
  have hleft_pos : 0 < (-1 : ℝ) ^ (m + 2) * (f 0 - v 0) := by
    have h0_step := hf 0
    have hv0 : v 0 = f (0 : Fin (m + 2)).succ := rfl
    simp only [Fin.val_zero, Nat.sub_zero, Fin.castSucc_zero] at h0_step
    rw [hv0]
    have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_neg_one]
    rw [hpow]
    linarith
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m + 2) * (nodalAntideriv y_int).eval t
  have hg_cont : Continuous g := continuous_const.mul (nodalAntideriv y_int).continuous
  have hg_y0 : g (y_int 0) = 0 := by simp [g, hy0]
  have hg_bot : Filter.Tendsto g Filter.atBot Filter.atTop :=
    tendsto_mul_eval_nodalAntideriv_atBot y_int
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atBot.mp
    (hg_bot.eventually_ge_atTop ((-1 : ℝ) ^ (m + 2) * (f 0 - v 0)))
  let S : ℝ := min (y_int 0 - 1) S₀
  have hS_lt : S < y_int 0 := by
    have h1 : y_int 0 - 1 < y_int 0 := by linarith
    exact (min_le_left _ _).trans_lt h1
  have hgS_ge : (-1 : ℝ) ^ (m + 2) * (f 0 - v 0) ≤ g S := hS₀ S (min_le_right _ _)
  obtain ⟨y_left, hy_left_mem, hy_left_g⟩ := intermediate_value_Icc' hS_lt.le hg_cont.continuousOn
    ⟨by rw [hg_y0]; exact hleft_pos.le, hgS_ge⟩
  have hy_left_eval : p.eval y_left = f 0 := by
    have hpow_ne : (-1 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub : (nodalAntideriv y_int).eval y_left = f 0 - v 0 :=
      mul_left_cancel₀ hpow_ne hy_left_g
    simp only [p, eval_add, eval_C, hsub]
    ring
  have hy_left_lt : y_left < y_int 0 := by
    refine lt_of_le_of_ne hy_left_mem.2 fun heq ↦ ?_
    rw [heq, hg_y0] at hy_left_g
    linarith
  -- Assemble full `(m + 3)`-tuple `y`
  let y : Fin (m + 3) → ℝ := Fin.cons y_left (Fin.snoc y_int y_right)
  have hy_zero : y 0 = y_left := by simp [y]
  have hy_mid : ∀ k : Fin (m + 1), y k.succ.castSucc = y_int k := fun k ↦ by
    rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext (by simp)]; simp [y]
  have hy_last : y (Fin.last (m + 2)) = y_right := by
    rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ from Fin.ext (by simp)]; simp [y]
  have hy_mono : StrictMono y := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, hy_zero,
        show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc from Fin.ext (by simp),
        hy_mid 0]
      exact hy_left_lt
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [hy_mid (Fin.last m),
          show (Fin.last m).succ.succ = Fin.last (m + 2) from Fin.ext (by simp), hy_last]
        exact hy_right_gt
      | cast r =>
        rw [show r.castSucc.succ.castSucc = (r.castSucc).succ.castSucc from rfl, hy_mid r.castSucc,
          show r.castSucc.succ.succ = r.succ.succ.castSucc from Fin.ext (by simp), hy_mid r.succ]
        exact hy_int_mono Fin.castSucc_lt_succ
  have hy_eval_all : ∀ i : Fin (m + 3), p.eval (y i) = f i := by
    intro i
    cases i using Fin.cases with
    | zero => rw [hy_zero, hy_left_eval]
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [show (Fin.last (m + 1)).succ = Fin.last (m + 2) from Fin.ext (by simp), hy_last]
        exact hy_right_eval
      | cast k =>
        rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext (by simp), hy_mid k]
        exact hy_int_eval k
  have hp_deriv_iff : ∀ t : ℝ,
      p.derivative.eval t = 0 ↔ ∃ k : Fin (m + 1), t = y k.succ.castSucc := by
    intro t
    simp only [p, derivative_add, derivative_C, add_zero, derivative_nodalAntideriv,
      eval_nodalDerivPoly_eq_zero_iff, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hy_mid k, hk]⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, hy_mid k]⟩⟩
  have hfn : (fun t ↦ p.eval t) = fun t ↦ (nodalAntideriv y_int).eval t + v 0 := by
    ext t; simp [p]
  have hp_extr : ∀ k : Fin (m + 1),
      IsStrictLocalExtr (fun t ↦ p.eval t) (y k.succ.castSucc) := fun k ↦ by
    rw [hy_mid k, hfn]
    exact (isStrictLocalExtr_eval_nodalAntideriv hy_int_mono k).add_const (v 0)
  have hmono_add : ∀ {s : Set ℝ} {h₀ : ℝ → ℝ}, StrictMonoOn h₀ s →
      StrictMonoOn (fun t ↦ h₀ t + v 0) s := fun hm a ha b hb hab ↦ add_lt_add_left (hm ha hb hab) _
  have hanti_add : ∀ {s : Set ℝ} {h₀ : ℝ → ℝ}, StrictAntiOn h₀ s →
      StrictAntiOn (fun t ↦ h₀ t + v 0) s := fun ha a h₁ b h₂ hab ↦ add_lt_add_left (ha h₁ h₂ hab) _
  have hp_mono_or_anti : ∀ i : Fin (m + 2),
      StrictMonoOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ)) ∨
        StrictAntiOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ)) := by
    rw [hfn]
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, hy_zero,
        show (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc from Fin.ext (by simp),
        hy_mid 0]
      have hsub : Set.Icc y_left (y_int 0) ⊆ Set.Iic (y_int 0) := fun _ ht ↦ ht.2
      exact (Nat.even_or_odd (m + 1)).imp
        (fun he ↦ hmono_add
          ((strictMonoOn_eval_nodalAntideriv_Iic_of_even hy_int_mono he).mono hsub))
        (fun ho ↦ hanti_add
          ((strictAntiOn_eval_nodalAntideriv_Iic_of_odd hy_int_mono ho).mono hsub))
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        rw [hy_mid (Fin.last m),
          show (Fin.last m).succ.succ = Fin.last (m + 2) from Fin.ext (by simp), hy_last]
        exact Or.inl (hmono_add ((strictMonoOn_eval_nodalAntideriv_Ici hy_int_mono).mono
          fun _ ht ↦ ht.1))
      | cast r =>
        rw [show r.castSucc.succ.castSucc = (r.castSucc).succ.castSucc from rfl, hy_mid r.castSucc,
          show r.castSucc.succ.succ = r.succ.succ.castSucc from Fin.ext (by simp), hy_mid r.succ]
        exact (Nat.even_or_odd (m - (r : ℕ))).imp
          (fun he ↦ hmono_add (strictMonoOn_eval_nodalAntideriv_Icc_of_even hy_int_mono r he))
          (fun ho ↦ hanti_add (strictAntiOn_eval_nodalAntideriv_Icc_of_odd hy_int_mono r ho))
  exact ⟨p, y, hp_deg, hy_mono, hy_eval_all, fun k ↦ (hp_deriv_iff _).mpr ⟨k, rfl⟩,
    hp_deriv_iff, hp_extr, hp_mono_or_anti⟩

/-- **Chandler Davis's Polynomial Critical Values Theorem** (endpoint-extended form across all
`M : ℕ`): for any tuple `f : Fin (M + 2) → ℝ` with strictly alternating consecutive increments,
there exist a real polynomial `p : ℝ[X]` of degree `M + 1` and strictly increasing points
`y : Fin (M + 2) → ℝ` such that `p.eval (y i) = f i` for all `i`, the real critical points of `p`
are precisely `{y k.succ.castSucc | k : Fin M}`, every critical point is a strict local extremum,
and `p` is strictly monotone or strictly antitone on each closed subinterval `[y_i, y_{i + 1}]`. -/
theorem exists_polynomial_with_alternating_critical_values (M : ℕ) (f : Fin (M + 2) → ℝ)
    (hf : (∀ i : Fin (M + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc)) ∨
      (∀ i : Fin (M + 1), 0 < -((-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc)))) :
    ∃ (p : ℝ[X]) (y : Fin (M + 2) → ℝ),
      p.natDegree = M + 1 ∧
      StrictMono y ∧
      (∀ i : Fin (M + 2), p.eval (y i) = f i) ∧
      (∀ k : Fin M, p.derivative.eval (y k.succ.castSucc) = 0) ∧
      (∀ t : ℝ, p.derivative.eval t = 0 ↔ ∃ k : Fin M, t = y k.succ.castSucc) ∧
      (∀ k : Fin M, IsStrictLocalExtr (fun t ↦ p.eval t) (y k.succ.castSucc)) ∧
      (∀ i : Fin (M + 1),
        StrictMonoOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ)) ∨
          StrictAntiOn (fun t ↦ p.eval t) (Set.Icc (y i.castSucc) (y i.succ))) := by
  rcases M with _ | m
  · have hdiff : 0 < f 1 - f 0 ∨ 0 < -(f 1 - f 0) := by
      rcases hf with hpos | hneg
      · exact Or.inl (by simpa using hpos 0)
      · exact Or.inr (by simpa using hneg 0)
    have hne : f 1 - f 0 ≠ 0 := by
      rcases hdiff with h1 | h2 <;> linarith
    let p : ℝ[X] := C (f 0) + C (f 1 - f 0) * X
    let y : Fin 2 → ℝ := ![(0 : ℝ), 1]
    have hp_deg : p.natDegree = 1 := by
      have hCX_deg : (C (f 1 - f 0) * X).natDegree = 1 := by
        rw [natDegree_C_mul hne, natDegree_X]
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · exact hCX_deg
      · rw [hCX_deg, natDegree_C]
        exact zero_lt_one
    have hy_mono : StrictMono y := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      simp [y]
    have hy_eval : ∀ i : Fin 2, p.eval (y i) = f i := by
      intro i
      fin_cases i <;> simp [p, y]
    have hp_deriv : ∀ t : ℝ, p.derivative.eval t = 0 ↔ ∃ k : Fin 0, t = y k.succ.castSucc := by
      intro t
      simp [p, hne]
    refine ⟨p, y, hp_deg, hy_mono, hy_eval, fun k ↦ Fin.elim0 k, hp_deriv,
      fun k ↦ Fin.elim0 k, fun i ↦ ?_⟩
    fin_cases i
    rcases hdiff with hpos | hneg
    · left
      intro a _ b _ hab
      simp only [p, eval_add, eval_C, eval_mul, eval_X]
      nlinarith
    · right
      intro a _ b _ hab
      simp only [p, eval_add, eval_C, eval_mul, eval_X]
      nlinarith
  · rcases monic_orientation_or_neg f hf with hmon | hneg_mon
    · exact exists_monic_polynomial_with_alternating_critical_values m f hmon
    · obtain ⟨q, y, hq_deg, hy_mono, hy_eval, hq_crit, hq_deriv_iff, hq_extr, hq_mono⟩ :=
        exists_monic_polynomial_with_alternating_critical_values m (fun i ↦ -f i) hneg_mon
      refine ⟨-q, y, by simpa using hq_deg, hy_mono, fun i ↦ by simp [hy_eval i],
        fun k ↦ by rw [derivative_neg, eval_neg, hq_crit k, neg_zero],
        fun t ↦ by simp [hq_deriv_iff t], fun k ↦ ?_, fun i ↦ ?_⟩
      · have hfn : (fun t ↦ (-q).eval t) = fun t ↦ -q.eval t := by
          ext t
          simp
        rw [hfn]
        exact (hq_extr k).neg
      · rcases hq_mono i with hinc | hdec
        · right
          intro a ha b hb hab
          have h := hinc ha hb hab
          simp only [eval_neg]
          linarith
        · left
          intro a ha b hb hab
          have h := hdec ha hb hab
          simp only [eval_neg]
          linarith

end ChandlerDavis

/-! ### 4. Converse alternating-chain degree lower bound and sharpness -/

section ConverseDegreeBound

/-- **Converse alternating-value degree lower bound (peak/valley form)**: if `z : Fin (k + 2) → ℝ`
is strictly increasing, `p.eval (z 0) ≠ p.eval (z 1)`, and at every interior triple
`(z_i, z_{i + 1}, z_{i + 2})` (`i : Fin k`) `p.eval (z_{i + 1})` is either strictly greater than
both neighbors (a strict peak) or strictly smaller than both neighbors (a strict valley), then
`k + 1 ≤ p.natDegree` (and in particular `p ≠ 0`). -/
theorem natDegree_ge_of_alternating_eval {k : ℕ} {z : Fin (k + 2) → ℝ} (hz : StrictMono z)
    {p : ℝ[X]} (hne : p.eval (z 0) ≠ p.eval (z 1))
    (halt : ∀ i : Fin k,
      (p.eval (z i.castSucc.castSucc) < p.eval (z i.castSucc.succ) ∧
          p.eval (z i.succ.succ) < p.eval (z i.castSucc.succ)) ∨
        (p.eval (z i.castSucc.succ) < p.eval (z i.castSucc.castSucc) ∧
          p.eval (z i.castSucc.succ) < p.eval (z i.succ.succ))) :
    k + 1 ≤ p.natDegree := by
  classical
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra! hdeg0
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
    rw [eq_C_of_natDegree_eq_zero h0] at hne
    simp at hne
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hd0 : p.natDegree = 0 := derivative_eq_zero.mp h0
    omega
  have hmvt : ∀ j : Fin (k + 1), ∃ c ∈ Set.Ioo (z j.castSucc) (z j.succ),
      p.derivative.eval c =
        (p.eval (z j.succ) - p.eval (z j.castSucc)) / (z j.succ - z j.castSucc) := by
    intro j
    have hlt : z j.castSucc < z j.succ := hz Fin.castSucc_lt_succ
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun t ↦ p.eval t) hlt
      p.continuous.continuousOn p.differentiable.differentiableOn
    rw [p.deriv] at hc_eq
    exact ⟨c, hc_mem, hc_eq⟩
  choose c hc_mem hc_deriv using hmvt
  have hc_mono : StrictMono c := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hleft : c i.castSucc < z i.castSucc.succ := (hc_mem i.castSucc).2
    have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    have hright : z i.succ.castSucc < c i.succ := (hc_mem i.succ).1
    rw [hmid] at hleft
    exact hleft.trans hright
  have hivt : ∀ i : Fin k, ∃ r ∈ Set.Ioo (c i.castSucc) (c i.succ),
      p.derivative.eval r = 0 := by
    intro i
    have hclt : c i.castSucc < c i.succ := hc_mono Fin.castSucc_lt_succ
    have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    have hden₁ : 0 < z i.castSucc.succ - z i.castSucc.castSucc :=
      sub_pos.mpr (hz Fin.castSucc_lt_succ)
    have hden₂ : 0 < z i.succ.succ - z i.succ.castSucc :=
      sub_pos.mpr (hz Fin.castSucc_lt_succ)
    rcases halt i with ⟨hpeak₁, hpeak₂⟩ | ⟨hval₁, hval₂⟩
    · have hd₁ : 0 < p.derivative.eval (c i.castSucc) := by
        rw [hc_deriv i.castSucc]
        exact div_pos (sub_pos.mpr hpeak₁) hden₁
      have hd₂ : p.derivative.eval (c i.succ) < 0 := by
        rw [hc_deriv i.succ, ← hmid]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hpeak₂) (hmid ▸ hden₂)
      obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hclt.le
        p.derivative.continuous.continuousOn ⟨hd₂.le, hd₁.le⟩
      have hr_ne₁ : r ≠ c i.castSucc := fun heq ↦ by rw [heq] at hr_zero; linarith
      have hr_ne₂ : r ≠ c i.succ := fun heq ↦ by rw [heq] at hr_zero; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne₁.symm, lt_of_le_of_ne hr_mem.2 hr_ne₂⟩, hr_zero⟩
    · have hd₁ : p.derivative.eval (c i.castSucc) < 0 := by
        rw [hc_deriv i.castSucc]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hval₁) hden₁
      have hd₂ : 0 < p.derivative.eval (c i.succ) := by
        rw [hc_deriv i.succ, ← hmid]
        exact div_pos (sub_pos.mpr hval₂) (hmid ▸ hden₂)
      obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc hclt.le
        p.derivative.continuous.continuousOn ⟨hd₁.le, hd₂.le⟩
      have hr_ne₁ : r ≠ c i.castSucc := fun heq ↦ by rw [heq] at hr_zero; linarith
      have hr_ne₂ : r ≠ c i.succ := fun heq ↦ by rw [heq] at hr_zero; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne₁.symm, lt_of_le_of_ne hr_mem.2 hr_ne₂⟩, hr_zero⟩
  choose r hr_mem hr_root using hivt
  have hr_inj : Function.Injective r := by
    have hr_mono : StrictMono r := by
      intro i₁ i₂ hi
      have hle : i₁.succ ≤ i₂.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact Fin.lt_def.mp hi
      exact ((hr_mem i₁).2.trans_le (hc_mono.monotone hle)).trans (hr_mem i₂).1
    exact hr_mono.injective
  let Z : Finset ℝ := Finset.univ.image r
  have hZ_card : Z.card = k := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
  have hZ_sub : Z.val ⊆ p.derivative.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (mem_roots hp'_ne).mpr (hr_root i)
  have hk_le_deriv : k ≤ p.derivative.natDegree := by
    rw [← hZ_card]
    exact card_le_degree_of_subset_roots hZ_sub
  have hderiv_deg : p.derivative.natDegree = p.natDegree - 1 := p.natDegree_derivative
  omega

/-- **Converse alternating-value degree lower bound (signed-increment form)**: if
`z : Fin (k + 1) → ℝ` is strictly increasing and the `k` consecutive value differences of `p`
strictly alternate in sign, then `k ≤ p.natDegree` (and `p ≠ 0` whenever `0 < k`). -/
theorem natDegree_ge_of_alternating_sign_eval {k : ℕ} {z : Fin (k + 1) → ℝ} (hz : StrictMono z)
    {p : ℝ[X]}
    (halt : (∀ i : Fin k, 0 < (-1 : ℝ) ^ (i : ℕ) * (p.eval (z i.succ) - p.eval (z i.castSucc))) ∨
      (∀ i : Fin k, 0 < -((-1 : ℝ) ^ (i : ℕ) * (p.eval (z i.succ) - p.eval (z i.castSucc))))) :
    k ≤ p.natDegree := by
  rcases k with _ | m
  · exact Nat.zero_le _
  · have hne : p.eval (z 0) ≠ p.eval (z 1) := by
      rcases halt with hpos | hneg
      · have h0 := hpos 0
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
          Fin.castSucc_zero] at h0
        linarith
      · have h0 := hneg 0
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
          Fin.castSucc_zero] at h0
        linarith
    refine natDegree_ge_of_alternating_eval hz hne fun i ↦ ?_
    have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    rcases halt with hpos | hneg
    · have h₁ := hpos i.castSucc
      have h₂ := hpos i.succ
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, ← hmid] at h₁ h₂
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · rw [he.neg_one_pow] at h₁ h₂
        exact Or.inl ⟨by linarith, by linarith⟩
      · rw [ho.neg_one_pow] at h₁ h₂
        exact Or.inr ⟨by linarith, by linarith⟩
    · have h₁ := hneg i.castSucc
      have h₂ := hneg i.succ
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, ← hmid] at h₁ h₂
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · rw [he.neg_one_pow] at h₁ h₂
        exact Or.inr ⟨by linarith, by linarith⟩
      · rw [ho.neg_one_pow] at h₁ h₂
        exact Or.inl ⟨by linarith, by linarith⟩

/-- **Degree optimality in Chandler Davis's theorem**: any polynomial `q : ℝ[X]` interpolating a
strictly alternating `(M + 2)`-tuple `f` along a strictly increasing point tuple
`z : Fin (M + 2) → ℝ` has `M + 1 ≤ q.natDegree`. -/
theorem natDegree_ge_succ_of_eval_eq_alternating {M : ℕ} {f z : Fin (M + 2) → ℝ}
    (hf : (∀ i : Fin (M + 1), 0 < (-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc)) ∨
      (∀ i : Fin (M + 1), 0 < -((-1 : ℝ) ^ (i : ℕ) * (f i.succ - f i.castSucc))))
    (hz : StrictMono z) {q : ℝ[X]} (hq : ∀ i : Fin (M + 2), q.eval (z i) = f i) :
    M + 1 ≤ q.natDegree := by
  refine natDegree_ge_of_alternating_sign_eval hz ?_
  simpa [hq] using hf

/-! ### 5. Concrete sharpness and hypothesis-necessity witnesses -/

/-- Sharpness witness (`k = 1`, `X ^ 2` on `![-1, 0, 1]`): `X ^ 2` satisfies the strict valley
alternation on `![-1, 0, 1]` and attains the exact lower bound `natDegree = 2 = 1 + 1`. -/
theorem natDegree_X_sq_alternating_sharp :
    StrictMono (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) ∧
      (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] 0) ≠
        (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] 1) ∧
      (∀ i : Fin 1,
        (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] i.castSucc.succ) <
            (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] i.castSucc.castSucc) ∧
          (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] i.castSucc.succ) <
            (X ^ 2 : ℝ[X]).eval (![(-1 : ℝ), 0, 1] i.succ.succ)) ∧
      (X ^ 2 : ℝ[X]).natDegree = 2 := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num
  · norm_num
  · intro i
    fin_cases i
    norm_num

/-- Hypothesis-necessity witness (`k = 1`): without strict sign alternation (e.g. strictly
increasing values `-1 < 0 < 1` of `p = X` on `![-1, 0, 1]`), `p.eval (z 0) ≠ p.eval (z 1)` and
`StrictMono z` hold while `p.natDegree = 1 < 1 + 1`. -/
theorem exists_strictMono_eval_lt_natDegree_without_alternation :
    ∃ (z : Fin 3 → ℝ) (p : ℝ[X]),
      StrictMono z ∧
      p.eval (z 0) ≠ p.eval (z 1) ∧
      (∀ j : Fin 2, p.eval (z j.castSucc) < p.eval (z j.succ)) ∧
      p.natDegree < 2 := by
  refine ⟨![(-1 : ℝ), 0, 1], X, ?_, by norm_num, fun j ↦ by fin_cases j <;> norm_num, by simp⟩
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num

end ConverseDegreeBound

end PaperLib.Polynomial
