module

public import PaperLib.NumberTheory.Sieve.LinearSieveDensity
public import PaperLib.NumberTheory.Sieve.LinearSieveFunctions

import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear Sieve Auxiliary Functions, Abel Summation, and Integral Bounds

This module develops the auxiliary remainder functions `Nat.linearSievePhiPlus`,
`Nat.linearSievePhiMinus`, `Nat.linearSievePsiPlus`, and `Nat.linearSievePsiMinus`, Abel summation
bounds for Rosser–Iwaniec linear sieve densities, large-$u$ and small-$D$ estimates for
`Nat.linearSieveWeight`, large-$D$ parameter setup, and the contraction integral inequalities used
in the Rosser–Iwaniec / Jurkat–Richert induction, under standard Lean axioms.

## Main declarations

- `Finset.sum_filter_mul_prod_lt_eq_sub`,
  `Nat.prod_primeFactors_filter_lt_le_of_isRosserIwaniecDensity`,
  `Nat.sum_primeFactors_mul_prod_lt_phi_le`: product-tail and Abel-summation bounds.
- `Nat.abs_sum_divisors_linearSieveWeight_mul_sub_prod_le`,
  `Nat.abs_sum_divisors_linearSieveWeight_mul_le_of_le_log`,
  `Nat.rosserIwaniec_small_D`, `Nat.rosserIwaniec_large_D_params`,
  `Nat.rosserIwaniec_qw_tail`: combinatorial tail, small-$D$, and $Q_w$-tail bounds.
- `Nat.linearSievePhiPlus`, `Nat.linearSievePhiMinus`, `Nat.linearSievePsiPlus`,
  `Nat.linearSievePsiMinus`: auxiliary deviation and damping functions with `_def`, `_apply`,
  positivity, antitonicity, and exponential-decay lemmas.
- `Nat.integral_linearSievePhiMinus_sub_one_le`, `Nat.integral_linearSievePhiPlus_sub_one_le`,
  `Nat.integral_rpow_mul_linearSievePsiPlus_sub_one_le`,
  `Nat.integral_rpow_mul_linearSievePsiMinus_sub_one_le`: integral contraction estimates.
-/

public section

open ArithmeticFunction Finset Filter MeasureTheory Real Set Topology
open scoped ArithmeticFunction.Moebius

namespace Finset

/-- Telescoping identity for $\sum_{w_1 \le p < w_2} g(p) \prod_{q < p} (1 - g(q))$. -/
theorem sum_filter_mul_prod_lt_eq_sub (S : Finset ℕ) (g : ℕ → ℝ) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    ∑ p ∈ S.filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ) ∧ (p : ℝ) < w₂),
        g p * (∏ q ∈ S with q < p, (1 - g q)) =
      (∏ q ∈ S.filter (fun q : ℕ ↦ (q : ℝ) < w₁), (1 - g q)) -
        (∏ q ∈ S.filter (fun q : ℕ ↦ (q : ℝ) < w₂), (1 - g q)) := by
  let T := S.filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ) ∧ (p : ℝ) < w₂)
  let A := S.filter (fun q : ℕ ↦ (q : ℝ) < w₁)
  have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun q ha ht ↦
    not_lt.mpr (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ha).2
  have hsub : ∀ p ∈ T, S.filter (· < p) = A ∪ T.filter (· < p) := fun p hp ↦ by
    ext q; simp only [Finset.mem_filter, Finset.mem_union, T, A]
    exact ⟨fun ⟨hs, hqp⟩ ↦ if h1 : (q : ℝ) < w₁ then Or.inl ⟨hs, h1⟩ else Or.inr
      ⟨⟨hs, not_lt.mp h1, (Nat.cast_lt.mpr hqp).trans (Finset.mem_filter.mp hp).2.2⟩, hqp⟩,
      fun h ↦ h.elim (fun ⟨hs, h1⟩ ↦ ⟨hs, Nat.cast_lt.mp
        (h1.trans_le (Finset.mem_filter.mp hp).2.1)⟩) fun ⟨⟨hs, _⟩, hqp⟩ ↦ ⟨hs, hqp⟩⟩
  have hunion : A ∪ T = S.filter (fun q : ℕ ↦ (q : ℝ) < w₂) := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, T, A]
    exact ⟨fun h ↦ h.elim (fun ⟨hs, h1⟩ ↦ ⟨hs, h1.trans_le hw⟩) fun ⟨hs, _, h2⟩ ↦ ⟨hs, h2⟩,
      fun ⟨hs, h2⟩ ↦ if h1 : (q : ℝ) < w₁ then Or.inl ⟨hs, h1⟩ else Or.inr ⟨hs, not_lt.mp h1, h2⟩⟩
  rw [show ∑ p ∈ T, g p * (∏ q ∈ S with q < p, (1 - g q)) =
      (∏ q ∈ A, (1 - g q)) * ∑ p ∈ T, g p * (∏ q ∈ T with q < p, (1 - g q)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦ by
      rw [hsub p hp, Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _))]; ring,
    Finset.sum_mul_prod_lt_eq_one_sub_prod T g, mul_sub, mul_one, ← Finset.prod_union hdisj,
    hunion]

end Finset

namespace Nat

private lemma abel_summation_parts_identity {N : ℕ} (hN : 0 < N) (phi W : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, phi k * (W (k + 1) - W k) = phi (N - 1) * W N - phi 0 * W 0 +
      ∑ k ∈ Finset.range (N - 1), (phi k - phi (k + 1)) * W (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; induction m with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_range_succ, ih m.succ_pos]; simp [Finset.sum_range_succ]; ring

/-- Lower-cutoff Euler product bound under `Nat.IsRosserIwaniecDensity`. -/
theorem prod_primeFactors_filter_lt_le_of_isRosserIwaniecDensity {P : ℕ} {g : ℕ → ℝ}
    {L w z : ℝ} (hri : IsRosserIwaniecDensity P g L) (hw : 2 ≤ w) (hwz : w ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) :
    (∏ q ∈ P.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w), (1 - g q)) ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) * (Real.log z / Real.log w) * (1 + L / Real.log w) := by
  rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, _, hgp, hbd⟩
  have heq : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      P.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) < w) := by
    ext p; simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨hp, h, _⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, h, hpz p hp⟩⟩
  rw [show (∏ q ∈ P.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w), (1 - g q)) =
      (∏ q ∈ P.primeFactors, (1 - g q)) *
        ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ by
    rw [heq, Finset.prod_inv_distrib, ← Finset.prod_filter_mul_prod_filter_not P.primeFactors
      (fun p : ℕ ↦ (p : ℝ) < w) (fun q ↦ 1 - g q), mul_assoc, mul_inv_cancel₀
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr (hgp p
      (Finset.mem_filter.mp hp).1).2.ne'), mul_one], mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd hw hwz)
    (Finset.prod_nonneg fun q hq ↦ sub_nonneg.mpr (hgp q hq).2.le)

/-- Abel summation / Riemann–Stieltjes bound for nonnegative antitone weights
$\phi(\log D / \log p)$ over $p \mid P$ with $w \le p < z$. -/
theorem sum_primeFactors_mul_prod_lt_phi_le {P : ℕ} {g : ℕ → ℝ} {L w z D δ : ℝ}
    (hri : IsRosserIwaniecDensity P g L) (hw : 2 ≤ w) (hwz : w ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hD : 2 ≤ D) (hδ0 : 0 < δ) {phi : ℝ → ℝ}
    (hphi_nn : ∀ t ∈ Icc (Real.log D / Real.log z) (Real.log D / Real.log w), 0 ≤ phi t)
    (hphi_anti : AntitoneOn phi (Icc (Real.log D / Real.log z) (Real.log D / Real.log w))) :
    let s := Real.log D / Real.log z; let u := Real.log D / Real.log w
    let η := L * u / Real.log D; let V := ∏ q ∈ P.primeFactors, (1 - g q)
    ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
        g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) * phi (Real.log D / Real.log p) ≤
      V * (((1 + η) * (δ / s) + η) * phi s + ((1 + η) / s) * ∫ t in s..u, phi t) := by
  intro s u η V; rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, _, hgp, _⟩
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hs_pos : 0 < s := _root_.div_pos hlogD hlogz
  have hsu : s ≤ u := div_le_div_of_nonneg_left hlogD.le hlogw (Real.log_le_log (by linarith) hwz)
  have hV_pos : 0 < V := Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  have hphi_int : IntervalIntegrable phi volume s u :=
    (hphi_anti.mono (by rw [Set.uIcc_of_le hsu])).intervalIntegrable
  rcases eq_or_lt_of_le hwz with rfl | hwz_lt
  · rw [Finset.filter_eq_empty_iff.mpr fun p hp ↦ not_le.mpr (hpz p hp), Finset.sum_empty]
    have hphi_s : 0 ≤ phi s := hphi_nn s ⟨le_rfl, hsu⟩
    have hint_nn : 0 ≤ ∫ t in s..u, phi t := intervalIntegral.integral_nonneg hsu hphi_nn
    exact mul_nonneg hV_pos.le (by positivity)
  let N : ℕ := ⌈(u - s) / δ⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (_root_.div_pos (sub_pos.mpr
    (div_lt_div_of_pos_left hlogD hlogw (Real.log_lt_log (by linarith) hwz_lt))) hδ0)
  let t : ℕ → ℝ := fun k ↦ min (s + (k : ℝ) * δ) u
  have ht0 : t 0 = s := by simp [t, hsu]
  have htN : t N = u :=
    min_eq_right (by linarith [(div_le_iff₀ hδ0).mp (Nat.le_ceil ((u - s) / δ))])
  have ht_mem : ∀ k, t k ∈ Icc s u := fun k ↦
    ⟨le_min (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ0.le]) hsu, min_le_right _ _⟩
  have ht_mono : Monotone t := fun _ _ hij ↦ min_le_min_right u (by gcongr)
  have ht_step : ∀ k, t (k + 1) - t k ≤ δ := fun k ↦ by
    dsimp only [t]; rcases le_or_gt (s + (k : ℝ) * δ) u with hk | hk
    · rw [min_eq_left hk]; have := min_le_left (s + ((k + 1 : ℕ) : ℝ) * δ) u
      push_cast at this ⊢; linarith
    · rw [min_eq_right hk.le, min_eq_right (by push_cast; linarith), sub_self]; exact hδ0.le
  let U : ℕ → ℝ := fun k ↦ D ^ (1 / t k)
  have hU_log : ∀ k, Real.log (U k) = Real.log D / t k := fun k ↦ by
    rw [Real.log_rpow (by linarith), one_div, inv_mul_eq_div]
  have hU_eq : ∀ {x t₀ : ℝ}, 0 < x → 0 < t₀ → Real.log D / Real.log x = t₀ → D ^ (1 / t₀) = x :=
    fun {x _} hx _ ht ↦ by
      have hne : Real.log x ≠ 0 := fun h ↦ by simp [h] at ht; linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) _), ← Real.exp_log hx,
        Real.log_rpow (by linarith), ← ht]; congr 1; field_simp [hne, hlogD.ne']
  have hU0 : U 0 = z := by dsimp [U]; rw [ht0]; exact hU_eq (by linarith) hs_pos rfl
  have hUN : U N = w := by dsimp [U]; rw [htN]; exact hU_eq (by linarith) (hs_pos.trans_le hsu) rfl
  have hU_anti : Antitone U := fun i j hij ↦ Real.rpow_le_rpow_of_exponent_le (by linarith)
    (one_div_le_one_div_of_le (hs_pos.trans_le (ht_mem i).1) (ht_mono hij))
  have hU_ge_w : ∀ k, w ≤ U k := fun k ↦ hUN ▸ Real.rpow_le_rpow_of_exponent_le (by linarith)
    (one_div_le_one_div_of_le (hs_pos.trans_le (ht_mem k).1) (htN ▸ (ht_mem k).2))
  let W : ℕ → ℝ := fun k ↦ ∏ q ∈ P.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < U k), (1 - g q)
  let B : ℕ → ℝ := fun k ↦ V * (1 + η) * (t k / s)
  have hW_le_B : ∀ k, W k ≤ B k := fun k ↦ by
    have hbd := prod_primeFactors_filter_lt_le_of_isRosserIwaniecDensity hri
      (hw.trans (hU_ge_w k)) ((hU_anti (Nat.zero_le k)).trans_eq hU0) hpz
    rw [hU_log, show Real.log z / (Real.log D / t k) = t k / s by
      dsimp only [s]; field_simp [hlogD.ne', hlogz.ne']] at hbd
    have hrem : 1 + L / (Real.log D / t k) ≤ 1 + η := by
      rw [show L / (Real.log D / t k) = L * t k / Real.log D by field_simp [hlogD.ne']]
      dsimp only [η]; gcongr; exact (ht_mem k).2
    exact (hbd.trans (mul_le_mul_of_nonneg_left hrem (mul_nonneg hV_pos.le
      (div_nonneg (hs_pos.trans_le (ht_mem k).1).le hs_pos.le)))).trans_eq
      (by dsimp [B, V]; ring)
  let bucket : ℕ → Finset ℕ := fun k ↦
    P.primeFactors.filter (fun p : ℕ ↦ U (k + 1) ≤ (p : ℝ) ∧ (p : ℝ) < U k)
  have hcov : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)) ⊆ (Finset.range N).biUnion bucket :=
    fun p hp ↦ by
      obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hp; rw [Finset.mem_biUnion]
      have hex : ∃ k < N, U (k + 1) ≤ (p : ℝ) :=
        ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos, by rwa [Nat.sub_add_cancel hN_pos, hUN]⟩
      let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
      refine ⟨k₀, Finset.mem_range.mpr hk₀.1, Finset.mem_filter.mpr ⟨hpP, hk₀.2, ?_⟩⟩
      by_cases hk0 : k₀ = 0
      · rw [hk0, hU0]; exact hpz p hpP
      · by_contra! hge; exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
          ⟨(Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos).trans hk₀.1,
            by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) bucket := fun i _ j _ hij ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hpi hpj
    have hi_ := Finset.mem_filter.mp hpi; have hj_ := Finset.mem_filter.mp hpj
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · linarith [hU_anti (Nat.succ_le_of_lt hlt)]
    · exact (hij rfl).elim
    · linarith [hU_anti (Nat.succ_le_of_lt hlt)]
  have hpt_mem : ∀ {p : ℕ}, p ∈ P.primeFactors → w ≤ (p : ℝ) → Real.log D / Real.log p ∈ Icc s u :=
    fun {p} hpP hpw ↦ by
      have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpP).two_le
      exact ⟨div_le_div_of_nonneg_left hlogD.le (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (hpz p hpP).le),
        div_le_div_of_nonneg_left hlogD.le hlogw (Real.log_le_log (by linarith) hpw)⟩
  have hsum_cov : ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
        g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) * phi (Real.log D / Real.log p) ≤
      ∑ k ∈ Finset.range N, phi (t k) * (W (k + 1) - W k) := calc
    _ ≤ ∑ p ∈ (Finset.range N).biUnion bucket, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          phi (Real.log D / Real.log p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun p hp _ ↦ by
          obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; have hpP := (Finset.mem_filter.mp hpk).1
          exact mul_nonneg (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
            sub_nonneg.mpr (hgp q (Finset.mem_filter.mp hq).1).2.le))
            (hphi_nn _ (hpt_mem hpP ((hU_ge_w (k + 1)).trans (Finset.mem_filter.mp hpk).2.1)))
    _ = ∑ k ∈ Finset.range N, ∑ p ∈ bucket k, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          phi (Real.log D / Real.log p) := Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range N, phi (t k) * (W (k + 1) - W k) := Finset.sum_le_sum fun k _ ↦
        (Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpP, hp_lo, hpk_hi⟩
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpP).two_le
          have htk_le : t k ≤ Real.log D / Real.log p := by
            have h1 := (Real.log_lt_log (by linarith) hpk_hi).trans_eq (hU_log k)
            rw [lt_div_iff₀ (hs_pos.trans_le (ht_mem k).1)] at h1
            exact (le_div_iff₀ (Real.log_pos (by linarith))).mpr ((mul_comm _ (t k)) ▸ h1.le)
          exact mul_le_mul_of_nonneg_left (hphi_anti (ht_mem k)
            (hpt_mem hpP ((hU_ge_w (k + 1)).trans hp_lo)) htk_le) (mul_nonneg (hgp p hpP).1
            (Finset.prod_nonneg fun q hq ↦ sub_nonneg.mpr (hgp q
            (Finset.mem_filter.mp hq).1).2.le))).trans_eq (by
              rw [← Finset.sum_mul, mul_comm _ (phi (t k)),
                Finset.sum_filter_mul_prod_lt_eq_sub P.primeFactors g (hU_anti (Nat.le_succ k))])
  have hparts_W : ∑ k ∈ Finset.range N, phi (t k) * (W (k + 1) - W k) ≤
      V * (η * phi s) + ∑ k ∈ Finset.range N, phi (t k) * (B (k + 1) - B k) := by
    have hW0 : W 0 = V := by
      dsimp only [W, V]; congr 1; exact Finset.filter_eq_self.mpr fun q hq ↦ hU0.symm ▸ hpz q hq
    have hB0 : -phi (t 0) * W 0 + phi (t 0) * B 0 = V * (η * phi s) := by
      rw [ht0, hW0]; dsimp only [B]; rw [ht0, div_self hs_pos.ne', mul_one]; ring
    have h1 := mul_le_mul_of_nonneg_left (hW_le_B N) (hphi_nn _ (ht_mem (N - 1)))
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N - 1)) ↦
      mul_le_mul_of_nonneg_left (hW_le_B (k + 1))
        (sub_nonneg.mpr (hphi_anti (ht_mem k) (ht_mem (k + 1)) (ht_mono (Nat.le_succ k))))
    linarith [abel_summation_parts_identity hN_pos (fun k ↦ phi (t k)) W,
      abel_summation_parts_identity hN_pos (fun k ↦ phi (t k)) B]
  have hB_diff : ∑ k ∈ Finset.range N, phi (t k) * (B (k + 1) - B k) ≤
      V * (((1 + η) * (δ / s)) * phi s + ((1 + η) / s) * ∫ x in s..u, phi x) := by
    simp_rw [show ∀ k, B (k + 1) - B k = (V * (1 + η) / s) * (t (k + 1) - t k) from
      fun k ↦ by dsimp only [B]; ring]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN_pos, zero_add]
    have hk0 : phi (t 0) * ((V * (1 + η) / s) * (t 1 - t 0)) ≤
      V * (((1 + η) * (δ / s)) * phi s) := by
      rw [ht0]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht0 ▸ ht_step 0)
        (by positivity)) (hphi_nn s ⟨le_rfl, hsu⟩)).trans_eq (by ring)
    have hterm : ∀ k ∈ Finset.Ico 1 N, phi (t k) * ((V * (1 + η) / s) * (t (k + 1) - t k)) ≤
        (V * (1 + η) / s) * ∫ x in (t (k - 1))..(t k), phi x := fun k hk ↦ by
      obtain ⟨hk1, hkN⟩ := Finset.mem_Ico.mp hk
      have hku : (k : ℝ) * δ < u - s := (lt_div_iff₀ hδ0).mp (Nat.lt_ceil.mp hkN)
      have htk_eq : t k - t (k - 1) = δ := by
        have : ((k - 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hδ0.le
        dsimp only [t]
        rw [min_eq_left (by linarith), min_eq_left (by linarith), Nat.cast_sub hk1,
          Nat.cast_one]; ring
      have ht_prev := ht_mono (Nat.sub_le k 1)
      have hint_phi : phi (t k) * (t (k + 1) - t k) ≤ ∫ x in (t (k - 1))..(t k), phi x := by
        refine (mul_le_mul_of_nonneg_left (ht_step k) (hphi_nn _ (ht_mem k))).trans ?_
        rw [← htk_eq, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
        exact intervalIntegral.integral_mono_on ht_prev intervalIntegrable_const (hphi_int.mono_set
          (by rw [Set.uIcc_of_le ht_prev, Set.uIcc_of_le hsu]
              exact Set.Icc_subset_Icc (ht_mem (k - 1)).1 (ht_mem k).2)) fun x hx ↦
            hphi_anti ⟨(ht_mem (k - 1)).1.trans hx.1, hx.2.trans (ht_mem k).2⟩ (ht_mem k) hx.2
      exact (mul_le_mul_of_nonneg_left hint_phi (by positivity : 0 ≤ V * (1 + η) / s)).trans_eq'
        (by ring)
    have hsum_int : ∑ k ∈ Finset.Ico 1 N, ∫ x in (t (k - 1))..(t k), phi x ≤
      ∫ x in s..u, phi x := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.add_sub_cancel_left, add_comm 1 j],
        intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hphi_int.mono_set (by
          rw [Set.uIcc_of_le (ht_mono (Nat.le_succ j)), Set.uIcc_of_le hsu]
          exact Set.Icc_subset_Icc (ht_mem j).1 (ht_mem (j + 1)).2), ht0]
      exact intervalIntegral.integral_mono_interval le_rfl (ht_mem (N - 1)).1 (ht_mem (N - 1)).2
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx ↦
          hphi_nn x ⟨hx.1.le, hx.2⟩)) hphi_int
    have hs1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hs2 := mul_le_mul_of_nonneg_left hsum_int (by positivity : 0 ≤ V * (1 + η) / s)
    linarith [show V * (1 + η) / s * ∫ x in s..u, phi x =
      V * (((1 + η) / s) * ∫ x in s..u, phi x) by ring]
  linarith [show V * (η * phi s) + V * ((1 + η) * (δ / s) * phi s + (1 + η) / s * ∫ x in s..u,
    phi x) = V * (((1 + η) * (δ / s) + η) * phi s + ((1 + η) / s) * ∫ t in s..u, phi t) by ring]

/-- Exponential large-$u$ error bound for `Nat.linearSieveWeight` on `R` with all primes `< w`. -/
theorem abs_sum_divisors_linearSieveWeight_mul_sub_prod_le (upper : Bool) {R : ℕ}
    (hR : Squarefree R) {g : ℕ → ℝ} {L w u D : ℝ} (hri : IsRosserIwaniecDensity R g L)
    (hw : 2 ≤ w) (hpw : ∀ p ∈ R.primeFactors, (p : ℝ) < w) (hu_le : w ^ u ≤ D)
    (hu0 : 20 * Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) + 10 ≤ u) :
    |∑ d ∈ R.divisors, linearSieveWeight upper R D d * g d - ∏ q ∈ R.primeFactors, (1 - g q)| ≤
      Real.exp (6 - 3 / 2 * u) * ∏ q ∈ R.primeFactors, (1 - g q) := by
  rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, hg, hgp, hprod_bd⟩
  let M := (1 + L / Real.log 2) * (Real.log w / Real.log 2); let Λ₀ := Real.log M
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    ((one_le_div hlog2).mpr (Real.log_le_log zero_lt_two hw))
  have hΛ₀_nn : 0 ≤ Λ₀ := Real.log_nonneg hM1
  have hg_nn : ∀ {a : ℕ}, a ∣ R → 0 ≤ g a := fun ha ↦ (hg.eq_prod_primeFactors hR ha).symm ▸
    Finset.prod_nonneg fun q hq ↦ (hgp q (Nat.primeFactors_mono ha hR.ne_zero hq)).1
  have hV_pos : 0 < ∏ q ∈ R.primeFactors, (1 - g q) :=
    Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  have hV_inv : ∏ q ∈ R.primeFactors, (1 - g q)⁻¹ ≤ Real.exp Λ₀ := by
    dsimp only [Λ₀]; rw [Real.exp_log (by linarith)]
    have hflt : R.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) =
        R.primeFactors := Finset.filter_eq_self.mpr fun p hp ↦
      ⟨Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le, hpw p hp⟩
    exact (hflt ▸ hprod_bd le_rfl hw).trans_eq (mul_comm _ _)
  have h1_le_expV : 1 ≤ Real.exp Λ₀ * ∏ q ∈ R.primeFactors, (1 - g q) := by
    have := hV_inv; rw [Finset.prod_inv_distrib, inv_le_iff_one_le_mul₀ hV_pos] at this; linarith
  have hsum_g : ∑ q ∈ R.primeFactors, g q ≤ Λ₀ := calc
    _ ≤ ∑ q ∈ R.primeFactors, Real.log ((1 - g q)⁻¹) := Finset.sum_le_sum fun q hq ↦ by
        rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (hgp q hq).2)]
    _ = Real.log (∏ q ∈ R.primeFactors, (1 - g q)⁻¹) :=
        (Real.log_prod fun q hq ↦ inv_ne_zero (sub_ne_zero.mpr (hgp q hq).2.ne')).symm
    _ ≤ Λ₀ := (Real.log_le_log (Finset.prod_pos fun q hq ↦
        inv_pos.mpr (sub_pos.mpr (hgp q hq).2)) hV_inv).trans_eq (Real.log_exp Λ₀)
  have hexp2_lt : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hbm := sum_divisors_betaSieveWeight_mul_sub_prod (upper := upper) hR D 2 hg
  simp_rw [← linearSieveWeight_apply] at hbm
  have hsum_nn : 0 ≤ ∑ p ∈ R.primeFactors, g p * (∏ q ∈ R.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ R.primeFactors with p < q, q).divisors.filter
        (fun a ↦ IsBetaSieveStoppedPair upper D 2 a p), g a := Finset.sum_nonneg fun p hp ↦
    mul_nonneg (mul_nonneg (hgp p hp).1 (Finset.prod_nonneg fun q hq ↦
      sub_nonneg.mpr (hgp q (Finset.mem_filter.mp hq).1).2.le)) (Finset.sum_nonneg fun a ha ↦
        hg_nn ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
          ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_of_squarefree hR).dvd)))
  rw [hbm, abs_mul, show |(if upper then (1 : ℝ) else -1)| = 1 by cases upper <;> simp, one_mul,
    abs_of_nonneg hsum_nn]
  have hsub_term : ∀ p ∈ R.primeFactors, g p * (∏ q ∈ R.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ R.primeFactors with p < q, q).divisors.filter
        (fun a ↦ IsBetaSieveStoppedPair upper D 2 a p), g a ≤
      g p * (Real.exp (-2 * (u - 3)) * Real.exp (8 * Λ₀)) := fun p hp ↦ by
    let S := (∏ q ∈ R.primeFactors with p < q, q).divisors.filter
      (fun a ↦ IsBetaSieveStoppedPair upper D 2 a p)
    have hS_dvd : ∏ q ∈ R.primeFactors with p < q, q ∣ R :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_of_squarefree hR).dvd
    have ha_le : ∀ a ∈ S,
        g a ≤ Real.exp (-2 * (u - 3)) * ((Real.exp 2) ^ a.primeFactors.card * g a) := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨ha_div, hstop⟩
      have haR : a ∣ R := (Nat.dvd_of_mem_divisors ha_div).trans hS_dvd
      have ha_pow : (a : ℝ) ≤ w ^ a.primeFactors.card := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hR.squarefree_of_dvd haR),
          Nat.cast_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun q hq ↦
          (hpw q (Nat.primeFactors_mono haR hR.ne_zero hq)).le).trans_eq (Finset.prod_const _)
      have hD_le : w ^ u ≤ w ^ ((a.primeFactors.card : ℝ) + 3) := calc
        w ^ u ≤ D := hu_le
        _ ≤ (a : ℝ) * (p : ℝ) ^ (2 + 1 : ℝ) := hstop.2.2.2
        _ ≤ w ^ a.primeFactors.card * w ^ (3 : ℝ) := mul_le_mul ha_pow (by
            rw [show (2 + 1 : ℝ) = 3 by norm_num]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hpw p hp).le (by norm_num))
            (by positivity) (by positivity)
        _ = w ^ ((a.primeFactors.card : ℝ) + 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
      have hcard : u - 3 ≤ a.primeFactors.card :=
        by linarith [(Real.rpow_le_rpow_left_iff (by linarith : 1 < w)).mp hD_le]
      have h1 : (1 : ℝ) ≤ Real.exp (-2 * (u - 3)) * (Real.exp 2) ^ a.primeFactors.card := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
      simpa [mul_assoc] using le_mul_of_one_le_left (hg_nn haR) h1
    have ha_sum : ∑ a ∈ S, g a ≤ Real.exp (-2 * (u - 3)) * Real.exp (8 * Λ₀) := calc
      ∑ a ∈ S, g a ≤ ∑ a ∈ R.divisors, Real.exp (-2 * (u - 3)) *
            ((Real.exp 2) ^ a.primeFactors.card * g a) :=
          (Finset.sum_le_sum ha_le).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦
            Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
              hS_dvd, hR.ne_zero⟩) fun a ha _ ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (by positivity) (hg_nn (Nat.dvd_of_mem_divisors ha))))
      _ = Real.exp (-2 * (u - 3)) * ∑ m ∈ Finset.range (R.primeFactors.card + 1),
            (Real.exp 2) ^ m * ∑ a ∈ R.divisors with a.primeFactors.card = m, g a := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := R.divisors)
            (t := Finset.range (R.primeFactors.card + 1)) (g := fun a ↦ a.primeFactors.card)
            fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
              (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) hR.ne_zero)))]
          exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a ha ↦
              by rw [(Finset.mem_filter.mp ha).2])
      _ ≤ Real.exp (-2 * (u - 3)) * ∑ m ∈ Finset.range (R.primeFactors.card + 1),
            (Real.exp 2 * Λ₀) ^ m / (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ by
            have hc := sum_divisors_card_primeFactors_le_pow_div_factorial hR hg
              (fun q hq ↦ (hgp q hq).1) m
            calc _ ≤ (Real.exp 2) ^ m * ((∑ q ∈ R.primeFactors, g q) ^ m / (m.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left hc (by positivity)
              _ ≤ (Real.exp 2) ^ m * (Λ₀ ^ m / (m.factorial : ℝ)) := by
                  gcongr; exact Finset.sum_nonneg fun q hq ↦ (hgp q hq).1
              _ = (Real.exp 2 * Λ₀) ^ m / (m.factorial : ℝ) := by rw [mul_pow, mul_div_assoc'])
            (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * (u - 3)) * Real.exp (8 * Λ₀) := mul_le_mul_of_nonneg_left
          ((Real.sum_le_exp_of_nonneg (mul_nonneg (Real.exp_pos _).le hΛ₀_nn) _).trans
            (Real.exp_le_exp.mpr (by nlinarith))) (Real.exp_pos _).le
    have hprod_le1 : ∏ q ∈ R.primeFactors with q < p, (1 - g q) ≤ 1 := Finset.prod_le_one₀
      (fun q hq ↦ sub_nonneg.mpr (hgp q (Finset.mem_filter.mp hq).1).2.le)
      fun q hq ↦ sub_le_self 1 (hgp q (Finset.mem_filter.mp hq).1).1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hprod_le1 (hgp p hp).1) ha_sum
      (Finset.sum_nonneg fun a ha ↦ hg_nn ((Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp ha).1).trans hS_dvd))
      (mul_nonneg (hgp p hp).1 zero_le_one)).trans_eq (by ring)
  calc _ ≤ (∑ p ∈ R.primeFactors, g p) * (Real.exp (-2 * (u - 3)) * Real.exp (8 * Λ₀)) :=
        (Finset.sum_le_sum hsub_term).trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.exp Λ₀ * (Real.exp (-2 * (u - 3)) * Real.exp (8 * Λ₀))) *
          (Real.exp Λ₀ * ∏ q ∈ R.primeFactors, (1 - g q)) :=
        (mul_le_mul_of_nonneg_right (hsum_g.trans (by linarith [Real.add_one_le_exp Λ₀]))
          (by positivity)).trans (le_mul_of_one_le_right (by positivity) h1_le_expV)
    _ = Real.exp (10 * Λ₀ - 2 * (u - 3)) * ∏ q ∈ R.primeFactors, (1 - g q) := by
        rw [← mul_assoc (Real.exp Λ₀ * _)]; congr 1; simp only [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (6 - 3 / 2 * u) * ∏ q ∈ R.primeFactors, (1 - g q) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hV_pos.le

/-! ### Auxiliary Linear Sieve Deviation and Damping Functions -/

/-- Upper deviation function $\Phi_+(s) := F(s) - 1$. -/
noncomputable def linearSievePhiPlus (s : ℝ) : ℝ := linearSieveF s - 1

/-- Definitional unfolding lemma for `Nat.linearSievePhiPlus`. -/
theorem linearSievePhiPlus_def (s : ℝ) : linearSievePhiPlus s = linearSieveF s - 1 := by
  rw [linearSievePhiPlus]

/-- Pointwise evaluation of `Nat.linearSievePhiPlus`. -/
@[simp, grind =]
theorem linearSievePhiPlus_apply (s : ℝ) : linearSievePhiPlus s = linearSieveF s - 1 := by
  rw [linearSievePhiPlus]

/-- Lower deviation function $\Phi_-(s) := 1 - f(s)$. -/
noncomputable def linearSievePhiMinus (s : ℝ) : ℝ := 1 - linearSievef s

/-- Definitional unfolding lemma for `Nat.linearSievePhiMinus`. -/
theorem linearSievePhiMinus_def (s : ℝ) : linearSievePhiMinus s = 1 - linearSievef s := by
  rw [linearSievePhiMinus]

/-- Pointwise evaluation of `Nat.linearSievePhiMinus`. -/
@[simp, grind =]
theorem linearSievePhiMinus_apply (s : ℝ) : linearSievePhiMinus s = 1 - linearSievef s := by
  rw [linearSievePhiMinus]

/-- Upper damping function $\psi_+(s)$ equal to $(3/s) e^{-3}$ for $s \le 3$ and $e^{-s}$ for
$s > 3$. -/
noncomputable def linearSievePsiPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then (3 / s) * Real.exp (-3) else Real.exp (-s)

/-- Definitional unfolding lemma for `Nat.linearSievePsiPlus`. -/
theorem linearSievePsiPlus_def (s : ℝ) :
    linearSievePsiPlus s = if s ≤ 3 then (3 / s) * Real.exp (-3) else Real.exp (-s) := by
  rw [linearSievePsiPlus]

/-- Pointwise evaluation of `Nat.linearSievePsiPlus`. -/
@[simp, grind =]
theorem linearSievePsiPlus_apply (s : ℝ) :
    linearSievePsiPlus s = if s ≤ 3 then (3 / s) * Real.exp (-3) else Real.exp (-s) := by
  rw [linearSievePsiPlus]

/-- Lower damping function $\psi_-(s)$ boosting $\psi_+(s)$ by $33/20$ on $(0, 2.4)$ and
$13/10$ on $[2.4, 2.7)$. -/
noncomputable def linearSievePsiMinus (s : ℝ) : ℝ :=
  if s < 24 / 10 then (33 / 20) * linearSievePsiPlus s
  else if s < 27 / 10 then (13 / 10) * linearSievePsiPlus s else linearSievePsiPlus s

/-- Definitional unfolding lemma for `Nat.linearSievePsiMinus`. -/
theorem linearSievePsiMinus_def (s : ℝ) :
    linearSievePsiMinus s =
      if s < 24 / 10 then (33 / 20) * linearSievePsiPlus s
      else if s < 27 / 10 then (13 / 10) * linearSievePsiPlus s else linearSievePsiPlus s := by
  rw [linearSievePsiMinus]

/-- Pointwise evaluation of `Nat.linearSievePsiMinus`. -/
@[simp, grind =]
theorem linearSievePsiMinus_apply (s : ℝ) :
    linearSievePsiMinus s =
      if s < 24 / 10 then (33 / 20) * linearSievePsiPlus s
      else if s < 27 / 10 then (13 / 10) * linearSievePsiPlus s else linearSievePsiPlus s := by
  rw [linearSievePsiMinus]

/-- Nonnegativity of `Nat.linearSievePhiPlus` on $(0, \infty)$. -/
theorem linearSievePhiPlus_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ linearSievePhiPlus s := by
  rw [linearSievePhiPlus_apply]; exact sub_nonneg.mpr (one_lt_linearSieveF hs).le

/-- Nonnegativity of `Nat.linearSievePhiMinus`. -/
theorem linearSievePhiMinus_nonneg (s : ℝ) : 0 ≤ linearSievePhiMinus s := by
  rw [linearSievePhiMinus_apply]; exact sub_nonneg.mpr (linearSievef_lt_one s).le

/-- Antitonicity of `Nat.linearSievePhiPlus` on $(0, \infty)$. -/
theorem linearSievePhiPlus_antitoneOn : AntitoneOn linearSievePhiPlus (Ioi 0) :=
  fun _ ha _ hb hab ↦ by
    simp only [linearSievePhiPlus_apply]
    exact sub_le_sub_right (strictAntiOn_linearSieveF.antitoneOn ha hb hab) 1

/-- Antitonicity of `Nat.linearSievePhiMinus`. -/
theorem linearSievePhiMinus_antitone : Antitone linearSievePhiMinus := fun _ _ hab ↦ by
  simp only [linearSievePhiMinus_apply]; exact sub_le_sub_left (monotone_linearSievef hab) 1

/-- Formula for `Nat.linearSievePsiPlus s` when $s \le 3$. -/
theorem linearSievePsiPlus_of_le_three {s : ℝ} (hs : s ≤ 3) :
    linearSievePsiPlus s = (3 / s) * Real.exp (-3) := by
  rw [linearSievePsiPlus_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Formula for `Nat.linearSievePsiPlus s` when $3 \le s$. -/
theorem linearSievePsiPlus_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    linearSievePsiPlus s = Real.exp (-s) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [linearSievePsiPlus_apply]
  · rw [linearSievePsiPlus_apply, ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]

/-- Positivity of `Nat.linearSievePsiPlus` on $(0, \infty)$. -/
theorem linearSievePsiPlus_pos {s : ℝ} (hs : 0 < s) : 0 < linearSievePsiPlus s := by
  rw [linearSievePsiPlus_apply]; split_ifs <;> positivity

/-- Nonnegativity of `Nat.linearSievePsiPlus` on $(0, \infty)$. -/
theorem linearSievePsiPlus_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ linearSievePsiPlus s :=
  (linearSievePsiPlus_pos hs).le

/-- Antitonicity of `Nat.linearSievePsiPlus` on $(0, \infty)$. -/
theorem linearSievePsiPlus_antitoneOn : AntitoneOn linearSievePsiPlus (Ioi 0) :=
  fun a ha b _ hab ↦ by
    simp only [linearSievePsiPlus_apply]; split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha hab)
        (Real.exp_pos _).le
    · linarith
    · exact (Real.exp_le_exp.mpr (by linarith : -b ≤ -3)).trans (by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha h2
        nlinarith [Real.exp_pos (-3)])
    · exact Real.exp_le_exp.mpr (by linarith)

/-- Upper bound `Nat.linearSievePsiPlus s ≤ Real.exp (-s)` for $s \ge 1$. -/
theorem linearSievePsiPlus_le_exp_neg {s : ℝ} (hs : 1 ≤ s) :
    linearSievePsiPlus s ≤ Real.exp (-s) := by
  rw [linearSievePsiPlus_apply]; split_ifs with h3
  · have hexp : 1 + (3 - s) + (3 - s) ^ 2 / 2 ≤ Real.exp (3 - s) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 3 - s) 3
    have hmul : 3 ≤ s * Real.exp (3 - s) :=
      (by nlinarith [sq_nonneg (3 - s)] : (3 : ℝ) ≤ s * (1 + (3 - s) + (3 - s) ^ 2 / 2)).trans
        (mul_le_mul_of_nonneg_left hexp (by linarith))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < s)]
    exact (mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-3)).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, show (3 - s) + (-3) = -s by ring, mul_comm])
  · exact le_rfl

private lemma linearSieveH_le_exp_neg {s : ℝ} (hs : 1 ≤ s) :
    linearSieveH s ≤
      2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) * Real.exp (-s) := by
  let k := ⌊s⌋₊ - 1; have hk1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast hs)
  have hs_lt : s < (k : ℝ) + 2 := by
    have : ((k : ℕ) : ℝ) + 1 = (⌊s⌋₊ : ℝ) := by rw [Nat.cast_sub hk1]; push_cast; ring
    linarith [Nat.lt_floor_add_one s]
  have hexp_s : Real.exp s ≤ Real.exp 2 * (Real.exp 1) ^ k :=
    (Real.exp_le_exp.mpr hs_lt.le).trans_eq
      (by rw [Real.exp_add, ← Real.exp_nat_mul, mul_one, mul_comm])
  have hfac : ((k.factorial : ℝ))⁻¹ * Real.exp s ≤ Real.exp (2 + Real.exp 1) := by
    have hpow : (Real.exp 1) ^ k / (k.factorial : ℝ) ≤ Real.exp (Real.exp 1) := by
      simpa using Real.pow_div_factorial_le_exp (Real.exp 1) (Real.exp_pos _).le k
    calc ((k.factorial : ℝ))⁻¹ * Real.exp s ≤ ((k.factorial : ℝ))⁻¹ * (Real.exp 2 *
          (Real.exp 1) ^ k) := mul_le_mul_of_nonneg_left hexp_s (by positivity)
      _ = Real.exp 2 * ((Real.exp 1) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ Real.exp 2 * Real.exp (Real.exp 1) := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (2 + Real.exp 1) := (Real.exp_add _ _).symm
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s)]
  calc linearSieveH s * Real.exp s
      ≤ 2 * Real.exp Real.eulerMascheroniConstant * (((k.factorial : ℝ))⁻¹ * Real.exp s) :=
        (mul_le_mul_of_nonneg_right ((linearSieveH_le_div_factorial hs).trans_eq
          (div_eq_mul_inv _ _)) (Real.exp_pos _).le).trans_eq (by ring)
    _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.exp (2 + Real.exp 1) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) := by
        rw [mul_assoc, ← Real.exp_add, add_assoc]

/-- Exponential decay bound for `Nat.linearSievePhiPlus` ($s \ge 1$). -/
theorem linearSievePhiPlus_le_exp_neg {s : ℝ} (hs : 1 ≤ s) :
    linearSievePhiPlus s ≤
      2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) * Real.exp (-s) := by
  have h := linearSieveH_le_exp_neg hs; rw [← linearSieveF_sub_linearSievef s] at h
  have := linearSievef_lt_one s; rw [linearSievePhiPlus_apply]; linarith

/-- Exponential decay bound for `Nat.linearSievePhiMinus` ($s \ge 1$). -/
theorem linearSievePhiMinus_le_exp_neg {s : ℝ} (hs : 1 ≤ s) :
    linearSievePhiMinus s ≤
      2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) * Real.exp (-s) := by
  have h := linearSieveH_le_exp_neg hs; rw [← linearSieveF_sub_linearSievef s] at h
  have := one_lt_linearSieveF (zero_lt_one.trans_le hs); rw [linearSievePhiMinus_apply]; linarith

/-- Positivity of `Nat.linearSievePsiMinus` on $(0, \infty)$. -/
theorem linearSievePsiMinus_pos {s : ℝ} (hs : 0 < s) : 0 < linearSievePsiMinus s := by
  rw [linearSievePsiMinus_apply]; split_ifs <;> have := linearSievePsiPlus_pos hs <;> positivity

/-- Nonnegativity of `Nat.linearSievePsiMinus` on $(0, \infty)$. -/
theorem linearSievePsiMinus_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ linearSievePsiMinus s :=
  (linearSievePsiMinus_pos hs).le

/-- Comparison `Nat.linearSievePsiPlus s ≤ Nat.linearSievePsiMinus s` for $s > 0$. -/
theorem linearSievePsiPlus_le_linearSievePsiMinus {s : ℝ} (hs : 0 < s) :
    linearSievePsiPlus s ≤ linearSievePsiMinus s := by
  rw [linearSievePsiMinus_apply]; split_ifs <;> linarith [linearSievePsiPlus_pos hs]

/-- Formula for `Nat.linearSievePsiMinus s` when $3 \le s$. -/
theorem linearSievePsiMinus_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    linearSievePsiMinus s = Real.exp (-s) := by
  rw [linearSievePsiMinus_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_right_iff.mpr (fun h ↦ by linarith), linearSievePsiPlus_of_three_le hs]

/-- Upper bound `Nat.linearSievePsiMinus s ≤ 2 * Real.exp (-s)` for $s \ge 1$. -/
theorem linearSievePsiMinus_le_two_mul_exp_neg {s : ℝ} (hs : 1 ≤ s) :
    linearSievePsiMinus s ≤ 2 * Real.exp (-s) := by
  have hp := linearSievePsiPlus_le_exp_neg hs
  have hpos := (linearSievePsiPlus_pos (zero_lt_one.trans_le hs)).le
  rw [linearSievePsiMinus_apply]; split_ifs <;> linarith

/-- Antitonicity of `Nat.linearSievePsiMinus` on $(0, \infty)$. -/
theorem linearSievePsiMinus_antitoneOn : AntitoneOn linearSievePsiMinus (Ioi 0) :=
  fun _ ha _ hb hab ↦ by
    have hp := linearSievePsiPlus_antitoneOn ha hb hab
    have hbp := linearSievePsiPlus_pos hb
    simp only [linearSievePsiMinus_apply]; split_ifs <;> linarith

/-! ### Integral Contraction Bounds -/

/-- Buchstab integral identity bound for $\Phi_-$: $\int_s^u \Phi_-(t - 1)\,dt \le s \Phi_+(s)$. -/
theorem integral_linearSievePhiMinus_sub_one_le {s u : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, linearSievePhiMinus (t - 1) ≤ s * linearSievePhiPlus s := by
  have hf : IntervalIntegrable (fun t ↦ linearSievef (t - 1)) volume s u :=
    (continuous_linearSievef.comp (continuous_id.sub continuous_const)).intervalIntegrable s u
  simp_rw [linearSievePhiMinus_apply]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, ← mul_linearSieveF_sub_mul_linearSieveF hs hsu]
  have := mul_nonneg (by linarith : 0 ≤ u) (sub_nonneg.mpr (one_lt_linearSieveF (by linarith)).le)
  rw [linearSievePhiPlus_apply]; linarith

/-- Buchstab integral identity bound for $\Phi_+$: $\int_s^u \Phi_+(t - 1)\,dt \le s \Phi_-(s)$. -/
theorem integral_linearSievePhiPlus_sub_one_le {s u : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, linearSievePhiPlus (t - 1) ≤ s * linearSievePhiMinus s := by
  have hF : IntervalIntegrable (fun t ↦ linearSieveF (t - 1)) volume s u :=
    (continuousOn_linearSieveF.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ by rw [Set.uIcc_of_le hsu] at ht; change 0 < t - 1; linarith [ht.1]
      ).intervalIntegrable
  simp_rw [linearSievePhiPlus_apply]
  rw [intervalIntegral.integral_sub hF intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, ← mul_linearSievef_sub_mul_linearSievef hs hsu]
  have := mul_nonneg (by linarith : 0 ≤ u) (sub_nonneg.mpr (linearSievef_lt_one u).le)
  rw [linearSievePhiMinus_apply]; linarith

private lemma integral_exp_neg_sub_one_le (s u : ℝ) :
    ∫ t in s..u, Real.exp (-(t - 1)) ≤ Real.exp 1 * Real.exp (-s) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ Real.exp (-x)) 1,
    intervalIntegral.integral_comp_neg (fun x ↦ Real.exp x), integral_exp,
    show Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) by rw [← Real.exp_add]; congr 1; ring]
  linarith [(Real.exp_pos (-(u - 1))).le]

private lemma integral_psiPlus_sub_one_le_tail {s u : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u)
    (hs4 : s ≤ 4) :
    ∫ t in s..u, linearSievePsiPlus (t - 1) ≤ Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1) := by
  have hcase4 : ∀ a b : ℝ, 4 ≤ a → a ≤ b →
      ∫ t in a..b, linearSievePsiPlus (t - 1) = Real.exp (-(a - 1)) - Real.exp (-(b - 1)) :=
    fun a b ha hab ↦ by
      rw [intervalIntegral.integral_congr (g := fun t ↦ Real.exp (-(t - 1))) (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; rw [linearSievePsiPlus_apply]; split_ifs with h3
        · norm_num [show t = 4 by linarith [ht.1]]
        · rfl), intervalIntegral.integral_comp_sub_right (fun x ↦ Real.exp (-x)) 1,
        intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  have hint_pos : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ 4 →
      ∫ t in a..b, linearSievePsiPlus (t - 1) = 3 * Real.exp (-3) * Real.log ((b - 1) / (a - 1)) :=
    fun a b ha hab hb ↦ by
      rw [intervalIntegral.integral_congr (g := fun t ↦ (3 * Real.exp (-3)) * (t - 1)⁻¹)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hab] at ht; rw [linearSievePsiPlus_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht.2]) h]; ring),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (·⁻¹) 1,
        integral_inv (by rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1])]
  by_cases hu4 : u ≤ 4
  · rw [hint_pos s u hs hsu hu4]
    have hlg := Real.log_le_log (_root_.div_pos (by linarith) (by linarith))
      (div_le_div_of_nonneg_right (by linarith : u - 1 ≤ 3) (by linarith : 0 ≤ s - 1))
    have he := (Real.exp_pos (-3)).le; nlinarith
  push Not at hu4
  have hi1 : IntervalIntegrable (fun t ↦ linearSievePsiPlus (t - 1)) volume s 4 :=
    ((continuousOn_const (c := 3 * Real.exp (-3))).mul ((continuousOn_id.sub continuousOn_const
      ).inv₀ fun t ht ↦ by rw [Set.uIcc_of_le hs4] at ht; change t - 1 ≠ 0; linarith [ht.1]
      )).intervalIntegrable.congr fun t ht ↦ by
        rw [Set.uIoc_of_le hs4] at ht; rw [linearSievePsiPlus_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht.2]) h]; dsimp; ring
  have hi2 : IntervalIntegrable (fun t ↦ linearSievePsiPlus (t - 1)) volume 4 u :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).intervalIntegrable
      4 u).congr fun t ht ↦ by
        rw [Set.uIoc_of_le hu4.le] at ht; rw [linearSievePsiPlus_apply]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith [ht.1]))).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    hint_pos s 4 hs hs4 le_rfl, hcase4 4 u le_rfl hu4.le]
  have := (Real.exp_pos (-(u - 1))).le; norm_num at *; linarith

private lemma integral_psiPlus_sub_one_le_of_three_le {s u : ℝ} (hs : 3 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, linearSievePsiPlus (t - 1) ≤ (3 / 4) * s * Real.exp (-s) := by
  by_cases hs4 : 4 ≤ s
  · rw [intervalIntegral.integral_congr (g := fun t ↦ Real.exp (-(t - 1))) (fun t ht ↦ by
      rw [Set.uIcc_of_le hsu] at ht; rw [linearSievePsiPlus_apply]; split_ifs with h3
      · norm_num [show t = 4 by linarith [ht.1]]
      · rfl)]
    exact (integral_exp_neg_sub_one_le s u).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)
  push Not at hs4
  have hlog32 : Real.log (3 / 2 : ℝ) ≤ 0.41 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.41) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    simpa [Real.log_exp] using
      Real.log_le_log (by norm_num) (by linarith : (3 / 2 : ℝ) ≤ Real.exp 0.41)
  let h : ℝ → ℝ := fun x ↦ (Real.exp (x - 3) / x) * (3 * Real.log (3 / (x - 1)) + 1)
  have h_diff : ∀ x ∈ Set.Icc (3 : ℝ) 4, HasDerivAt h (Real.exp (x - 3) / (x ^ 2 * (x - 1)) *
      ((x - 1) ^ 2 * (3 * Real.log (3 / (x - 1)) + 1) - 3 * x)) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
    have h1 := ((hasDerivAt_id' x).sub_const 3).exp.div (hasDerivAt_id' x) hx0
    have h2 := ((((hasDerivAt_const x 3).div ((hasDerivAt_id' x).sub_const 1) hx1).log
      (_root_.div_pos (by norm_num) (by linarith [hx.1])).ne').const_mul 3).add_const 1
    exact (h1.mul h2).congr_deriv (by simp only [Pi.div_apply]; field_simp [hx0, hx1]; ring)
  have h_anti : AntitoneOn h (Set.Icc 3 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4)
      (fun x hx ↦ (h_diff x hx).continuousAt.continuousWithinAt) (by rw [interior_Icc]; exact
        fun x hx ↦ (h_diff x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro x hx; rw [(h_diff x ⟨hx.1.le, hx.2.le⟩).deriv]
    have hx1_pos : 0 < x - 1 := by linarith [hx.1]
    have hlog_bd : Real.log (3 / (x - 1)) ≤ 2 / (x - 1) - 0.59 := by
      rw [show (3 : ℝ) / (x - 1) = (3 / 2) * (2 / (x - 1)) by ring,
        Real.log_mul (by norm_num) (_root_.div_pos two_pos hx1_pos).ne']
      linarith [Real.log_le_sub_one_of_pos (_root_.div_pos two_pos hx1_pos)]
    have h1 := mul_le_mul_of_nonneg_left (by linarith :
      3 * Real.log (3 / (x - 1)) + 1 ≤ 3 * (2 / (x - 1) - 0.59) + 1) (sq_nonneg (x - 1))
    have h2 : (x - 1) ^ 2 * (3 * (2 / (x - 1) - 0.59) + 1) =
        6 * (x - 1) - 0.77 * (x - 1) ^ 2 := by field_simp [hx1_pos.ne']; ring
    have h3 : 7700 * (6 * (x - 1) - 0.77 * (x - 1) ^ 2 - 3 * x) =
        -((77 * (x - 1) - 150) ^ 2 + 600) := by ring
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le
      (mul_nonneg (sq_nonneg _) hx1_pos.le)) (by nlinarith [sq_nonneg (77 * (x - 1) - 150)])
  have hh3 : h 3 ≤ 3 / 4 := by
    rw [show h 3 = (3 * Real.log (3 / 2) + 1) / 3 by dsimp only [h]; norm_num; ring]; linarith
  calc ∫ t in s..u, linearSievePsiPlus (t - 1)
      ≤ Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1) :=
        integral_psiPlus_sub_one_le_tail (by linarith) hsu hs4.le
    _ = (s * Real.exp (-s)) * h s := by
        symm; dsimp only [h]; have hs0 : s ≠ 0 := by linarith
        rw [← mul_assoc, show s * Real.exp (-s) * (Real.exp (s - 3) / s) = Real.exp (-3) by
          rw [mul_right_comm, mul_div_cancel₀ _ hs0, ← Real.exp_add]; congr 1; ring]
    _ ≤ (s * Real.exp (-s)) * (3 / 4) :=
        mul_le_mul_of_nonneg_left ((h_anti ⟨le_rfl, by norm_num⟩ ⟨hs, hs4.le⟩ hs).trans hh3)
          (by positivity)
    _ = (3 / 4) * s * Real.exp (-s) := by ring

private lemma rpow_one_sixth_le_of_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ 6) :
    x ^ (1 / 6 : ℝ) ≤ c := by
  calc x ^ (1 / 6 : ℝ) ≤ (c ^ 6) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

private lemma rpow_div_sub_one_antitoneOn :
    AntitoneOn (fun t : ℝ ↦ (t / (t - 1)) ^ (1 / 6 : ℝ)) (Ioi 1) := fun a ha b hb hab ↦ by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha; have hb1 : 0 < b - 1 := sub_pos.mpr hb
  refine Real.rpow_le_rpow (div_nonneg (by linarith [hb.out]) hb1.le) ?_ (by norm_num)
  rw [div_le_div_iff₀ hb1 ha1]; nlinarith

private lemma log_le_of_sum_le_exp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x ≤ ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ)) : Real.log x ≤ y := by
  simpa [Real.log_exp] using Real.log_le_log hx (h.trans (Real.sum_le_exp_of_nonneg hy n))

private lemma mul_exp_neg3_le {a b : ℝ} (h : a ≤ b) :
    a * Real.exp (-3) ≤ b * Real.exp (-3) :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

private lemma intervalIntegrable_psi_sub_one {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) :
    IntervalIntegrable (fun t ↦ f (t - 1)) volume s u :=
  AntitoneOn.intervalIntegrable fun a ha b hb _ ↦ by
    rw [Set.uIcc_of_le hsu] at ha hb
    exact hf (by change 0 < a - 1; linarith [ha.1]) (by change 0 < b - 1; linarith [hb.1])
      (by linarith)

private lemma intervalIntegrable_rpow_mul_psi_sub_one {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ioi 0)) (hf_pos : ∀ {t}, 0 < t → 0 < f t)
    {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) :
    IntervalIntegrable (fun t ↦ (t / (t - 1)) ^ (1 / 6 : ℝ) * f (t - 1)) volume s u :=
  AntitoneOn.intervalIntegrable fun a ha b hb hab ↦ by
    rw [Set.uIcc_of_le hsu] at ha hb
    exact mul_le_mul (rpow_div_sub_one_antitoneOn (by change 1 < a; linarith [ha.1])
        (by change 1 < b; linarith [hb.1]) hab)
      (hf (by change 0 < a - 1; linarith [ha.1]) (by change 0 < b - 1; linarith [hb.1])
        (by linarith))
      (hf_pos (by linarith [hb.1])).le
      (Real.rpow_nonneg (div_nonneg (by linarith [ha.1]) (by linarith [ha.1])) _)

private lemma psiPlus_contract_step {s u c k : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u) (hs3 : s < 3)
    (hc0 : 0 ≤ c)
    (hb : ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
      c * ∫ t in s..u, linearSievePsiPlus (t - 1))
    (hlog : Real.log (3 / (s - 1)) ≤ k) (hpm : s * linearSievePsiMinus s =
      (if s < 24 / 10 then 99 / 20 else if s < 27 / 10 then 39 / 10 else 3) * Real.exp (-3))
    (hnum : c * (3 * k + 1) ≤
      (99 / 100) * (if s < 24 / 10 then 99 / 20 else if s < 27 / 10 then 39 / 10 else 3)) :
    ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
      (99 / 100) * s * linearSievePsiMinus s := by
  have htail := integral_psiPlus_sub_one_le_tail hs hsu (by linarith)
  have h2 := mul_exp_neg3_le (by nlinarith : c * (3 * Real.log (3 / (s - 1)) + 1) ≤
    (99 / 100) * (if s < 24 / 10 then 99 / 20 else if s < 27 / 10 then 39 / 10 else 3))
  have h1 : c * ∫ t in s..u, linearSievePsiPlus (t - 1) ≤
      c * (Real.exp (-3) * (3 * Real.log (3 / (s - 1)) + 1)) :=
    mul_le_mul_of_nonneg_left htail hc0
  rw [mul_assoc, hpm]; linarith

/-- Contraction integral bound for $\psi_+(t - 1)$ weighted by $(t / (t - 1))^{1/6}$ ($s \ge 2$). -/
theorem integral_rpow_mul_linearSievePsiPlus_sub_one_le {s u : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
      (99 / 100) * s * linearSievePsiMinus s := by
  have h1_int := intervalIntegrable_psi_sub_one linearSievePsiPlus_antitoneOn (by linarith) hsu
  have hr_int := intervalIntegrable_rpow_mul_psi_sub_one
    linearSievePsiPlus_antitoneOn linearSievePsiPlus_pos (by linarith) hsu
  have hbound : ∀ {a c : ℝ}, 1 < a → a ≤ s → (a / (a - 1)) ^ (1 / 6 : ℝ) ≤ c →
      ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
        c * ∫ t in s..u, linearSievePsiPlus (t - 1) := fun {a c} ha has hac ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hsu hr_int (h1_int.const_mul c) fun t ht ↦
      mul_le_mul_of_nonneg_right ((rpow_div_sub_one_antitoneOn ha (by change 1 < t; linarith [ht.1])
        (has.trans ht.1)).trans hac) (linearSievePsiPlus_pos (by linarith [ht.1])).le
  by_cases hs3 : 3 ≤ s
  · rw [linearSievePsiMinus_of_three_le hs3]
    have hb := hbound (a := 3) (c := 107 / 100) (by norm_num) hs3
      (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num))
    have hi := mul_le_mul_of_nonneg_left (integral_psiPlus_sub_one_le_of_three_le hs3 hsu)
      (by norm_num : (0 : ℝ) ≤ 107 / 100)
    have : 0 ≤ s * Real.exp (-s) := by positivity
    nlinarith
  push Not at hs3
  have hps : linearSievePsiPlus s = (3 / s) * Real.exp (-3) := linearSievePsiPlus_of_le_three hs3.le
  have hs0 : s ≠ 0 := by linarith
  have hlog_bnd : ∀ (n : ℕ) (a y : ℝ), 0 < a → a ≤ s - 1 → 0 ≤ y →
      3 / a ≤ ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ) →
      Real.log (3 / (s - 1)) ≤ y := fun n a y ha0 has hy hsum ↦
    (Real.log_le_log (_root_.div_pos (by norm_num) (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) ha0 has)).trans
      (log_le_of_sum_le_exp (_root_.div_pos (by norm_num) ha0) hy n hsum)
  by_cases h24 : s < 24 / 10
  · have hpm : s * linearSievePsiMinus s = (99 / 20) * Real.exp (-3) := by
      rw [linearSievePsiMinus_apply, ite_eq_left_iff.mpr fun h ↦ absurd h24 h, hps]
      field_simp [hs0]; ring
    refine psiPlus_contract_step hs hsu hs3 (by norm_num)
      (hbound (a := 2) (c := 113 / 100) (by norm_num) hs
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num)))
      (hlog_bnd 6 1 (111 / 100) (by norm_num) (by linarith) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num))
      (by simpa [h24] using hpm) (by simp [h24]; norm_num)
  by_cases h27 : s < 27 / 10
  · have hpm : s * linearSievePsiMinus s = (39 / 10) * Real.exp (-3) := by
      rw [linearSievePsiMinus_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h24,
        ite_eq_left_iff.mpr fun h ↦ absurd h27 h, hps]; field_simp [hs0]; ring
    refine psiPlus_contract_step hs hsu hs3 (by norm_num)
      (hbound (a := 24 / 10) (c := 11 / 10) (by norm_num) (not_lt.mp h24)
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num)))
      (hlog_bnd 5 (14 / 10) (77 / 100) (by norm_num) (by linarith) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num))
      (by simpa [h24, h27] using hpm) (by simp [h24, h27]; norm_num)
  · have hpm : s * linearSievePsiMinus s = 3 * Real.exp (-3) := by
      rw [linearSievePsiMinus_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h24,
        ite_eq_right_iff.mpr fun h ↦ absurd h h27, hps]; field_simp [hs0]
    refine psiPlus_contract_step hs hsu hs3 (by norm_num)
      (hbound (a := 27 / 10) (c := 109 / 100) (by norm_num) (not_lt.mp h27)
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num)))
      (hlog_bnd 5 (17 / 10) (571 / 1000) (by norm_num) (by linarith) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num))
      (by simpa [h24, h27] using hpm) (by simp [h24, h27]; norm_num)

private lemma integral_psiMinus_sub_one_le_of_three_le {s u : ℝ} (hs : 3 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, linearSievePsiMinus (t - 1) ≤ (37 / 40) * s * Real.exp (-s) := by
  have h1_int := intervalIntegrable_psi_sub_one linearSievePsiPlus_antitoneOn (by linarith) hsu
  have h2_int := intervalIntegrable_psi_sub_one linearSievePsiMinus_antitoneOn (by linarith) hsu
  have hbase := integral_psiPlus_sub_one_le_of_three_le hs hsu
  have hsub : ∀ {f : ℝ → ℝ} (hf : IntervalIntegrable f volume s u) {a b : ℝ},
      s ≤ a → a ≤ b → b ≤ u → IntervalIntegrable f volume a b := fun {f} hf {a b} hsa hab hbu ↦
    hf.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hsu]
      exact Set.Icc_subset_Icc hsa hbu)
  have hdiff : ∀ {a b c : ℝ}, s ≤ a → a ≤ b → b ≤ u →
      (∀ t ∈ Set.Icc a b, linearSievePsiMinus (t - 1) ≤ linearSievePsiPlus (t - 1) + c) →
      ∫ t in a..b, linearSievePsiMinus (t - 1) ≤
        (∫ t in a..b, linearSievePsiPlus (t - 1)) + (b - a) * c := fun {a b c} hsa hab hbu hpt ↦ by
    have hi2 := hsub h2_int hsa hab hbu
    have hi1 := hsub h1_int hsa hab hbu
    have h := intervalIntegral.integral_mono_on hab hi2 (hi1.add intervalIntegrable_const) hpt
    rwa [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h
  let m₁ := min u (max s (34 / 10 : ℝ)); let m₂ := min u (max s (37 / 10 : ℝ))
  have hsm₁ : s ≤ m₁ := le_min hsu (le_max_left _ _)
  have hm₁m₂ : m₁ ≤ m₂ := min_le_min_left u (max_le_max_left s (by norm_num))
  have hm₂u : m₂ ≤ u := min_le_left _ _
  have hseg1 : ∫ t in s..m₁, linearSievePsiMinus (t - 1) ≤
      (∫ t in s..m₁, linearSievePsiPlus (t - 1)) + (m₁ - s) * ((39 / 40) * Real.exp (-3)) := by
    by_cases h1 : s = m₁
    · simp [h1]
    · have hm₁_lt : m₁ ≤ 34 / 10 := by
        rcases le_or_gt s (34 / 10) with hs34 | hs34
        · exact (min_le_right _ _).trans (max_le hs34 le_rfl)
        · exfalso; apply h1; symm
          exact le_antisymm ((min_le_right _ _).trans (max_le le_rfl hs34.le)) hsm₁
      refine hdiff le_rfl hsm₁ (hm₁m₂.trans hm₂u) fun t ht ↦ ?_
      have hp_le : linearSievePsiPlus (t - 1) ≤ (3 / 2) * Real.exp (-3) := by
        rw [linearSievePsiPlus_of_le_three (by linarith [ht.2])]
        exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith [ht.1])]; linarith [ht.1])
          (Real.exp_pos _).le
      have hp_nn := (linearSievePsiPlus_pos (by linarith [ht.1] : 0 < t - 1)).le
      rw [linearSievePsiMinus_apply]; split_ifs <;> linarith [Real.exp_pos (-3)]
  have hseg2 : ∫ t in m₁..m₂, linearSievePsiMinus (t - 1) ≤
      (∫ t in m₁..m₂, linearSievePsiPlus (t - 1)) + (m₂ - m₁) * ((3 / 8) * Real.exp (-3)) := by
    by_cases h2 : m₁ = m₂
    · simp [h2]
    · have hm₁_ge : 34 / 10 ≤ m₁ := by
        by_contra! h
        have hmu : u ≤ max s (34 / 10) := by
          by_contra! hu
          have hm1_eq : m₁ = max s (34 / 10) := min_eq_right hu.le
          linarith [le_max_right s (34 / 10 : ℝ)]
        have hm1_eq : m₁ = u := min_eq_left hmu
        exact h2 (le_antisymm hm₁m₂ (hm₂u.trans hm1_eq.symm.le))
      have hm₂_le : m₂ ≤ 37 / 10 := by
        by_contra! h
        have hs37 : 37 / 10 < s := by
          by_contra! hs_le
          have hm2_le' : m₂ ≤ 37 / 10 := (min_le_right _ _).trans (max_le hs_le le_rfl)
          linarith
        have hm1_s : m₁ = s :=
          le_antisymm ((min_le_right _ _).trans (max_le le_rfl (by linarith))) hsm₁
        have hm2_s : m₂ = s :=
          le_antisymm ((min_le_right _ _).trans (max_le le_rfl hs37.le)) (hsm₁.trans hm₁m₂)
        exact h2 (hm1_s.trans hm2_s.symm)
      refine hdiff hsm₁ hm₁m₂ hm₂u fun t ht ↦ ?_
      have hp_le : linearSievePsiPlus (t - 1) ≤ (5 / 4) * Real.exp (-3) := by
        rw [linearSievePsiPlus_of_le_three (by linarith [ht.2])]
        exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith [ht.1])]; linarith [ht.1])
          (Real.exp_pos _).le
      rw [linearSievePsiMinus_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
      split_ifs <;> linarith [Real.exp_pos (-3)]
  have hseg3 : ∫ t in m₂..u, linearSievePsiMinus (t - 1) ≤
      (∫ t in m₂..u, linearSievePsiPlus (t - 1)) + (u - m₂) * 0 := by
    by_cases h3 : m₂ = u
    · simp [h3]
    · have hm₂_ge : 37 / 10 ≤ m₂ := by
        by_contra! h
        have hmu : u ≤ max s (37 / 10) := by
          by_contra! hu
          have hm2_eq : m₂ = max s (37 / 10) := min_eq_right hu.le
          linarith [le_max_right s (37 / 10 : ℝ)]
        exact h3 (min_eq_left hmu)
      refine hdiff (hsm₁.trans hm₁m₂) hm₂u le_rfl fun t ht ↦ ?_
      rw [linearSievePsiMinus_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1],
        ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1], add_zero]
  have hexc : (m₁ - s) * ((39 / 40) * Real.exp (-3)) +
      (m₂ - m₁) * ((3 / 8) * Real.exp (-3)) ≤ (7 / 40) * s * Real.exp (-s) := by
    have he3 : Real.exp (-3) = Real.exp (s - 3) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hes : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    rw [he3]
    suffices h : ((m₁ - s) * (39 / 40) + (m₂ - m₁) * (3 / 8)) * Real.exp (s - 3) ≤ (7 / 40) * s by
      rw [show (m₁ - s) * ((39 / 40) * (Real.exp (s - 3) * Real.exp (-s))) +
          (m₂ - m₁) * ((3 / 8) * (Real.exp (s - 3) * Real.exp (-s))) =
          (((m₁ - s) * (39 / 40) + (m₂ - m₁) * (3 / 8)) * Real.exp (s - 3)) * Real.exp (-s) by
        ring]
      exact mul_le_mul_of_nonneg_right h hes
    by_cases hs37 : 37 / 10 ≤ s
    · have hm1s : m₁ = s :=
        le_antisymm ((min_le_right _ _).trans (max_le le_rfl (by linarith))) hsm₁
      have hm2s : m₂ = s :=
        le_antisymm ((min_le_right _ _).trans (max_le le_rfl (by linarith))) (hsm₁.trans hm₁m₂)
      rw [hm1s, hm2s]; norm_num; positivity
    push Not at hs37
    by_cases hs34 : 34 / 10 ≤ s
    · have hm1s : m₁ = s :=
        le_antisymm ((min_le_right _ _).trans (max_le le_rfl (by linarith))) hsm₁
      have hm2_le : m₂ ≤ 37 / 10 := (min_le_right _ _).trans (max_le hs37.le (by norm_num))
      have hb :=
        Real.exp_bound' (by linarith : (0 : ℝ) ≤ s - 3) (by linarith) (n := 5) (by norm_num)
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
        Nat.factorial_zero] at hb
      have hp : ∀ k : ℕ, (s - 3) ^ k ≤ (7 / 10) ^ k :=
        fun k ↦ pow_le_pow_left₀ (by linarith) (by linarith) k
      have hexp07 : Real.exp (s - 3) ≤ 21 / 10 := by linarith [hp 1, hp 2, hp 3, hp 4, hp 5]
      rw [hm1s, sub_self, zero_mul, zero_add]; nlinarith [(Real.exp_pos (s - 3)).le]
    push Not at hs34
    have hm1_le : m₁ ≤ 34 / 10 := (min_le_right _ _).trans (max_le hs34.le (by norm_num))
    have hm12_len : m₂ - m₁ ≤ 3 / 10 := by
      have hm1_eq : m₁ = min u (34 / 10) := by
        dsimp only [m₁]; rw [max_eq_right hs34.le]
      have hm2_eq : m₂ = min u (37 / 10) := by
        dsimp only [m₂]; rw [max_eq_right hs37.le]
      rw [hm1_eq, hm2_eq]
      rcases le_total u (34 / 10) with hu34 | hu34
      · rw [min_eq_left hu34, min_eq_left (hu34.trans (by norm_num))]; norm_num
      · rw [min_eq_right hu34]; linarith [min_le_right u (37 / 10 : ℝ)]
    have h1 : (m₁ - s) * (39 / 40) + (m₂ - m₁) * (3 / 8) ≤
        (34 / 10 - s) * (39 / 40) + (3 / 10) * (3 / 8) := by linarith
    have hb := Real.exp_bound' (by linarith : (0 : ℝ) ≤ s - 3) (by linarith) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
      Nat.factorial_zero] at hb
    have hx0 : 0 ≤ s - 3 := by linarith
    have hx4 : s - 3 ≤ 4 / 10 := by linarith
    have h2' : (s - 3) ^ 2 ≤ (4 / 10) * (s - 3) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hx4 hx0
    have h3' : (s - 3) ^ 3 ≤ (4 / 10) ^ 2 * (s - 3) := by nlinarith
    have h4' : (s - 3) ^ 4 ≤ (4 / 10) ^ 3 * (s - 3) := by nlinarith
    have hexp04 : Real.exp (s - 3) ≤ 1 + (7 / 5) * (s - 3) := by linarith
    have h2 : ((34 / 10 - s) * (39 / 40) + (3 / 10) * (3 / 8)) * (1 + (7 / 5) * (s - 3)) ≤
        (7 / 40) * s := by
      have hsq : 0 ≤ (s - 3) ^ 2 := sq_nonneg _
      linarith [show (7 / 40) * s - ((34 / 10 - s) * (39 / 40) + (3 / 10) * (3 / 8)) *
        (1 + (7 / 5) * (s - 3)) = 9 / 400 + (893 / 2000) * (s - 3) + (273 / 200) * (s - 3) ^ 2 by
        ring]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_left hexp04 (by linarith)).trans h2)
  have hsp2a := intervalIntegral.integral_add_adjacent_intervals
    (hsub h2_int le_rfl hsm₁ (hm₁m₂.trans hm₂u)) (hsub h2_int hsm₁ hm₁m₂ hm₂u)
  have hsp2b := intervalIntegral.integral_add_adjacent_intervals
    (hsub h2_int le_rfl (hsm₁.trans hm₁m₂) hm₂u) (hsub h2_int (hsm₁.trans hm₁m₂) hm₂u le_rfl)
  have hsp1a := intervalIntegral.integral_add_adjacent_intervals
    (hsub h1_int le_rfl hsm₁ (hm₁m₂.trans hm₂u)) (hsub h1_int hsm₁ hm₁m₂ hm₂u)
  have hsp1b := intervalIntegral.integral_add_adjacent_intervals
    (hsub h1_int le_rfl (hsm₁.trans hm₁m₂) hm₂u) (hsub h1_int (hsm₁.trans hm₁m₂) hm₂u le_rfl)
  linarith [hseg1, hseg2, hseg3, hsp2a, hsp2b, hsp1a, hsp1b, hbase, hexc]

/-- Contraction integral bound for $\psi_-(t - 1)$ weighted by $(t / (t - 1))^{1/6}$ ($s \ge 3$). -/
theorem integral_rpow_mul_linearSievePsiMinus_sub_one_le {s u : ℝ} (hs : 3 ≤ s) (hsu : s ≤ u) :
    ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (t - 1) ≤
      (99 / 100) * s * linearSievePsiPlus s := by
  rw [linearSievePsiPlus_of_three_le hs]
  have h2_int := intervalIntegrable_psi_sub_one linearSievePsiMinus_antitoneOn (by linarith) hsu
  have hr_int := intervalIntegrable_rpow_mul_psi_sub_one
    linearSievePsiMinus_antitoneOn linearSievePsiMinus_pos (by linarith) hsu
  have hstep1 : ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (t - 1) ≤
      (107 / 100) * ∫ t in s..u, linearSievePsiMinus (t - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hsu hr_int (h2_int.const_mul _) fun t ht ↦
      mul_le_mul_of_nonneg_right ((rpow_div_sub_one_antitoneOn (by norm_num : (1 : ℝ) < 3)
        (by change 1 < t; linarith [ht.1]) (hs.trans ht.1)).trans
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num)))
        (linearSievePsiMinus_pos (by linarith [ht.1])).le
  have hstep2 := integral_psiMinus_sub_one_le_of_three_le hs hsu
  have : 0 ≤ s * Real.exp (-s) := by positivity
  nlinarith

/-! ### Small-$D$, Large-$D$ Parameter, and $Q_w$-Tail Bounds -/

private lemma sum_divisors_eq_prod_one_add_of_squarefree {Q : ℕ} (hQ : Squarefree Q)
    {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors Q g) :
    ∑ d ∈ Q.divisors, g d = ∏ q ∈ Q.primeFactors, (1 + g q) := by
  have h1 : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → IsMultiplicativeOnDivisors (∏ q ∈ S, q) g →
      ∑ d ∈ (∏ q ∈ S, q).divisors, g d = ∏ q ∈ S, (1 + g q) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro _ hm; simp [hm.1]
    | @insert p S hpS ih =>
      intro hpr hm; rw [Finset.prod_insert hpS] at hm ⊢
      have hp := hpr p (Finset.mem_insert_self _ _)
      have hS0 : ∏ q ∈ S, q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hpr q (Finset.mem_insert_of_mem hq)).ne_zero
      have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hpr q (Finset.mem_insert_of_mem hq))).mpr fun e ↦ hpS (e ▸ hq)
      have hndvd : ¬ p ∣ ∏ q ∈ S, q := hp.coprime_iff_not_dvd.mp hcop
      have hdiv : (p * ∏ q ∈ S, q).divisors =
          (∏ q ∈ S, q).divisors ∪ (∏ q ∈ S, q).divisors.image (p * ·) := by
        ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ h.elim
          (fun ⟨ha, _⟩ ↦ ⟨ha.trans (dvd_mul_left _ p), mul_ne_zero hp.ne_zero hS0⟩)
          fun ⟨a, ⟨ha, _⟩, e⟩ ↦ ⟨e ▸ mul_dvd_mul_left p ha, mul_ne_zero hp.ne_zero hS0⟩⟩
        rcases em (p ∣ d) with ⟨a, rfl⟩ | hpd
        · exact Or.inr ⟨a, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hS0⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hS0⟩
      rw [hdiv, Finset.sum_union (Finset.disjoint_left.mpr fun _ hd him ↦ by
        rcases Finset.mem_image.mp him with ⟨_, _, e⟩
        exact hndvd ((e ▸ dvd_mul_right p _).trans (Nat.dvd_of_mem_divisors hd))),
        Finset.sum_image fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h,
        ← Finset.sum_add_distrib]
      have hmul : ∀ a ∈ (∏ q ∈ S, q).divisors, g a + g (p * a) = (1 + g p) * g a := fun a ha ↦ by
        have haS := Nat.dvd_of_mem_divisors ha
        rw [hm.2 (dvd_mul_right p _) (haS.trans (dvd_mul_left _ p))
          (hcop.coprime_dvd_right haS)]; ring
      rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, ih (fun q hq ↦
        hpr q (Finset.mem_insert_of_mem hq)) (hm.mono_dvd (dvd_mul_left _ _)),
        Finset.prod_insert hpS]
  have hQeq := Nat.prod_primeFactors_of_squarefree hQ
  have h := h1 Q.primeFactors (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) (by rwa [hQeq])
  rwa [hQeq] at h

/-- Trivial small-$D$ absolute bound for linear sieve weights weighted by a Rosser–Iwaniec
density. -/
theorem abs_sum_divisors_linearSieveWeight_mul_le_of_le_log (upper : Bool) {Q : ℕ}
    (hQ : Squarefree Q) {g : ℕ → ℝ} {L z s D : ℝ} (hri : IsRosserIwaniecDensity Q g L)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z) (hs : 1 ≤ s) (hD : z ^ s ≤ D) :
    |∑ d ∈ Q.divisors, linearSieveWeight upper Q D d * g d| ≤
      ((Real.log D / Real.log 2) * (1 + L / Real.log 2)) ^ 2 *
        ∏ q ∈ Q.primeFactors, (1 - g q) := by
  rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, hg, hgp, hbd⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hV_pos : 0 < ∏ q ∈ Q.primeFactors, (1 - g q) :=
    Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  have hsum_g_le : ∑ d ∈ Q.divisors, g d ≤ ∏ q ∈ Q.primeFactors, (1 - g q)⁻¹ := by
    rw [sum_divisors_eq_prod_one_add_of_squarefree hQ hg]
    refine Finset.prod_le_prod₀ (fun q hq ↦ by linarith [(hgp q hq).1]) fun q hq ↦ ?_
    rw [← one_div, le_div_iff₀ (sub_pos.mpr (hgp q hq).2)]; nlinarith [(hgp q hq).1, (hgp q hq).2]
  have hV_inv : ∏ q ∈ Q.primeFactors, (1 - g q)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + L / Real.log 2) := by
    have hflt : Q.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        Q.primeFactors := Finset.filter_eq_self.mpr fun p hp ↦
      ⟨Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le, hpz p hp⟩
    have hzD : z ≤ D := (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z) hs
      : z ≤ z ^ s).trans hD
    exact (hflt ▸ hbd le_rfl hz).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hzD) hlog2.le) (by positivity))
  calc |∑ d ∈ Q.divisors, linearSieveWeight upper Q D d * g d|
      ≤ ∑ d ∈ Q.divisors, |linearSieveWeight upper Q D d * g d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Q.divisors, g d := Finset.sum_le_sum fun d hd ↦ by
        have hgd : 0 ≤ g d := by
          rw [hg.eq_prod_primeFactors hQ (Nat.dvd_of_mem_divisors hd)]
          exact Finset.prod_nonneg fun q hq ↦
            (hgp q (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hQ.ne_zero hq)).1
        rw [abs_mul, abs_of_nonneg hgd]
        exact mul_le_of_le_one_left hgd (abs_linearSieveWeight_le_one _ _ _ _)
    _ ≤ ∏ q ∈ Q.primeFactors, (1 - g q)⁻¹ := hsum_g_le
    _ = (∏ q ∈ Q.primeFactors, (1 - g q)⁻¹) ^ 2 * ∏ q ∈ Q.primeFactors, (1 - g q) := by
        rw [sq, Finset.prod_inv_distrib, mul_assoc, inv_mul_cancel₀ hV_pos.ne', mul_one]
    _ ≤ ((Real.log D / Real.log 2) * (1 + L / Real.log 2)) ^ 2 *
          ∏ q ∈ Q.primeFactors, (1 - g q) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.prod_nonneg fun q hq ↦
          inv_nonneg.mpr (sub_pos.mpr (hgp q hq).2).le) hV_inv 2) hV_pos.le

/-- Small-$D$ base bounds ($\log D < D_0$) for the Rosser–Iwaniec linear sieve induction. -/
theorem rosserIwaniec_small_D {L D₀ C : ℝ} {Q : ℕ} (hQ : Squarefree Q) {g : ℕ → ℝ}
    {z D : ℝ} (hri : IsRosserIwaniecDensity Q g L) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z) (hD : 2 ≤ D) (hD₀ : 10 ^ 36 ≤ D₀)
    (hD_small : Real.log D < D₀)
    (hC_sm : ((D₀ * ((1 + L / Real.log 2) / Real.log 2)) ^ 2 + 2) *
      D₀ ^ (1 / 6 : ℝ) * Real.exp (D₀ / Real.log 2) ≤ C) :
    let s := Real.log D / Real.log z; let V := ∏ q ∈ Q.primeFactors, (1 - g q)
    (1 ≤ s → ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
      (linearSieveF s + C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus s) * V) ∧
    (2 ≤ s → (linearSievef s - C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus s) * V ≤
      ∑ d ∈ Q.divisors, linearSieveWeight false Q D d * g d) := by
  intro s V; rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, _, hgp, _⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hV_pos : 0 < V := Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  have hC_nn : 0 ≤ C := le_trans (by positivity) hC_sm
  let M₀ : ℝ := (1 + L / Real.log 2) / Real.log 2
  have hs_le : s ≤ D₀ / Real.log 2 :=
    div_le_div₀ (by linarith) hD_small.le hlog2 (Real.log_le_log zero_lt_two hz)
  have hpsi_ge : Real.exp (-(D₀ / Real.log 2)) ≤ linearSievePsiPlus s := by
    have h3 : 3 ≤ D₀ / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith [Real.log_two_lt_d9])
    rw [linearSievePsiPlus_apply]; split_ifs with hs3
    · exact (Real.exp_le_exp.mpr (by linarith : -(D₀ / Real.log 2) ≤ -3)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le
          ((one_le_div (_root_.div_pos hlogD hlogz)).mpr hs3))
    · exact Real.exp_le_exp.mpr (by linarith)
  have hrp_ge : (D₀ ^ (1 / 6 : ℝ))⁻¹ ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) := by
    rw [Real.rpow_neg hlogD.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlogD _)
      (Real.rpow_le_rpow hlogD.le hD_small.le (by norm_num))
  have hC_eps_psi : (D₀ * M₀) ^ 2 + 2 ≤
      C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus s := by
    have h1 : (D₀ * M₀) ^ 2 + 2 =
        (((D₀ * M₀) ^ 2 + 2) * D₀ ^ (1 / 6 : ℝ) * Real.exp (D₀ / Real.log 2)) *
          (D₀ ^ (1 / 6 : ℝ))⁻¹ * Real.exp (-(D₀ / Real.log 2)) := by
      have ha : D₀ ^ (1 / 6 : ℝ) * (D₀ ^ (1 / 6 : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne'
      have hb : Real.exp (D₀ / Real.log 2) * Real.exp (-(D₀ / Real.log 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (D₀ * M₀) ^ 2 + 2 = ((D₀ * M₀) ^ 2 + 2) * 1 * 1 := by ring
        _ = ((D₀ * M₀) ^ 2 + 2) * (D₀ ^ (1 / 6 : ℝ) * (D₀ ^ (1 / 6 : ℝ))⁻¹) *
              (Real.exp (D₀ / Real.log 2) * Real.exp (-(D₀ / Real.log 2))) := by rw [ha, hb]
        _ = _ := by ring
    rw [h1]
    exact mul_le_mul (mul_le_mul hC_sm hrp_ge (by positivity) hC_nn)
      hpsi_ge (Real.exp_pos _).le (by positivity)
  have hzpow : z ^ s ≤ D := by
    rw [Real.rpow_def_of_pos (by linarith), show Real.log z * s = Real.log D by
      dsimp only [s]; field_simp [hlogz.ne'], Real.exp_log (by linarith)]
  have hDM : (Real.log D / Real.log 2) * (1 + L / Real.log 2) ≤ D₀ * M₀ :=
    (mul_le_mul_of_nonneg_right hD_small.le (by positivity)).trans_eq' (by dsimp only [M₀]; ring)
  refine ⟨fun hs1 ↦ ?_, fun hs2 ↦ ?_⟩
  · have hle := (le_abs_self _).trans ((abs_sum_divisors_linearSieveWeight_mul_le_of_le_log true
      hQ hri hz hpz hs1 hzpow).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hDM 2) hV_pos.le))
    have hF := (one_lt_linearSieveF (zero_lt_one.trans_le hs1)).le
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hV_pos.le)
  · have hge := (abs_le.mp ((abs_sum_divisors_linearSieveWeight_mul_le_of_le_log false
      hQ hri hz hpz (by linarith) hzpow).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hDM 2) hV_pos.le))).1
    have hf := (linearSievef_lt_one s).le
    have hCm : (D₀ * M₀) ^ 2 + 2 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus s :=
      hC_eps_psi.trans (mul_le_mul_of_nonneg_left
        (linearSievePsiPlus_le_linearSievePsiMinus (by linarith)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right (by
      linarith : linearSievef s - C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus s ≤
        -((D₀ * M₀) ^ 2)) hV_pos.le
    rw [show -(D₀ * M₀) ^ 2 * V = -((D₀ * M₀) ^ 2 * ∏ q ∈ Q.primeFactors, (1 - g q)) by
      dsimp only [V]; ring] at hmul
    exact hmul.trans hge

/-- Large-$D$ parameter setup for the Rosser–Iwaniec linear sieve induction. -/
theorem rosserIwaniec_large_D_params {L D : ℝ} (hL : 1 ≤ L) (hD : 2 ≤ D)
    (hD_36 : (10 ^ 36 : ℝ) ≤ Real.log D) (hD_L : (200 * L) ^ (3 / 2 : ℝ) ≤ Real.log D)
    (hD_M : ((1 + L / Real.log 2) / Real.log 2) ^ 6 ≤ Real.log D) :
    let y := Real.log D; let ε := y ^ (-(1 / 6 : ℝ)); let u₀ := ε⁻¹
    let w := Real.exp (y ^ (5 / 6 : ℝ))
    (10 ^ 6 : ℝ) ≤ u₀ ∧ ε ≤ 1 / 100 ∧ 2 ≤ w ∧ y / Real.log w = u₀ ∧ w ^ u₀ ≤ D ∧
      Real.exp (6 - 1 / 2 * u₀) * u₀ ≤ ε ∧
      20 * Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) + 10 ≤ u₀ ∧
      L * u₀ / y ≤ ε / 100 := by
  intro y ε u₀ w; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy_pos : 0 < y := Real.log_pos (by linarith)
  have heps_inv : y ^ (1 / 6 : ℝ) = u₀ := by
    dsimp only [u₀, ε]; rw [Real.rpow_neg hy_pos.le, inv_inv]
  have hy_pow : u₀ ^ 6 = y := by
    rw [← heps_inv, ← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
  have hu₀_ge : (10 ^ 6 : ℝ) ≤ u₀ := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (by linarith : (10 ^ 6 : ℝ) ^ 6 ≤ y) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      heps_inv] at h1; norm_num at h1; linarith
  have heps_le : ε ≤ 1 / 100 := by
    rw [show ε = u₀⁻¹ from (inv_inv ε).symm, show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hlogw : Real.log w = u₀ ^ 5 := by
    rw [Real.log_exp, show y ^ (5 / 6 : ℝ) = (y ^ (1 / 6 : ℝ)) ^ 5 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num, heps_inv]
  have hw_ge2 : 2 ≤ w := (Real.log_le_log_iff zero_lt_two (Real.exp_pos _)).mp (by
    rw [hlogw]; have : (10 ^ 6 : ℝ) ^ 5 ≤ u₀ ^ 5 := pow_le_pow_left₀ (by positivity) hu₀_ge 5
    linarith [Real.log_two_lt_d9])
  have hu₀_eq : y / Real.log w = u₀ := by rw [hlogw, ← hy_pow]; field_simp [show u₀ ≠ 0 by linarith]
  have hw_pow : w ^ u₀ ≤ D := by
    rw [← Real.exp_log (by linarith : 0 < D), Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (by
      rw [hlogw]; change u₀ ^ 5 * u₀ ≤ y; rw [← hy_pow]; exact le_of_eq (by ring))
  have hexp_mul : Real.exp (6 - 1 / 2 * u₀) * u₀ ≤ ε := by
    have h1 : Real.exp (6 - 1 / 2 * u₀) ≤ (Real.exp (u₀ / 3))⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : u₀ ^ 2 ≤ Real.exp (u₀ / 3) := by
      have hb := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u₀ / 3) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; nlinarith
    have h4 : (Real.exp (u₀ / 3))⁻¹ * u₀ ≤ u₀⁻¹ := by
      rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
        le_div_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans (h4.trans_eq (inv_inv ε))
  have hu₀_cond : 20 * Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) + 10 ≤ u₀ := by
    let M₀ : ℝ := (1 + L / Real.log 2) / Real.log 2
    rw [show (1 + L / Real.log 2) * (Real.log w / Real.log 2) = M₀ * u₀ ^ 5 by
      dsimp only [M₀]; rw [hlogw]; ring]
    have hM_le : M₀ ≤ u₀ := by
      have h1 := Real.rpow_le_rpow (by positivity) hD_M (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        heps_inv] at h1; norm_num at h1; exact h1
    have h2 : Real.log (M₀ * u₀ ^ 5) ≤ 6 * Real.log u₀ := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        ((mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (by ring) :
          M₀ * u₀ ^ 5 ≤ u₀ ^ 6)
    have h3 : Real.log u₀ ≤ 2 * Real.sqrt u₀ := by
      rw [show Real.log u₀ = 2 * Real.log (Real.sqrt u₀) by rw [Real.log_sqrt (by linarith)]; ring]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < u₀))]
    have hsq : (1000 : ℝ) ≤ Real.sqrt u₀ :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)).symm ▸ Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ u₀)]
  have hη_le : L * u₀ / y ≤ ε / 100 := by
    have h1 := Real.rpow_le_rpow (by positivity) hD_L (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity)] at h1; norm_num at h1
    have hy23 : y ^ (2 / 3 : ℝ) = u₀ ^ 4 := by
      rw [← hy_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hy23] at h1; rw [div_le_div_iff₀ hy_pos (by norm_num), ← hy_pow,
      show ε = u₀⁻¹ from (inv_inv ε).symm]
    have h2 : L * u₀ * 100 ≤ u₀ ^ 5 := by nlinarith
    have h3 : u₀⁻¹ * u₀ ^ 6 = u₀ ^ 5 := by field_simp [show u₀ ≠ 0 by linarith]
    linarith
  exact ⟨hu₀_ge, heps_le, hw_ge2, hu₀_eq, hw_pow, hexp_mul, hu₀_cond, hη_le⟩

/-- Large-$u$ $Q_w$-tail estimate comparing the sieve sum on $Q_{< w}$ with the main term plus
Buchstab prime-tail sum. -/
theorem rosserIwaniec_qw_tail (upper : Bool) {Q : ℕ} (hQ : Squarefree Q) {g : ℕ → ℝ}
    {L z D w u₀ ε η psi_s : ℝ} (hri : IsRosserIwaniecDensity Q g L) (hw : 2 ≤ w) (hwz : w < z)
    (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z) (hD : 2 ≤ D) (hu₀_eq : Real.log D / Real.log w = u₀)
    (hw_pow : w ^ u₀ ≤ D)
    (hu₀_cond : 20 * Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) + 10 ≤ u₀)
    (hη_eq : L * u₀ / Real.log D = η) (hη_small : η ≤ 1 / 10000) (hs : 2 ≤ Real.log D / Real.log z)
    (heps : 0 < ε) (hexp_mul : Real.exp (6 - 1 / 2 * u₀) * u₀ ≤ ε)
    (hpsi_ge : Real.exp (-u₀) ≤ psi_s) :
    let Qw := ∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w), q
    |∑ d ∈ Qw.divisors, linearSieveWeight upper Qw D d * g d -
      (∏ q ∈ Q.primeFactors, (1 - g q) +
        ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ Q.primeFactors with q < p, (1 - g q))| ≤
      ε * psi_s * ∏ q ∈ Q.primeFactors, (1 - g q) := by
  intro Qw; rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, _, hgp, _⟩
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hV_pos : 0 < ∏ q ∈ Q.primeFactors, (1 - g q) :=
    Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  have hQw_dvd : Qw ∣ Q := (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_of_squarefree hQ).dvd
  have hQw_pf : Qw.primeFactors = Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < w) :=
    Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hVw_eq : ∏ q ∈ Qw.primeFactors, (1 - g q) = (∏ q ∈ Q.primeFactors, (1 - g q)) +
      ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
        g p * ∏ q ∈ Q.primeFactors with q < p, (1 - g q) := by
    have hsub := Finset.sum_filter_mul_prod_lt_eq_sub Q.primeFactors g hwz.le
    have hf1 : Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, h1, hpz p hp⟩⟩
    rw [hf1, Finset.filter_eq_self.mpr hpz] at hsub; rw [hQw_pf]; linarith
  rw [← hVw_eq]
  have hfl := abs_sum_divisors_linearSieveWeight_mul_sub_prod_le upper
    (hQ.squarefree_of_dvd hQw_dvd) (hri.mono_dvd hQw_dvd hQ.ne_zero) hw
    (fun p hp ↦ by rw [hQw_pf] at hp; exact (Finset.mem_filter.mp hp).2) hw_pow hu₀_cond
  have hVw_le : ∏ q ∈ Qw.primeFactors, (1 - g q) ≤
      (∏ q ∈ Q.primeFactors, (1 - g q)) * (u₀ / (Real.log D / Real.log z)) * (1 + η) := by
    rw [hQw_pf]; refine (prod_primeFactors_filter_lt_le_of_isRosserIwaniecDensity
      hri hw hwz.le hpz).trans_eq ?_
    rw [show Real.log z / Real.log w = u₀ / (Real.log D / Real.log z) by
      rw [← hu₀_eq]; field_simp [hlogz.ne', hlogw.ne', hlogD.ne'],
      show L / Real.log w = η by rw [← hη_eq, ← hu₀_eq]; field_simp [hlogw.ne', hlogD.ne']]
  have hη_nn : 0 ≤ η := by rw [← hη_eq, ← hu₀_eq]; positivity
  have hexp_le : Real.exp (6 - 3 / 2 * u₀) * ((u₀ / (Real.log D / Real.log z)) * (1 + η)) ≤
      ε * psi_s := by
    rw [show (6 - 3 / 2 * u₀ : ℝ) = (6 - 1 / 2 * u₀) + (-u₀) by ring, Real.exp_add]
    have h2 : (1 + η) / (Real.log D / Real.log z) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    calc Real.exp (6 - 1 / 2 * u₀) * Real.exp (-u₀) * (u₀ / (Real.log D / Real.log z) * (1 + η))
        = (Real.exp (6 - 1 / 2 * u₀) * u₀) * ((1 + η) / (Real.log D / Real.log z)) *
            Real.exp (-u₀) := by ring
      _ ≤ ε * 1 * psi_s := mul_le_mul (mul_le_mul hexp_mul h2 (by positivity) heps.le)
            hpsi_ge (Real.exp_pos _).le (by positivity)
      _ = ε * psi_s := by ring
  exact hfl.trans ((mul_le_mul_of_nonneg_left hVw_le (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right hexp_le hV_pos.le).trans_eq' (by ring)))

end Nat
