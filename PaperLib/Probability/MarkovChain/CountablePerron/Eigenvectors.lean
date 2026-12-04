module

public import PaperLib.Probability.MarkovChain.CountablePerron.Basic

/-!
# Renewal Identity and Taboo-Series Perron Eigenvectors

Last-exit / first-return renewal decomposition for `nonnegMatPowENNReal`, generating-function
convergence radius bounds, and existence of strictly positive left and right `lam`-eigenvectors
for recurrent countable irreducible matrices of any period `p ≥ 1`.

## Main declarations

- `ProbabilityTheory.Kernel.nonnegMatPowENNReal_eq_sum_firstReturnWeightENNReal`,
  `ProbabilityTheory.Kernel.tsum_firstReturnWeightENNReal_self_le_one_of_hasPerronValue`,
  `ProbabilityTheory.Kernel.tsum_firstReturnWeightENNReal_self_eq_one_of_isRecurrentMat`,
  `ProbabilityTheory.Kernel.tabooLeftEigenvectorENNReal`,
  `ProbabilityTheory.Kernel.tabooLeftEigenvector`,
  `ProbabilityTheory.Kernel.exists_left_right_perron_eigenvectors_of_isRecurrentMat`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 2. Renewal identity and taboo-series eigenvector construction -/

section TabooEigenvectors

variable {V : Type*}

/-- Last-exit / first-return renewal decomposition in `ℝ≥0∞`. -/
theorem nonnegMatPowENNReal_eq_sum_firstReturnWeightENNReal (F : V → V → ℝ) (n : ℕ) (i j : V) :
    nonnegMatPowENNReal F (n + 1) i j =
      ∑ m ∈ Finset.range (n + 1),
        nonnegMatPowENNReal F (n - m) i i * firstReturnWeightENNReal F i j (m + 1) := by
  classical
  induction n generalizing j with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, nonnegMatPowENNReal_zero_self, one_mul,
      firstReturnWeightENNReal_one, nonnegMatPowENNReal_one]
  | succ n ih =>
    rw [nonnegMatPowENNReal_succ, tsum_eq_add_tsum_ite i]
    have hrest :
        (∑' k : V, if k = i then 0 else
            nonnegMatPowENNReal F (n + 1) i k * ENNReal.ofReal (F k j)) =
          ∑ m ∈ Finset.range (n + 1),
            nonnegMatPowENNReal F (n - m) i i * firstReturnWeightENNReal F i j (m + 2) := by
      have hterm : (fun k : V ↦ if k = i then (0 : ℝ≥0∞) else
            nonnegMatPowENNReal F (n + 1) i k * ENNReal.ofReal (F k j)) =
          fun k ↦ ∑ m ∈ Finset.range (n + 1), nonnegMatPowENNReal F (n - m) i i *
            (if k = i then 0 else
              firstReturnWeightENNReal F i k (m + 1) * ENNReal.ofReal (F k j)) := by
        ext k; by_cases hk : k = i
        · simp [hk]
        · simp only [hk, ↓reduceIte, ih k, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
      rw [hterm, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ENNReal.tsum_mul_left, firstReturnWeightENNReal_succ_succ]
    rw [hrest, Finset.sum_range_succ' _ (n + 1), Nat.sub_zero, firstReturnWeightENNReal_one,
      ← nonnegMatPowENNReal_one, add_comm]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.succ_sub_succ]

private lemma sum_range_conv_eq (a b : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a (n - m) * b m) =
      ∑ m ∈ Finset.range N, b m * (∑ k ∈ Finset.range (N - m), a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, show N + 1 - N = 1 by omega, Finset.sum_range_one]
    have hsplit : (∑ m ∈ Finset.range N, b m * ∑ k ∈ Finset.range (N + 1 - m), a k) =
        (∑ m ∈ Finset.range N, b m * ∑ k ∈ Finset.range (N - m), a k) +
          ∑ m ∈ Finset.range N, b m * a (N - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m < N := Finset.mem_range.mp hm
      rw [show N + 1 - m = (N - m) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [hsplit, Finset.sum_range_succ, Nat.sub_self]
    have hcomm : (∑ m ∈ Finset.range N, a (N - m) * b m) =
        ∑ m ∈ Finset.range N, b m * a (N - m) := Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm]; ring

private lemma sum_range_conv_le (a b : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a (n - m) * b m) ≤
      (∑ k ∈ Finset.range N, a k) * (∑ m ∈ Finset.range N, b m) := by
  rw [sum_range_conv_eq, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le N m))) _

private lemma sum_range_conv_ge (a b : ℕ → ℝ≥0∞) {M N : ℕ} (hMN : M ≤ N) :
    (∑ m ∈ Finset.range M, b m) * (∑ k ∈ Finset.range (N - M), a k) ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a (n - m) * b m := by
  rw [sum_range_conv_eq, Finset.sum_mul]
  calc ∑ m ∈ Finset.range M, b m * (∑ k ∈ Finset.range (N - M), a k)
      ≤ ∑ m ∈ Finset.range M, b m * (∑ k ∈ Finset.range (N - m), a k) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_right (Finset.sum_le_sum_of_subset
          (Finset.range_mono (Nat.sub_le_sub_left (Finset.mem_range.mp hm).le N))) _
    _ ≤ ∑ m ∈ Finset.range N, b m * (∑ k ∈ Finset.range (N - m), a k) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hMN)

private lemma sum_range_pow_conv (F : V → V → ℝ) (i : V) (z : ℝ≥0∞) (N : ℕ) :
    (∑ n ∈ Finset.range N, nonnegMatPowENNReal F (n + 1) i i * z ^ (n + 1)) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1),
        (nonnegMatPowENNReal F (n - m) i i * z ^ (n - m)) *
          (firstReturnWeightENNReal F i i (m + 1) * z ^ (m + 1)) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [nonnegMatPowENNReal_eq_sum_firstReturnWeightENNReal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hexp : z ^ (n + 1) = z ^ (n - m) * z ^ (m + 1) := by
    rw [← _root_.pow_add, show n - m + (m + 1) = n + 1 by omega]
  rw [hexp]; ring

private lemma tsum_pow_mul_inv_lt_top_of_hasPerronValue {F : V → V → ℝ} {lam w : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hw0 : 0 < w) (hw1 : w < 1) (i : V) :
    (∑' n : ℕ, nonnegMatPowENNReal F n i i * (ENNReal.ofReal (lam / w))⁻¹ ^ n) < ⊤ := by
  have _ : Nonempty V := ⟨i⟩; set p := matPeriod F
  have hp : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  set r := (1 + w) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hlam_lt : lam < lam * r / w := by
    rw [lt_div_iff₀ hw0]
    have hwr : w < r := by dsimp [r]; linarith
    nlinarith [hlam.pos]
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hlam.2.2 i).eventually (ge_mem_nhds hlam_lt))
  have hterm_le : ∀ k ≥ max K 1,
      nonnegMatPow F (k * p) i i * (w / lam) ^ (k * p) ≤ r ^ (k * p) := fun k hk ↦ by
    have hkp : (0 : ℝ) < ((k * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (le_trans (le_max_right _ _) hk) hp
    have hrpow : (nonnegMatPow F (k * p) i i ^ (1 / ((k * p : ℕ) : ℝ))) ^ ((k * p : ℕ) : ℝ) ≤
        (lam * r / w) ^ ((k * p : ℕ) : ℝ) := Real.rpow_le_rpow
      (Real.rpow_nonneg (nonnegMatPow_nonneg _ _ _ _) _)
      (hK k (le_trans (le_max_left _ _) hk)) hkp.le
    rw [← Real.rpow_mul (nonnegMatPow_nonneg _ _ _ _), one_div_mul_cancel hkp.ne',
      Real.rpow_one, Real.rpow_natCast] at hrpow
    calc nonnegMatPow F (k * p) i i * (w / lam) ^ (k * p)
        ≤ (lam * r / w) ^ (k * p) * (w / lam) ^ (k * p) :=
          mul_le_mul_of_nonneg_right hrpow (pow_nonneg (div_nonneg hw0.le hlam.pos.le) _)
      _ = r ^ (k * p) := by rw [← mul_pow]; congr 1; field_simp [hw0.ne', hlam.pos.ne']
  have hsub_sum : Summable (fun k : ℕ ↦ nonnegMatPow F (k * p) i i * (w / lam) ^ (k * p)) :=
    (summable_nat_add_iff (max K 1)).mp (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (nonnegMatPow_nonneg _ _ _ _)
        (pow_nonneg (div_nonneg hw0.le hlam.pos.le) _))
      (fun k ↦ hterm_le (k + max K 1) (Nat.le_add_left _ _))
      ((summable_nat_add_iff (max K 1)).mpr (Summable.of_nonneg_of_le
        (fun _ ↦ pow_nonneg hr_pos.le _)
        (fun k ↦ pow_le_pow_of_le_one hr_pos.le hr_lt.le (Nat.le_mul_of_pos_right k hp))
        (summable_geometric_of_lt_one hr_pos.le hr_lt))))
  have heq : (∑' n : ℕ, nonnegMatPowENNReal F n i i * (ENNReal.ofReal (lam / w))⁻¹ ^ n) =
      ∑' k : ℕ, nonnegMatPowENNReal F (k * p) i i * (ENNReal.ofReal (lam / w))⁻¹ ^ (k * p) := by
    refine (Function.Injective.tsum_eq (fun a b hab ↦ Nat.eq_of_mul_eq_mul_right hp hab)
      fun n hn ↦ ?_).symm
    by_contra hnot; apply hn
    have hndvd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hnot (Set.mem_range.mpr ⟨k, mul_comm p k ▸ hk.symm⟩)
    rw [← ofReal_nonnegMatPow hfin, nonnegMatPow_self_eq_zero_of_not_dvd hfin hF i hndvd,
      ENNReal.ofReal_zero, zero_mul]
  rw [heq]
  have hval : (∑' k : ℕ, nonnegMatPowENNReal F (k * p) i i *
      (ENNReal.ofReal (lam / w))⁻¹ ^ (k * p)) =
      ENNReal.ofReal (∑' k : ℕ, nonnegMatPow F (k * p) i i * (w / lam) ^ (k * p)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (nonnegMatPow_nonneg _ _ _ _)
      (pow_nonneg (div_nonneg hw0.le hlam.pos.le) _)) hsub_sum]
    exact tsum_congr fun k ↦ by
      rw [← ENNReal.ofReal_inv_of_pos (div_pos hlam.pos hw0),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (div_pos hlam.pos hw0).le),
        ← ofReal_nonnegMatPow hfin, ← ENNReal.ofReal_mul (nonnegMatPow_nonneg _ _ _ _), inv_div]
  rw [hval]; exact ENNReal.ofReal_lt_top

/-- Diagonal first-return generating function evaluated at `lam⁻¹` is at most `1`. -/
theorem tsum_firstReturnWeightENNReal_self_le_one_of_hasPerronValue {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (i : V) :
    (∑' n : ℕ, firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) ≤ 1 := by
  by_contra hnot; rw [not_le, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hnot
  obtain ⟨M, hM⟩ := hnot
  set S_M : ℝ≥0∞ :=
    ∑ n ∈ Finset.range M, firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)
  have hS_ne_top : S_M ≠ ⊤ := by
    rw [← lt_top_iff_ne_top, ENNReal.sum_lt_top]; intro n _
    exact ENNReal.mul_lt_top (lt_of_le_of_lt
      (firstReturnWeightENNReal_le_nonnegMatPowENNReal F i i (n + 1)) (hfin (n + 1) i i))
      (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hlam.pos)))
  have hw_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k + 2 : ℕ) : ℝ)) ^ M) * S_M)
      atTop (𝓝 S_M) := by
    have hk : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k + 2 : ℕ) : ℝ)) ^ M) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      simpa using h1.pow M
    simpa [ENNReal.ofReal_one, one_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 1 |>.comp hk) (Or.inr hS_ne_top)
  obtain ⟨k, hk⟩ := (hw_lim.eventually (lt_mem_nhds hM)).exists
  set w : ℝ := 1 - 1 / ((k + 2 : ℕ) : ℝ)
  have hw0 : 0 < w := by
    have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    dsimp [w]; linarith
  have hw1 : w < 1 := by
    have : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
    dsimp [w]; linarith
  let a : ℕ → ℝ≥0∞ := fun n ↦ nonnegMatPowENNReal F n i i * (ENNReal.ofReal (lam / w))⁻¹ ^ n
  let b : ℕ → ℝ≥0∞ := fun m ↦
    firstReturnWeightENNReal F i i (m + 1) * (ENNReal.ofReal (lam / w))⁻¹ ^ (m + 1)
  have hb_gt : 1 < ∑ m ∈ Finset.range M, b m := by
    refine lt_of_lt_of_le hk ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hpow : ENNReal.ofReal (w ^ M) ≤ ENNReal.ofReal (w ^ (m + 1)) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hw0.le hw1.le (Finset.mem_range.mp hm))
    have hinv_eq : ENNReal.ofReal (w ^ (m + 1)) * (ENNReal.ofReal lam)⁻¹ ^ (m + 1) =
        (ENNReal.ofReal (lam / w))⁻¹ ^ (m + 1) := by
      rw [← ENNReal.ofReal_inv_of_pos hlam.pos, ← ENNReal.ofReal_pow (inv_nonneg.mpr hlam.pos.le),
        ← ENNReal.ofReal_inv_of_pos (div_pos hlam.pos hw0),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (div_pos hlam.pos hw0).le),
        ← ENNReal.ofReal_mul (pow_nonneg hw0.le _)]
      congr 1; rw [inv_div, div_pow, inv_pow, div_eq_mul_inv]
    calc ENNReal.ofReal (w ^ M) *
          (firstReturnWeightENNReal F i i (m + 1) * (ENNReal.ofReal lam)⁻¹ ^ (m + 1))
        ≤ ENNReal.ofReal (w ^ (m + 1)) *
            (firstReturnWeightENNReal F i i (m + 1) * (ENNReal.ofReal lam)⁻¹ ^ (m + 1)) := by
          gcongr
      _ = b m := by dsimp [b]; rw [← hinv_eq]; ring
  set G : ℝ≥0∞ := ∑' n : ℕ, a n
  have hG_lt : G < ⊤ := tsum_pow_mul_inv_lt_top_of_hasPerronValue hfin hF hlam hw0 hw1 i
  have hG_pos : 0 < G := lt_of_lt_of_le (by simp [a]) (le_tsum a 0)
  have hconv : ∀ N : ℕ, (∑ m ∈ Finset.range M, b m) * (∑ k ∈ Finset.range N, a k) ≤ G := fun N ↦ by
    have hle := sum_range_conv_ge a b (Nat.le_add_left M N)
    rw [Nat.add_sub_cancel_right] at hle
    have hsp := sum_range_pow_conv F i (ENNReal.ofReal (lam / w))⁻¹ (N + M)
    change ∑ n ∈ Finset.range (N + M), a (n + 1) =
      ∑ n ∈ Finset.range (N + M), ∑ m ∈ Finset.range (n + 1), a (n - m) * b m at hsp
    rw [← hsp] at hle
    exact hle.trans (by
      calc ∑ n ∈ Finset.range (N + M), a (n + 1)
          ≤ ∑ n ∈ Finset.range (N + M), a (n + 1) + a 0 := le_self_add
        _ = ∑ n ∈ Finset.range (N + M + 1), a n := (Finset.sum_range_succ' a (N + M)).symm
        _ ≤ G := CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ bot_le))
  have hbm_ne_top : ∑ m ∈ Finset.range M, b m ≠ ⊤ := by
    rw [← lt_top_iff_ne_top, ENNReal.sum_lt_top]; intro m _
    exact ENNReal.mul_lt_top (lt_of_le_of_lt
      (firstReturnWeightENNReal_le_nonnegMatPowENNReal F i i (m + 1)) (hfin (m + 1) i i))
      (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (div_pos hlam.pos hw0))))
  have hlim_G := ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum a) (Or.inr hbm_ne_top)
  have hstrict : 1 * G < (∑ m ∈ Finset.range M, b m) * G :=
    ENNReal.mul_lt_mul_left hG_pos.ne' hG_lt.ne hb_gt
  rw [one_mul] at hstrict; exact hstrict.not_ge (le_of_tendsto hlim_G (Eventually.of_forall hconv))

/-- Diagonal first-return generating function at `lam⁻¹` equals `1` in the recurrent case. -/
theorem tsum_firstReturnWeightENNReal_self_eq_one_of_isRecurrentMat {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i : V) :
    (∑' n : ℕ, firstReturnWeightENNReal F i i (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) = 1 := by
  refine le_antisymm (tsum_firstReturnWeightENNReal_self_le_one_of_hasPerronValue hfin hF hlam i) ?_
  by_contra hlt; rw [not_le] at hlt
  let a : ℕ → ℝ≥0∞ := fun n ↦ nonnegMatPowENNReal F n i i * (ENNReal.ofReal lam)⁻¹ ^ n
  let b : ℕ → ℝ≥0∞ := fun m ↦
    firstReturnWeightENNReal F i i (m + 1) * (ENNReal.ofReal lam)⁻¹ ^ (m + 1)
  set L : ℝ≥0∞ := ∑' m : ℕ, b m
  have hG_N : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), a k ≤ 1 + (∑ k ∈ Finset.range N, a k) * L :=
    fun N ↦ by
      rw [Finset.sum_range_succ' a N, show a 0 = 1 from by simp [a], add_comm]; gcongr
      rw [show (∑ n ∈ Finset.range N, a (n + 1)) = _ from sum_range_pow_conv F i _ N]
      exact (sum_range_conv_le a b N).trans (mul_le_mul_right
        (CompleteLattice.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ bot_le)) _)
  have hfin_G : ∀ N : ℕ, (1 - L) * ∑ k ∈ Finset.range (N + 1), a k ≤ 1 := fun N ↦ by
    have hsub : ∑ k ∈ Finset.range (N + 1), a k ≤ 1 + (∑ k ∈ Finset.range (N + 1), a k) * L :=
      (hG_N N).trans (add_le_add_right (mul_le_mul_left
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))) L) 1)
    have hS_ne_top : ∑ k ∈ Finset.range (N + 1), a k ≠ ⊤ := by
      rw [← lt_top_iff_ne_top, ENNReal.sum_lt_top]; intro k _
      exact ENNReal.mul_lt_top (hfin k i i)
        (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hlam.pos)))
    rw [ENNReal.sub_mul (fun _ _ ↦ hS_ne_top), one_mul, mul_comm L]
    exact tsub_le_iff_right.mpr hsub
  have htsum_le : (1 - L) * ∑' k : ℕ, a k ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    refine iSup_le fun N ↦ ?_; cases N with
    | zero => simp
    | succ N => exact hfin_G N
  have htop : (∑' k : ℕ, a k) = ⊤ :=
    (isRecurrentMat_iff_tsum_zero_eq_top hfin hF hlam.pos i).mp hrec
  rw [htop, ENNReal.mul_top (tsub_pos_of_lt hlt).ne'] at htsum_le
  exact ENNReal.one_ne_top (top_unique htsum_le)

/-- Extended nonnegative taboo-series left vector `∑_{n ≥ 1} t_{i₀, j}(n) lam^{-n}`. -/
noncomputable def tabooLeftEigenvectorENNReal (F : V → V → ℝ) (lam : ℝ) (i₀ j : V) : ℝ≥0∞ :=
  ∑' n : ℕ, firstReturnWeightENNReal F i₀ j (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)

/-- Real-valued taboo-series left eigenvector. -/
noncomputable def tabooLeftEigenvector (F : V → V → ℝ) (lam : ℝ) (i₀ j : V) : ℝ :=
  (tabooLeftEigenvectorENNReal F lam i₀ j).toReal

theorem tabooLeftEigenvectorENNReal_self_eq_one {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ : V) :
    tabooLeftEigenvectorENNReal F lam i₀ i₀ = 1 :=
  tsum_firstReturnWeightENNReal_self_eq_one_of_isRecurrentMat hfin hF hlam hrec i₀

theorem tabooLeftEigenvectorENNReal_balance {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ j : V) :
    ∑' k : V, tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) *
        (ENNReal.ofReal lam)⁻¹ =
      tabooLeftEigenvectorENNReal F lam i₀ j := by
  classical
  have hself := tabooLeftEigenvectorENNReal_self_eq_one hfin hF hlam hrec i₀
  have hrest :
      (∑' k : V, if k = i₀ then 0 else
          tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) *
            (ENNReal.ofReal lam)⁻¹) =
        ∑' n : ℕ, firstReturnWeightENNReal F i₀ j (n + 2) *
          (ENNReal.ofReal lam)⁻¹ ^ (n + 2) := by
    have hterm : (fun k : V ↦ if k = i₀ then (0 : ℝ≥0∞) else
          tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) *
            (ENNReal.ofReal lam)⁻¹) =
        fun k ↦ ∑' n : ℕ, if k = i₀ then 0 else
          (firstReturnWeightENNReal F i₀ k (n + 1) * ENNReal.ofReal (F k j)) *
            (ENNReal.ofReal lam)⁻¹ ^ (n + 2) := by
      ext k; by_cases hk : k = i₀
      · simp [hk]
      · simp only [hk, ↓reduceIte, tabooLeftEigenvectorENNReal]
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun n ↦ by rw [_root_.pow_succ (ENNReal.ofReal lam)⁻¹ (n + 1)]; ring
    rw [hterm, tsum_comm (f := fun k n ↦ if k = i₀ then (0 : ℝ≥0∞) else
      (firstReturnWeightENNReal F i₀ k (n + 1) * ENNReal.ofReal (F k j)) *
        (ENNReal.ofReal lam)⁻¹ ^ (n + 2))]
    refine tsum_congr fun n ↦ ?_
    have heq : (∑' k : V, if k = i₀ then (0 : ℝ≥0∞) else
          (firstReturnWeightENNReal F i₀ k (n + 1) * ENNReal.ofReal (F k j)) *
            (ENNReal.ofReal lam)⁻¹ ^ (n + 2)) =
        (∑' k : V, if k = i₀ then 0 else
          firstReturnWeightENNReal F i₀ k (n + 1) * ENNReal.ofReal (F k j)) *
            (ENNReal.ofReal lam)⁻¹ ^ (n + 2) := by
      rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun k ↦ by by_cases hk : k = i₀ <;> simp [hk]
    rw [heq, firstReturnWeightENNReal_succ_succ]
  rw [tsum_eq_add_tsum_ite i₀, hself, one_mul, hrest, ← firstReturnWeightENNReal_one F i₀ j]
  nth_rw 1 [← pow_one (ENNReal.ofReal lam)⁻¹]
  exact (tsum_eq_zero_add' (f := fun n ↦ firstReturnWeightENNReal F i₀ j (n + 1) *
    (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) CompleteLattice.summable).symm

private lemma tabooLeftEigenvectorENNReal_pos_and_lt_top {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ j : V) :
    0 < tabooLeftEigenvectorENNReal F lam i₀ j ∧ tabooLeftEigenvectorENNReal F lam i₀ j < ⊤ := by
  have hstep : ∀ m : ℕ, ∀ y : V,
      ∑' x : V, tabooLeftEigenvectorENNReal F lam i₀ x * nonnegMatPowENNReal F m x y *
          (ENNReal.ofReal lam)⁻¹ ^ m =
        tabooLeftEigenvectorENNReal F lam i₀ y := fun m ↦ by
    induction m with
    | zero =>
      intro y
      classical
      simp_rw [pow_zero, mul_one]
      rw [tsum_eq_single y]
      · simp
      · intro x hxy; rw [nonnegMatPowENNReal_zero_of_ne F hxy, mul_zero]
    | succ m ih =>
      intro y
      calc ∑' x : V, tabooLeftEigenvectorENNReal F lam i₀ x *
            nonnegMatPowENNReal F (m + 1) x y * (ENNReal.ofReal lam)⁻¹ ^ (m + 1)
          = ∑' x : V, ∑' z : V, (tabooLeftEigenvectorENNReal F lam i₀ x *
              nonnegMatPowENNReal F m x z * (ENNReal.ofReal lam)⁻¹ ^ m) *
              ENNReal.ofReal (F z y) * (ENNReal.ofReal lam)⁻¹ := tsum_congr fun x ↦ by
            rw [nonnegMatPowENNReal_succ, _root_.pow_succ, ← ENNReal.tsum_mul_left,
              ← ENNReal.tsum_mul_right]
            exact tsum_congr fun z ↦ by ring
        _ = ∑' z : V, (∑' x : V, tabooLeftEigenvectorENNReal F lam i₀ x *
              nonnegMatPowENNReal F m x z * (ENNReal.ofReal lam)⁻¹ ^ m) *
              ENNReal.ofReal (F z y) * (ENNReal.ofReal lam)⁻¹ := by
            rw [tsum_comm]; exact tsum_congr fun z ↦ by simp_rw [← ENNReal.tsum_mul_right]
        _ = tabooLeftEigenvectorENNReal F lam i₀ y := by
            simp_rw [ih]; exact tabooLeftEigenvectorENNReal_balance hfin hF hlam hrec i₀ y
  have hself := tabooLeftEigenvectorENNReal_self_eq_one hfin hF hlam hrec i₀
  obtain ⟨a, _, ha⟩ := hF.exists_pos_pow i₀ j; obtain ⟨b, _, hb⟩ := hF.exists_pos_pow j i₀
  refine ⟨?_, ?_⟩
  · rw [← hstep a j]
    refine lt_of_lt_of_le ?_ (le_tsum (fun x ↦ tabooLeftEigenvectorENNReal F lam i₀ x *
      nonnegMatPowENNReal F a x j * (ENNReal.ofReal lam)⁻¹ ^ a) i₀)
    rw [hself, one_mul]
    exact ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin a i₀ j).mp ha).ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
  · have hle : tabooLeftEigenvectorENNReal F lam i₀ j *
        (nonnegMatPowENNReal F b j i₀ * (ENNReal.ofReal lam)⁻¹ ^ b) ≤ 1 := by
      rw [← hself, ← hstep b i₀, ← mul_assoc]
      exact le_tsum (fun x ↦ tabooLeftEigenvectorENNReal F lam i₀ x *
        nonnegMatPowENNReal F b x i₀ * (ENNReal.ofReal lam)⁻¹ ^ b) j
    have hfac : 0 < nonnegMatPowENNReal F b j i₀ * (ENNReal.ofReal lam)⁻¹ ^ b :=
      ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin b j i₀).mp hb).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
    refine lt_top_iff_ne_top.mpr fun htop ↦ ENNReal.one_ne_top (top_unique ?_)
    rwa [htop, ENNReal.top_mul hfac.ne'] at hle

theorem tabooLeftEigenvector_pos {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ j : V) : 0 < tabooLeftEigenvector F lam i₀ j :=
  ENNReal.toReal_pos_iff.mpr (tabooLeftEigenvectorENNReal_pos_and_lt_top hfin hF hlam hrec i₀ j)

theorem tabooLeftEigenvector_self {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ : V) : tabooLeftEigenvector F lam i₀ i₀ = 1 := by
  rw [tabooLeftEigenvector, tabooLeftEigenvectorENNReal_self_eq_one hfin hF hlam hrec i₀,
    ENNReal.toReal_one]

theorem tabooLeftEigenvector_left_eigenvector {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ j : V) :
    Summable (fun k : V ↦ tabooLeftEigenvector F lam i₀ k * F k j) ∧
      ∑' k : V, tabooLeftEigenvector F lam i₀ k * F k j =
        lam * tabooLeftEigenvector F lam i₀ j := by
  have hbal := tabooLeftEigenvectorENNReal_balance hfin hF hlam hrec i₀ j
  have hlt_j := (tabooLeftEigenvectorENNReal_pos_and_lt_top hfin hF hlam hrec i₀ j).2
  have hlt_k : ∀ k : V, tabooLeftEigenvectorENNReal F lam i₀ k ≠ ⊤ := fun k ↦
    (tabooLeftEigenvectorENNReal_pos_and_lt_top hfin hF hlam hrec i₀ k).2.ne
  have hbal_mul : ∑' k : V, tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) =
      ENNReal.ofReal lam * tabooLeftEigenvectorENNReal F lam i₀ j := by
    have heq := congrArg (· * ENNReal.ofReal lam) hbal
    rw [← ENNReal.tsum_mul_right] at heq
    have hfun : (fun k : V ↦ tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) *
          (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam) =
        fun k ↦ tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) := funext fun k ↦ by
      rw [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlam.pos).ne'
        ENNReal.ofReal_ne_top, mul_one]
    rw [hfun, mul_comm _ (ENNReal.ofReal lam)] at heq; exact heq
  have hsum_enn : (∑' k : V, ENNReal.ofReal (tabooLeftEigenvector F lam i₀ k * F k j)) =
      ENNReal.ofReal (lam * tabooLeftEigenvector F lam i₀ j) := by
    have hfn : (fun k : V ↦ ENNReal.ofReal (tabooLeftEigenvector F lam i₀ k * F k j)) =
        fun k ↦ tabooLeftEigenvectorENNReal F lam i₀ k * ENNReal.ofReal (F k j) := funext fun k ↦ by
      dsimp only [tabooLeftEigenvector]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hlt_k k)]
    rw [hfn, hbal_mul, ENNReal.ofReal_mul hlam.pos.le]
    congr 1; dsimp only [tabooLeftEigenvector]; exact (ENNReal.ofReal_toReal hlt_j.ne).symm
  have hsum : Summable (fun k : V ↦ tabooLeftEigenvector F lam i₀ k * F k j) := by
    have hs := ENNReal.summable_toReal (hsum_enn ▸ ENNReal.ofReal_ne_top)
    have hfun : (fun k : V ↦ (ENNReal.ofReal (tabooLeftEigenvector F lam i₀ k * F k j)).toReal) =
        fun k ↦ tabooLeftEigenvector F lam i₀ k * F k j := funext fun k ↦
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hF.nonneg k j))
    rwa [hfun] at hs
  refine ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (hF.nonneg k j))
    (mul_nonneg hlam.pos.le ENNReal.toReal_nonneg)).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (hF.nonneg k j)) hsum]
  exact hsum_enn

/-- **Existence of strictly positive left and right Perron eigenvectors** (for all periods
`p ≥ 1`). -/
theorem exists_left_right_perron_eigenvectors_of_isRecurrentMat [Nonempty V] {F : V → V → ℝ}
    {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : HasPerronValue F lam) (hrec : IsRecurrentMat F lam) :
    ∃ l r : V → ℝ, (∀ i, 0 < l i) ∧ (∀ i, 0 < r i) ∧
      (∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j) ∧
      (∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i) := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let F' : V → V → ℝ := fun a b ↦ F b a
  have hfin' := hasFiniteMatPowers_transpose_iff.mpr hfin
  have hF' := isIrreducibleMat_transpose_iff.mpr hF
  have hlam' := hasPerronValue_transpose_iff.mpr hlam
  have hrec' := isRecurrentMat_transpose_iff.mpr hrec
  refine ⟨tabooLeftEigenvector F lam i₀, tabooLeftEigenvector F' lam i₀,
    fun i ↦ tabooLeftEigenvector_pos hfin hF hlam hrec i₀ i,
    fun i ↦ tabooLeftEigenvector_pos hfin' hF' hlam' hrec' i₀ i,
    fun j ↦ tabooLeftEigenvector_left_eigenvector hfin hF hlam hrec i₀ j, fun i ↦ ?_⟩
  simpa only [F', mul_comm (F i _)] using
    tabooLeftEigenvector_left_eigenvector hfin' hF' hlam' hrec' i₀ i

end TabooEigenvectors

end ProbabilityTheory.Kernel
