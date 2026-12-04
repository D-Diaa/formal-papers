module

public import PaperLib.Probability.MonteCarlo.RandomGridBoosting.Basic

/-!
# Alfonsi–Bally Random-Grid Boosting: Arbitrary-Order Semigroup Convergence

Arbitrary-order semigroup error bounds for Alfonsi and Bally's random-grid boosting operators
built in `PaperLib.Probability.MonteCarlo.RandomGridBoosting.Basic`:

1. First-order Talay–Tubaro step bound `ProbabilityTheory.talay_tubaro_boostedStepOp_one_bound`.
2. Inductive arbitrary-order step bound `ProbabilityTheory.alfonsi_bally_boostedStepOp_bound`.
3. Horizon-level convergence rates
   `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_convergence`,
   `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_single_seminorm`,
   `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_natCast`, the asymptotic seminorm
   convergence `ProbabilityTheory.tendsto_randomGridBoostedOp_seminorm_zero`, the explicit
   boosted-Euler rate
   `ProbabilityTheory.norm_expSemigroupOp_sub_randomGridBoostedOp_eulerStepOp_le`,
   and norm convergence `ProbabilityTheory.tendsto_randomGridBoostedOp_eulerStepOp`.

## Main declarations

* `ProbabilityTheory.talay_tubaro_boostedStepOp_one_bound`.
* `ProbabilityTheory.alfonsi_bally_boostedStepOp_bound`.
* `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_convergence`,
  `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_single_seminorm`,
  `ProbabilityTheory.alfonsi_bally_randomGridBoostedOp_natCast`,
  `ProbabilityTheory.tendsto_randomGridBoostedOp_seminorm_zero`.
* `ProbabilityTheory.norm_expSemigroupOp_sub_randomGridBoostedOp_eulerStepOp_le`,
  `ProbabilityTheory.tendsto_randomGridBoostedOp_eulerStepOp`.
-/

public section

namespace ProbabilityTheory

/-! ### Alfonsi–Bally arbitrary-order convergence rate -/

section ConvergenceRate

open Finset

variable {I F : Type*} [AddCommGroup F] [Module ℝ F]

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) :
    ∀ m : ℕ, A ^ m - B ^ m = ∑ k ∈ range m, B ^ (m - 1 - k) * (A - B) * A ^ k
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : (∑ k ∈ range m, B ^ (m - k) * (A - B) * A ^ k) =
        B * ∑ k ∈ range m, B ^ (m - 1 - k) * (A - B) * A ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']; simp only [mul_assoc]
    rw [hsplit, ← pow_sub_pow_eq_sum A B m, pow_succ', pow_succ', mul_sub, sub_mul]; abel

private lemma semigroup_pow {M : Type*} [Monoid M] {P : ℝ → M} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) {h : ℝ}
    (hh : 0 ≤ h) : ∀ m : ℕ, P ((m : ℝ) * h) = P h ^ m
  | 0 => by simpa using hP0
  | m + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((m : ℝ) * h) h,
      hPadd hh (mul_nonneg (Nat.cast_nonneg m) hh), semigroup_pow hP0 hPadd hh m, pow_succ']

private lemma stability_Q_pow_le {S : I → Submodule ℝ F} {p : I → F → ℝ} {i : I}
    [IsSubspaceSeminorm (S i) (p i)] {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} {T C : ℝ} (hT : 0 ≤ T)
    (hPi : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → ∀ f ∈ S i, P t f ∈ S i)
    (hstab : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃j : ℕ⦄, j ≤ n ^ l → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T →
        ∀ f ∈ S i, p i ((Q n l ^ j) f) + p i (P t f) ≤ C * p i f)
    {n l j : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hj : j ≤ n ^ l) {f : F} (hf : f ∈ S i) :
    p i ((Q n l ^ j) f) ≤ C * p i f := by
  have := IsSubspaceSeminorm.norm_nonneg (p i) (hPi le_rfl hT f hf)
  linarith [hstab hn hl hj le_rfl hT f hf]

private lemma stability_P_le {S : I → Submodule ℝ F} {p : I → F → ℝ} {i : I}
    [IsSubspaceSeminorm (S i) (p i)] {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} {T C : ℝ}
    (hstab : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃j : ℕ⦄, j ≤ n ^ l → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T →
        ∀ f ∈ S i, p i ((Q n l ^ j) f) + p i (P t f) ≤ C * p i f)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {f : F} (hf : f ∈ S i) :
    p i (P t f) ≤ C * p i f := by
  have : 0 ≤ p i ((Q 1 1 ^ 0) f) := IsSubspaceSeminorm.norm_nonneg (p i) (by simpa using hf)
  linarith [hstab le_rfl le_rfl (Nat.zero_le _) ht0 htT f hf]

/-- First-order Talay–Tubaro step bound: under local consistency ($\overline{H}_1$) at $i \in
A_{\mathrm{cons}}$ and uniform stability ($\overline{H}_2$) at $i, \psi(i) \in A_{\mathrm{stab}}$,
there exists $K_1 > 0$ such that $p_i((P_{m h_l} - \mathcal{B}_{1, l, m}) f) \le K_1 \,
p_{\psi(i)}(f) \, (m h_l) h_l^\alpha$ for all $n, l \ge 1$, $m \le n$, and $f \in S_{\psi(i)}$. -/
theorem talay_tubaro_boostedStepOp_one_bound {S : I → Submodule ℝ F} {p : I → F → ℝ}
    [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I} {ψ : I → I} {T α : ℝ}
    (hT : 0 < T) {P : ℝ → Module.End ℝ F} {Q : ℕ → ℕ → Module.End ℝ F}
    (hP0 : P 0 = 1) (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {i : I} (hi_cons : i ∈ A_cons)
    (hi_stab : i ∈ A_stab) (hψi_stab : ψ i ∈ A_stab) :
    ∃ K₁ > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ f ∈ S (ψ i),
        p i ((P ((m : ℝ) * gridTimeStep T n l) - boostedStepOp (Q n) n 1 l m) f) ≤
          K₁ * p (ψ i) f * ((m : ℝ) * gridTimeStep T n l) * (gridTimeStep T n l) ^ α := by
  obtain ⟨C₁, hC₁_pos, hcons⟩ := hasRandomGridConsistency_iff.mp hH1 i hi_cons
  obtain ⟨hPi, hQi, C₂, hC₂_pos, hstabi⟩ := hasRandomGridStability_iff.mp hH2 i hi_stab
  obtain ⟨hPψi, _, C₃, hC₃_pos, hstabψi⟩ := hasRandomGridStability_iff.mp hH2 (ψ i) hψi_stab
  refine ⟨C₂ * C₁ * C₃, by positivity, fun n hn l hl m hm f hf ↦ ?_⟩
  have hh_pos : 0 < gridTimeStep T n l := gridTimeStep_pos hT hn l
  rw [semigroup_pow hP0 hPadd hh_pos.le m, boostedStepOp_one,
    pow_sub_pow_eq_sum (P (gridTimeStep T n l)) (Q n l) m, LinearMap.sum_apply]
  have hterm : ∀ k ∈ range m,
      (Q n l ^ (m - 1 - k) * (P (gridTimeStep T n l) - Q n l) *
        P (gridTimeStep T n l) ^ k) f ∈ S i ∧
      p i ((Q n l ^ (m - 1 - k) * (P (gridTimeStep T n l) - Q n l) *
        P (gridTimeStep T n l) ^ k) f) ≤
        C₂ * C₁ * C₃ * p (ψ i) f * gridTimeStep T n l * (gridTimeStep T n l) ^ α := by
    intro k hk
    rw [mem_range] at hk
    simp only [mul_apply_eq_comp, ← semigroup_pow hP0 hPadd hh_pos.le k]
    have hk_le : k ≤ n ^ l := (le_of_lt hk).trans (hm.trans (Nat.le_self_pow (by omega) n))
    have hkh_le : (k : ℝ) * gridTimeStep T n l ≤ T := nsmul_gridTimeStep_le hT.le hn hk_le
    have hkh_nn : 0 ≤ (k : ℝ) * gridTimeStep T n l := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    obtain ⟨hdiff_mem, hdiff_le⟩ := hcons hn hl _ (hPψi hkh_nn hkh_le f hf)
    refine ⟨pow_apply_eq_iterate (Q n l) _ _ ▸
      Set.MapsTo.iterate (fun _ ↦ hQi hn hl _) _ hdiff_mem, ?_⟩
    have hj_le : m - 1 - k ≤ n ^ l :=
      (by omega : m - 1 - k ≤ n).trans (Nat.le_self_pow (by omega) n)
    calc p i ((Q n l ^ (m - 1 - k))
          ((P (gridTimeStep T n l) - Q n l) (P ((k : ℝ) * gridTimeStep T n l) f)))
        ≤ C₂ * (C₁ * p (ψ i) (P ((k : ℝ) * gridTimeStep T n l) f) *
            (gridTimeStep T n l) ^ (1 + α)) :=
          (stability_Q_pow_le hT.le hPi hstabi hn hl hj_le hdiff_mem).trans
            (mul_le_mul_of_nonneg_left hdiff_le hC₂_pos.le)
      _ ≤ C₂ * (C₁ * (C₃ * p (ψ i) f) * (gridTimeStep T n l) ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (stability_P_le (S := S) hstabψi hkh_nn hkh_le hf)
              hC₁_pos.le) (Real.rpow_nonneg hh_pos.le _)) hC₂_pos.le
      _ = C₂ * C₁ * C₃ * p (ψ i) f * gridTimeStep T n l * (gridTimeStep T n l) ^ α := by
          rw [Real.rpow_add hh_pos, Real.rpow_one]; ring
  exact (IsSubspaceSeminorm.sum_le (p i) (range m) _ fun k hk ↦ (hterm k hk).1).trans
    ((sum_le_sum fun k hk ↦ (hterm k hk).2).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul]; ring))

private lemma boostedStepOp_increment_mem_and_norm_le {S : I → Submodule ℝ F}
    {p : I → F → ℝ} [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I}
    {ψ : I → I} {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {i : I} (hi_cons : i ∈ A_cons)
    (hi_stab : i ∈ A_stab) (hψi_stab : ψ i ∈ A_stab) (hsub0 : S (ψ i) ≤ S i) (r : ℕ)
    (hIH : ∀ μ ≤ r, 0 < r → ∃ K > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ∈ Icc 1 (μ + 1), f ∈ S (ψ^[s] i)) →
        p i ((P ((m : ℝ) * gridTimeStep T n l) - boostedStepOp (Q n) n (μ + 1) l m) f) ≤
          K * (∑ s ∈ Icc 1 (μ + 1), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
            (((n : ℝ) ^ (l + μ))⁻¹) ^ α) :
    ∃ K_d > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ (g : F), (∀ u ∈ Icc 1 (r + 1), g ∈ S (ψ^[u] i)) →
        (boostedStepOp (Q n) n (r + 1) (l + 1) n - boostedStepOp (Q n) n r (l + 1) n) g ∈ S i ∧
          p i ((boostedStepOp (Q n) n (r + 1) (l + 1) n - boostedStepOp (Q n) n r (l + 1) n) g) ≤
            K_d * (∑ u ∈ Icc 1 (r + 1), p (ψ^[u] i) g) * gridTimeStep T n l *
              (((n : ℝ) ^ (l + r))⁻¹) ^ α := by
  obtain ⟨hPi, hQi, _, _, _⟩ := hasRandomGridStability_iff.mp hH2 i hi_stab
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨C_c, hC_c_pos, hcons⟩ := hasRandomGridConsistency_iff.mp hH1 i hi_cons
    obtain ⟨K₁, hK₁_pos, hB1⟩ :=
      talay_tubaro_boostedStepOp_one_bound hT hP0 hPadd hH1 hH2 hi_cons hi_stab hψi_stab
    refine ⟨(C_c + K₁) * T ^ α, by positivity, fun n hn l hl g hg ↦ ?_⟩
    have hg1 : g ∈ S (ψ i) := by simpa using hg 1 (by simp)
    have hg0 : g ∈ S i := hsub0 hg1
    have hh_pos : 0 < gridTimeStep T n l := gridTimeStep_pos hT hn l
    have hh1_pos : 0 < gridTimeStep T n (l + 1) := gridTimeStep_pos hT hn (l + 1)
    have hstep_eq : (n : ℝ) * gridTimeStep T n (l + 1) = gridTimeStep T n l :=
      mul_gridTimeStep_succ T hn l
    have hh1_le : gridTimeStep T n (l + 1) ≤ gridTimeStep T n l := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hid : (boostedStepOp (Q n) n 1 (l + 1) n - boostedStepOp (Q n) n 0 (l + 1) n) g =
        (P (gridTimeStep T n l) - Q n l) g -
          (P ((n : ℝ) * gridTimeStep T n (l + 1)) - boostedStepOp (Q n) n 1 (l + 1) n) g := by
      simp only [LinearMap.sub_apply, boostedStepOp_zero, Nat.add_sub_cancel, hstep_eq]; abel
    have hmem1 : (P (gridTimeStep T n l) - Q n l) g ∈ S i := (hcons hn hl g hg1).1
    have hmem2 : (P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n 1 (l + 1) n) g ∈ S i := by
      rw [LinearMap.sub_apply, hstep_eq]
      exact (S i).sub_mem (hPi hh_pos.le (gridTimeStep_le_self hT.le hn l) g hg0)
        (boostedStepOp_mem_submodule (hQi hn) n 1 (l + 1) n (Or.inl ⟨le_rfl, by omega⟩) g hg0)
    refine ⟨by rw [hid]; exact (S i).sub_mem hmem1 hmem2, ?_⟩
    have hb1 : p i ((P (gridTimeStep T n l) - Q n l) g) ≤
        C_c * p (ψ i) g * gridTimeStep T n l * (gridTimeStep T n l) ^ α :=
      (hcons hn hl g hg1).2.trans_eq (by rw [Real.rpow_add hh_pos, Real.rpow_one]; ring)
    have hb2 : p i ((P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n 1 (l + 1) n) g) ≤
        K₁ * p (ψ i) g * gridTimeStep T n l * (gridTimeStep T n l) ^ α := by
      refine (hB1 hn (by omega) le_rfl g hg1).trans ?_
      rw [hstep_eq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh1_pos.le hh1_le hα.le)
        (mul_nonneg (mul_nonneg hK₁_pos.le (IsSubspaceSeminorm.norm_nonneg (p (ψ i)) hg1))
          hh_pos.le)
    rw [hid]
    refine (IsSubspaceSeminorm.sub_le (p i) hmem1 hmem2).trans
      ((add_le_add hb1 hb2).trans_eq ?_)
    rw [show ∑ u ∈ Icc 1 (0 + 1), p (ψ^[u] i) g = p (ψ i) g by simp, Nat.add_zero,
      gridTimeStep_apply, div_eq_mul_inv, Real.mul_rpow hT.le (by positivity)]; ring
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    obtain ⟨K_lo, hK_lo_pos, hIH_lo⟩ := hIH (r - 1) (Nat.sub_le r 1) hr_pos
    obtain ⟨K_hi, hK_hi_pos, hIH_hi⟩ := hIH r le_rfl hr_pos
    refine ⟨K_lo + K_hi, by positivity, fun n hn l hl g hg ↦ ?_⟩
    have hg0 : g ∈ S i := hsub0 (by simpa using hg 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hh_pos : 0 < gridTimeStep T n l := gridTimeStep_pos hT hn l
    have hstep_eq : (n : ℝ) * gridTimeStep T n (l + 1) = gridTimeStep T n l :=
      mul_gridTimeStep_succ T hn l
    have hid : (boostedStepOp (Q n) n (r + 1) (l + 1) n - boostedStepOp (Q n) n r (l + 1) n) g =
        (P ((n : ℝ) * gridTimeStep T n (l + 1)) - boostedStepOp (Q n) n r (l + 1) n) g -
          (P ((n : ℝ) * gridTimeStep T n (l + 1)) -
            boostedStepOp (Q n) n (r + 1) (l + 1) n) g := by
      simp only [LinearMap.sub_apply]; abel
    have hP_mem : P ((n : ℝ) * gridTimeStep T n (l + 1)) g ∈ S i := by
      rw [hstep_eq]; exact hPi hh_pos.le (gridTimeStep_le_self hT.le hn l) g hg0
    have hmem_lo : (P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n r (l + 1) n) g ∈ S i := (S i).sub_mem hP_mem
      (boostedStepOp_mem_submodule (hQi hn) n r (l + 1) n (Or.inl ⟨hr_pos, by omega⟩) g hg0)
    have hmem_hi : (P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n (r + 1) (l + 1) n) g ∈ S i := (S i).sub_mem hP_mem
      (boostedStepOp_mem_submodule (hQi hn) n (r + 1) (l + 1) n
        (Or.inl ⟨by omega, by omega⟩) g hg0)
    refine ⟨by rw [hid]; exact (S i).sub_mem hmem_lo hmem_hi, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb_lo : p i ((P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n r (l + 1) n) g) ≤
        K_lo * (∑ u ∈ Icc 1 (r + 1), p (ψ^[u] i) g) * gridTimeStep T n l *
          (((n : ℝ) ^ (l + r))⁻¹) ^ α := by
      have h1 := hIH_lo hn (by omega : 1 ≤ l + 1) le_rfl g fun u hu ↦
        hg u (mem_Icc.mpr ⟨(mem_Icc.mp hu).1, by have := (mem_Icc.mp hu).2; omega⟩)
      rw [show (r - 1) + 1 = r by omega, hstep_eq, show (l + 1) + (r - 1) = l + r by omega] at h1
      rw [hstep_eq]
      have hsub_sum :
          ∑ u ∈ Icc 1 r, p (ψ^[u] i) g ≤ ∑ u ∈ Icc 1 (r + 1), p (ψ^[u] i) g :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
          fun u hu _ ↦ IsSubspaceSeminorm.norm_nonneg (p (ψ^[u] i)) (hg u hu)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_sum hK_lo_pos.le) hh_pos.le) (by positivity))
    have hb_hi : p i ((P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n (r + 1) (l + 1) n) g) ≤
        K_hi * (∑ u ∈ Icc 1 (r + 1), p (ψ^[u] i) g) * gridTimeStep T n l *
          (((n : ℝ) ^ (l + r))⁻¹) ^ α := by
      have h1 := hIH_hi hn (by omega : 1 ≤ l + 1) le_rfl g hg
      rw [hstep_eq] at h1 ⊢
      have hpow_le :
          (((n : ℝ) ^ ((l + 1) + r))⁻¹) ^ α ≤ (((n : ℝ) ^ (l + r))⁻¹) ^ α :=
        Real.rpow_le_rpow (by positivity)
          (inv_anti₀ (pow_pos hn_pos _)
            (pow_le_pow_right₀ (by exact_mod_cast hn) (by omega))) hα.le
      have hsum_nn : 0 ≤ ∑ u ∈ Icc 1 (r + 1), p (ψ^[u] i) g :=
        sum_nonneg fun u hu ↦ IsSubspaceSeminorm.norm_nonneg (p (ψ^[u] i)) (hg u hu)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (mul_nonneg hK_hi_pos.le hsum_nn) hh_pos.le))
    rw [hid]
    exact (IsSubspaceSeminorm.sub_le (p i) hmem_lo hmem_hi).trans
      ((add_le_add hb_lo hb_hi).trans_eq (by ring))

private lemma first_scale_sum_mem_and_norm_le {S : I → Submodule ℝ F} {p : I → F → ℝ}
    [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_stab : Set I} {ψ : I → I} {T α : ℝ}
    (hT : 0 < T) {P : ℝ → Module.End ℝ F} {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν' : ℕ} {i : I}
    (hi_stab : ∀ s ≤ ν' + 1, ψ^[s] i ∈ A_stab) {K_top : ℝ} (hK_top_pos : 0 < K_top)
    (hIH_top : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ∈ Icc 1 (ν' + 1), f ∈ S (ψ^[s] i)) →
        p i ((P ((m : ℝ) * gridTimeStep T n l) - boostedStepOp (Q n) n (ν' + 1) l m) f) ≤
          K_top * (∑ s ∈ Icc 1 (ν' + 1), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
            (((n : ℝ) ^ (l + ν'))⁻¹) ^ α) :
    ∃ K_first > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ≤ ν' + 2, f ∈ S (ψ^[s] i)) →
        (∑ k ∈ range m, Q n l ^ (m - 1 - k) *
          (P (gridTimeStep T n (l + 1)) ^ n - boostedStepOp (Q n) n (ν' + 1) (l + 1) n) *
          P (gridTimeStep T n l) ^ k) f ∈ S i ∧
        p i ((∑ k ∈ range m, Q n l ^ (m - 1 - k) *
          (P (gridTimeStep T n (l + 1)) ^ n - boostedStepOp (Q n) n (ν' + 1) (l + 1) n) *
          P (gridTimeStep T n l) ^ k) f) ≤
          K_first * (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
            (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
  obtain ⟨hPi, hQi, C_stab_i, hC_stab_i_pos, hstabi⟩ :=
    hasRandomGridStability_iff.mp hH2 i (hi_stab 0 (by omega))
  have hstab_shift : ∀ s : Fin (ν' + 2), ∃ C > 0, ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T →
      ∀ f ∈ S (ψ^[(s : ℕ)] i),
        p (ψ^[(s : ℕ)] i) (P t f) ≤ C * p (ψ^[(s : ℕ)] i) f := fun s ↦ by
    obtain ⟨_, _, Cs, hCs_pos, hstabs⟩ :=
      hasRandomGridStability_iff.mp hH2 (ψ^[(s : ℕ)] i) (hi_stab (s : ℕ) (by omega))
    exact ⟨Cs, hCs_pos, fun t ht0 htT f hf ↦ stability_P_le (S := S) hstabs ht0 htT hf⟩
  choose C_P hC_P_pos hC_P_bound using hstab_shift
  let M_P : ℝ := ∑ s : Fin (ν' + 2), C_P s
  have hM_P_pos : 0 < M_P := sum_pos (fun s _ ↦ hC_P_pos s) univ_nonempty
  refine ⟨C_stab_i * K_top * M_P, by positivity, fun n hn l hl m hm f hf_all ↦ ?_⟩
  have hh_nn : 0 ≤ gridTimeStep T n l := (gridTimeStep_pos hT hn l).le
  have hh1_nn : 0 ≤ gridTimeStep T n (l + 1) := gridTimeStep_nonneg hT.le n (l + 1)
  have hstep_eq : (n : ℝ) * gridTimeStep T n (l + 1) = gridTimeStep T n l :=
    mul_gridTimeStep_succ T hn l
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ k ∈ range m,
      (Q n l ^ (m - 1 - k) *
        (P (gridTimeStep T n (l + 1)) ^ n - boostedStepOp (Q n) n (ν' + 1) (l + 1) n) *
        P (gridTimeStep T n l) ^ k) f ∈ S i ∧
      p i ((Q n l ^ (m - 1 - k) *
        (P (gridTimeStep T n (l + 1)) ^ n - boostedStepOp (Q n) n (ν' + 1) (l + 1) n) *
        P (gridTimeStep T n l) ^ k) f) ≤
        (C_stab_i * K_top * M_P) * (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) *
          gridTimeStep T n l * (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
    intro k hk
    rw [mem_range] at hk
    simp only [mul_apply_eq_comp, ← semigroup_pow hP0 hPadd hh_nn k,
      ← semigroup_pow hP0 hPadd hh1_nn n]
    have hkh_le : (k : ℝ) * gridTimeStep T n l ≤ T :=
      nsmul_gridTimeStep_le hT.le hn ((le_of_lt hk).trans (hm.trans (Nat.le_self_pow (by omega) n)))
    have hkh_nn : 0 ≤ (k : ℝ) * gridTimeStep T n l := mul_nonneg (Nat.cast_nonneg k) hh_nn
    have hPf_shifts :
        ∀ s ∈ Icc 1 (ν' + 1), P ((k : ℝ) * gridTimeStep T n l) f ∈ S (ψ^[s] i) := by
      intro s hs
      obtain ⟨hPi_s, _, _, _, _⟩ :=
        hasRandomGridStability_iff.mp hH2 (ψ^[s] i) (hi_stab s (mem_Icc.mp hs).2)
      exact hPi_s hkh_nn hkh_le f (hf_all s (by have := (mem_Icc.mp hs).2; omega))
    have hPf_mem : P ((k : ℝ) * gridTimeStep T n l) f ∈ S i :=
      hPi hkh_nn hkh_le f (hf_all 0 (by omega))
    have hsub_mem : (P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n (ν' + 1) (l + 1) n)
          (P ((k : ℝ) * gridTimeStep T n l) f) ∈ S i := by
      rw [LinearMap.sub_apply, hstep_eq]
      exact (S i).sub_mem (hPi hh_nn (gridTimeStep_le_self hT.le hn l) _ hPf_mem)
        (boostedStepOp_mem_submodule (hQi hn) n (ν' + 1) (l + 1) n
          (Or.inl ⟨by omega, by omega⟩) _ hPf_mem)
    refine ⟨pow_apply_eq_iterate (Q n l) _ _ ▸
      Set.MapsTo.iterate (fun _ ↦ hQi hn hl _) _ hsub_mem, ?_⟩
    have hj_le : m - 1 - k ≤ n ^ l :=
      (by omega : m - 1 - k ≤ n).trans (Nat.le_self_pow (by omega) n)
    have hQ_le := stability_Q_pow_le hT.le hPi hstabi hn hl hj_le hsub_mem
    have htop_le : p i ((P ((n : ℝ) * gridTimeStep T n (l + 1)) -
        boostedStepOp (Q n) n (ν' + 1) (l + 1) n) (P ((k : ℝ) * gridTimeStep T n l) f)) ≤
        K_top * (∑ s ∈ Icc 1 (ν' + 1), p (ψ^[s] i) (P ((k : ℝ) * gridTimeStep T n l) f)) *
          gridTimeStep T n l * (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
      have htop_le' := hIH_top hn (by omega : 1 ≤ l + 1) le_rfl
        (P ((k : ℝ) * gridTimeStep T n l) f) hPf_shifts
      rw [show l + 1 + ν' = l + ν' + 1 by omega, hstep_eq] at htop_le'
      rwa [hstep_eq]
    have hsum_Pf_le :
        ∑ s ∈ Icc 1 (ν' + 1), p (ψ^[s] i) (P ((k : ℝ) * gridTimeStep T n l) f) ≤
        M_P * ∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f := by
      calc ∑ s ∈ Icc 1 (ν' + 1), p (ψ^[s] i) (P ((k : ℝ) * gridTimeStep T n l) f)
          ≤ ∑ s ∈ Icc 1 (ν' + 1), M_P * p (ψ^[s] i) f := by
            refine sum_le_sum fun s hs ↦ ?_
            let sFin : Fin (ν' + 2) := ⟨s, by have := (mem_Icc.mp hs).2; omega⟩
            have hf_s : f ∈ S (ψ^[s] i) := hf_all s (by have := (mem_Icc.mp hs).2; omega)
            exact (hC_P_bound sFin hkh_nn hkh_le f hf_s).trans (mul_le_mul_of_nonneg_right
              (single_le_sum (fun u _ ↦ (hC_P_pos u).le) (mem_univ sFin))
              (IsSubspaceSeminorm.norm_nonneg (p (ψ^[s] i)) hf_s))
        _ = M_P * ∑ s ∈ Icc 1 (ν' + 1), p (ψ^[s] i) f := by rw [← mul_sum]
        _ ≤ M_P * ∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
                fun s hs _ ↦ IsSubspaceSeminorm.norm_nonneg (p (ψ^[s] i))
                  (hf_all s (mem_Icc.mp hs).2)) hM_P_pos.le
    exact (hQ_le.trans (mul_le_mul_of_nonneg_left htop_le hC_stab_i_pos.le)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Pf_le hK_top_pos.le) hh_nn)
        (by positivity)) hC_stab_i_pos.le).trans_eq (by ring))
  rw [LinearMap.sum_apply]
  exact ⟨(S i).sum_mem fun k hk ↦ (hterm k hk).1,
    (IsSubspaceSeminorm.sum_le (p i) (range m) _ fun k hk ↦ (hterm k hk).1).trans
      ((sum_le_sum fun k hk ↦ (hterm k hk).2).trans_eq
        (by rw [sum_const, card_range, nsmul_eq_mul]; ring))⟩

private lemma second_bilinear_sum_mem_and_norm_le {S : I → Submodule ℝ F} {p : I → F → ℝ}
    [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_stab : Set I} {ψ : I → I} {T α : ℝ}
    (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F} {Q : ℕ → ℕ → Module.End ℝ F}
    (hP0 : P 0 = 1) (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν' : ℕ} {i : I}
    (hi_stab : ∀ s ≤ ν' + 1, ψ^[s] i ∈ A_stab)
    (hdiff : ∀ r : Fin (ν' + 1), ∃ K_d > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ (g : F), (∀ u ∈ Icc 1 ((r : ℕ) + 1), g ∈ S (ψ^[u] i)) →
        (boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
            boostedStepOp (Q n) n (r : ℕ) (l + 1) n) g ∈ S i ∧
          p i ((boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
              boostedStepOp (Q n) n (r : ℕ) (l + 1) n) g) ≤
            K_d * (∑ u ∈ Icc 1 ((r : ℕ) + 1), p (ψ^[u] i) g) * gridTimeStep T n l *
              (((n : ℝ) ^ (l + (r : ℕ)))⁻¹) ^ α)
    (hrem : ∀ (r : Fin (ν' + 1)) (u : ℕ), ∃ K_R > 0, u ∈ Icc 1 ((r : ℕ) + 1) →
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ ⦃k : ℕ⦄, k ≤ n →
        ∀ (f : F), (∀ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), f ∈ S (ψ^[v] (ψ^[u] i))) →
          p (ψ^[u] i) ((P ((k : ℝ) * gridTimeStep T n l) -
              boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k) f) ≤
            K_R * (∑ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), p (ψ^[v] (ψ^[u] i)) f) *
              ((k : ℝ) * gridTimeStep T n l) *
                (((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α) :
    ∃ K_sec ≥ 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ≤ ν' + 2, f ∈ S (ψ^[s] i)) →
        (∑ r ∈ range (ν' + 1), ∑ k ∈ range m, Q n l ^ (m - 1 - k) *
          (boostedStepOp (Q n) n (r + 1) (l + 1) n - boostedStepOp (Q n) n r (l + 1) n) *
          (P (gridTimeStep T n l) ^ k - boostedStepOp (Q n) n (ν' + 1 - r) l k)) f ∈ S i ∧
        p i ((∑ r ∈ range (ν' + 1), ∑ k ∈ range m, Q n l ^ (m - 1 - k) *
          (boostedStepOp (Q n) n (r + 1) (l + 1) n - boostedStepOp (Q n) n r (l + 1) n) *
          (P (gridTimeStep T n l) ^ k - boostedStepOp (Q n) n (ν' + 1 - r) l k)) f) ≤
          K_sec * (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
            (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
  obtain ⟨hPi, hQi, C_stab_i, hC_stab_i_pos, hstabi⟩ :=
    hasRandomGridStability_iff.mp hH2 i (hi_stab 0 (by omega))
  choose K_d hK_d_pos hK_d_bound using hdiff
  choose K_R hK_R_pos hK_R_bound using hrem
  let K_sec : ℝ :=
    ∑ r : Fin (ν' + 1), C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T
  have hK_sec_nn : 0 ≤ K_sec := sum_nonneg fun r _ ↦ by
    have := (hK_d_pos r).le
    have : 0 ≤ ∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u :=
      sum_nonneg fun u _ ↦ (hK_R_pos r u).le
    positivity
  refine ⟨K_sec, hK_sec_nn, fun n hn l hl m hm f hf_all ↦ ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_nn : 0 ≤ gridTimeStep T n l := (gridTimeStep_pos hT hn l).le
  have hsum_norm_nn : 0 ≤ ∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f :=
    sum_nonneg fun s hs ↦
      IsSubspaceSeminorm.norm_nonneg (p (ψ^[s] i)) (hf_all s (mem_Icc.mp hs).2)
  have hterm_each : ∀ (r : Fin (ν' + 1)), ∀ k ∈ range m,
      (Q n l ^ (m - 1 - k) *
        (boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
          boostedStepOp (Q n) n (r : ℕ) (l + 1) n) *
        (P (gridTimeStep T n l) ^ k -
          boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k)) f ∈ S i ∧
      p i ((Q n l ^ (m - 1 - k) *
        (boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
          boostedStepOp (Q n) n (r : ℕ) (l + 1) n) *
        (P (gridTimeStep T n l) ^ k -
          boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k)) f) ≤
        (C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T) *
          (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * gridTimeStep T n l *
          (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
    intro r k hk_mem
    have hk : k < m := mem_range.mp hk_mem
    simp only [mul_apply_eq_comp]
    have hk_le_n : k ≤ n := (le_of_lt hk).trans hm
    have hkh_le : (k : ℝ) * gridTimeStep T n l ≤ T :=
      nsmul_gridTimeStep_le hT.le hn (hk_le_n.trans (Nat.le_self_pow (by omega) n))
    have hkh_nn : 0 ≤ (k : ℝ) * gridTimeStep T n l := mul_nonneg (Nat.cast_nonneg k) hh_nn
    let g : F := (P (gridTimeStep T n l) ^ k - boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k) f
    have hg_mem : ∀ u ∈ Icc 1 ((r : ℕ) + 1), g ∈ S (ψ^[u] i) := fun u hu ↦ by
      obtain ⟨hPu, hQu, _, _, _⟩ := hasRandomGridStability_iff.mp hH2 (ψ^[u] i)
        (hi_stab u (by have := (mem_Icc.mp hu).2; have := r.isLt; omega))
      have hfu := hf_all u (by have := (mem_Icc.mp hu).2; have := r.isLt; omega)
      dsimp only [g]; rw [LinearMap.sub_apply, ← semigroup_pow hP0 hPadd hh_nn k]
      exact (S (ψ^[u] i)).sub_mem (hPu hkh_nn hkh_le f hfu)
        (boostedStepOp_mem_submodule (hQu hn) n (ν' + 1 - (r : ℕ)) l k
          (Or.inl ⟨by have := r.isLt; omega, hl⟩) f hfu)
    obtain ⟨hdiff_g_mem, hdiff_g_le⟩ := hK_d_bound r hn hl g hg_mem
    refine ⟨pow_apply_eq_iterate (Q n l) _ _ ▸
      Set.MapsTo.iterate (fun _ ↦ hQi hn hl _) _ hdiff_g_mem, ?_⟩
    have hj_le : m - 1 - k ≤ n ^ l :=
      (by omega : m - 1 - k ≤ n).trans (Nat.le_self_pow (by omega) n)
    have hQ_le := stability_Q_pow_le hT.le hPi hstabi hn hl hj_le hdiff_g_mem
    have hg_norm_le : ∑ u ∈ Icc 1 ((r : ℕ) + 1), p (ψ^[u] i) g ≤
        (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) *
          T * (((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α := by
      rw [sum_mul, sum_mul, sum_mul]
      refine sum_le_sum fun u hu ↦ ?_
      have hR := hK_R_bound r u hu hn hl hk_le_n f fun v hv ↦ by
        rw [← Function.iterate_add_apply]
        exact hf_all (v + u) (by
          have := (mem_Icc.mp hv).2; have := (mem_Icc.mp hu).2; have := r.isLt; omega)
      dsimp only [g]; rw [← semigroup_pow hP0 hPadd hh_nn k]
      have hsub_shift_sum : ∑ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), p (ψ^[v] (ψ^[u] i)) f ≤
          ∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f := by
        rw [show (∑ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), p (ψ^[v] (ψ^[u] i)) f) =
            ∑ s ∈ (Icc 1 (ν' + 1 - (r : ℕ))).image (· + u), p (ψ^[s] i) f by
          rw [sum_image fun _ _ _ _ h ↦ by omega]
          exact sum_congr rfl fun v _ ↦ by rw [← Function.iterate_add_apply]]
        refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s hs _ ↦
          IsSubspaceSeminorm.norm_nonneg (p (ψ^[s] i)) (hf_all s (mem_Icc.mp hs).2)
        rcases mem_image.mp hs with ⟨v, hv, rfl⟩
        rw [mem_Icc] at hv hu ⊢; have := r.isLt; omega
      exact hR.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hsub_shift_sum (hK_R_pos r u).le)
          hkh_le hkh_nn (mul_nonneg (hK_R_pos r u).le hsum_norm_nn)) (by positivity))
    have h_rpow :
        (((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α * (((n : ℝ) ^ (l + (r : ℕ)))⁻¹) ^ α ≤
        (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_inv, ← pow_add]
      exact Real.rpow_le_rpow (by positivity)
        (inv_anti₀ (pow_pos hn_pos _)
          (pow_le_pow_right₀ (by exact_mod_cast hn) (by have := r.isLt; omega))) hα.le
    have hKR_nn : 0 ≤ ∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u :=
      sum_nonneg fun u _ ↦ (hK_R_pos r u).le
    have hK_dr_pos := hK_d_pos r
    calc p i ((Q n l ^ (m - 1 - k))
          ((boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
            boostedStepOp (Q n) n (r : ℕ) (l + 1) n) g))
        ≤ C_stab_i * (K_d r * ((∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) *
            (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * T *
            (((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α) * gridTimeStep T n l *
            (((n : ℝ) ^ (l + (r : ℕ)))⁻¹) ^ α) :=
          (hQ_le.trans (mul_le_mul_of_nonneg_left hdiff_g_le hC_stab_i_pos.le)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_norm_le hK_dr_pos.le) hh_nn)
              (by positivity)) hC_stab_i_pos.le)
      _ = (C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T *
            (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * gridTimeStep T n l) *
          ((((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α *
            (((n : ℝ) ^ (l + (r : ℕ)))⁻¹) ^ α) := by ring
      _ ≤ (C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T *
            (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * gridTimeStep T n l) *
          (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α :=
            mul_le_mul_of_nonneg_left h_rpow (by positivity)
      _ = (C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T) *
            (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * gridTimeStep T n l *
            (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by ring
  have hmem_r : ∀ r : Fin (ν' + 1),
      (∑ k ∈ range m, Q n l ^ (m - 1 - k) *
        (boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
          boostedStepOp (Q n) n (r : ℕ) (l + 1) n) *
        (P (gridTimeStep T n l) ^ k - boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k)) f ∈ S i :=
    fun r ↦ by rw [LinearMap.sum_apply]; exact (S i).sum_mem fun k hk ↦ (hterm_each r k hk).1
  rw [LinearMap.sum_apply]
  refine ⟨(S i).sum_mem fun r _ ↦ hmem_r r,
    (IsSubspaceSeminorm.sum_le (p i) univ _ fun r _ ↦ hmem_r r).trans ?_⟩
  calc ∑ r : Fin (ν' + 1), p i ((∑ k ∈ range m, Q n l ^ (m - 1 - k) *
          (boostedStepOp (Q n) n ((r : ℕ) + 1) (l + 1) n -
            boostedStepOp (Q n) n (r : ℕ) (l + 1) n) *
          (P (gridTimeStep T n l) ^ k - boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k)) f)
      ≤ ∑ r : Fin (ν' + 1),
          (C_stab_i * K_d r * (∑ u ∈ Icc 1 ((r : ℕ) + 1), K_R r u) * T) *
          (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
          (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by
        refine sum_le_sum fun r _ ↦ ?_
        rw [LinearMap.sum_apply]
        exact (IsSubspaceSeminorm.sum_le (p i) (range m) _ fun k hk ↦ (hterm_each r k hk).1).trans
          ((sum_le_sum fun k hk ↦ (hterm_each r k hk).2).trans_eq
            (by rw [sum_const, card_range, nsmul_eq_mul]; ring))
    _ = K_sec * (∑ s ∈ Icc 1 (ν' + 2), p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
          (((n : ℝ) ^ (l + ν' + 1))⁻¹) ^ α := by dsimp only [K_sec]; simp_rw [← sum_mul]

/-- Alfonsi–Bally arbitrary-order inductive step bound: for every boosting order $\nu \ge 1$ and
index $i \in I$ with $\psi^s(i) \in A_{\mathrm{cons}}$ and $S_{\psi(\psi^s(i))} \le S_{\psi^s(i)}$
for $0 \le s < \nu$ and $\psi^s(i) \in A_{\mathrm{stab}}$ for $0 \le s \le \nu$, there exists
$K > 0$ such that $p_i((P_{m h_l} - \mathcal{B}_{\nu, l, m}) f) \le K (\sum_{s=1}^\nu
p_{\psi^s(i)}(f)) (m h_l) (n^{-(l + \nu - 1)})^\alpha$ for $n, l \ge 1$, $m \le n$, and
$f \in \bigcap_{s=1}^\nu S_{\psi^s(i)}$. -/
theorem alfonsi_bally_boostedStepOp_bound {S : I → Submodule ℝ F} {p : I → F → ℝ}
    [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I} {ψ : I → I} {T α : ℝ}
    (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν : ℕ} (hν : 1 ≤ ν) {i : I}
    (hi_cons : ∀ s < ν, ψ^[s] i ∈ A_cons) (hi_stab : ∀ s ≤ ν, ψ^[s] i ∈ A_stab)
    (hsub : ∀ s < ν, S (ψ (ψ^[s] i)) ≤ S (ψ^[s] i)) :
    ∃ K > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ∈ Icc 1 ν, f ∈ S (ψ^[s] i)) →
        p i ((P ((m : ℝ) * gridTimeStep T n l) - boostedStepOp (Q n) n ν l m) f) ≤
          K * (∑ s ∈ Icc 1 ν, p (ψ^[s] i) f) * ((m : ℝ) * gridTimeStep T n l) *
            (((n : ℝ) ^ (l + ν - 1))⁻¹) ^ α := by
  have hmain : ∀ (μ : ℕ) (j : I),
      (∀ s < μ + 1, ψ^[s] j ∈ A_cons) → (∀ s ≤ μ + 1, ψ^[s] j ∈ A_stab) →
      (∀ s < μ + 1, S (ψ (ψ^[s] j)) ≤ S (ψ^[s] j)) →
      ∃ K > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
        ∀ ⦃m : ℕ⦄, m ≤ n → ∀ (f : F), (∀ s ∈ Icc 1 (μ + 1), f ∈ S (ψ^[s] j)) →
          p j ((P ((m : ℝ) * gridTimeStep T n l) - boostedStepOp (Q n) n (μ + 1) l m) f) ≤
            K * (∑ s ∈ Icc 1 (μ + 1), p (ψ^[s] j) f) * ((m : ℝ) * gridTimeStep T n l) *
              (((n : ℝ) ^ (l + μ))⁻¹) ^ α := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | ind μ ih =>
      intro j hj_cons hj_stab hj_sub
      by_cases hμ0 : μ = 0
      · subst hμ0
        obtain ⟨K₁, hK₁_pos, hB1⟩ :=
          talay_tubaro_boostedStepOp_one_bound hT hP0 hPadd hH1 hH2
            (by simpa using hj_cons 0 (by omega)) (by simpa using hj_stab 0 (by omega))
            (by simpa using hj_stab 1 (by omega))
        refine ⟨K₁ * T ^ α, by positivity, fun n hn l hl m hm f hf ↦ ?_⟩
        have hb := hB1 hn hl hm f (by simpa using hf 1 (by simp))
        rw [show ∑ s ∈ Icc 1 (0 + 1), p (ψ^[s] j) f = p (ψ j) f by simp,
          Nat.zero_add, Nat.add_zero]
        rw [show (gridTimeStep T n l) ^ α = T ^ α * (((n : ℝ) ^ l)⁻¹) ^ α by
          rw [gridTimeStep_apply, div_eq_mul_inv, Real.mul_rpow hT.le (by positivity)]] at hb
        exact hb.trans_eq (by ring)
      · obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ0
        obtain ⟨K_top, hK_top_pos, hIH_top⟩ := ih ν' (Nat.lt_succ_self ν') j
          (fun s hs ↦ hj_cons s (by omega)) (fun s hs ↦ hj_stab s (by omega))
          (fun s hs ↦ hj_sub s (by omega))
        have hdiff_fin := fun r : Fin (ν' + 1) ↦
          boostedStepOp_increment_mem_and_norm_le hT hα hP0 hPadd hH1 hH2
            (by simpa using hj_cons 0 (by omega)) (by simpa using hj_stab 0 (by omega))
            (by simpa using hj_stab 1 (by omega)) (by simpa using hj_sub 0 (by omega)) (r : ℕ)
            fun μ' hμ' _ ↦ ih μ' (by have := r.isLt; omega) j
              (fun s hs ↦ hj_cons s (by have := r.isLt; omega))
              (fun s hs ↦ hj_stab s (by have := r.isLt; omega))
              (fun s hs ↦ hj_sub s (by have := r.isLt; omega))
        have hrem_fin : ∀ (r : Fin (ν' + 1)) (u : ℕ), ∃ K_R > 0,
            u ∈ Icc 1 ((r : ℕ) + 1) → ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
              ∀ ⦃k : ℕ⦄, k ≤ n →
                ∀ (f : F), (∀ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), f ∈ S (ψ^[v] (ψ^[u] j))) →
                  p (ψ^[u] j) ((P ((k : ℝ) * gridTimeStep T n l) -
                      boostedStepOp (Q n) n (ν' + 1 - (r : ℕ)) l k) f) ≤
                    K_R * (∑ v ∈ Icc 1 (ν' + 1 - (r : ℕ)), p (ψ^[v] (ψ^[u] j)) f) *
                      ((k : ℝ) * gridTimeStep T n l) *
                      (((n : ℝ) ^ (l + (ν' - (r : ℕ))))⁻¹) ^ α := fun r u ↦ by
          by_cases hu : u ∈ Icc 1 ((r : ℕ) + 1)
          · have hr_lt := r.isLt; have hu_hi := (mem_Icc.mp hu).2
            obtain ⟨K_R, hK_R_pos, hIH_R⟩ := ih (ν' - (r : ℕ)) (by omega) (ψ^[u] j)
              (fun s hs ↦ by
                rw [← Function.iterate_add_apply]; exact hj_cons (s + u) (by omega))
              (fun s hs ↦ by
                rw [← Function.iterate_add_apply]; exact hj_stab (s + u) (by omega))
              (fun s hs ↦ by rw [← Function.iterate_add_apply]; exact hj_sub (s + u) (by omega))
            refine ⟨K_R, hK_R_pos, fun _ n hn l hl k hk f hf ↦ ?_⟩
            rw [show (ν' - (r : ℕ)) + 1 = ν' + 1 - (r : ℕ) by omega] at hIH_R
            exact hIH_R hn hl hk f hf
          · exact ⟨1, zero_lt_one, fun h ↦ absurd h hu⟩
        obtain ⟨K_first, hK_first_pos, hfirst_bound⟩ := first_scale_sum_mem_and_norm_le
          hT hP0 hPadd hH2 (fun s hs ↦ hj_stab s (by omega)) hK_top_pos hIH_top
        obtain ⟨K_sec, hK_sec_nn, hsec_bound⟩ := second_bilinear_sum_mem_and_norm_le
          hT hα hP0 hPadd hH2 (fun s hs ↦ hj_stab s (by omega)) hdiff_fin hrem_fin
        refine ⟨K_first + K_sec, add_pos_of_pos_of_nonneg hK_first_pos hK_sec_nn,
          fun n hn l hl m hm f hf ↦ ?_⟩
        have hh_nn : 0 ≤ gridTimeStep T n l := gridTimeStep_nonneg hT.le n l
        have hh1_nn : 0 ≤ gridTimeStep T n (l + 1) := gridTimeStep_nonneg hT.le n (l + 1)
        have hP_step : P (gridTimeStep T n l) = P (gridTimeStep T n (l + 1)) ^ n := by
          rw [← semigroup_pow hP0 hPadd hh1_nn n, mul_gridTimeStep_succ T hn l]
        have hS_anti : Antitone fun s : Fin (ν' + 3) ↦ S (ψ^[(s : ℕ)] j) :=
          Fin.antitone_iff_succ_le.mpr fun t ↦ by
            simpa [Function.iterate_succ_apply'] using hj_sub t (by have := t.isLt; omega)
        have hf_all : ∀ s ≤ ν' + 2, f ∈ S (ψ^[s] j) := fun s hs ↦
          hS_anti (a := ⟨s, by omega⟩) (b := ⟨ν' + 2, by omega⟩) (by simpa using hs)
            (hf (ν' + 2) (mem_Icc.mpr ⟨by omega, by omega⟩))
        obtain ⟨hterm1_mem, hterm1_le⟩ := hfirst_bound hn hl hm f hf_all
        obtain ⟨hterm2_mem, hterm2_le⟩ := hsec_bound hn hl hm f hf_all
        rw [show ν'.succ + 1 = ν' + 2 by omega, show l + ν'.succ = l + ν' + 1 by omega,
          semigroup_pow hP0 hPadd hh_nn m, sub_boostedStepOp_add_two_eq (Q n)
            (P (gridTimeStep T n l)) (P (gridTimeStep T n (l + 1))) n ν' l m hP_step,
          LinearMap.add_apply]
        exact (IsSubspaceSeminorm.add_le (S := S j) (p := p j) hterm1_mem hterm2_mem).trans
          ((add_le_add hterm1_le hterm2_le).trans_eq (by ring))
  obtain ⟨μ, rfl⟩ := Nat.exists_eq_add_of_le hν
  have h1 : 1 + μ = μ + 1 := by omega
  obtain ⟨K, hK_pos, hK⟩ := hmain μ i (by rwa [← h1]) (by rwa [← h1]) (by rwa [← h1])
  refine ⟨K, hK_pos, fun n hn l hl m hm f hf ↦ ?_⟩
  rw [h1, show l + (μ + 1) - 1 = l + μ by omega]
  rw [h1] at hf; exact hK hn hl hm f hf

/-- Horizon-level Alfonsi–Bally convergence rate: under the hypotheses of
`alfonsi_bally_boostedStepOp_bound`, there exists $C > 0$ such that
$p_i((P_T - \widehat{\mathcal{P}}^{\nu, n}(Q_n)) f) \le C (\sum_{s=1}^\nu p_{\psi^s(i)}(f))
(n^{-\nu})^\alpha$ for all $n \ge 1$ and $f \in \bigcap_{s=1}^\nu S_{\psi^s(i)}$. -/
theorem alfonsi_bally_randomGridBoostedOp_convergence {S : I → Submodule ℝ F}
    {p : I → F → ℝ} [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I}
    {ψ : I → I} {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν : ℕ} (hν : 1 ≤ ν) {i : I}
    (hi_cons : ∀ s < ν, ψ^[s] i ∈ A_cons) (hi_stab : ∀ s ≤ ν, ψ^[s] i ∈ A_stab)
    (hsub : ∀ s < ν, S (ψ (ψ^[s] i)) ≤ S (ψ^[s] i)) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ (f : F), (∀ s ∈ Icc 1 ν, f ∈ S (ψ^[s] i)) →
        p i ((P T - randomGridBoostedOp (Q n) n ν) f) ≤
          C * (∑ s ∈ Icc 1 ν, p (ψ^[s] i) f) * (((n : ℝ) ^ ν)⁻¹) ^ α := by
  obtain ⟨K, hK_pos, hK⟩ :=
    alfonsi_bally_boostedStepOp_bound hT hα hP0 hPadd hH1 hH2 hν hi_cons hi_stab hsub
  refine ⟨K * T, by positivity, fun n hn f hf ↦ ?_⟩
  have hb := hK hn le_rfl le_rfl f hf
  rw [show (n : ℝ) * gridTimeStep T n 1 = T by simpa using pow_mul_gridTimeStep T hn 1,
    show 1 + ν - 1 = ν by omega, ← randomGridBoostedOp_def] at hb
  exact hb.trans_eq (by ring)

/-- Single-seminorm horizon-level Alfonsi–Bally convergence bound under seminorm dominance
$p_{\psi^s(i)} \le M_s \, p_{\psi(\psi^s(i))}$ on $S_{\psi(\psi^s(i))}$ for $0 \le s < \nu$. -/
theorem alfonsi_bally_randomGridBoostedOp_single_seminorm {S : I → Submodule ℝ F}
    {p : I → F → ℝ} [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I}
    {ψ : I → I} {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν : ℕ} (hν : 1 ≤ ν) {i : I}
    (hi_cons : ∀ s < ν, ψ^[s] i ∈ A_cons) (hi_stab : ∀ s ≤ ν, ψ^[s] i ∈ A_stab)
    (hsub : ∀ s < ν, S (ψ (ψ^[s] i)) ≤ S (ψ^[s] i))
    (hdom : ∀ s < ν, ∃ M > 0,
      ∀ g ∈ S (ψ (ψ^[s] i)), p (ψ^[s] i) g ≤ M * p (ψ (ψ^[s] i)) g) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f ∈ S (ψ^[ν] i),
      p i ((P T - randomGridBoostedOp (Q n) n ν) f) ≤
        C * p (ψ^[ν] i) f * (((n : ℝ) ^ ν)⁻¹) ^ α := by
  have hstep_dom : ∀ (k s : ℕ), s + k ≤ ν → ∃ M > 0,
      ∀ f ∈ S (ψ^[s + k] i),
        f ∈ S (ψ^[s] i) ∧ p (ψ^[s] i) f ≤ M * p (ψ^[s + k] i) f := by
    intro k
    induction k with
    | zero => exact fun s _ ↦ ⟨1, zero_lt_one, fun f hf ↦ ⟨by simpa using hf, by simp⟩⟩
    | succ k ih =>
      intro s hsk
      obtain ⟨M₁, hM₁_pos, hdom_s⟩ := hdom s (by omega)
      obtain ⟨M₂, hM₂_pos, hdom_k⟩ := ih (s + 1) (by omega)
      refine ⟨M₁ * M₂, by positivity, fun f hf ↦ ?_⟩
      rw [show s + (k + 1) = (s + 1) + k by omega] at hf ⊢
      obtain ⟨hf_s1, hle_k⟩ := hdom_k f hf
      rw [Function.iterate_succ_apply'] at hf_s1
      refine ⟨hsub s (by omega) hf_s1, (hdom_s f hf_s1).trans ?_⟩
      rw [← Function.iterate_succ_apply' ψ s]
      exact (mul_le_mul_of_nonneg_left hle_k hM₁_pos.le).trans_eq (by ring)
  obtain ⟨C₀, hC₀_pos, hsum_bound⟩ :=
    alfonsi_bally_randomGridBoostedOp_convergence hT hα hP0 hPadd hH1 hH2 hν hi_cons hi_stab hsub
  have hdom_s : ∀ s : ℕ, ∃ M > 0, s ∈ Icc 1 ν →
      ∀ f ∈ S (ψ^[ν] i),
        f ∈ S (ψ^[s] i) ∧ p (ψ^[s] i) f ≤ M * p (ψ^[ν] i) f := fun s ↦ by
    by_cases hs : s ∈ Icc 1 ν
    · obtain ⟨M, hM_pos, hM⟩ := hstep_dom (ν - s) s (by have := (mem_Icc.mp hs).2; omega)
      refine ⟨M, hM_pos, fun _ f hf ↦ ?_⟩
      rw [show s + (ν - s) = ν by have := (mem_Icc.mp hs).2; omega] at hM
      exact hM f hf
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hs⟩
  choose M_dom hM_dom_pos hM_dom_bound using hdom_s
  let M_tot : ℝ := ∑ s ∈ Icc 1 ν, M_dom s
  have hM_tot_pos : 0 < M_tot := sum_pos (fun s _ ↦ hM_dom_pos s) (nonempty_Icc.mpr hν)
  refine ⟨C₀ * M_tot, by positivity, fun n hn f hf ↦ ?_⟩
  have hsum_le : ∑ s ∈ Icc 1 ν, p (ψ^[s] i) f ≤ M_tot * p (ψ^[ν] i) f := by
    dsimp only [M_tot]; rw [sum_mul]; exact sum_le_sum fun s hs ↦ (hM_dom_bound s hs f hf).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (hsum_bound hn f fun s hs ↦ (hM_dom_bound s hs f hf).1).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le)
      (by positivity)).trans_eq (by ring))

/-- Integer weak-order specialization ($\alpha = q \in \mathbb{N}$, $q \ge 1$) of
`alfonsi_bally_randomGridBoostedOp_single_seminorm`, yielding global rate $O(n^{-\nu q})$. -/
theorem alfonsi_bally_randomGridBoostedOp_natCast {S : I → Submodule ℝ F} {p : I → F → ℝ}
    [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I} {ψ : I → I} {T : ℝ}
    (hT : 0 < T) {q : ℕ} (hq : 1 ≤ q) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T (q : ℝ) P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν : ℕ} (hν : 1 ≤ ν) {i : I}
    (hi_cons : ∀ s < ν, ψ^[s] i ∈ A_cons) (hi_stab : ∀ s ≤ ν, ψ^[s] i ∈ A_stab)
    (hsub : ∀ s < ν, S (ψ (ψ^[s] i)) ≤ S (ψ^[s] i))
    (hdom : ∀ s < ν, ∃ M > 0,
      ∀ g ∈ S (ψ (ψ^[s] i)), p (ψ^[s] i) g ≤ M * p (ψ (ψ^[s] i)) g) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f ∈ S (ψ^[ν] i),
      p i ((P T - randomGridBoostedOp (Q n) n ν) f) ≤
        C * p (ψ^[ν] i) f * ((n : ℝ) ^ (ν * q))⁻¹ := by
  obtain ⟨C, hC_pos, hbound⟩ := alfonsi_bally_randomGridBoostedOp_single_seminorm
    hT (Nat.cast_pos.mpr hq) hP0 hPadd hH1 hH2 hν hi_cons hi_stab hsub hdom
  refine ⟨C, hC_pos, fun n hn f hf ↦ ?_⟩
  have hb := hbound hn f hf
  rwa [Real.rpow_natCast, inv_pow, ← pow_mul] at hb

/-- Asymptotic seminorm convergence of the Alfonsi–Bally random-grid boosted operator: under the
hypotheses of `alfonsi_bally_randomGridBoostedOp_convergence`, the $p_i$-seminorm error
$p_i((P_T - \widehat{\mathcal{P}}^{\nu, n}(Q_n)) f)$ tends to $0$ as $n \to \infty$ for every
$f \in \bigcap_{s=1}^\nu S_{\psi^s(i)}$. -/
theorem tendsto_randomGridBoostedOp_seminorm_zero {S : I → Submodule ℝ F}
    {p : I → F → ℝ} [∀ j, IsSubspaceSeminorm (S j) (p j)] {A_cons A_stab : Set I}
    {ψ : I → I} {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} (hP0 : P 0 = 1)
    (hPadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (hH1 : HasRandomGridConsistency S p A_cons ψ T α P Q)
    (hH2 : HasRandomGridStability S p A_stab T P Q) {ν : ℕ} (hν : 1 ≤ ν) {i : I}
    (hi_cons : ∀ s < ν, ψ^[s] i ∈ A_cons) (hi_stab : ∀ s ≤ ν, ψ^[s] i ∈ A_stab)
    (hsub : ∀ s < ν, S (ψ (ψ^[s] i)) ≤ S (ψ^[s] i))
    {f : F} (hf : ∀ s ∈ Icc 1 ν, f ∈ S (ψ^[s] i)) :
    Filter.Tendsto (fun n ↦ p i ((P T - randomGridBoostedOp (Q n) n ν) f))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ :=
    alfonsi_bally_randomGridBoostedOp_convergence hT hα hP0 hPadd hH1 hH2 hν hi_cons hi_stab hsub
  obtain ⟨hPi, hQi, _, _, _⟩ := hasRandomGridStability_iff.mp hH2 i (hi_stab 0 (by omega))
  have hf0 : f ∈ S i := by
    have hf1 : f ∈ S (ψ i) := by simpa using hf 1 (mem_Icc.mpr ⟨le_rfl, hν⟩)
    exact (by simpa using hsub 0 (by omega) : S (ψ i) ≤ S i) hf1
  have hnonneg : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ p i ((P T - randomGridBoostedOp (Q n) n ν) f) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hmem : (P T - randomGridBoostedOp (Q n) n ν) f ∈ S i := by
      rw [LinearMap.sub_apply]
      exact (S i).sub_mem (hPi hT.le le_rfl f hf0)
        (randomGridBoostedOp_mem_submodule (hQi hn) n hν hf0)
    exact IsSubspaceSeminorm.norm_nonneg (p i) hmem
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      p i ((P T - randomGridBoostedOp (Q n) n ν) f) ≤
        C * (∑ s ∈ Icc 1 ν, p (ψ^[s] i) f) * (((n : ℝ) ^ ν)⁻¹) ^ α := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hbound hn f hf
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ν)⁻¹) ^ α) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ν)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by omega : ν ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ α) (nhds 0) (nhds ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα.le).tendsto 0
    rw [Real.zero_rpow hα.ne'] at hrpow
    exact hrpow.comp hinv
  have htop : Filter.Tendsto
      (fun n : ℕ ↦ C * (∑ s ∈ Icc 1 ν, p (ψ^[s] i) f) * (((n : ℝ) ^ ν)⁻¹) ^ α)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul (C * ∑ s ∈ Icc 1 ν, p (ψ^[s] i) f)
  exact squeeze_zero' hnonneg hle htop

end ConvergenceRate

/-- Boosted explicit Euler $O(n^{-\nu})$ convergence on any normed real vector space $E$:
for $a \in \mathbb{R}$, $T > 0$, and boosting order $\nu \ge 1$, there exists $C > 0$ such that
$\|e^{a T} f - \widehat{\mathcal{P}}^{\nu, n}(Q^{\mathrm{Euler}}_{a, T, n}) f\|_E \le C \, \|f\|_E
\, n^{-\nu}$ for all $n \ge 1$ and $f \in E$. -/
theorem norm_expSemigroupOp_sub_randomGridBoostedOp_eulerStepOp_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {T : ℝ} (hT : 0 < T)
    {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ f : E,
      ‖expSemigroupOp a T f - randomGridBoostedOp (eulerStepOp a T n) n ν f‖ ≤
        C * ‖f‖ * ((n : ℝ) ^ ν)⁻¹ := by
  have hH1 := hasRandomGridConsistency_expSemigroupOp_eulerStepOp (E := E) a hT
  have hH2 := hasRandomGridStability_expSemigroupOp_eulerStepOp (E := E) a hT
  obtain ⟨C, hC_pos, hbound⟩ :=
    alfonsi_bally_randomGridBoostedOp_natCast
      (S := fun _ : ℕ ↦ (⊤ : Submodule ℝ E)) (p := fun _ : ℕ ↦ (Norm.norm : E → ℝ))
      (A_cons := Set.univ) (A_stab := Set.univ) (ψ := fun k ↦ k + 1) (q := 1) (i := 0)
      hT le_rfl (expSemigroupOp_zero a) (fun s t _ _ ↦ expSemigroupOp_add a s t)
      (by rw [Nat.cast_one]; exact hH1) hH2 hν (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ ⟨1, zero_lt_one, fun g _ ↦ by simp⟩)
  exact ⟨C, hC_pos, fun n hn f ↦ by simpa [LinearMap.sub_apply] using hbound hn f trivial⟩

/-- Norm convergence of boosted explicit Euler approximations on any normed real vector space $E$:
for $a \in \mathbb{R}$, $T > 0$, boosting order $\nu \ge 1$, and $f \in E$,
$\widehat{\mathcal{P}}^{\nu, n}(Q^{\mathrm{Euler}}_{a, T, n}) f \to e^{a T} f$ as $n \to \infty$. -/
theorem tendsto_randomGridBoostedOp_eulerStepOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {T : ℝ} (hT : 0 < T)
    {ν : ℕ} (hν : 1 ≤ ν) (f : E) :
    Filter.Tendsto (fun n ↦ randomGridBoostedOp (eulerStepOp a T n) n ν f)
      Filter.atTop (nhds (expSemigroupOp a T f)) := by
  obtain ⟨C, _, hbound⟩ :=
    norm_expSemigroupOp_sub_randomGridBoostedOp_eulerStepOp_le (E := E) a hT hν
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      ‖randomGridBoostedOp (eulerStepOp a T n) n ν f - expSemigroupOp a T f‖ ≤
        C * ‖f‖ * ((n : ℝ) ^ ν)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_sub_rev]
    exact hbound hn f
  have htop : Filter.Tendsto (fun n : ℕ ↦ C * ‖f‖ * ((n : ℝ) ^ ν)⁻¹) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ν)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by omega : ν ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [mul_zero] using hinv.const_mul (C * ‖f‖)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle htop

end ProbabilityTheory
