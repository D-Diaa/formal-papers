module

public import PaperLib.NumericalAnalysis.OptimalRecovery.DictionaryGeometry

/-!
# Collective and Worst-Case Orthogonal Matching Pursuit for Subspaces

Convergence rates, perturbation stability, unconditional convergence, warm-started finite-step
threshold attainment, and concrete witnesses for weak Collective OMP and weak Worst-Case OMP
in arbitrary real Hilbert spaces (without finite-dimensionality on `V`).

## Main declarations

- `OptimalRecovery.IsCollectiveOMPSeqFrom`, `OptimalRecovery.isCollectiveOMPSeqFrom_def`,
  `OptimalRecovery.IsCollectiveOMPSeq`, `OptimalRecovery.isCollectiveOMPSeq_def`,
  `OptimalRecovery.exists_isCollectiveOMPSeqFrom`, `OptimalRecovery.exists_isCollectiveOMPSeq`,
  `OptimalRecovery.exists_isCollectiveOMPSeqFrom_of_isCompact`,
  `OptimalRecovery.exists_isCollectiveOMPSeq_of_isCompact`,
  `OptimalRecovery.ompResidual_collectiveOMPFrom_step_le`,
  `OptimalRecovery.ompResidual_collectiveOMPFrom_le`,
  `OptimalRecovery.ompResidual_collectiveOMP_le`,
  `OptimalRecovery.ompResidual_collectiveOMPFrom_perturbation_le`,
  `OptimalRecovery.ompResidual_collectiveOMP_perturbation_le`,
  `OptimalRecovery.tendsto_ompResidual_collectiveOMPFrom_zero`,
  `OptimalRecovery.tendsto_ompResidual_collectiveOMP_zero`,
  `OptimalRecovery.tendsto_infSupCos_collectiveOMP_one`,
  `OptimalRecovery.exists_ompSubspace_infSupCos_ge`.
- `OptimalRecovery.IsWorstCaseOMPSeqFrom`, `OptimalRecovery.isWorstCaseOMPSeqFrom_def`,
  `OptimalRecovery.IsWorstCaseOMPSeq`, `OptimalRecovery.isWorstCaseOMPSeq_def`,
  `OptimalRecovery.exists_isWorstCaseOMPSeqFrom`, `OptimalRecovery.exists_isWorstCaseOMPSeq`,
  `OptimalRecovery.exists_isWorstCaseOMPSeqFrom_of_isCompact`,
  `OptimalRecovery.exists_isWorstCaseOMPSeq_of_isCompact`,
  `OptimalRecovery.ompResidual_worstCaseOMPFrom_le`,
  `OptimalRecovery.ompResidual_worstCaseOMP_le`,
  `OptimalRecovery.ompResidual_worstCaseOMPFrom_perturbation_le`,
  `OptimalRecovery.ompResidual_worstCaseOMP_perturbation_le`,
  `OptimalRecovery.tendsto_ompResidual_worstCaseOMPFrom_zero`,
  `OptimalRecovery.tendsto_ompResidual_worstCaseOMP_zero`,
  `OptimalRecovery.tendsto_infSupCos_worstCaseOMP_one`,
  `OptimalRecovery.collectiveOMP_finTwo_witness`.

## References

- P. Binev, A. Cohen, O. Mula, and J. Nichols, "Greedy algorithms for optimal measurements
  selection in state estimation using reduced models", *SIAM/ASA J. Uncertainty Quantification*
  6(3):1101–1126, 2018.
- R. A. DeVore and V. N. Temlyakov, "Some remarks on greedy algorithms", *Adv. Comput. Math.*
  5(1):173–187, 1996.
- A. R. Barron, A. Cohen, W. Dahmen, and R. A. DeVore, "Approximation and learning by greedy
  algorithms", *Ann. Statist.* 36(1):64–94, 2008.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace OptimalRecovery

/-! ### Shared greedy projection drop and recurrence rates -/

section GreedyRecurrence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma ompResidual_sup_span_singleton_le {n : ℕ} (Φ : Fin n → V)
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] {d : V}
    [(W ⊔ (ℝ ∙ d)).HasOrthogonalProjection] (hd : ‖d‖ ≤ 1) :
    ompResidual Φ (W ⊔ (ℝ ∙ d)) ≤
      ompResidual Φ W - ∑ i : Fin n, ⟪Φ i - W.starProjection (Φ i), d⟫_ℝ ^ 2 := by
  rw [ompResidual_def, ompResidual_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set g := Φ i - W.starProjection (Φ i)
  let cand : V := W.starProjection (Φ i) + ⟪g, d⟫_ℝ • d
  have hcand_mem : cand ∈ W ⊔ (ℝ ∙ d) :=
    Submodule.add_mem_sup (W.starProjection_apply_mem (Φ i))
      (Submodule.mem_span_singleton.mpr ⟨⟪g, d⟫_ℝ, rfl⟩)
  have hmin : ‖Φ i - (W ⊔ (ℝ ∙ d)).starProjection (Φ i)‖ ≤ ‖Φ i - cand‖ := by
    rw [← (W ⊔ (ℝ ∙ d)).starProjection_orthogonal_val]
    have heq : (W ⊔ (ℝ ∙ d))ᗮ.starProjection (Φ i) =
        (W ⊔ (ℝ ∙ d))ᗮ.starProjection (Φ i - cand) := by
      rw [map_sub, ((W ⊔ (ℝ ∙ d))ᗮ.starProjection_apply_eq_zero_iff).mpr
        ((W ⊔ (ℝ ∙ d)).le_orthogonal_orthogonal hcand_mem), sub_zero]
    rw [heq]; exact (W ⊔ (ℝ ∙ d))ᗮ.norm_starProjection_apply_le _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have hcand_sq : ‖Φ i - cand‖ ^ 2 = ‖g‖ ^ 2 - 2 * ⟪g, ⟪g, d⟫_ℝ • d⟫_ℝ + ‖⟪g, d⟫_ℝ • d‖ ^ 2 := by
    rw [show Φ i - cand = g - ⟪g, d⟫_ℝ • d from by dsimp only [cand, g]; abel, norm_sub_sq_real]
  rw [hcand_sq, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have hd2 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
  nlinarith [sq_nonneg ⟪g, d⟫_ℝ]

private lemma rec_rate_le {r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr_nonneg : ∀ k, 0 ≤ r k) (hr_anti : ∀ k, r (k + 1) ≤ r k)
    (hr0 : r 0 ≤ C) (hstep : ∀ k, r k ^ 2 ≤ C * (r k - r (k + 1))) (m : ℕ) :
    r m ≤ C * ((m : ℝ) + 1)⁻¹ := by
  have hanti : Antitone r := antitone_nat_of_succ_le hr_anti
  rcases hC.eq_or_lt with rfl | hC_pos
  · exact ((hanti (Nat.zero_le m)).trans hr0).trans (by simp)
  by_cases hrm0 : r m = 0
  · rw [hrm0]; positivity
  have hrm_pos : 0 < r m := (hr_nonneg m).lt_of_ne' hrm0
  have hrk_pos : ∀ k ≤ m, 0 < r k := fun k hk ↦ hrm_pos.trans_le (hanti hk)
  have htel : ∀ k ∈ Finset.range m, C⁻¹ ≤ (r (k + 1))⁻¹ - (r k)⁻¹ := fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk0 : 0 < r k := hrk_pos k hk_lt.le
    have hk1 : 0 < r (k + 1) := hrk_pos (k + 1) hk_lt
    have hmul : r k * r (k + 1) ≤ C * (r k - r (k + 1)) :=
      (mul_le_mul_of_nonneg_left (hr_anti k) hk0.le).trans (by simpa [sq] using hstep k)
    have hdiff : (r (k + 1))⁻¹ - (r k)⁻¹ = (r k - r (k + 1)) / (r k * r (k + 1)) := by field_simp
    rw [hdiff, inv_eq_one_div, div_le_div_iff₀ hC_pos (mul_pos hk0 hk1)]
    linarith
  have hsum := Finset.sum_le_sum htel
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun k ↦ (r k)⁻¹) m] at hsum
  have h0_inv : C⁻¹ ≤ (r 0)⁻¹ := inv_anti₀ (hrk_pos 0 (Nat.zero_le m)) hr0
  have htot : ((m : ℝ) + 1) * C⁻¹ ≤ (r m)⁻¹ := by linarith
  have hinv := inv_anti₀ (show 0 < ((m : ℝ) + 1) * C⁻¹ by positivity) htot
  rw [inv_inv, mul_inv, inv_inv, mul_comm] at hinv; exact hinv

private lemma perturbed_rec_rate_le {r y S : ℕ → ℝ} {N M δ κ : ℝ}
    (hr_anti : ∀ k, r (k + 1) ≤ r k) (hy_nonneg : ∀ k, 0 ≤ y k)
    (hN : 1 ≤ N) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (hry : ∀ k, r k ≤ N * y k ^ 2)
    (hdrop : ∀ k, r (k + 1) ≤ r k - κ ^ 2 * S k ^ 2)
    (hdual : ∀ k, y k ^ 2 ≤ y k * δ + M * S k) {m : ℕ} (hm : 1 ≤ m) :
    r m ≤ 4 * (N ^ 2 * M ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ + N ^ 2 * δ ^ 2 := by
  have hN_le_sq : N ≤ N ^ 2 := by nlinarith
  let b : ℕ → ℝ := fun k ↦ max (r k - N ^ 2 * δ ^ 2) 0
  have hb_anti : Antitone b := fun _ _ hij ↦
    max_le_max_right 0 (sub_le_sub_right (antitone_nat_of_succ_le hr_anti hij) _)
  have hb1 : b 1 ≤ N ^ 2 * M ^ 2 / κ ^ 2 := by
    refine max_le ?_ (by positivity)
    by_cases hyδ : y 0 ≤ δ
    · have hy2 : y 0 ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (hy_nonneg 0) hyδ 2
      have hr1 : r 1 ≤ N ^ 2 * δ ^ 2 := (hr_anti 0).trans ((hry 0).trans (by nlinarith))
      linarith [show 0 ≤ N ^ 2 * M ^ 2 / κ ^ 2 by positivity]
    · push Not at hyδ
      have hprod_pos : 0 < y 0 * (y 0 - δ) := mul_pos (hδ.trans_lt hyδ) (sub_pos.mpr hyδ)
      have hMS0 : y 0 * (y 0 - δ) ≤ M * S 0 := by linarith [hdual 0]
      have hM_pos : 0 < M := by
        rcases hM.eq_or_lt with rfl | hpos
        · exfalso; linarith
        · exact hpos
      let A : ℝ := (κ / M) * (y 0 * (y 0 - δ))
      let B : ℝ := N * M / κ
      have hAB : A * B = N * y 0 * (y 0 - δ) := by dsimp only [A, B]; field_simp
      have hamgm : 2 * (N * y 0 * (y 0 - δ)) ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have hA_le : A ≤ κ * S 0 := by
        dsimp only [A]; rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; nlinarith [hMS0]
      have hA2 : A ^ 2 ≤ κ ^ 2 * S 0 ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by dsimp only [A]; positivity) hA_le 2
      have hquad : N * y 0 ^ 2 - N ^ 2 * δ ^ 2 ≤ 2 * (N * y 0 * (y 0 - δ)) := by
        have h1 : N * y 0 ^ 2 - N ^ 2 * δ ^ 2 ≤ N * (y 0 ^ 2 - δ ^ 2) := by nlinarith
        have h2 : y 0 ^ 2 - δ ^ 2 ≤ 2 * y 0 * (y 0 - δ) := by nlinarith [sq_nonneg (y 0 - δ)]
        nlinarith
      have hr1 := (hdrop 0).trans (sub_le_sub_right (hry 0) _)
      have hB2 : B ^ 2 = N ^ 2 * M ^ 2 / κ ^ 2 := by dsimp only [B]; ring
      linarith
  by_cases hbm_pos : 0 < b m
  · have hb1_pos : 0 < b 1 := hbm_pos.trans_le (hb_anti hm)
    let C₄ : ℝ := 4 * (N ^ 2 * M ^ 2 / κ ^ 2)
    have hC₄_pos : 0 < C₄ := by
      rcases hM.eq_or_lt with rfl | hpos
      · exfalso; simp at hb1; linarith
      · dsimp only [C₄]; positivity
    have htel : ∀ j ∈ Finset.range (m - 1), C₄⁻¹ ≤ (b (j + 2))⁻¹ - (b (j + 1))⁻¹ := fun j hj ↦ by
      have hj_lt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
      let k := j + 1
      have hk2_pos : 0 < b (k + 1) := hbm_pos.trans_le (hb_anti hj_lt)
      have hk1_pos : 0 < b k := hk2_pos.trans_le (hb_anti (Nat.le_succ k))
      have hbk_eq : b k = r k - N ^ 2 * δ ^ 2 := max_eq_left (by
        by_contra! hle; rw [show b k = 0 from max_eq_right hle.le] at hk1_pos; linarith)
      have hbk1_eq : b (k + 1) = r (k + 1) - N ^ 2 * δ ^ 2 := max_eq_left (by
        by_contra! hle; rw [show b (k + 1) = 0 from max_eq_right hle.le] at hk2_pos; linarith)
      have hdrop_b : κ ^ 2 * S k ^ 2 ≤ b k - b (k + 1) := by linarith [hdrop k]
      have hyoung : y k ^ 2 - δ ^ 2 ≤ 2 * M * S k := by linarith [hdual k, sq_nonneg (y k - δ)]
      have hbk_le : b k ≤ 2 * N * M * S k := by rw [hbk_eq]; nlinarith [hry k]
      have hbk_sq : b k ^ 2 ≤ 4 * N ^ 2 * M ^ 2 * S k ^ 2 := by
        have hsq := pow_le_pow_left₀ hk1_pos.le hbk_le 2
        linarith [show (2 * N * M * S k) ^ 2 = 4 * N ^ 2 * M ^ 2 * S k ^ 2 by ring]
      have hstep_b : b k * b (k + 1) ≤ C₄ * (b k - b (k + 1)) := by
        have h1 : b k * b (k + 1) ≤ b k ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_left (hb_anti (Nat.le_succ k)) hk1_pos.le
        have h2 : C₄ * (κ ^ 2 * S k ^ 2) = 4 * N ^ 2 * M ^ 2 * S k ^ 2 := by
          dsimp only [C₄]; field_simp
        linarith [mul_le_mul_of_nonneg_left hdrop_b hC₄_pos.le]
      have hdiff : (b (k + 1))⁻¹ - (b k)⁻¹ = (b k - b (k + 1)) / (b k * b (k + 1)) := by field_simp
      change C₄⁻¹ ≤ (b (k + 1))⁻¹ - (b k)⁻¹
      rw [hdiff, inv_eq_one_div, div_le_div_iff₀ hC₄_pos (mul_pos hk1_pos hk2_pos)]; linarith
    have hsum := Finset.sum_le_sum htel
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun j ↦ (b (j + 1))⁻¹) (m - 1), Nat.sub_add_cancel hm] at hsum
    have hb1_inv : 4 * C₄⁻¹ ≤ (b 1)⁻¹ := by
      have hinv := inv_anti₀ hb1_pos (show b 1 ≤ C₄ / 4 by dsimp only [C₄]; linarith)
      have heq : (C₄ / 4)⁻¹ = 4 * C₄⁻¹ := by field_simp
      linarith
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; norm_num
    rw [hm_cast] at hsum
    have hsum' : ((m : ℝ) - 1) * C₄⁻¹ ≤ (b m)⁻¹ - (b 1)⁻¹ := hsum
    have htot : ((m : ℝ) + 1) * C₄⁻¹ ≤ (b m)⁻¹ := by
      have hC_pos : 0 < C₄⁻¹ := inv_pos.mpr hC₄_pos
      have h1 : ((m : ℝ) + 1) * C₄⁻¹ = ((m : ℝ) - 1) * C₄⁻¹ + 2 * C₄⁻¹ := by ring
      linarith
    have hinv := inv_anti₀ (show 0 < ((m : ℝ) + 1) * C₄⁻¹ by positivity) htot
    rw [inv_inv, mul_inv, inv_inv, mul_comm] at hinv
    linarith [le_max_left (r m - N ^ 2 * δ ^ 2) 0]
  · push Not at hbm_pos
    have hpos_term : 0 ≤ 4 * (N ^ 2 * M ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ := by positivity
    linarith [le_max_left (r m - N ^ 2 * δ ^ 2) 0]

end GreedyRecurrence

/-! ### Weak Collective OMP: rates, perturbation stability, and convergence -/

section CollectiveOMP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Warm-started `κ`-weak Collective OMP sequence for `(D, U, W₀)`
(Binev, Cohen, Mula, and Nichols, 2018; DeVore and Temlyakov, 1996). -/
def IsCollectiveOMPSeqFrom (D : Set V) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] (κ : ℝ) (ω : ℕ → V) : Prop :=
  ∀ k : ℕ, ω k ∈ D ∧
    κ * sSup ((fun d : V ↦ ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ≤
      ‖U.starProjection (ω k - (ompSubspace W₀ ω k).starProjection (ω k))‖

/-- Definitional unfolding of `OptimalRecovery.IsCollectiveOMPSeqFrom`. -/
theorem isCollectiveOMPSeqFrom_def (D : Set V) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] (κ : ℝ) (ω : ℕ → V) :
    IsCollectiveOMPSeqFrom D U W₀ κ ω =
      (∀ k : ℕ, ω k ∈ D ∧
        κ * sSup ((fun d : V ↦
          ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ≤
          ‖U.starProjection (ω k - (ompSubspace W₀ ω k).starProjection (ω k))‖) := rfl

/-- Cold-started `κ`-weak Collective OMP sequence for `(D, U)` starting from `⊥`
(Binev, Cohen, Mula, and Nichols, 2018). -/
def IsCollectiveOMPSeq (D : Set V) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (κ : ℝ) (ω : ℕ → V) : Prop :=
  ∀ k : ℕ, ω k ∈ D ∧
    κ * sSup ((fun d : V ↦ ‖U.starProjection (d - (ompSpan ω k).starProjection d)‖) '' D) ≤
      ‖U.starProjection (ω k - (ompSpan ω k).starProjection (ω k))‖

/-- Definitional unfolding of `OptimalRecovery.IsCollectiveOMPSeq`. -/
theorem isCollectiveOMPSeq_def (D : Set V) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (κ : ℝ) (ω : ℕ → V) :
    IsCollectiveOMPSeq D U κ ω =
      (∀ k : ℕ, ω k ∈ D ∧
        κ * sSup ((fun d : V ↦ ‖U.starProjection (d - (ompSpan ω k).starProjection d)‖) '' D) ≤
          ‖U.starProjection (ω k - (ompSpan ω k).starProjection (ω k))‖) := rfl

@[simp, grind =]
theorem isCollectiveOMPSeqFrom_bot_iff (D : Set V) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (κ : ℝ) (ω : ℕ → V) :
    IsCollectiveOMPSeqFrom D U ⊥ κ ω ↔ IsCollectiveOMPSeq D U κ ω := by
  simp [isCollectiveOMPSeqFrom_def, isCollectiveOMPSeq_def]

private lemma bddAbove_collectiveOMP_image {D : Set V} (hbdd : Bornology.IsBounded D)
    (U W : Submodule ℝ V) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    BddAbove ((fun d : V ↦ ‖U.starProjection (d - W.starProjection d)‖) '' D) := by
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  refine ⟨R, ?_⟩; rintro _ ⟨d, hd, rfl⟩
  calc ‖U.starProjection (d - W.starProjection d)‖
      ≤ ‖d - W.starProjection d‖ := U.norm_starProjection_apply_le _
    _ = ‖Wᗮ.starProjection d‖ := by rw [W.starProjection_orthogonal_val]
    _ ≤ R := (Wᗮ.norm_starProjection_apply_le d).trans (hR d hd)

/-- Existence of a warm-started `κ`-weak Collective OMP sequence for any nonempty bounded
dictionary `D` and any weakness factor `κ < 1`. -/
theorem exists_isCollectiveOMPSeqFrom {D : Set V} (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded D) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] {κ : ℝ} (hκ : κ < 1) :
    ∃ ω : ℕ → V, IsCollectiveOMPSeqFrom D U W₀ κ ω := by
  classical
  have hDne' : D.Nonempty := hDne
  obtain ⟨d₀, hd₀⟩ := hDne'
  let step : (k : ℕ) → ((j : ℕ) → j < k → V) → V := fun k prev ↦
    let ω_tmp : ℕ → V := fun j ↦ if hj : j < k then prev j hj else d₀
    let Wk := ompSubspace W₀ ω_tmp k
    let f : V → ℝ := fun d ↦ ‖U.starProjection (d - Wk.starProjection d)‖
    if h : ∃ d ∈ D, κ * sSup (f '' D) ≤ f d then Classical.choose h else d₀
  let ω : ℕ → V := WellFounded.fix (C := fun _ ↦ V) Nat.lt_wfRel.wf step
  refine ⟨ω, fun k ↦ ?_⟩
  have hfix : ω k = step k (fun j _ ↦ ω j) := WellFounded.fix_eq Nat.lt_wfRel.wf step k
  let ω_tmp : ℕ → V := fun j ↦ if j < k then ω j else d₀
  have hcongr : ompSubspace W₀ ω_tmp k = ompSubspace W₀ ω k :=
    ompSubspace_congr W₀ fun j hj ↦ by simp [ω_tmp, hj]
  let Wk := ompSubspace W₀ ω k
  let f : V → ℝ := fun d ↦ ‖U.starProjection (d - Wk.starProjection d)‖
  let S : ℝ := sSup (f '' D)
  have hSbdd : BddAbove (f '' D) := bddAbove_collectiveOMP_image hbdd U Wk
  have hex : ∃ d ∈ D, κ * S ≤ f d := by
    have hS0 : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    rcases hS0.eq_or_lt with hS_eq | hS_pos
    · refine ⟨d₀, hd₀, ?_⟩; rw [← hS_eq, mul_zero]; exact norm_nonneg _
    · have hfne : (f '' D).Nonempty := ⟨f d₀, d₀, hd₀, rfl⟩
      obtain ⟨_, ⟨d, hdD, rfl⟩, hd_gt⟩ :=
        exists_lt_of_lt_csSup hfne (by nlinarith : κ * S < S)
      exact ⟨d, hdD, hd_gt.le⟩
  have hstep_eq : step k (fun j _ ↦ ω j) = Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f, S] using hex) := by
    dsimp only [step]
    simp only [show (fun j ↦ if _ : j < k then ω j else d₀) = ω_tmp from rfl, hcongr]
    rw [dite_eq_left (by simpa only [ω_tmp, hcongr, Wk, f, S] using hex)]
  rw [hfix, hstep_eq]; exact Classical.choose_spec hex

/-- Existence of a cold-started `κ`-weak Collective OMP sequence for any nonempty bounded
dictionary `D` and `κ < 1`. -/
theorem exists_isCollectiveOMPSeq {D : Set V} (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded D) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    {κ : ℝ} (hκ : κ < 1) :
    ∃ ω : ℕ → V, IsCollectiveOMPSeq D U κ ω := by
  obtain ⟨ω, h⟩ := exists_isCollectiveOMPSeqFrom hDne hbdd U ⊥ hκ
  exact ⟨ω, (isCollectiveOMPSeqFrom_bot_iff D U κ ω).mp h⟩

/-- Existence of a pure (`κ = 1`) warm-started Collective OMP sequence when `D` is nonempty and
compact. -/
theorem exists_isCollectiveOMPSeqFrom_of_isCompact {D : Set V} (hDne : D.Nonempty)
    (hcomp : IsCompact D) (U : Submodule ℝ V) [U.HasOrthogonalProjection]
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] :
    ∃ ω : ℕ → V, IsCollectiveOMPSeqFrom D U W₀ 1 ω := by
  classical
  obtain ⟨d₀, hd₀⟩ := hDne
  let step : (k : ℕ) → ((j : ℕ) → j < k → V) → V := fun k prev ↦
    let ω_tmp : ℕ → V := fun j ↦ if hj : j < k then prev j hj else d₀
    let Wk := ompSubspace W₀ ω_tmp k
    let f : V → ℝ := fun d ↦ ‖U.starProjection (d - Wk.starProjection d)‖
    if h : ∃ d ∈ D, sSup (f '' D) ≤ f d then Classical.choose h else d₀
  let ω : ℕ → V := WellFounded.fix (C := fun _ ↦ V) Nat.lt_wfRel.wf step
  refine ⟨ω, fun k ↦ ?_⟩
  have hfix : ω k = step k (fun j _ ↦ ω j) := WellFounded.fix_eq Nat.lt_wfRel.wf step k
  let ω_tmp : ℕ → V := fun j ↦ if j < k then ω j else d₀
  have hcongr : ompSubspace W₀ ω_tmp k = ompSubspace W₀ ω k :=
    ompSubspace_congr W₀ fun j hj ↦ by simp [ω_tmp, hj]
  let Wk := ompSubspace W₀ ω k
  let f : V → ℝ := fun d ↦ ‖U.starProjection (d - Wk.starProjection d)‖
  have hf_cont : Continuous f :=
    (U.starProjection.comp (ContinuousLinearMap.id ℝ V - Wk.starProjection)).continuous.norm
  have hDne' : D.Nonempty := ⟨d₀, hd₀⟩
  obtain ⟨d_max, hd_maxD, hd_max⟩ := hcomp.exists_isMaxOn hDne' hf_cont.continuousOn
  have hex : ∃ d ∈ D, sSup (f '' D) ≤ f d :=
    ⟨d_max, hd_maxD, csSup_le ⟨f d₀, d₀, hd₀, rfl⟩ fun _ ⟨d, hd, hr⟩ ↦ hr ▸ hd_max hd⟩
  have hstep_eq : step k (fun j _ ↦ ω j) = Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f] using hex) := by
    dsimp only [step]
    simp only [show (fun j ↦ if _ : j < k then ω j else d₀) = ω_tmp from rfl, hcongr]
    rw [dite_eq_left (by simpa only [ω_tmp, hcongr, Wk, f] using hex)]
  rw [hfix, hstep_eq, one_mul]; exact Classical.choose_spec hex

/-- Existence of a pure (`κ = 1`) cold-started Collective OMP sequence when `D` is nonempty and
compact. -/
theorem exists_isCollectiveOMPSeq_of_isCompact {D : Set V} (hDne : D.Nonempty)
    (hcomp : IsCompact D) (U : Submodule ℝ V) [U.HasOrthogonalProjection] :
    ∃ ω : ℕ → V, IsCollectiveOMPSeq D U 1 ω := by
  obtain ⟨ω, h⟩ := exists_isCollectiveOMPSeqFrom_of_isCompact hDne hcomp U ⊥
  exact ⟨ω, (isCollectiveOMPSeqFrom_bot_iff D U 1 ω).mp h⟩

/-- **Monotone one-step Hilbert–Schmidt residual drop** for warm-started weak Collective OMP. -/
theorem ompResidual_collectiveOMPFrom_step_le {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U W₀ : Submodule ℝ V} [U.HasOrthogonalProjection] [W₀.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeqFrom D U W₀ κ ω) (k : ℕ) :
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω (k + 1)) ≤
      ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω k) -
        κ ^ 2 * sSup ((fun d : V ↦
          ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2 := by
  let Wk := ompSubspace W₀ ω k
  have h1 : ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω (k + 1)) ≤
      ompResidual (fun i ↦ (bU i : V)) Wk -
        ‖U.starProjection (ω k - Wk.starProjection (ω k))‖ ^ 2 := by
    let Wk1 := Wk ⊔ (ℝ ∙ ω k)
    have hsucc_eq : ompSubspace W₀ ω (k + 1) = Wk1 := ompSubspace_succ W₀ ω k
    have : Wk1.HasOrthogonalProjection := inferInstance
    have hsucc := ompResidual_sup_span_singleton_le (fun i ↦ (bU i : V)) Wk (hD (ω k) (hOMP k).1)
    rw [← sum_inner_sub_starProjection_sq bU (ω k)]
    convert hsucc using 2
  have hS0 : 0 ≤ sSup ((fun d : V ↦ ‖U.starProjection (d - Wk.starProjection d)‖) '' D) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hsq : (κ * sSup ((fun d : V ↦ ‖U.starProjection (d - Wk.starProjection d)‖) '' D)) ^ 2 ≤
      ‖U.starProjection (ω k - Wk.starProjection (ω k))‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hκ₀ hS0) (hOMP k).2 2
  rw [mul_pow] at hsq; linarith

private lemma collectiveOMP_duality_bound [CompleteSpace V] {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U W : Submodule ℝ V} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {Ψ : Fin n → V} (hfin : dictL1Norm D Ψ < ⊤) :
    ompResidual (fun i ↦ (bU i : V)) W ≤
      √(ompResidual (fun i ↦ (bU i : V)) W) * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) +
        (dictL1Norm D Ψ).toReal *
          sSup ((fun d : V ↦ ‖U.starProjection (d - W.starProjection d)‖) '' D) := by
  let g : Fin n → V := fun i ↦ (bU i : V) - W.starProjection (bU i : V)
  set r := ompResidual (fun i ↦ (bU i : V)) W
  set δ := √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2)
  set S := sSup ((fun d : V ↦ ‖U.starProjection (d - W.starProjection d)‖) '' D)
  have hS0 : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hSbdd : BddAbove ((fun d : V ↦ ‖U.starProjection (d - W.starProjection d)‖) '' D) :=
    bddAbove_collectiveOMP_image (isBounded_iff_forall_norm_le.mpr ⟨1, hD⟩) U W
  have hr_split : r = ∑ i : Fin n, ⟪g i, (bU i : V) - Ψ i⟫_ℝ + ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ := by
    rw [← Finset.sum_add_distrib]; dsimp only [r]; rw [ompResidual_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : ⟪g i, W.starProjection (bU i : V)⟫_ℝ = 0 :=
      W.starProjection_inner_eq_zero _ _ (W.starProjection_apply_mem _)
    calc ‖g i‖ ^ 2 = ⟪g i, g i⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪g i, (bU i : V)⟫_ℝ - ⟪g i, W.starProjection (bU i : V)⟫_ℝ := inner_sub_right _ _ _
      _ = ⟪g i, (bU i : V) - Ψ i⟫_ℝ + ⟪g i, Ψ i⟫_ℝ := by
            rw [horth, sub_zero, ← inner_add_right, sub_add_cancel]
  have herr : ∑ i : Fin n, ⟪g i, (bU i : V) - Ψ i⟫_ℝ ≤ √r * δ := by
    calc ∑ i : Fin n, ⟪g i, (bU i : V) - Ψ i⟫_ℝ
        ≤ ∑ i : Fin n, |‖g i‖| * |‖(bU i : V) - Ψ i‖| :=
            Finset.sum_le_sum fun i _ ↦ (real_inner_le_norm _ _).trans <| by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      _ ≤ √(∑ i : Fin n, ‖g i‖ ^ 2) * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) :=
            cs_finset Finset.univ (fun i ↦ ‖g i‖) (fun i ↦ ‖(bU i : V) - Ψ i‖)
      _ = √r * δ := rfl
  have hdict : ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ ≤ (dictL1Norm D Ψ).toReal * S :=
    sum_inner_dictL1_le hD hfin g hS0 fun d hd ↦ by
      rw [sum_inner_sub_starProjection_sq bU d, Real.sqrt_sq (norm_nonneg _)]
      exact le_csSup hSbdd ⟨d, hd, rfl⟩
  linarith

/-- **Exact $\ell^1(\mathcal{D})$ convergence rate for warm-started weak Collective OMP**
(Binev, Cohen, Mula, and Nichols, 2018; DeVore and Temlyakov, 1996). -/
theorem ompResidual_collectiveOMPFrom_le [CompleteSpace V] {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U W₀ : Submodule ℝ V} [U.HasOrthogonalProjection] [W₀.HasOrthogonalProjection]
    [Module.Finite ℝ U] (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeqFrom D U W₀ κ ω)
    (hfin : subspaceDictNorm D U < ⊤) (m : ℕ) :
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) ≤
      ((subspaceDictNorm D U).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ := by
  set Φ : Fin n → V := fun i ↦ (bU i : V)
  have hfinΦ : dictL1Norm D Φ < ⊤ := (dictL1Norm_orthonormalBasis_eq hD bU).symm ▸ hfin
  have hdict_eq : (dictL1Norm D Φ).toReal = (subspaceDictNorm D U).toReal := by
    rw [dictL1Norm_orthonormalBasis_eq hD bU]
  set r : ℕ → ℝ := fun k ↦ ompResidual Φ (ompSubspace W₀ ω k)
  set M : ℝ := (subspaceDictNorm D U).toReal
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ ompResidual_nonneg Φ _
  have hr_anti : ∀ k, r (k + 1) ≤ r k := fun k ↦
    ompResidual_anti Φ (ompSubspace_mono W₀ ω (Nat.le_succ k))
  have hr0 : r 0 ≤ M ^ 2 / κ ^ 2 := by
    have hM2 : (∑ i : Fin n, ‖Φ i‖ ^ 2) ≤ M ^ 2 := by
      have hsqrt := sqrt_sum_norm_sq_le_dictL1Norm hD hfinΦ; rw [hdict_eq] at hsqrt
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hr0_le : r 0 ≤ ∑ i : Fin n, ‖Φ i‖ ^ 2 := by
      simpa [r] using ompResidual_anti Φ (bot_le : ⊥ ≤ ompSubspace W₀ ω 0)
    have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
    have hle : M ^ 2 ≤ M ^ 2 / κ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hκ₀)]; nlinarith [sq_nonneg M]
    exact hr0_le.trans (hM2.trans hle)
  have hstep : ∀ k, r k ^ 2 ≤ (M ^ 2 / κ ^ 2) * (r k - r (k + 1)) := fun k ↦ by
    have hdrop := ompResidual_collectiveOMPFrom_step_le hD bU hκ₀.le hOMP k
    have hdual := collectiveOMP_duality_bound hD bU (W := ompSubspace W₀ ω k) hfinΦ
    simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero,
      mul_zero, zero_add, hdict_eq] at hdual
    have hrk_sq := pow_le_pow_left₀ (hr_nonneg k) hdual 2
    rw [mul_pow] at hrk_sq
    have hdiff : κ ^ 2 * sSup ((fun d : V ↦
        ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2 ≤
        r k - r (k + 1) := by linarith
    have hmul : (M ^ 2 / κ ^ 2) * (κ ^ 2 * sSup ((fun d : V ↦
        ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2) =
        M ^ 2 * sSup ((fun d : V ↦
          ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2 := by
      field_simp
    calc r k ^ 2 ≤ M ^ 2 * sSup ((fun d : V ↦
          ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2 := hrk_sq
      _ = (M ^ 2 / κ ^ 2) * (κ ^ 2 * sSup ((fun d : V ↦
          ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D) ^ 2) := hmul.symm
      _ ≤ (M ^ 2 / κ ^ 2) * (r k - r (k + 1)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
  exact rec_rate_le (div_nonneg (sq_nonneg _) (sq_nonneg _)) hr_nonneg hr_anti hr0 hstep m

/-- **Exact $\ell^1(\mathcal{D})$ convergence rate for cold-started weak Collective OMP**
(Binev, Cohen, Mula, and Nichols, 2018). -/
theorem ompResidual_collectiveOMP_le [CompleteSpace V] {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U : Submodule ℝ V} [U.HasOrthogonalProjection] [Module.Finite ℝ U]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeq D U κ ω)
    (hfin : subspaceDictNorm D U < ⊤) (m : ℕ) :
    ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m) ≤
      ((subspaceDictNorm D U).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ := by
  have h := ompResidual_collectiveOMPFrom_le hD bU hκ₀ hκ₁
    ((isCollectiveOMPSeqFrom_bot_iff D U κ ω).mpr hOMP) hfin m
  simpa only [ompSubspace_bot] using h

/-- **Perturbation bound for warm-started weak Collective OMP**: for any `Ψ : Fin n → V` with
`dictL1Norm D Ψ < ⊤` and `m ≥ 1`, `ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m)` is at
most `4 * ((dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ + ∑ i, ‖(bU i : V) - Ψ i‖ ^ 2`
(Binev, Cohen, Mula, and Nichols, 2018; Barron, Cohen, Dahmen, and DeVore, 2008). -/
theorem ompResidual_collectiveOMPFrom_perturbation_le [CompleteSpace V] {D : Set V}
    (hD : ∀ d ∈ D, ‖d‖ ≤ 1) {n : ℕ} {U W₀ : Submodule ℝ V} [U.HasOrthogonalProjection]
    [W₀.HasOrthogonalProjection] (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeqFrom D U W₀ κ ω) {Ψ : Fin n → V}
    (hfin : dictL1Norm D Ψ < ⊤) {m : ℕ} (hm : 1 ≤ m) :
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) ≤
      4 * ((dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ +
        ∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2 := by
  set Φ : Fin n → V := fun i ↦ (bU i : V)
  set r : ℕ → ℝ := fun k ↦ ompResidual Φ (ompSubspace W₀ ω k)
  set y : ℕ → ℝ := fun k ↦ √(r k)
  set S : ℕ → ℝ := fun k ↦
    sSup ((fun d : V ↦ ‖U.starProjection (d - (ompSubspace W₀ ω k).starProjection d)‖) '' D)
  set δ : ℝ := √(∑ i : Fin n, ‖Φ i - Ψ i‖ ^ 2)
  have hδ2 : δ ^ 2 = ∑ i : Fin n, ‖Φ i - Ψ i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := perturbed_rec_rate_le (r := r) (y := y) (S := S) (N := 1)
    (M := (dictL1Norm D Ψ).toReal) (δ := δ) (κ := κ)
    (fun k ↦ ompResidual_anti Φ (ompSubspace_mono W₀ ω (Nat.le_succ k)))
    (fun k ↦ Real.sqrt_nonneg _) le_rfl ENNReal.toReal_nonneg (Real.sqrt_nonneg _) hκ₀
    (fun k ↦ by dsimp only [y]; rw [Real.sq_sqrt (ompResidual_nonneg Φ _), one_mul])
    (fun k ↦ ompResidual_collectiveOMPFrom_step_le hD bU hκ₀.le hOMP k)
    (fun k ↦ by
      have hd := collectiveOMP_duality_bound hD bU (W := ompSubspace W₀ ω k) hfin
      dsimp only [y, S, δ, r]; rwa [Real.sq_sqrt (ompResidual_nonneg Φ _)]) hm
  simpa [one_pow, one_mul, hδ2] using h

/-- **Perturbation bound for cold-started weak Collective OMP** (Binev, Cohen, Mula, and Nichols,
2018; Barron, Cohen, Dahmen, and DeVore, 2008). -/
theorem ompResidual_collectiveOMP_perturbation_le [CompleteSpace V] {D : Set V}
    (hD : ∀ d ∈ D, ‖d‖ ≤ 1) {n : ℕ} {U : Submodule ℝ V} [U.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeq D U κ ω) {Ψ : Fin n → V}
    (hfin : dictL1Norm D Ψ < ⊤) {m : ℕ} (hm : 1 ≤ m) :
    ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m) ≤
      4 * ((dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ +
        ∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2 := by
  have h := ompResidual_collectiveOMPFrom_perturbation_le hD bU hκ₀
    ((isCollectiveOMPSeqFrom_bot_iff D U κ ω).mpr hOMP) hfin hm
  simpa only [ompSubspace_bot] using h

/-- **Unconditional convergence of warm-started weak Collective OMP**: for any complete unit-norm
dictionary `D` in a Hilbert space `V`, any `κ > 0`, and any warm-started sequence
`IsCollectiveOMPSeqFrom D U W₀ κ ω`, the Hilbert–Schmidt residual converges to `0`. -/
theorem tendsto_ompResidual_collectiveOMPFrom_zero [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {n : ℕ} {U W₀ : Submodule ℝ V} [U.HasOrthogonalProjection]
    [W₀.HasOrthogonalProjection] (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeqFrom D U W₀ κ ω) :
    Filter.Tendsto (fun m ↦ ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hn : n = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    have h0 : ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) = 0 := by
      simp [ompResidual_def, hn]
    simpa [h0, dist_zero_right] using hε
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let δ : ℝ := √(ε / (2 * n))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have happrox : ∀ i : Fin n, ∃ ψ ∈ Submodule.span ℝ D, ‖(bU i : V) - ψ‖ < δ := fun i ↦ by
    obtain ⟨ψ, hψ, hdist⟩ := Metric.mem_closure_iff.mp (hD.2 (bU i : V)) δ hδ_pos
    exact ⟨ψ, hψ, by simpa [dist_eq_norm] using hdist⟩
  choose ψ hψ_mem hψ_norm using happrox
  have hfin : dictL1Norm D ψ < ⊤ := dictL1Norm_lt_top_of_mem_span hψ_mem
  have hsum_le : ∑ i : Fin n, ‖(bU i : V) - ψ i‖ ^ 2 ≤ ε / 2 := by
    have hδ2 : δ ^ 2 = ε / (2 * (n : ℝ)) := Real.sq_sqrt (by positivity)
    calc ∑ i : Fin n, ‖(bU i : V) - ψ i‖ ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hψ_norm i).le 2
      _ = (n : ℝ) * (ε / (2 * n)) := by simp [hδ2]
      _ = ε / 2 := by field_simp
  let C : ℝ := 4 * ((dictL1Norm D ψ).toReal ^ 2 / κ ^ 2)
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 M).trans hm
  have hmM : (M : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right 1 M).trans hm)
  have hpert := ompResidual_collectiveOMPFrom_perturbation_le (fun d hd ↦ hD.norm_le_one hd)
    bU hκ₀ hOMP hfin hm1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ompResidual_nonneg _ _)]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases hC0.eq_or_lt with hC0_eq | hC_pos
  · have hC_zero : C * ((m : ℝ) + 1)⁻¹ = 0 := by rw [← hC0_eq, zero_mul]
    linarith [hpert, hsum_le, hC_zero]
  · have hgt : 2 * C / ε < (m : ℝ) + 1 := hM.trans_le (by linarith)
    have hC_lt : C * ((m : ℝ) + 1)⁻¹ < ε / 2 := by
      rw [mul_inv_lt_iff₀ hm1_pos]; linarith [(div_lt_iff₀ hε).mp hgt]
    linarith

/-- **Unconditional convergence of cold-started weak Collective OMP** (Binev, Cohen, Mula, and
Nichols, 2018). -/
theorem tendsto_ompResidual_collectiveOMP_zero [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {n : ℕ} {U : Submodule ℝ V} [U.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {ω : ℕ → V} (hOMP : IsCollectiveOMPSeq D U κ ω) :
    Filter.Tendsto (fun m ↦ ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m))
      Filter.atTop (nhds 0) := by
  have h := tendsto_ompResidual_collectiveOMPFrom_zero hD bU hκ₀
    ((isCollectiveOMPSeqFrom_bot_iff D U κ ω).mpr hOMP)
  simpa only [ompSubspace_bot] using h

/-- **Unconditional inf–sup convergence of cold-started weak Collective OMP**:
`Filter.Tendsto (fun m ↦ U.infSupCos (ompSpan ω m)) Filter.atTop (nhds 1)`. -/
theorem tendsto_infSupCos_collectiveOMP_one [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {U : Submodule ℝ V} [Module.Finite ℝ U]
    {κ : ℝ} (hκ₀ : 0 < κ) {ω : ℕ → V} (hOMP : IsCollectiveOMPSeq D U κ ω) :
    Filter.Tendsto (fun m ↦ U.infSupCos (ompSpan ω m)) Filter.atTop (nhds 1) := by
  let bU := stdOrthonormalBasis ℝ U
  have hres := tendsto_ompResidual_collectiveOMP_zero hD bU hκ₀ hOMP
  have hsin_sq : Filter.Tendsto (fun m ↦ U.subspaceAngleSin (ompSpan ω m) ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
      (fun _ ↦ sq_nonneg _) (fun m ↦ subspaceAngleSin_sq_le_ompResidual bU (ompSpan ω m))
  have hsqrt : Filter.Tendsto (fun m ↦ √(1 - U.subspaceAngleSin (ompSpan ω m) ^ 2))
      Filter.atTop (nhds √(1 - 0)) := (tendsto_const_nhds.sub hsin_sq).sqrt
  simpa [Submodule.infSupCos_eq_sqrt_one_sub_subspaceAngleSin_sq] using hsqrt

/-- **Warm-started finite-step threshold attainment**: starting from any `W₀ ≤ V` admitting an
orthogonal projection, any finite-dimensional `U ≤ V`, complete unit-norm dictionary `D`,
`κ ∈ (0, 1)`, and target threshold `βstar < 1` admit finitely many dictionary vectors
`ω : Fin m → V` in `D` such that `βstar ≤ U.infSupCos (W₀ ⊔ Submodule.span ℝ (Set.range ω))`. -/
theorem exists_ompSubspace_infSupCos_ge [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {U : Submodule ℝ V} [Module.Finite ℝ U]
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection]
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) {βstar : ℝ} (hβ : βstar < 1) :
    ∃ (m : ℕ) (ω : Fin m → V), (∀ j, ω j ∈ D) ∧
      βstar ≤ U.infSupCos (W₀ ⊔ Submodule.span ℝ (Set.range ω)) := by
  by_cases hV_triv : Subsingleton V
  · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_⟩
    have hU : U = ⊥ := eq_bot_iff.mpr fun x _ ↦ Subsingleton.elim x 0
    rw [hU, Submodule.infSupCos_bot]; exact hβ.le
  rw [not_subsingleton_iff_nontrivial] at hV_triv
  obtain ⟨ω, hOMP⟩ := exists_isCollectiveOMPSeqFrom hD.nonempty
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun d hd ↦ hD.norm_le_one hd⟩) U W₀ hκ₁
  let bU := stdOrthonormalBasis ℝ U
  have hres := tendsto_ompResidual_collectiveOMPFrom_zero hD bU hκ₀ hOMP
  let γ : ℝ := max βstar 0
  have hγ0 : 0 ≤ γ := le_max_right _ _
  have h1γ : 0 < 1 - γ ^ 2 := by
    have hγ1 : γ < 1 := max_lt hβ zero_lt_one; nlinarith
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hres (1 - γ ^ 2) h1γ
  have hres_m : ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) ≤ 1 - γ ^ 2 := by
    have hm' := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ompResidual_nonneg _ _)] at hm'
    exact hm'.le
  let ω' : Fin m → V := fun j ↦ ω j.1
  have hrange : Set.range ω' = ω '' Set.Iio m := by
    ext x; simp only [Set.mem_range, ω', Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, hkx⟩⟩
  have hsub_eq : W₀ ⊔ Submodule.span ℝ (Set.range ω') = ompSubspace W₀ ω m := by
    rw [ompSubspace_def, hrange]
  have hcos : γ ≤ U.infSupCos (ompSubspace W₀ ω m) :=
    ompResidual_le_iff_infSupCos bU (ompSubspace W₀ ω m) hγ0 hres_m
  refine ⟨m, ω', fun j ↦ (hOMP j.1).1, (le_max_left βstar 0).trans ?_⟩
  have heq_cos : U.infSupCos (W₀ ⊔ Submodule.span ℝ (Set.range ω')) =
      U.infSupCos (ompSubspace W₀ ω m) := by
    have : (W₀ ⊔ Submodule.span ℝ (Set.range ω')).HasOrthogonalProjection := by
      rw [hsub_eq]; infer_instance
    congr 1
  exact heq_cos ▸ hcos

end CollectiveOMP

/-! ### Weak Worst-Case OMP: rates, perturbation stability, and convergence -/

section WorstCaseOMP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Warm-started `κ`-weak Worst-Case OMP sequence for `(D, U, W₀)` with worst-captured unit
vectors `v : ℕ → V` (Binev, Cohen, Mula, and Nichols, 2018). -/
def IsWorstCaseOMPSeqFrom (D : Set V) (U : Submodule ℝ V) (W₀ : Submodule ℝ V)
    [W₀.HasOrthogonalProjection] (κ : ℝ) (v : ℕ → V) (ω : ℕ → V) : Prop :=
  ∀ k : ℕ, v k ∈ U ∧ ‖v k‖ = 1 ∧
    ‖v k - (ompSubspace W₀ ω k).starProjection (v k)‖ =
      U.subspaceAngleSin (ompSubspace W₀ ω k) ∧
    ω k ∈ D ∧
    κ * sSup ((fun d : V ↦ |⟪v k - (ompSubspace W₀ ω k).starProjection (v k), d⟫_ℝ|) '' D) ≤
      |⟪v k - (ompSubspace W₀ ω k).starProjection (v k), ω k⟫_ℝ|

/-- Definitional unfolding of `OptimalRecovery.IsWorstCaseOMPSeqFrom`. -/
theorem isWorstCaseOMPSeqFrom_def (D : Set V) (U : Submodule ℝ V) (W₀ : Submodule ℝ V)
    [W₀.HasOrthogonalProjection] (κ : ℝ) (v : ℕ → V) (ω : ℕ → V) :
    IsWorstCaseOMPSeqFrom D U W₀ κ v ω =
      (∀ k : ℕ, v k ∈ U ∧ ‖v k‖ = 1 ∧
        ‖v k - (ompSubspace W₀ ω k).starProjection (v k)‖ =
          U.subspaceAngleSin (ompSubspace W₀ ω k) ∧
        ω k ∈ D ∧
        κ * sSup ((fun d : V ↦
          |⟪v k - (ompSubspace W₀ ω k).starProjection (v k), d⟫_ℝ|) '' D) ≤
          |⟪v k - (ompSubspace W₀ ω k).starProjection (v k), ω k⟫_ℝ|) := rfl

/-- Cold-started `κ`-weak Worst-Case OMP sequence for `(D, U)` starting from `⊥`
(Binev, Cohen, Mula, and Nichols, 2018). -/
def IsWorstCaseOMPSeq (D : Set V) (U : Submodule ℝ V) (κ : ℝ) (v : ℕ → V) (ω : ℕ → V) : Prop :=
  ∀ k : ℕ, v k ∈ U ∧ ‖v k‖ = 1 ∧
    ‖v k - (ompSpan ω k).starProjection (v k)‖ = U.subspaceAngleSin (ompSpan ω k) ∧
    ω k ∈ D ∧
    κ * sSup ((fun d : V ↦ |⟪v k - (ompSpan ω k).starProjection (v k), d⟫_ℝ|) '' D) ≤
      |⟪v k - (ompSpan ω k).starProjection (v k), ω k⟫_ℝ|

/-- Definitional unfolding of `OptimalRecovery.IsWorstCaseOMPSeq`. -/
theorem isWorstCaseOMPSeq_def (D : Set V) (U : Submodule ℝ V) (κ : ℝ) (v : ℕ → V)
    (ω : ℕ → V) :
    IsWorstCaseOMPSeq D U κ v ω =
      (∀ k : ℕ, v k ∈ U ∧ ‖v k‖ = 1 ∧
        ‖v k - (ompSpan ω k).starProjection (v k)‖ = U.subspaceAngleSin (ompSpan ω k) ∧
        ω k ∈ D ∧
        κ * sSup ((fun d : V ↦ |⟪v k - (ompSpan ω k).starProjection (v k), d⟫_ℝ|) '' D) ≤
          |⟪v k - (ompSpan ω k).starProjection (v k), ω k⟫_ℝ|) := rfl

@[simp, grind =]
theorem isWorstCaseOMPSeqFrom_bot_iff (D : Set V) (U : Submodule ℝ V) (κ : ℝ) (v : ℕ → V)
    (ω : ℕ → V) :
    IsWorstCaseOMPSeqFrom D U ⊥ κ v ω ↔ IsWorstCaseOMPSeq D U κ v ω := by
  simp [isWorstCaseOMPSeqFrom_def, isWorstCaseOMPSeq_def]

/-- Existence of a warm-started `κ`-weak Worst-Case OMP sequence for any nonempty bounded
dictionary `D`, any nontrivial finite-dimensional `U`, and any `κ < 1`. -/
theorem exists_isWorstCaseOMPSeqFrom {D : Set V} (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded D) {U : Submodule ℝ V} [Module.Finite ℝ U] (hU : U ≠ ⊥)
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] {κ : ℝ} (hκ : κ < 1) :
    ∃ (v : ℕ → V) (ω : ℕ → V), IsWorstCaseOMPSeqFrom D U W₀ κ v ω := by
  classical
  obtain ⟨d₀, hd₀⟩ := hDne
  let step : (k : ℕ) → ((j : ℕ) → j < k → V × V) → V × V := fun k prev ↦
    let ω_tmp : ℕ → V := fun j ↦ if hj : j < k then (prev j hj).2 else d₀
    let Wk := ompSubspace W₀ ω_tmp k
    let vk := Classical.choose
      (exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin Wk hU)
    let f : V → ℝ := fun d ↦ |⟪vk - Wk.starProjection vk, d⟫_ℝ|
    (vk, if h : ∃ d ∈ D, κ * sSup (f '' D) ≤ f d then Classical.choose h else d₀)
  let seq : ℕ → V × V := WellFounded.fix (C := fun _ ↦ V × V) Nat.lt_wfRel.wf step
  let v : ℕ → V := fun k ↦ (seq k).1
  let ω : ℕ → V := fun k ↦ (seq k).2
  refine ⟨v, ω, fun k ↦ ?_⟩
  have hfix : seq k = step k (fun j _ ↦ seq j) := WellFounded.fix_eq Nat.lt_wfRel.wf step k
  let ω_tmp : ℕ → V := fun j ↦ if j < k then ω j else d₀
  have hcongr : ompSubspace W₀ ω_tmp k = ompSubspace W₀ ω k :=
    ompSubspace_congr W₀ fun j hj ↦ by simp [ω_tmp, ω, hj]
  let Wk := ompSubspace W₀ ω k
  have hv_ex := exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin Wk hU
  let vk := Classical.choose hv_ex
  have hvk_spec := Classical.choose_spec hv_ex
  let f : V → ℝ := fun d ↦ |⟪vk - Wk.starProjection vk, d⟫_ℝ|
  let T : ℝ := sSup (f '' D)
  have hTbdd : BddAbove (f '' D) := by
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    refine ⟨‖vk - Wk.starProjection vk‖ * R, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hR d hd) (norm_nonneg _))
  have hω_ex : ∃ d ∈ D, κ * T ≤ f d := by
    have hT0 : 0 ≤ T := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    rcases hT0.eq_or_lt with hT_eq | hT_pos
    · refine ⟨d₀, hd₀, ?_⟩; rw [← hT_eq, mul_zero]; exact abs_nonneg _
    · have hfne : (f '' D).Nonempty := ⟨f d₀, d₀, hd₀, rfl⟩
      obtain ⟨_, ⟨d, hdD, rfl⟩, hd_gt⟩ :=
        exists_lt_of_lt_csSup hfne (by nlinarith : κ * T < T)
      exact ⟨d, hdD, hd_gt.le⟩
  have hstep_eq : step k (fun j _ ↦ seq j) = (vk, Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f, T] using hω_ex)) := by
    dsimp only [step]
    simp only [show (fun j ↦ if _ : j < k then (seq j).2 else d₀) = ω_tmp from rfl, hcongr]
    ext1
    · rfl
    · rw [dite_eq_left (by simpa only [ω_tmp, hcongr, Wk, f, T] using hω_ex)]
  have hv_eq : v k = vk := by dsimp only [v]; rw [hfix, hstep_eq]
  have hω_eq : ω k = Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f, T] using hω_ex) := by dsimp only [ω]; rw [hfix, hstep_eq]
  rw [hv_eq, hω_eq]
  exact ⟨hvk_spec.1, hvk_spec.2.1, hvk_spec.2.2, (Classical.choose_spec hω_ex).1,
    (Classical.choose_spec hω_ex).2⟩

/-- Existence of a cold-started `κ`-weak Worst-Case OMP sequence for any nonempty bounded
dictionary `D`, nontrivial finite-dimensional `U`, and `κ < 1`. -/
theorem exists_isWorstCaseOMPSeq {D : Set V} (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded D) {U : Submodule ℝ V} [Module.Finite ℝ U] (hU : U ≠ ⊥)
    {κ : ℝ} (hκ : κ < 1) :
    ∃ (v : ℕ → V) (ω : ℕ → V), IsWorstCaseOMPSeq D U κ v ω := by
  obtain ⟨v, ω, h⟩ := exists_isWorstCaseOMPSeqFrom hDne hbdd hU ⊥ hκ
  exact ⟨v, ω, (isWorstCaseOMPSeqFrom_bot_iff D U κ v ω).mp h⟩

/-- Existence of a pure (`κ = 1`) warm-started Worst-Case OMP sequence when `D` is nonempty and
compact. -/
theorem exists_isWorstCaseOMPSeqFrom_of_isCompact {D : Set V} (hDne : D.Nonempty)
    (hcomp : IsCompact D) {U : Submodule ℝ V} [Module.Finite ℝ U] (hU : U ≠ ⊥)
    (W₀ : Submodule ℝ V) [W₀.HasOrthogonalProjection] :
    ∃ (v : ℕ → V) (ω : ℕ → V), IsWorstCaseOMPSeqFrom D U W₀ 1 v ω := by
  classical
  obtain ⟨d₀, hd₀⟩ := hDne
  let step : (k : ℕ) → ((j : ℕ) → j < k → V × V) → V × V := fun k prev ↦
    let ω_tmp : ℕ → V := fun j ↦ if hj : j < k then (prev j hj).2 else d₀
    let Wk := ompSubspace W₀ ω_tmp k
    let vk := Classical.choose
      (exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin Wk hU)
    let f : V → ℝ := fun d ↦ |⟪vk - Wk.starProjection vk, d⟫_ℝ|
    (vk, if h : ∃ d ∈ D, sSup (f '' D) ≤ f d then Classical.choose h else d₀)
  let seq : ℕ → V × V := WellFounded.fix (C := fun _ ↦ V × V) Nat.lt_wfRel.wf step
  let v : ℕ → V := fun k ↦ (seq k).1
  let ω : ℕ → V := fun k ↦ (seq k).2
  refine ⟨v, ω, fun k ↦ ?_⟩
  have hfix : seq k = step k (fun j _ ↦ seq j) := WellFounded.fix_eq Nat.lt_wfRel.wf step k
  let ω_tmp : ℕ → V := fun j ↦ if j < k then ω j else d₀
  have hcongr : ompSubspace W₀ ω_tmp k = ompSubspace W₀ ω k :=
    ompSubspace_congr W₀ fun j hj ↦ by simp [ω_tmp, ω, hj]
  let Wk := ompSubspace W₀ ω k
  have hv_ex := exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin Wk hU
  let vk := Classical.choose hv_ex
  have hvk_spec := Classical.choose_spec hv_ex
  let f : V → ℝ := fun d ↦ |⟪vk - Wk.starProjection vk, d⟫_ℝ|
  have hf_cont : Continuous f := (continuous_const.inner continuous_id).abs
  have hDne' : D.Nonempty := ⟨d₀, hd₀⟩
  obtain ⟨d_max, hd_maxD, hd_max⟩ := hcomp.exists_isMaxOn hDne' hf_cont.continuousOn
  have hω_ex : ∃ d ∈ D, sSup (f '' D) ≤ f d :=
    ⟨d_max, hd_maxD, csSup_le ⟨f d₀, d₀, hd₀, rfl⟩ fun _ ⟨d, hd, hr⟩ ↦ hr ▸ hd_max hd⟩
  have hstep_eq : step k (fun j _ ↦ seq j) = (vk, Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f] using hω_ex)) := by
    dsimp only [step]
    simp only [show (fun j ↦ if _ : j < k then (seq j).2 else d₀) = ω_tmp from rfl, hcongr]
    ext1
    · rfl
    · rw [dite_eq_left (by simpa only [ω_tmp, hcongr, Wk, f] using hω_ex)]
  have hv_eq : v k = vk := by dsimp only [v]; rw [hfix, hstep_eq]
  have hω_eq : ω k = Classical.choose (by
      simpa only [ω_tmp, hcongr, Wk, f] using hω_ex) := by dsimp only [ω]; rw [hfix, hstep_eq]
  rw [hv_eq, hω_eq, one_mul]
  exact ⟨hvk_spec.1, hvk_spec.2.1, hvk_spec.2.2, (Classical.choose_spec hω_ex).1,
    (Classical.choose_spec hω_ex).2⟩

/-- Existence of a pure (`κ = 1`) cold-started Worst-Case OMP sequence when `D` is nonempty and
compact. -/
theorem exists_isWorstCaseOMPSeq_of_isCompact {D : Set V} (hDne : D.Nonempty)
    (hcomp : IsCompact D) {U : Submodule ℝ V} [Module.Finite ℝ U] (hU : U ≠ ⊥) :
    ∃ (v : ℕ → V) (ω : ℕ → V), IsWorstCaseOMPSeq D U 1 v ω := by
  obtain ⟨v, ω, h⟩ := exists_isWorstCaseOMPSeqFrom_of_isCompact hDne hcomp hU ⊥
  exact ⟨v, ω, (isWorstCaseOMPSeqFrom_bot_iff D U 1 v ω).mp h⟩

private noncomputable def completeUnitToOrthonormalBasis {n : ℕ} [NeZero n]
    {U : Submodule ℝ V} (bU : OrthonormalBasis (Fin n) ℝ U) {v : V}
    (hvU : v ∈ U) (hv1 : ‖v‖ = 1) : OrthonormalBasis (Fin n) ℝ U := by
  classical
  let v₀ : U := ⟨v, hvU⟩
  have hv₀_norm : ‖v₀‖ = 1 := hv1
  have : Module.Finite ℝ U := Module.Finite.of_basis bU.toBasis
  have hfin_v : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
    finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hv₀_norm]; exact one_ne_zero))
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have hUdim : Module.finrank ℝ U = n := by simpa using Module.finrank_eq_card_basis bU.toBasis
    omega
  let bOrth : OrthonormalBasis (Fin (n - 1)) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  have hne : n = n - 1 + 1 := (Nat.sub_add_cancel (NeZero.pos n)).symm
  let fam : Fin n → U := (Fin.cons v₀ fun j ↦ (bOrth j : U)) ∘ Fin.cast hne
  have horth : Orthonormal ℝ fam := by
    have hcons : Orthonormal ℝ (Fin.cons (α := fun _ ↦ U) v₀ fun j ↦ (bOrth j : U)) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp [hv₀_norm]
        · exact bOrth.orthonormal.1 i'
      · refine Fin.cases (fun j' h0 ↦ ?_) (fun i' j' hne' ↦ ?_) i j hij
        · refine Fin.cases (fun h0' ↦ False.elim (h0' rfl)) (fun j₀ _ ↦ ?_) j' h0
          change ⟪v₀, (bOrth j₀ : U)⟫_ℝ = 0
          rw [real_inner_comm]
          exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span rfl) (bOrth j₀).2
        · refine Fin.cases (fun _ ↦ ?_) (fun j₀ hne₀ ↦ ?_) j' hne'
          · exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span rfl) (bOrth i').2
          · simpa using bOrth.orthonormal.2 fun h ↦ hne₀ (congrArg Fin.succ h)
    exact hcons.comp _ (Fin.cast_injective _)
  have htop : Submodule.span ℝ (Set.range fam) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range fam)) = n := by
      simpa using finrank_span_eq_card horth.linearIndependent
    have hUdim : Module.finrank ℝ U = n := by simpa using Module.finrank_eq_card_basis bU.toBasis
    omega
  exact OrthonormalBasis.mk horth htop.ge

private lemma completeUnitToOrthonormalBasis_zero {n : ℕ} [NeZero n]
    {U : Submodule ℝ V} (bU : OrthonormalBasis (Fin n) ℝ U) {v : V}
    (hvU : v ∈ U) (hv1 : ‖v‖ = 1) :
    ((completeUnitToOrthonormalBasis bU hvU hv1 0 : U) : V) = v := by
  classical
  have hcast : Fin.cast (Nat.sub_add_cancel (NeZero.pos n)).symm (0 : Fin n) = 0 := rfl
  simp [completeUnitToOrthonormalBasis, hcast]

private lemma worstCaseOMP_step_and_duality [CompleteSpace V] {D : Set V}
    (hD : ∀ d ∈ D, ‖d‖ ≤ 1) {n : ℕ} {U W₀ : Submodule ℝ V} [W₀.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeqFrom D U W₀ κ v ω)
    {Ψ : Fin n → V} (hfin : dictL1Norm D Ψ < ⊤) (k : ℕ) :
    let Wk := ompSubspace W₀ ω k
    let g := v k - Wk.starProjection (v k)
    let T := sSup ((fun d : V ↦ |⟪g, d⟫_ℝ|) '' D)
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω (k + 1)) ≤
      ompResidual (fun i ↦ (bU i : V)) Wk - κ ^ 2 * T ^ 2 ∧
    ‖g‖ ^ 2 ≤ ‖g‖ * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) + (dictL1Norm D Ψ).toReal * T := by
  have : Module.Finite ℝ U := Module.Finite.of_basis bU.toBasis
  have hn_ne0 : n ≠ 0 := fun h0 ↦ by
    subst h0
    have hU_sub : Subsingleton U := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; simpa using Module.finrank_eq_card_basis bU.toBasis
    have hv1 := (hOMP k).2.1
    have hvk0 : v k = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v k, (hOMP k).1⟩ : U) 0)
    rw [hvk0, norm_zero] at hv1; exact zero_ne_one hv1
  have : NeZero n := ⟨hn_ne0⟩
  let Wk := ompSubspace W₀ ω k
  let g := v k - Wk.starProjection (v k)
  let T := sSup ((fun d : V ↦ |⟪g, d⟫_ℝ|) '' D)
  have hT0 : 0 ≤ T := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hTbdd : BddAbove ((fun d : V ↦ |⟪g, d⟫_ℝ|) '' D) := ⟨‖g‖, by
    rintro _ ⟨d, hd, rfl⟩
    exact (abs_real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (hD d hd) (norm_nonneg _))⟩
  have hstep : ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω (k + 1)) ≤
      ompResidual (fun i ↦ (bU i : V)) Wk - κ ^ 2 * T ^ 2 := by
    let b' := completeUnitToOrthonormalBasis bU (hOMP k).1 (hOMP k).2.1
    rw [ompResidual_orthonormalBasis_eq bU b' (ompSubspace W₀ ω (k + 1)),
      ompResidual_orthonormalBasis_eq bU b' Wk]
    let Wk1 := Wk ⊔ (ℝ ∙ ω k)
    have hsucc_eq : ompSubspace W₀ ω (k + 1) = Wk1 := ompSubspace_succ W₀ ω k
    have : Wk1.HasOrthogonalProjection := inferInstance
    have hdrop := ompResidual_sup_span_singleton_le (fun i ↦ (b' i : V)) Wk
      (hD (ω k) (hOMP k).2.2.2.1)
    have hdrop' : ompResidual (fun i ↦ (b' i : V)) (ompSubspace W₀ ω (k + 1)) ≤
        ompResidual (fun i ↦ (b' i : V)) Wk -
          ∑ i : Fin n, ⟪(b' i : V) - Wk.starProjection (b' i : V), ω k⟫_ℝ ^ 2 := by
      convert hdrop using 2
    have hterm0 : ⟪g, ω k⟫_ℝ ^ 2 ≤
        ∑ i : Fin n, ⟪(b' i : V) - Wk.starProjection (b' i : V), ω k⟫_ℝ ^ 2 := by
      have h0 : ⟪g, ω k⟫_ℝ ^ 2 = ⟪(b' 0 : V) - Wk.starProjection (b' 0 : V), ω k⟫_ℝ ^ 2 := by
        rw [completeUnitToOrthonormalBasis_zero]
      rw [h0]
      exact Finset.single_le_sum (f := fun i : Fin n ↦
        ⟪(b' i : V) - Wk.starProjection (b' i : V), ω k⟫_ℝ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin n))
    have hsq : (κ * T) ^ 2 ≤ ⟪g, ω k⟫_ℝ ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg hκ₀ hT0) (hOMP k).2.2.2.2 2; rwa [sq_abs] at h
    rw [mul_pow] at hsq; linarith
  have hdual : ‖g‖ ^ 2 ≤ ‖g‖ * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) +
      (dictL1Norm D Ψ).toReal * T := by
    let vk' : U := ⟨v k, (hOMP k).1⟩
    let α : Fin n → ℝ := fun i ↦ ⟪bU i, vk'⟫_ℝ
    have hα_sum : ∑ i : Fin n, α i ^ 2 = 1 := by
      have h := bU.sum_sq_norm_inner_right vk'
      have hvk_norm : ‖vk'‖ = 1 := (hOMP k).2.1
      simpa [α, hvk_norm, Real.norm_eq_abs, sq_abs] using h
    have hv_eq : v k = ∑ i : Fin n, α i • (bU i : V) := by
      simpa only [α, map_sum, map_smul, Submodule.coe_subtype] using
        (congrArg U.subtype (bU.sum_repr' vk')).symm
    let ψ : V := ∑ i : Fin n, α i • Ψ i
    have hv_sub_ψ : ‖v k - ψ‖ ≤ √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) := by
      rw [hv_eq]; dsimp only [ψ]; rw [← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin n, (α i • (bU i : V) - α i • Ψ i)‖
          ≤ ∑ i : Fin n, |α i| * |‖(bU i : V) - Ψ i‖| :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
        _ ≤ √(∑ i : Fin n, α i ^ 2) * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) :=
              cs_finset Finset.univ α (fun i ↦ ‖(bU i : V) - Ψ i‖)
        _ = √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) := by simp [hα_sum]
    have hg_split : ‖g‖ ^ 2 = ⟪g, v k - ψ⟫_ℝ + ⟪g, ψ⟫_ℝ := by
      have horth : ⟪g, Wk.starProjection (v k)⟫_ℝ = 0 :=
        Wk.starProjection_inner_eq_zero _ _ (Wk.starProjection_apply_mem _)
      calc ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪g, v k⟫_ℝ - ⟪g, Wk.starProjection (v k)⟫_ℝ := inner_sub_right _ _ _
        _ = ⟪g, v k - ψ⟫_ℝ + ⟪g, ψ⟫_ℝ := by rw [horth, sub_zero, ← inner_add_right, sub_add_cancel]
    have herr : ⟪g, v k - ψ⟫_ℝ ≤ ‖g‖ * √(∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2) :=
      (real_inner_le_norm g (v k - ψ)).trans (mul_le_mul_of_nonneg_left hv_sub_ψ (norm_nonneg g))
    have hdict : ⟪g, ψ⟫_ℝ ≤ (dictL1Norm D Ψ).toReal * T := by
      have hsum : ⟪g, ψ⟫_ℝ = ∑ i : Fin n, ⟪α i • g, Ψ i⟫_ℝ := by
        dsimp only [ψ]; rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      rw [hsum]
      refine sum_inner_dictL1_le hD hfin (fun i ↦ α i • g) hT0 fun d hd ↦ ?_
      have hsq : ∑ i : Fin n, ⟪α i • g, d⟫_ℝ ^ 2 = ⟪g, d⟫_ℝ ^ 2 := by
        simp_rw [inner_smul_left, RCLike.conj_to_real, mul_pow, ← Finset.sum_mul, hα_sum, one_mul]
      rw [hsq, Real.sqrt_sq_eq_abs]
      exact le_csSup hTbdd ⟨d, hd, rfl⟩
    linarith
  exact ⟨hstep, hdual⟩

/-- **Exact $\ell^1(\mathcal{D})$ convergence rate for warm-started weak Worst-Case OMP**
(Binev, Cohen, Mula, and Nichols, 2018). -/
theorem ompResidual_worstCaseOMPFrom_le [CompleteSpace V] {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U W₀ : Submodule ℝ V} [W₀.HasOrthogonalProjection] [Module.Finite ℝ U]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeqFrom D U W₀ κ v ω)
    (hfin : subspaceDictNorm D U < ⊤) (m : ℕ) :
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) ≤
      ((n : ℝ) ^ 2 * (subspaceDictNorm D U).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ := by
  have hn_pos : 1 ≤ n := by
    by_contra! hn0; have hz : n = 0 := by omega
    subst hz
    have hU_sub : Subsingleton U := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; simpa using Module.finrank_eq_card_basis bU.toBasis
    have hv1 := (hOMP 0).2.1
    have h0 : v 0 = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v 0, (hOMP 0).1⟩ : U) 0)
    rw [h0, norm_zero] at hv1; exact zero_ne_one hv1
  set Φ : Fin n → V := fun i ↦ (bU i : V)
  have hfinΦ : dictL1Norm D Φ < ⊤ := (dictL1Norm_orthonormalBasis_eq hD bU).symm ▸ hfin
  have hdict_eq : (dictL1Norm D Φ).toReal = (subspaceDictNorm D U).toReal := by
    rw [dictL1Norm_orthonormalBasis_eq hD bU]
  set r : ℕ → ℝ := fun k ↦ ompResidual Φ (ompSubspace W₀ ω k)
  set M : ℝ := (subspaceDictNorm D U).toReal
  set C : ℝ := (n : ℝ) ^ 2 * M ^ 2 / κ ^ 2
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ ompResidual_nonneg Φ _
  have hr_anti : ∀ k, r (k + 1) ≤ r k := fun k ↦
    ompResidual_anti Φ (ompSubspace_mono W₀ ω (Nat.le_succ k))
  have hr0 : r 0 ≤ C := by
    have hM2 : (∑ i : Fin n, ‖Φ i‖ ^ 2) ≤ M ^ 2 := by
      have hsqrt := sqrt_sum_norm_sq_le_dictL1Norm hD hfinΦ; rw [hdict_eq] at hsqrt
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hr0_le : r 0 ≤ ∑ i : Fin n, ‖Φ i‖ ^ 2 := by
      simpa [r] using ompResidual_anti Φ (bot_le : ⊥ ≤ ompSubspace W₀ ω 0)
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos; nlinarith
    have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
    have hle1 : M ^ 2 ≤ (n : ℝ) ^ 2 * M ^ 2 := le_mul_of_one_le_left (sq_nonneg M) hn2
    have hle2 : (n : ℝ) ^ 2 * M ^ 2 ≤ C := by
      dsimp only [C]; rw [le_div_iff₀ (sq_pos_of_pos hκ₀)]; nlinarith [sq_nonneg ((n : ℝ) * M)]
    exact hr0_le.trans (hM2.trans (hle1.trans hle2))
  have hstep : ∀ k, r k ^ 2 ≤ C * (r k - r (k + 1)) := fun k ↦ by
    obtain ⟨hdrop, hdual⟩ := worstCaseOMP_step_and_duality hD bU hκ₀.le hOMP hfinΦ k
    simp only [Φ, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero,
      mul_zero, zero_add, hdict_eq] at hdual
    set Wk := ompSubspace W₀ ω k
    set g := v k - Wk.starProjection (v k)
    set T := sSup ((fun d : V ↦ |⟪g, d⟫_ℝ|) '' D)
    have hr_le_ng : r k ≤ (n : ℝ) * ‖g‖ ^ 2 := by
      have h1 := ompResidual_le_mul_subspaceAngleSin_sq bU Wk
      rwa [← (hOMP k).2.2.1] at h1
    have hr_le_nMT : r k ≤ (n : ℝ) * M * T := by
      calc r k ≤ (n : ℝ) * ‖g‖ ^ 2 := hr_le_ng
        _ ≤ (n : ℝ) * (M * T) := mul_le_mul_of_nonneg_left hdual (Nat.cast_nonneg n)
        _ = (n : ℝ) * M * T := by ring
    have hr_sq := pow_le_pow_left₀ (hr_nonneg k) hr_le_nMT 2
    have hdiff : κ ^ 2 * T ^ 2 ≤ r k - r (k + 1) := by linarith
    have hmul : C * (κ ^ 2 * T ^ 2) = ((n : ℝ) * M * T) ^ 2 := by dsimp only [C]; field_simp
    calc r k ^ 2 ≤ ((n : ℝ) * M * T) ^ 2 := hr_sq
      _ = C * (κ ^ 2 * T ^ 2) := hmul.symm
      _ ≤ C * (r k - r (k + 1)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
  exact rec_rate_le (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    hr_nonneg hr_anti hr0 hstep m

/-- **Exact $\ell^1(\mathcal{D})$ convergence rate for cold-started weak Worst-Case OMP**
(Binev, Cohen, Mula, and Nichols, 2018). -/
theorem ompResidual_worstCaseOMP_le [CompleteSpace V] {D : Set V} (hD : ∀ d ∈ D, ‖d‖ ≤ 1)
    {n : ℕ} {U : Submodule ℝ V} [Module.Finite ℝ U] (bU : OrthonormalBasis (Fin n) ℝ U)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeq D U κ v ω)
    (hfin : subspaceDictNorm D U < ⊤) (m : ℕ) :
    ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m) ≤
      ((n : ℝ) ^ 2 * (subspaceDictNorm D U).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ := by
  have h := ompResidual_worstCaseOMPFrom_le hD bU hκ₀ hκ₁
    ((isWorstCaseOMPSeqFrom_bot_iff D U κ v ω).mpr hOMP) hfin m
  simpa only [ompSubspace_bot] using h

/-- **Perturbation bound for warm-started weak Worst-Case OMP**: for any `Ψ : Fin n → V` with
`dictL1Norm D Ψ < ⊤` and `m ≥ 1`, `ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m)` is at
most `4 * ((n : ℝ) ^ 2 * (dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ +`
`(n : ℝ) ^ 2 * ∑ i, ‖(bU i : V) - Ψ i‖ ^ 2` (Binev, Cohen, Mula, and Nichols, 2018). -/
theorem ompResidual_worstCaseOMPFrom_perturbation_le [CompleteSpace V] {D : Set V}
    (hD : ∀ d ∈ D, ‖d‖ ≤ 1) {n : ℕ} {U W₀ : Submodule ℝ V} [W₀.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeqFrom D U W₀ κ v ω) {Ψ : Fin n → V}
    (hfin : dictL1Norm D Ψ < ⊤) {m : ℕ} (hm : 1 ≤ m) :
    ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) ≤
      4 * ((n : ℝ) ^ 2 * (dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ +
        (n : ℝ) ^ 2 * ∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2 := by
  have : Module.Finite ℝ U := Module.Finite.of_basis bU.toBasis
  have hn_pos : 1 ≤ n := by
    by_contra! hn0; have hz : n = 0 := by omega
    subst hz
    have hU_sub : Subsingleton U := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; simpa using Module.finrank_eq_card_basis bU.toBasis
    have hv1 := (hOMP 0).2.1
    have h0 : v 0 = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v 0, (hOMP 0).1⟩ : U) 0)
    rw [h0, norm_zero] at hv1; exact zero_ne_one hv1
  set Φ : Fin n → V := fun i ↦ (bU i : V)
  set r : ℕ → ℝ := fun k ↦ ompResidual Φ (ompSubspace W₀ ω k)
  set y : ℕ → ℝ := fun k ↦ ‖v k - (ompSubspace W₀ ω k).starProjection (v k)‖
  set T : ℕ → ℝ := fun k ↦
    sSup ((fun d : V ↦ |⟪v k - (ompSubspace W₀ ω k).starProjection (v k), d⟫_ℝ|) '' D)
  set δ : ℝ := √(∑ i : Fin n, ‖Φ i - Ψ i‖ ^ 2)
  have hδ2 : δ ^ 2 = ∑ i : Fin n, ‖Φ i - Ψ i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := perturbed_rec_rate_le (r := r) (y := y) (S := T) (N := (n : ℝ))
    (M := (dictL1Norm D Ψ).toReal) (δ := δ) (κ := κ)
    (fun k ↦ ompResidual_anti Φ (ompSubspace_mono W₀ ω (Nat.le_succ k)))
    (fun k ↦ norm_nonneg _) (Nat.one_le_cast.mpr hn_pos) ENNReal.toReal_nonneg
    (Real.sqrt_nonneg _) hκ₀
    (fun k ↦ by
      have h1 := ompResidual_le_mul_subspaceAngleSin_sq bU (ompSubspace W₀ ω k)
      rwa [← (hOMP k).2.2.1] at h1)
    (fun k ↦ (worstCaseOMP_step_and_duality hD bU hκ₀.le hOMP hfin k).1)
    (fun k ↦ (worstCaseOMP_step_and_duality hD bU hκ₀.le hOMP hfin k).2) hm
  simpa [hδ2] using h

/-- **Perturbation bound for cold-started weak Worst-Case OMP** (Binev, Cohen, Mula, and Nichols,
2018). -/
theorem ompResidual_worstCaseOMP_perturbation_le [CompleteSpace V] {D : Set V}
    (hD : ∀ d ∈ D, ‖d‖ ≤ 1) {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeq D U κ v ω) {Ψ : Fin n → V}
    (hfin : dictL1Norm D Ψ < ⊤) {m : ℕ} (hm : 1 ≤ m) :
    ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m) ≤
      4 * ((n : ℝ) ^ 2 * (dictL1Norm D Ψ).toReal ^ 2 / κ ^ 2) * ((m : ℝ) + 1)⁻¹ +
        (n : ℝ) ^ 2 * ∑ i : Fin n, ‖(bU i : V) - Ψ i‖ ^ 2 := by
  have h := ompResidual_worstCaseOMPFrom_perturbation_le hD bU hκ₀
    ((isWorstCaseOMPSeqFrom_bot_iff D U κ v ω).mpr hOMP) hfin hm
  simpa only [ompSubspace_bot] using h

/-- **Unconditional convergence of warm-started weak Worst-Case OMP**: for any complete unit-norm
dictionary `D` in a Hilbert space `V`, any `κ > 0`, and any warm-started sequence
`IsWorstCaseOMPSeqFrom D U W₀ κ v ω`, the Hilbert–Schmidt residual converges to `0`. -/
theorem tendsto_ompResidual_worstCaseOMPFrom_zero [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {n : ℕ} {U W₀ : Submodule ℝ V} [W₀.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeqFrom D U W₀ κ v ω) :
    Filter.Tendsto (fun m ↦ ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hn : n = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    have h0 : ompResidual (fun i ↦ (bU i : V)) (ompSubspace W₀ ω m) = 0 := by
      simp [ompResidual_def, hn]
    simpa [h0, dist_zero_right] using hε
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let δ : ℝ := √(ε / (2 * (n : ℝ) ^ 3))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have happrox : ∀ i : Fin n, ∃ ψ ∈ Submodule.span ℝ D, ‖(bU i : V) - ψ‖ < δ := fun i ↦ by
    obtain ⟨ψ, hψ, hdist⟩ := Metric.mem_closure_iff.mp (hD.2 (bU i : V)) δ hδ_pos
    exact ⟨ψ, hψ, by simpa [dist_eq_norm] using hdist⟩
  choose ψ hψ_mem hψ_norm using happrox
  have hfin : dictL1Norm D ψ < ⊤ := dictL1Norm_lt_top_of_mem_span hψ_mem
  have hsum_le : (n : ℝ) ^ 2 * ∑ i : Fin n, ‖(bU i : V) - ψ i‖ ^ 2 ≤ ε / 2 := by
    have hδ2 : δ ^ 2 = ε / (2 * (n : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
    calc (n : ℝ) ^ 2 * ∑ i : Fin n, ‖(bU i : V) - ψ i‖ ^ 2
        ≤ (n : ℝ) ^ 2 * ∑ _i : Fin n, δ ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hψ_norm i).le 2)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * ((n : ℝ) * (ε / (2 * (n : ℝ) ^ 3))) := by simp [hδ2]
      _ = ε / 2 := by field_simp
  let C : ℝ := 4 * ((n : ℝ) ^ 2 * (dictL1Norm D ψ).toReal ^ 2 / κ ^ 2)
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 M).trans hm
  have hmM : (M : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right 1 M).trans hm)
  have hpert := ompResidual_worstCaseOMPFrom_perturbation_le (fun d hd ↦ hD.norm_le_one hd)
    bU hκ₀ hOMP hfin hm1
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ompResidual_nonneg _ _)]
  rcases hC0.eq_or_lt with hC0_eq | hC_pos
  · have hC_zero : C * ((m : ℝ) + 1)⁻¹ = 0 := by rw [← hC0_eq, zero_mul]
    linarith [hpert, hsum_le, hC_zero]
  · have hgt : 2 * C / ε < (m : ℝ) + 1 := hM.trans_le (by linarith)
    have hC_lt : C * ((m : ℝ) + 1)⁻¹ < ε / 2 := by
      rw [mul_inv_lt_iff₀ hm1_pos]; linarith [(div_lt_iff₀ hε).mp hgt]
    linarith

/-- **Unconditional convergence of cold-started weak Worst-Case OMP** (Binev, Cohen, Mula, and
Nichols, 2018). -/
theorem tendsto_ompResidual_worstCaseOMP_zero [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) {κ : ℝ} (hκ₀ : 0 < κ)
    {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeq D U κ v ω) :
    Filter.Tendsto (fun m ↦ ompResidual (fun i ↦ (bU i : V)) (ompSpan ω m))
      Filter.atTop (nhds 0) := by
  have h := tendsto_ompResidual_worstCaseOMPFrom_zero hD bU hκ₀
    ((isWorstCaseOMPSeqFrom_bot_iff D U κ v ω).mpr hOMP)
  simpa only [ompSubspace_bot] using h

/-- **Unconditional inf–sup convergence of cold-started weak Worst-Case OMP**:
`Filter.Tendsto (fun m ↦ U.infSupCos (ompSpan ω m)) Filter.atTop (nhds 1)`. -/
theorem tendsto_infSupCos_worstCaseOMP_one [CompleteSpace V] {D : Set V}
    (hD : IsUnitCompleteDict D) {U : Submodule ℝ V} [Module.Finite ℝ U]
    {κ : ℝ} (hκ₀ : 0 < κ) {v ω : ℕ → V} (hOMP : IsWorstCaseOMPSeq D U κ v ω) :
    Filter.Tendsto (fun m ↦ U.infSupCos (ompSpan ω m)) Filter.atTop (nhds 1) := by
  let bU := stdOrthonormalBasis ℝ U
  have hres := tendsto_ompResidual_worstCaseOMP_zero hD bU hκ₀ hOMP
  have hsin_sq : Filter.Tendsto (fun m ↦ U.subspaceAngleSin (ompSpan ω m) ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
      (fun _ ↦ sq_nonneg _) (fun m ↦ subspaceAngleSin_sq_le_ompResidual bU (ompSpan ω m))
  have hsqrt : Filter.Tendsto (fun m ↦ √(1 - U.subspaceAngleSin (ompSpan ω m) ^ 2))
      Filter.atTop (nhds √(1 - 0)) := (tendsto_const_nhds.sub hsin_sq).sqrt
  simpa [Submodule.infSupCos_eq_sqrt_one_sub_subspaceAngleSin_sq] using hsqrt

end WorstCaseOMP

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` witness -/

section Witness

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` with the standard coordinate dictionary
`D = {e₀, e₁}` and oblique line `U = span {(3/5, 4/5)}`: `IsUnitCompleteDict D`,
`minSensorCount (3 / 5) D U = 1`, and the pure (`κ = 1`) collective OMP sequence
`ω 0 = e₁`, `ω (k + 1) = e₀` reaches `infSupCos = 4 / 5`, `ompResidual = 9 / 25` at `m = 1`
and `infSupCos = 1`, `ompResidual = 0` at `m = 2`. -/
theorem collectiveOMP_finTwo_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₀}
    let ω : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then e₁ else e₀
    IsUnitCompleteDict D ∧
      minSensorCount (3 / 5) D U = 1 ∧
      IsCollectiveOMPSeq D U 1 ω ∧
      U.infSupCos (ompSpan ω 1) = 4 / 5 ∧
      U.infSupCos (ompSpan ω 2) = 1 ∧
      ompResidual (fun _ : Fin 1 ↦ u₀) (ompSpan ω 1) = 9 / 25 ∧
      ompResidual (fun _ : Fin 1 ↦ u₀) (ompSpan ω 2) = 0 := by
  extract_lets e₀ e₁ u₀ D U ω
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg e₀), hsq, Real.sqrt_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg e₁), hsq, Real.sqrt_one]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by simp [u₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg u₀), hsq, Real.sqrt_one]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hU_ne : U ≠ ⊥ := fun hbot ↦
    hu₀_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton u₀)))
  have hD : IsUnitCompleteDict D := by
    rw [isUnitCompleteDict_iff_forall_inner_eq_zero]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rintro d (rfl | rfl)
      · exact he₀_norm
      · exact he₁_norm
    · have h0 : v 0 = 0 := by
        simpa [e₀, PiLp.inner_apply, Fin.sum_univ_two] using hv e₀ (Set.mem_insert _ _)
      have h1 : v 1 = 0 := by
        simpa [e₁, PiLp.inner_apply, Fin.sum_univ_two] using
          hv e₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      ext i; fin_cases i <;> simp [h0, h1]
  have hspan_0 : ompSpan ω 0 = ⊥ := ompSpan_zero ω
  have hspan_1 : ompSpan ω 1 = Submodule.span ℝ {e₁} := by
    have himg : ω '' Set.Iio 1 = {e₁} := by
      ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
      exact ⟨fun ⟨k, hk, hkx⟩ ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; simpa [ω] using hkx.symm, fun hx ↦ ⟨0, by omega, by simp [ω, hx]⟩⟩
    rw [ompSpan_def, himg]
  have hspan_2 : ompSpan ω 2 = ⊤ := by
    have himg : ω '' Set.Iio 2 = {e₀, e₁} := by
      ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [ω]
      · rintro (rfl | rfl)
        · exact ⟨1, by omega, by simp [ω]⟩
        · exact ⟨0, by omega, by simp [ω]⟩
    rw [ompSpan_def, himg, eq_top_iff]; intro v _
    rw [show v = v 0 • e₀ + v 1 • e₁ from by ext i; fin_cases i <;> simp [e₀, e₁]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))
  have he₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hproj_span1_e₀ : (ompSpan ω 1).starProjection e₀ = 0 := by
    rw [show (ompSpan ω 1).starProjection e₀ = (Submodule.span ℝ {e₁}).starProjection e₀ from
      congrArg (fun S : Submodule ℝ _ ↦ S.starProjection e₀) hspan_1,
      Submodule.starProjection_unit_singleton ℝ he₁_norm, he₁_e₀, zero_smul]
  have hproj_span1_e₁ : (ompSpan ω 1).starProjection e₁ = e₁ :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hspan_1]; exact Submodule.subset_span rfl)
  have hproj_span1_u₀ : (ompSpan ω 1).starProjection u₀ = (4 / 5 : ℝ) • e₁ := by
    rw [show (ompSpan ω 1).starProjection u₀ = (Submodule.span ℝ {e₁}).starProjection u₀ from
      congrArg (fun S : Submodule ℝ _ ↦ S.starProjection u₀) hspan_1,
      Submodule.starProjection_unit_singleton ℝ he₁_norm]
    congr 1; simp [u₀, e₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hproj_U_e₀ : ‖U.starProjection e₀‖ = 3 / 5 := by
    change ‖(ℝ ∙ u₀).starProjection e₀‖ = 3 / 5
    rw [Submodule.starProjection_unit_singleton ℝ hu₀_norm, norm_smul, hu₀_norm, mul_one,
      Real.norm_eq_abs, show ⟪u₀, e₀⟫_ℝ = 3 / 5 by simp [u₀, e₀, PiLp.inner_apply,
        Fin.sum_univ_two]]
    norm_num
  have hproj_U_e₁ : ‖U.starProjection e₁‖ = 4 / 5 := by
    change ‖(ℝ ∙ u₀).starProjection e₁‖ = 4 / 5
    rw [Submodule.starProjection_unit_singleton ℝ hu₀_norm, norm_smul, hu₀_norm, mul_one,
      Real.norm_eq_abs, show ⟪u₀, e₁⟫_ℝ = 4 / 5 by simp [u₀, e₁, PiLp.inner_apply,
        Fin.sum_univ_two]]
    norm_num
  have hcos1 : U.infSupCos (ompSpan ω 1) = 4 / 5 := by
    have hnorm_p : ‖(ompSpan ω 1).starProjection u₀‖ = 4 / 5 := by
      rw [hproj_span1_u₀, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]; norm_num
    refine le_antisymm ?_ ((U.le_infSupCos_iff (ompSpan ω 1) hU_ne).mpr fun v hv ↦ ?_)
    · have hco := U.infSupCos_mul_norm_le_norm_starProjection (ompSpan ω 1)
        (Submodule.subset_span (Set.mem_singleton u₀))
      rwa [hu₀_norm, mul_one, hnorm_p] at hco
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, norm_smul, norm_smul, hu₀_norm, hnorm_p, mul_one]
      linarith [norm_nonneg c]
  have hcos2 : U.infSupCos (ompSpan ω 2) = 1 := by
    rw [show U.infSupCos (ompSpan ω 2) = U.infSupCos ⊤ from
      congrArg (fun S : Submodule ℝ _ ↦ U.infSupCos S) hspan_2]
    exact le_antisymm (U.infSupCos_le_one ⊤) ((U.le_infSupCos_iff ⊤ hU_ne).mpr fun u _ ↦ by
      simp [Submodule.starProjection_top])
  have hOMP : IsCollectiveOMPSeq D U 1 ω := fun k ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · refine ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
      rw [one_mul]
      have h0eq : ∀ d, (ompSpan ω 0).starProjection d = (⊥ : Submodule ℝ _).starProjection d :=
        fun d ↦ congrArg (fun S : Submodule ℝ _ ↦ S.starProjection d) hspan_0
      simp_rw [h0eq, Submodule.starProjection_bot, zero_apply, sub_zero]
      simp only [ω, ite_true]; rw [hproj_U_e₁]
      refine Real.sSup_le (fun _ ⟨d, hd, hr⟩ ↦ ?_) (by norm_num)
      rw [← hr]; rcases hd with rfl | rfl
      · change ‖U.starProjection e₀‖ ≤ 4 / 5; rw [hproj_U_e₀]; norm_num
      · change ‖U.starProjection e₁‖ ≤ 4 / 5; rw [hproj_U_e₁]
    · refine ⟨Set.mem_insert _ _, ?_⟩
      rw [one_mul]; simp only [ω, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false]
      rw [hproj_span1_e₀, sub_zero, hproj_U_e₀]
      refine Real.sSup_le (fun _ ⟨d, hd, hr⟩ ↦ ?_) (by norm_num)
      rw [← hr]; rcases hd with rfl | rfl
      · change ‖U.starProjection (e₀ - (ompSpan ω 1).starProjection e₀)‖ ≤ 3 / 5
        rw [hproj_span1_e₀, sub_zero, hproj_U_e₀]
      · change ‖U.starProjection (e₁ - (ompSpan ω 1).starProjection e₁)‖ ≤ 3 / 5
        rw [hproj_span1_e₁, sub_self, map_zero, norm_zero]; norm_num
    · have htop_k : ompSpan ω k = ⊤ := top_unique (hspan_2 ▸ ompSpan_mono ω hk2)
      refine ⟨by
        have hne0 : k ≠ 0 := by omega
        simp [ω, hne0, D], ?_⟩
      have hkeq : ∀ d, (ompSpan ω k).starProjection d = (⊤ : Submodule ℝ _).starProjection d :=
        fun d ↦ congrArg (fun S : Submodule ℝ _ ↦ S.starProjection d) htop_k
      simp_rw [hkeq, Submodule.starProjection_top, ContinuousLinearMap.id_apply, sub_self,
        map_zero, norm_zero]
      have himg_zero : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) '' D = {0} := by
        ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hx ↦ ⟨e₀, Set.mem_insert _ _, hx.symm⟩⟩
      rw [himg_zero, csSup_singleton, mul_zero]
  have hmin1 : minSensorCount (3 / 5) D U = 1 := by
    have hspan_e1 : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e₁)) = ompSpan ω 1 := by
      rw [hspan_1]; congr 1; ext x; simp
    have hcos_eq : U.infSupCos (Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e₁))) = 4 / 5 := by
      rw [← hcos1]; exact congrArg (fun S : Submodule ℝ _ ↦ U.infSupCos S) hspan_e1
    refine le_antisymm (minSensorCount_le_of_exists (ω := fun _ : Fin 1 ↦ e₁)
      (fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _)) (by rw [hcos_eq]; norm_num)) ?_
    refine le_csInf ⟨1, fun _ ↦ e₁, fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _),
      by rw [hcos_eq]; norm_num⟩ fun m ⟨ω', _, hβ'⟩ ↦ ?_
    by_contra! hm0; have hmz : m = 0 := by omega
    subst hmz
    have hr_empty : Set.range ω' = ∅ := Set.range_eq_empty_iff.mpr Fin.isEmpty
    have hbot : Submodule.span ℝ (Set.range ω') = ⊥ := by rw [hr_empty, Submodule.span_empty]
    have hcos_bot : U.infSupCos (Submodule.span ℝ (Set.range ω')) = U.infSupCos ⊥ := by
      simp only [hbot]
    rw [hcos_bot, Submodule.infSupCos_bot_right hU_ne] at hβ'; norm_num at hβ'
  have hres1 : ompResidual (fun _ : Fin 1 ↦ u₀) (ompSpan ω 1) = 9 / 25 := by
    rw [ompResidual_def, Finset.univ_unique, Finset.sum_singleton, hproj_span1_u₀]
    have hsub : u₀ - (4 / 5 : ℝ) • e₁ = (3 / 5 : ℝ) • e₀ := by
      ext i; fin_cases i <;> simp [u₀, e₀, e₁]
    rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hres2 : ompResidual (fun _ : Fin 1 ↦ u₀) (ompSpan ω 2) = 0 := by
    rw [show ompResidual (fun _ : Fin 1 ↦ u₀) (ompSpan ω 2) =
        ompResidual (fun _ : Fin 1 ↦ u₀) ⊤ from
      congrArg (fun S : Submodule ℝ _ ↦ ompResidual (fun _ : Fin 1 ↦ u₀) S) hspan_2,
      ompResidual_top]
  exact ⟨hD, hmin1, hOMP, hcos1, hcos2, hres1, hres2⟩

end Witness

end OptimalRecovery
