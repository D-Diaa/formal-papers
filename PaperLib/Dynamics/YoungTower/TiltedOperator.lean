module

public import PaperLib.Dynamics.YoungTower.WeightedHolder

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lasota–Yorke Inequality and Spectral Gap of the Base Transfer Operator

Establishes the multi-step frozen-weight Rényi estimates, the uniform Lasota–Yorke inequality on
`WeightedHolder`, and the uniform operator-norm spectral-gap contraction
`‖reducedBaseCLM ^ M‖ ≤ 1 / 2` for countable full-branch Gibbs–Markov base maps under standard Lean
axioms.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.exists_lasota_yorke_baseTransferCLM`
- `Dynamics.IsFullBranchGibbsMarkov.reducedBaseCLM`
- `Dynamics.IsFullBranchGibbsMarkov.exists_pow_norm_le_half_reducedBaseCLM`
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

section BaseSpectralGap

private def wordsOfLength {J : Type*} [DecidableEq J] (F : Finset J) : ℕ → Finset (List J)
  | 0 => {[]}
  | m + 1 => F.biUnion fun j ↦ (wordsOfLength F m).map ⟨List.cons j, List.cons_injective⟩

private lemma mem_wordsOfLength {J : Type*} [DecidableEq J] {F : Finset J} :
    ∀ {m : ℕ} {w : List J}, w ∈ wordsOfLength F m ↔ w.length = m ∧ ∀ j ∈ w, j ∈ F
  | 0, w => by
    simp only [wordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ hj ↦ False.elim (List.not_mem_nil (h ▸ hj))⟩, fun h ↦ h.1⟩
  | m + 1, [] => by simp [wordsOfLength]
  | m + 1, j :: u => by
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
      List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨j', hj', u', hu', rfl, rfl⟩
      exact ⟨(mem_wordsOfLength.mp hu').1, hj', (mem_wordsOfLength.mp hu').2⟩
    · rintro ⟨hlen, hj, hu⟩
      exact ⟨j, hj, u, mem_wordsOfLength.mpr ⟨hlen, hu⟩, rfl, rfl⟩

private lemma biUnion_wordPiece_wordsOfLength {Q J : Type*} [DecidableEq J] (fbar : Q → Q)
    (P : J → Set Q) (F : Finset J) :
    ∀ m : ℕ, (⋃ w ∈ wordsOfLength F m, wordPiece fbar P w) =
      ⋂ i ∈ Finset.range m, fbar^[i] ⁻¹' (⋃ j ∈ F, P j)
  | 0 => by simp [wordsOfLength]
  | m + 1 => by
    ext x
    simp only [Set.mem_iUnion, mem_wordsOfLength, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨w, ⟨hwl, hwF⟩, hxw⟩
      cases w with
      | nil => simp at hwl
      | cons j₀ u =>
        rw [wordPiece_cons] at hxw
        intro i hi
        rcases i with _ | i
        · exact Set.mem_iUnion₂.mpr ⟨j₀, hwF j₀ List.mem_cons_self, hxw.1⟩
        · have hmem_u : fbar x ∈ ⋃ w ∈ wordsOfLength F m, wordPiece fbar P w :=
            Set.mem_iUnion₂.mpr ⟨u, mem_wordsOfLength.mpr
              ⟨Nat.succ.inj hwl, fun j hj ↦ hwF j (List.mem_cons_of_mem j₀ hj)⟩, hxw.2⟩
          rw [biUnion_wordPiece_wordsOfLength fbar P F m] at hmem_u
          simpa [Function.iterate_succ_apply] using
            Set.mem_iInter₂.mp hmem_u i (Finset.mem_range.mpr (by omega))
    · intro hx
      rcases Set.mem_iUnion₂.mp (hx 0 (Nat.zero_lt_succ m)) with ⟨j₀, hj₀, hxj₀⟩
      have hfx : fbar x ∈ ⋂ i ∈ Finset.range m, fbar^[i] ⁻¹' (⋃ j ∈ F, P j) :=
        Set.mem_iInter₂.mpr fun i hi ↦ by
          simpa [Function.iterate_succ_apply] using
            hx (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      rw [← biUnion_wordPiece_wordsOfLength fbar P F m] at hfx
      rcases Set.mem_iUnion₂.mp hfx with ⟨u, hu, hfxu⟩
      rcases mem_wordsOfLength.mp hu with ⟨hul, huF⟩
      exact ⟨j₀ :: u, ⟨by simp [hul],
        fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hj₀) (huF j)⟩, ⟨hxj₀, hfxu⟩⟩

private lemma mem_wordPiece_iff_of_le_separationTime {Q J : Type*} {fbar : Q → Q} {P : J → Set Q}
    (hdisj : Pairwise (Disjoint on P)) :
    ∀ (w : List J) {x y : Q}, (w.length : ℕ∞) ≤ separationTime fbar P x y →
      (x ∈ wordPiece fbar P w ↔ y ∈ wordPiece fbar P w)
  | [], _, _, _ => Iff.rfl
  | j :: w, x, y, hsep => by
    have h0 : samePartitionPiece P x y :=
      (natCast_le_separationTime_iff.mp hsep) 0 (by simp)
    have hfw : (w.length : ℕ∞) ≤ separationTime fbar P (fbar x) (fbar y) := by
      rw [natCast_le_separationTime_iff]
      intro k hk
      simpa [Function.iterate_succ_apply] using
        (natCast_le_separationTime_iff.mp hsep) (k + 1) (by simp [hk])
    have hj_iff : x ∈ P j ↔ y ∈ P j := by
      rcases h0 with ⟨j₀, hxj₀, hyj₀⟩
      constructor <;> intro hmem
      · have heq : j = j₀ := by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hmem hxj₀
        exact heq ▸ hyj₀
      · have heq : j = j₀ := by
          by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hmem hyj₀
        exact heq ▸ hxj₀
    change x ∈ P j ∩ fbar ⁻¹' wordPiece fbar P w ↔ y ∈ P j ∩ fbar ⁻¹' wordPiece fbar P w
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, hj_iff,
      mem_wordPiece_iff_of_le_separationTime hdisj w hfw]

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

private noncomputable def frozenBaseOp (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {ρ α γ : ℝ} (hρ0 : 0 < ρ) :
    ℕ → WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →
      GoodRoofSet fbar Rbar ρ → GoodRoofSet fbar Rbar ρ → ℝ
  | 0, v, _, z => v z
  | n + 1, v, x, z =>
    ∑' j : J, h.normWeight j x.1 *
      h.frozenBaseOp hρ0 n v
        ⟨h.inverseBranch j x.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j x.1).mpr x.2⟩
        ⟨h.inverseBranch j z.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j z.1).mpr z.2⟩

private lemma frozenBaseOp_estimates (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ) :
    let D₁ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
    let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
    ∀ (n : ℕ) (x z₁ z₂ : GoodRoofSet fbar Rbar ρ),
      |h.frozenBaseOp hρ0 n v x z₁| ≤ D₁ ^ n * (L0 ^ n) v.abs z₁ ∧
      |h.frozenBaseOp hρ0 n v x z₁ - h.frozenBaseOp hρ0 n v x z₂| ≤
        (β₁ ^ γ * M_α) ^ n * v.holSeminorm *
          max (Real.exp (α * roofEnvelope fbar Rbar ρ z₁.1))
            (Real.exp (α * roofEnvelope fbar Rbar ρ z₂.1)) * dist z₁.1 z₂.1 ^ γ ∧
      h.frozenBaseOp hρ0 n v x x = (L0 ^ n) v x := by
  set D₁ : ℝ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
  have hD₁_pos : 0 < D₁ := Real.exp_pos _
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hinv_S : ∀ (j : J) (y : GoodRoofSet fbar Rbar ρ),
      h.inverseBranch j y.1 ∈ GoodRoofSet fbar Rbar ρ :=
    fun j y ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
  have hratio_w : ∀ (j : J) (u w : Q), h.normWeight j u ≤ D₁ * h.normWeight j w := fun j u w ↦ by
    have hlog := (abs_le.mp (h.abs_log_normWeight_sub_le j u w)).2
    have hL0 : 0 ≤ h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip := by
      have := h.jacFun_spec.2.1; have := h.invDensityLip_nonneg; have := h.beta_pos.le; positivity
    have hle := mul_le_of_le_one_right hL0 (h.dist_le_one u w)
    calc h.normWeight j u = Real.exp (Real.log (h.normWeight j u)) :=
          (Real.exp_log (h.normWeight_pos j u)).symm
      _ ≤ Real.exp ((h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip) +
            Real.log (h.normWeight j w)) := Real.exp_le_exp.mpr (by linarith)
      _ = D₁ * h.normWeight j w := by rw [Real.exp_add, Real.exp_log (h.normWeight_pos j w)]
  dsimp only
  intro n; induction n with
  | zero =>
    intro x z₁ z₂
    refine ⟨by simp [frozenBaseOp], ?_, by simp [frozenBaseOp]⟩
    simpa [frozenBaseOp] using v.abs_sub_le_holSeminorm z₁ z₂
  | succ n ih =>
    intro x z₁ z₂
    let u_n : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
      (L0 ^ n) v.abs
    have hsum_un : ∀ z : GoodRoofSet fbar Rbar ρ,
        Summable (fun j : J ↦ h.normWeight j z.1 * u_n ⟨h.inverseBranch j z.1, hinv_S j z⟩) :=
      fun z ↦ Summable.of_norm_bounded
        (((hM_α z.1).1).mul_left
          (u_n.supSeminorm * Real.exp (α * ρ * roofEnvelope fbar Rbar ρ z.1))) fun j ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.normWeight_pos j z.1)]
          have hv := u_n.abs_apply_le_supSeminorm ⟨h.inverseBranch j z.1, hinv_S j z⟩
          rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j z.2, mul_add, ← mul_assoc,
            Real.exp_add] at hv
          exact (mul_le_mul_of_nonneg_left hv (h.normWeight_pos j z.1).le).trans_eq (by ring)
    have hdom_z : ∀ (z : GoodRoofSet fbar Rbar ρ) (j : J),
        |h.normWeight j x.1 * h.frozenBaseOp hρ0 n v
          ⟨h.inverseBranch j x.1, hinv_S j x⟩ ⟨h.inverseBranch j z.1, hinv_S j z⟩| ≤
        D₁ ^ (n + 1) * (h.normWeight j z.1 * u_n ⟨h.inverseBranch j z.1, hinv_S j z⟩) :=
      fun z j ↦ by
        rw [abs_mul, abs_of_pos (h.normWeight_pos j x.1)]
        have h1 := (ih ⟨h.inverseBranch j x.1, hinv_S j x⟩
          ⟨h.inverseBranch j z.1, hinv_S j z⟩ ⟨h.inverseBranch j z.1, hinv_S j z⟩).1
        calc h.normWeight j x.1 * _
          _ ≤ (D₁ * h.normWeight j z.1) *
              (D₁ ^ n * u_n ⟨h.inverseBranch j z.1, hinv_S j z⟩) :=
            mul_le_mul (hratio_w j x.1 z.1) h1 (abs_nonneg _)
              (mul_nonneg hD₁_pos.le (h.normWeight_pos j z.1).le)
          _ = D₁ ^ (n + 1) * (h.normWeight j z.1 * u_n ⟨h.inverseBranch j z.1, hinv_S j z⟩) := by
            rw [pow_succ']; ring
    have hsum_f : ∀ z : GoodRoofSet fbar Rbar ρ,
        Summable (fun j : J ↦ h.normWeight j x.1 * h.frozenBaseOp hρ0 n v
          ⟨h.inverseBranch j x.1, hinv_S j x⟩ ⟨h.inverseBranch j z.1, hinv_S j z⟩) :=
      fun z ↦ Summable.of_norm_bounded ((hsum_un z).mul_left (D₁ ^ (n + 1))) fun j ↦ by
        simpa only [Real.norm_eq_abs] using hdom_z z j
    have hest : |h.frozenBaseOp hρ0 (n + 1) v x z₁| ≤ D₁ ^ (n + 1) * (L0 ^ (n + 1)) v.abs z₁ := by
      dsimp only [frozenBaseOp]
      calc |∑' j : J, _| ≤ ∑' j : J, |_| := abs_tsum_le_tsum_abs_aux (hsum_f z₁)
        _ ≤ ∑' j : J, D₁ ^ (n + 1) *
              (h.normWeight j z₁.1 * u_n ⟨h.inverseBranch j z₁.1, hinv_S j z₁⟩) :=
            (hsum_f z₁).abs.tsum_le_tsum (hdom_z z₁) ((hsum_un z₁).mul_left _)
        _ = D₁ ^ (n + 1) * (L0 ^ (n + 1)) v.abs z₁ := by
            have happ : ((L0 ^ (n + 1)) v.abs) z₁ =
                ∑' j : J, h.normWeight j z₁.1 * u_n ⟨h.inverseBranch j z₁.1, hinv_S j z₁⟩ := by
              rw [pow_succ', clm_mul_apply, h.baseTransferCLM_apply]
            rw [tsum_mul_left]
            exact congrArg (D₁ ^ (n + 1) * ·) happ.symm
    have hhol_ord : ∀ {w₁ w₂ : GoodRoofSet fbar Rbar ρ},
        roofEnvelope fbar Rbar ρ w₁.1 ≤ roofEnvelope fbar Rbar ρ w₂.1 →
        |h.frozenBaseOp hρ0 (n + 1) v x w₁ - h.frozenBaseOp hρ0 (n + 1) v x w₂| ≤
          (β₁ ^ γ * M_α) ^ (n + 1) * v.holSeminorm *
            Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) * dist w₁.1 w₂.1 ^ γ :=
      fun {w₁ w₂} hVw ↦ by
        dsimp only [frozenBaseOp]
        rw [← (hsum_f w₁).tsum_sub (hsum_f w₂)]
        have hexp_ρ : Real.exp (α * (ρ * roofEnvelope fbar Rbar ρ w₂.1)) ≤
            Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (roofEnvelope_nonneg fbar Rbar ρ w₂.1) hρ1.le) hα0.le)
        have hterm : ∀ j : J,
            |h.normWeight j x.1 * h.frozenBaseOp hρ0 n v
                ⟨h.inverseBranch j x.1, hinv_S j x⟩ ⟨h.inverseBranch j w₁.1, hinv_S j w₁⟩ -
              h.normWeight j x.1 * h.frozenBaseOp hρ0 n v
                ⟨h.inverseBranch j x.1, hinv_S j x⟩ ⟨h.inverseBranch j w₂.1, hinv_S j w₂⟩| ≤
            ((β₁ ^ γ * M_α) ^ n * β₁ ^ γ * v.holSeminorm *
              Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) * dist w₁.1 w₂.1 ^ γ) *
              (h.normWeight j x.1 * Real.exp (α * (Rj j : ℝ))) := fun j ↦ by
          rw [← mul_sub, abs_mul, abs_of_pos (h.normWeight_pos j x.1)]
          have hih := (ih ⟨h.inverseBranch j x.1, hinv_S j x⟩
            ⟨h.inverseBranch j w₁.1, hinv_S j w₁⟩ ⟨h.inverseBranch j w₂.1, hinv_S j w₂⟩).2.1
          have hVw_j : Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j w₁.1)) ≤
              Real.exp (α * roofEnvelope fbar Rbar ρ (h.inverseBranch j w₂.1)) := by
            rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j w₁.2,
              h.roofEnvelope_inverseBranch hRj_eq hρ0 j w₂.2]
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVw hρ0.le)) hα0.le)
          rw [max_eq_right hVw_j, h.roofEnvelope_inverseBranch hRj_eq hρ0 j w₂.2,
            mul_add, Real.exp_add, h.dist_inverseBranch j w₁.1 w₂.1,
            Real.mul_rpow h.beta_pos.le dist_nonneg] at hih
          have hih2 := hih.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_ρ (Real.exp_pos _).le)
              (mul_nonneg (pow_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ)
                (by positivity)) n) v.holSeminorm_nonneg))
            (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ) (Real.rpow_nonneg dist_nonneg γ)))
          exact (mul_le_mul_of_nonneg_left hih2 (h.normWeight_pos j x.1).le).trans_eq (by ring)
        calc |∑' j : J, _| ≤ ∑' j : J, |_| :=
              abs_tsum_le_tsum_abs_aux ((hsum_f w₁).sub (hsum_f w₂))
          _ ≤ ∑' j : J, _ := ((hsum_f w₁).sub (hsum_f w₂)).abs.tsum_le_tsum hterm
                (((hM_α x.1).1).mul_left _)
          _ = ((β₁ ^ γ * M_α) ^ n * β₁ ^ γ * v.holSeminorm *
                Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) * dist w₁.1 w₂.1 ^ γ) *
                ∑' j : J, h.normWeight j x.1 * Real.exp (α * (Rj j : ℝ)) := tsum_mul_left
          _ ≤ ((β₁ ^ γ * M_α) ^ n * β₁ ^ γ * v.holSeminorm *
                Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) * dist w₁.1 w₂.1 ^ γ) * M_α :=
              mul_le_mul_of_nonneg_left (hM_α x.1).2
                (mul_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (pow_nonneg (mul_nonneg (Real.rpow_nonneg h.beta_pos.le γ)
                    (by positivity)) n) (Real.rpow_nonneg h.beta_pos.le γ)) v.holSeminorm_nonneg)
                  (Real.exp_pos _).le) (Real.rpow_nonneg dist_nonneg γ))
          _ = (β₁ ^ γ * M_α) ^ (n + 1) * v.holSeminorm *
                Real.exp (α * roofEnvelope fbar Rbar ρ w₂.1) * dist w₁.1 w₂.1 ^ γ := by
              rw [pow_succ']; ring
    refine ⟨hest, ?_, ?_⟩
    · rcases le_total (roofEnvelope fbar Rbar ρ z₁.1)
          (roofEnvelope fbar Rbar ρ z₂.1) with hle | hle
      · rw [max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
        exact hhol_ord hle
      · rw [abs_sub_comm, dist_comm,
          max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
        exact hhol_ord hle
    · dsimp only [frozenBaseOp]
      rw [pow_succ', clm_mul_apply, h.baseTransferCLM_apply]
      exact tsum_congr fun j ↦ congrArg (h.normWeight j x.1 * ·)
        (ih ⟨h.inverseBranch j x.1, hinv_S j x⟩ ⟨h.inverseBranch j x.1, hinv_S j x⟩
          ⟨h.inverseBranch j x.1, hinv_S j x⟩).2.2

/-- Uniform multi-step Lasota–Yorke inequality for `baseTransferCLM` on `WeightedHolder`. -/
theorem exists_lasota_yorke_baseTransferCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α) (hβM_α : β₁ ^ γ * M_α < 1)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar) :
    ∃ (N : ℕ) (CL : ℝ), 1 ≤ N ∧ 0 < CL ∧
      ∀ v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ,
        ‖(h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α ^ N) v‖ ≤
          (1 / 4 : ℝ) * ‖v‖ + CL * ∫ x, |v.extZero x| ∂νbar := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  set κ : ℝ := β₁ ^ γ * M_α
  have hκ_pos : 0 < κ := mul_pos (Real.rpow_pos_of_pos h.beta_pos γ) (by positivity)
  have h1_sub_ρ : 0 < α * (1 - ρ) := mul_pos hα0 (sub_pos.mpr hρ1)
  obtain ⟨V₀_nat, hV₀_pow⟩ := exists_pow_le_of_lt_one_aux (Real.exp_pos (-α * (1 - ρ))).le
    (Real.exp_lt_one_iff.mpr (by nlinarith)) (show 0 < 1 / (2 * M_α) by positivity)
  set V₀ : ℝ := (V₀_nat : ℝ)
  set K_V : ℝ := M_α * Real.exp (α * ρ * V₀)
  have hK_V_pos : 0 < K_V := by positivity
  have hiter_sup : ∀ (n : ℕ) (v : WeightedHolder S V α γ) (y : S),
      |(L0 ^ n) v y| ≤
        ((1 / 2 : ℝ) ^ n * Real.exp (α * V y.1) + 2 * K_V) * v.supSeminorm := by
    intro n
    suffices h_ind : ∀ k : ℕ, ∀ (v : WeightedHolder S V α γ) (y : S),
        |(L0 ^ k) v y| ≤
          ((1 / 2 : ℝ) ^ k * Real.exp (α * V y.1) + (2 - (1 / 2 : ℝ) ^ (k - 1)) * K_V) *
            v.supSeminorm by
      intro v y
      refine (h_ind n v y).trans (mul_le_mul_of_nonneg_right ?_ v.supSeminorm_nonneg)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n - 1), hK_V_pos.le]
    intro k; induction k with
    | zero =>
      intro v y
      have h1 : (L0 ^ 0) v y = v y := rfl
      rw [h1]
      simp only [pow_zero, one_mul, Nat.zero_sub]
      calc |v y| ≤ v.supSeminorm * Real.exp (α * V y.1) := v.abs_apply_le_supSeminorm y
        _ ≤ (Real.exp (α * V y.1) + (2 - 1) * K_V) * v.supSeminorm := by
            nlinarith [hK_V_pos.le, v.supSeminorm_nonneg]
    | succ k ih =>
      intro v y
      have hstep_base : M_α * Real.exp (α * ρ * V y.1) ≤
          (1 / 2 : ℝ) * Real.exp (α * V y.1) + K_V := by
        by_cases hyV : V y.1 ≤ V₀
        · have hexp : Real.exp (α * ρ * V y.1) ≤ Real.exp (α * ρ * V₀) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyV (by positivity))
          have h1 : M_α * Real.exp (α * ρ * V y.1) ≤ K_V :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          linarith [Real.exp_pos (α * V y.1)]
        · have hy_gt : V₀ ≤ V y.1 := (not_le.mp hyV).le
          have h1 : Real.exp (-α * (1 - ρ) * V y.1) ≤ (Real.exp (-α * (1 - ρ))) ^ V₀_nat := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hm := mul_le_mul_of_nonneg_left hy_gt (mul_pos hα0 (sub_pos.mpr hρ1)).le
            dsimp only [V₀] at hm
            linarith
          have h2 : M_α * Real.exp (-α * (1 - ρ) * V y.1) ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left (h1.trans hV₀_pow) (by positivity)).trans_eq
              (by field_simp [show (M_α : ℝ) ≠ 0 by positivity])
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (α * V y.1)).le
          have hid : M_α * Real.exp (-α * (1 - ρ) * V y.1) * Real.exp (α * V y.1) =
              M_α * Real.exp (α * ρ * V y.1) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [hid] at h3; linarith [hK_V_pos]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp only [zero_add, pow_one, Nat.sub_self, pow_zero]
        have hs1 := (h.baseTransferCLM_seminorm_step hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α v).1 y
        change |L0 v y| ≤ M_α * v.supSeminorm * Real.exp (α * ρ * V y.1) at hs1
        have hm := mul_le_mul_of_nonneg_right hstep_base v.supSeminorm_nonneg
        calc |L0 v y| ≤ (M_α * Real.exp (α * ρ * V y.1)) * v.supSeminorm :=
              hs1.trans_eq (by ring)
          _ ≤ ((1 / 2 : ℝ) * Real.exp (α * V y.1) + 1 * K_V) * v.supSeminorm := by
              simpa only [one_mul] using hm
          _ = ((1 / 2 : ℝ) * Real.exp (α * V y.1) + (2 - 1) * K_V) * v.supSeminorm := by ring
      · rw [pow_succ', clm_mul_apply, h.baseTransferCLM_apply]
        have hinv_S : ∀ j : J, h.inverseBranch j y.1 ∈ S :=
          fun j ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
        let uk := (L0 ^ k) v
        have hsum_uk : Summable
            (fun j : J ↦ h.normWeight j y.1 * uk ⟨h.inverseBranch j y.1, hinv_S j⟩) :=
          Summable.of_norm_bounded
            (((hM_α y.1).1).mul_left (uk.supSeminorm * Real.exp (α * ρ * V y.1))) fun j ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
              have hv := uk.abs_apply_le_supSeminorm ⟨h.inverseBranch j y.1, hinv_S j⟩
              dsimp only [V] at hv ⊢
              rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2, mul_add, ← mul_assoc,
                Real.exp_add] at hv
              exact (mul_le_mul_of_nonneg_left hv (h.normWeight_pos j y.1).le).trans_eq (by ring)
        set ck : ℝ := (2 - (1 / 2 : ℝ) ^ (k - 1)) * K_V
        have hpt_j : ∀ j : J,
            |h.normWeight j y.1 * uk ⟨h.inverseBranch j y.1, hinv_S j⟩| ≤
            ((1 / 2 : ℝ) ^ k * v.supSeminorm * Real.exp (α * ρ * V y.1)) *
              (h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) +
            (ck * v.supSeminorm) * h.normWeight j y.1 := fun j ↦ by
          rw [abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
          have hih := ih v ⟨h.inverseBranch j y.1, hinv_S j⟩
          dsimp only [V] at hih ⊢
          rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j y.2, mul_add, ← mul_assoc,
            Real.exp_add] at hih
          exact (mul_le_mul_of_nonneg_left hih (h.normWeight_pos j y.1).le).trans_eq
            (by dsimp only [ck]; ring)
        have hdom := (((hM_α y.1).1).mul_left
          ((1 / 2 : ℝ) ^ k * v.supSeminorm * Real.exp (α * ρ * V y.1))).add
          ((h.summable_normWeight y.1).mul_left (ck * v.supSeminorm))
        have htsum_le : |∑' j : J, h.normWeight j y.1 * uk ⟨h.inverseBranch j y.1, hinv_S j⟩| ≤
            ((1 / 2 : ℝ) ^ k * M_α * Real.exp (α * ρ * V y.1) + ck) * v.supSeminorm := by
          calc |∑' j : J, _| ≤ ∑' j : J, |_| := abs_tsum_le_tsum_abs_aux hsum_uk
            _ ≤ ∑' j : J, _ := hsum_uk.abs.tsum_le_tsum hpt_j hdom
            _ = ((1 / 2 : ℝ) ^ k * v.supSeminorm * Real.exp (α * ρ * V y.1)) *
                  (∑' j : J, h.normWeight j y.1 * Real.exp (α * (Rj j : ℝ))) +
                (ck * v.supSeminorm) * (∑' j : J, h.normWeight j y.1) := by
                rw [(((hM_α y.1).1).mul_left _).tsum_add ((h.summable_normWeight y.1).mul_left _),
                  tsum_mul_left, tsum_mul_left]
            _ ≤ ((1 / 2 : ℝ) ^ k * v.supSeminorm * Real.exp (α * ρ * V y.1)) * M_α +
                (ck * v.supSeminorm) * 1 := by
                rw [h.tsum_normWeight y.1]
                exact add_le_add (mul_le_mul_of_nonneg_left (hM_α y.1).2
                  (mul_nonneg (mul_nonneg (by positivity) v.supSeminorm_nonneg)
                    (Real.exp_pos _).le)) le_rfl
            _ = ((1 / 2 : ℝ) ^ k * M_α * Real.exp (α * ρ * V y.1) + ck) * v.supSeminorm := by ring
        refine htsum_le.trans (mul_le_mul_of_nonneg_right ?_ v.supSeminorm_nonneg)
        have hm := mul_le_mul_of_nonneg_left hstep_base (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)
        have hpow_id : (1 / 2 : ℝ) ^ k + (2 - (1 / 2 : ℝ) ^ (k - 1)) = 2 - (1 / 2 : ℝ) ^ k := by
          have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          conv_lhs => arg 1; rw [hk_eq, pow_succ']
          conv_rhs => rw [hk_eq, pow_succ']
          ring
        rw [Nat.add_sub_cancel]
        dsimp only [ck]
        rw [mul_assoc ((1 / 2 : ℝ) ^ k) M_α (Real.exp (α * ρ * V y.1))]
        calc (1 / 2 : ℝ) ^ k * (M_α * Real.exp (α * ρ * V y.1)) +
              (2 - (1 / 2 : ℝ) ^ (k - 1)) * K_V
          _ ≤ (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * Real.exp (α * V y.1) + K_V) +
              (2 - (1 / 2 : ℝ) ^ (k - 1)) * K_V := add_le_add hm le_rfl
          _ = (1 / 2 : ℝ) ^ (k + 1) * Real.exp (α * V y.1) +
              ((1 / 2 : ℝ) ^ k + (2 - (1 / 2 : ℝ) ^ (k - 1))) * K_V := by rw [pow_succ']; ring
          _ = (1 / 2 : ℝ) ^ (k + 1) * Real.exp (α * V y.1) + (2 - (1 / 2 : ℝ) ^ k) * K_V := by
              rw [hpow_id]
  set C_sup : ℝ := 1 + 2 * K_V
  have hC_sup_pos : 0 < C_sup := by positivity
  have hsup_all : ∀ (n : ℕ) (v : WeightedHolder S V α γ),
      ((L0 ^ n) v).supSeminorm ≤ C_sup * v.supSeminorm := fun n v ↦
    ((L0 ^ n) v).supSeminorm_le_of_bound (mul_nonneg hC_sup_pos.le v.supSeminorm_nonneg) fun y ↦ by
      have h1 := hiter_sup n v y
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hexp1 : 1 ≤ Real.exp (α * V y.1) :=
        Real.one_le_exp (mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _))
      have h2 : (1 / 2 : ℝ) ^ n * Real.exp (α * V y.1) + 2 * K_V ≤
          C_sup * Real.exp (α * V y.1) := by dsimp only [C_sup]; nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 v.supSeminorm_nonneg).trans_eq (by ring))
  set K_hol : ℝ := (h.normWeightLip * M_α * C_sup) / (1 - κ)
  have hK_hol0 : 0 ≤ K_hol := div_nonneg
    (mul_nonneg (mul_nonneg h.normWeightLip_nonneg (by positivity)) hC_sup_pos.le)
    (sub_pos.mpr hβM_α).le
  have hhol_all : ∀ (n : ℕ) (v : WeightedHolder S V α γ),
      ((L0 ^ n) v).holSeminorm ≤ κ ^ n * v.holSeminorm + K_hol * v.supSeminorm := by
    intro n; induction n with
    | zero => intro v
              have h1 : (L0 ^ 0) v = v := rfl
              rw [h1, pow_zero, one_mul]
              exact le_add_of_nonneg_right (mul_nonneg hK_hol0 v.supSeminorm_nonneg)
    | succ n ih =>
      intro v
      rw [pow_succ', clm_mul_apply]
      have hstep := (h.baseTransferCLM_seminorm_step hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
        ((L0 ^ n) v)).2
      have hsup_n := hsup_all n v
      have hih := ih v
      have h1 : κ * ((L0 ^ n) v).holSeminorm ≤
          κ * (κ ^ n * v.holSeminorm + K_hol * v.supSeminorm) :=
        mul_le_mul_of_nonneg_left hih hκ_pos.le
      have h2 : (h.normWeightLip * M_α) * ((L0 ^ n) v).supSeminorm ≤
          (h.normWeightLip * M_α * C_sup) * v.supSeminorm :=
        (mul_le_mul_of_nonneg_left hsup_n
          (mul_nonneg h.normWeightLip_nonneg (by positivity))).trans_eq (by ring)
      have hid : κ * K_hol + h.normWeightLip * M_α * C_sup = K_hol := by
        dsimp only [K_hol]; field_simp [(sub_pos.mpr hβM_α).ne']; ring
      calc (L0 ((L0 ^ n) v)).holSeminorm
        _ ≤ κ * (κ ^ n * v.holSeminorm + K_hol * v.supSeminorm) +
              (h.normWeightLip * M_α * C_sup) * v.supSeminorm :=
          hstep.trans (add_le_add h1 h2)
        _ = κ ^ (n + 1) * v.holSeminorm + (κ * K_hol + h.normWeightLip * M_α * C_sup) *
              v.supSeminorm := by rw [pow_succ']; ring
        _ = κ ^ (n + 1) * v.holSeminorm + K_hol * v.supSeminorm := by rw [hid]
  set δB : ℝ := min 1 (1 / (8 * (K_hol + 1)))
  have hδB_pos : 0 < δB := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hδB_le1 : δB ≤ 1 := min_le_left _ _
  have hδB_Kh : δB * K_hol ≤ 1 / 8 := calc
    δB * K_hol ≤ (1 / (8 * (K_hol + 1))) * (K_hol + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) hK_hol0 (by positivity)
    _ = 1 / 8 := by field_simp [show (K_hol + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨V₂_nat, hV₂_pow⟩ := exists_pow_le_of_lt_one_aux (Real.exp_pos (-α)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0)) (show 0 < 1 / (32 * K_V) by positivity)
  set I_w : ℝ := ∫ x, Real.exp (α * V x) ∂νbar
  have hI_w_pos : 0 < I_w :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt_w fun x ↦
        Real.one_le_exp (mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)))
  obtain ⟨V₁_m, hV₁_pow⟩ := exists_pow_le_of_lt_one_aux (Real.exp_pos (-α)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0)) (show 0 < 1 / (4 * I_w) by positivity)
  set V₁ : ℝ := ((max V₂_nat V₁_m : ℕ) : ℝ)
  let S_bdd : Set Q := { z : Q | z ∈ S ∧ V z ≤ V₁ }
  have hSbdd_m : MeasurableSet S_bdd := hSm.inter (measurableSet_le hVm measurable_const)
  have hSbdd_ge : (1 / 2 : ℝ) ≤ νbar.real S_bdd := by
    have hcompl_le : νbar.real S_bddᶜ ≤ 1 / 2 := by
      have hsub : S_bddᶜ ⊆ Sᶜ ∪ { z : Q | V₁ < V z } := fun z hz ↦ by
        by_cases hzS : z ∈ S
        · exact Or.inr (not_le.mp fun hle ↦ hz ⟨hzS, hle⟩)
        · exact Or.inl hzS
      have hSc_r : νbar.real Sᶜ = 0 := by simp [measureReal_def, hSc]
      have hmarkov : νbar.real { z : Q | V₁ < V z } ≤ 1 / 2 := by
        have hm_gt : MeasurableSet { z : Q | V₁ < V z } := measurableSet_lt measurable_const hVm
        have h1 : Real.exp (α * V₁) * νbar.real { z : Q | V₁ < V z } ≤ I_w := by
          have hc : ∫ _z in { z : Q | V₁ < V z }, Real.exp (α * V₁) ∂νbar =
              Real.exp (α * V₁) * νbar.real { z : Q | V₁ < V z } := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [← hc]
          exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hInt_w.integrableOn hm_gt fun z hz ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hα0.le)).trans
            (setIntegral_le_integral hInt_w (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
        have hexp_neg : Real.exp (-α * V₁) * I_w ≤ 1 / 4 := by
          have hp : Real.exp (-α * V₁) ≤ (Real.exp (-α)) ^ V₁_m := by
            rw [← Real.exp_nat_mul]
            have hle : (V₁_m : ℝ) ≤ V₁ := by
              dsimp only [V₁]; exact_mod_cast le_max_right V₂_nat V₁_m
            exact Real.exp_le_exp.mpr (by nlinarith)
          calc Real.exp (-α * V₁) * I_w
            _ ≤ (1 / (4 * I_w)) * I_w :=
                mul_le_mul_of_nonneg_right (hp.trans hV₁_pow) hI_w_pos.le
            _ = 1 / 4 := by field_simp [hI_w_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-α * V₁)).le
        have hid : Real.exp (-α * V₁) * (Real.exp (α * V₁) * νbar.real { z : Q | V₁ < V z }) =
            νbar.real { z : Q | V₁ < V z } := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
        rw [hid] at h2; linarith
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
    have htot := measureReal_add_measureReal_compl (μ := νbar) hSbdd_m
    rw [probReal_univ] at htot; linarith
  obtain ⟨n₀, hn₀⟩ := exists_pow_le_of_lt_one_aux hκ_pos.le hβM_α
    (show 0 < δB / (4 * Real.exp (α * V₁)) by positivity)
  set n₁ : ℕ := max 4 n₀
  have hκ_n₁_exp : κ ^ n₁ * Real.exp (α * V₁) ≤ δB / 4 := calc
    κ ^ n₁ * Real.exp (α * V₁) ≤ κ ^ n₀ * Real.exp (α * V₁) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ_pos.le hβM_α.le (le_max_right 4 n₀))
        (Real.exp_pos _).le
    _ ≤ (δB / (4 * Real.exp (α * V₁))) * Real.exp (α * V₁) :=
      mul_le_mul_of_nonneg_right hn₀ (Real.exp_pos _).le
    _ = δB / 4 := by field_simp [(Real.exp_pos (α * V₁)).ne']
  have hκ_n₁ : κ ^ n₁ ≤ 1 / 4 := by
    have h1 : κ ^ n₁ ≤ κ ^ n₁ * Real.exp (α * V₁) :=
      le_mul_of_one_le_right (pow_nonneg hκ_pos.le n₁)
        (Real.one_le_exp (mul_nonneg hα0.le (Nat.cast_nonneg _)))
    linarith
  set D₁ : ℝ := Real.exp (h.jacDist * β₁ + h.invDensityLip * β₁ + h.invDensityLip)
  set C₁ : ℝ := 2 * D₁ ^ n₁ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hone_block : ∀ u : WeightedHolder S V α γ,
      ((L0 ^ n₁) u).supSeminorm + δB * ((L0 ^ n₁) u).holSeminorm ≤
        (1 / 2 : ℝ) * (u.supSeminorm + δB * u.holSeminorm) +
          C₁ * ∫ x, |u.extZero x| ∂νbar := fun u ↦ by
    set I_u : ℝ := ∫ x, |u.extZero x| ∂νbar
    have hI_u0 : 0 ≤ I_u := integral_nonneg fun _ ↦ abs_nonneg _
    have hsup_b : ((L0 ^ n₁) u).supSeminorm ≤
        (1 / 8 : ℝ) * u.supSeminorm + (δB / 4) * u.holSeminorm + C₁ * I_u := by
      refine ((L0 ^ n₁) u).supSeminorm_le_of_bound
        (by linarith [u.supSeminorm_nonneg, mul_nonneg hδB_pos.le u.holSeminorm_nonneg,
          mul_nonneg hC₁_pos.le hI_u0]) fun y ↦ ?_
      by_cases hyV : V₁ < V y.1
      · have h1 := hiter_sup n₁ u y
        have hp4 : (1 / 2 : ℝ) ^ n₁ ≤ 1 / 16 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left 4 n₀)).trans (by norm_num)
        have hKV_decay : 2 * K_V ≤ (1 / 16 : ℝ) * Real.exp (α * V y.1) := by
          have hv2 : (V₂_nat : ℝ) ≤ V y.1 :=
            (show (V₂_nat : ℝ) ≤ V₁ by
              dsimp only [V₁]; exact_mod_cast le_max_left V₂_nat V₁_m).trans hyV.le
          have hexp : Real.exp (-α * V y.1) ≤ (Real.exp (-α)) ^ V₂_nat := by
            rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
          have h2 : 2 * K_V * Real.exp (-α * V y.1) ≤ 1 / 16 :=
            (mul_le_mul_of_nonneg_left (hexp.trans hV₂_pow) (by positivity)).trans_eq
              (by field_simp [hK_V_pos.ne']; ring)
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (α * V y.1)).le
          have hid : 2 * K_V * Real.exp (-α * V y.1) * Real.exp (α * V y.1) = 2 * K_V := by
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
          rwa [hid] at h3
        calc |(L0 ^ n₁) u y|
          _ ≤ ((1 / 16 : ℝ) * Real.exp (α * V y.1) +
                (1 / 16 : ℝ) * Real.exp (α * V y.1)) * u.supSeminorm :=
            h1.trans (mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_right hp4 (Real.exp_pos _).le) hKV_decay)
              u.supSeminorm_nonneg)
          _ = ((1 / 8 : ℝ) * u.supSeminorm) * Real.exp (α * V y.1) := by ring
          _ ≤ ((1 / 8 : ℝ) * u.supSeminorm + (δB / 4) * u.holSeminorm + C₁ * I_u) *
                Real.exp (α * V y.1) :=
            mul_le_mul_of_nonneg_right
              (by linarith [mul_nonneg hδB_pos.le u.holSeminorm_nonneg,
                mul_nonneg hC₁_pos.le hI_u0]) (Real.exp_pos _).le
      · have hy_le : V y.1 ≤ V₁ := not_lt.mp hyV
        have hpt_z : ∀ z ∈ S_bdd, |(L0 ^ n₁) u y| ≤
            (δB / 4) * u.holSeminorm +
              D₁ ^ n₁ * ((L0 ^ n₁) u.abs).extZero z := fun z hz ↦ by
          let zS : S := ⟨z, hz.1⟩
          obtain ⟨_, hz_lip, hdiag⟩ :=
            h.frozenBaseOp_estimates hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α u n₁ y y zS
          have hz_est := (h.frozenBaseOp_estimates hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α u
            n₁ y zS zS).1
          rw [← hdiag]
          have hmax_le : max (Real.exp (α * V y.1)) (Real.exp (α * V z)) ≤ Real.exp (α * V₁) :=
            max_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_le hα0.le))
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hα0.le))
          have hdist1 : dist y.1 z ^ γ ≤ 1 :=
            Real.rpow_le_one dist_nonneg (h.dist_le_one y.1 z) hγ0.le
          have hlip_le : |h.frozenBaseOp hρ0 n₁ u y y - h.frozenBaseOp hρ0 n₁ u y zS| ≤
              (δB / 4) * u.holSeminorm := by
            calc |h.frozenBaseOp hρ0 n₁ u y y - h.frozenBaseOp hρ0 n₁ u y zS|
              _ ≤ (κ ^ n₁ * Real.exp (α * V₁)) * u.holSeminorm * 1 :=
                  hz_lip.trans ((mul_le_mul
                    (mul_le_mul_of_nonneg_left hmax_le
                      (mul_nonneg (pow_nonneg hκ_pos.le n₁) u.holSeminorm_nonneg))
                    hdist1 (Real.rpow_nonneg dist_nonneg γ)
                    (mul_nonneg (mul_nonneg (pow_nonneg hκ_pos.le n₁) u.holSeminorm_nonneg)
                      (Real.exp_pos _).le)).trans_eq (by ring))
              _ ≤ (δB / 4) * u.holSeminorm := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right hκ_n₁_exp u.holSeminorm_nonneg
          have htri := abs_sub_le (h.frozenBaseOp hρ0 n₁ u y y)
            (h.frozenBaseOp hρ0 n₁ u y zS) 0
          simp only [sub_zero] at htri
          rw [((L0 ^ n₁) u.abs).extZero_of_mem hz.1]
          linarith
        have hu_abs_int := ((L0 ^ n₁) u.abs).integrable_extZero hSm hVm hγ0 hInt_w
        have hset_le := setIntegral_mono_on
          (integrableOn_const (hs := measure_ne_top _ _))
          ((integrableOn_const (hs := measure_ne_top _ _)).add
            (hu_abs_int.const_mul (D₁ ^ n₁)).integrableOn)
          hSbdd_m hpt_z
        simp only [Pi.add_apply] at hset_le
        rw [setIntegral_const, smul_eq_mul,
          integral_add (integrableOn_const (hs := measure_ne_top _ _))
            (hu_abs_int.const_mul (D₁ ^ n₁)).integrableOn,
          setIntegral_const, smul_eq_mul, integral_const_mul] at hset_le
        have hnn_pow : ∀ (m_it : ℕ) (z : S), 0 ≤ (L0 ^ m_it) u.abs z := by
          intro m_it; induction m_it with
          | zero =>
            intro z
            have h0 : (L0 ^ 0) u.abs z = u.abs z := rfl
            rw [h0, WeightedHolder.abs_apply]
            exact abs_nonneg _
          | succ k ih =>
            intro z; rw [pow_succ', clm_mul_apply]
            exact h.baseTransferCLM_nonneg hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α ih z
        have hnn_L : ∀ x : Q, 0 ≤ ((L0 ^ n₁) u.abs).extZero x := fun x ↦ by
          by_cases hx : x ∈ S
          · rw [((L0 ^ n₁) u.abs).extZero_of_mem hx]; exact hnn_pow n₁ ⟨x, hx⟩
          · rw [((L0 ^ n₁) u.abs).extZero_of_notMem hx]
        have hset_le_tot : ∫ z in S_bdd, ((L0 ^ n₁) u.abs).extZero z ∂νbar ≤ I_u := by
          have h1 := setIntegral_le_integral (s := S_bdd) hu_abs_int (ae_of_all _ hnn_L)
          have hinv_int : ∀ k : ℕ, ∫ z, ((L0 ^ k) u.abs).extZero z ∂νbar = I_u := by
            intro k; induction k with
            | zero =>
              have h0 : (L0 ^ 0) u.abs = u.abs := rfl
              rw [h0]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only
              by_cases hx : x ∈ S
              · rw [u.abs.extZero_of_mem hx, u.extZero_of_mem hx]; rfl
              · rw [u.abs.extZero_of_notMem hx, u.extZero_of_notMem hx, abs_zero]
            | succ k ihk =>
              rw [pow_succ', clm_mul_apply]
              have hd := h.intCLM_baseTransferCLM hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
                hM_α1 hM_α hInt_w ((L0 ^ k) u.abs)
              exact hd.trans ihk
          exact h1.trans_eq (hinv_int n₁)
        have hdiv : |(L0 ^ n₁) u y| ≤ (δB / 4) * u.holSeminorm + (2 * D₁ ^ n₁) * I_u := by
          have h1 : νbar.real S_bdd * |(L0 ^ n₁) u y| ≤
              νbar.real S_bdd * ((δB / 4) * u.holSeminorm) + D₁ ^ n₁ * I_u :=
            hset_le.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hset_le_tot (pow_nonneg (Real.exp_pos _).le n₁)))
          by_cases hle_triv : |(L0 ^ n₁) u y| ≤ (δB / 4) * u.holSeminorm
          · linarith [mul_nonneg (show 0 ≤ 2 * D₁ ^ n₁ from mul_nonneg zero_le_two
              (pow_nonneg (Real.exp_pos _).le n₁)) hI_u0]
          · have hpos : 0 ≤ |(L0 ^ n₁) u y| - (δB / 4) * u.holSeminorm :=
              sub_nonneg.mpr (not_le.mp hle_triv).le
            have h3 := mul_le_mul_of_nonneg_right hSbdd_ge hpos
            linarith
        have hdiv' : |(L0 ^ n₁) u y| ≤
            (1 / 8 : ℝ) * u.supSeminorm + (δB / 4) * u.holSeminorm + C₁ * I_u := by
          have hC₁_eq : C₁ * I_u = (2 * D₁ ^ n₁) * I_u + I_u := by dsimp only [C₁]; ring
          linarith [u.supSeminorm_nonneg, hI_u0]
        exact hdiv'.trans (le_mul_of_one_le_right
          (by linarith [u.supSeminorm_nonneg,
            mul_nonneg hδB_pos.le u.holSeminorm_nonneg, mul_nonneg hC₁_pos.le hI_u0])
          (Real.one_le_exp (mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _))))
    have hhol_b := hhol_all n₁ u
    have h1 : δB * (κ ^ n₁ * u.holSeminorm) ≤ (δB / 4) * u.holSeminorm := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hκ_n₁ hδB_pos.le]) u.holSeminorm_nonneg
    have h2 : δB * (K_hol * u.supSeminorm) ≤ (1 / 8 : ℝ) * u.supSeminorm := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδB_Kh u.supSeminorm_nonneg
    have h3 := mul_le_mul_of_nonneg_left hhol_b hδB_pos.le
    rw [mul_add] at h3
    linarith [u.supSeminorm_nonneg]
  obtain ⟨q₀, hq₀⟩ := exists_pow_le_of_lt_one_aux (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (show 0 < δB / 4 by positivity)
  set q : ℕ := q₀ + 1
  have hpow_q : (1 / 2 : ℝ) ^ q ≤ δB / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ q₀)).trans hq₀
  have hl1_noninc : ∀ (k : ℕ) (u : WeightedHolder S V α γ),
      ∫ x, |((L0 ^ k) u).extZero x| ∂νbar ≤ ∫ x, |u.extZero x| ∂νbar := by
    intro k; induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', clm_mul_apply]
      have hpt : ∀ x : Q, |(L0 ((L0 ^ k) u)).extZero x| ≤
          (L0 ((L0 ^ k) u).abs).extZero x := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [(L0 _).extZero_of_mem hx, (L0 _).extZero_of_mem hx]
          exact h.abs_baseTransferCLM_le hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α _ ⟨x, hx⟩
        · rw [(L0 _).extZero_of_notMem hx, (L0 _).extZero_of_notMem hx, abs_zero]
      have hle := integral_mono
        ((L0 ((L0 ^ k) u)).integrable_extZero hSm hVm hγ0 hInt_w).abs
        ((L0 ((L0 ^ k) u).abs).integrable_extZero hSm hVm hγ0 hInt_w) hpt
      have hd := h.intCLM_baseTransferCLM hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
        hM_α1 hM_α hInt_w ((L0 ^ k) u).abs
      have habs_eq : ∫ x, ((L0 ^ k) u).abs.extZero x ∂νbar =
          ∫ x, |((L0 ^ k) u).extZero x| ∂νbar :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          by_cases hx : x ∈ S
          · rw [((L0 ^ k) u).abs.extZero_of_mem hx, ((L0 ^ k) u).extZero_of_mem hx]; rfl
          · rw [((L0 ^ k) u).abs.extZero_of_notMem hx, ((L0 ^ k) u).extZero_of_notMem hx,
              abs_zero])
      exact (hle.trans_eq (hd.trans habs_eq)).trans (ih u)
  have hiter_clean : ∀ (j : ℕ) (v : WeightedHolder S V α γ),
      ((L0 ^ (j * n₁)) v).supSeminorm + δB * ((L0 ^ (j * n₁)) v).holSeminorm ≤
        (1 / 2 : ℝ) ^ j * (v.supSeminorm + δB * v.holSeminorm) +
          (2 - (1 / 2 : ℝ) ^ j) * (2 * C₁) * ∫ x, |v.extZero x| ∂νbar := by
    intro j; induction j with
    | zero =>
      intro v
      have h0 : (L0 ^ (0 * n₁)) v = v := by simp
      rw [h0, pow_zero, one_mul]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 - 1) * (2 * C₁))
        (integral_nonneg (μ := νbar) fun x ↦ abs_nonneg (v.extZero x))]
    | succ j ih =>
      intro v
      rw [show (j + 1) * n₁ = n₁ + j * n₁ by ring, pow_add, clm_mul_apply]
      have h1 := hone_block ((L0 ^ (j * n₁)) v)
      have h2 := hl1_noninc (j * n₁) v
      have h3 := ih v
      set Iv : ℝ := ∫ x, |v.extZero x| ∂νbar
      have hIv0 : 0 ≤ Iv := integral_nonneg fun _ ↦ abs_nonneg _
      have hstep : ((L0 ^ n₁) ((L0 ^ (j * n₁)) v)).supSeminorm +
          δB * ((L0 ^ n₁) ((L0 ^ (j * n₁)) v)).holSeminorm ≤
          (1 / 2 : ℝ) * (((L0 ^ (j * n₁)) v).supSeminorm + δB * ((L0 ^ (j * n₁)) v).holSeminorm) +
            C₁ * Iv :=
        h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hC₁_pos.le))
      calc ((L0 ^ n₁) ((L0 ^ (j * n₁)) v)).supSeminorm +
            δB * ((L0 ^ n₁) ((L0 ^ (j * n₁)) v)).holSeminorm
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (v.supSeminorm + δB * v.holSeminorm) +
              (2 - (1 / 2 : ℝ) ^ j) * (2 * C₁) * Iv) + C₁ * Iv :=
            hstep.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) le_rfl)
        _ = (1 / 2 : ℝ) ^ (j + 1) * (v.supSeminorm + δB * v.holSeminorm) +
              ((2 - (1 / 2 : ℝ) ^ (j + 1)) * (2 * C₁) - C₁) * Iv := by
            rw [pow_succ']; ring
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) * (v.supSeminorm + δB * v.holSeminorm) +
              (2 - (1 / 2 : ℝ) ^ (j + 1)) * (2 * C₁) * Iv := by
            nlinarith
  refine ⟨q * n₁, δB⁻¹ * (4 * C₁),
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero q₀) (by positivity)),
    by positivity, fun v ↦ ?_⟩
  have hq := hiter_clean q v
  set Iv : ℝ := ∫ x, |v.extZero x| ∂νbar
  have hIv0 : 0 ≤ Iv := integral_nonneg fun _ ↦ abs_nonneg _
  have hnorm_le : δB * ‖(L0 ^ (q * n₁)) v‖ ≤
      ((L0 ^ (q * n₁)) v).supSeminorm + δB * ((L0 ^ (q * n₁)) v).holSeminorm := by
    rw [WeightedHolder.norm_def, mul_add]
    exact add_le_add (mul_le_of_le_one_left ((L0 ^ (q * n₁)) v).supSeminorm_nonneg hδB_le1) le_rfl
  have hinit_le : v.supSeminorm + δB * v.holSeminorm ≤ ‖v‖ := by
    rw [WeightedHolder.norm_def]
    exact add_le_add le_rfl (mul_le_of_le_one_left v.holSeminorm_nonneg hδB_le1)
  have h2_le : (2 - (1 / 2 : ℝ) ^ q) * (2 * C₁) ≤ 4 * C₁ := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q, hC₁_pos.le]
  have hcomb : δB * ‖(L0 ^ (q * n₁)) v‖ ≤ (δB / 4) * ‖v‖ + (4 * C₁) * Iv :=
    hnorm_le.trans (hq.trans (add_le_add
      (mul_le_mul hpow_q hinit_le
        (add_nonneg v.supSeminorm_nonneg (mul_nonneg hδB_pos.le v.holSeminorm_nonneg))
        (by positivity))
      (mul_le_mul_of_nonneg_right h2_le hIv0)))
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hδB_pos.le)
  rw [inv_mul_cancel_left₀ hδB_pos.ne'] at hmul
  refine hmul.trans_eq ?_
  field_simp [hδB_pos.ne']

/-- Reduced base operator `v ↦ L_0 v - (∫ v dνbar) • 1` on `WeightedHolder`. -/
noncomputable def reducedBaseCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α -
    (WeightedHolder.intCLM (measurableSet_goodRoofSet h.measurable_f hRm ρ)
      (measurable_roofEnvelope h.measurable_f hRm ρ) hγ0 hInt_w).smulRight
      (WeightedHolder.one fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _))

/-- Uniform spectral-gap contraction: some iterate of `reducedBaseCLM` has operator norm `≤ 1 / 2`.
-/
theorem exists_pow_norm_le_half_reducedBaseCLM (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α) (hβM_α : β₁ ^ γ * M_α < 1)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar) :
    ∃ M : ℕ, 1 ≤ M ∧
      ‖(h.reducedBaseCLM hRm hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w) ^ M‖ ≤ 1 / 2 := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hV_nn : ∀ x : S, 0 ≤ α * V x.1 :=
    fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  let ℓ0 := WeightedHolder.intCLM hSm hVm hγ0 hInt_w
  let e1 : WeightedHolder S V α γ := WeightedHolder.one hV_nn
  let R_op := h.reducedBaseCLM hRm hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w
  have hL0_one : L0 e1 = e1 :=
    h.baseTransferCLM_one hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hℓ0_one : ℓ0 e1 = 1 :=
    WeightedHolder.intCLM_one hSm hSc hVm hV_nn hγ0 hInt_w
  have hℓ0_L0 : ∀ u, ℓ0 (L0 u) = ℓ0 u :=
    h.intCLM_baseTransferCLM hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w
  have hR_pow : ∀ {n : ℕ}, 1 ≤ n → ∀ v, (R_op ^ n) v = (L0 ^ n) (v - (ℓ0 v) • e1) := by
    have hℓ_sub : ∀ (m_r : ℕ) (v : WeightedHolder S V α γ),
        ℓ0 ((L0 ^ m_r) (v - (ℓ0 v) • e1)) = 0 := by
      intro m_r v; induction m_r with
      | zero =>
        have h0 : (L0 ^ 0) (v - (ℓ0 v) • e1) = v - (ℓ0 v) • e1 := rfl
        rw [h0, map_sub, map_smul, hℓ0_one, smul_eq_mul, mul_one, sub_self]
      | succ r ihr => rw [pow_succ', clm_mul_apply, hℓ0_L0]; exact ihr
    intro n hn; induction n with
    | zero => omega
    | succ k ih =>
      intro v
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · simp only [zero_add, pow_one]
        change (L0 - ℓ0.smulRight e1) v = L0 (v - (ℓ0 v) • e1)
        rw [sub_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul, hL0_one]
      · rw [pow_succ', clm_mul_apply, ih hk_pos, pow_succ', clm_mul_apply]
        change (L0 - ℓ0.smulRight e1) ((L0 ^ k) (v - (ℓ0 v) • e1)) =
          L0 ((L0 ^ k) (v - (ℓ0 v) • e1))
        rw [sub_apply, ContinuousLinearMap.smulRight_apply, hℓ_sub k v, zero_smul, sub_zero]
  obtain ⟨N, CL, hN1, hCL_pos, hLY⟩ := h.exists_lasota_yorke_baseTransferCLM hRm hInt hRj_eq
    hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hβM_α hM_α hInt_w
  obtain ⟨C₃, hC₃, β₃, ⟨hβ₃_pos, hβ₃_lt1⟩, hdec_base⟩ := h.exponential_decay_of_correlations_base
  set I_w : ℝ := ∫ x, Real.exp (α * V x) ∂νbar
  set K_proj : ℝ := 1 + |I_w| + 1
  have hK_proj_pos : 0 < K_proj := by positivity
  -- Iterated Lasota–Yorke bound on `L0 ^ (j * N)`
  have hLY_iter : ∀ (j : ℕ) (u : WeightedHolder S V α γ),
      ‖(L0 ^ (j * N)) u‖ ≤
        (1 / 4 : ℝ) ^ j * ‖u‖ + (2 * CL) * ∫ x, |u.extZero x| ∂νbar := by
    suffices h_exact : ∀ (k : ℕ) (u : WeightedHolder S V α γ),
        ‖(L0 ^ (k * N)) u‖ ≤
          (1 / 4 : ℝ) ^ k * ‖u‖ + (2 - (1 / 4 : ℝ) ^ k) * CL * ∫ x, |u.extZero x| ∂νbar by
      intro j u
      refine (h_exact j u).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j, hCL_pos.le])
        (integral_nonneg fun _ ↦ abs_nonneg _)
    intro k; induction k with
    | zero =>
      intro u
      have h0 : (L0 ^ (0 * N)) u = u := by simp
      rw [h0, pow_zero, one_mul]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 - 1) * CL)
        (integral_nonneg (μ := νbar) fun x ↦ abs_nonneg (u.extZero x))]
    | succ k ihk =>
      intro u
      rw [show (k + 1) * N = N + k * N by ring, pow_add, clm_mul_apply]
      have h1 := hLY ((L0 ^ (k * N)) u)
      have hl1_le : ∫ x, |((L0 ^ (k * N)) u).extZero x| ∂νbar ≤
          ∫ x, |u.extZero x| ∂νbar := by
        clear h1 ihk
        set m_it := k * N
        induction m_it with
        | zero => rfl
        | succ d ihd =>
          rw [pow_succ', clm_mul_apply]
          have hpt : ∀ x : Q, |(L0 ((L0 ^ d) u)).extZero x| ≤
              (L0 ((L0 ^ d) u).abs).extZero x := fun x ↦ by
            by_cases hx : x ∈ S
            · rw [(L0 _).extZero_of_mem hx, (L0 _).extZero_of_mem hx]
              exact h.abs_baseTransferCLM_le hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α _ ⟨x, hx⟩
            · rw [(L0 _).extZero_of_notMem hx, (L0 _).extZero_of_notMem hx, abs_zero]
          have hmono := integral_mono
            ((L0 ((L0 ^ d) u)).integrable_extZero hSm hVm hγ0 hInt_w).abs
            ((L0 ((L0 ^ d) u).abs).integrable_extZero hSm hVm hγ0 hInt_w) hpt
          have hd := hℓ0_L0 ((L0 ^ d) u).abs
          have habs_eq : ∫ x, ((L0 ^ d) u).abs.extZero x ∂νbar =
              ∫ x, |((L0 ^ d) u).extZero x| ∂νbar :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only
              by_cases hx : x ∈ S
              · rw [((L0 ^ d) u).abs.extZero_of_mem hx, ((L0 ^ d) u).extZero_of_mem hx]; rfl
              · rw [((L0 ^ d) u).abs.extZero_of_notMem hx, ((L0 ^ d) u).extZero_of_notMem hx,
                  abs_zero])
          exact (hmono.trans_eq (hd.trans habs_eq)).trans ihd
      set Iu : ℝ := ∫ x, |u.extZero x| ∂νbar
      have hIu0 : 0 ≤ Iu := integral_nonneg fun _ ↦ abs_nonneg _
      have h2 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl1_le hCL_pos.le))
      have h3 := ihk u
      calc ‖(L0 ^ N) ((L0 ^ (k * N)) u)‖
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * ‖u‖ + (2 - (1 / 4 : ℝ) ^ k) * CL * Iu) +
              CL * Iu :=
            h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) le_rfl)
        _ = (1 / 4 : ℝ) ^ (k + 1) * ‖u‖ +
              ((2 - (1 / 4 : ℝ) ^ (k + 1)) * CL - (1 / 2 : ℝ) * CL) * Iu := by
            rw [pow_succ']; ring
        _ ≤ (1 / 4 : ℝ) ^ (k + 1) * ‖u‖ + (2 - (1 / 4 : ℝ) ^ (k + 1)) * CL * Iu := by
            nlinarith
  -- Uniform finite-cylinder `L^1`-approximation parameters (independent of `r_blk`!)
  set ε : ℝ := 1 / (16 * CL)
  have hε_pos : 0 < ε := by positivity
  set I_2w : ℝ := ∫ x, Real.exp (2 * α * V x) ∂νbar
  have hI_2w_pos : 0 < I_2w :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt_2w fun x ↦
        Real.one_le_exp (mul_nonneg (by positivity) (roofEnvelope_nonneg _ _ _ _)))
  obtain ⟨Vcut_nat, hVcut_pow⟩ := exists_pow_le_of_lt_one_aux (Real.exp_pos (-α)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0))
    (show 0 < ε / (16 * K_proj * I_2w) by positivity)
  set Vcut : ℝ := (Vcut_nat : ℝ)
  obtain ⟨m_c0, hm_c0⟩ := exists_pow_le_of_lt_one_aux (Real.rpow_pos_of_pos h.beta_pos γ).le
    (Real.rpow_lt_one h.beta_pos.le h.beta_lt_one hγ0)
    (show 0 < ε / (16 * K_proj * Real.exp (α * Vcut)) by positivity)
  set m_cyl : ℕ := m_c0 + 1
  have hm_cyl_pos : (0 : ℝ) < (m_cyl : ℝ) := by exact_mod_cast Nat.succ_pos m_c0
  set η_am : ℝ := ε / (16 * K_proj * I_2w)
  have hη_am_pos : 0 < η_am := by positivity
  set δ_F : ℝ := (ε * η_am) / (16 * K_proj * (m_cyl : ℝ))
  have hδ_F_pos : 0 < δ_F := by positivity
  have hhasSum_P : HasSum (fun j : J ↦ νbar.real (P j)) 1 := by
    have hlin : (∑' j : J, νbar (P j)) = 1 := by
      rw [← measure_iUnion h.pairwise_disjoint h.measurableSet_piece, h.iUnion_piece, measure_univ]
    have hsum_r : Summable (fun j : J ↦ νbar.real (P j)) :=
      ENNReal.summable_toReal (by rw [hlin]; exact ENNReal.one_ne_top)
    have htsum_r : (∑' j : J, νbar.real (P j)) = 1 := by
      have hto := congrArg ENNReal.toReal hlin
      rwa [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top νbar _, ENNReal.toReal_one] at hto
    exact htsum_r ▸ hsum_r.hasSum
  obtain ⟨F, hF_spec⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hhasSum_P).1 (1 - δ_F) (by linarith))
  have hU_meas : MeasurableSet (⋃ j ∈ F, P j) :=
    F.measurableSet_biUnion fun j _ ↦ h.measurableSet_piece j
  have hF_compl : νbar.real (⋃ j ∈ F, P j)ᶜ ≤ δ_F := by
    have hsum_eq : νbar.real (⋃ j ∈ F, P j) = ∑ j ∈ F, νbar.real (P j) := by
      rw [measureReal_def, measure_biUnion_finset
        (fun _ _ _ _ hij ↦ h.pairwise_disjoint hij) fun j _ ↦ h.measurableSet_piece j,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top νbar _]
      rfl
    have hgt : 1 - δ_F < νbar.real (⋃ j ∈ F, P j) := hsum_eq ▸ hF_spec F Subset.rfl
    have hsum_c := measureReal_add_measureReal_compl (μ := νbar) hU_meas
    rw [probReal_univ] at hsum_c; linarith
  classical
  let W_fin : Finset (List J) := wordsOfLength F m_cyl
  let B_out : Set Q := (⋃ u ∈ W_fin, wordPiece fbar P u)ᶜ
  have hBout_m : MeasurableSet B_out :=
    (W_fin.measurableSet_biUnion fun u _ ↦ measurableSet_wordPiece h.measurable_f
      h.measurableSet_piece u).compl
  have hBout_meas : νbar.real B_out ≤ (m_cyl : ℝ) * δ_F := by
    have hcov : B_out = ⋃ i ∈ Finset.range m_cyl, fbar^[i] ⁻¹' (⋃ j ∈ F, P j)ᶜ := by
      dsimp only [B_out, W_fin]
      rw [biUnion_wordPiece_wordsOfLength fbar P F m_cyl]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        Set.mem_iUnion]
      exact ⟨fun hnot ↦ by
        rcases Classical.not_forall.mp hnot with ⟨i, hi1⟩
        rcases Classical.not_imp.mp hi1 with ⟨hi2, hi3⟩
        exact ⟨i, hi2, hi3⟩, fun ⟨i, hi1, hi2⟩ hall ↦ hi2 (hall i hi1)⟩
    rw [hcov]
    have h1 : νbar (⋃ i ∈ Finset.range m_cyl, fbar^[i] ⁻¹' (⋃ j ∈ F, P j)ᶜ) ≤
        ∑ i ∈ Finset.range m_cyl, νbar (fbar^[i] ⁻¹' (⋃ j ∈ F, P j)ᶜ) :=
      measure_biUnion_finset_le _ _
    have h2 : ∀ i : ℕ, νbar (fbar^[i] ⁻¹' (⋃ j ∈ F, P j)ᶜ) = νbar (⋃ j ∈ F, P j)ᶜ :=
      fun i ↦ (h.measurePreserving_inv.iterate i).measure_preimage hU_meas.compl.nullMeasurableSet
    simp_rw [h2] at h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hto
    exact (measureReal_def _ _ ▸ hto).trans
      (mul_le_mul_of_nonneg_left hF_compl (Nat.cast_nonneg _))
  set B_cyl : ℝ := 2 * K_proj * Real.exp (α * Vcut)
  have hB_cyl_pos : 0 < B_cyl := by positivity
  set L_cyl : ℝ := 2 * B_cyl * (β₁ ^ (m_cyl - 1))⁻¹
  have hL_cyl_pos : 0 < L_cyl := by
    have := h.beta_pos; positivity
  obtain ⟨n_dec0, hn_dec0⟩ := exists_pow_le_of_lt_one_aux hβ₃_pos.le hβ₃_lt1
    (show 0 < ε / (C₃ * (B_cyl + L_cyl + 1)) by positivity)
  set n_dec : ℕ := n_dec0 + 1
  -- Now choose `r_blk` AFTER `n_dec` is fixed so `(1/4)^r_blk * ‖L0 ^ n_dec‖ * K_proj ≤ 1 / 4`!
  obtain ⟨r₀, hr₀⟩ := exists_pow_le_of_lt_one_aux (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    (show 0 < 1 / (4 * (‖L0 ^ n_dec‖ + 1) * K_proj) by positivity)
  set r_blk : ℕ := r₀ + 1
  set M_tot : ℕ := r_blk * N + n_dec
  refine ⟨M_tot, by omega, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let v₁ : WeightedHolder S V α γ := ‖v‖⁻¹ • v
    have hv₁_norm : ‖v₁‖ = 1 := by
      dsimp only [v₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    suffices h1_half : ‖(R_op ^ M_tot) v₁‖ ≤ 1 / 2 by
      have hscale : (R_op ^ M_tot) v = ‖v‖ • (R_op ^ M_tot) v₁ := by
        dsimp only [v₁]; rw [map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right h1_half hv_pos.le
    let w : WeightedHolder S V α γ := v₁ - (ℓ0 v₁) • e1
    have hw_mean : ∫ x, w.extZero x ∂νbar = 0 := by
      change ℓ0 w = 0
      dsimp only [w]
      rw [map_sub, map_smul, map_smul, hℓ0_one, smul_eq_mul, smul_eq_mul, mul_one, sub_self]
    have hℓ_bound : |ℓ0 v₁| ≤ |I_w| := by
      calc |ℓ0 v₁| = |∫ x, v₁.extZero x ∂νbar| := rfl
        _ ≤ ∫ x, |v₁.extZero x| ∂νbar := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm v₁.extZero
        _ ≤ ∫ x, ‖v₁‖ * Real.exp (α * V x) ∂νbar :=
            integral_mono (v₁.integrable_extZero hSm hVm hγ0 hInt_w).abs (hInt_w.const_mul _)
              fun x ↦ v₁.abs_extZero_le_norm x
        _ ≤ |I_w| := by rw [hv₁_norm]; simp_rw [one_mul]; exact le_abs_self I_w
    have hw_norm : ‖w‖ ≤ K_proj := by
      calc ‖w‖ ≤ ‖v₁‖ + ‖(ℓ0 v₁) • e1‖ := norm_sub_le _ _
        _ ≤ 1 + |ℓ0 v₁| * ‖e1‖ := by rw [hv₁_norm, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 + |I_w| * 1 := add_le_add le_rfl
            (mul_le_mul hℓ_bound (WeightedHolder.norm_one_le_one hV_nn) (norm_nonneg _)
              (abs_nonneg _))
        _ ≤ K_proj := by dsimp only [K_proj]; linarith
    -- Finite-cylinder step approximation of `w.extZero`
    let S_cut : Set Q := { z : Q | z ∈ S ∧ V z ≤ Vcut }
    let c_word : List J → ℝ := fun u ↦
      if hne : (wordPiece fbar P u ∩ S_cut).Nonempty then
        w ⟨hne.some, hne.some_mem.2.1⟩
      else 0
    have hc_bdd : ∀ u : List J, |c_word u| ≤ K_proj * Real.exp (α * Vcut) := fun u ↦ by
      dsimp only [c_word]
      split_ifs with hne
      · exact (w.abs_apply_le_norm _).trans (mul_le_mul hw_norm
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hne.some_mem.2.2 hα0.le))
          (Real.exp_pos _).le hK_proj_pos.le)
      · rw [abs_zero]; positivity
    let u_raw : Q → ℝ := fun x ↦ ∑ u ∈ W_fin, (wordPiece fbar P u).indicator (fun _ ↦ c_word u) x
    have hu_raw_m : Measurable u_raw :=
      Finset.measurable_sum W_fin fun u _ ↦
        measurable_const.indicator (measurableSet_wordPiece h.measurable_f h.measurableSet_piece u)
    have hdisj_W : ∀ {u₁ u₂ : List J}, u₁ ∈ W_fin → u₂ ∈ W_fin → u₁ ≠ u₂ →
        Disjoint (wordPiece fbar P u₁) (wordPiece fbar P u₂) := fun {u₁ u₂} hu₁ hu₂ hne ↦ by
      have hl₁ : u₁.length = m_cyl := (mem_wordsOfLength.mp hu₁).1
      have hl₂ : u₂.length = m_cyl := (mem_wordsOfLength.mp hu₂).1
      exact @pairwise_disjoint_wordPiece_length Q J fbar P h.pairwise_disjoint m_cyl
        ⟨u₁, hl₁⟩ ⟨u₂, hl₂⟩ (fun heq ↦ hne (congrArg Subtype.val heq))
    have hu_raw_val : ∀ {u : List J} {x : Q}, u ∈ W_fin → x ∈ wordPiece fbar P u →
        u_raw x = c_word u := fun {u x} hu hxu ↦ by
      dsimp only [u_raw]
      rw [Finset.sum_eq_single u
        (fun u' hu' hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hdisj_W hu hu' hne.symm) hxu) _)
        (fun hnot ↦ False.elim (hnot hu)),
        Set.indicator_of_mem hxu]
    have hu_raw_out : ∀ {x : Q}, x ∈ B_out → u_raw x = 0 := fun {x} hx ↦ by
      dsimp only [u_raw]
      exact Finset.sum_eq_zero fun u hu ↦ Set.indicator_of_notMem
        (fun hxu ↦ hx (Set.mem_iUnion₂.mpr ⟨u, hu, hxu⟩)) _
    have hu_raw_bdd : ∀ x : Q, |u_raw x| ≤ K_proj * Real.exp (α * Vcut) := fun x ↦ by
      by_cases hx : x ∈ B_out
      · rw [hu_raw_out hx, abs_zero]; positivity
      · have hmem : x ∈ ⋃ u ∈ W_fin, wordPiece fbar P u := not_not.mp hx
        rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hxu⟩
        rw [hu_raw_val hu hxu]; exact hc_bdd u
    have hu_raw_lip : ∀ x y : Q, |u_raw x - u_raw y| ≤ L_cyl * dist x y := fun x y ↦ by
      by_cases hsep : (m_cyl : ℕ∞) ≤ separationTime fbar P x y
      · have heq : u_raw x = u_raw y := Finset.sum_congr rfl fun u hu ↦ by
          have hl : u.length = m_cyl := (mem_wordsOfLength.mp hu).1
          have hiff := mem_wordPiece_iff_of_le_separationTime h.pairwise_disjoint u
            (hl.symm ▸ hsep)
          by_cases hxu : x ∈ wordPiece fbar P u
          · rw [Set.indicator_of_mem hxu, Set.indicator_of_mem (hiff.mp hxu)]
          · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem (mt hiff.mpr hxu)]
        rw [heq, sub_self, abs_zero]; exact mul_nonneg hL_cyl_pos.le dist_nonneg
      · have hd_ge : β₁ ^ (m_cyl - 1) ≤ dist x y := by
          by_contra hlt
          have h1 : symbolicDist fbar P β₁ x y < β₁ ^ (m_cyl - 1) := by
            rw [← h.dist_eq_symbolic]; exact not_le.mp hlt
          have h2 := le_separationTime_of_symbolicDist_lt h.beta_pos h.beta_lt_one h1
          have hm_eq : ((m_cyl - 1 : ℕ) : ℕ∞) + 1 = (m_cyl : ℕ∞) := by
            dsimp only [m_cyl]; rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          exact hsep (hm_eq ▸ h2)
        have hsum_abs : |u_raw x - u_raw y| ≤ B_cyl := by
          have h1 := hu_raw_bdd x; have h2 := hu_raw_bdd y
          have h3 := abs_sub (u_raw x) (u_raw y)
          dsimp only [B_cyl]; linarith
        have hβ_pos : 0 < β₁ ^ (m_cyl - 1) := pow_pos h.beta_pos _
        calc |u_raw x - u_raw y| ≤ B_cyl := hsum_abs
          _ ≤ 2 * B_cyl := by linarith
          _ = (2 * B_cyl * (β₁ ^ (m_cyl - 1))⁻¹) * β₁ ^ (m_cyl - 1) := by
              rw [mul_assoc, inv_mul_cancel₀ hβ_pos.ne', mul_one]
          _ ≤ L_cyl * dist x y := mul_le_mul_of_nonneg_left hd_ge hL_cyl_pos.le
    -- Pointwise 3-term majorant of `|w.extZero x - u_raw x|` on `S`
    let domFun : Q → ℝ := fun x ↦
      B_out.indicator (fun _ ↦ K_proj * η_am⁻¹) x +
      (K_proj * η_am + 2 * K_proj * Real.exp (-α * Vcut)) * Real.exp (2 * α * V x) +
      (ε / 16)
    have hpt_err : ∀ᵐ x ∂νbar, |w.extZero x - u_raw x| ≤ domFun x := by
      filter_upwards [ae_iff.mpr hSc] with x hxS
      dsimp only [domFun]
      have ht1_nn : 0 ≤ B_out.indicator (fun _ ↦ K_proj * η_am⁻¹) x :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) x
      have ht2_a : 0 ≤ K_proj * η_am * Real.exp (2 * α * V x) := by positivity
      have ht2_b : 0 ≤ 2 * K_proj * Real.exp (-α * Vcut) * Real.exp (2 * α * V x) := by positivity
      by_cases hx_out : x ∈ B_out
      · rw [hu_raw_out hx_out, sub_zero, Set.indicator_of_mem hx_out]
        have hw_x : |w.extZero x| ≤ K_proj * Real.exp (α * V x) :=
          (w.abs_extZero_le_norm x).trans
            (mul_le_mul_of_nonneg_right hw_norm (Real.exp_pos _).le)
        by_cases ham : Real.exp (α * V x) ≤ η_am⁻¹
        · have h1 : K_proj * Real.exp (α * V x) ≤ K_proj * η_am⁻¹ :=
            mul_le_mul_of_nonneg_left ham hK_proj_pos.le
          linarith
        · have ham_gt : η_am⁻¹ ≤ Real.exp (α * V x) := (not_le.mp ham).le
          have h1 : 1 ≤ η_am * Real.exp (α * V x) := by
            have hm := mul_le_mul_of_nonneg_left ham_gt hη_am_pos.le
            rwa [mul_inv_cancel₀ hη_am_pos.ne'] at hm
          have h2 : K_proj * Real.exp (α * V x) ≤ K_proj * η_am * Real.exp (2 * α * V x) := by
            have hm := mul_le_mul_of_nonneg_left h1
              (mul_nonneg hK_proj_pos.le (Real.exp_pos (α * V x)).le)
            calc K_proj * Real.exp (α * V x)
              _ ≤ K_proj * Real.exp (α * V x) * (η_am * Real.exp (α * V x)) := by
                  simpa using hm
              _ = K_proj * η_am * (Real.exp (α * V x) * Real.exp (α * V x)) := by ring
              _ = K_proj * η_am * Real.exp (2 * α * V x) := by
                  rw [← Real.exp_add]; congr 2; ring
          rw [add_mul (K_proj * η_am)]
          have hkp_nn : 0 ≤ K_proj * η_am⁻¹ := by positivity
          linarith [hε_pos.le]
      · have hmem : x ∈ ⋃ u ∈ W_fin, wordPiece fbar P u := not_not.mp hx_out
        rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hxu⟩
        by_cases hx_cut : Vcut < V x
        · have hw_x : |w.extZero x| ≤ K_proj * Real.exp (α * V x) :=
            (w.abs_extZero_le_norm x).trans
              (mul_le_mul_of_nonneg_right hw_norm (Real.exp_pos _).le)
          have hu_x : |u_raw x| ≤ K_proj * Real.exp (α * V x) :=
            (hu_raw_bdd x).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_cut.le hα0.le)) hK_proj_pos.le)
          have hsum2 : |w.extZero x - u_raw x| ≤ 2 * K_proj * Real.exp (α * V x) := by
            have := abs_sub (w.extZero x) (u_raw x); linarith
          have hexp_cut : Real.exp (α * V x) ≤ Real.exp (-α * Vcut) * Real.exp (2 * α * V x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hbound : 2 * K_proj * Real.exp (α * V x) ≤
              2 * K_proj * Real.exp (-α * Vcut) * Real.exp (2 * α * V x) :=
            (mul_le_mul_of_nonneg_left hexp_cut (by positivity)).trans_eq (by ring)
          rw [add_mul (K_proj * η_am)]
          linarith [hε_pos.le]
        · have hx_le : V x ≤ Vcut := not_lt.mp hx_cut
          have hne_u : (wordPiece fbar P u ∩ S_cut).Nonempty := ⟨x, hxu, hxS, hx_le⟩
          rw [hu_raw_val hu hxu, w.extZero_of_mem hxS]
          dsimp only [c_word]
          simp only [hne_u, ↓reduceDIte]
          have hd_le : dist x hne_u.some ≤ β₁ ^ m_cyl := by
            have hl : u.length = m_cyl := (mem_wordsOfLength.mp hu).1
            exact hl ▸ h.dist_le_of_mem_wordPiece hxu hne_u.some_mem.1
          have hrpow : dist x hne_u.some ^ γ ≤ (β₁ ^ γ) ^ m_cyl := by
            calc dist x hne_u.some ^ γ ≤ (β₁ ^ m_cyl) ^ γ :=
                  Real.rpow_le_rpow dist_nonneg hd_le hγ0.le
              _ = (β₁ ^ γ) ^ m_cyl := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul h.beta_pos.le, mul_comm,
                    Real.rpow_mul h.beta_pos.le, Real.rpow_natCast]
          have hmax_le : max (Real.exp (α * V x)) (Real.exp (α * V hne_u.some)) ≤
              Real.exp (α * Vcut) :=
            max_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le hα0.le))
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hne_u.some_mem.2.2 hα0.le))
          have hpow_cyl : (β₁ ^ γ) ^ m_cyl ≤ ε / (16 * K_proj * Real.exp (α * Vcut)) :=
            (pow_le_pow_of_le_one (Real.rpow_pos_of_pos h.beta_pos γ).le
              (Real.rpow_lt_one h.beta_pos.le h.beta_lt_one hγ0).le (Nat.le_succ m_c0)).trans hm_c0
          have hhol_err : |w ⟨x, hxS⟩ - w ⟨hne_u.some, hne_u.some_mem.2.1⟩| ≤ ε / 16 := by
            calc |w ⟨x, hxS⟩ - w ⟨hne_u.some, hne_u.some_mem.2.1⟩|
              _ ≤ ‖w‖ * max (Real.exp (α * V x)) (Real.exp (α * V hne_u.some)) *
                    dist x hne_u.some ^ γ := w.abs_sub_le_norm _ _
              _ ≤ (K_proj * Real.exp (α * Vcut)) * (β₁ ^ γ) ^ m_cyl :=
                  mul_le_mul (mul_le_mul hw_norm hmax_le (by positivity) hK_proj_pos.le)
                    hrpow (Real.rpow_nonneg dist_nonneg γ) (by positivity)
              _ ≤ (K_proj * Real.exp (α * Vcut)) *
                    (ε / (16 * K_proj * Real.exp (α * Vcut))) :=
                  mul_le_mul_of_nonneg_left hpow_cyl (by positivity)
              _ = ε / 16 := by field_simp [hK_proj_pos.ne', (Real.exp_pos (α * Vcut)).ne']
          rw [add_mul (K_proj * η_am)]
          linarith
    have hu_raw_int : Integrable u_raw νbar :=
      Integrable.of_bound hu_raw_m.aestronglyMeasurable (K_proj * Real.exp (α * Vcut))
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hu_raw_bdd x)
    have hdom_int : Integrable domFun νbar :=
      (((integrable_const (K_proj * η_am⁻¹)).indicator hBout_m).add
        (hInt_2w.const_mul _)).add (integrable_const (ε / 16))
    have herr_raw : ∫ x, |w.extZero x - u_raw x| ∂νbar ≤ ε / 2 := by
      have h1 := integral_mono_ae
        ((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hu_raw_int).abs hdom_int hpt_err
      simp only [Pi.sub_apply] at h1
      have hd_int : ∫ x, domFun x ∂νbar =
          (K_proj * η_am⁻¹) * νbar.real B_out +
            (K_proj * η_am + 2 * K_proj * Real.exp (-α * Vcut)) * I_2w + ε / 16 := by
        have hs1 := integral_add (μ := νbar)
          (((integrable_const (K_proj * η_am⁻¹)).indicator hBout_m).add
            (hInt_2w.const_mul (K_proj * η_am + 2 * K_proj * Real.exp (-α * Vcut))))
          (integrable_const (ε / 16))
        have hs2 := integral_add (μ := νbar)
          ((integrable_const (K_proj * η_am⁻¹)).indicator hBout_m)
          (hInt_2w.const_mul (K_proj * η_am + 2 * K_proj * Real.exp (-α * Vcut)))
        simp only [Pi.add_apply] at hs1 hs2
        dsimp only [domFun]
        rw [hs1, hs2, integral_indicator_const _ hBout_m, smul_eq_mul,
          mul_comm (νbar.real B_out), integral_const_mul, integral_const, probReal_univ, one_smul]
      have hb1 : (K_proj * η_am⁻¹) * νbar.real B_out ≤ ε / 16 := by
        calc (K_proj * η_am⁻¹) * νbar.real B_out
          _ ≤ (K_proj * η_am⁻¹) * ((m_cyl : ℝ) * δ_F) :=
            mul_le_mul_of_nonneg_left hBout_meas (by positivity)
          _ = ε / 16 := by
            dsimp only [δ_F]
            field_simp [hη_am_pos.ne', hK_proj_pos.ne', hm_cyl_pos.ne']
      have hb2 : K_proj * η_am * I_2w = ε / 16 := by
        dsimp only [η_am]; field_simp [hK_proj_pos.ne', hI_2w_pos.ne']
      have hb3 : 2 * K_proj * Real.exp (-α * Vcut) * I_2w ≤ ε / 8 := by
        have hp : Real.exp (-α * Vcut) ≤ ε / (16 * K_proj * I_2w) := by
          have heq : Real.exp (-α * Vcut) = (Real.exp (-α)) ^ Vcut_nat := by
            dsimp only [Vcut]; rw [← Real.exp_nat_mul]; ring_nf
          exact heq ▸ hVcut_pow
        calc 2 * K_proj * Real.exp (-α * Vcut) * I_2w
          _ ≤ 2 * K_proj * (ε / (16 * K_proj * I_2w)) * I_2w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hI_2w_pos.le
          _ = ε / 8 := by field_simp [hK_proj_pos.ne', hI_2w_pos.ne']; ring
      rw [hd_int, add_mul] at h1
      linarith
    -- Center `u_raw` to `φ_step`
    set c_mean : ℝ := ∫ z, u_raw z ∂νbar
    have hc_mean_abs : |c_mean| ≤ ε / 2 := by
      have heq : c_mean = ∫ z, (u_raw z - w.extZero z) ∂νbar := by
        rw [integral_sub hu_raw_int (w.integrable_extZero hSm hVm hγ0 hInt_w), hw_mean, sub_zero]
      rw [heq]
      have hni : |∫ z, (u_raw z - w.extZero z) ∂νbar| ≤
          ∫ z, |u_raw z - w.extZero z| ∂νbar := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := νbar) (fun z ↦ u_raw z - w.extZero z)
      exact hni.trans (by simpa only [abs_sub_comm] using herr_raw)
    have hc_mean_rough : |c_mean| ≤ K_proj * Real.exp (α * Vcut) := by
      calc |c_mean| ≤ ∫ z, |u_raw z| ∂νbar := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm u_raw
        _ ≤ ∫ _z, K_proj * Real.exp (α * Vcut) ∂νbar :=
            integral_mono hu_raw_int.abs (integrable_const _) hu_raw_bdd
        _ = K_proj * Real.exp (α * Vcut) := by rw [integral_const, probReal_univ, one_smul]
    let φ_step : Q → ℝ := fun x ↦ u_raw x - c_mean
    have hφ_mean : ∫ x, φ_step x ∂νbar = 0 := by
      dsimp only [φ_step]
      rw [integral_sub hu_raw_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    have hφ_bdd : ∀ x : Q, |φ_step x| ≤ B_cyl := fun x ↦ by
      dsimp only [φ_step, B_cyl]
      have := abs_sub (u_raw x) c_mean
      have := hu_raw_bdd x
      linarith
    have hφ_lip : ∀ x y : Q, |φ_step x - φ_step y| ≤ L_cyl * dist x y := fun x y ↦ by
      dsimp only [φ_step]; rw [sub_sub_sub_cancel_right]; exact hu_raw_lip x y
    have hφ_err : ∫ x, |w.extZero x - φ_step x| ∂νbar ≤ ε := by
      have htri : ∀ x : Q, |w.extZero x - φ_step x| ≤ |w.extZero x - u_raw x| + |c_mean| :=
        fun x ↦ by
          dsimp only [φ_step]
          rw [show w.extZero x - (u_raw x - c_mean) = (w.extZero x - u_raw x) + c_mean by ring]
          exact abs_add_le _ _
      have hφ_int : Integrable φ_step νbar := hu_raw_int.sub (integrable_const _)
      have h1 := integral_mono
        ((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hφ_int).abs
        (((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hu_raw_int).abs.add (integrable_const _))
        htri
      have hs_add := integral_add (μ := νbar)
        ((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hu_raw_int).abs (integrable_const |c_mean|)
      simp only [Pi.sub_apply, Pi.add_apply] at h1 hs_add
      rw [hs_add, integral_const, probReal_univ, one_smul] at h1
      linarith
    -- Test `((L0 ^ n_dec) w).extZero` against `ψ := sign(((L0 ^ n_dec) w).extZero)`
    let u_dec : WeightedHolder S V α γ := (L0 ^ n_dec) w
    let ψ : Q → ℝ := fun y ↦ if 0 ≤ u_dec.extZero y then 1 else -1
    have hψ_m : Measurable ψ :=
      Measurable.ite (measurableSet_le measurable_const (u_dec.measurable_extZero hSm hVm hγ0))
        measurable_const measurable_const
    have hψ_bdd : ∀ y : Q, |ψ y| ≤ 1 := fun y ↦ by dsimp only [ψ]; split_ifs <;> norm_num
    have hl1_dec : ∫ y, |u_dec.extZero y| ∂νbar ≤ 2 * ε := by
      have hsign : ∫ y, |u_dec.extZero y| ∂νbar = ∫ y, u_dec.extZero y * ψ y ∂νbar :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [ψ]
          split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · rw [mul_neg_one, abs_of_neg (not_le.mp h0)])
      have hdual := h.integral_baseTransferCLM_pow_mul hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
        hM_α1 hM_α hInt_w n_dec w hψ_m hψ_bdd
      rw [hsign, hdual]
      have hφ_int : Integrable φ_step νbar := hu_raw_int.sub (integrable_const _)
      have hprod_err_int : Integrable
          (fun x ↦ (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x)) νbar :=
        Integrable.mono' (((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hφ_int).abs)
          (((w.measurable_extZero hSm hVm hγ0).sub
            (hu_raw_m.sub measurable_const)).mul
              (hψ_m.comp (h.measurable_f.iterate n_dec))).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd _))
      have hprod_φ_int : Integrable (fun x ↦ φ_step x * ψ (fbar^[n_dec] x)) νbar :=
        Integrable.of_bound
          ((hu_raw_m.sub measurable_const).mul
            (hψ_m.comp (h.measurable_f.iterate n_dec))).aestronglyMeasurable B_cyl
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd _)).trans (hφ_bdd x))
      have hsplit_int : ∫ x, w.extZero x * ψ (fbar^[n_dec] x) ∂νbar =
          ∫ x, (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x) ∂νbar +
            ∫ x, φ_step x * ψ (fbar^[n_dec] x) ∂νbar := by
        rw [← integral_add hprod_err_int hprod_φ_int]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have herr_part : |∫ x, (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x) ∂νbar| ≤ ε := by
        calc |∫ x, (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x) ∂νbar|
          _ ≤ ∫ x, |(w.extZero x - φ_step x) * ψ (fbar^[n_dec] x)| ∂νbar := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := νbar)
                  (fun x ↦ (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x))
          _ ≤ ∫ x, |w.extZero x - φ_step x| ∂νbar :=
              integral_mono hprod_err_int.abs
                ((w.integrable_extZero hSm hVm hγ0 hInt_w).sub hφ_int).abs
                fun x ↦ by
                  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd _)
          _ ≤ ε := hφ_err
      have hdec_part : |∫ x, φ_step x * ψ (fbar^[n_dec] x) ∂νbar| ≤ ε := by
        have hd := hdec_base φ_step ψ B_cyl L_cyl 1 hB_cyl_pos.le hL_cyl_pos.le zero_le_one
          hφ_bdd hφ_lip hψ_m hψ_bdd n_dec
        rw [hφ_mean, zero_mul, sub_zero, mul_one] at hd
        have hp : β₃ ^ n_dec ≤ ε / (C₃ * (B_cyl + L_cyl + 1)) :=
          (pow_le_pow_of_le_one hβ₃_pos.le hβ₃_lt1.le (Nat.le_succ n_dec0)).trans hn_dec0
        calc |∫ x, φ_step x * ψ (fbar^[n_dec] x) ∂νbar|
          _ ≤ C₃ * (B_cyl + L_cyl + 1) * β₃ ^ n_dec :=
              hd.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hC₃.le) (pow_nonneg hβ₃_pos.le _))
          _ ≤ C₃ * (B_cyl + L_cyl + 1) * (ε / (C₃ * (B_cyl + L_cyl + 1))) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      rw [hsplit_int]
      linarith [le_abs_self (∫ x, (w.extZero x - φ_step x) * ψ (fbar^[n_dec] x) ∂νbar),
        le_abs_self (∫ x, φ_step x * ψ (fbar^[n_dec] x) ∂νbar)]
    -- Assemble `(R_op ^ M_tot) v₁ = (L0 ^ (r_blk * N)) u_dec`
    rw [hR_pow (by omega : 1 ≤ M_tot) v₁]
    change ‖(L0 ^ (r_blk * N + n_dec)) w‖ ≤ 1 / 2
    rw [pow_add, clm_mul_apply]
    have hfinal := hLY_iter r_blk u_dec
    have hudec_norm : ‖u_dec‖ ≤ (‖L0 ^ n_dec‖ + 1) * K_proj := calc
      ‖u_dec‖ ≤ ‖L0 ^ n_dec‖ * ‖w‖ := (L0 ^ n_dec).le_opNorm w
      _ ≤ (‖L0 ^ n_dec‖ + 1) * K_proj :=
          mul_le_mul (by linarith) hw_norm (norm_nonneg _) (by positivity)
    have hr_pow : (1 / 4 : ℝ) ^ r_blk ≤ 1 / (4 * (‖L0 ^ n_dec‖ + 1) * K_proj) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r₀)).trans hr₀
    have hterm1 : (1 / 4 : ℝ) ^ r_blk * ‖u_dec‖ ≤ 1 / 4 := calc
      (1 / 4 : ℝ) ^ r_blk * ‖u_dec‖
        ≤ (1 / (4 * (‖L0 ^ n_dec‖ + 1) * K_proj)) * ((‖L0 ^ n_dec‖ + 1) * K_proj) :=
          mul_le_mul hr_pow hudec_norm (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by
          field_simp [show (‖L0 ^ n_dec‖ + 1 : ℝ) ≠ 0 by positivity, hK_proj_pos.ne']
    have hterm2 : (2 * CL) * ∫ y, |u_dec.extZero y| ∂νbar ≤ 1 / 4 := calc
      (2 * CL) * ∫ y, |u_dec.extZero y| ∂νbar ≤ (2 * CL) * (2 * ε) :=
        mul_le_mul_of_nonneg_left hl1_dec (by positivity)
      _ = 1 / 4 := by dsimp only [ε]; field_simp [hCL_pos.ne']; ring
    linarith

end IsFullBranchGibbsMarkov

end BaseSpectralGap

end Dynamics

end
