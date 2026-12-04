module

public import PaperLib.Analysis.Normed.Lp.BlockHaarSystem

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Haar-Diagonal Weak-Limit Extraction and Block Haar Tree Construction in $L^p([0,1])$

Weak sequential compactness in $L^2([0,1]; \mathbb{R})$ via Cantor diagonalization along the Haar
basis, level-$k$ Haar diagonal step functions for bounded operators on $L^p([0,1]; \mathbb{K})$,
Rademacher sign averaging, uniform $L^1$ oscillation annihilation, recursive extraction of a
diagonally dominant `BlockHaarTree` from a Haar-diagonal weak limit, and the projection-splitting
corollary for $1 < p < \infty$ and any `RCLike` scalar field `𝕜` under standard Lean axioms.
-/

public section

noncomputable section

open scoped ENNReal unitInterval
open MeasureTheory Filter Topology

namespace PaperLib.MeasureTheory.unitInterval

open TauCeti.unitInterval

/-! ### Private auxiliary helpers -/

private lemma coeFn_finset_sum_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (f : ι → Lp 𝕜 p (volume : Measure unitInterval)) :
    (⇑(∑ i ∈ s, f i) : unitInterval → 𝕜) =ᵐ[volume] fun x ↦ ∑ i ∈ s, (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero 𝕜 p (volume : Measure unitInterval)] with _ _; simp
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma nat_log_eq_of_Ico {M m : ℕ} (h1 : 2 ^ M ≤ m) (h2 : m < 2 ^ (M + 1)) :
    Nat.log 2 m = M :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, (lt_of_lt_of_le (by positivity) h1).ne'⟩)).2 ⟨h1, h2⟩

private lemma volume_dyadicCell_toReal_pos {n : ℕ} (hn : 0 < n) :
    0 < (volume (dyadicCell n)).toReal := by
  rw [volume_dyadicCell hn]
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (by positivity))

private lemma exists_diag_subseq {a : ℕ → ℕ → ℝ} {B : ℕ → ℝ}
    (hB : ∀ n k, a n k ∈ Set.Icc (-B n) (B n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∃ L : ℝ, Tendsto (fun k ↦ a n (φ k)) atTop (𝓝 L) := by
  have step : ∀ (n : ℕ) (s : { u : ℕ → ℕ // StrictMono u }),
      ∃ ψ : { v : ℕ → ℕ // StrictMono v },
        ∃ L : ℝ, Tendsto (fun k ↦ a n (s.1 (ψ.1 k))) atTop (𝓝 L) := by
    intro n s
    obtain ⟨L, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hB n (s.1 k)
    exact ⟨⟨ψ, hψ_mono⟩, L, hψ_lim⟩
  let next (n : ℕ) (s : { u : ℕ → ℕ // StrictMono u }) : { v : ℕ → ℕ // StrictMono v } :=
    (step n s).choose
  have hnext_lim (n : ℕ) (s : { u : ℕ → ℕ // StrictMono u }) :
      ∃ L : ℝ, Tendsto (fun k ↦ a n (s.1 ((next n s).1 k))) atTop (𝓝 L) :=
    (step n s).choose_spec
  let seq : ℕ → { u : ℕ → ℕ // StrictMono u } :=
    Nat.rec ⟨id, strictMono_id⟩ fun n s ↦ ⟨s.1 ∘ (next n s).1, s.2.comp (next n s).2⟩
  have hseq_succ (n : ℕ) : (seq (n + 1)).1 = (seq n).1 ∘ (next n (seq n)).1 := rfl
  have hseq_add (n d : ℕ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (n + d)).1 = (seq n).1 ∘ τ := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      refine ⟨τ ∘ (next (n + d) (seq (n + d))).1, hτ.comp (next (n + d) (seq (n + d))).2, ?_⟩
      rw [show n + (d + 1) = (n + d) + 1 by omega, hseq_succ, heq, Function.comp_assoc]
  refine ⟨fun k ↦ (seq (k + 1)).1 k, strictMono_nat_of_lt_succ fun k ↦ ?_, fun n ↦ ?_⟩
  · rw [hseq_succ (k + 1), Function.comp_apply]
    exact (seq (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((next (k + 1) (seq (k + 1))).2.id_le (k + 1)))
  · obtain ⟨L, hL⟩ := hnext_lim n (seq n)
    refine ⟨L, (tendsto_add_atTop_iff_nat n).mp ?_⟩
    let idx : ℕ → ℕ := fun j ↦ (hseq_add (n + 1) j).choose (j + n)
    have hidx_eq (j : ℕ) : (seq (j + n + 1)).1 (j + n) = (seq (n + 1)).1 (idx j) := by
      have h1 : (seq (j + n + 1)).1 (j + n) = (seq (n + 1 + j)).1 (j + n) :=
        congrFun (congrArg (fun t ↦ (seq t).1) (show j + n + 1 = n + 1 + j by omega)) (j + n)
      exact h1.trans (congrFun (hseq_add (n + 1) j).choose_spec.2 (j + n))
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_mono (fun j ↦ le_trans (Nat.le_add_right j n)
        ((hseq_add (n + 1) j).choose_spec.1.id_le (j + n))) tendsto_id
    have hL' : Tendsto (fun k ↦ a n ((seq (n + 1)).1 k)) atTop (𝓝 L) := hL
    exact (hL'.comp hidx_top).congr fun j ↦ by
      dsimp only [Function.comp_def]
      rw [← hidx_eq j]

/-! ### 1. Weak sequential compactness in $L^2([0,1]; \mathbb{R})$ -/

/-- Every norm-bounded sequence in $L^2([0,1]; \mathbb{R})$ has a weakly convergent subsequence. -/
theorem exists_subseq_weakTendsto_L2
    {g : ℕ → Lp ℝ 2 (volume : Measure unitInterval)} {M : ℝ} (hM : ∀ k, ‖g k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (f : Lp ℝ 2 (volume : Measure unitInterval)),
      StrictMono φ ∧ ∀ h : Lp ℝ 2 (volume : Measure unitInterval),
        Tendsto (fun k ↦ ∫ x, g (φ k) x * h x) atTop (𝓝 (∫ x, f x * h x)) := by
  let F (k : ℕ) : StrongDual ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
    Lp.toDual ℝ (volume : Measure unitInterval) 2 2 (g k)
  have hF_apply (k : ℕ) (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      F k h = ∫ x, g k x * h x := Lp.toDual_apply (g k) h
  have hF_norm (k : ℕ) : ‖F k‖ ≤ M := by
    rw [show ‖F k‖ = ‖g k‖ from LinearIsometry.norm_map _ (g k)]
    exact hM k
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hF_le (k : ℕ) (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      |F k h| ≤ M * ‖h‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm (F k) h).trans
      (mul_le_mul_of_nonneg_right (hF_norm k) (norm_nonneg h))
  let b := haarBasis ℝ 2 ENNReal.ofNat_ne_top
  obtain ⟨φ, hφ_mono, hφ_basis⟩ := exists_diag_subseq
    (a := fun n k ↦ F k (b n)) (B := fun n ↦ M * ‖b n‖) fun n k ↦ by
      rw [Set.mem_Icc, ← abs_le]; exact hF_le k (b n)
  have hconv_proj (N : ℕ) (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      ∃ L : ℝ, Tendsto (fun k ↦ F (φ k) (b.proj N h)) atTop (𝓝 L) := by
    have hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range N, b.coord j h * F (φ k) (b j)) atTop
        (𝓝 (∑ j ∈ Finset.range N, b.coord j h * (hφ_basis j).choose)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (tendsto_const_nhds.mul (hφ_basis N).choose_spec)
    refine ⟨∑ j ∈ Finset.range N, b.coord j h * (hφ_basis j).choose, hsum.congr fun k ↦ ?_⟩
    rw [SchauderBasis.proj_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have hconv_all (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      ∃ L : ℝ, Tendsto (fun k ↦ F (φ k) h) atTop (𝓝 L) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hM1 : 0 < M + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_proj h)
      (ε / (3 * (M + 1))) (by positivity)
    have hdiff : ‖h - b.proj N h‖ < ε / (3 * (M + 1)) := by
      have hNN := hN N le_rfl
      rw [dist_eq_norm, norm_sub_rev] at hNN
      exact hNN
    obtain ⟨L, hL⟩ := hconv_proj N h
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have h1 : |F (φ m) (h - b.proj N h)| ≤ M * ‖h - b.proj N h‖ := hF_le (φ m) _
    have h2 : |F (φ n) (h - b.proj N h)| ≤ M * ‖h - b.proj N h‖ := hF_le (φ n) _
    have h3 : |F (φ m) (b.proj N h) - F (φ n) (b.proj N h)| < ε / 3 := by
      have hmn := hK m hm n hn
      rwa [Real.dist_eq] at hmn
    have hMbound : M * ‖h - b.proj N h‖ < ε / 3 := by
      calc M * ‖h - b.proj N h‖
          ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hdiff.le hM0
        _ < (M + 1) * (ε / (3 * (M + 1))) := by gcongr; linarith
        _ = ε / 3 := by field_simp
    have hsplit : F (φ m) h - F (φ n) h =
        F (φ m) (h - b.proj N h) + (F (φ m) (b.proj N h) - F (φ n) (b.proj N h)) -
          F (φ n) (h - b.proj N h) := by
      simp only [map_sub]; ring
    rw [Real.dist_eq, hsplit]
    calc |F (φ m) (h - b.proj N h) + (F (φ m) (b.proj N h) - F (φ n) (b.proj N h)) -
            F (φ n) (h - b.proj N h)|
        ≤ |F (φ m) (h - b.proj N h)| + |F (φ m) (b.proj N h) - F (φ n) (b.proj N h)| +
            |F (φ n) (h - b.proj N h)| := by
          have := abs_sub (F (φ m) (h - b.proj N h) +
            (F (φ m) (b.proj N h) - F (φ n) (b.proj N h))) (F (φ n) (h - b.proj N h))
          have := abs_add_le (F (φ m) (h - b.proj N h))
            (F (φ m) (b.proj N h) - F (φ n) (b.proj N h))
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let Λ_fun : Lp ℝ 2 (volume : Measure unitInterval) → ℝ :=
    fun h ↦ limUnder atTop (fun k ↦ F (φ k) h)
  have hΛ_lim (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      Tendsto (fun k ↦ F (φ k) h) atTop (𝓝 (Λ_fun h)) :=
    tendsto_nhds_limUnder (hconv_all h)
  let Λ_lin : Lp ℝ 2 (volume : Measure unitInterval) →ₗ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := fun h₁ h₂ ↦ tendsto_nhds_unique (hΛ_lim (h₁ + h₂))
        (((hΛ_lim h₁).add (hΛ_lim h₂)).congr fun k ↦ by simp [map_add])
      map_smul' := fun c h ↦ tendsto_nhds_unique (hΛ_lim (c • h))
        (((hΛ_lim h).const_mul c).congr fun k ↦ by simp [map_smul]) }
  let Λ : StrongDual ℝ (Lp ℝ 2 (volume : Measure unitInterval)) :=
    Λ_lin.mkContinuous M fun h ↦ by
      change ‖Λ_fun h‖ ≤ M * ‖h‖
      exact le_of_tendsto (hΛ_lim h).norm (Filter.Eventually.of_forall fun k ↦ by
        simpa [Real.norm_eq_abs] using hF_le (φ k) h)
  let f : Lp ℝ 2 (volume : Measure unitInterval) :=
    (Lp.dualEquiv ℝ (volume : Measure unitInterval) 2 2
      ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm Λ
  refine ⟨φ, f, hφ_mono, fun h ↦ ?_⟩
  have hf_eq : ∫ x, f x * h x = Λ_fun h :=
    Lp.integral_dualEquiv_symm_mul ENNReal.one_lt_two ENNReal.ofNat_ne_top Λ h
  rw [hf_eq]
  exact (hΛ_lim h).congr fun k ↦ hF_apply (φ k) h

/-! ### 2. Level-$k$ Haar diagonal step function -/

/-- Level-$k$ Haar diagonal step function of a bounded linear operator `Op` on
$L^p([0,1]; \mathbb{K})$: on each dyadic cell $I_m$ ($2^k \le m < 2^{k+1}$), it takes the constant
real value $\mathrm{Re}(c_m(\mathrm{Op}(h_m)))$. -/
def haarDiagStep {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) : ℝ :=
  RCLike.re ((haarBasis 𝕜 p hp_top).coord (dyadicNum k x)
    (Op (haarBasis 𝕜 p hp_top (dyadicNum k x))))

/-- Unapplied defining formula for `haarDiagStep`. -/
theorem haarDiagStep_def {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) :
    haarDiagStep hp_top Op k = fun x ↦
      RCLike.re ((haarBasis 𝕜 p hp_top).coord (dyadicNum k x)
        (Op (haarBasis 𝕜 p hp_top (dyadicNum k x)))) := by rfl

/-- Pointwise evaluation formula for `haarDiagStep`. -/
@[simp] theorem haarDiagStep_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) :
    haarDiagStep hp_top Op k x =
      RCLike.re ((haarBasis 𝕜 p hp_top).coord (dyadicNum k x)
        (Op (haarBasis 𝕜 p hp_top (dyadicNum k x)))) := by rfl

/-- Indicator-sum expansion of `haarDiagStep` over the level-$k$ dyadic cells. -/
theorem haarDiagStep_eq_sum_indicator {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) :
    haarDiagStep hp_top Op k x =
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (dyadicCell m).indicator
          (fun _ ↦ RCLike.re ((haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m)))) x := by
  let m₀ := dyadicNum k x
  have hm₀_mem : m₀ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Ico.mpr ⟨two_pow_le_dyadicNum k x, dyadicNum_lt_two_pow_succ k x⟩
  have hxm₀ : x ∈ dyadicCell m₀ := by
    rw [mem_dyadicCell, log_dyadicNum]
  rw [Finset.sum_eq_single m₀]
  · rw [Set.indicator_of_mem hxm₀, haarDiagStep]
  · intro m hm hne
    have hlog : Nat.log 2 m = k :=
      nat_log_eq_of_Ico (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
    have hdisj : Disjoint (dyadicCell m₀) (dyadicCell m) :=
      disjoint_dyadicCell (by rw [log_dyadicNum, hlog]) hne.symm
    exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxm₀) _
  · intro h; exact (h hm₀_mem).elim

/-- Uniform pointwise bound $|d_k(\mathrm{Op})(x)| \le \|\mathrm{Op}\|$. -/
theorem abs_haarDiagStep_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) :
    |haarDiagStep hp_top Op k x| ≤ ‖Op‖ := by
  let m := dyadicNum k x
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) (two_pow_le_dyadicNum k x)
  have hbm_pos : 0 < ‖haarBasis 𝕜 p hp_top m‖ := by
    rw [norm_haarBasis_of_pos 𝕜 hp_top hm_pos]
    exact Real.rpow_pos_of_pos (volume_dyadicCell_toReal_pos hm_pos) _
  rw [haarDiagStep]
  calc |RCLike.re ((haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m)))|
      ≤ ‖(haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m))‖ :=
        RCLike.abs_re_le_norm _
    _ ≤ ‖(haarBasis 𝕜 p hp_top).coord m‖ * ‖Op (haarBasis 𝕜 p hp_top m)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖haarBasis 𝕜 p hp_top m‖⁻¹ * (‖Op‖ * ‖haarBasis 𝕜 p hp_top m‖) := by
        gcongr
        · exact norm_haarBasis_coord_le 𝕜 hp_top m
        · exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Op‖ := by
        rw [← mul_assoc, mul_comm ‖haarBasis 𝕜 p hp_top m‖⁻¹, mul_assoc,
          inv_mul_cancel₀ hbm_pos.ne', mul_one]

/-- Additivity of the level-$k$ Haar diagonal step function in the operator. -/
theorem haarDiagStep_add {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op₁ Op₂ : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) :
    haarDiagStep hp_top (Op₁ + Op₂) k x =
      haarDiagStep hp_top Op₁ k x + haarDiagStep hp_top Op₂ k x := by
  simp [haarDiagStep]

/-- The level-$k$ Haar diagonal step function of the identity operator is identically `1`. -/
theorem haarDiagStep_id {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (k : ℕ) (x : unitInterval) :
    haarDiagStep hp_top (ContinuousLinearMap.id 𝕜 _) k x = 1 := by
  simp only [haarDiagStep, ContinuousLinearMap.id_apply, (haarBasis 𝕜 p hp_top).ortho,
    Pi.single_eq_same, RCLike.one_re]

/-- Complementary sum identity for `P` and `id - P`. -/
theorem haarDiagStep_add_sub_id {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (P : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) (x : unitInterval) :
    haarDiagStep hp_top P k x +
      haarDiagStep hp_top (ContinuousLinearMap.id 𝕜 _ - P) k x = 1 := by
  rw [← haarDiagStep_add, add_sub_cancel, haarDiagStep_id]

private lemma measurable_haarDiagStep {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) :
    Measurable (haarDiagStep hp_top Op k) := by
  have heq : haarDiagStep hp_top Op k = fun x ↦
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (dyadicCell m).indicator
          (fun _ ↦ RCLike.re ((haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m)))) x :=
    funext (haarDiagStep_eq_sum_indicator hp_top Op k)
  rw [heq]
  exact Finset.measurable_sum _ fun m _ ↦
    measurable_const.indicator (measurableSet_dyadicCell m)

private lemma memLp_haarDiagStep {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) :
    MemLp (haarDiagStep hp_top Op k) 2 (volume : Measure unitInterval) :=
  MemLp.of_bound (measurable_haarDiagStep hp_top Op k).aestronglyMeasurable ‖Op‖
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_haarDiagStep_le hp_top Op k x)

/-- The level-$k$ Haar diagonal step function viewed in $L^2([0,1]; \mathbb{R})$. -/
def haarDiagStepLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) : Lp ℝ 2 (volume : Measure unitInterval) :=
  (memLp_haarDiagStep hp_top Op k).toLp (haarDiagStep hp_top Op k)

/-- Almost-everywhere representative of `haarDiagStepLp`. -/
theorem coeFn_haarDiagStepLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) :
    (haarDiagStepLp hp_top Op k : unitInterval → ℝ) =ᵐ[volume] haarDiagStep hp_top Op k :=
  (memLp_haarDiagStep hp_top Op k).coeFn_toLp

/-- $L^2$ norm bound for `haarDiagStepLp`. -/
theorem norm_haarDiagStepLp_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (k : ℕ) :
    ‖haarDiagStepLp hp_top Op k‖ ≤ ‖Op‖ := by
  have h1 := Lp.norm_le_of_ae_bound (f := haarDiagStepLp hp_top Op k) (C := ‖Op‖)
    (norm_nonneg Op) (by
      filter_upwards [coeFn_haarDiagStepLp hp_top Op k] with x hx
      rw [hx, Real.norm_eq_abs]
      exact abs_haarDiagStep_le hp_top Op k x)
  simpa [measureUnivNNReal] using h1

/-! ### 3. Rademacher sign-averaging lemma -/

private lemma re_real_smul {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (z : 𝕜) :
    RCLike.re (r • z) = r * RCLike.re z := by
  rw [RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    zero_mul, sub_zero]

private lemma rademacherBlockLp_eq_sum_toLp (𝕜 : Type*) [RCLike 𝕜] (q : ℝ≥0∞)
    (A : DyadicBlockSet) (ε : ℕ → Bool) :
    A.rademacherBlockLp 𝕜 q ε =
      ∑ m ∈ A.cells, (if ε m then (1 : 𝕜) else -1) •
        (memLp_ofReal_haarFun 𝕜 q m).toLp (fun x ↦ (haarFun m x : 𝕜)) := by
  rw [Lp.ext_iff]
  have h2 : ∀ᵐ x ∂volume, ∀ m : ℕ,
      ((if ε m then (1 : 𝕜) else -1) •
        (memLp_ofReal_haarFun 𝕜 q m).toLp (fun x ↦ (haarFun m x : 𝕜))) x =
        (if ε m then (1 : 𝕜) else -1) * (haarFun m x : 𝕜) :=
    ae_all_iff.mpr fun m ↦ by
      filter_upwards [Lp.coeFn_smul (if ε m then (1 : 𝕜) else -1)
          ((memLp_ofReal_haarFun 𝕜 q m).toLp (fun x ↦ (haarFun m x : 𝕜))),
        (memLp_ofReal_haarFun 𝕜 q m).coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [A.coeFn_rademacherBlockLp 𝕜 q ε,
    coeFn_finset_sum_lp A.cells
      (fun m ↦ (if ε m then (1 : 𝕜) else -1) •
        (memLp_ofReal_haarFun 𝕜 q m).toLp (fun x ↦ (haarFun m x : 𝕜))),
    h2] with x hx1 hxsum hx2
  rw [hx1, hxsum, DyadicBlockSet.rademacherBlock_def, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hx2 m]; cases ε m <;> simp

private lemma sum_bool_sign_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    ∑ δ : ι → Bool,
      ((if δ a then (1 : ℝ) else -1) * (if δ b then (1 : ℝ) else -1)) = 0 := by
  let flip : (ι → Bool) → (ι → Bool) := fun δ ↦ Function.update δ a (!δ a)
  have hflip_invol : Function.Involutive flip := fun δ ↦ by
    ext i
    by_cases hi : i = a
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hsum_eq :
      ∑ δ : ι → Bool, ((if δ a then (1 : ℝ) else -1) * (if δ b then (1 : ℝ) else -1)) =
        ∑ δ : ι → Bool,
          ((if flip δ a then (1 : ℝ) else -1) * (if flip δ b then (1 : ℝ) else -1)) :=
    (Equiv.sum_comp hflip_invol.toPerm _).symm
  have hneg :
      ∑ δ : ι → Bool,
        ((if flip δ a then (1 : ℝ) else -1) * (if flip δ b then (1 : ℝ) else -1)) =
      -(∑ δ : ι → Bool,
        ((if δ a then (1 : ℝ) else -1) * (if δ b then (1 : ℝ) else -1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simp only [flip, Function.update_self, Function.update_of_ne hab.symm]
    cases δ a <;> cases δ b <;> norm_num
  linarith

private lemma setIntegral_haarDiagStep_dyadicCell {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {A : DyadicBlockSet} {m : ℕ} (hm : m ∈ A.cells) :
    ∫ x in dyadicCell m, haarDiagStep hp_top Op A.level x =
      (volume (dyadicCell m)).toReal *
        RCLike.re ((haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m))) := by
  have hcongr : Set.EqOn (haarDiagStep hp_top Op A.level)
      (fun _ ↦ RCLike.re ((haarBasis 𝕜 p hp_top).coord m (Op (haarBasis 𝕜 p hp_top m))))
      (dyadicCell m) := fun x hx ↦ by
    have hnum : dyadicNum A.level x = m := by
      rw [← A.log_eq_level hm]
      exact mem_dyadicCell.mp hx
    simp [haarDiagStep, hnum]
  rw [setIntegral_congr_fun (measurableSet_dyadicCell m) hcongr, setIntegral_const, smul_eq_mul,
    Measure.real_def]

/-- Sign-averaging lemma: for any dyadic block set `A`, there is a sign choice `ε` whose
Rademacher block quadratic form has real part at least the integral of the level-`A.level`
Haar diagonal step function over `A.toSet`. -/
theorem exists_sign_le_re_integral_rademacherBlock {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (A : DyadicBlockSet) :
    ∃ ε : ℕ → Bool,
      ∫ x in A.toSet, haarDiagStep hp_top Op A.level x ≤
        RCLike.re (∫ x, (Op (A.rademacherBlockLp 𝕜 p ε) : unitInterval → 𝕜) x *
          (A.rademacherBlockLp 𝕜 p ε : unitInterval → 𝕜) x) := by
  classical
  let q := p.conjExponent
  have hc : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hcsym : q.HolderConjugate p := hc.symm
  have hq1 : Fact (1 ≤ q) := ⟨hcsym.one_le⟩
  let hq (m : ℕ) : Lp 𝕜 q (volume : Measure unitInterval) :=
    (memLp_ofReal_haarFun 𝕜 q m).toLp (fun x ↦ (haarFun m x : 𝕜))
  let extSign (δ : A.cells → Bool) (m : ℕ) : Bool :=
    if h : m ∈ A.cells then δ ⟨m, h⟩ else true
  let val (δ : A.cells → Bool) : ℝ :=
    RCLike.re (∫ x, (Op (A.rademacherBlockLp 𝕜 p (extSign δ)) : unitInterval → 𝕜) x *
      (A.rademacherBlockLp 𝕜 p (extSign δ) : unitInterval → 𝕜) x)
  have hval_expand (δ : A.cells → Bool) :
      val δ = ∑ m ∈ A.cells, ∑ m' ∈ A.cells,
        ((if extSign δ m then (1 : ℝ) else -1) * (if extSign δ m' then (1 : ℝ) else -1)) *
          RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m')
            (Op (haarBasis 𝕜 p hp_top m))) := by
    have hint_eq :
        ∫ x, (Op (A.rademacherBlockLp 𝕜 p (extSign δ)) : unitInterval → 𝕜) x *
          (A.rademacherBlockLp 𝕜 p (extSign δ) : unitInterval → 𝕜) x =
          Lp.toDual 𝕜 (volume : Measure unitInterval) q p
            (A.rademacherBlockLp 𝕜 q (extSign δ))
            (Op (A.rademacherBlockLp 𝕜 p (extSign δ))) := by
      rw [Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [A.coeFn_rademacherBlockLp 𝕜 p (extSign δ),
        A.coeFn_rademacherBlockLp 𝕜 q (extSign δ)] with x hxp hxq
      rw [hxp, hxq, mul_comm]
    rw [show val δ = RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p
        (A.rademacherBlockLp 𝕜 q (extSign δ))
        (Op (A.rademacherBlockLp 𝕜 p (extSign δ)))) from congrArg RCLike.re hint_eq]
    rw [rademacherBlockLp_eq_sum_toLp 𝕜 q A (extSign δ),
      A.rademacherBlockLp_eq_sum 𝕜 hp_top (extSign δ),
      map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    have hinner : ∀ m' ∈ A.cells,
        RCLike.re
          (Lp.toDual 𝕜 (volume : Measure unitInterval) q p
            ((if extSign δ m' then (1 : 𝕜) else -1) • hq m')
            (∑ m ∈ A.cells, Op ((if extSign δ m then (1 : 𝕜) else -1) •
              haarBasis 𝕜 p hp_top m))) =
          ∑ m ∈ A.cells,
            ((if extSign δ m then (1 : ℝ) else -1) * (if extSign δ m' then (1 : ℝ) else -1)) *
              RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m')
                (Op (haarBasis 𝕜 p hp_top m))) := fun m' _ ↦ by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      cases extSign δ m <;> cases extSign δ m' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, map_neg,
          neg_apply, neg_mul, mul_neg, one_mul, mul_one, neg_neg]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hsum_val :
      ∑ δ : A.cells → Bool, val δ =
        (Fintype.card (A.cells → Bool) : ℝ) *
          ∫ x in A.toSet, haarDiagStep hp_top Op A.level x := by
    simp_rw [hval_expand]
    rw [Finset.sum_comm]
    have hdiag :
        ∑ m ∈ A.cells, ∑ δ : A.cells → Bool, ∑ m' ∈ A.cells,
          ((if extSign δ m then (1 : ℝ) else -1) * (if extSign δ m' then (1 : ℝ) else -1)) *
            RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m')
              (Op (haarBasis 𝕜 p hp_top m))) =
        ∑ m ∈ A.cells, (Fintype.card (A.cells → Bool) : ℝ) *
          RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m)
            (Op (haarBasis 𝕜 p hp_top m))) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single m]
      · simp_rw [← Finset.sum_mul]
        have hsq : ∀ δ : A.cells → Bool,
            (if extSign δ m then (1 : ℝ) else -1) * (if extSign δ m then (1 : ℝ) else -1) = 1 :=
          fun δ ↦ by cases extSign δ m <;> norm_num
        simp [hsq]
      · intro m' hm' hne
        rw [← Finset.sum_mul]
        have hzero :
            ∑ δ : A.cells → Bool,
              ((if extSign δ m then (1 : ℝ) else -1) *
                (if extSign δ m' then (1 : ℝ) else -1)) = 0 := by
          have hsub : (⟨m, hm⟩ : A.cells) ≠ ⟨m', hm'⟩ := fun h ↦
            hne (congrArg Subtype.val h).symm
          simpa [extSign, hm, hm'] using sum_bool_sign_mul_eq_zero hsub
        rw [hzero, zero_mul]
      · intro h; exact (h hm).elim
    rw [hdiag, ← Finset.mul_sum]
    congr 1
    have hterm (m : ℕ) (hm : m ∈ A.cells) :
        RCLike.re (Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m)
          (Op (haarBasis 𝕜 p hp_top m))) =
          ∫ x in dyadicCell m, haarDiagStep hp_top Op A.level x := by
      have hm_pos : 0 < m := A.pos_of_mem hm
      have hvol_pos : 0 < (volume (dyadicCell m)).toReal := volume_dyadicCell_toReal_pos hm_pos
      have hcoord := haarBasis_coord_eq_integral 𝕜 hp_top m (Op (haarBasis 𝕜 p hp_top m))
      have hdual_eq : Lp.toDual 𝕜 (volume : Measure unitInterval) q p (hq m)
            (Op (haarBasis 𝕜 p hp_top m)) =
          ∫ x, (Op (haarBasis 𝕜 p hp_top m) : unitInterval → 𝕜) x * (haarFun m x : 𝕜) := by
        rw [Lp.toDual_apply]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_ofReal_haarFun 𝕜 q m).coeFn_toLp] with x hx
        rw [hx, mul_comm]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm_pos.ne' h).elim), ← hdual_eq] at hcoord
      have hre := congrArg RCLike.re hcoord
      rw [re_real_smul] at hre
      rw [setIntegral_haarDiagStep_dyadicCell hp_top Op hm, hre, ← mul_assoc,
        mul_inv_cancel₀ hvol_pos.ne', one_mul]
    rw [Finset.sum_congr rfl hterm, DyadicBlockSet.toSet_def,
      integral_biUnion_finset A.cells (fun m _ ↦ measurableSet_dyadicCell m)
        A.pairwiseDisjoint_cells (fun m _ ↦
          ((memLp_haarDiagStep hp_top Op A.level).integrable one_le_two).integrableOn)]
  by_contra hnone
  push Not at hnone
  have hlt : ∑ δ : A.cells → Bool, val δ <
      ∑ _δ : A.cells → Bool, ∫ x in A.toSet, haarDiagStep hp_top Op A.level x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun δ _ ↦ hnone (extSign δ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_val] at hlt
  exact lt_irrefl _ hlt

/-! ### 4. Uniform oscillation annihilation in $L^1$ -/

private lemma norm_rademacherBlock_le_one (A : DyadicBlockSet) (ε : ℕ → Bool)
    (x : unitInterval) : |A.rademacherBlock ε x| ≤ 1 := by
  rw [A.rademacherBlock_eq_sub_indicator]
  by_cases h1 : x ∈ (A.split ε).1.toSet
  · have h2 : x ∉ (A.split ε).2.toSet := Set.disjoint_left.mp (A.disjoint_split ε) h1
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · by_cases h2 : x ∈ (A.split ε).2.toSet
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma norm_rademacherBlockLp_top_le_one (𝕜 : Type*) [RCLike 𝕜] (A : DyadicBlockSet)
    (ε : ℕ → Bool) : ‖A.rademacherBlockLp 𝕜 ∞ ε‖ ≤ 1 := by
  have h1 := Lp.norm_le_of_ae_bound (f := A.rademacherBlockLp 𝕜 ∞ ε) (C := (1 : ℝ))
    zero_le_one (by
      filter_upwards [A.coeFn_rademacherBlockLp 𝕜 ∞ ε] with x hx
      rw [hx, RCLike.norm_ofReal]
      exact norm_rademacherBlock_le_one A ε x)
  simpa [measureUnivNNReal] using h1

/-- Uniform $L^1$ oscillation annihilation: for any $w \in L^1([0,1]; \mathbb{K})$ and $\eta > 0$,
there exists a level $K$ such that $\left\|\int w \, r_{A,\varepsilon}\right\| \le \eta$ for every
dyadic block set `A` of level at least $K$ and every sign choice $\varepsilon$. -/
theorem exists_level_norm_integral_rademacherBlock_le {𝕜 : Type*} [RCLike 𝕜]
    {w : unitInterval → 𝕜} (hw : MemLp w 1 (volume : Measure unitInterval))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ (A : DyadicBlockSet), K ≤ A.level → ∀ (ε : ℕ → Bool),
      ‖∫ x, w x * (A.rademacherBlock ε x : 𝕜)‖ ≤ η := by
  have htop1 : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
  have h1top : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let wLp : Lp 𝕜 1 (volume : Measure unitInterval) := hw.toLp w
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_dyadicProj (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top wLp) η hη
  refine ⟨K, fun A hKA ε ↦ ?_⟩
  let u : Lp 𝕜 1 (volume : Measure unitInterval) := dyadicProj 𝕜 1 (2 ^ K) wLp
  have hdiff : ‖wLp - u‖ ≤ η := by
    have hle : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
    have hlt := hK (2 ^ K) hle
    rw [dist_eq_norm, norm_sub_rev] at hlt
    exact hlt.le
  have hu_orth : Lp.toDual 𝕜 (volume : Measure unitInterval) ∞ 1
      (A.rademacherBlockLp 𝕜 ∞ ε) u = 0 := by
    have hu_eq : u = ∑ j ∈ Finset.range (2 ^ K),
        (haarBasis 𝕜 1 ENNReal.one_ne_top).coord j wLp •
          haarBasis 𝕜 1 ENNReal.one_ne_top j := by
      change dyadicProj 𝕜 1 (2 ^ K) wLp = _
      rw [← haarBasis_proj (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top, SchauderBasis.proj_apply]
    rw [hu_eq, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_smul, smul_eq_mul]
    suffices h0 : Lp.toDual 𝕜 (volume : Measure unitInterval) ∞ 1
        (A.rademacherBlockLp 𝕜 ∞ ε) (haarBasis 𝕜 1 ENNReal.one_ne_top j) = 0 by
      rw [h0, mul_zero]
    rw [rademacherBlockLp_eq_sum_toLp 𝕜 ∞ A ε, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Lp.toDual_apply]
    have hne : m ≠ j := by
      have hjlt : j < 2 ^ K := Finset.mem_range.mp hj
      have hpow : 2 ^ K ≤ 2 ^ A.level := Nat.pow_le_pow_right (by norm_num) hKA
      have hmge : 2 ^ A.level ≤ m := (A.mem_Ico m hm).1
      omega
    have hint0 : ∫ x, ((memLp_ofReal_haarFun 𝕜 ∞ m).toLp (fun x ↦ (haarFun m x : 𝕜))) x *
        (haarBasis 𝕜 1 ENNReal.one_ne_top j) x = 0 := by
      rw [integral_congr_ae (by
        filter_upwards [(memLp_ofReal_haarFun 𝕜 ∞ m).coeFn_toLp,
          coeFn_haarBasis (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top j] with x hxm hxj
        rw [hxm, hxj, ← RCLike.ofReal_mul]), integral_ofReal,
        integral_haarFun_mul_of_ne hne, RCLike.ofReal_zero]
    rw [hint0, mul_zero]
  have hint_eq : ∫ x, w x * (A.rademacherBlock ε x : 𝕜) =
      Lp.toDual 𝕜 (volume : Measure unitInterval) ∞ 1 (A.rademacherBlockLp 𝕜 ∞ ε) (wLp - u) := by
    rw [map_sub, hu_orth, sub_zero, Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, A.coeFn_rademacherBlockLp 𝕜 ∞ ε] with x hxw hxr
    rw [hxw, hxr, mul_comm]
  rw [hint_eq]
  calc ‖Lp.toDual 𝕜 (volume : Measure unitInterval) ∞ 1 (A.rademacherBlockLp 𝕜 ∞ ε) (wLp - u)‖
      ≤ ‖Lp.toDual 𝕜 (volume : Measure unitInterval) ∞ 1 (A.rademacherBlockLp 𝕜 ∞ ε)‖ *
          ‖wLp - u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖A.rademacherBlockLp 𝕜 ∞ ε‖ * ‖wLp - u‖ := by rw [LinearIsometry.norm_map]
    _ ≤ 1 * η := mul_le_mul (norm_rademacherBlockLp_top_le_one 𝕜 A ε) hdiff (norm_nonneg _)
        zero_le_one
    _ = η := one_mul η

/-! ### 5. Recursive block Haar tree extraction from a Haar-diagonal weak limit -/

private lemma node_congr_of_split_eq {T₁ T₂ : BlockHaarTree} (hroot : T₁.root = T₂.root)
    {n : ℕ} (hsplit : ∀ j, 1 ≤ j → j ≤ n / 2 →
      T₁.splitLevel j = T₂.splitLevel j ∧ T₁.splitSign j = T₂.splitSign j) :
    T₁.node n = T₂.node n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [hroot]
    | 1 => simp [hroot]
    | m + 2 =>
      have hq : 1 ≤ (m + 2) / 2 := by omega
      have hq_lt : (m + 2) / 2 < m + 2 := by omega
      have hnode_q : T₁.node ((m + 2) / 2) = T₂.node ((m + 2) / 2) :=
        ih ((m + 2) / 2) hq_lt fun j hj1 hj2 ↦ hsplit j hj1 (by omega)
      have hsq := hsplit ((m + 2) / 2) hq le_rfl
      rcases Nat.mod_two_eq_zero_or_one (m + 2) with hmod | hmod
      · rw [show m + 2 = 2 * ((m + 2) / 2) by omega, T₁.node_two_mul hq, T₂.node_two_mul hq,
          hnode_q, hsq.1, hsq.2]
      · rw [show m + 2 = 2 * ((m + 2) / 2) + 1 by omega, T₁.node_two_mul_add_one hq,
          T₂.node_two_mul_add_one hq, hnode_q, hsq.1, hsq.2]

private lemma haarVec_congr_of_split_eq {T₁ T₂ : BlockHaarTree} (hroot : T₁.root = T₂.root)
    (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {N m : ℕ} (hm : m ≤ N)
    (hsplit : ∀ j, 1 ≤ j → j ≤ N →
      T₁.splitLevel j = T₂.splitLevel j ∧ T₁.splitSign j = T₂.splitSign j) :
    T₁.haarVec 𝕜 p m = T₂.haarVec 𝕜 p m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [BlockHaarTree.haarVec_zero, hroot]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hnode : T₁.node m = T₂.node m :=
      node_congr_of_split_eq hroot fun j hj1 hj2 ↦ hsplit j hj1 (by omega)
    have hsm := hsplit m hm1 hm
    rw [T₁.haarVec_of_pos 𝕜 p hm1, T₂.haarVec_of_pos 𝕜 p hm1, hnode, hsm.1, hsm.2]

private lemma matrixEntry_congr_of_split_eq {T₁ T₂ : BlockHaarTree} (hroot : T₁.root = T₂.root)
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ N)
    (hsplit : ∀ j, 1 ≤ j → j ≤ N →
      T₁.splitLevel j = T₂.splitLevel j ∧ T₁.splitSign j = T₂.splitSign j) :
    T₁.matrixEntry Op m k = T₂.matrixEntry Op m k := by
  rw [BlockHaarTree.matrixEntry_def, BlockHaarTree.matrixEntry_def,
    node_congr_of_split_eq hroot (fun j hj1 hj2 ↦ hsplit j hj1 (by omega)),
    node_congr_of_split_eq hroot (fun j hj1 hj2 ↦ hsplit j hj1 (by omega)),
    haarVec_congr_of_split_eq hroot 𝕜 p hm hsplit,
    haarVec_congr_of_split_eq hroot 𝕜 p hk hsplit]

private lemma nat_log_two_mul_add {n e : ℕ} (hn : 1 ≤ n) (he : e < 2) :
    Nat.log 2 (2 * n + e) = Nat.log 2 n + 1 := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := pow_succ' 2 _
  have h4 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := pow_succ' 2 _
  exact nat_log_eq_of_Ico (by omega) (by omega)

private lemma setIntegral_split_add_sub {f : unitInterval → ℝ}
    (hf : Integrable f (volume : Measure unitInterval))
    (A : DyadicBlockSet) (sgn : ℕ → Bool) :
    (∫ x in (A.split sgn).1.toSet, f x) + (∫ x in (A.split sgn).2.toSet, f x) =
      ∫ x in A.toSet, f x ∧
    (∫ x in (A.split sgn).1.toSet, f x) - (∫ x in (A.split sgn).2.toSet, f x) =
      ∫ x, f x * A.rademacherBlock sgn x := by
  constructor
  · rw [← setIntegral_union (A.disjoint_split sgn) (A.split sgn).2.measurableSet_toSet
      hf.integrableOn hf.integrableOn, A.union_split]
  · rw [← integral_indicator (A.split sgn).1.measurableSet_toSet,
      ← integral_indicator (A.split sgn).2.measurableSet_toSet,
      ← integral_sub (hf.indicator (A.split sgn).1.measurableSet_toSet)
        (hf.indicator (A.split sgn).2.measurableSet_toSet)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [A.rademacherBlock_eq_sub_indicator]
    by_cases h1 : x ∈ (A.split sgn).1.toSet <;> by_cases h2 : x ∈ (A.split sgn).2.toSet <;>
      simp [h1, h2]

private lemma split_avg_lower_bound {f : unitInterval → ℝ}
    (hf : Integrable f (volume : Measure unitInterval))
    {A : DyadicBlockSet} (hA : A.cells.Nonempty) (sgn : ℕ → Bool)
    {c δ : ℝ}
    (havg : c ≤ (volume A.toSet).toReal⁻¹ * ∫ x in A.toSet, f x)
    (hosc : |∫ x, f x * A.rademacherBlock sgn x| ≤ (volume A.toSet).toReal * δ) :
    c - δ ≤ (volume (A.split sgn).1.toSet).toReal⁻¹ * ∫ x in (A.split sgn).1.toSet, f x ∧
    c - δ ≤ (volume (A.split sgn).2.toSet).toReal⁻¹ * ∫ x in (A.split sgn).2.toSet, f x := by
  have hvol : 0 < (volume A.toSet).toReal := A.volume_toReal_pos hA
  have hsum := setIntegral_split_add_sub hf A sgn
  have hv1 : (volume (A.split sgn).1.toSet).toReal = (volume A.toSet).toReal / 2 := by
    rw [A.volume_split_fst, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hv2 : (volume (A.split sgn).2.toSet).toReal = (volume A.toSet).toReal / 2 := by
    rw [A.volume_split_snd, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have habs := abs_le.mp hosc
  constructor
  · rw [hv1]
    have h2 : 2 * ∫ x in (A.split sgn).1.toSet, f x =
        (∫ x in A.toSet, f x) + ∫ x, f x * A.rademacherBlock sgn x := by
      linarith [hsum.1, hsum.2]
    have hEq : ((volume A.toSet).toReal / 2)⁻¹ * ∫ x in (A.split sgn).1.toSet, f x =
        (volume A.toSet).toReal⁻¹ * (2 * ∫ x in (A.split sgn).1.toSet, f x) := by field_simp
    rw [hEq, h2, mul_add]
    have hneg : -δ ≤ (volume A.toSet).toReal⁻¹ * ∫ x, f x * A.rademacherBlock sgn x := by
      have := mul_le_mul_of_nonneg_left habs.1 (inv_nonneg.mpr hvol.le)
      rwa [mul_neg, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul] at this
    linarith
  · rw [hv2]
    have h2 : 2 * ∫ x in (A.split sgn).2.toSet, f x =
        (∫ x in A.toSet, f x) - ∫ x, f x * A.rademacherBlock sgn x := by
      linarith [hsum.1, hsum.2]
    have hEq : ((volume A.toSet).toReal / 2)⁻¹ * ∫ x in (A.split sgn).2.toSet, f x =
        (volume A.toSet).toReal⁻¹ * (2 * ∫ x in (A.split sgn).2.toSet, f x) := by field_simp
    rw [hEq, h2, mul_sub]
    have hpos : (volume A.toSet).toReal⁻¹ * ∫ x, f x * A.rademacherBlock sgn x ≤ δ := by
      have := mul_le_mul_of_nonneg_left habs.2 (inv_nonneg.mpr hvol.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul] at this
    linarith

private lemma treeOf_root_def :
    (DyadicBlockSet.singleton (by norm_num : 0 < 1)).toSet = Set.univ := by
  rw [DyadicBlockSet.singleton_toSet, dyadicCell_one]

private lemma refine_eq_of_eq {A : DyadicBlockSet} {k₁ k₂ : ℕ} (hk₁ : A.level ≤ k₁)
    (hk₂ : A.level ≤ k₂) (heq : k₁ = k₂) : A.refine k₁ hk₁ = A.refine k₂ hk₂ := by
  subst heq
  rfl

private lemma refine_max_eq {A : DyadicBlockSet} {k : ℕ} (hk : A.level ≤ k) :
    A.refine (max A.level k) (le_max_left _ _) = A.refine k hk :=
  refine_eq_of_eq (le_max_left _ _) hk (max_eq_right hk)

private def treeFromState (st : (ℕ → ℕ) × (ℕ → ℕ → Bool)) : BlockHaarTree where
  root := DyadicBlockSet.singleton (by norm_num : 0 < 1)
  root_nonempty := DyadicBlockSet.singleton_nonempty (by norm_num : 0 < 1)
  splitLevel := st.1
  splitSign := st.2

private def treeInv {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (f : Lp ℝ 2 (volume : Measure unitInterval)) (ε : ℕ → ℕ → ℝ) (n : ℕ)
    (st : (ℕ → ℕ) × (ℕ → ℕ → Bool)) : Prop :=
  let T := treeFromState st
  (∀ m, 1 ≤ m → m ≤ 2 * n + 1 →
    (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 m) ≤
      (volume (T.node m).toSet).toReal⁻¹ * ∫ x in (T.node m).toSet, f x) ∧
  (∀ k, 1 ≤ k → k ≤ n → (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry Op k k)) ∧
  (∀ m, 1 ≤ m → m ≤ n → ∀ k, 1 ≤ k → k ≤ n → m ≠ k →
    ‖T.matrixEntry Op m k‖ ≤ ε m k)

private lemma treeInv_step {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : Lp ℝ 2 (volume : Measure unitInterval)}
    (hf_lim : ∀ h : Lp ℝ 2 (volume : Measure unitInterval),
      Tendsto (fun k ↦ ∫ x, haarDiagStep hp_top Op (φ k) x * h x) atTop (𝓝 (∫ x, f x * h x)))
    (ε : ℕ → ℕ → ℝ) (hε_pos : ∀ m n, 0 < ε m n)
    (n : ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ → Bool)) (hst : treeInv Op f ε n st) :
    ∃ st' : (ℕ → ℕ) × (ℕ → ℕ → Bool),
      treeInv Op f ε (n + 1) st' ∧
        ∀ j, j ≠ n + 1 → st'.1 j = st.1 j ∧ st'.2 j = st.2 j := by
  classical
  let T := treeFromState st
  let A := T.node (n + 1)
  have hA_ne : A.cells.Nonempty := T.node_nonempty (n + 1)
  have hA_vol : 0 < (volume A.toSet).toReal := A.volume_toReal_pos hA_ne
  let q := p.conjExponent
  have hc : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hcsym : q.HolderConjugate p := hc.symm
  have hq1 : Fact (1 ≤ q) := ⟨hcsym.one_le⟩
  let C (a b : ℕ) : ℝ :=
    (volume (T.node a).toSet).toReal⁻¹ *
      ((volume (T.node a).toSet).toReal / (volume (T.node b).toSet).toReal) ^ (1 / p.toReal)
  have hC_pos (a b : ℕ) : 0 < C a b := by
    have ha := (T.node a).volume_toReal_pos (T.node_nonempty a)
    have hb := (T.node b).volume_toReal_pos (T.node_nonempty b)
    exact mul_pos (inv_pos.mpr ha) (Real.rpow_pos_of_pos (div_pos ha hb) _)
  -- Oscillation threshold for `f`
  let δf : ℝ := 1 / (16 * (2 : ℝ) ^ Nat.log 2 (n + 1))
  have hδf_pos : 0 < δf := by positivity
  have hf_mem1 : MemLp (f : unitInterval → ℝ) 1 (volume : Measure unitInterval) :=
    (Lp.memLp f).mono_exponent one_le_two
  obtain ⟨Kf, hKf⟩ := exists_level_norm_integral_rademacherBlock_le hf_mem1
    (mul_pos hA_vol hδf_pos)
  -- Oscillation thresholds for `Op (T.haarVec 𝕜 p m)` (`1 ≤ m ≤ n`)
  have hK1 : ∀ m ∈ Finset.Icc 1 n, ∃ K : ℕ, ∀ B : DyadicBlockSet, K ≤ B.level → ∀ sgn,
      ‖∫ x, (Op (T.haarVec 𝕜 p m) : unitInterval → 𝕜) x * (B.rademacherBlock sgn x : 𝕜)‖ ≤
        ε (n + 1) m / C (n + 1) m := fun m _ ↦
    exists_level_norm_integral_rademacherBlock_le
      ((Lp.memLp (Op (T.haarVec 𝕜 p m))).mono_exponent Fact.out)
      (div_pos (hε_pos (n + 1) m) (hC_pos (n + 1) m))
  -- Oscillation thresholds for dual vectors `w2 m` (`1 ≤ m ≤ n`)
  let w2 (m : ℕ) : Lp 𝕜 q (volume : Measure unitInterval) :=
    (Lp.dualEquiv 𝕜 (volume : Measure unitInterval) q p hp1 hp_top).symm
      ((Lp.toDual 𝕜 (volume : Measure unitInterval) q p (T.haarVec 𝕜 q m)).comp Op)
  have hw2_eq (m : ℕ) (hm : 1 ≤ m) (v : Lp 𝕜 p (volume : Measure unitInterval)) :
      ∫ x, (Op v : unitInterval → 𝕜) x * (T.haarVec 𝕜 p m : unitInterval → 𝕜) x =
        ∫ x, (w2 m : unitInterval → 𝕜) x * (v : unitInterval → 𝕜) x := by
    rw [Lp.integral_dualEquiv_symm_mul hp1 hp_top _ v,
      ContinuousLinearMap.comp_apply, Lp.toDual_apply]
    refine integral_congr_ae ?_
    rw [T.haarVec_of_pos 𝕜 p hm, T.haarVec_of_pos 𝕜 q hm]
    filter_upwards [DyadicBlockSet.coeFn_rademacherBlockLp 𝕜 p _ _,
      DyadicBlockSet.coeFn_rademacherBlockLp 𝕜 q _ _] with x hxp hxq
    rw [hxp, hxq, mul_comm]
  have hK2 : ∀ m ∈ Finset.Icc 1 n, ∃ K : ℕ, ∀ B : DyadicBlockSet, K ≤ B.level → ∀ sgn,
      ‖∫ x, (w2 m : unitInterval → 𝕜) x * (B.rademacherBlock sgn x : 𝕜)‖ ≤
        ε m (n + 1) / C m (n + 1) := fun m _ ↦
    exists_level_norm_integral_rademacherBlock_le
      ((Lp.memLp (w2 m)).mono_exponent Fact.out)
      (div_pos (hε_pos m (n + 1)) (hC_pos m (n + 1)))
  let K1_max : ℕ := (Finset.Icc 1 n).sup fun m ↦
    if hm : m ∈ Finset.Icc 1 n then (hK1 m hm).choose else 0
  let K2_max : ℕ := (Finset.Icc 1 n).sup fun m ↦
    if hm : m ∈ Finset.Icc 1 n then (hK2 m hm).choose else 0
  let K : ℕ := max (max A.level Kf) (max K1_max K2_max)
  -- Choose `j` so `K ≤ φ j` and `∫_A haarDiagStep (φ j) ≥ (1/4) * |A|`
  have hA_avg : (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 (n + 1)) ≤
      (volume A.toSet).toReal⁻¹ * ∫ x in A.toSet, f x :=
    hst.1 (n + 1) (Nat.succ_pos n) (by omega)
  have hA_int_gt : (1 / 4 : ℝ) * (volume A.toSet).toReal < ∫ x in A.toSet, f x := by
    have hpos_term : (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ Nat.log 2 (n + 1)) := by positivity
    have h38 : (1 / 4 : ℝ) < (volume A.toSet).toReal⁻¹ * ∫ x in A.toSet, f x := by linarith
    have := mul_lt_mul_of_pos_left h38 hA_vol
    rw [← mul_assoc, mul_inv_cancel₀ hA_vol.ne', one_mul] at this
    linarith
  let hInd : Lp ℝ 2 (volume : Measure unitInterval) :=
    indicatorConstLp 2 A.measurableSet_toSet (measure_ne_top _ _) (1 : ℝ)
  have hInd_f : ∫ x, f x * hInd x = ∫ x in A.toSet, f x := by
    rw [← integral_indicator A.measurableSet_toSet]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := A.measurableSet_toSet)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    rw [hx]; by_cases hxm : x ∈ A.toSet <;> simp [hxm]
  have hInd_diag (j : ℕ) :
      ∫ x, haarDiagStep hp_top Op (φ j) x * hInd x =
        ∫ x in A.toSet, haarDiagStep hp_top Op (φ j) x := by
    rw [← integral_indicator A.measurableSet_toSet]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := A.measurableSet_toSet)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    rw [hx]; by_cases hxm : x ∈ A.toSet <;> simp [hxm]
  have hlim_A : Tendsto (fun j ↦ ∫ x in A.toSet, haarDiagStep hp_top Op (φ j) x) atTop
      (𝓝 (∫ x in A.toSet, f x)) := by
    have h := hf_lim hInd
    rw [hInd_f] at h
    exact h.congr hInd_diag
  obtain ⟨J, hJ⟩ := (hlim_A.eventually (Ioi_mem_nhds hA_int_gt)).exists_forall_of_atTop
  let j₀ := max J K
  let k := φ j₀
  have hK_le_k : K ≤ k := le_trans (le_max_right J K) (hφ.id_le j₀)
  have hA_le_k : A.level ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_le_k
  have hKf_le_k : Kf ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_le_k
  have hK1_le_k : K1_max ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK_le_k
  have hK2_le_k : K2_max ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK_le_k
  have hdiag_int : (1 / 4 : ℝ) * (volume A.toSet).toReal ≤
      ∫ x in A.toSet, haarDiagStep hp_top Op k x :=
    (hJ j₀ (le_max_left J K)).le
  let Ak : DyadicBlockSet := A.refine k hA_le_k
  have hAk_level : Ak.level = k := A.refine_level k hA_le_k
  have hAk_toSet : Ak.toSet = A.toSet := A.refine_toSet k hA_le_k
  obtain ⟨sgn, hsgn⟩ := exists_sign_le_re_integral_rademacherBlock hp_top Op Ak
  -- Define updated state `st'`
  let st' : (ℕ → ℕ) × (ℕ → ℕ → Bool) :=
    (Function.update st.1 (n + 1) k, Function.update st.2 (n + 1) sgn)
  let T' := treeFromState st'
  have hagree : ∀ j, j ≠ n + 1 → st'.1 j = st.1 j ∧ st'.2 j = st.2 j := fun j hj ↦
    ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩
  have hsplit_le : ∀ j, 1 ≤ j → j ≤ n → T'.splitLevel j = T.splitLevel j ∧
      T'.splitSign j = T.splitSign j := fun j _ hjn ↦ hagree j (by omega)
  have hnode_le : ∀ m, m ≤ 2 * n + 1 → T'.node m = T.node m := fun m hm ↦
    node_congr_of_split_eq (T₁ := T') (T₂ := T) (n := m) rfl fun j hj1 hj2 ↦
      hsplit_le j hj1 (by omega)
  have hnode_A : T'.node (n + 1) = A := hnode_le (n + 1) (by omega)
  have hhaarVec_n1 : T'.haarVec 𝕜 p (n + 1) = Ak.rademacherBlockLp 𝕜 p sgn := by
    rw [T'.haarVec_of_pos 𝕜 p (Nat.succ_pos n)]
    change DyadicBlockSet.rademacherBlockLp 𝕜 p
      ((T'.node (n + 1)).refine (max (T'.node (n + 1)).level (st'.1 (n + 1))) (le_max_left _ _))
      (st'.2 (n + 1)) = _
    simp only [st', Function.update_self, hnode_A, refine_max_eq hA_le_k, Ak]
  have hnode_2n2 : T'.node (2 * (n + 1)) = (Ak.split sgn).1 := by
    rw [T'.node_two_mul (Nat.succ_pos n)]
    change (((T'.node (n + 1)).refine
      (max (T'.node (n + 1)).level (st'.1 (n + 1))) (le_max_left _ _)).split (st'.2 (n + 1))).1 = _
    simp only [st', Function.update_self, hnode_A, refine_max_eq hA_le_k, Ak]
  have hnode_2n3 : T'.node (2 * (n + 1) + 1) = (Ak.split sgn).2 := by
    rw [T'.node_two_mul_add_one (Nat.succ_pos n)]
    change (((T'.node (n + 1)).refine
      (max (T'.node (n + 1)).level (st'.1 (n + 1))) (le_max_left _ _)).split (st'.2 (n + 1))).2 = _
    simp only [st', Function.update_self, hnode_A, refine_max_eq hA_le_k, Ak]
  refine ⟨st', ⟨?_, ?_, ?_⟩, hagree⟩
  · -- (1) Average invariant for `1 ≤ m ≤ 2 * (n + 1) + 1`
    intro m hm1 hmle
    by_cases hm_old : m ≤ 2 * n + 1
    · rw [hnode_le m hm_old]; exact hst.1 m hm1 hm_old
    · have hosc_f : |∫ x, f x * Ak.rademacherBlock sgn x| ≤ (volume Ak.toSet).toReal * δf := by
        rw [hAk_toSet]
        simpa [Real.norm_eq_abs] using hKf Ak (hAk_level ▸ hKf_le_k) sgn
      have havg_Ak : (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 (n + 1)) ≤
          (volume Ak.toSet).toReal⁻¹ * ∫ x in Ak.toSet, f x := by
        rwa [hAk_toSet]
      have hsplit_bnd := split_avg_lower_bound (hf_mem1.integrable le_rfl)
        (A.refine_nonempty hA_ne k hA_le_k) sgn havg_Ak hosc_f
      have hconst_eq :
          (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 (n + 1)) - δf =
            (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1)) := by
        dsimp only [δf]; rw [pow_succ]; ring
      have hcases : m = 2 * (n + 1) ∨ m = 2 * (n + 1) + 1 := by omega
      rcases hcases with rfl | rfl
      · have hlog0 : Nat.log 2 (2 * (n + 1)) = Nat.log 2 (n + 1) + 1 := by
          simpa using nat_log_two_mul_add (Nat.succ_pos n) (by norm_num : 0 < 2)
        rw [hnode_2n2, hlog0]
        linarith [hsplit_bnd.1, hconst_eq]
      · rw [hnode_2n3, nat_log_two_mul_add (Nat.succ_pos n) (by norm_num : 1 < 2)]
        linarith [hsplit_bnd.2, hconst_eq]
  · -- (2) Diagonal bound for `1 ≤ l ≤ n + 1`
    intro l hl1 hlle
    by_cases hl_old : l ≤ n
    · rw [matrixEntry_congr_of_split_eq (T₁ := T') (T₂ := T) rfl Op hl_old hl_old hsplit_le]
      exact hst.2.1 l hl1 hl_old
    · have hleq : l = n + 1 := by omega
      subst hleq
      rw [BlockHaarTree.matrixEntry_def, hnode_A, hhaarVec_n1, div_self hA_vol.ne',
        Real.one_rpow, mul_one, re_real_smul]
      have hre_ge : (1 / 4 : ℝ) * (volume A.toSet).toReal ≤
          RCLike.re (∫ x, (Op (Ak.rademacherBlockLp 𝕜 p sgn) : unitInterval → 𝕜) x *
            (Ak.rademacherBlockLp 𝕜 p sgn : unitInterval → 𝕜) x) := by
        calc (1 / 4 : ℝ) * (volume A.toSet).toReal
            ≤ ∫ x in A.toSet, haarDiagStep hp_top Op k x := hdiag_int
          _ = ∫ x in Ak.toSet, haarDiagStep hp_top Op Ak.level x := by
              rw [hAk_toSet, hAk_level]
          _ ≤ _ := hsgn
      have hmul := mul_le_mul_of_nonneg_left hre_ge (inv_nonneg.mpr hA_vol.le)
      calc (1 / 4 : ℝ)
          = (volume A.toSet).toReal⁻¹ * ((1 / 4 : ℝ) * (volume A.toSet).toReal) := by
            field_simp [hA_vol.ne']
        _ ≤ _ := hmul
  · -- (3) Off-diagonal bounds for `1 ≤ m, l ≤ n + 1`, `m ≠ l`
    intro m hm1 hmle l hl1 hlle hne
    by_cases hm_old : m ≤ n
    · by_cases hl_old : l ≤ n
      · rw [matrixEntry_congr_of_split_eq (T₁ := T') (T₂ := T) rfl Op hm_old hl_old hsplit_le]
        exact hst.2.2 m hm1 hm_old l hl1 hl_old hne
      · have hleq : l = n + 1 := by omega
        subst hleq
        have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, hm_old⟩
        have hKm : (hK2 m hm_mem).choose ≤ Ak.level := by
          rw [hAk_level]
          refine le_trans ?_ hK2_le_k
          calc (hK2 m hm_mem).choose
              = (if hi : m ∈ Finset.Icc 1 n then (hK2 m hi).choose else 0) := by
                simp only [hm_mem, ↓reduceDIte]
            _ ≤ K2_max := Finset.le_sup (f := fun i ↦
                if hi : i ∈ Finset.Icc 1 n then (hK2 i hi).choose else 0) hm_mem
        rw [BlockHaarTree.matrixEntry_def, hnode_le m (by omega), hnode_A, hhaarVec_n1,
          haarVec_congr_of_split_eq (T₁ := T') (T₂ := T) rfl 𝕜 p hm_old hsplit_le, norm_smul,
          Real.norm_eq_abs, abs_of_pos (hC_pos m (n + 1))]
        rw [hw2_eq m hm1 (Ak.rademacherBlockLp 𝕜 p sgn)]
        have hint_ae : ∫ x, (w2 m : unitInterval → 𝕜) x *
              (Ak.rademacherBlockLp 𝕜 p sgn : unitInterval → 𝕜) x =
            ∫ x, (w2 m : unitInterval → 𝕜) x * (Ak.rademacherBlock sgn x : 𝕜) := by
          refine integral_congr_ae ?_
          filter_upwards [Ak.coeFn_rademacherBlockLp 𝕜 p sgn] with x hx
          rw [hx]
        rw [hint_ae]
        calc C m (n + 1) * ‖∫ x, (w2 m : unitInterval → 𝕜) x * (Ak.rademacherBlock sgn x : 𝕜)‖
            ≤ C m (n + 1) * (ε m (n + 1) / C m (n + 1)) :=
              mul_le_mul_of_nonneg_left ((hK2 m hm_mem).choose_spec Ak hKm sgn)
                (hC_pos m (n + 1)).le
          _ = ε m (n + 1) := mul_div_cancel₀ _ (hC_pos m (n + 1)).ne'
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      have hl_old : l ≤ n := by omega
      have hl_mem : l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hl1, hl_old⟩
      have hKl : (hK1 l hl_mem).choose ≤ Ak.level := by
        rw [hAk_level]
        refine le_trans ?_ hK1_le_k
        calc (hK1 l hl_mem).choose
            = (if hi : l ∈ Finset.Icc 1 n then (hK1 l hi).choose else 0) := by
              simp only [hl_mem, ↓reduceDIte]
          _ ≤ K1_max := Finset.le_sup (f := fun i ↦
              if hi : i ∈ Finset.Icc 1 n then (hK1 i hi).choose else 0) hl_mem
      rw [BlockHaarTree.matrixEntry_def, hnode_A, hnode_le l (by omega), hhaarVec_n1,
        haarVec_congr_of_split_eq (T₁ := T') (T₂ := T) rfl 𝕜 p hl_old hsplit_le, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hC_pos (n + 1) l)]
      have hint_ae : ∫ x, (Op (T.haarVec 𝕜 p l) : unitInterval → 𝕜) x *
            (Ak.rademacherBlockLp 𝕜 p sgn : unitInterval → 𝕜) x =
          ∫ x, (Op (T.haarVec 𝕜 p l) : unitInterval → 𝕜) x * (Ak.rademacherBlock sgn x : 𝕜) := by
        refine integral_congr_ae ?_
        filter_upwards [Ak.coeFn_rademacherBlockLp 𝕜 p sgn] with x hx
        rw [hx]
      rw [hint_ae]
      calc C (n + 1) l *
              ‖∫ x, (Op (T.haarVec 𝕜 p l) : unitInterval → 𝕜) x *
                (Ak.rademacherBlock sgn x : 𝕜)‖
          ≤ C (n + 1) l * (ε (n + 1) l / C (n + 1) l) :=
            mul_le_mul_of_nonneg_left ((hK1 l hl_mem).choose_spec Ak hKl sgn)
              (hC_pos (n + 1) l).le
        _ = ε (n + 1) l := mul_div_cancel₀ _ (hC_pos (n + 1) l).ne'

/-- Main extraction theorem: if a subsequence of the Haar diagonal step functions of `Op`
converges weakly in $L^2([0,1]; \mathbb{R})$ to a function `f` with $\int_0^1 f \ge \tfrac{1}{2}$,
then there exists a `BlockHaarTree` with diagonal entries having real part at least $\tfrac{1}{4}$
and off-diagonal entries bounded by any prescribed positive array `ε`. -/
theorem exists_blockHaarTree_of_haarDiag_weakLimit {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Op : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : Lp ℝ 2 (volume : Measure unitInterval)}
    (hf_lim : ∀ h : Lp ℝ 2 (volume : Measure unitInterval),
      Tendsto (fun k ↦ ∫ x, haarDiagStep hp_top Op (φ k) x * h x) atTop (𝓝 (∫ x, f x * h x)))
    (hf_int : (1 / 2 : ℝ) ≤ ∫ x, f x)
    (ε : ℕ → ℕ → ℝ) (hε_pos : ∀ m n, 0 < ε m n) :
    ∃ T : BlockHaarTree,
      (∀ n, 1 ≤ n → (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry Op n n)) ∧
      (∀ m, 1 ≤ m → ∀ n, 1 ≤ n → m ≠ n → ‖T.matrixEntry Op m n‖ ≤ ε m n) := by
  have hInv0 : treeInv Op f ε 0 (fun _ ↦ 0, fun _ _ ↦ true) := by
    refine ⟨fun m hm1 hmle ↦ ?_, fun k hk1 hkle ↦ by omega, fun m hm1 hmle ↦ by omega⟩
    have hm : m = 1 := by omega
    subst hm
    change (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 1) ≤
      (volume ((treeFromState _).node 1).toSet).toReal⁻¹ *
        ∫ x in ((treeFromState _).node 1).toSet, f x
    rw [BlockHaarTree.node_one]
    change (3 / 8 : ℝ) + 1 / (8 * (2 : ℝ) ^ Nat.log 2 1) ≤
      (volume (DyadicBlockSet.singleton (by norm_num : 0 < 1)).toSet).toReal⁻¹ *
        ∫ x in (DyadicBlockSet.singleton (by norm_num : 0 < 1)).toSet, f x
    rw [treeOf_root_def, measure_univ, ENNReal.toReal_one, inv_one, one_mul, setIntegral_univ]
    norm_num
    linarith
  let stepFn (n : ℕ) (s : { st // treeInv Op f ε n st }) :
      { st' // treeInv Op f ε (n + 1) st' ∧
        ∀ j, j ≠ n + 1 → st'.1 j = s.1.1 j ∧ st'.2 j = s.1.2 j } :=
    let h := treeInv_step hp1 hp_top Op hφ hf_lim ε hε_pos n s.1 s.2
    ⟨h.choose, h.choose_spec⟩
  let seq : ∀ n : ℕ, { st // treeInv Op f ε n st } :=
    Nat.rec ⟨(fun _ ↦ 0, fun _ _ ↦ true), hInv0⟩ fun n s ↦ ⟨(stepFn n s).1, (stepFn n s).2.1⟩
  have hseq_agree (n j : ℕ) (hj : j ≠ n + 1) :
      (seq (n + 1)).1.1 j = (seq n).1.1 j ∧ (seq (n + 1)).1.2 j = (seq n).1.2 j :=
    (stepFn n (seq n)).2.2 j hj
  have hseq_stable (n d j : ℕ) (hj : j ≤ n) :
      (seq (n + d)).1.1 j = (seq n).1.1 j ∧ (seq (n + d)).1.2 j = (seq n).1.2 j := by
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hne : j ≠ n + d + 1 := by omega
      have h1 := hseq_agree (n + d) j hne
      exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
  let T : BlockHaarTree :=
    { root := DyadicBlockSet.singleton (by norm_num : 0 < 1)
      root_nonempty := DyadicBlockSet.singleton_nonempty (by norm_num : 0 < 1)
      splitLevel := fun j ↦ (seq j).1.1 j
      splitSign := fun j ↦ (seq j).1.2 j }
  have hT_split (N j : ℕ) (hj : j ≤ N) :
      T.splitLevel j = (treeFromState (seq N).1).splitLevel j ∧
      T.splitSign j = (treeFromState (seq N).1).splitSign j := by
    have hst := hseq_stable j (N - j) j le_rfl
    have hadd : j + (N - j) = N := Nat.add_sub_of_le hj
    rw [hadd] at hst
    exact ⟨hst.1.symm, hst.2.symm⟩
  refine ⟨T, fun n hn ↦ ?_, fun m hm n hn hne ↦ ?_⟩
  · rw [matrixEntry_congr_of_split_eq (T₁ := T) (T₂ := treeFromState (seq n).1) rfl Op
      le_rfl le_rfl fun j _ hj ↦ hT_split n j hj]
    exact (seq n).2.2.1 n hn le_rfl
  · let N := max m n
    rw [matrixEntry_congr_of_split_eq (T₁ := T) (T₂ := treeFromState (seq N).1) rfl Op
      (le_max_left m n) (le_max_right m n) fun j _ hj ↦ hT_split N j hj]
    exact (seq N).2.2.2 m hm (le_max_left m n) n hn (le_max_right m n) hne

/-! ### 6. Combined projection-splitting corollary -/

/-- Projection-splitting corollary: for any bounded linear operator `P` on
$L^p([0,1]; \mathbb{K})$ ($1 < p < \infty$) and any positive array `ε`, either `P` or `id - P`
admits a `BlockHaarTree` with diagonal real parts at least $\tfrac{1}{4}$ and off-diagonal
entries bounded by `ε`. -/
theorem exists_blockHaarTree_of_projection {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (P : Lp 𝕜 p (volume : Measure unitInterval) →L[𝕜] Lp 𝕜 p (volume : Measure unitInterval))
    (ε : ℕ → ℕ → ℝ) (hε_pos : ∀ m n, 0 < ε m n) :
    (∃ T : BlockHaarTree,
      (∀ n, 1 ≤ n → (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry P n n)) ∧
      (∀ m, 1 ≤ m → ∀ n, 1 ≤ n → m ≠ n → ‖T.matrixEntry P m n‖ ≤ ε m n)) ∨
    (∃ T : BlockHaarTree,
      (∀ n, 1 ≤ n →
        (1 / 4 : ℝ) ≤ RCLike.re (T.matrixEntry (ContinuousLinearMap.id 𝕜 _ - P) n n)) ∧
      (∀ m, 1 ≤ m → ∀ n, 1 ≤ n → m ≠ n →
        ‖T.matrixEntry (ContinuousLinearMap.id 𝕜 _ - P) m n‖ ≤ ε m n)) := by
  obtain ⟨φ, f, hφ, hf_lim'⟩ := exists_subseq_weakTendsto_L2
    (g := fun k ↦ haarDiagStepLp hp_top P k) (M := ‖P‖) (norm_haarDiagStepLp_le hp_top P)
  have hf_lim (h : Lp ℝ 2 (volume : Measure unitInterval)) :
      Tendsto (fun k ↦ ∫ x, haarDiagStep hp_top P (φ k) x * h x) atTop (𝓝 (∫ x, f x * h x)) :=
    (hf_lim' h).congr fun k ↦ integral_congr_ae (by
      filter_upwards [coeFn_haarDiagStepLp hp_top P (φ k)] with x hx; rw [hx])
  by_cases hf_half : (1 / 2 : ℝ) ≤ ∫ x, f x
  · exact Or.inl (exists_blockHaarTree_of_haarDiag_weakLimit hp1 hp_top P hφ hf_lim hf_half ε
      hε_pos)
  · right
    let oneLp : Lp ℝ 2 (volume : Measure unitInterval) :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
    have hone_ae : (oneLp : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
      rw [hx, Set.indicator_univ]
    let f' : Lp ℝ 2 (volume : Measure unitInterval) := oneLp - f
    have hf'_ae : (f' : unitInterval → ℝ) =ᵐ[volume] fun x ↦ 1 - f x := by
      filter_upwards [Lp.coeFn_sub oneLp f, hone_ae] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have hf'_int : (1 / 2 : ℝ) ≤ ∫ x, f' x := by
      have hEq : ∫ x, f' x = 1 - ∫ x, f x := by
        rw [integral_congr_ae hf'_ae,
          integral_sub (integrable_const (1 : ℝ)) ((Lp.memLp f).integrable one_le_two)]
        simp [Measure.real_def]
      linarith
    have hf'_lim (h : Lp ℝ 2 (volume : Measure unitInterval)) :
        Tendsto (fun k ↦ ∫ x, haarDiagStep hp_top (ContinuousLinearMap.id 𝕜 _ - P) (φ k) x * h x)
          atTop (𝓝 (∫ x, f' x * h x)) := by
      have hh_int : Integrable (h : unitInterval → ℝ) (volume : Measure unitInterval) :=
        (Lp.memLp h).integrable one_le_two
      have hlim_eq : ∫ x, f' x * h x = (∫ x, h x) - ∫ x, f x * h x := by
        have hfh : Integrable (fun x ↦ f x * h x) (volume : Measure unitInterval) :=
          (Lp.memLp f).integrable_mul (Lp.memLp h)
        rw [integral_congr_ae (by filter_upwards [hf'_ae] with x hx; rw [hx, sub_mul, one_mul]),
          integral_sub hh_int hfh]
      rw [hlim_eq]
      refine (tendsto_const_nhds.sub (hf_lim h)).congr fun k ↦ ?_
      have hdh : Integrable (fun x ↦ haarDiagStep hp_top P (φ k) x * h x)
          (volume : Measure unitInterval) :=
        (memLp_haarDiagStep hp_top P (φ k)).integrable_mul (Lp.memLp h)
      have hstep_eq : ∀ x,
          haarDiagStep hp_top (ContinuousLinearMap.id 𝕜 _ - P) (φ k) x * h x =
            h x - haarDiagStep hp_top P (φ k) x * h x := fun x ↦ by
        have hsum := haarDiagStep_add_sub_id hp_top P (φ k) x
        have hsub : haarDiagStep hp_top (ContinuousLinearMap.id 𝕜 _ - P) (φ k) x =
            1 - haarDiagStep hp_top P (φ k) x := by linarith
        rw [hsub]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hstep_eq), integral_sub hh_int hdh]
    exact exists_blockHaarTree_of_haarDiag_weakLimit hp1 hp_top (ContinuousLinearMap.id 𝕜 _ - P)
      hφ hf'_lim hf'_int ε hε_pos

end PaperLib.MeasureTheory.unitInterval
