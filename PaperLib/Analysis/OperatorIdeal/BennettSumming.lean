module

public import PaperLib.Analysis.OperatorIdeal.MaureyStableSumming

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Bennett's Summing Theorems for Operators out of `ℓ_1`

standard Lean axioms `(q, p)`-summability theorems for bounded linear operators `ℓ_1(I, 𝕜) → Y`
and
`ℓ_1(I, 𝕜) → ℓ_p(J, 𝕜)` (Bennett 1977, Proposition 5.2(i) and (iv)):

1. **Cotype `2` of `ℓ_1(I, 𝕜)`**: every bounded linear operator `ℓ_1(I, 𝕜) → Y` into any
   seminormed space over `ℝ` or `ℂ` is `(2, 1)`-summing (`lp.isQPSumming_two_one_any`).
2. **Bennett's Proposition 5.2(i)**: for `2 ≤ p < ∞` and arbitrary index types `I, J`, every
   bounded operator `T : ℓ_1(I, 𝕜) → ℓ_p(J, 𝕜)` has `(2p/(2+p), 1)`-summing and `(p, 2)`-summing
   gauges bounded by `16 * ‖T‖` (`lp.qpSummingENorm_two_mul_div_add_one_le`,
   `lp.qpSummingENorm_self_two_le`), and in particular is `(2p/(2+p), 1)`-summing
   (`lp.isQPSumming_two_mul_div_add_one`) and `(p, 2)`-summing (`lp.isQPSumming_self_two`),
   via Grothendieck's theorem (`lp.summingENorm_one_to_innerProductSpace`) combined with diagonal
   factorization `ℓ_p(F) → ℓ_2(F)`.
3. **Bennett's Proposition 5.2(iv)**: for `2 ≤ r < p < ∞` and `p ≤ q`, every bounded operator
   `T : ℓ_1(I, 𝕜) → ℓ_p(J, 𝕜)` is `(q, r)`-summing (`lp.isQPSumming_of_two_le_of_lt_of_le`),
   deduced by finite-dimensional duality from Maurey's `ℓ_∞(F) → ℓ_r(G)` `p`-summing theorem
   (`ContinuousLinearMap.exists_summingENorm_piLp_top_le`).

## Main declarations

- `lp.isQPSumming_two_one_any`.
- `lp.qpSummingENorm_two_mul_div_add_one_le`, `lp.isQPSumming_two_mul_div_add_one`.
- `lp.qpSummingENorm_self_two_le`, `lp.isQPSumming_self_two`.
- `lp.isQPSumming_of_two_le_of_lt_of_le`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Private `PiLp`, `lp` limit, and diagonal scaling utilities -/

private lemma piLp_norm_rpow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : PiLp p E) :
    ‖x‖ ^ p.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma piLp_norm_toLp_le_of_le {ι : Type*} [Fintype ι] {E : Type*}
    [SeminormedAddCommGroup E] {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]
    (hr : 0 < r.toReal) (hrp : r.toReal ≤ p.toReal) (x : ι → E) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp r x‖ := by
  have hp : 0 < p.toReal := hr.trans_le hrp
  have hsp (t : ℝ) (ht : 0 ≤ t) : t ^ p.toReal = t ^ (p.toReal - r.toReal) * t ^ r.toReal := by
    rw [← Real.rpow_add' ht (by linarith), sub_add_cancel]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).1 ?_
  rw [piLp_norm_rpow hp, hsp _ (norm_nonneg _), piLp_norm_rpow hr, mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [hsp _ (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
      (PiLp.norm_apply_le (WithLp.toLp r x) i) (sub_nonneg.2 hrp)) (by positivity)

private lemma piLp_top_eq_sum_single {𝕜 F : Type*} [RCLike 𝕜] [Fintype F] [DecidableEq F]
    (y : PiLp ∞ (fun _ : F ↦ 𝕜)) :
    y = ∑ k : F, y.ofLp k • PiLp.single ∞ k (1 : 𝕜) := by
  ext k; simp [Pi.single_apply]

private lemma hasCotype_lp_one_any (𝕜 I : Type*) [RCLike 𝕜] :
    TauCeti.HasCotype (lp (fun _ : I ↦ 𝕜) 1) 2 (Real.toNNReal √2) := by
  classical
  rw [TauCeti.hasCotype_iff]; intro n y; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have htrunc (s : Finset I) : ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤
      √2 * TauCeti.rademacherSecondMoment y := by
    have hmink : ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤
        ∑ k ∈ s, ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ := by
      rw [show WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖) =
        ∑ k ∈ s, WithLp.toLp 2 (fun i : Fin n ↦ ‖y i k‖) by ext i; simp]
      exact (norm_sum_le s _).trans_eq
        (sum_congr rfl fun k _ ↦ PiLp.norm_norm (WithLp.toLp 2 fun i ↦ y i k))
    have hkhin (k : I) : ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ ≤
        √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ := by
      have h1 :=
        PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
          (y · k)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2, mul_comm] at h1
      simpa [TauCeti.rademacherMoment_def_khintchine] using h1
    have hcoord (ε : Fin n → ℤˣ) :
        ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ ≤ ‖∑ i : Fin n, ε i • y i‖ := by
      have happly (k : I) : (∑ i : Fin n, ε i • y i) k = ∑ i : Fin n, ε i • y i k := by
        let ev : lp (fun _ : I ↦ 𝕜) 1 →+ 𝕜 := ⟨⟨(· k), rfl⟩, fun _ _ ↦ rfl⟩
        change ev (∑ i : Fin n, ε i • y i) = _
        rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, map_zsmul]; rfl
      have hle := lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos (∑ i, ε i • y i) s
      simp only [ENNReal.toReal_one, Real.rpow_one] at hle
      exact (sum_congr rfl fun k _ ↦ by rw [← happly k]).trans_le hle
    calc ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖
        ≤ √2 * 𝔼 ε : Fin n → ℤˣ, ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ :=
          (hmink.trans (sum_le_sum fun k _ ↦ hkhin k)).trans_eq
            (by rw [← mul_sum, ← expect_sum_comm])
      _ ≤ √2 * TauCeti.rademacherMomentKhintchine 1 y := by
          simpa [TauCeti.rademacherMoment_def_khintchine] using
            mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦ hcoord ε) hsqrt2.le
      _ ≤ √2 * TauCeti.rademacherSecondMoment y := mul_le_mul_of_nonneg_left
          (TauCeti.rademacherMoment_one_le_rademacherSecondMoment y) hsqrt2.le
  have htend : Tendsto (fun s : Finset I ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖)
      atTop (𝓝 ‖WithLp.toLp 2 y‖) := by
    rw [← PiLp.norm_norm (WithLp.toLp 2 y)]
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).norm.tendsto _).comp
      (tendsto_pi_nhds.2 fun i ↦ ?_)
    have hsum : Tendsto (fun s : Finset I ↦ ∑ k ∈ s, ‖y i k‖ ^ (1 : ℝ≥0∞).toReal)
        atTop (𝓝 (‖y i‖ ^ (1 : ℝ≥0∞).toReal)) := by
      rw [lp.norm_rpow_eq_tsum (by simp)]; exact ((lp.memℓp (y i)).summable (by simp)).hasSum
    simpa [ENNReal.toReal_one, Real.rpow_one] using hsum
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

private lemma tendsto_sum_rpow_lp {𝕜 J : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (y : lp (fun _ : J ↦ 𝕜) p) :
    Tendsto (fun F : Finset J ↦ (∑ j ∈ F, ‖y j‖ ^ p.toReal) ^ (1 / p.toReal))
      atTop (𝓝 ‖y‖) := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hcont := (Real.continuousAt_rpow_const (‖y‖ ^ p.toReal) (1 / p.toReal)
    (Or.inr (one_div_nonneg.2 hp0.le))).tendsto.comp
    (by rw [lp.norm_rpow_eq_tsum hp0]; exact ((lp.memℓp y).summable hp0).hasSum)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hcont

private lemma tendsto_finsetSum_lp_rpow {𝕜 J : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {n : ℕ} (y : Fin n → lp (fun _ : J ↦ 𝕜) p) :
    Tendsto (fun G : Finset J ↦ (∑ i, ∑ j ∈ G, ‖y i j‖ ^ p.toReal) ^ (1 / p.toReal))
      atTop (𝓝 ‖WithLp.toLp p y‖) := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  rw [PiLp.norm_eq_sum hp0]
  exact (Real.continuousAt_rpow_const _ (1 / p.toReal)
    (Or.inr (one_div_nonneg.2 hp0.le))).tendsto.comp (tendsto_finsetSum univ fun i _ ↦ by
      rw [lp.norm_rpow_eq_tsum hp0]; exact ((lp.memℓp (y i)).summable hp0).hasSum)

private lemma exists_diagonalScale {𝕜 J : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) (F : Finset J) {u : F → ℝ}
    (hu_nn : ∀ j, 0 ≤ u j) (hu_sum : ∑ j : F, u j ≤ 1) :
    ∃ D : lp (fun _ : J ↦ 𝕜) p →L[𝕜] EuclideanSpace 𝕜 F,
      ‖D‖ ≤ 1 ∧ ∀ y, ‖D y‖ ^ 2 =
        ∑ j : F, u j ^ ((p.toReal - 2) / p.toReal) * ‖y j.1‖ ^ 2 := by
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · let Dₗ : lp (fun _ : J ↦ 𝕜) 2 →ₗ[𝕜] EuclideanSpace 𝕜 F :=
      ⟨⟨fun y ↦ WithLp.toLp 2 (fun j : F ↦ y j.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hbdd (y : lp (fun _ : J ↦ 𝕜) 2) : ‖Dₗ y‖ ≤ 1 * ‖y‖ := by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq]; change ∑ j : F, ‖y j.1‖ ^ 2 ≤ ‖y‖ ^ 2
      rw [Finset.sum_coe_sort F fun j ↦ ‖y j‖ ^ 2]
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) y F
    refine ⟨Dₗ.mkContinuous 1 hbdd, Dₗ.mkContinuous_norm_le zero_le_one hbdd, fun y ↦ ?_⟩
    rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofNat, sub_self, zero_div, Real.rpow_zero, one_mul]; rfl
  · set P := p.toReal
    have hP2 : 2 < P := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).2 hp2_lt
    have hP0 : 0 < P := by linarith
    have hPsub : 0 < P - 2 := sub_pos.2 hP2
    have hconj : (P / (P - 2)).HolderConjugate (P / 2) :=
      ⟨by field_simp [hP0.ne', hPsub.ne']; ring, div_pos hP0 hPsub, div_pos hP0 two_pos⟩
    let Dₗ : lp (fun _ : J ↦ 𝕜) p →ₗ[𝕜] EuclideanSpace 𝕜 F :=
      { toFun := fun y ↦ WithLp.toLp 2 fun j : F ↦ ((u j ^ ((P - 2) / (2 * P)) : ℝ) : 𝕜) * y j.1
        map_add' := fun _ _ ↦ by ext j; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext j; simp [mul_left_comm] }
    have hnorm_sq (y : lp (fun _ : J ↦ 𝕜) p) :
        ‖Dₗ y‖ ^ 2 = ∑ j : F, u j ^ ((P - 2) / P) * ‖y j.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun j _ ↦ ?_
      change ‖((u j ^ ((P - 2) / (2 * P)) : ℝ) : 𝕜) * y j.1‖ ^ 2 = _
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hu_nn j) _), mul_pow,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn j)]; congr 2; push_cast; ring
    have hbdd (y : lp (fun _ : J ↦ 𝕜) p) : ‖Dₗ y‖ ≤ 1 * ‖y‖ := by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_; rw [hnorm_sq y]
      have h1 : (∑ j : F, |u j ^ ((P - 2) / P)| ^ (P / (P - 2))) ^ (1 / (P / (P - 2))) ≤ 1 :=
        Real.rpow_le_one (sum_nonneg fun _ _ ↦ by positivity) ((sum_congr rfl fun j _ ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (hu_nn j) _), ← Real.rpow_mul (hu_nn j),
            show (P - 2) / P * (P / (P - 2)) = 1 by field_simp [hP0.ne', hPsub.ne'],
            Real.rpow_one]).trans_le hu_sum) (by positivity)
      have h2 : (∑ j : F, |‖y j.1‖ ^ 2| ^ (P / 2)) ^ (1 / (P / 2)) ≤ ‖y‖ ^ 2 := by
        rw [show ∑ j : F, |‖y j.1‖ ^ 2| ^ (P / 2) = ∑ j ∈ F, ‖y j‖ ^ P by
          rw [← Finset.sum_coe_sort F fun j ↦ ‖y j‖ ^ P]
          exact sum_congr rfl fun j _ ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring]
        exact (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
          (lp.sum_rpow_le_norm_rpow hP0 y F) (by positivity)).trans_eq (by
            rw [← Real.rpow_mul (norm_nonneg _),
              show P * (1 / (P / 2)) = 2 by field_simp [hP0.ne'], Real.rpow_two])
      exact (Real.inner_le_Lp_mul_Lq univ (fun j : F ↦ u j ^ ((P - 2) / P))
        (fun j ↦ ‖y j.1‖ ^ 2) hconj).trans
        ((mul_le_mul h1 h2 (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _)
          zero_le_one).trans_eq (one_mul _))
    exact ⟨Dₗ.mkContinuous 1 hbdd, Dₗ.mkContinuous_norm_le zero_le_one hbdd, hnorm_sq⟩

private lemma rpow_diag_term_le {P S c t u : ℝ} (hP2 : 2 ≤ P) (hS : 0 < S) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hle : S⁻¹ * (c * t ^ P) ≤ u) :
    S ^ (-((P - 2) / P)) * c ^ ((P - 2) / P) * t ^ P ≤ u ^ ((P - 2) / P) * t ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hle (div_nonneg (sub_nonneg.2 hP2) hP0.le)
  rw [Real.mul_rpow (inv_nonneg.2 hS.le) (by positivity), Real.inv_rpow hS.le,
    ← Real.rpow_neg hS.le, Real.mul_rpow hc (by positivity), ← Real.rpow_mul ht,
    mul_div_cancel₀ _ hP0.ne'] at hrpow
  have htp : t ^ (P - 2) * t ^ 2 = t ^ P := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add' ht (by push_cast; linarith)]
    congr 1; push_cast; ring
  simpa only [mul_assoc, htp] using mul_le_mul_of_nonneg_right hrpow (sq_nonneg t)

/-! ### Section 1: Bennett's Proposition 5.2(i) -/

namespace lp

/-- Every bounded linear operator from `lp (fun _ : I ↦ 𝕜) 1` into any seminormed space `Y`
over `ℝ` or `ℂ` is `(2, 1)`-summing. -/
theorem isQPSumming_two_one_any {𝕜 I Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] Y) :
    TauCeti.IsQPSumming 2 1 T := by
  simpa [ContinuousLinearMap.comp_id] using
    (hasCotype_lp_one_any 𝕜 I).isQPSumming_id (𝕜 := 𝕜) |>.comp_left two_ne_zero T

/-- **Quantitative `(2p/(2+p), 1)`-summing gauge bound for `ℓ_1 → ℓ_p`.** For `2 ≤ p < ∞` and
arbitrary index types `I, J`, every bounded linear operator
`T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p` satisfies
`T.qpSummingENorm (ENNReal.ofReal (2 * p.toReal / (2 + p.toReal))) 1 ≤ ENNReal.ofReal (16 * ‖T‖)`.
-/
theorem qpSummingENorm_two_mul_div_add_one_le {𝕜 I J : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p) :
    T.qpSummingENorm (ENNReal.ofReal (2 * p.toReal / (2 + p.toReal))) 1 ≤
      ENNReal.ofReal (16 * ‖T‖) := by
  classical
  set P := p.toReal; set Q := 2 * P / (2 + P)
  have hP2 : 2 ≤ P := by simpa using ENNReal.toReal_mono hp_top hp2
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := div_pos (by linarith) (by linarith)
  have hQ_toReal : (ENNReal.ofReal Q).toReal = Q := ENNReal.toReal_ofReal hQ0.le
  rw [ContinuousLinearMap.qpSummingENorm_le_ofReal_iff (by positivity)]; intro n x
  have htrunc (F : Finset J) :
      (∑ i : Fin n, ((∑ j ∈ F, ‖T (x i) j‖ ^ P) ^ (1 / P)) ^ Q) ^ (1 / Q) ≤
        16 * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
    set A : Fin n → ℝ := fun i ↦ (∑ j ∈ F, ‖T (x i) j‖ ^ P) ^ (1 / P)
    have hA_nn (i : Fin n) : 0 ≤ A i :=
      Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _
    have hA_pow (i : Fin n) : A i ^ P = ∑ j ∈ F, ‖T (x i) j‖ ^ P := by
      dsimp [A]; rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hP0.ne', Real.rpow_one]
    set S := ∑ i : Fin n, A i ^ Q
    have hS_nn : 0 ≤ S := sum_nonneg fun i _ ↦ Real.rpow_nonneg (hA_nn i) Q
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (one_div_ne_zero hQ0.ne')]; positivity
    let u : F → ℝ := fun j ↦
      S⁻¹ * ∑ k : Fin n, if 0 < A k then A k ^ (Q - P) * ‖T (x k) j.1‖ ^ P else 0
    have hu_nn (j : F) : 0 ≤ u j :=
      mul_nonneg (inv_nonneg.2 hS_pos.le) (sum_nonneg fun k _ ↦ by split_ifs <;> positivity)
    have hu_sum : ∑ j : F, u j ≤ 1 := le_of_eq <| by
      dsimp [u]; rw [← mul_sum, sum_comm]
      have hinner (k : Fin n) :
          (∑ j : F, if 0 < A k then A k ^ (Q - P) * ‖T (x k) j.1‖ ^ P else 0) = A k ^ Q := by
        by_cases hk : 0 < A k
        · simp only [hk, ↓reduceIte, ← mul_sum]
          rw [Finset.sum_coe_sort F fun j ↦ ‖T (x k) j‖ ^ P, ← hA_pow k,
            ← Real.rpow_add hk, sub_add_cancel]
        · simp [le_antisymm (le_of_not_gt hk) (hA_nn k), Real.zero_rpow hQ0.ne']
      exact (congrArg (S⁻¹ * ·) (sum_congr rfl fun k _ ↦ hinner k)).trans
        (inv_mul_cancel₀ hS_pos.ne')
    obtain ⟨D, hD_norm, hD_sq⟩ := exists_diagonalScale (𝕜 := 𝕜) hp2 hp_top F hu_nn hu_sum
    have hlow (i : Fin n) : S ^ (-((P - 2) / (2 * P))) * A i ^ Q ≤ ‖(D.comp T) (x i)‖ := by
      by_cases hi : 0 < A i
      · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
        rw [ContinuousLinearMap.comp_apply, hD_sq,
          show (S ^ (-((P - 2) / (2 * P))) * A i ^ Q) ^ 2 = S ^ (-((P - 2) / P)) * A i ^ (2 * Q) by
            rw [mul_pow, ← Real.rpow_natCast (S ^ _) 2, ← Real.rpow_mul hS_pos.le,
              ← Real.rpow_natCast (A i ^ Q) 2, ← Real.rpow_mul (hA_nn i)]
            congr 2 <;> push_cast <;> ring]
        have hge := sum_le_sum fun (j : F) (_ : j ∈ univ) ↦ rpow_diag_term_le hP2 hS_pos
          (Real.rpow_nonneg (hA_nn i) (Q - P)) (norm_nonneg (T (x i) j.1))
          (mul_le_mul_of_nonneg_left (by
            simpa [hi] using single_le_sum (f := fun k : Fin n ↦
                if 0 < A k then A k ^ (Q - P) * ‖T (x k) j.1‖ ^ P else 0)
              (fun k _ ↦ by split_ifs <;> positivity) (mem_univ i)) (inv_nonneg.2 hS_pos.le))
        rwa [← mul_sum, Finset.sum_coe_sort F fun j ↦ ‖T (x i) j‖ ^ P, ← hA_pow i, mul_assoc,
          ← Real.rpow_mul (hA_nn i), ← Real.rpow_add hi,
          show (Q - P) * ((P - 2) / P) + P = 2 * Q by
            dsimp [Q]; field_simp [hP0.ne', show (2 : ℝ) + P ≠ 0 by linarith]; ring] at hge
      · simp [le_antisymm (le_of_not_gt hi) (hA_nn i), Real.zero_rpow hQ0.ne', norm_nonneg]
    have hG := (ContinuousLinearMap.summingENorm_le_ofReal_iff (by positivity)).1
      (summingENorm_one_to_innerProductSpace (D.comp T)) n x
    rw [PiLp.norm_eq_of_L1] at hG
    have hcomp : ‖D.comp T‖ ≤ ‖T‖ :=
      (ContinuousLinearMap.opNorm_comp_le D T).trans
        (mul_le_of_le_one_left (norm_nonneg T) hD_norm)
    have hS_step : S ^ (1 / Q) ≤ ∑ i : Fin n, ‖(D.comp T) (x i)‖ := by
      rw [show S ^ (1 / Q) = S ^ (-((P - 2) / (2 * P))) * S by
        rw [← Real.rpow_add_one hS_pos.ne']; congr 1; dsimp [Q]; field_simp [hP0.ne']; ring,
        mul_sum]
      exact sum_le_sum fun i _ ↦ hlow i
    exact (hS_step.trans hG).trans (by gcongr)
  have htend : Tendsto (fun F : Finset J ↦
        (∑ i : Fin n, ((∑ j ∈ F, ‖T (x i) j‖ ^ P) ^ (1 / P)) ^ Q) ^ (1 / Q))
      atTop (𝓝 ‖WithLp.toLp (ENNReal.ofReal Q) (fun i ↦ T (x i))‖) := by
    rw [PiLp.norm_eq_sum (by rw [hQ_toReal]; exact hQ0), hQ_toReal]
    exact (Real.continuousAt_rpow_const _ (1 / Q) (Or.inr (one_div_nonneg.2 hQ0.le))).tendsto.comp
      (tendsto_finsetSum univ fun i _ ↦ (Real.continuousAt_rpow_const ‖T (x i)‖ Q
        (Or.inr hQ0.le)).tendsto.comp (tendsto_sum_rpow_lp hp_top (T (x i))))
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-- **Bennett (1977), Proposition 5.2(i) (first part).** For `2 ≤ p < ∞` and arbitrary index
types `I, J`, every bounded operator `T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p`
is `(2p/(2+p), 1)`-summing. -/
theorem isQPSumming_two_mul_div_add_one {𝕜 I J : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p) :
    TauCeti.IsQPSumming (ENNReal.ofReal (2 * p.toReal / (2 + p.toReal))) 1 T :=
  TauCeti.isQPSumming_iff.2 ⟨16 * ‖T‖, by positivity,
    (ContinuousLinearMap.qpSummingENorm_le_ofReal_iff (by positivity)).1
      (qpSummingENorm_two_mul_div_add_one_le hp2 hp_top T)⟩

/-- **Quantitative `(p, 2)`-summing gauge bound for `ℓ_1 → ℓ_p`.** For `2 ≤ p < ∞` and arbitrary
index types `I, J`, every bounded linear operator
`T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p` satisfies
`T.qpSummingENorm p 2 ≤ ENNReal.ofReal (16 * ‖T‖)`. -/
theorem qpSummingENorm_self_two_le {𝕜 I J : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p) :
    T.qpSummingENorm p 2 ≤ ENNReal.ofReal (16 * ‖T‖) := by
  classical
  set P := p.toReal
  have hP2 : 2 ≤ P := by simpa using ENNReal.toReal_mono hp_top hp2
  have hP0 : 0 < P := by linarith
  rw [ContinuousLinearMap.qpSummingENorm_le_ofReal_iff (by positivity)]; intro n x
  have htrunc (F : Finset J) : (∑ i : Fin n, ∑ j ∈ F, ‖T (x i) j‖ ^ P) ^ (1 / P) ≤
      16 * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x := by
    set S := ∑ i : Fin n, ∑ j ∈ F, ‖T (x i) j‖ ^ P
    have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (one_div_ne_zero hP0.ne')]; positivity
    let u : F → ℝ := fun j ↦ S⁻¹ * ∑ k : Fin n, ‖T (x k) j.1‖ ^ P
    have hu_nn (j : F) : 0 ≤ u j :=
      mul_nonneg (inv_nonneg.2 hS_pos.le) (sum_nonneg fun _ _ ↦ by positivity)
    have hu_sum : ∑ j : F, u j ≤ 1 := le_of_eq <| by
      dsimp [u]; rw [← mul_sum, sum_comm]
      exact (congrArg (S⁻¹ * ·) (sum_congr rfl fun k _ ↦
        Finset.sum_coe_sort F fun j ↦ ‖T (x k) j‖ ^ P)).trans (inv_mul_cancel₀ hS_pos.ne')
    obtain ⟨D, hD_norm, hD_sq⟩ := exists_diagonalScale (𝕜 := 𝕜) hp2 hp_top F hu_nn hu_sum
    have hlow (i : Fin n) : S ^ (-((P - 2) / P)) * ∑ j ∈ F, ‖T (x i) j‖ ^ P ≤
        ‖(D.comp T) (x i)‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, hD_sq,
        ← Finset.sum_coe_sort F fun j ↦ ‖T (x i) j‖ ^ P, mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      simpa only [Real.one_rpow, mul_one] using rpow_diag_term_le hP2 hS_pos zero_le_one
        (norm_nonneg (T (x i) j.1)) (by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left
            (single_le_sum (f := fun k : Fin n ↦ ‖T (x k) j.1‖ ^ P)
              (fun _ _ ↦ by positivity) (mem_univ i)) (inv_nonneg.2 hS_pos.le))
    have hG := (ContinuousLinearMap.summingENorm_le_ofReal_iff (by positivity)).1
      (((D.comp T).summingENorm_le_summingENorm_of_exponent_le one_le_two).trans
        (summingENorm_one_to_innerProductSpace (D.comp T))) n x
    have hS_sq : (S ^ (1 / P)) ^ 2 ≤ ‖WithLp.toLp 2 (fun i ↦ (D.comp T) (x i))‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (S ^ (1 / P)) ^ 2 = S ^ (-((P - 2) / P)) * S by
          rw [← Real.rpow_natCast (S ^ _) 2, ← Real.rpow_mul hS_pos.le,
            ← Real.rpow_add_one hS_pos.ne']; congr 1; push_cast; field_simp [hP0.ne']; ring,
        mul_sum]
      exact sum_le_sum fun i _ ↦ hlow i
    have hcomp : ‖D.comp T‖ ≤ ‖T‖ :=
      (ContinuousLinearMap.opNorm_comp_le D T).trans
        (mul_le_of_le_one_left (norm_nonneg T) hD_norm)
    exact (((sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hS_sq).trans hG).trans (by gcongr)
  exact le_of_tendsto (tendsto_finsetSum_lp_rpow hp_top (fun i ↦ T (x i)))
    (Eventually.of_forall htrunc)

/-- **Bennett (1977), Proposition 5.2(i) (second part).** For `2 ≤ p < ∞` and arbitrary index
types `I, J`, every bounded operator `T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p`
is `(p, 2)`-summing. -/
theorem isQPSumming_self_two {𝕜 I J : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p) :
    TauCeti.IsQPSumming p 2 T :=
  TauCeti.isQPSumming_iff.2 ⟨16 * ‖T‖, by positivity,
    (ContinuousLinearMap.qpSummingENorm_le_ofReal_iff (by positivity)).1
      (qpSummingENorm_self_two_le hp2 hp_top T)⟩

/-! ### Section 2: Bennett's Proposition 5.2(iv) -/

/-- **Bennett (1977), Proposition 5.2(iv).** For `2 ≤ r < p < ∞`, `p ≤ q`, and arbitrary index
types `I, J`, every bounded linear operator `T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p`
is `(q, r)`-summing. -/
theorem isQPSumming_of_two_le_of_lt_of_le {𝕜 I J : Type*} [RCLike 𝕜]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hr2 : 2 ≤ r) (hrp : r < p) (hp_top : p ≠ ∞) (hpq : p ≤ q)
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] lp (fun _ : J ↦ 𝕜) p) :
    TauCeti.IsQPSumming q r T := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine TauCeti.IsQPSumming.mono_left hp0 hpq ?_
  obtain ⟨C, hC_nn, hMaurey⟩ :=
    ContinuousLinearMap.exists_summingENorm_piLp_top_le (𝕜 := 𝕜) hr2 hrp hp_top
  set P := p.toReal
  have hP0 : 0 < P := ENNReal.toReal_pos hp0 hp_top
  have hR0 : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' (ne_top_of_lt hrp)
  rw [TauCeti.isQPSumming_iff]; refine ⟨C * ‖T‖, mul_nonneg hC_nn (norm_nonneg T), fun n x ↦ ?_⟩
  let truncF : Finset I → lp (fun _ : I ↦ 𝕜) 1 → lp (fun _ : I ↦ 𝕜) 1 :=
    fun F y ↦ ∑ k ∈ F, lp.single 1 k (y k)
  have hFG (F : Finset I) (G : Finset J) :
      (∑ i : Fin n, ∑ j ∈ G, ‖T (truncF F (x i)) j‖ ^ P) ^ (1 / P) ≤
        C * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) r x := by
    let Vₗ : PiLp ∞ (fun _ : F ↦ 𝕜) →ₗ[𝕜] PiLp r (fun _ : Fin n ↦ 𝕜) :=
      { toFun := fun a ↦ WithLp.toLp r (fun i : Fin n ↦ ∑ k : F, a.ofLp k * x i k.1)
        map_add' := fun _ _ ↦ by ext i; simp [add_mul, sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext i; simp [mul_sum, mul_assoc] }
    have hV_bound (a : PiLp ∞ (fun _ : F ↦ 𝕜)) :
        ‖Vₗ a‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) r x * ‖a‖ := by
      let φₗ : lp (fun _ : I ↦ 𝕜) 1 →ₗ[𝕜] 𝕜 :=
        { toFun := fun y ↦ ∑ k : F, a.ofLp k * y k.1
          map_add' := fun _ _ ↦ by simp [mul_add, sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_sum, mul_left_comm] }
      have hφ_bdd (y : lp (fun _ : I ↦ 𝕜) 1) : ‖φₗ y‖ ≤ ‖a‖ * ‖y‖ :=
        calc ‖∑ k : F, a.ofLp k * y k.1‖
            ≤ ∑ k : F, ‖a‖ * ‖y k.1‖ := (norm_sum_le _ _).trans <| sum_le_sum fun k _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le a k) (norm_nonneg _)
          _ = ‖a‖ * ∑ k ∈ F, ‖y k‖ := by rw [← mul_sum, Finset.sum_coe_sort F fun k ↦ ‖y k‖]
          _ ≤ ‖a‖ * ‖y‖ := mul_le_mul_of_nonneg_left (by
              simpa [ENNReal.toReal_one, Real.rpow_one] using
                lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos y F) (norm_nonneg a)
      exact (TauCeti.norm_eval_le_weakLpNorm (𝕜 := 𝕜) r x (φₗ.mkContinuous ‖a‖ hφ_bdd)).trans
        (mul_le_mul_of_nonneg_left (φₗ.mkContinuous_norm_le (norm_nonneg a) hφ_bdd)
          (apply_nonneg _ _))
    let V := Vₗ.mkContinuous (TauCeti.weakLpNorm (𝕜 := 𝕜) r x) hV_bound
    have hV_norm : ‖V‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) r x :=
      Vₗ.mkContinuous_norm_le (apply_nonneg _ _) hV_bound
    let u : G → PiLp ∞ (fun _ : F ↦ 𝕜) :=
      fun j ↦ WithLp.toLp ∞ (fun k : F ↦ T (lp.single 1 k.1 1) j.1)
    have hVu (j : G) (i : Fin n) : (V (u j)).ofLp i = T (truncF F (x i)) j.1 := by
      have htrunc_eq : truncF F (x i) = ∑ k : F, x i k.1 • lp.single 1 k.1 (1 : 𝕜) := by
        dsimp only [truncF]; rw [← Finset.sum_coe_sort F fun k ↦ lp.single 1 k (x i k)]
        exact sum_congr rfl fun k _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
      let evalJ : lp (fun _ : J ↦ 𝕜) p →ₗ[𝕜] 𝕜 :=
        { toFun := fun z ↦ z j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have h1 : (V (u j)).ofLp i = ∑ k : F, T (lp.single 1 k.1 1) j.1 * x i k.1 := rfl
      have h2 : T (truncF F (x i)) j.1 =
          evalJ (T (∑ k : F, x i k.1 • lp.single 1 k.1 (1 : 𝕜))) := by rw [htrunc_eq]; rfl
      rw [h1, h2, map_sum, map_sum]
      exact sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have hu_weak : TauCeti.weakLpNorm (𝕜 := 𝕜) p u ≤ ‖T‖ := by
      rw [TauCeti.weakLpNorm_le_iff p u (norm_nonneg T)]; intro ψ
      let y : lp (fun _ : I ↦ 𝕜) 1 := ∑ k : F, ψ (PiLp.single ∞ k 1) • lp.single 1 k.1 (1 : 𝕜)
      have hy_norm : ‖y‖ ≤ ‖ψ‖ := by
        have hsum_norm : ‖y‖ = ∑ k : F, ‖ψ (PiLp.single ∞ k 1)‖ := by
          have hy_eq : y = ∑ k ∈ F, lp.single 1 k
              (if hk : k ∈ F then ψ (PiLp.single ∞ ⟨k, hk⟩ 1) else 0) := by
            dsimp only [y]; rw [← Finset.sum_coe_sort F fun k ↦ lp.single 1 k
              (if hk : k ∈ F then ψ (PiLp.single ∞ ⟨k, hk⟩ 1) else 0)]
            exact sum_congr rfl fun k _ ↦ by simp [k.2, ← lp.single_smul]
          have h1 := lp.norm_sum_single (E := fun _ : I ↦ 𝕜) (p := (1 : ℝ≥0∞)) one_pos
            (fun k ↦ if hk : k ∈ F then ψ (PiLp.single ∞ ⟨k, hk⟩ 1) else 0) F
          simp only [ENNReal.toReal_one, Real.rpow_one] at h1
          rw [hy_eq, h1, ← Finset.sum_coe_sort F]; exact sum_congr rfl fun k _ ↦ by simp [k.2]
        choose σ hσ_norm hσ_mul using fun k : F ↦
          RCLike.exists_norm_eq_mul_self (ψ (PiLp.single ∞ k 1))
        let f : PiLp ∞ (fun _ : F ↦ 𝕜) := WithLp.toLp ∞ σ
        have hf_norm : ‖f‖ ≤ 1 := by
          rw [PiLp.norm_eq_ciSup]; exact Real.iSup_le (fun k ↦ (hσ_norm k).le) zero_le_one
        rw [show ‖y‖ = RCLike.re (ψ f) by
          rw [hsum_norm, piLp_top_eq_sum_single f, map_sum, map_sum]
          exact sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, ← hσ_mul k, RCLike.ofReal_re]]
        exact (RCLike.re_le_norm _).trans
          ((ψ.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg ψ) hf_norm))
      have hψu (j : G) : ψ (u j) = (T y) j.1 := by
        let evalJ : lp (fun _ : J ↦ 𝕜) p →ₗ[𝕜] 𝕜 :=
          { toFun := fun z ↦ z j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have h2 : (T y) j.1 = evalJ (T y) := rfl
        rw [piLp_top_eq_sum_single (u j), h2, map_sum]; dsimp only [y]; rw [map_sum, map_sum]
        exact sum_congr rfl fun k _ ↦ by
          rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
      rw [PiLp.norm_eq_sum hP0]; change (∑ j : G, ‖ψ (u j)‖ ^ P) ^ (1 / P) ≤ ‖T‖ * ‖ψ‖
      rw [show ∑ j : G, ‖ψ (u j)‖ ^ P = ∑ j ∈ G, ‖T y j‖ ^ P by
        simp_rw [hψu]; exact Finset.sum_coe_sort G fun j ↦ ‖T y j‖ ^ P]
      exact ((Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
        (lp.sum_rpow_le_norm_rpow hP0 (T y) G) (by positivity)).trans_eq (by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hP0.ne', Real.rpow_one])).trans
        ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg T)))
    have hV_sum := hMaurey V
    have htoReal : (V.summingENorm p).toReal ≤ C * ‖V‖ := by
      simpa [ENNReal.toReal_ofReal (mul_nonneg hC_nn (norm_nonneg V))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hV_sum
    have hLHS : (∑ i : Fin n, ∑ j ∈ G, ‖T (truncF F (x i)) j‖ ^ P) ^ (1 / P) ≤
        ‖WithLp.toLp p (fun j : G ↦ V (u j))‖ := by
      rw [PiLp.norm_eq_sum hP0]
      refine Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) ?_
        (by positivity)
      rw [show ∑ i : Fin n, ∑ j ∈ G, ‖T (truncF F (x i)) j‖ ^ P =
          ∑ j : G, ∑ i : Fin n, ‖(V (u j)).ofLp i‖ ^ P by
        simp_rw [← Finset.sum_coe_sort G fun j ↦ ‖T (truncF F (x _)) j‖ ^ P]
        rw [sum_comm]; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by rw [hVu j i]]
      refine sum_le_sum fun j _ ↦ ?_
      have hpow := Real.rpow_le_rpow (norm_nonneg _)
        (piLp_norm_toLp_le_of_le hR0 (ENNReal.toReal_mono hp_top hrp.le)
          (fun i : Fin n ↦ (V (u j)).ofLp i)) hP0.le
      rwa [piLp_norm_rpow hP0] at hpow
    calc (∑ i : Fin n, ∑ j ∈ G, ‖T (truncF F (x i)) j‖ ^ P) ^ (1 / P)
        ≤ (V.summingENorm p).toReal * TauCeti.weakLpNorm (𝕜 := 𝕜) p u :=
          hLHS.trans (ContinuousLinearMap.norm_toLp_le_toReal_summingENorm_mul
            (hV_sum.trans_lt ENNReal.ofReal_lt_top).ne u)
      _ ≤ (C * TauCeti.weakLpNorm (𝕜 := 𝕜) r x) * ‖T‖ :=
          (mul_le_mul htoReal hu_weak (apply_nonneg _ _)
            (mul_nonneg hC_nn (norm_nonneg V))).trans (by gcongr)
      _ = C * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) r x := by ring
  have hF (F : Finset I) : ‖WithLp.toLp p (fun i : Fin n ↦ T (truncF F (x i)))‖ ≤
      C * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) r x :=
    le_of_tendsto (tendsto_finsetSum_lp_rpow hp_top (fun i ↦ T (truncF F (x i))))
      (Eventually.of_forall (hFG F))
  exact le_of_tendsto (((PiLp.continuous_toLp p _).norm.tendsto _).comp <| tendsto_pi_nhds.2 fun i ↦
    (T.continuous.tendsto (x i)).comp (lp.hasSum_single ENNReal.one_ne_top (x i)))
    (Eventually.of_forall hF)

end lp

end
