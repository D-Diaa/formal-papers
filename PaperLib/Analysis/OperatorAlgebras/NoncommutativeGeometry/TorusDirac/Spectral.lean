module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Commutator
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Logarithmic

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.GaugeAction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spectral Summability and Gauge-Translation Commutator Calculus for the Flat Torus Dirac Operator

Singular-value asymptotics and operator-ideal summability of `(I + D_θ²)⁻¹` for the flat spinor
Dirac operator `flatDirac` on the noncommutative two-torus, establishing `(2, ∞)`-logarithmic
(Dixmier–Macaev) and `2p`-Schatten summability for every `p > 1` together with sharpness outside
the trace class, followed by the quantitative gauge-translation Lipschitz estimate
`‖U_t T U_t^* - T‖ ≤ (|t₁| + |t₂|) ‖[D_θ, T ⊕ T]_ext‖` for `flatDirac`-Lipschitz operators and a
non-vacuity witness for `flatDirac.domain`.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.exists_singularValue_invOneAddSq_flatDirac_le`,
  `TauCeti.SmoothNoncommutativeTorus.invOneAddSq_flatDirac_mem_logarithmic`,
  `TauCeti.SmoothNoncommutativeTorus.invOneAddSq_flatDirac_mem_schatten`,
  `TauCeti.SmoothNoncommutativeTorus.invOneAddSq_flatDirac_notMem_traceClass`
* `TauCeti.SmoothNoncommutativeTorus.norm_conjStarAlgEquiv_sub_le_of_isOperatorLipschitz`
* `TauCeti.SmoothNoncommutativeTorus.exists_mem_and_notMem_flatDirac_domain`
-/

public section
noncomputable section

open Complex Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexStarModule lp FourierTransform

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### Part 1: Singular-value asymptotics and operator-ideal membership of `(I + D_θ²)⁻¹` -/

private lemma squareBox_card (r : ℕ) :
    (Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r).card = (2 * r + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc]
  have hr : ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 := by omega
  rw [hr, sq]

private lemma squareBox_compl_sq_ge {r : ℕ} {x : ℤ × ℤ}
    (hx : x ∉ Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r) :
    ((r : ℝ) + 1) ^ 2 ≤ (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hx
  have hcoord {m : ℤ} (hm : ¬(-(r : ℤ) ≤ m ∧ m ≤ r)) : ((r : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have habs : (r : ℤ) + 1 ≤ |m| := by
      rcases le_total 0 m with hm0 | hm0
      · rw [abs_of_nonneg hm0]; omega
      · rw [abs_of_nonpos hm0]; omega
    rw [← sq_abs (m : ℝ)]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast habs) 2
  rcases hx with h₁ | h₂
  · linarith [hcoord h₁, sq_nonneg (x.2 : ℝ)]
  · linarith [hcoord h₂, sq_nonneg (x.1 : ℝ)]

private lemma squareBox_sq_le {r : ℕ} {x : ℤ × ℤ}
    (hx : x ∈ Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r) :
    (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
  have h1 : |(x.1 : ℝ)| ≤ r := abs_le.mpr ⟨by exact_mod_cast hx.1.1, by exact_mod_cast hx.1.2⟩
  have h2 : |(x.2 : ℝ)| ≤ r := abs_le.mpr ⟨by exact_mod_cast hx.2.1, by exact_mod_cast hx.2.2⟩
  linarith [sq_abs (x.1 : ℝ) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2,
    sq_abs (x.2 : ℝ) ▸ pow_le_pow_left₀ (abs_nonneg _) h2 2]

/-- The `n`-th singular value (approximation number) of `(I + D_θ²)⁻¹` is `O((n + 1)⁻¹)`. -/
theorem exists_singularValue_invOneAddSq_flatDirac_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (flatDirac.invOneAddSq.singularValue n : ℝ) ≤ C / (n + 1) := by
  refine ⟨18, by norm_num, fun n ↦ ?_⟩
  classical
  let s : ℕ := Nat.sqrt (n / 2)
  have hs_le : 2 * s ^ 2 ≤ n := by
    have : s ^ 2 ≤ n / 2 := by rw [sq]; exact Nat.sqrt_le (n / 2)
    omega
  have hn_lt : n < 2 * (s + 1) ^ 2 := by
    have : n / 2 < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (n / 2)
    omega
  rcases eq_or_ne s 0 with hs0 | hs0
  · have hn_le_one : n ≤ 1 := by simp only [hs0] at hn_lt; omega
    have hnorm : (flatDirac.invOneAddSq.singularValue n : ℝ) ≤ 1 := by
      refine (show (flatDirac.invOneAddSq.singularValue n : ℝ) ≤ ‖flatDirac.invOneAddSq‖ by
        exact_mod_cast flatDirac.invOneAddSq.singularValue_le_nnnorm n).trans ?_
      rw [invOneAddSq_flatDirac, norm_spinorDiagCLM, lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one fun x ↦ by
        rw [norm_invOneAddLaplacianSeq_apply]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    exact hnorm.trans (by
      rw [le_div_iff₀ (by positivity)]; linarith [show (n : ℝ) ≤ 1 by exact_mod_cast hn_le_one])
  · let r : ℕ := (s - 1) / 2
    let B : Finset (ℤ × ℤ) := Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r
    let R₀ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) := lp.diagonalTruncation invOneAddLaplacianSeq B
    let R : SpinorHilbert →L[ℂ] SpinorHilbert := R₀.withLpProdMap 2 R₀
    have hcard_sum : B.card + B.card ≤ n := by
      have hpow : (2 * r + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [squareBox_card]; omega
    have hR_rank : R.rank ≤ n := by
      rw [ContinuousLinearMap.rank_withLpProdMap]
      calc Cardinal.lift.{0, 0} R₀.rank + Cardinal.lift.{0, 0} R₀.rank
          = R₀.rank + R₀.rank := by simp
        _ ≤ (B.card : Cardinal) + (B.card : Cardinal) :=
            add_le_add (lp.rank_diagonalTruncation_le invOneAddLaplacianSeq B)
              (lp.rank_diagonalTruncation_le invOneAddLaplacianSeq B)
        _ ≤ n := by exact_mod_cast hcard_sum
    have hrem : ‖lp.diagonalCLM (p := 2) invOneAddLaplacianSeq - R₀‖ ≤
        (1 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2)⁻¹ :=
      lp.norm_diagonalCLM_sub_diagonalTruncation_le invOneAddLaplacianSeq B (by positivity)
        fun x hx ↦ by
          rw [norm_invOneAddLaplacianSeq_apply]
          exact inv_anti₀ (by positivity) (by
            have := squareBox_compl_sq_ge hx; nlinarith [Real.pi_pos])
    have hsing : (flatDirac.invOneAddSq.singularValue n : ℝ) ≤
        (1 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2)⁻¹ := by
      refine (show (flatDirac.invOneAddSq.singularValue n : ℝ) ≤ ‖flatDirac.invOneAddSq - R‖ by
        exact_mod_cast flatDirac.invOneAddSq.singularValue_le_nnnorm_sub hR_rank).trans ?_
      rwa [invOneAddSq_flatDirac, spinorDiagCLM_def, ← ContinuousLinearMap.withLpProdMap_sub,
        ContinuousLinearMap.norm_withLpProdMap, max_self]
    refine hsing.trans ?_
    rw [inv_le_comm₀ (by positivity) (div_pos (by norm_num) (by positivity)),
      inv_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 18)]
    have hn_real : (n : ℝ) + 1 ≤ 2 * ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hn_lt
    have hs_real : (s : ℝ) + 1 ≤ 3 * ((r : ℝ) + 1) := by
      exact_mod_cast (show s + 1 ≤ 3 * (r + 1) by omega)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsq_le : ((s : ℝ) + 1) ^ 2 ≤ 9 * ((r : ℝ) + 1) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hs_real 2).trans_eq (by ring)
    nlinarith [sq_nonneg ((r : ℝ) + 1)]

/-- `(I + D_θ²)⁻¹` belongs to the logarithmic (Dixmier–Macaev) ideal `L^(1,∞)(SpinorHilbert)`,
establishing `(2, ∞)`-summability of the flat spinor Dirac operator. -/
theorem invOneAddSq_flatDirac_mem_logarithmic :
    flatDirac.invOneAddSq ∈
      ((OperatorIdealFamily.logarithmic ℂ).operatorGauge
        SpinorHilbert SpinorHilbert).finiteSubmodule := by
  obtain ⟨C, hC0, hC⟩ := exists_singularValue_invOneAddSq_flatDirac_le
  rw [OperatorIdealFamily.mem_finiteSubmodule_logarithmic_iff]
  have hharm : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) ≤ 2 * Real.log (1 + N) := by
    intro N; induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, div_one,
          Nat.cast_one]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub, neg_le] at h
        norm_num; linarith
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hlog := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < (1 + (k : ℝ)) / (1 + ((k + 1 : ℕ) : ℝ)))
        rw [Real.log_div (by positivity) (by positivity)] at hlog
        have hdiff : 1 - (1 + (k : ℝ)) / (1 + ((k + 1 : ℕ) : ℝ)) =
            1 / (1 + ((k + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
        have hle2 : 1 / ((k : ℝ) + 1) ≤ 2 * (1 / (1 + ((k + 1 : ℕ) : ℝ))) := by
          push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
  refine ⟨2 * C, fun N ↦ ?_⟩
  rw [ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum]
  calc ∑ j ∈ Finset.range N, (flatDirac.invOneAddSq.singularValue j : ℝ)
      ≤ ∑ j ∈ Finset.range N, C * (1 / ((j : ℝ) + 1)) :=
        Finset.sum_le_sum fun j _ ↦ by simpa [div_eq_mul_inv] using hC j
    _ = C * ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) := (Finset.mul_sum ..).symm
    _ ≤ C * (2 * Real.log (1 + N)) := mul_le_mul_of_nonneg_left (hharm N) hC0.le
    _ = 2 * C * Real.log (1 + N) := by ring

/-- For every `p > 1`, `(I + D_θ²)⁻¹` belongs to the Schatten `p` ideal on `SpinorHilbert`
(`2p`-Schatten summability of `flatDirac`). -/
theorem invOneAddSq_flatDirac_mem_schatten {p : ℝ} (hp1 : 1 ≤ p) (hp : 1 < p) :
    flatDirac.invOneAddSq ∈
      ((OperatorIdealFamily.schatten ℂ p hp1).operatorGauge
        SpinorHilbert SpinorHilbert).finiteSubmodule := by
  obtain ⟨C, hC0, hC⟩ := exists_singularValue_invOneAddSq_flatDirac_le
  rw [OperatorIdealFamily.mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
  have hp_sum : Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ p) :=
    ((_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)).congr
      fun n ↦ by push_cast; rfl
  refine (hp_sum.mul_left (C ^ p)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [NNReal.coe_rpow]
  calc (flatDirac.invOneAddSq.singularValue n : ℝ) ^ p
      ≤ (C / ((n : ℝ) + 1)) ^ p :=
        Real.rpow_le_rpow (NNReal.coe_nonneg _) (hC n) (zero_lt_one.trans hp).le
    _ = C ^ p * (1 / ((n : ℝ) + 1) ^ p) := by
        rw [Real.div_rpow hC0.le (by positivity), mul_one_div]

/-- **Sharpness witness**: `(I + D_θ²)⁻¹` is *not* trace class on `SpinorHilbert`. -/
theorem invOneAddSq_flatDirac_notMem_traceClass :
    flatDirac.invOneAddSq ∉
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        SpinorHilbert SpinorHilbert).finiteSubmodule := by
  classical
  rw [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, ← NNReal.summable_coe]
  intro hsum
  have hlower (r n : ℕ) (hn : n < (2 * r + 1) ^ 2) :
      (1 + 8 * Real.pi ^ 2 * (r : ℝ) ^ 2)⁻¹ ≤ (flatDirac.invOneAddSq.singularValue n : ℝ) := by
    let B : Finset (ℤ × ℤ) := Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r
    have hBcard : B.card = (2 * r + 1) ^ 2 := squareBox_card r
    let emb : Fin (n + 1) ↪ B :=
      (Fin.castLEOrderEmb (by rw [Fintype.card_coe]; omega : n + 1 ≤ Fintype.card B)
        ).toEmbedding.trans (Fintype.equivFin B).symm.toEmbedding
    let w : Fin (n + 1) → ℓ^2(ℤ × ℤ, ℂ) := fun j ↦ lp.single 2 (emb j : ℤ × ℤ) (1 : ℂ)
    let inlL : ℓ^2(ℤ × ℤ, ℂ) →ₗ[ℂ] SpinorHilbert :=
      ((WithLp.linearEquiv 2 ℂ (ℓ^2(ℤ × ℤ, ℂ) × ℓ^2(ℤ × ℤ, ℂ))).symm :
        (ℓ^2(ℤ × ℤ, ℂ) × ℓ^2(ℤ × ℤ, ℂ)) →ₗ[ℂ] SpinorHilbert) ∘ₗ
        LinearMap.inl ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)
    have hinl_inj : Function.Injective inlL := fun _ _ hu ↦ by
      simpa [inlL] using congrArg WithLp.fst hu
    have hv_li : LinearIndependent ℂ (inlL ∘ w) :=
      ((lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)).comp _
        (Subtype.val_injective.comp emb.injective)).map' inlL (LinearMap.ker_eq_bot.mpr hinl_inj)
    refine flatDirac.invOneAddSq.le_singularValue_of_linearIndependent hv_li fun ξ hξ ↦ ?_
    rw [Set.range_comp, ← Submodule.map_span] at hξ
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hξ
    have hu_supp : ∀ x : ℤ × ℤ, x ∉ B → u x = 0 := fun x hxB ↦
      lp.apply_eq_zero_of_mem_span_single (fun j : Fin (n + 1) ↦ (emb j : ℤ × ℤ)) hu
        (by rintro ⟨j, rfl⟩; exact hxB (emb j).2)
    change (1 + 8 * Real.pi ^ 2 * (r : ℝ) ^ 2)⁻¹ * ‖WithLp.toLp 2 (u, 0)‖ ≤
      ‖flatDirac.invOneAddSq (WithLp.toLp 2 (u, 0))‖
    rw [invOneAddSq_flatDirac, spinorDiagCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero,
      WithLp.norm_toLp_fst, WithLp.norm_toLp_fst]
    set c : ℝ := (1 + 8 * Real.pi ^ 2 * (r : ℝ) ^ 2)⁻¹
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    calc c * ‖u‖ = ‖(c : ℂ) • u‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
      _ ≤ ‖lp.diagonalCLM invOneAddLaplacianSeq u‖ := by
          refine lp.norm_mono two_ne_zero fun x ↦ ?_
          by_cases hxB : x ∈ B
          · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.diagonalCLM_apply, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hc0, norm_invOneAddLaplacianSeq_apply]
            refine mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) ?_) (norm_nonneg (u x))
            have := squareBox_sq_le hxB; nlinarith [Real.pi_pos]
          · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hu_supp x hxB, mul_zero, norm_zero]
            exact norm_nonneg _
  let f : ℕ → ℝ := fun n ↦ (flatDirac.invOneAddSq.singularValue n : ℝ)
  have hcond : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * f (2 ^ k) :=
    (summable_condensed_iff_of_nonneg (fun _ ↦ NNReal.coe_nonneg _)
      (fun _ _ _ hmn ↦ NNReal.coe_le_coe.mpr
        (flatDirac.invOneAddSq.antitone_singularValue hmn))).mpr hsum
  have hge_const : ∀ᶠ k : ℕ in atTop, (64 * Real.pi ^ 2)⁻¹ ≤ (2 : ℝ) ^ k * f (2 ^ k) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    let m : ℕ := k / 2; let r : ℕ := 2 ^ m
    have hr1 : 2 ≤ r := Nat.pow_le_pow_right (n := 2) (i := 1) (j := m) (by norm_num) (by omega)
    have h2k_lt : 2 ^ k < (2 * r + 1) ^ 2 :=
      calc 2 ^ k ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 * r ^ 2 := by dsimp [r]; rw [pow_succ, ← pow_mul, Nat.mul_comm m 2]; ring
        _ < (2 * r + 1) ^ 2 := by nlinarith
    have hr_sq : (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ k :=
      calc (r : ℝ) ^ 2 = ((2 : ℝ) ^ m) ^ 2 := by dsimp [r]; norm_cast
        _ = (2 : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden_le : 1 + 8 * Real.pi ^ 2 * (r : ℝ) ^ 2 ≤ 64 * Real.pi ^ 2 * (2 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith [Real.pi_gt_three]
    have hinv_ge : (64 * Real.pi ^ 2 * (2 : ℝ) ^ k)⁻¹ ≤ (1 + 8 * Real.pi ^ 2 * (r : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hden_le
    calc (64 * Real.pi ^ 2)⁻¹
        = (2 : ℝ) ^ k * (64 * Real.pi ^ 2 * (2 : ℝ) ^ k)⁻¹ := by
            have : (2 : ℝ) ^ k ≠ 0 := by positivity
            have : 64 * Real.pi ^ 2 ≠ 0 := by positivity
            field_simp
      _ ≤ (2 : ℝ) ^ k * f (2 ^ k) :=
          mul_le_mul_of_nonneg_left (hinv_ge.trans (hlower r (2 ^ k) h2k_lt)) (by positivity)
  linarith [ge_of_tendsto hcond.tendsto_atTop_zero hge_const,
    show (0 : ℝ) < (64 * Real.pi ^ 2)⁻¹ by positivity]

/-! ### Part 2: Gauge translation unitary group and commutator Lipschitz estimate -/

private lemma hasDerivAt_phase_neg (t : ℝ × ℝ) (x : ℤ × ℤ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (𝐞 (-(u * (t.1 * x.1 + t.2 * x.2))) : ℂ))
      ((-I * (2 * Real.pi * (t.1 * x.1 + t.2 * x.2))) *
        (𝐞 (-(s * (t.1 * x.1 + t.2 * x.2))) : ℂ)) s := by
  let ω : ℝ := 2 * Real.pi * (t.1 * x.1 + t.2 * x.2)
  rw [show (fun u : ℝ ↦ (𝐞 (-(u * (t.1 * x.1 + t.2 * x.2))) : ℂ)) =
      fun u : ℝ ↦ Complex.exp ((u : ℂ) * (-I * ω)) by
    ext u; rw [Real.fourierChar_apply]; congr 1; dsimp [ω]; push_cast; ring]
  have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (-I * ω)) (-I * ω) s := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt).mul_const (-I * (ω : ℂ))
  convert hd.cexp using 1; rw [Real.fourierChar_apply]
  rw [show ((2 * Real.pi * -(s * (t.1 * x.1 + t.2 * x.2)) : ℝ) : ℂ) * I =
      (s : ℂ) * (-I * ω) by dsimp [ω]; push_cast; ring]; dsimp [ω]; push_cast; ring

private lemma single_in_flatDirac_domain_fst (u : ℓ^2(ℤ × ℤ, ℂ)) {S : Finset (ℤ × ℤ)}
    (hu : ∀ x ∉ S, u x = 0) : WithLp.toLp 2 (u, (0 : ℓ^2(ℤ × ℤ, ℂ))) ∈ flatDirac.domain :=
  mem_flatDirac_domain_iff.mpr (summable_of_ne_finset_zero (s := S) fun x hx ↦ by simp [hu x hx])

private lemma single_in_flatDirac_domain_snd (u : ℓ^2(ℤ × ℤ, ℂ)) {S : Finset (ℤ × ℤ)}
    (hu : ∀ x ∉ S, u x = 0) : WithLp.toLp 2 ((0 : ℓ^2(ℤ × ℤ, ℂ)), u) ∈ flatDirac.domain :=
  mem_flatDirac_domain_iff.mpr (summable_of_ne_finset_zero (s := S) fun x hx ↦ by simp [hu x hx])

private lemma exists_finset_support_of_mem_span_single {u : ℓ^2(ℤ × ℤ, ℂ)}
    (hu : u ∈ Submodule.span ℂ (Set.range fun x : ℤ × ℤ ↦
      lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x 1)) : ∃ S : Finset (ℤ × ℤ), ∀ x ∉ S, u x = 0 := by
  refine Submodule.span_induction
    (fun _ ⟨x₀, hx₀⟩ ↦ hx₀ ▸ ⟨{x₀}, fun x hx ↦ lp.single_apply_ne 2 x₀ 1 (by simpa using hx)⟩)
    ⟨∅, by simp⟩ (fun v w _ _ ⟨Sv, hSv⟩ ⟨Sw, hSw⟩ ↦ by
      classical exact ⟨Sv ∪ Sw, fun x hx ↦ by
        rw [Finset.mem_union, not_or] at hx; simp [hSv x hx.1, hSw x hx.2]⟩)
    (fun c v _ ⟨Sv, hSv⟩ ↦ ⟨Sv, fun x hx ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hSv x hx, mul_zero]⟩) hu

private lemma eval_sum_smul_single (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℂ)
    (u : ℓ^2(ℤ × ℤ, ℂ)) (y : ℤ × ℤ) :
    (∑ x ∈ S, w x • lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x (u x)) y =
      if y ∈ S then w y * u y else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy, Finset.sum_eq_single y
      (fun x _ hxy ↦ by rw [Pi.single_eq_of_ne (Ne.symm hxy), mul_zero])
      (fun h ↦ False.elim (h hy)), Pi.single_eq_same]
  · rw [ite_eq_right hy, Finset.sum_eq_zero fun x hx ↦ by
      have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
      rw [Pi.single_eq_of_ne hne, mul_zero]]

private lemma inner_finitelySupported_conjStarAlgEquiv_sub_le (t : ℝ × ℝ)
    {T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)}
    (hT : flatDirac.IsOperatorLipschitz (spinorDiagCLM T))
    {ξ η : ℓ^2(ℤ × ℤ, ℂ)} {Sξ Sη : Finset (ℤ × ℤ)}
    (hSξ : ∀ x ∉ Sξ, ξ x = 0) (hSη : ∀ x ∉ Sη, η x = 0) :
    ‖⟪η, ((gaugeUnitary t).conjStarAlgEquiv T - T) ξ⟫_ℂ‖ ≤
      (|t.1| + |t.2|) * ‖flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain hT‖ *
        ‖η‖ * ‖ξ‖ := by
  set K := flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain hT
  set C : ℝ := (|t.1| + |t.2|) * ‖K‖
  let γ (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (s : ℝ) : ℓ^2(ℤ × ℤ, ℂ) :=
    ∑ x ∈ S, (𝐞 (-(s * (t.1 * x.1 + t.2 * x.2))) : ℂ) •
      lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x (u x)
  let γ' (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (s : ℝ) : ℓ^2(ℤ × ℤ, ℂ) :=
    ∑ x ∈ S, ((-I * (2 * Real.pi * (t.1 * x.1 + t.2 * x.2))) *
      (𝐞 (-(s * (t.1 * x.1 + t.2 * x.2))) : ℂ)) • lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x (u x)
  have hγ_eq (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (hu : ∀ x ∉ S, u x = 0) (s : ℝ) :
      γ u S s = (gaugeUnitary (s • t)).symm u := by
    ext y; dsimp only [γ]; rw [eval_sum_smul_single, gaugeUnitary_symm_apply]
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy]; congr 2
      have harg : -(s * (t.1 * (y.1 : ℝ) + t.2 * y.2)) =
          -((s • t).1 * y.1 + (s • t).2 * y.2) := by
        simp [Prod.smul_fst, Prod.smul_snd]; ring
      rw [harg]
    · rw [ite_eq_right hy, hu y hy, mul_zero]
  have hγ_deriv (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (s : ℝ) :
      HasDerivAt (γ u S) (γ' u S s) s := by
    let v (x : ℤ × ℤ) : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x (u x)
    have hsum := HasDerivAt.sum (u := S) fun x _ ↦
      HasDerivAt.smul_const (𝕜 := ℝ) (F := ℓ^2(ℤ × ℤ, ℂ)) (hasDerivAt_phase_neg t x s) (v x)
    rwa [show (∑ x ∈ S, fun r : ℝ ↦ (𝐞 (-(r * (t.1 * x.1 + t.2 * x.2))) : ℂ) • v x) = γ u S by
      ext r; simp [γ, v]] at hsum
  have hγ'_coord (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (s : ℝ) (y : ℤ × ℤ) :
      γ' u S s y = (-I * (2 * Real.pi * (t.1 * y.1 + t.2 * y.2))) * (γ u S s y) := by
    dsimp only [γ', γ]; rw [eval_sum_smul_single, eval_sum_smul_single]; split_ifs <;> ring
  have hγ_supp (u : ℓ^2(ℤ × ℤ, ℂ)) (S : Finset (ℤ × ℤ)) (hu : ∀ x ∉ S, u x = 0)
      (s : ℝ) : ∀ y ∉ S, γ u S s y = 0 := fun y hy ↦ by
    rw [hγ_eq u S hu s, gaugeUnitary_symm_apply, hu y hy, mul_zero]
  let c₁ : ℂ := ((t.1 : ℂ) + I * t.2) / 2
  let c₂ : ℂ := ((t.1 : ℂ) - I * t.2) / 2
  have hnorm_c : ‖c₁‖ + ‖c₂‖ ≤ |t.1| + |t.2| := by
    have hc1 : ‖c₁‖ ≤ (|t.1| + |t.2|) / 2 := by
      dsimp only [c₁]; rw [norm_div, Complex.norm_ofNat, div_le_div_iff_of_pos_right two_pos]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    have hc2 : ‖c₂‖ ≤ (|t.1| + |t.2|) / 2 := by
      dsimp only [c₂]; rw [norm_div, Complex.norm_ofNat, div_le_div_iff_of_pos_right two_pos]
      exact (norm_sub_le _ _).trans_eq (by simp [Complex.norm_real])
    linarith
  let f (s : ℝ) : ℂ := ⟪γ η Sη s, T (γ ξ Sξ s)⟫_ℂ
  let f' (s : ℝ) : ℂ :=
    I * (c₁ * ⟪WithLp.toLp 2 (γ η Sη s, 0), K (WithLp.toLp 2 (0, γ ξ Sξ s))⟫_ℂ +
         c₂ * ⟪WithLp.toLp 2 (0, γ η Sη s), K (WithLp.toLp 2 (γ ξ Sξ s, 0))⟫_ℂ)
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := by
    have hdT : HasDerivAt (fun u ↦ T (γ ξ Sξ u)) (T (γ' ξ Sξ s)) s :=
      ((T.restrictScalars ℝ).hasFDerivAt (x := γ ξ Sξ s)).comp_hasDerivAt s (hγ_deriv ξ Sξ s)
    have hd_inner : HasDerivAt f
        (⟪γ η Sη s, T (γ' ξ Sξ s)⟫_ℂ + ⟪γ' η Sη s, T (γ ξ Sξ s)⟫_ℂ) s := by
      simpa [f] using ((hγ_deriv η Sη s).hasFDerivAt.inner ℂ hdT.hasFDerivAt).hasDerivAt
    convert hd_inner using 1
    set ξs := γ ξ Sξ s; set ηs := γ η Sη s
    let vξ₁ : flatDirac.domain :=
      ⟨WithLp.toLp 2 (0, ξs), single_in_flatDirac_domain_snd ξs (hγ_supp ξ Sξ hSξ s)⟩
    let vξ₂ : flatDirac.domain :=
      ⟨WithLp.toLp 2 (ξs, 0), single_in_flatDirac_domain_fst ξs (hγ_supp ξ Sξ hSξ s)⟩
    let vη₁ : flatDirac.domain :=
      ⟨WithLp.toLp 2 (ηs, 0), single_in_flatDirac_domain_fst ηs (hγ_supp η Sη hSη s)⟩
    let vη₂ : flatDirac.domain :=
      ⟨WithLp.toLp 2 (0, ηs), single_in_flatDirac_domain_snd ηs (hγ_supp η Sη hSη s)⟩
    have hK1 : ⟪(vη₁ : SpinorHilbert), K (vξ₁ : SpinorHilbert)⟫_ℂ =
        ⟪(flatDirac vη₁).snd, T ξs⟫_ℂ - ⟪ηs, T (flatDirac vξ₁).fst⟫_ℂ := by
      rw [flatDirac.commutatorCLM_apply_coe isSelfAdjoint_flatDirac.dense_domain hT vξ₁,
        inner_sub_right,
        ← isSelfAdjoint_flatDirac.isFormalAdjoint vη₁ ⟨spinorDiagCLM T vξ₁, hT.map_mem_domain vξ₁⟩,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [vη₁, vξ₁]
    have hK2 : ⟪(vη₂ : SpinorHilbert), K (vξ₂ : SpinorHilbert)⟫_ℂ =
        ⟪(flatDirac vη₂).fst, T ξs⟫_ℂ - ⟪ηs, T (flatDirac vξ₂).snd⟫_ℂ := by
      rw [flatDirac.commutatorCLM_apply_coe isSelfAdjoint_flatDirac.dense_domain hT vξ₂,
        inner_sub_right,
        ← isSelfAdjoint_flatDirac.isFormalAdjoint vη₂ ⟨spinorDiagCLM T vξ₂, hT.map_mem_domain vξ₂⟩,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [vη₂, vξ₂]
    have hη'_eq : γ' η Sη s =
        (-I * star c₁) • (flatDirac vη₁).snd + (-I * star c₂) • (flatDirac vη₂).fst := by
      ext x
      rw [hγ'_coord η Sη s x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        flatDirac_apply_snd, flatDirac_apply_fst]
      dsimp only [vη₁, vη₂, WithLp.toLp_fst, WithLp.toLp_snd, c₁, c₂]
      simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_I, map_ofNat]
      calc (-I * (2 * (Real.pi : ℂ) * (t.1 * x.1 + t.2 * x.2))) * ηs x
          = -I * (2 * Real.pi) * (t.1 * x.1 - I ^ 2 * (t.2 * x.2)) * ηs x := by rw [I_sq]; ring
        _ = -I * ((t.1 + -I * t.2) / 2) * (2 * Real.pi * (x.1 + I * x.2) * ηs x) +
              -I * ((t.1 - -I * t.2) / 2) * (2 * Real.pi * (x.1 - I * x.2) * ηs x) := by ring
    have hξ'_eq : γ' ξ Sξ s =
        (-I * c₁) • (flatDirac vξ₁).fst + (-I * c₂) • (flatDirac vξ₂).snd := by
      ext x
      rw [hγ'_coord ξ Sξ s x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        flatDirac_apply_fst, flatDirac_apply_snd]
      dsimp only [vξ₁, vξ₂, WithLp.toLp_fst, WithLp.toLp_snd, c₁, c₂]
      calc (-I * (2 * (Real.pi : ℂ) * (t.1 * x.1 + t.2 * x.2))) * ξs x
          = -I * (2 * Real.pi) * (t.1 * x.1 - I ^ 2 * (t.2 * x.2)) * ξs x := by rw [I_sq]; ring
        _ = -I * ((t.1 + I * t.2) / 2) * (2 * Real.pi * (x.1 - I * x.2) * ξs x) +
              -I * ((t.1 - I * t.2) / 2) * (2 * Real.pi * (x.1 + I * x.2) * ξs x) := by ring
    dsimp only [f']
    change I * (c₁ * ⟪(vη₁ : SpinorHilbert), K (vξ₁ : SpinorHilbert)⟫_ℂ +
        c₂ * ⟪(vη₂ : SpinorHilbert), K (vξ₂ : SpinorHilbert)⟫_ℂ) =
      ⟪ηs, T (γ' ξ Sξ s)⟫_ℂ + ⟪γ' η Sη s, T ξs⟫_ℂ
    rw [hK1, hK2, hη'_eq, hξ'_eq, T.map_add, T.map_smul, T.map_smul,
      inner_add_left, inner_smul_left, inner_smul_left,
      inner_add_right, inner_smul_right, inner_smul_right]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, RCLike.conj_conj]; ring
  have hf'_bound (s : ℝ) : ‖f' s‖ ≤ C * ‖η‖ * ‖ξ‖ := by
    have hnorm_ξs : ‖γ ξ Sξ s‖ = ‖ξ‖ := by rw [hγ_eq ξ Sξ hSξ s, LinearIsometryEquiv.norm_map]
    have hnorm_ηs : ‖γ η Sη s‖ = ‖η‖ := by rw [hγ_eq η Sη hSη s, LinearIsometryEquiv.norm_map]
    set z₁ := ⟪WithLp.toLp 2 (γ η Sη s, 0), K (WithLp.toLp 2 (0, γ ξ Sξ s))⟫_ℂ
    set z₂ := ⟪WithLp.toLp 2 (0, γ η Sη s), K (WithLp.toLp 2 (γ ξ Sξ s, 0))⟫_ℂ
    have hb1 : ‖z₁‖ ≤ ‖K‖ * ‖η‖ * ‖ξ‖ :=
      (norm_inner_le_norm _ _).trans <| by
        rw [WithLp.norm_toLp_fst, hnorm_ηs]
        exact (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)).trans_eq
          (by rw [WithLp.norm_toLp_snd, hnorm_ξs]; ring)
    have hb2 : ‖z₂‖ ≤ ‖K‖ * ‖η‖ * ‖ξ‖ :=
      (norm_inner_le_norm _ _).trans <| by
        rw [WithLp.norm_toLp_snd, hnorm_ηs]
        exact (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)).trans_eq
          (by rw [WithLp.norm_toLp_fst, hnorm_ξs]; ring)
    dsimp only [f']; rw [norm_mul, norm_I, one_mul]
    calc ‖c₁ * z₁ + c₂ * z₂‖ ≤ ‖c₁ * z₁‖ + ‖c₂ * z₂‖ := norm_add_le _ _
      _ = ‖c₁‖ * ‖z₁‖ + ‖c₂‖ * ‖z₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖c₁‖ * (‖K‖ * ‖η‖ * ‖ξ‖) + ‖c₂‖ * (‖K‖ * ‖η‖ * ‖ξ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _))
      _ = (‖c₁‖ + ‖c₂‖) * (‖K‖ * ‖η‖ * ‖ξ‖) := by ring
      _ ≤ (|t.1| + |t.2|) * (‖K‖ * ‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right hnorm_c (by positivity)
      _ = C * ‖η‖ * ‖ξ‖ := by dsimp [C]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) 1)
    (fun s _ ↦ (hf_deriv s).hasDerivWithinAt) (fun s _ ↦ hf'_bound s) (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hf0 : f 0 = ⟪η, T ξ⟫_ℂ := by
    dsimp only [f]; rw [hγ_eq η Sη hSη 0, hγ_eq ξ Sξ hSξ 0, zero_smul, gaugeUnitary_zero]; rfl
  have hf1 : f 1 = ⟪η, (gaugeUnitary t).conjStarAlgEquiv T ξ⟫_ℂ := by
    dsimp only [f]
    rw [hγ_eq η Sη hSη 1, hγ_eq ξ Sξ hSξ 1, one_smul,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      ← LinearIsometryEquiv.inner_map_map (gaugeUnitary t), LinearIsometryEquiv.apply_symm_apply]
  rwa [hf1, hf0, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one, ← inner_sub_right] at hmvt

/-- **Gauge-translation commutator estimate** for any unitary `U` implementing Fourier phase
multiplication by `𝐞 (t₁ x₁ + t₂ x₂)` on `ℓ²(ℤ × ℤ, ℂ)`: if `spinorDiagCLM T` is
`flatDirac`-Lipschitz, then
`‖U.conjStarAlgEquiv T - T‖ ≤ (|t.1| + |t.2|) * ‖[D_θ, T ⊕ T]_ext‖`. -/
theorem norm_conjStarAlgEquiv_sub_le_of_isOperatorLipschitz (t : ℝ × ℝ)
    (U : ℓ^2(ℤ × ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (hU : ∀ (ξ : ℓ^2(ℤ × ℤ, ℂ)) (x : ℤ × ℤ), U ξ x = (𝐞 (t.1 * x.1 + t.2 * x.2) : ℂ) * ξ x)
    {T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)}
    (hT : flatDirac.IsOperatorLipschitz (spinorDiagCLM T)) :
    ‖U.conjStarAlgEquiv T - T‖ ≤
      (|t.1| + |t.2|) * ‖flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain hT‖ := by
  have hU_eq : U = gaugeUnitary t := by ext ξ x; rw [hU ξ x, gaugeUnitary_apply]
  subst hU_eq
  set K := flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain hT
  set C : ℝ := (|t.1| + |t.2|) * ‖K‖
  have hC0 : 0 ≤ C := by positivity
  set W : Submodule ℂ ℓ^2(ℤ × ℤ, ℂ) :=
    Submodule.span ℂ (Set.range fun x : ℤ × ℤ ↦ lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x 1)
  have hW_dense : Dense (W : Set ℓ^2(ℤ × ℤ, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr <| by
      let b : HilbertBasis (ℤ × ℤ) ℂ ℓ^2(ℤ × ℤ, ℂ) :=
        HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ^2(ℤ × ℤ, ℂ))
      have hb : (b : ℤ × ℤ → ℓ^2(ℤ × ℤ, ℂ)) =
          fun x : ℤ × ℤ ↦ lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 x 1 :=
        funext fun x ↦ (b.repr_symm_single x).symm
      simpa only [W, hb] using b.dense_span
  set Δ := (gaugeUnitary t).conjStarAlgEquiv T - T
  have hinner_W : ∀ ξ ∈ W, ∀ η ∈ W, ‖⟪η, Δ ξ⟫_ℂ‖ ≤ C * ‖η‖ * ‖ξ‖ := fun ξ hξ η hη ↦ by
    obtain ⟨Sξ, hSξ⟩ := exists_finset_support_of_mem_span_single hξ
    obtain ⟨Sη, hSη⟩ := exists_finset_support_of_mem_span_single hη
    exact inner_finitelySupported_conjStarAlgEquiv_sub_le t hT hSξ hSη
  have hstep1 : ∀ ξ ∈ W, ∀ η : ℓ^2(ℤ × ℤ, ℂ), ‖⟪η, Δ ξ⟫_ℂ‖ ≤ C * ‖η‖ * ‖ξ‖ := by
    intro ξ hξ
    have hcl : IsClosed {η : ℓ^2(ℤ × ℤ, ℂ) | ‖⟪η, Δ ξ⟫_ℂ‖ ≤ C * ‖η‖ * ‖ξ‖} :=
      isClosed_le (continuous_norm.comp (continuous_id.inner continuous_const))
        ((continuous_const.mul continuous_norm).mul continuous_const)
    exact isClosed_property hW_dense.denseRange_val hcl (fun ⟨η', hη'⟩ ↦ hinner_W ξ hξ η' hη')
  have hinner_all (η ξ : ℓ^2(ℤ × ℤ, ℂ)) : ‖⟪η, Δ ξ⟫_ℂ‖ ≤ C * ‖η‖ * ‖ξ‖ := by
    have hcl : IsClosed {z : ℓ^2(ℤ × ℤ, ℂ) | ‖⟪η, Δ z⟫_ℂ‖ ≤ C * ‖η‖ * ‖z‖} :=
      isClosed_le (continuous_norm.comp (continuous_const.inner Δ.continuous))
        (continuous_const.mul continuous_norm)
    exact isClosed_property hW_dense.denseRange_val hcl (fun ⟨ξ', hξ'⟩ ↦ hstep1 ξ' hξ' η) ξ
  refine Δ.opNorm_le_bound hC0 fun ξ ↦ ?_
  rcases eq_or_ne (Δ ξ) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖Δ ξ‖ := norm_pos_iff.mpr hne
    have hsq := hinner_all (Δ ξ) ξ
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at hsq
    exact le_of_mul_le_mul_left (by linarith) hpos

/-- **Non-vacuity witness**: there exists a nonzero spinor in `flatDirac.domain` and a spinor in
`SpinorHilbert` outside `flatDirac.domain`. -/
theorem exists_mem_and_notMem_flatDirac_domain :
    (∃ ξ : SpinorHilbert, ξ ∈ flatDirac.domain ∧ ξ ≠ 0) ∧
      ∃ η : SpinorHilbert, η ∉ flatDirac.domain := by
  refine ⟨⟨WithLp.toLp 2 (lp.single 2 (0 : ℤ × ℤ) (1 : ℂ), 0),
    single_in_flatDirac_domain_fst _ (S := {0})
      (fun x hx ↦ lp.single_apply_ne 2 0 1 (Finset.mem_singleton.not.mp hx)),
    fun h0 ↦ (one_ne_zero (α := ℂ)) <| by
      simpa using congrArg (fun ξ : SpinorHilbert ↦ ξ.fst (0 : ℤ × ℤ)) h0⟩, ?_⟩
  let S : Set (ℤ × ℤ) := {x : ℤ × ℤ | x.2 = 0 ∧ 1 ≤ x.1}
  let g : ℤ × ℤ → ℂ := fun x ↦ if x.2 = 0 ∧ 1 ≤ x.1 then (((x.1 : ℝ)⁻¹ : ℝ) : ℂ) else 0
  have hg : Memℓp g 2 := by
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h1 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    let emb : S → ℕ := fun x ↦ x.1.1.natAbs
    have hemb : Function.Injective emb := by
      rintro ⟨⟨a₁, b₁⟩, hb₁, ha₁⟩ ⟨⟨a₂, b₂⟩, hb₂, ha₂⟩ h
      dsimp [emb] at h hb₁ ha₁ hb₂ ha₂
      have : a₁ = a₂ := by omega
      subst this hb₁ hb₂; rfl
    have hsub : Summable ((fun x : ℤ × ℤ ↦ ‖g x‖ ^ 2) ∘ Subtype.val : S → ℝ) := by
      refine (h1.comp_injective hemb).congr fun ⟨⟨m, k⟩, hk, hm⟩ ↦ ?_
      dsimp at hk hm
      have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hcast : ((m.natAbs : ℕ) : ℝ) = (m : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
      simp only [Function.comp_apply, g, hk, hm, and_self, ite_true, emb, hcast,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_pow, one_div]
    rw [summable_subtype_iff_indicator] at hsub
    refine hsub.congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx]
    · have hx' : ¬(x.2 = 0 ∧ 1 ≤ x.1) := hx
      simp [S, g, hx']
  refine ⟨WithLp.toLp 2 (⟨g, hg⟩, 0), fun hdom ↦ ?_⟩
  rw [mem_flatDirac_domain_iff] at hdom
  have hinj : Function.Injective (fun n : ℕ ↦ (((n : ℤ) + 1), (0 : ℤ))) := fun n m h ↦ by
    have := Prod.mk.inj h; omega
  have hcomp := hdom.comp_injective hinj
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine hcomp.of_nonneg_of_le (fun _ ↦ zero_le_one) fun n ↦ ?_
    dsimp [Function.comp_def, g]
    have hn1 : 1 ≤ ((n : ℤ) + 1) := by omega
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      true_and, hn1, ite_true, Int.cast_zero]
    set r : ℝ := (((n : ℤ) + 1 : ℤ) : ℝ)
    have hpos : 0 < r := by dsimp [r]; push_cast; positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne')]
  exact (one_ne_zero (α := ℝ))
    (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds).symm

end TauCeti.SmoothNoncommutativeTorus
end
