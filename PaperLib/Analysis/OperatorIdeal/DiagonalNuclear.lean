module

public import PaperLib.Analysis.OperatorIdeal.DiagonalOperator
public import TauCeti.Analysis.Normed.Operator.Nuclear

import PaperLib.Analysis.LocallyConvex.Nuclear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Nuclear Diagonal Operators Between Sequence Spaces (Tong's Theorem)

Tong's 1969 exact characterization of nuclear diagonal operators `lp.diagonalMapCLM p q d hd :
ℓ^p(ι, 𝕜) →L[𝕜] ℓ^q(ι, 𝕜)` and their projective nuclear gauge across both exponent regimes
(`1 ≤ q ≤ p < ∞` and `1 ≤ p < q < ∞`), together with concrete harmonic-weight separation
witnesses on `ℓ^p(ℕ, ℝ)`.

## Main declarations

- **Tong's Theorem (`1 ≤ q ≤ p < ∞`)**:
  `lp.nuclearGauge_diagonalMapCLM_le_tsum_enorm_of_le`,
  `lp.tsum_enorm_le_nuclearGauge_diagonalMapCLM_of_le`,
  `lp.nuclearGauge_diagonalMapCLM_eq_tsum_enorm_of_le`,
  `lp.mem_nuclearOperators_diagonalMapCLM_iff_of_le`,
  `lp.nuclearGauge_diagonalMapCLM_eq_of_le`, `lp.mem_nuclearOperators_diagonalMapCLM_iff`,
  `lp.nuclearGauge_diagonalMapCLM_eq`.
- **Tong's Theorem (`1 ≤ p < q < ∞`)**:
  `lp.summable_rpow_of_diagonalMapCLM_mem_nuclearOperators`,
  `lp.tsum_enorm_rpow_le_nuclearGauge_diagonalMapCLM_of_lt`,
  `lp.le_nuclearGauge_diagonalMapCLM_of_lt`, `lp.nuclearGauge_diagonalMapCLM_le_of_lt`,
  `lp.mem_nuclearOperators_diagonalMapCLM_iff_of_lt`.
- **Concrete Separation and Non-Vacuity Witnesses**:
  `lp.harmonicDiagonal_one_two_mem_nuclearOperators`,
  `lp.harmonicDiagonal_two_q_mem_nuclearOperators`,
  `lp.harmonicDiagonal_two_four_mem_nuclearOperators`,
  `lp.harmonicDiagonal_two_two_compact_not_mem_nuclearOperators`,
  `lp.id_two_not_mem_nuclearOperators`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology lp

namespace lp

open PaperLib.lp

private lemma norm_holder_mul_le {ι 𝕜 : Type*} [RCLike 𝕜] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [p.HolderTriple q r]
    (a : lp (fun _ : ι ↦ 𝕜) p) (b : lp (fun _ : ι ↦ 𝕜) q) :
    ‖lp.holder r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hmul : ∀ _ : ι, ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  have hB : ‖lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul‖ ≤
      ((1 : NNReal) : ℝ) :=
    lp.norm_holderL_le r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul
  have hop := (lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    hmul).le_opNorm₂ a b
  have heq : lp.holder r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) a b =
      lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul a b := rfl
  rw [heq]
  have hB1 :
      ‖lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul‖ ≤ 1 := by
    simpa using hB
  exact hop.trans (by
    calc
      ‖lp.holderL (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) hmul‖ *
          ‖a‖ * ‖b‖
          ≤ 1 * ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hB1 (norm_nonneg a)) (norm_nonneg b)
      _ = ‖a‖ * ‖b‖ := by rw [one_mul])

/-! ### Section 2: Tong's Theorem for `1 ≤ q ≤ p < ∞` -/

section TongLe

variable {ι 𝕜 : Type*} [RCLike 𝕜]

private lemma norm_evalCLM_lp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) :
    ‖lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i‖ ≤ 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using lp.norm_apply_le_norm hp0 x i

/-- Quantitative upper bound in Tong's theorem for `1 ≤ q ≤ p < ∞` (in `ℝ≥0∞`):
`ν(D_d) ≤ ∑' i, ‖d i‖ₑ`. -/
theorem nuclearGauge_diagonalMapCLM_le_tsum_enorm_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) ≤ ∑' i, ‖d i‖ₑ := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  let f : ι → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
    fun i ↦ d i • lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i
  let y : ι → lp (fun _ : ι ↦ 𝕜) q := fun i ↦ lp.single q i (1 : 𝕜)
  have hsum : ∀ x : lp (fun _ : ι ↦ 𝕜) p,
      HasSum (fun i ↦ f i x • y i) (diagonalMapCLM p q d hd x) := fun x ↦
    (lp.hasSum_single hq_top (diagonalMapCLM p q d hd x)).congr_fun fun i ↦ by
      simp [f, y, ← lp.single_smul, smul_eq_mul]
  refine (TauCeti.nuclearGauge_le_tsum_of_hasSum hsum).trans
    (tsum_le_tsum (Pi.le_def.2 fun i ↦ ?_))
  have hf_le : ‖f i‖ ≤ ‖d i‖ := by
    simpa [f, norm_smul] using
      mul_le_mul_of_nonneg_left (norm_evalCLM_lp_le p i) (norm_nonneg (d i))
  have hy_eq : ‖y i‖ = 1 := by simp [y, lp.norm_single hq0]
  calc
    ‖f i‖ₑ * ‖y i‖ₑ ≤ ‖d i‖ₑ * 1 := by
      gcongr
      · exact eNorm_le_iff_norm_le.2 hf_le
      · rw [eNorm_eq_nnNorm]
        exact_mod_cast hy_eq.le
    _ = ‖d i‖ₑ := mul_one _

/-- Quantitative lower bound in Tong's theorem for `1 ≤ q ≤ p < ∞` (in `ℝ≥0∞`):
`∑' i, ‖d i‖ₑ ≤ ν(D_d)`. -/
theorem tsum_enorm_le_nuclearGauge_diagonalMapCLM_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q ≤ p) (hp_top : p ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    ∑' i, ‖d i‖ₑ ≤
      TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) := by
  classical
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨f, y, hT, hfy, hcost⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt hc
  let p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hp'conj : p'.HolderConjugate p :=
    ⟨by simp [p', tsub_add_cancel_of_le (ENNReal.inv_le_one.2 Fact.out)]⟩
  have hq'conj : q'.HolderConjugate q :=
    ⟨by simp [q', tsub_add_cancel_of_le (ENNReal.inv_le_one.2 Fact.out)]⟩
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  have hp'q' : p' ≤ q' := by
    rw [← ENNReal.inv_le_inv]; simp only [p', q', inv_inv]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hqp) 1
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne'
  have hfin_bound : ∀ F : Finset ι, ∑ i ∈ F, ‖d i‖ ≤ ∑' n, ‖f n‖ * ‖y n‖ := by
    intro F
    have hcoord : ∀ i, ‖d i‖ ≤ ∑' n, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖ := by
      intro i
      have hhas : HasSum (fun n ↦ f n (lp.single p i (1 : 𝕜)) * y n i) (d i) := by
        simpa [smul_eq_mul] using
          (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) q i).hasSum (hasSum_apply hT (lp.single p i (1 : 𝕜)))
      have hsum_norm : Summable (fun n ↦ ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖) :=
        hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ mul_le_mul
          ((f n).norm_apply_lp_single_le i)
          (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' (y n) i)
          (norm_nonneg _) (norm_nonneg _)
      calc
        ‖d i‖ = ‖∑' n, f n (lp.single p i (1 : 𝕜)) * y n i‖ := by rw [hhas.tsum_eq]
        _ ≤ ∑' n, ‖f n (lp.single p i (1 : 𝕜)) * y n i‖ := norm_tsum_le_tsum_norm
              (hsum_norm.congr fun n ↦ (norm_mul _ _).symm)
        _ = ∑' n, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖ := tsum_congr fun n ↦ norm_mul _ _
    have hswap : (∑ i ∈ F, ∑' n, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖) =
        ∑' n, ∑ i ∈ F, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖ :=
      (Summable.tsum_finsetSum fun i _ ↦ hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_mul ((f n).norm_apply_lp_single_le i)
          (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' (y n) i)
          (norm_nonneg _) (norm_nonneg _)).symm
    have hterm : ∀ n, ∑ i ∈ F, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖ ≤ ‖f n‖ * ‖y n‖ := by
      intro n
      let an : lp (fun _ : ι ↦ 𝕜) p' := (lp.dualEquiv 𝕜 ι p' p hp_top).symm (f n)
      let bn : lp (fun _ : ι ↦ 𝕜) q' := ⟨an, (lp.memℓp an).of_exponent_ge hp'q'⟩
      have hbn_le : ‖bn‖ ≤ ‖f n‖ :=
        (lp.norm_le_norm_of_exponent_le hp'0 hp'q' fun _ ↦ rfl).trans_eq
          ((lp.dualEquiv 𝕜 ι p' p hp_top).symm.norm_map (f n))
      let wn : lp (fun _ : ι ↦ 𝕜) 1 :=
        lp.holder 1 (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
          (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) bn (y n)
      calc
        ∑ i ∈ F, ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖
            = ∑ i ∈ F, ‖wn i‖ := Finset.sum_congr rfl fun i _ ↦ by
                change ‖f n (lp.single p i (1 : 𝕜))‖ * ‖y n i‖ =
                  ‖((lp.dualEquiv 𝕜 ι p' p hp_top).symm (f n) i) * (y n i)‖
                rw [norm_mul, lp.dualEquiv_symm_apply]
        _ ≤ ‖wn‖ := by
              simpa [ENNReal.toReal_one, Real.rpow_one] using
                lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos wn F
        _ ≤ ‖bn‖ * ‖y n‖ := norm_holder_mul_le bn (y n)
        _ ≤ ‖f n‖ * ‖y n‖ := mul_le_mul_of_nonneg_right hbn_le (norm_nonneg _)
    exact ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq hswap).trans
      (Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          hterm hfy) hfy)
  have hd_sum : Summable (fun i ↦ ‖d i‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bound
  calc
    ∑' i, ‖d i‖ₑ = ENNReal.ofReal (∑' i, ‖d i‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hd_sum]
      exact tsum_congr fun i ↦ (ofReal_norm (d i)).symm
    _ ≤ ENNReal.ofReal (∑' n, ‖f n‖ * ‖y n‖) :=
          ENNReal.ofReal_le_ofReal (hd_sum.tsum_le_of_sum_le hfin_bound)
    _ = ∑' n, ‖f n‖ₑ * ‖y n‖ₑ := (TauCeti.tsum_enorm_mul_enorm_eq_ofReal hfy).symm
    _ < c := hcost

/-- **Tong's Theorem (1969), gauge identity for `1 ≤ q ≤ p < ∞` (in `ℝ≥0∞`)**:
`TauCeti.nuclearGauge 𝕜 _ _ (diagonalMapCLM p q d hd) = ∑' i, ‖d i‖ₑ`. -/
theorem nuclearGauge_diagonalMapCLM_eq_tsum_enorm_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q ≤ p) (hp_top : p ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) = ∑' i, ‖d i‖ₑ :=
  le_antisymm
    (nuclearGauge_diagonalMapCLM_le_tsum_enorm_of_le p q (ne_top_of_le_ne_top hp_top hqp) d hd)
    (tsum_enorm_le_nuclearGauge_diagonalMapCLM_of_le p q hqp hp_top d hd)

/-- **Tong's Theorem (1969), nuclearity characterization for `1 ≤ q ≤ p < ∞`**:
`diagonalMapCLM p q d hd ∈ TauCeti.nuclearOperators 𝕜 _ _ ↔ Summable (fun i ↦ ‖d i‖)`. -/
theorem mem_nuclearOperators_diagonalMapCLM_iff_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q ≤ p) (hp_top : p ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    diagonalMapCLM p q d hd ∈
        TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q) ↔
      Summable (fun i ↦ ‖d i‖) := by
  rw [← TauCeti.nuclearGauge_lt_top_iff,
    nuclearGauge_diagonalMapCLM_eq_tsum_enorm_of_le p q hqp hp_top d hd, lt_top_iff_ne_top]
  exact tsum_eNorm_ne_top_iff_summable_norm

/-- **Tong's Theorem (1969), exact nuclear gauge for `1 ≤ q ≤ p < ∞`**:
when `Summable (fun i ↦ ‖d i‖)`,
`TauCeti.nuclearGauge 𝕜 _ _ (diagonalMapCLM p q d hd) = ENNReal.ofReal (∑' i, ‖d i‖)`. -/
theorem nuclearGauge_diagonalMapCLM_eq_of_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (hp_top : p ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (hd_sum : Summable (fun i ↦ ‖d i‖)) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) = ENNReal.ofReal (∑' i, ‖d i‖) := by
  rw [nuclearGauge_diagonalMapCLM_eq_tsum_enorm_of_le p q hqp hp_top d hd,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hd_sum]
  exact tsum_congr fun i ↦ (ofReal_norm (d i)).symm

/-- Specialization of Tong's nuclearity criterion to `TauCeti`'s same-exponent `lp.diagonalCLM`
for `1 ≤ p < ∞`. -/
theorem mem_nuclearOperators_diagonalCLM_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (d : ℓ^∞(ι, 𝕜)) :
    lp.diagonalCLM (p := p) d ∈ TauCeti.nuclearOperators 𝕜 ℓ^p(ι, 𝕜) ℓ^p(ι, 𝕜) ↔
      Summable (fun i ↦ ‖d i‖) := by
  have hd : ∀ x : ℓ^p(ι, 𝕜), Memℓp (fun i ↦ d i * x i) p := fun x ↦
    (lp.memℓp d).bilin_of_top_left (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) (lp.memℓp x)
  rw [← diagonalMapCLM_eq_diagonalCLM p d hd]
  exact mem_nuclearOperators_diagonalMapCLM_iff_of_le p p le_rfl hp_top d hd

/-- Specialization of Tong's exact nuclear gauge identity to `TauCeti`'s same-exponent
`lp.diagonalCLM` for `1 ≤ p < ∞`. -/
theorem nuclearGauge_diagonalCLM_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (d : ℓ^∞(ι, 𝕜)) (hd_sum : Summable (fun i ↦ ‖d i‖)) :
    TauCeti.nuclearGauge 𝕜 ℓ^p(ι, 𝕜) ℓ^p(ι, 𝕜) (lp.diagonalCLM (p := p) d) =
      ENNReal.ofReal (∑' i, ‖d i‖) := by
  have hd : ∀ x : ℓ^p(ι, 𝕜), Memℓp (fun i ↦ d i * x i) p := fun x ↦
    (lp.memℓp d).bilin_of_top_left (fun _ ↦ ContinuousLinearMap.mul 𝕜 𝕜)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) (lp.memℓp x)
  rw [← diagonalMapCLM_eq_diagonalCLM p d hd]
  exact nuclearGauge_diagonalMapCLM_eq_of_le p p le_rfl hp_top d hd hd_sum

end TongLe

/-! ### Section 3: Tong's Theorem for `1 ≤ p < q < ∞` -/

section TongLt

variable {ι 𝕜 : Type*} [RCLike 𝕜]

private lemma tongExp_one_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) (hq_top : q ≠ ∞) :
    1 < 1 / (1 - 1 / p.toReal + 1 / q.toReal) := by
  have hp_top : p ≠ ∞ := ne_top_of_lt hpq
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
  have hq_pos : 0 < q.toReal := by linarith
  have h1 : 1 / q.toReal < 1 / p.toReal := one_div_lt_one_div_of_lt (by linarith) hpq_real
  have h2 : 1 / p.toReal ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ hp1
  exact one_lt_one_div (by linarith [one_div_pos.2 hq_pos]) (by linarith)

private lemma rpow_inv_pow_two_rpow {r' : ℝ} (hr' : r' ≠ 0) (k : ℕ) :
    ((1 / 2 ^ r') ^ k) ^ (1 / r') = (1 / 2 : ℝ) ^ k := by
  have h1 : (1 / 2 ^ r' : ℝ) = (1 / 2 : ℝ) ^ r' := by
    rw [one_div, one_div, Real.inv_rpow (by norm_num)]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1; field_simp [hr']

private theorem summable_and_le_nuclearGauge_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (hD : diagonalMapCLM p q d hd ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)) :
    Summable (fun i ↦ ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ∧
      ENNReal.ofReal
          ((∑' i, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
            (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) ≤
        TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
          (diagonalMapCLM p q d hd) := by
  classical
  have hp_top : p ≠ ∞ := ne_top_of_lt hpq
  set r' : ℝ := 1 / (1 - 1 / p.toReal + 1 / q.toReal)
  have hr'1 : 1 < r' := tongExp_one_lt hpq hq_top
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  let R' : ℝ≥0∞ := ENNReal.ofReal r'
  have : Fact (1 ≤ R') := ⟨ENNReal.one_le_ofReal.2 hr'1.le⟩
  have hR'_toReal : R'.toReal = r' := ENNReal.toReal_ofReal hr'0.le
  let p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hp'conj : p'.HolderConjugate p :=
    ⟨by simp [p', tsub_add_cancel_of_le (ENNReal.inv_le_one.2 Fact.out)]⟩
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  have hp'qR' : p'.HolderTriple q R' := by
    refine ⟨?_⟩
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hq0 : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
    have hinv_p : p⁻¹ = ENNReal.ofReal (1 / p.toReal) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hp_top]
    have hinv_q : q⁻¹ = ENNReal.ofReal (1 / q.toReal) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_toReal hq_top]
    have hinv_R' : R'⁻¹ = ENNReal.ofReal (1 / r') := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hr'0]
    have hp_inv_le : 1 / p.toReal ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ hp1
    simp only [p', inv_inv]
    rw [hinv_p, hinv_q, hinv_R', ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (one_div_nonneg.2 (by linarith)),
      ← ENNReal.ofReal_add (sub_nonneg.2 hp_inv_le) (one_div_nonneg.2 hq0.le)]
    congr 1; simp [r']
  have hfin_of_lt : ∀ c : ℝ≥0∞,
      TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
          (diagonalMapCLM p q d hd) < c →
      ∀ F : Finset ι, (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') ≤ c.toReal ∨ c = ∞ := by
    intro c hc F
    rcases eq_or_ne c ∞ with rfl | hc_top
    · exact Or.inr rfl
    refine Or.inl ?_
    obtain ⟨f, y, hT, hfy, hcost⟩ := TauCeti.exists_hasSum_smulRight_of_nuclearGauge_lt hc
    let u : ℕ → PiLp R' (fun _ : F ↦ 𝕜) := fun n ↦
      WithLp.toLp R' fun i : F ↦ ((lp.dualEquiv 𝕜 ι p' p hp_top).symm (f n) i.1) * (y n i.1)
    have hu_norm : ∀ n, ‖u n‖ ≤ ‖f n‖ * ‖y n‖ := by
      intro n
      let an : lp (fun _ : ι ↦ 𝕜) p' := (lp.dualEquiv 𝕜 ι p' p hp_top).symm (f n)
      let wn : lp (fun _ : ι ↦ 𝕜) R' :=
        lp.holder R' (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (K := 1)
          (fun _ ↦ ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜) an (y n)
      have hu_wn : ‖u n‖ ≤ ‖wn‖ := by
        rw [PiLp.norm_eq_sum (by rw [hR'_toReal]; exact hr'0), hR'_toReal]
        have hcongr : ∑ i : F, ‖u n i‖ ^ r' = ∑ i ∈ F, ‖wn i‖ ^ r' := by
          rw [← Finset.sum_coe_sort F fun i ↦ ‖wn i‖ ^ r']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [u, wn, an, lp.dualEquiv_symm_apply]
        have hsum_le : ∑ i : F, ‖u n i‖ ^ r' ≤ ‖wn‖ ^ r' := by
          rw [hcongr]
          simpa [hR'_toReal] using
            lp.sum_rpow_le_norm_rpow (p := R') (by rw [hR'_toReal]; exact hr'0) wn F
        exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
          (one_div_nonneg.2 hr'0.le)).trans_eq (by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr'0.ne', Real.rpow_one])
      exact hu_wn.trans ((norm_holder_mul_le an (y n)).trans_eq (by
        rw [(lp.dualEquiv 𝕜 ι p' p hp_top).symm.norm_map]))
    have hu_sum : Summable u := Summable.of_norm_bounded hfy hu_norm
    have hu_tsum : (∑' n, u n) = WithLp.toLp R' (fun i : F ↦ d i.1) := by
      ext i
      have hcoord1 : HasSum (fun n ↦ (u n) i) ((∑' n, u n) i) :=
        (((PiLp.continuous_apply R' (fun _ : F ↦ 𝕜) i).tendsto _).comp hu_sum.hasSum).congr
          fun s ↦ by simp
      have hcoord2 : HasSum (fun n ↦ (u n) i) (d i.1) := by
        simpa [u, lp.dualEquiv_symm_apply, smul_eq_mul] using
          (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) q i.1).hasSum
            (hasSum_apply hT (lp.single p i.1 (1 : 𝕜)))
      exact hcoord1.unique hcoord2
    have hnorm_tsum : (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') ≤ ∑' n, ‖f n‖ * ‖y n‖ := by
      have h1 : (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') = ‖WithLp.toLp R' (fun i : F ↦ d i.1)‖ := by
        rw [PiLp.norm_eq_sum (by rw [hR'_toReal]; exact hr'0), hR'_toReal,
          Finset.sum_coe_sort F fun i ↦ ‖d i‖ ^ r']
      rw [h1, ← hu_tsum]
      exact (norm_tsum_le_tsum_norm hu_sum.norm).trans
        (Summable.tsum_le_tsum hu_norm hu_sum.norm hfy)
    have hcost_real : ∑' n, ‖f n‖ * ‖y n‖ ≤ c.toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ← TauCeti.tsum_enorm_mul_enorm_eq_ofReal hfy, ENNReal.ofReal_toReal hc_top]
      exact hcost.le
    exact hnorm_tsum.trans hcost_real
  have hd_sum : Summable (fun i ↦ ‖d i‖ ^ r') := by
    obtain ⟨c, hc, _⟩ :=
      ENNReal.lt_iff_exists_nnreal_btwn.1 (TauCeti.nuclearGauge_lt_top_iff.2 hD)
    refine summable_of_sum_le (c := (c : ℝ) ^ r') (fun _ ↦ by positivity) fun F ↦ ?_
    have hle : (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') ≤ c := by
      simpa using (hfin_of_lt (c : ℝ≥0∞) hc F).resolve_right ENNReal.coe_ne_top
    have hpow_nonneg : 0 ≤ (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
    exact (Real.rpow_le_rpow hpow_nonneg hle hr'0.le).trans_eq' (by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr'0.ne', Real.rpow_one])
  refine ⟨hd_sum, le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_⟩
  rcases eq_or_ne c ∞ with rfl | hc_top
  · exact le_top
  have htsum_le : (∑' i, ‖d i‖ ^ r') ^ (1 / r') ≤ c.toReal := by
    have hsub : ∑' i, ‖d i‖ ^ r' ≤ c.toReal ^ r' := by
      refine hd_sum.tsum_le_of_sum_le fun F ↦ ?_
      have hle := (hfin_of_lt c hc F).resolve_right hc_top
      have hpow_nonneg : 0 ≤ (∑ i ∈ F, ‖d i‖ ^ r') ^ (1 / r') :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
      exact (Real.rpow_le_rpow hpow_nonneg hle hr'0.le).trans_eq' (by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hr'0.ne', Real.rpow_one])
    exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsub
      (one_div_nonneg.2 hr'0.le)).trans_eq (by
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr'0.ne', Real.rpow_one])
  exact (ENNReal.ofReal_le_ofReal htsum_le).trans_eq (ENNReal.ofReal_toReal hc_top)

/-- **Tong's Theorem (1969), necessity for `1 ≤ p < q < ∞`**:
if `diagonalMapCLM p q d hd` is nuclear, then `Summable (fun i ↦ ‖d i‖ ^ r')` where
`r' = 1 / (1 - 1 / p.toReal + 1 / q.toReal)`. -/
theorem summable_rpow_of_diagonalMapCLM_mem_nuclearOperators (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (hD : diagonalMapCLM p q d hd ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)) :
    Summable (fun i ↦ ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) :=
  (summable_and_le_nuclearGauge_of_lt p q hpq hq_top d hd hD).1

/-- **Tong's Theorem (1969), unconditional quantitative lower bound for `1 ≤ p < q < ∞` in `ℝ≥0∞`**:
`(∑' i, ‖d i‖ₑ ^ r') ^ (1 / r') ≤ ν(D_d)` where `r' = 1 / (1 - 1 / p.toReal + 1 / q.toReal)`. -/
theorem tsum_enorm_rpow_le_nuclearGauge_diagonalMapCLM_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    (∑' i, ‖d i‖ₑ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
        (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ≤
      TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) := by
  by_cases hD : diagonalMapCLM p q d hd ∈
      TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
  · obtain ⟨hd_sum, hle⟩ := summable_and_le_nuclearGauge_of_lt p q hpq hq_top d hd hD
    have hr'0 : 0 < 1 / (1 - 1 / p.toReal + 1 / q.toReal) :=
      zero_lt_one.trans (tongExp_one_lt hpq hq_top)
    calc
      (∑' i, ‖d i‖ₑ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal)))
          = (∑' i, ENNReal.ofReal (‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) ^
              (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal))) := by
            refine congrArg (· ^ _) (tsum_congr fun i ↦ ?_)
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'0.le]
      _ = ENNReal.ofReal
            ((∑' i, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
              (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hd_sum,
              ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity)
                (one_div_nonneg.2 hr'0.le)]
      _ ≤ TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
            (diagonalMapCLM p q d hd) := hle
  · have htop : TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) = ∞ := by
      by_contra hne
      exact hD (TauCeti.nuclearGauge_lt_top_iff.1 (lt_top_iff_ne_top.2 hne))
    rw [htop]; exact le_top

/-- **Tong's Theorem (1969), quantitative lower bound for `1 ≤ p < q < ∞`**:
if `Summable (fun i ↦ ‖d i‖ ^ r')`, then `ENNReal.ofReal ((∑' i, ‖d i‖ ^ r') ^ (1 / r')) ≤ ν(D_d)`
where `r' = 1 / (1 - 1 / p.toReal + 1 / q.toReal)`. -/
theorem le_nuclearGauge_diagonalMapCLM_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (hd_sum : Summable (fun i ↦ ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) :
    ENNReal.ofReal
        ((∑' i, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) ≤
      TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) := by
  have hr'0 : 0 < 1 / (1 - 1 / p.toReal + 1 / q.toReal) :=
    zero_lt_one.trans (tongExp_one_lt hpq hq_top)
  calc
    ENNReal.ofReal
        ((∑' i, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal))))
        = (∑' i, ENNReal.ofReal (‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) ^
            (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal))) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity)
              (one_div_nonneg.2 hr'0.le),
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hd_sum]
    _ = (∑' i, ‖d i‖ₑ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal))) := by
          refine congrArg (· ^ _) (tsum_congr fun i ↦ ?_)
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'0.le]
    _ ≤ TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
          (diagonalMapCLM p q d hd) :=
        tsum_enorm_rpow_le_nuclearGauge_diagonalMapCLM_of_lt p q hpq hq_top d hd

/-! #### Finite-block discrete cosine/sine rank-one decomposition (`1 ≤ p < q < ∞`) -/

private lemma sum_cos_mul_cos_add_sin_mul_sin_fin (N : ℕ) (hN : 0 < N) (j k : Fin N) :
    ∑ m : Fin N,
        (Real.cos (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.cos (2 * π * (m : ℝ) * (k : ℝ) / (N : ℝ)) +
        Real.sin (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (2 * π * (m : ℝ) * (k : ℝ) / (N : ℝ))) =
      if j = k then (N : ℝ) else 0 := by
  have hcos : ∀ m : Fin N,
      Real.cos (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ)) *
        Real.cos (2 * π * (m : ℝ) * (k : ℝ) / (N : ℝ)) +
      Real.sin (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ)) *
        Real.sin (2 * π * (m : ℝ) * (k : ℝ) / (N : ℝ)) =
      Real.cos (2 * π * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (N : ℝ) * (m : ℝ)) := fun m ↦ by
    rw [← Real.cos_sub]; congr 1; push_cast; ring
  simp_rw [hcos]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hjk]
    let t : ℤ := (j : ℤ) - (k : ℤ)
    have ht_ne : t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hjk)
    have ht_bd : -(N : ℤ) < t ∧ t < (N : ℤ) := by
      have hjN : (j : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
      have hkN : (k : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
      omega
    have hndvd : ¬ ((N : ℤ) ∣ t) := by
      rintro ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hq'
        rcases lt_or_gt_of_ne hq' with hqn | hqp
        · have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
          omega
        · have : (N : ℤ) ≤ (N : ℤ) * q := by nlinarith
          omega
      subst hq0
      rw [mul_zero] at hq
      exact ht_ne hq
    let ζ : ℂ := Complex.exp (2 * π * Complex.I * (t : ℂ) / (N : ℂ))
    have hre : ∀ m : ℕ,
        Real.cos (2 * π * (t : ℝ) / (N : ℝ) * (m : ℝ)) = (ζ ^ m).re := fun m ↦ by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * π * Complex.I * (t : ℂ) / (N : ℂ)) =
          ((2 * π * (t : ℝ) / (N : ℝ) * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ Real.cos (2 * π * (t : ℝ) / (N : ℝ) * (m : ℝ))) N]
    simp_rw [hre]
    have hcast : ∑ m ∈ Finset.range N, (ζ ^ m).re = (∑ m ∈ Finset.range N, ζ ^ m).re := by
      induction Finset.range N using Finset.cons_induction with
      | empty => simp
      | cons a s _ _ => simp
    rw [hcast]
    have hζ_pow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have harg : (N : ℂ) * (2 * π * Complex.I * (t : ℂ) / (N : ℂ)) =
          (t : ℂ) * (2 * π * Complex.I) := by field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have htc : (t : ℂ) = ((q * (N : ℤ) : ℤ) : ℂ) := by
        push_cast
        calc
          (t : ℂ) = (2 * π * Complex.I * (t : ℂ) / (N : ℂ)) * (N : ℂ) / (2 * π * Complex.I) := by
            field_simp [hN0, hpi]
          _ = (q * (2 * π * Complex.I)) * (N : ℂ) / (2 * π * Complex.I) := by rw [hq]
          _ = (q : ℂ) * (N : ℂ) := by field_simp [hpi]
      exact hndvd ⟨q, by rw [(by exact_mod_cast htc : t = q * (N : ℤ)), mul_comm]⟩
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at hgeom
    simp [(mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne)]

private lemma exists_block_rankOne_of_finset [DecidableEq ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) (B : Finset ι) :
    ∃ (J : Type) (_ : Fintype J) (f : J → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p))
      (y : J → lp (fun _ : ι ↦ 𝕜) q),
      (∀ x, ∑ j : J, f j x • y j = diagonalMapTruncation p q d hd B x) ∧
      ∑ j : J, ‖f j‖ * ‖y j‖ ≤
        2 * (∑ i ∈ B, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 - 1 / p.toReal + 1 / q.toReal) := by
  have hp_top : p ≠ ∞ := ne_top_of_lt hpq
  set r' : ℝ := 1 / (1 - 1 / p.toReal + 1 / q.toReal)
  have hr'1 : 1 < r' := tongExp_one_lt hpq hq_top
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have h1r' : 1 / r' = 1 - 1 / p.toReal + 1 / q.toReal := one_div_one_div _
  rcases B.eq_empty_or_nonempty with rfl | hB
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun x ↦ ?_, ?_⟩
    · ext i; simp
    · simp only [sum_empty]; positivity
  let N : ℕ := B.card
  let eB : ↥B ≃ Fin N := B.equivFin
  have hN : 0 < N := hB.card_pos
  let φ : Fin N → ι := fun j ↦ (eB.symm j).1
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ eB.symm.injective (Subtype.ext h)
  have hB_sum : ∀ g : ι → ℝ, ∑ i ∈ B, g i = ∑ j : Fin N, g (φ j) := fun g ↦ by
    rw [← Finset.sum_coe_sort B g]
    exact (Equiv.sum_comp eB.symm fun x : B ↦ g x.1).symm
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
  let c : Fin N → 𝕜 := fun j ↦ ((‖d (φ j)‖ ^ (r' * (1 - 1 / p.toReal)) : ℝ) : 𝕜)
  let b : Fin N → 𝕜 := fun j ↦
    if d (φ j) = 0 then 0 else d (φ j) / ((‖d (φ j)‖ ^ (r' * (1 - 1 / p.toReal)) : ℝ) : 𝕜)
  have hcb : ∀ j : Fin N, c j * b j = d (φ j) := by
    intro j
    by_cases hdj : d (φ j) = 0
    · simp [c, b, hdj]
    · have hpos : 0 < ‖d (φ j)‖ := norm_pos_iff.2 hdj
      have hne : ((‖d (φ j)‖ ^ (r' * (1 - 1 / p.toReal)) : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hpos _).ne'
      simp only [c, b, hdj, ↓reduceIte]
      exact mul_div_cancel₀ _ hne
  have hb_norm : ∀ j : Fin N, ‖b j‖ = ‖d (φ j)‖ ^ (r' / q.toReal) := by
    intro j
    by_cases hdj : d (φ j) = 0
    · simp [b, hdj, Real.zero_rpow (div_pos hr'0 hq0).ne']
    · have hpos : 0 < ‖d (φ j)‖ := norm_pos_iff.2 hdj
      have hexp_q : 1 - r' * (1 - 1 / p.toReal) = r' / q.toReal := by
        have hr'0' : r' ≠ 0 := hr'0.ne'
        calc
          1 - r' * (1 - 1 / p.toReal)
              = r' * (1 / r' - (1 - 1 / p.toReal)) := by field_simp [hr'0']
          _ = r' * ((1 - 1 / p.toReal + 1 / q.toReal) - (1 - 1 / p.toReal)) := by rw [h1r']
          _ = r' / q.toReal := by ring
      have hne1 : 1 - r' * (1 - 1 / p.toReal) ≠ 0 := hexp_q ▸ (div_pos hr'0 hq0).ne'
      simp only [b, hdj, ↓reduceIte, norm_div, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      rw [← Real.rpow_one_sub' hpos.le hne1, hexp_q]
  let trig : Bool → Fin N → Fin N → ℝ := fun sgn m j ↦
    if sgn then Real.cos (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ))
    else Real.sin (2 * π * (m : ℝ) * (j : ℝ) / (N : ℝ))
  have htrig_le : ∀ sgn m j, |trig sgn m j| ≤ 1 := fun sgn m j ↦ by
    cases sgn
    · simpa [trig] using Real.abs_sin_le_one _
    · simpa [trig] using Real.abs_cos_le_one _
  let f : Bool × Fin N → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := fun ⟨sgn, m⟩ ↦
    ((1 / (N : ℝ) : ℝ) : 𝕜) •
      ∑ j : Fin N, (((trig sgn m j : ℝ) : 𝕜) * c j) • lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p (φ j)
  let y : Bool × Fin N → lp (fun _ : ι ↦ 𝕜) q := fun ⟨sgn, m⟩ ↦
    ∑ k : Fin N, lp.single q (φ k) (((trig sgn m k : ℝ) : 𝕜) * b k)
  let eq : ι → lp (fun _ : ι ↦ 𝕜) q := fun i ↦ lp.single q i (1 : 𝕜)
  refine ⟨Bool × Fin N, inferInstance, f, y, fun x ↦ ?_, ?_⟩
  · have htrunc : diagonalMapTruncation p q d hd B x =
        ∑ j : Fin N, (c j * b j * x (φ j)) • eq (φ j) := by
      ext i
      have hL : diagonalMapTruncation p q d hd B x i = if i ∈ B then d i * x i else 0 :=
        diagonalMapTruncation_apply p q d hd B x i
      have hR : (∑ j : Fin N, (c j * b j * x (φ j)) • eq (φ j)) i =
          ∑ j : Fin N, if φ j = i then c j * b j * x (φ j) else 0 := by
        rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply]
        simp only [eq, lp.coeFn_single, smul_eq_mul, Pi.single_apply]
        by_cases hij : φ j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [hL, hR]
      by_cases hiB : i ∈ B
      · obtain ⟨j₀, hj₀⟩ := eB.symm.surjective ⟨i, hiB⟩
        have hφj₀ : φ j₀ = i := congrArg Subtype.val hj₀
        rw [ite_eq_left_iff.2 fun h ↦ absurd hiB h, Finset.sum_eq_single j₀
          (fun j _ hjj₀ ↦ ite_eq_right_iff.2 fun h ↦ absurd (hφ_inj (h.trans hφj₀.symm)) hjj₀)
          (fun h ↦ absurd (Finset.mem_univ j₀) h),
          ite_eq_left_iff.2 fun h ↦ absurd hφj₀ h, hcb j₀, hφj₀]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hiB]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        exact ite_eq_right_iff.2 fun h ↦ absurd (by rw [← h]; exact (eB.symm j).2) hiB
    rw [htrunc]
    have hsplit : ∀ sgn (m : Fin N),
        f (sgn, m) x • y (sgn, m) =
          ∑ j : Fin N, ∑ k : Fin N,
            (((1 / (N : ℝ) * (trig sgn m j * trig sgn m k) : ℝ) : 𝕜) *
              (c j * b k * x (φ j))) • eq (φ k) := by
      intro sgn m
      have hy_eq : y (sgn, m) =
          ∑ k : Fin N, (((trig sgn m k : ℝ) : 𝕜) * b k) • eq (φ k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [eq, ← lp.single_smul, smul_eq_mul, mul_one]
      have hf_eq : f (sgn, m) x =
          ∑ j : Fin N, ((1 / (N : ℝ) : ℝ) : 𝕜) * ((trig sgn m j : ℝ) : 𝕜) * c j * x (φ j) := by
        simp only [f, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
          lp.evalCLM_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
      rw [hy_eq, hf_eq, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
      refine congrArg (· • eq (φ k)) ?_
      have h1 : (((1 / (N : ℝ) : ℝ) : 𝕜) * ((trig sgn m j : ℝ) : 𝕜) * c j * x (φ j)) *
          (((trig sgn m k : ℝ) : 𝕜) * b k) =
          (((1 / (N : ℝ) : ℝ) : 𝕜) *
              (((trig sgn m j : ℝ) : 𝕜) * ((trig sgn m k : ℝ) : 𝕜))) *
            (c j * b k * x (φ j)) := by
        generalize ((1 / (N : ℝ) : ℝ) : 𝕜) = α
        generalize ((trig sgn m j : ℝ) : 𝕜) = t₁
        generalize ((trig sgn m k : ℝ) : 𝕜) = t₂
        ring
      rw [h1]
      simp only [← RCLike.ofReal_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [hsplit, Fintype.sum_bool]
    have hswap1 :
        (∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (((1 / (N : ℝ) * (trig true m j * trig true m k) : ℝ) : 𝕜) *
            (c j * b k * x (φ j))) • eq (φ k)) +
        (∑ m : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (((1 / (N : ℝ) * (trig false m j * trig false m k) : ℝ) : 𝕜) *
            (c j * b k * x (φ j))) • eq (φ k)) =
        ∑ j : Fin N, ∑ k : Fin N, ∑ m : Fin N,
          (((1 / (N : ℝ) * (trig true m j * trig true m k + trig false m j * trig false m k) :
              ℝ) : 𝕜) * (c j * b k * x (φ j))) • eq (φ k) := by
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [← add_smul, ← add_mul, ← RCLike.ofReal_add, ← mul_add]
    have hswap2 :
        (∑ j : Fin N, ∑ k : Fin N, ∑ m : Fin N,
          (((1 / (N : ℝ) * (trig true m j * trig true m k + trig false m j * trig false m k) :
              ℝ) : 𝕜) * (c j * b k * x (φ j))) • eq (φ k)) =
        ∑ j : Fin N, ∑ k : Fin N,
          (((1 / (N : ℝ) * ∑ m : Fin N,
            (trig true m j * trig true m k + trig false m j * trig false m k) : ℝ) : 𝕜) *
            (c j * b k * x (φ j))) • eq (φ k) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul]
      refine congrArg (· • eq (φ k)) (congrArg (· * (c j * b k * x (φ j))) ?_)
      simp only [RCLike.ofReal_mul, RCLike.ofReal_sum, ← Finset.mul_sum]
    rw [hswap1, hswap2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have horth : ∀ k : Fin N,
        ∑ m : Fin N, (trig true m j * trig true m k + trig false m j * trig false m k) =
          if j = k then (N : ℝ) else 0 :=
      sum_cos_mul_cos_add_sin_mul_sin_fin N hN j
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [horth k, hkj.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    have hN0 : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp [horth j, hN0]
  · set M := ∑ i ∈ B, ‖d i‖ ^ r'
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hy_norm : ∀ sgn m, ‖y (sgn, m)‖ ≤ M ^ (1 / q.toReal) := by
      intro sgn m
      have hy_pow : ‖y (sgn, m)‖ ^ q.toReal ≤ M := by
        let gB : ι → 𝕜 := fun i ↦
          if h : i ∈ B then (((trig sgn m (eB ⟨i, h⟩) : ℝ) : 𝕜) * b (eB ⟨i, h⟩)) else 0
        have hy_eq : y (sgn, m) = ∑ i ∈ B, lp.single q i (gB i) := by
          rw [← Finset.sum_coe_sort B fun z : ι ↦ lp.single q z (gB z)]
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
            (Equiv.sum_comp eB.symm (fun z : B ↦ lp.single (E := fun _ : ι ↦ 𝕜) q z.1 (gB z.1)))
          have hmem : φ k ∈ B := (eB.symm k).2
          simp only [φ, gB, hmem, ↓reduceDIte, Subtype.coe_eta, eB.apply_symm_apply]
        have hy_pow_eq : ‖y (sgn, m)‖ ^ q.toReal = ∑ i ∈ B, ‖gB i‖ ^ q.toReal := by
          rw [hy_eq]
          exact lp.norm_sum_single hq0 gB B
        rw [hy_pow_eq, hB_sum fun i ↦ ‖gB i‖ ^ q.toReal,
          show M = ∑ j : Fin N, ‖d (φ j)‖ ^ r' from hB_sum fun i ↦ ‖d i‖ ^ r']
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmem : φ k ∈ B := (eB.symm k).2
        have hg : gB (φ k) = ((trig sgn m k : ℝ) : 𝕜) * b k := by
          simp only [φ, gB, hmem, ↓reduceDIte, Subtype.coe_eta, eB.apply_symm_apply]
        rw [hg, norm_mul, RCLike.norm_ofReal, hb_norm k,
          Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul (norm_nonneg _),
          div_mul_cancel₀ _ hq0.ne']
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one (abs_nonneg _) (htrig_le sgn m k) hq0.le)
      exact (Real.rpow_le_rpow (by positivity) hy_pow (one_div_nonneg.2 hq0.le)).trans_eq' (by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one])
    have hf_norm : ∀ sgn m, ‖f (sgn, m)‖ ≤ (1 / (N : ℝ)) * M ^ (1 - 1 / p.toReal) := by
      intro sgn m
      have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hN0 (by positivity)) fun x ↦ ?_
      have hx_sum : ∑ j : Fin N, ‖x (φ j)‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
        rw [(hB_sum fun i ↦ ‖x i‖ ^ p.toReal).symm]
        exact lp.sum_rpow_le_norm_rpow (by linarith) x B
      have hpt : ‖f (sgn, m) x‖ ≤ (1 / (N : ℝ)) * ∑ j : Fin N, ‖c j‖ * ‖x (φ j)‖ := by
        simp only [f, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
          lp.evalCLM_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hN0]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          hN0
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (htrig_le sgn m j)
      have hholder : ∑ j : Fin N, ‖c j‖ * ‖x (φ j)‖ ≤ M ^ (1 - 1 / p.toReal) * ‖x‖ := by
        rcases hp1.eq_or_lt with hp_eq | hp_gt
        · have hx1 : ∑ j : Fin N, ‖x (φ j)‖ ≤ ‖x‖ := by
            simpa [← hp_eq, Real.rpow_one] using hx_sum
          calc
            ∑ j : Fin N, ‖c j‖ * ‖x (φ j)‖
                ≤ ∑ j : Fin N, 1 * ‖x (φ j)‖ :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                    (by simp [c, ← hp_eq]) (norm_nonneg _)
            _ = ∑ j : Fin N, ‖x (φ j)‖ := by simp
            _ ≤ ‖x‖ := hx1
            _ = M ^ (1 - 1 / p.toReal) * ‖x‖ := by simp [← hp_eq]
        · set p' : ℝ := 1 / (1 - 1 / p.toReal)
          have hp1_inv : 1 / p.toReal < 1 := by
            rw [one_div]
            exact inv_lt_one_of_one_lt₀ hp_gt
          have hp'0 : 0 < p' := one_div_pos.2 (sub_pos.2 hp1_inv)
          have hp'1 : 1 < p' := one_lt_one_div (sub_pos.2 hp1_inv)
            (sub_lt_self 1 (one_div_pos.2 (by linarith)))
          have hp'conj : p'.HolderConjugate p.toReal := by
            refine Real.holderConjugate_iff.2 ⟨hp'1, ?_⟩
            simp only [p', one_div, inv_inv]
            ring
          have hc_pow : (∑ j : Fin N, |‖c j‖| ^ p') ^ (1 / p') = M ^ (1 - 1 / p.toReal) := by
            have h1 : ∑ j : Fin N, |‖c j‖| ^ p' = ∑ j : Fin N, ‖d (φ j)‖ ^ r' := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_of_nonneg (norm_nonneg _)]
              simp only [c, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_mul (norm_nonneg _)]
              congr 1
              have hsub0 : 1 - 1 / p.toReal ≠ 0 := sub_ne_zero.2 hp1_inv.ne'
              change r' * (1 - 1 / p.toReal) * p' = r'
              rw [mul_assoc]
              simp only [p']
              rw [mul_one_div_cancel hsub0, mul_one]
            rw [h1, ← hB_sum fun i ↦ ‖d i‖ ^ r']
            simp only [p', one_div, inv_inv]; rfl
          have hx_pow : (∑ j : Fin N, |‖x (φ j)‖| ^ p.toReal) ^ (1 / p.toReal) ≤ ‖x‖ := by
            simp_rw [abs_of_nonneg (norm_nonneg _)]
            exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hx_sum
              (one_div_nonneg.2 (by linarith))).trans_eq (by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by linarith),
                  Real.rpow_one])
          calc
            ∑ j : Fin N, ‖c j‖ * ‖x (φ j)‖
                ≤ (∑ j : Fin N, |‖c j‖| ^ p') ^ (1 / p') *
                    (∑ j : Fin N, |‖x (φ j)‖| ^ p.toReal) ^ (1 / p.toReal) :=
                  Real.inner_le_Lp_mul_Lq univ (fun j ↦ ‖c j‖) (fun j ↦ ‖x (φ j)‖) hp'conj
            _ = M ^ (1 - 1 / p.toReal) *
                    (∑ j : Fin N, |‖x (φ j)‖| ^ p.toReal) ^ (1 / p.toReal) := by rw [hc_pow]
            _ ≤ M ^ (1 - 1 / p.toReal) * ‖x‖ :=
                  mul_le_mul_of_nonneg_left hx_pow (Real.rpow_nonneg hM0 _)
      exact (hpt.trans (mul_le_mul_of_nonneg_left hholder hN0)).trans_eq (by ring)
    have hpair : ∀ sgn m,
        ‖f (sgn, m)‖ * ‖y (sgn, m)‖ ≤ (1 / (N : ℝ)) * M ^ (1 / r') := fun sgn m ↦ by
      have hMpow_eq : M ^ (1 - 1 / p.toReal) * M ^ (1 / q.toReal) = M ^ (1 / r') := by
        rw [← Real.rpow_add' hM0 (by rw [← h1r']; exact (one_div_pos.2 hr'0).ne'), ← h1r']
      calc
        ‖f (sgn, m)‖ * ‖y (sgn, m)‖
            ≤ ((1 / (N : ℝ)) * M ^ (1 - 1 / p.toReal)) * M ^ (1 / q.toReal) :=
              mul_le_mul (hf_norm sgn m) (hy_norm sgn m) (norm_nonneg _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hM0 _))
        _ = (1 / (N : ℝ)) * M ^ (1 / r') := by rw [mul_assoc, hMpow_eq]
    have hsum_each : ∀ sgn, ∑ m : Fin N, ‖f (sgn, m)‖ * ‖y (sgn, m)‖ ≤ M ^ (1 / r') := fun sgn ↦
      (Finset.sum_le_sum fun m _ ↦ hpair sgn m).trans_eq (by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN0])
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    exact (add_le_add (hsum_each true) (hsum_each false)).trans_eq (by rw [← h1r']; ring)

/-- **Tong's Theorem (1969), quantitative upper bound for `1 ≤ p < q < ∞`**:
if `Summable (fun i ↦ ‖d i‖ ^ r')` where `r' = 1 / (1 - 1 / p.toReal + 1 / q.toReal)`, then
`TauCeti.nuclearGauge 𝕜 _ _ (diagonalMapCLM p q d hd) ≤`
`4 • ENNReal.ofReal ((∑' i, ‖d i‖ ^ r') ^ (1 / r'))`. -/
theorem nuclearGauge_diagonalMapCLM_le_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q)
    (hd_sum : Summable (fun i ↦ ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) :
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd) ≤
      4 • ENNReal.ofReal
        ((∑' i, ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) ^
          (1 / (1 / (1 - 1 / p.toReal + 1 / q.toReal)))) := by
  classical
  set r' : ℝ := 1 / (1 - 1 / p.toReal + 1 / q.toReal)
  have hr'1 : 1 < r' := tongExp_one_lt hpq hq_top
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  set S_tot : ℝ := (∑' i, ‖d i‖ ^ r') ^ (1 / r')
  have hS_tot0 : 0 ≤ S_tot := Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
  rcases hS_tot0.eq_or_lt with hS_zero | hS_pos
  · have hd0 : d = 0 := by
      ext i
      have hpow0 : ∑' j, ‖d j‖ ^ r' = 0 :=
        (by rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), one_div_mul_cancel hr'0.ne',
          Real.rpow_one] : ∑' j, ‖d j‖ ^ r' = S_tot ^ r').trans
          (by rw [← hS_zero, Real.zero_rpow hr'0.ne'])
      have hi0 : ‖d i‖ ^ r' = 0 := le_antisymm
        (hpow0 ▸ hd_sum.le_tsum i fun _ _ ↦ by positivity) (by positivity)
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hr'0.ne').1 hi0)
    have hD0 : diagonalMapCLM p q d hd = 0 := by ext x i; simp [hd0]
    refine (TauCeti.nuclearGauge_le_tsum_of_hasSum
      (f := fun _ : ℕ ↦ (0 : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p)))
      (y := fun _ : ℕ ↦ (0 : lp (fun _ : ι ↦ 𝕜) q))
      fun x ↦ by simp [hD0]).trans (by simp)
  have hT_pos : 0 < ∑' i, ‖d i‖ ^ r' :=
    (Real.rpow_pos_of_pos hS_pos _).trans_eq (by
      rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), one_div_mul_cancel hr'0.ne',
        Real.rpow_one])
  have hex_finset : ∀ k : ℕ, ∃ G : Finset ι,
      ∑' i, ‖d i‖ ^ r' - ∑ i ∈ G, ‖d i‖ ^ r' ≤ (1 / 2 ^ r') ^ k * ∑' i, ‖d i‖ ^ r' := by
    intro k
    obtain ⟨G, hG⟩ := Metric.tendsto_atTop.1 hd_sum.hasSum _
      (by positivity : 0 < (1 / 2 ^ r') ^ k * ∑' i, ‖d i‖ ^ r')
    exact ⟨G, by linarith [(abs_lt.1 (hG G Subset.rfl)).1]⟩
  choose G hG using hex_finset
  let F : ℕ → Finset ι := Nat.rec ∅ (fun k prev ↦ prev ∪ G (k + 1))
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun k ↦ Finset.subset_union_left
  have hF_tail : ∀ k : ℕ,
      ∑' i, ‖d i‖ ^ r' - ∑ i ∈ F k, ‖d i‖ ^ r' ≤ (1 / 2 ^ r') ^ k * ∑' i, ‖d i‖ ^ r' := by
    intro k
    cases k with
    | zero => simp [F]
    | succ k =>
      have hsum_le : ∑ i ∈ G (k + 1), ‖d i‖ ^ r' ≤ ∑ i ∈ F (k + 1), ‖d i‖ ^ r' :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ by positivity
      linarith [hG (k + 1)]
  let B : ℕ → Finset ι := fun k ↦ F (k + 1) \ F k
  have hB_sum_le : ∀ k : ℕ,
      ∑ i ∈ B k, ‖d i‖ ^ r' ≤ (1 / 2 ^ r') ^ k * ∑' i, ‖d i‖ ^ r' := by
    intro k
    have hsplit : ∑ i ∈ B k, ‖d i‖ ^ r' + ∑ i ∈ F k, ‖d i‖ ^ r' = ∑ i ∈ F (k + 1), ‖d i‖ ^ r' := by
      rw [← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (hF_mono (Nat.le_succ k))]
    linarith [hF_tail k, hd_sum.sum_le_tsum (F (k + 1)) fun _ _ ↦ by positivity]
  have hblock := fun k : ℕ ↦ exists_block_rankOne_of_finset p q hpq hq_top d hd (B k)
  choose J hJ f y hf_sum hf_cost using hblock
  let Ω := Σ k : ℕ, J k
  let fΩ : Ω → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := fun ω ↦ f ω.1 ω.2
  let yΩ : Ω → lp (fun _ : ι ↦ 𝕜) q := fun ω ↦ y ω.1 ω.2
  have hcost_k : ∀ k : ℕ, ∑ j : J k, ‖f k j‖ * ‖y k j‖ ≤ 2 * (1 / 2 : ℝ) ^ k * S_tot := by
    intro k
    have h1 : ∑ j : J k, ‖f k j‖ * ‖y k j‖ ≤ 2 * (∑ i ∈ B k, ‖d i‖ ^ r') ^ (1 / r') := by
      simpa [r'] using hf_cost k
    have h2 : (∑ i ∈ B k, ‖d i‖ ^ r') ^ (1 / r') ≤ (1 / 2 : ℝ) ^ k * S_tot :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (hB_sum_le k)
        (one_div_nonneg.2 hr'0.le)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            rpow_inv_pow_two_rpow hr'0.ne'])
    linarith
  have hgeom_sum : Summable (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k * S_tot) :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2
      ).mul_right S_tot).congr fun k ↦ by ring
  have hΩ_sum : Summable (fun ω : Ω ↦ ‖fΩ ω‖ * ‖yΩ ω‖) :=
    (summable_sigma_of_nonneg fun _ ↦ by positivity).2
      ⟨fun k ↦ (hasSum_fintype fun j : J k ↦ ‖f k j‖ * ‖y k j‖).summable,
        hgeom_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
          fun k ↦ by simpa [tsum_fintype] using hcost_k k⟩
  have hΩ_tsum : ∑' ω : Ω, ‖fΩ ω‖ * ‖yΩ ω‖ ≤ 4 * S_tot := by
    rw [hΩ_sum.tsum_sigma]
    have htsum_geom : ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k * S_tot = 4 * S_tot := by
      have h1 : (∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k * S_tot) =
          2 * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * S_tot := by
        rw [← tsum_mul_left, ← tsum_mul_right]
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring
    refine (Summable.tsum_le_tsum (fun k ↦ by simpa [tsum_fintype] using hcost_k k)
      (hgeom_sum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
        fun k ↦ by simpa [tsum_fintype] using hcost_k k) hgeom_sum).trans_eq htsum_geom
  have hΩ_hasSum : ∀ x : lp (fun _ : ι ↦ 𝕜) p,
      HasSum (fun ω : Ω ↦ fΩ ω x • yΩ ω) (diagonalMapCLM p q d hd x) := by
    intro x
    have hx_sum : Summable (fun ω : Ω ↦ fΩ ω x • yΩ ω) :=
      Summable.of_norm_bounded (hΩ_sum.mul_right ‖x‖) fun ω ↦
        (norm_smul _ _).trans_le ((mul_le_mul_of_nonneg_right ((fΩ ω).le_opNorm x)
          (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))
    have htrunc_eq : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, diagonalMapTruncation p q d hd (B k) x =
          diagonalMapTruncation p q d hd (F K) x := by
      intro K
      induction K with
      | zero => ext i; simp [F]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        ext i
        simp only [lp.coeFn_add, Pi.add_apply, diagonalMapTruncation_apply]
        rcases Classical.em (i ∈ F K) with hiK | hiK
        · have hiK1 : i ∈ F (K + 1) := hF_mono (Nat.le_succ K) hiK
          have hisdiff : i ∉ B K := fun h ↦ (Finset.mem_sdiff.1 h).2 hiK
          simp only [hiK, ↓reduceIte, hiK1, hisdiff, add_zero]
        · rcases Classical.em (i ∈ F (K + 1)) with hiK1 | hiK1
          · have hisdiff : i ∈ B K := Finset.mem_sdiff.2 ⟨hiK1, hiK⟩
            simp only [hiK, ↓reduceIte, hiK1, hisdiff, zero_add]
          · have hisdiff : i ∉ B K := fun h ↦ hiK1 (Finset.mem_sdiff.1 h).1
            simp only [hiK, ↓reduceIte, hiK1, hisdiff, add_zero]
    have hnorm_lim : Tendsto (fun K : ℕ ↦ ‖diagonalMapCLM p q d hd -
        diagonalMapTruncation p q d hd (F K)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun K : ℕ ↦ (1 / 2 : ℝ) ^ K * S_tot)
        (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) ?_
      · refine norm_diagonalMapCLM_sub_diagonalMapTruncation_le_of_le p q hpq.le d hd (F K)
          (by positivity) fun i hi ↦ ?_
        have hi_pow : ‖d i‖ ^ r' ≤ (1 / 2 ^ r') ^ K * ∑' j, ‖d j‖ ^ r' := by
          have h1 : ∑ j ∈ insert i (F K), ‖d j‖ ^ r' ≤ ∑' j, ‖d j‖ ^ r' :=
            hd_sum.sum_le_tsum _ fun _ _ ↦ by positivity
          rw [Finset.sum_insert hi] at h1; linarith [hF_tail K]
        exact ((Real.rpow_le_rpow (by positivity) hi_pow (one_div_nonneg.2 hr'0.le)).trans_eq'
          (by rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr'0.ne',
            Real.rpow_one])).trans_eq
          (by rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            rpow_inv_pow_two_rpow hr'0.ne'])
      · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const S_tot
        rw [zero_mul] at ht
        exact ht
    have hlim : Tendsto (fun K : ℕ ↦ diagonalMapTruncation p q d hd (F K) x) atTop
        (𝓝 (diagonalMapCLM p q d hd x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have hsub : ∀ K, ‖diagonalMapTruncation p q d hd (F K) x - diagonalMapCLM p q d hd x‖ =
          ‖(diagonalMapCLM p q d hd - diagonalMapTruncation p q d hd (F K)) x‖ := fun K ↦ by
        rw [norm_sub_rev]; rfl
      simp_rw [hsub]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun K ↦ (diagonalMapCLM p q d hd - diagonalMapTruncation p q d hd (F K)).le_opNorm x)
        (by simpa using hnorm_lim.mul_const ‖x‖)
    have houter_sum : Summable (fun k : ℕ ↦ ‖diagonalMapTruncation p q d hd (B k) x‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hgeom_sum.mul_right ‖x‖)
      rw [← hf_sum k x]
      calc
        ‖∑ j : J k, f k j x • y k j‖ ≤ ∑ j : J k, ‖f k j x • y k j‖ := norm_sum_le _ _
        _ ≤ ∑ j : J k, ‖f k j‖ * ‖y k j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
              (norm_smul _ _).trans_le ((mul_le_mul_of_nonneg_right ((f k j).le_opNorm x)
                (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))
        _ = (∑ j : J k, ‖f k j‖ * ‖y k j‖) * ‖x‖ := (Finset.sum_mul ..).symm
        _ ≤ 2 * (1 / 2 : ℝ) ^ k * S_tot * ‖x‖ :=
              mul_le_mul_of_nonneg_right (hcost_k k) (norm_nonneg _)
    refine hx_sum.hasSum_iff.2 ?_
    rw [hx_sum.tsum_sigma]
    have hinner : ∀ k : ℕ,
        (∑' j : J k, fΩ ⟨k, j⟩ x • yΩ ⟨k, j⟩) = diagonalMapTruncation p q d hd (B k) x := fun k ↦
      (tsum_fintype _).trans (hf_sum k x)
    simp_rw [hinner]
    exact ((hasSum_iff_tendsto_nat_of_summable_norm houter_sum).2
      (hlim.congr fun K ↦ (htrunc_eq K).symm)).tsum_eq
  calc
    TauCeti.nuclearGauge 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q)
        (diagonalMapCLM p q d hd)
        ≤ ∑' ω : Ω, ‖fΩ ω‖ₑ * ‖yΩ ω‖ₑ := TauCeti.nuclearGauge_le_tsum_of_hasSum hΩ_hasSum
    _ = ENNReal.ofReal (∑' ω : Ω, ‖fΩ ω‖ * ‖yΩ ω‖) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hΩ_sum]
          refine tsum_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ ENNReal.ofReal (4 * S_tot) := ENNReal.ofReal_le_ofReal hΩ_tsum
    _ = 4 • ENNReal.ofReal S_tot := by
          rw [nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- **Tong's Theorem (1969), nuclearity characterization for `1 ≤ p < q < ∞`**:
`diagonalMapCLM p q d hd ∈ TauCeti.nuclearOperators 𝕜 _ _ ↔ Summable (fun i ↦ ‖d i‖ ^ r')`
where `r' = 1 / (1 - 1 / p.toReal + 1 / q.toReal)`. -/
theorem mem_nuclearOperators_diagonalMapCLM_iff_of_lt (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p < q) (hq_top : q ≠ ∞) (d : ι → 𝕜)
    (hd : ∀ x : lp (fun _ : ι ↦ 𝕜) p, Memℓp (fun i ↦ d i * x i) q) :
    diagonalMapCLM p q d hd ∈
        TauCeti.nuclearOperators 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (lp (fun _ : ι ↦ 𝕜) q) ↔
      Summable (fun i ↦ ‖d i‖ ^ (1 / (1 - 1 / p.toReal + 1 / q.toReal))) := by
  refine ⟨summable_rpow_of_diagonalMapCLM_mem_nuclearOperators p q hpq hq_top d hd, fun hsum ↦ ?_⟩
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine (nuclearGauge_diagonalMapCLM_le_of_lt p q hpq hq_top d hd hsum).trans_lt ?_
  rw [nsmul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

end TongLt

/-! ### Section 4: Concrete Separation and Non-Vacuity Witnesses on `lp (fun _ : ℕ ↦ ℝ) p` -/

section Witnesses

local instance instFactOneLeFourDiagonalNuclear : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def harmonicWeight : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹

private lemma harmonicWeight_memℓp_top : Memℓp harmonicWeight ∞ := by
  refine memℓp_infty ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  change ‖harmonicWeight n‖ ≤ 1
  rw [harmonicWeight, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma not_summable_norm_harmonicWeight :
    ¬ Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) := by
  intro h
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    refine h.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    push_cast; rfl
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 h1)

/-- Non-vacuity and sharpness witness for Tong's theorem (`p = 1 < q = 2`):
the harmonic diagonal operator `D_d : ℓ¹(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` with `d n = (n + 1)⁻¹` is nuclear
while `¬ Summable (fun n ↦ ‖d n‖)`. -/
theorem harmonicDiagonal_one_two_mem_nuclearOperators :
    ∃ D : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ), D x n = ((n : ℝ) + 1)⁻¹ * x n) ∧
      D ∈ TauCeti.nuclearOperators ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) := by
  let hd : ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, Memℓp (fun n ↦ harmonicWeight n * x n) 2 := fun x ↦
    harmonicWeight_memℓp_top.bilin_of_top_left (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
      ((lp.memℓp x).of_exponent_ge (by norm_num))
  refine ⟨diagonalMapCLM 1 2 harmonicWeight hd,
    fun x n ↦ by simp [diagonalMapCLM_apply, harmonicWeight], ?_,
    not_summable_norm_harmonicWeight⟩
  rw [mem_nuclearOperators_diagonalMapCLM_iff_of_lt 1 2 (by norm_num) ENNReal.ofNat_ne_top]
  have hexp : 1 / (1 - 1 / (1 : ℝ≥0∞).toReal + 1 / (2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [hexp]
  refine ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℝ)) 1).2
    (Real.summable_one_div_nat_rpow.2 one_lt_two)).congr fun n ↦ ?_
  rw [harmonicWeight, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
    ← Real.inv_rpow (by positivity)]
  push_cast; rfl

/-- General `p = 2 < q < ∞` harmonic diagonal witness (`d n = (n + 1)⁻¹` is nuclear from `ℓ²(ℕ, ℝ)`
to `ℓ^q(ℕ, ℝ)` while `¬ Summable (fun n ↦ ‖d n‖)`). -/
theorem harmonicDiagonal_two_q_mem_nuclearOperators (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq2 : 2 < q) (hq_top : q ≠ ∞) :
    ∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) q,
      (∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), D x n = ((n : ℝ) + 1)⁻¹ * x n) ∧
      D ∈ TauCeti.nuclearOperators ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) q) ∧
      ¬ Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) := by
  let hd : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, Memℓp (fun n ↦ harmonicWeight n * x n) q := fun x ↦
    harmonicWeight_memℓp_top.bilin_of_top_left (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
      (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℝ ℝ) ((lp.memℓp x).of_exponent_ge hq2.le)
  refine ⟨diagonalMapCLM 2 q harmonicWeight hd,
    fun x n ↦ by simp [diagonalMapCLM_apply, harmonicWeight], ?_,
    not_summable_norm_harmonicWeight⟩
  rw [mem_nuclearOperators_diagonalMapCLM_iff_of_lt 2 q hq2 hq_top]
  set r' : ℝ := 1 / (1 - 1 / (2 : ℝ≥0∞).toReal + 1 / q.toReal)
  have hr'1 : 1 < r' := tongExp_one_lt hq2 hq_top
  refine ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ r') 1).2
    (Real.summable_one_div_nat_rpow.2 hr'1)).congr fun n ↦ ?_
  rw [harmonicWeight, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
    ← Real.inv_rpow (by positivity)]
  push_cast; rfl

/-- Non-vacuity and sharpness witness for Tong's theorem at `p = 2 < q = 4`:
the harmonic diagonal operator `D_d : ℓ²(ℕ, ℝ) →L[ℝ] ℓ⁴(ℕ, ℝ)` with `d n = (n + 1)⁻¹` is nuclear
while `¬ Summable (fun n ↦ ‖d n‖)`. -/
theorem harmonicDiagonal_two_four_mem_nuclearOperators :
    ∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 4,
      (∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), D x n = ((n : ℝ) + 1)⁻¹ * x n) ∧
      D ∈ TauCeti.nuclearOperators ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 4) ∧
      ¬ Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) :=
  harmonicDiagonal_two_q_mem_nuclearOperators 4 (by norm_num) ENNReal.ofNat_ne_top

/-- Strict inclusion witness between nuclear and compact operators on `ℓ²(ℕ, ℝ)`:
the harmonic diagonal operator `D_d : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` with `d n = (n + 1)⁻¹` is compact
and not nuclear. -/
theorem harmonicDiagonal_two_two_compact_not_mem_nuclearOperators :
    ∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), D x n = ((n : ℝ) + 1)⁻¹ * x n) ∧
      IsCompactOperator D ∧
      D ∉ TauCeti.nuclearOperators ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let d : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨harmonicWeight, harmonicWeight_memℓp_top⟩
  refine ⟨lp.diagonalCLM (p := 2) d, fun x n ↦ by simp [lp.diagonalCLM_apply, d, harmonicWeight],
    ?_, ?_⟩
  · rw [isCompactOperator_diagonalCLM_iff, Nat.cofinite_eq_atTop]
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
      fun n ↦ ?_
    change ((n : ℝ) + 1)⁻¹ = ‖harmonicWeight n‖
    rw [harmonicWeight, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · rw [mem_nuclearOperators_diagonalCLM_iff 2 ENNReal.ofNat_ne_top]
    exact not_summable_norm_harmonicWeight

/-- Non-nuclearity of the identity operator on `ℓ²(ℕ, ℝ)`. -/
theorem id_two_not_mem_nuclearOperators :
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∉
      TauCeti.nuclearOperators ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (TauCeti.not_id_mem_nuclearOperators_lp_two ℝ).2.2

end Witnesses

end lp
