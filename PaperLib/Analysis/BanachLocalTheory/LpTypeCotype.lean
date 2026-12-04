module

public import PaperLib.Analysis.BanachLocalTheory.RBounded
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rademacher Type and Cotype of Lebesgue Spaces `L^p(μ)`

Building on the Khintchine--Kahane inequalities in `PaperLib.Analysis.BanachLocalTheory.Kahane`
and the `L^p` square-function Rademacher equivalences in
`PaperLib.Analysis.BanachLocalTheory.RBounded`, this module establishes the Minkowski
square-function comparison and Rademacher type/cotype theory for general Bochner--Lebesgue spaces
`Lp 𝕜 p μ` over `ℝ` or `ℂ` (`[RCLike 𝕜]`) on an arbitrary measure space `(α, μ)`:

1. **Minkowski square-function comparison on `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`)**: the integral Minkowski
   inequality yields `√(∑ k, ‖f k‖ ^ 2) ≤ ‖√(∑ k, ‖f k ·‖ ^ 2)‖_{L^p(μ)}` and its `PiLp 2`
   counterpart.
2. **Rademacher cotype `2` of `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`)**: both the first-moment cotype `2`
   inequality `√(∑ k, ‖f k‖ ^ 2) ≤ √6 * rademacherMomentKhintchine 1 f` (and its `^(1/2)` and
   `WithLp.toLp 2` forms) and the canonical
   `TauCeti.HasCotype (Lp 𝕜 p μ) 2 (Real.toNNReal √3)`.
3. **Rademacher type `p` (`1 ≤ p ≤ 2`) and cotype `p` (`2 ≤ p < ∞`) of `Lp 𝕜 p μ`**:
   `HasType (Lp 𝕜 p μ) p 1` via Minkowski's inequality and square-function domination, and
   `HasCotype (Lp 𝕜 p μ) p (Real.toNNReal (khintchineUpperConst p.toReal))`.
4. **Sharpness obstructions and `[Nontrivial]` witnesses on `Lp ℝ p (volume : Measure ℝ)`**:
   active positive witnesses for `1 ≤ p ≤ 2`, and sharp exponent bounds `r ≤ q` (for cotype) and
   `p ≤ r` (for type) via disjoint unit-interval indicators, ruling out cotype `2` for `2 < p < ∞`
   and type `2` for `1 ≤ p < 2`.

## Main declarations

- `TauCeti.sqrt_sum_norm_sq_le_eLpNorm_sqrt_sum_sq`,
  `TauCeti.norm_toLp_two_le_eLpNorm_sqrt_sum_sq`: Minkowski square-function comparison on
  `Lp 𝕜 p μ` for `1 ≤ p ≤ 2`.
- `TauCeti.sqrt_sum_norm_sq_le_mul_rademacherMoment_one_Lp`,
  `TauCeti.rpow_half_sum_norm_sq_le_mul_rademacherMoment_one_Lp`,
  `TauCeti.norm_toLp_two_le_mul_rademacherMoment_one_Lp`,
  `TauCeti.hasCotype_Lp_two`: first-moment and canonical second-moment Rademacher cotype `2`
  inequalities on `Lp 𝕜 p μ` for `1 ≤ p ≤ 2`.
- `TauCeti.hasType_Lp`, `TauCeti.hasCotype_Lp`: Rademacher type `p` (`1 ≤ p ≤ 2`, constant `1`)
  and Rademacher cotype `p` (`2 ≤ p < ∞`, constant `khintchineUpperConst p.toReal`) of `Lp 𝕜 p μ`.
- `TauCeti.nontrivial_Lp_real_volume`, `TauCeti.hasCotype_Lp_two_real_volume`,
  `TauCeti.hasType_Lp_real_volume`, `TauCeti.HasCotype.le_of_Lp_real_volume`,
  `TauCeti.HasType.le_of_Lp_real_volume`, `TauCeti.not_hasCotype_Lp_two_real_volume`,
  `TauCeti.not_hasType_Lp_two_real_volume`: `[Nontrivial]` positive witnesses and sharp exponent
  obstructions on `Lp ℝ p (volume : Measure ℝ)`.
-/

public section

noncomputable section

open Finset MeasureTheory
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Integral Minkowski inequality and square-function comparison on `Lp 𝕜 p μ` -/

private lemma integral_minkowski_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {s : ℝ} (hs : 1 ≤ s) (g : ι → α → ℝ)
    (hnn : ∀ k x, 0 ≤ g k x)
    (hint : ∀ k, Integrable (g k) μ)
    (hSint : Integrable (fun x ↦ (∑ k : ι, g k x ^ s) ^ (1 / s)) μ) :
    (∑ k : ι, (∫ x, g k x ∂μ) ^ s) ^ (1 / s) ≤
      ∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) ∂μ := by
  rcases hs.eq_or_lt with rfl | hs_gt
  · simp only [Real.rpow_one, div_one]
    exact (integral_finsetSum univ fun k _ ↦ hint k).symm.le
  · have hs_pos : 0 < s := zero_lt_one.trans hs_gt
    have hs1_pos : 0 < s - 1 := sub_pos.2 hs_gt
    set t : ℝ := s / (s - 1)
    have hst : s.HolderConjugate t := by
      rw [Real.holderConjugate_iff]
      refine ⟨hs_gt, ?_⟩
      dsimp [t]
      field_simp [hs_pos.ne', hs1_pos.ne']
      ring
    set I : ι → ℝ := fun k ↦ ∫ x, g k x ∂μ
    have hI_nn (k : ι) : 0 ≤ I k := integral_nonneg (hnn k)
    set A : ℝ := ∑ k : ι, I k ^ s
    have hA_nn : 0 ≤ A := sum_nonneg fun k _ ↦ Real.rpow_nonneg (hI_nn k) s
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, Real.zero_rpow (one_div_ne_zero hs_pos.ne')]
      exact integral_nonneg fun x ↦
        Real.rpow_nonneg (sum_nonneg fun k _ ↦ Real.rpow_nonneg (hnn k x) s) _
    · set c : ι → ℝ := fun k ↦ I k ^ (s - 1)
      have hc_nn (k : ι) : 0 ≤ c k := Real.rpow_nonneg (hI_nn k) (s - 1)
      have hc_mul (k : ι) : c k * I k = I k ^ s := by
        dsimp [c]
        conv_rhs => rw [show s = (s - 1) + 1 by ring]
        rw [Real.rpow_add' (hI_nn k) (by linarith), Real.rpow_one]
      have hc_pow (k : ι) : c k ^ t = I k ^ s := by
        dsimp [c, t]
        rw [← Real.rpow_mul (hI_nn k), mul_div_cancel₀ s hs1_pos.ne']
      have hsum_c : ∑ k : ι, c k ^ t = A := sum_congr rfl fun k _ ↦ hc_pow k
      have hpt (x : α) :
          ∑ k : ι, c k * g k x ≤ (∑ k : ι, g k x ^ s) ^ (1 / s) * A ^ (1 / t) := by
        have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hst
          (fun k _ ↦ hnn k x) (fun k _ ↦ hc_nn k)
        rw [hsum_c] at hholder
        exact (sum_congr rfl fun k _ ↦ mul_comm (c k) (g k x)).trans_le hholder
      have hint_lhs : Integrable (fun x ↦ ∑ k : ι, c k * g k x) μ :=
        integrable_finsetSum univ fun k _ ↦ (hint k).const_mul (c k)
      have hlhs : ∫ x, ∑ k : ι, c k * g k x ∂μ = A := by
        rw [integral_finsetSum univ fun k _ ↦ (hint k).const_mul (c k)]
        calc ∑ k : ι, ∫ x, c k * g k x ∂μ
            = ∑ k : ι, c k * I k := sum_congr rfl fun k _ ↦ integral_const_mul (c k) (g k)
          _ = A := sum_congr rfl fun k _ ↦ hc_mul k
      have hrhs : ∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) * A ^ (1 / t) ∂μ =
          (∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) ∂μ) * A ^ (1 / t) :=
        integral_mul_const _ _
      have hmono : A ≤ (∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) ∂μ) * A ^ (1 / t) := by
        calc A = ∫ x, ∑ k : ι, c k * g k x ∂μ := hlhs.symm
          _ ≤ ∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) * A ^ (1 / t) ∂μ :=
              integral_mono hint_lhs (hSint.mul_const _) hpt
          _ = (∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) ∂μ) * A ^ (1 / t) := hrhs
      have hA_split : A = A ^ (1 / s) * A ^ (1 / t) := by
        rw [← Real.rpow_add hA_pos, one_div, one_div, hst.inv_add_inv_eq_one, Real.rpow_one]
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hA_pos (1 / t))
      rwa [← hA_split]

private lemma integral_norm_rpow_eq_eLpNorm_toReal_rpow {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : α → E} (hf : MemLp f p μ) :
    ∫ x, ‖f x‖ ^ p.toReal ∂μ = (eLpNorm f p μ).toReal ^ p.toReal := by
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hf.integrable_norm_rpow hp0 hp_top).aestronglyMeasurable,
    ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  refine congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]

private lemma memLp_sqrt_sum_sq {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fintype ι] (f : ι → Lp 𝕜 p μ) :
    MemLp (fun x ↦ Real.sqrt (∑ k : ι, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ :=
  memLp_iff.2 (eLpNorm_sqrt_sum_sq_lt_top f)

private lemma coeFn_sum_units_smul_Lp {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {p : ℝ≥0∞} [Fintype ι] (ε : ι → ℤˣ) (f : ι → Lp 𝕜 p μ) :
    ⇑(∑ k, ε k • f k) =ᵐ[μ] fun x ↦ ∑ k, ε k • (f k : α → 𝕜) x := by
  have hterm (k : ι) : ⇑(ε k • f k) =ᵐ[μ] fun x ↦ ε k • (f k : α → 𝕜) x := by
    rcases Int.units_eq_one_or (ε k) with h | h
    · filter_upwards with x; simp [h]
    · filter_upwards [Lp.coeFn_neg (f k)] with x hx
      simpa [h, Units.smul_def] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun k ↦ ε k • f k), ae_all_iff.2 hterm] with x hx htx
  rw [hx]
  exact sum_congr rfl fun k _ ↦ htx k

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ k ∈ s, 0 ≤ a k)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ k ∈ s, a k) ^ θ ≤ ∑ k ∈ s, a k ^ θ := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hθ0.ne']
  | insert k t hkt ih =>
    rw [sum_insert hkt, sum_insert hkt]
    have hak : 0 ≤ a k := ha k (mem_insert_self k t)
    have hat : ∀ j ∈ t, 0 ≤ a j := fun j hj ↦ ha j (mem_insert_of_mem hj)
    exact (Real.rpow_add_le_add_rpow hak (sum_nonneg hat) hθ0.le hθ1).trans
      (add_le_add_right (ih hat) _)

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ k ∈ s, 0 ≤ a k)
    {θ : ℝ} (hθ1 : 1 ≤ θ) :
    ∑ k ∈ s, a k ^ θ ≤ (∑ k ∈ s, a k) ^ θ := by
  classical
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ1
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hθ0.ne']
  | insert k t hkt ih =>
    rw [sum_insert hkt, sum_insert hkt]
    have hak : 0 ≤ a k := ha k (mem_insert_self k t)
    have hat : ∀ j ∈ t, 0 ≤ a j := fun j hj ↦ ha j (mem_insert_of_mem hj)
    exact (add_le_add_right (ih hat) _).trans
      (Real.add_rpow_le_rpow_add hak (sum_nonneg hat) hθ1)

section LpTypeCotype

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Minkowski square-function comparison on `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`).** For any finite family
`f : ι → Lp 𝕜 p μ`, the `ℓ^2` norm of the `L^p` norms is bounded above by the `L^p` norm of the
pointwise square function:
`Real.sqrt (∑ k, ‖f k‖ ^ 2) ≤ (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖f k x‖ ^ 2)) p μ).toReal`. -/
theorem sqrt_sum_norm_sq_le_eLpNorm_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p μ) :
    Real.sqrt (∑ k : ι, ‖f k‖ ^ 2) ≤
      (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  set q : ℝ := p.toReal
  have hq_ge1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hq_le2 : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  set s : ℝ := 2 / q
  have hs_ge1 : 1 ≤ s := (one_le_div hq_pos).2 hq_le2
  set g : ι → α → ℝ := fun k x ↦ ‖(f k : α → 𝕜) x‖ ^ q
  have hg_nn (k : ι) (x : α) : 0 ≤ g k x := Real.rpow_nonneg (norm_nonneg _) q
  have hg_int (k : ι) : Integrable (g k) μ := (Lp.memLp (f k)).integrable_norm_rpow hp0 hp_top
  have hg_integral (k : ι) : ∫ x, g k x ∂μ = ‖f k‖ ^ q := by
    rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (Lp.memLp (f k)), ← Lp.norm_def]
  set S_fun : α → ℝ := fun x ↦ Real.sqrt (∑ k : ι, ‖(f k : α → 𝕜) x‖ ^ 2)
  have hS_eq (x : α) : (∑ k : ι, g k x ^ s) ^ (1 / s) = ‖S_fun x‖ ^ q := by
    have hsum : ∑ k : ι, g k x ^ s = ∑ k : ι, ‖(f k : α → 𝕜) x‖ ^ 2 :=
      sum_congr rfl fun k _ ↦ by
        dsimp [g, s]
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hq_pos.ne', Real.rpow_two]
    rw [hsum, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    dsimp [S_fun, s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
      show 1 / (2 / q) = (1 / 2 : ℝ) * q by field_simp [hq_pos.ne']]
  have hS_int : Integrable (fun x ↦ (∑ k : ι, g k x ^ s) ^ (1 / s)) μ := by
    have hmem := (memLp_sqrt_sum_sq f).integrable_norm_rpow hp0 hp_top
    exact hmem.congr (Filter.Eventually.of_forall fun x ↦ (hS_eq x).symm)
  have hmink := integral_minkowski_le hs_ge1 g hg_nn hg_int hS_int
  have hlhs : (∑ k : ι, (∫ x, g k x ∂μ) ^ s) ^ (1 / s) = Real.sqrt (∑ k : ι, ‖f k‖ ^ 2) ^ q := by
    have hsum : ∑ k : ι, (∫ x, g k x ∂μ) ^ s = ∑ k : ι, ‖f k‖ ^ 2 :=
      sum_congr rfl fun k _ ↦ by
        rw [hg_integral k]
        dsimp [s]
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hq_pos.ne', Real.rpow_two]
    rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp [s]
    rw [show 1 / (2 / q) = (1 / 2 : ℝ) * q by field_simp [hq_pos.ne']]
  have hrhs : ∫ x, (∑ k : ι, g k x ^ s) ^ (1 / s) ∂μ = (eLpNorm S_fun p μ).toReal ^ q := by
    rw [← integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (memLp_sqrt_sum_sq f)]
    exact integral_congr_ae (Filter.Eventually.of_forall hS_eq)
  rw [hlhs, hrhs] at hmink
  exact (Real.rpow_le_rpow_iff (Real.sqrt_nonneg _) ENNReal.toReal_nonneg hq_pos).1 hmink

/-- **`PiLp 2` form of the Minkowski square-function comparison on `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`).** -/
theorem norm_toLp_two_le_eLpNorm_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p μ) :
    ‖WithLp.toLp 2 (fun k ↦ ‖f k‖)‖ ≤
      (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal := by
  rw [PiLp.norm_eq_of_L2]
  simpa only [PiLp.toLp_apply, norm_norm] using sqrt_sum_norm_sq_le_eLpNorm_sqrt_sum_sq hp2 f

/-! ### Section 2: Rademacher cotype `2` of `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`) -/

private lemma one_div_sqrt_three_le_khintchineLowerConst (q : ℝ) :
    1 / √3 ≤ khintchineLowerConst q := by
  rw [khintchineLowerConst_def]
  split_ifs
  · exact le_rfl
  · rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
    exact Real.one_le_sqrt.2 (by norm_num)

/-- **First-moment Rademacher cotype `2` inequality on `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`).** Every finite
family `f : ι → Lp 𝕜 p μ` satisfies `√(∑ k, ‖f k‖ ^ 2) ≤ √6 * rademacherMomentKhintchine 1 f`. -/
theorem sqrt_sum_norm_sq_le_mul_rademacherMoment_one_Lp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p μ) :
    Real.sqrt (∑ k : ι, ‖f k‖ ^ 2) ≤ √6 * rademacherMomentKhintchine 1 f := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hq_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hlo := (rademacherMoment_one_lp_bounds_toReal hp_top f).1
  rw [khintchineUpperConst_of_le_two hq_le2, one_mul] at hlo
  have hsqrt6 : (√6 : ℝ) = √3 * √2 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hconst : 1 / √6 ≤ khintchineLowerConst p.toReal / √2 := by
    rw [hsqrt6, show (1 : ℝ) / (√3 * √2) = (1 / √3) / √2 by ring]
    exact div_le_div_of_nonneg_right (one_div_sqrt_three_le_khintchineLowerConst p.toReal)
      (Real.sqrt_nonneg 2)
  have hS_le :
      (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal ≤
        √6 * rademacherMomentKhintchine 1 f := by
    have hstep := (mul_le_mul_of_nonneg_right hconst ENNReal.toReal_nonneg).trans hlo
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), mul_comm] at hstep
    exact hstep
  exact (sqrt_sum_norm_sq_le_eLpNorm_sqrt_sum_sq hp2 f).trans hS_le

/-- Power-form of the first-moment Rademacher cotype `2` inequality on `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`). -/
theorem rpow_half_sum_norm_sq_le_mul_rademacherMoment_one_Lp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p μ) :
    (∑ k : ι, ‖f k‖ ^ 2) ^ (1 / 2 : ℝ) ≤ √6 * rademacherMomentKhintchine 1 f := by
  rw [← Real.sqrt_eq_rpow]
  exact sqrt_sum_norm_sq_le_mul_rademacherMoment_one_Lp hp2 f

/-- `PiLp 2`-norm form of the first-moment Rademacher cotype `2` inequality on `Lp 𝕜 p μ`
(`1 ≤ p ≤ 2`). -/
theorem norm_toLp_two_le_mul_rademacherMoment_one_Lp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp2 : p ≤ 2) (f : ι → Lp 𝕜 p μ) :
    ‖WithLp.toLp 2 f‖ ≤ √6 * rademacherMomentKhintchine 1 f := by
  rw [PiLp.norm_eq_of_L2]
  exact sqrt_sum_norm_sq_le_mul_rademacherMoment_one_Lp hp2 f

/-- **Canonical Rademacher cotype `2` of `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`).** For every measure space
`(α, μ)` and every exponent `1 ≤ p ≤ 2`, `Lp 𝕜 p μ` has Rademacher cotype `2` with constant
`√3`. -/
theorem hasCotype_Lp_two (hp2 : p ≤ 2) :
    HasCotype (Lp 𝕜 p μ) 2 (Real.toNNReal √3) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  rw [hasCotype_iff]
  intro n f
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 3)]
  have hlo_e := (rademacherMoment_lp_bounds_eLpNorm hp_top f).1
  have hlo : khintchineLowerConst p.toReal *
      (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal ≤
        rademacherMomentKhintchine p.toReal f := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo_e
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (khintchineLowerConst_pos _).le,
      ENNReal.toReal_ofReal (rademacherMoment_nonneg_khintchine _ _)] at h
  have hS_le :
      (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal ≤
        √3 * rademacherMomentKhintchine p.toReal f := by
    have hstep := (mul_le_mul_of_nonneg_right
      (one_div_sqrt_three_le_khintchineLowerConst p.toReal) ENNReal.toReal_nonneg).trans hlo
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), mul_comm] at hstep
    exact hstep
  have hRp_le : rademacherMomentKhintchine p.toReal f ≤ rademacherSecondMoment f := by
    rw [← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono hq_pos hq_le2 f
  calc ‖WithLp.toLp 2 f‖
      = Real.sqrt (∑ k : Fin n, ‖f k‖ ^ 2) := PiLp.norm_eq_of_L2 (WithLp.toLp 2 f)
    _ ≤ (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal :=
        sqrt_sum_norm_sq_le_eLpNorm_sqrt_sum_sq hp2 f
    _ ≤ √3 * rademacherMomentKhintchine p.toReal f := hS_le
    _ ≤ √3 * rademacherSecondMoment f :=
        mul_le_mul_of_nonneg_left hRp_le (Real.sqrt_nonneg 3)

/-! ### Section 3: Rademacher type `p` (`1 ≤ p ≤ 2`) and cotype `p` (`2 ≤ p < ∞`) of `Lp 𝕜 p μ` -/

/-- **Rademacher type `p` of `Lp 𝕜 p μ` (`1 ≤ p ≤ 2`).** For every measure space `(α, μ)` and every
exponent `1 ≤ p ≤ 2`, `Lp 𝕜 p μ` has Rademacher type `p` with sharp constant `1`. -/
theorem hasType_Lp (hp2 : p ≤ 2) : HasType (Lp 𝕜 p μ) p 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  set q : ℝ := p.toReal
  have hq_ge1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hq_le2 : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  set s : ℝ := 2 / q
  have hs_ge1 : 1 ≤ s := (one_le_div hq_pos).2 hq_le2
  rw [hasType_iff]
  intro n f
  rw [NNReal.coe_one, one_mul]
  set N : ℝ := (Fintype.card (Fin n → ℤˣ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set g : (Fin n → ℤˣ) → α → ℝ := fun ε x ↦ ‖∑ k : Fin n, ε k • (f k : α → 𝕜) x‖ ^ q
  have hg_nn (ε : Fin n → ℤˣ) (x : α) : 0 ≤ g ε x := Real.rpow_nonneg (norm_nonneg _) q
  have hg_ae (ε : Fin n → ℤˣ) :
      (fun x ↦ ‖((∑ k : Fin n, ε k • f k : Lp 𝕜 p μ) : α → 𝕜) x‖ ^ q) =ᵐ[μ] g ε := by
    filter_upwards [coeFn_sum_units_smul_Lp ε f] with x hx
    dsimp [g]
    rw [hx]
  have hg_int (ε : Fin n → ℤˣ) : Integrable (g ε) μ :=
    ((Lp.memLp (∑ k : Fin n, ε k • f k)).integrable_norm_rpow hp0 hp_top).congr (hg_ae ε)
  have hg_integral (ε : Fin n → ℤˣ) : ∫ x, g ε x ∂μ = ‖∑ k : Fin n, ε k • f k‖ ^ q := by
    rw [← integral_congr_ae (hg_ae ε),
      integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (Lp.memLp _), ← Lp.norm_def]
  set S_fun : α → ℝ := fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)
  have hS_eq (x : α) : (∑ ε : Fin n → ℤˣ, g ε x ^ s) ^ (1 / s) =
      N ^ (q / 2) * ‖S_fun x‖ ^ q := by
    have hsum : ∑ ε : Fin n → ℤˣ, g ε x ^ s = N * (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2) := by
      have h1 : ∑ ε : Fin n → ℤˣ, g ε x ^ s =
          ∑ ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • (f k : α → 𝕜) x‖ ^ 2 :=
        sum_congr rfl fun ε _ ↦ by
          dsimp [g, s]
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hq_pos.ne', Real.rpow_two]
      rw [h1]
      have hR2 : (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • (f k : α → 𝕜) x‖ ^ 2) =
          ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2 := by
        rw [← rademacherSecondMoment_sq (fun k ↦ (f k : α → 𝕜) x),
          rademacherSecondMoment_eq_norm_toLp_two 𝕜, PiLp.norm_sq_eq_of_L2]
      rw [Fintype.expect_eq_sum_div_card] at hR2
      have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = N := rfl
      rw [hcard, div_eq_iff hN_pos.ne'] at hR2
      linarith [hR2]
    rw [hsum, show 1 / s = q / 2 by dsimp [s]; field_simp [hq_pos.ne'],
      Real.mul_rpow hN_pos.le (sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    change (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2) ^ (q / 2) =
      Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2) ^ q
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
  have hS_int : Integrable (fun x ↦ (∑ ε : Fin n → ℤˣ, g ε x ^ s) ^ (1 / s)) μ :=
    (((memLp_sqrt_sum_sq f).integrable_norm_rpow hp0 hp_top).const_mul (N ^ (q / 2))).congr
      (Filter.Eventually.of_forall fun x ↦ (hS_eq x).symm)
  have hmink := integral_minkowski_le hs_ge1 g hg_nn hg_int hS_int
  have hlhs : (∑ ε : Fin n → ℤˣ, (∫ x, g ε x ∂μ) ^ s) ^ (1 / s) =
      N ^ (q / 2) * rademacherSecondMoment f ^ q := by
    have hsum : ∑ ε : Fin n → ℤˣ, (∫ x, g ε x ∂μ) ^ s = N * rademacherSecondMoment f ^ 2 := by
      have h1 : ∑ ε : Fin n → ℤˣ, (∫ x, g ε x ∂μ) ^ s =
          ∑ ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • f k‖ ^ 2 :=
        sum_congr rfl fun ε _ ↦ by
          rw [hg_integral ε]
          dsimp [s]
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hq_pos.ne', Real.rpow_two]
      rw [h1]
      have hR2 := rademacherSecondMoment_sq f
      rw [Fintype.expect_eq_sum_div_card] at hR2
      have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = N := rfl
      rw [hcard, eq_div_iff hN_pos.ne'] at hR2
      linarith [hR2]
    rw [hsum, show 1 / s = q / 2 by dsimp [s]; field_simp [hq_pos.ne'],
      Real.mul_rpow hN_pos.le (sq_nonneg _),
      ← Real.rpow_two, ← Real.rpow_mul (rademacherSecondMoment_nonneg f),
      mul_div_cancel₀ q two_ne_zero]
  have hrhs : ∫ x, (∑ ε : Fin n → ℤˣ, g ε x ^ s) ^ (1 / s) ∂μ =
      N ^ (q / 2) * (eLpNorm S_fun p μ).toReal ^ q := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hS_eq), integral_const_mul,
      integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (memLp_sqrt_sum_sq f)]
  rw [hlhs, hrhs] at hmink
  have hR2_le_S : rademacherSecondMoment f ^ q ≤ (eLpNorm S_fun p μ).toReal ^ q :=
    le_of_mul_le_mul_left hmink (Real.rpow_pos_of_pos hN_pos (q / 2))
  have hS_le_lp : (eLpNorm S_fun p μ).toReal ^ q ≤ ‖WithLp.toLp p f‖ ^ q := by
    rw [← integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (memLp_sqrt_sum_sq f)]
    have hpt (x : α) : ‖S_fun x‖ ^ q ≤ ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
      refine (rpow_sum_le_sum_rpow univ (fun _ _ ↦ sq_nonneg _) (by positivity)
        ((div_le_one two_pos).2 hq_le2)).trans_eq ?_
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ q two_ne_zero]
    have hint_sum : Integrable (fun x ↦ ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q) μ :=
      integrable_finsetSum univ fun k _ ↦ (Lp.memLp (f k)).integrable_norm_rpow hp0 hp_top
    calc ∫ x, ‖S_fun x‖ ^ q ∂μ
        ≤ ∫ x, ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q ∂μ :=
          integral_mono ((memLp_sqrt_sum_sq f).integrable_norm_rpow hp0 hp_top) hint_sum hpt
      _ = ∑ k : Fin n, ∫ x, ‖(f k : α → 𝕜) x‖ ^ q ∂μ :=
          integral_finsetSum univ fun k _ ↦ (Lp.memLp (f k)).integrable_norm_rpow hp0 hp_top
      _ = ∑ k : Fin n, ‖f k‖ ^ q := sum_congr rfl fun k _ ↦ by
          rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (Lp.memLp (f k)), ← Lp.norm_def]
      _ = ‖WithLp.toLp p f‖ ^ q := by
          rw [PiLp.norm_eq_sum hq_pos,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  exact (Real.rpow_le_rpow_iff (rademacherSecondMoment_nonneg f) (PiLp.norm_nonneg' _) hq_pos).1
    (hR2_le_S.trans hS_le_lp)

/-- **Rademacher cotype `p` of `Lp 𝕜 p μ` (`2 ≤ p < ∞`).** For every measure space `(α, μ)` and
every finite exponent `2 ≤ p < ∞`, `Lp 𝕜 p μ` has Rademacher cotype `p` with constant
`khintchineUpperConst p.toReal`. -/
theorem hasCotype_Lp (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    HasCotype (Lp 𝕜 p μ) p (Real.toNNReal (khintchineUpperConst p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set q : ℝ := p.toReal
  have hq_ge2 : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp2
  have hq_ge1 : 1 ≤ q := one_le_two.trans hq_ge2
  have hq_pos : 0 < q := two_pos.trans_le hq_ge2
  rw [hasCotype_iff]
  intro n f
  rw [Real.coe_toNNReal _ (khintchineUpperConst_pos q).le]
  set S_fun : α → ℝ := fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)
  have hlp_le_S : ‖WithLp.toLp p f‖ ≤ (eLpNorm S_fun p μ).toReal := by
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _) ENNReal.toReal_nonneg hq_pos).1 ?_
    rw [← integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (memLp_sqrt_sum_sq f)]
    have hpt (x : α) : ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q ≤ ‖S_fun x‖ ^ q := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
      refine (sum_congr rfl fun k _ ↦ ?_).trans_le
        (sum_rpow_le_rpow_sum univ (fun _ _ ↦ sq_nonneg _) ((one_le_div two_pos).2 hq_ge2))
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ q two_ne_zero]
    have hint_sum : Integrable (fun x ↦ ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q) μ :=
      integrable_finsetSum univ fun k _ ↦ (Lp.memLp (f k)).integrable_norm_rpow hp0 hp_top
    calc ‖WithLp.toLp p f‖ ^ q
        = ∑ k : Fin n, ‖f k‖ ^ q := by
          rw [PiLp.norm_eq_sum hq_pos,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ = ∑ k : Fin n, ∫ x, ‖(f k : α → 𝕜) x‖ ^ q ∂μ := sum_congr rfl fun k _ ↦ by
          rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hp_top (Lp.memLp (f k)), ← Lp.norm_def]
      _ = ∫ x, ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ q ∂μ :=
          (integral_finsetSum univ fun k _ ↦
            (Lp.memLp (f k)).integrable_norm_rpow hp0 hp_top).symm
      _ ≤ ∫ x, ‖S_fun x‖ ^ q ∂μ :=
          integral_mono hint_sum ((memLp_sqrt_sum_sq f).integrable_norm_rpow hp0 hp_top) hpt
  have hS_le_Rp : (eLpNorm S_fun p μ).toReal ≤ rademacherMomentKhintchine q f := by
    have hlo_e := (rademacherMoment_lp_bounds_eLpNorm hp_top f).1
    rw [khintchineLowerConst_of_two_le hq_ge2, ENNReal.ofReal_one, one_mul] at hlo_e
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo_e
    rwa [ENNReal.toReal_ofReal (rademacherMoment_nonneg_khintchine q f)] at h
  have hRp_le_R2 :
      rademacherMomentKhintchine q f ≤ khintchineUpperConst q * rademacherSecondMoment f := by
    let : NormedSpace ℝ (Lp 𝕜 p μ) := .restrictScalars ℝ 𝕜 (Lp 𝕜 p μ)
    have hk := (kahane_rademacherMoment_bounds hq_ge1 f).2
    refine hk.trans_eq ?_
    congr 1
    rw [khintchineUpperConst_def]
    split_ifs with hq2
    · have hceil : ⌈q / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by linarith))
        (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
      rw [hceil]; norm_num
    · push Not at hq2
      have hm : (1 : ℝ) ≤ ⌈q / 2⌉₊ :=
        Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
      rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2 * (⌈q / 2⌉₊ : ℝ) - 1)]
  exact hlp_le_S.trans (hS_le_Rp.trans hRp_le_R2)

end LpTypeCotype

/-! ### Section 4: Sharpness obstructions and `[Nontrivial]` witnesses on `Lp ℝ p volume` -/

section RealVolumeWitnesses

private lemma volume_Ico_nat (k : ℕ) :
    (volume : Measure ℝ) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) = 1 := by
  rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]

private lemma volume_Ico_nat_ne_top (k : ℕ) :
    (volume : Measure ℝ) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≠ ∞ := by
  rw [volume_Ico_nat k]
  exact ENNReal.one_ne_top

private def unitIntervalInd (r : ℝ≥0∞) (k : ℕ) : Lp ℝ r (volume : Measure ℝ) :=
  indicatorConstLp r measurableSet_Ico (volume_Ico_nat_ne_top k) (1 : ℝ)

private lemma norm_unitIntervalInd {r : ℝ≥0∞} [Fact (1 ≤ r)] (k : ℕ) :
    ‖unitIntervalInd r k‖ = 1 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hpos : (volume : Measure ℝ) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≠ 0 := by
    rw [volume_Ico_nat k]; exact one_ne_zero
  rw [unitIntervalInd, norm_indicatorConstLp' hr0 hpos, norm_one, one_mul,
    measureReal_def, volume_Ico_nat k, ENNReal.toReal_one, Real.one_rpow]

private lemma norm_toLp_unitIntervalInd {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] (n : ℕ) :
    ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ unitIntervalInd r (i : ℕ))‖ =
      ((n : ℝ) + 1) ^ (p⁻¹).toReal := by
  have hnorm_i (i : Fin (n + 1)) : ‖unitIntervalInd r (i : ℕ)‖ = ‖(1 : ℝ)‖ := by
    rw [norm_unitIntervalInd, norm_one]
  have hcongr :
      ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ unitIntervalInd r (i : ℕ))‖ =
        ‖WithLp.toLp p (Function.const (Fin (n + 1)) (1 : ℝ))‖ :=
    le_antisymm (PiLp.norm_mono fun i ↦ (hnorm_i i).le) (PiLp.norm_mono fun i ↦ (hnorm_i i).ge)
  rw [hcongr, PiLp.norm_toLp_const', norm_one, mul_one, Fintype.card_fin, one_div]
  norm_cast

private lemma rademacherSecondMoment_unitIntervalInd {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (n : ℕ) :
    rademacherSecondMoment (fun i : Fin (n + 1) ↦ unitIntervalInd r (i : ℕ)) =
      ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hdisj : Pairwise fun i j : Fin (n + 1) ↦
      Disjoint (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1))
        (Set.Ico ((j : ℕ) : ℝ) (((j : ℕ) : ℝ) + 1)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast (hxi.1.trans_lt hxj.2)
    have h2 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast (hxj.1.trans_lt hxi.2)
    exact hij (Fin.ext (by omega))
  have hnorm_sum (ε : Fin (n + 1) → ℤˣ) :
      ‖∑ i : Fin (n + 1), ε i • unitIntervalInd r (i : ℕ)‖ = ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
    set g : Lp ℝ r (volume : Measure ℝ) := ∑ i : Fin (n + 1), ε i • unitIntervalInd r (i : ℕ)
    have hae : (fun x : ℝ ↦ ‖(g : ℝ → ℝ) x‖ ^ r.toReal) =ᵐ[volume]
        fun x ↦ ∑ i : Fin (n + 1),
          (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hind (i : Fin (n + 1)) :
          ⇑(unitIntervalInd r (i : ℕ)) =ᵐ[volume]
            (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) :=
        indicatorConstLp_coeFn
      filter_upwards [coeFn_sum_units_smul_Lp ε (fun i ↦ unitIntervalInd r (i : ℕ)),
        ae_all_iff.2 hind] with x hx hix
      rw [hx]
      have hrewrite :
          ∑ i : Fin (n + 1), ε i • (unitIntervalInd r (i : ℕ) : ℝ → ℝ) x =
            ∑ i : Fin (n + 1),
              ε i • (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x :=
        sum_congr rfl fun i _ ↦ by rw [hix i]
      rw [hrewrite]
      by_cases hex : ∃ i₀ : Fin (n + 1), x ∈ Set.Ico ((i₀ : ℕ) : ℝ) (((i₀ : ℕ) : ℝ) + 1)
      · obtain ⟨i₀, hi₀⟩ := hex
        have hnot (j : Fin (n + 1)) (hj : j ≠ i₀) :
            x ∉ Set.Ico ((j : ℕ) : ℝ) (((j : ℕ) : ℝ) + 1) :=
          fun hxj ↦ Set.disjoint_left.1 (hdisj hj) hxj hi₀
        have hl : (∑ i : Fin (n + 1),
            ε i • (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x) =
              (ε i₀ : ℝ) := by
          rw [sum_eq_single i₀]
          · rw [Set.indicator_of_mem hi₀, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul,
              mul_one]
          · intro j _ hj; rw [Set.indicator_of_notMem (hnot j hj), smul_zero]
          · intro h; exact (h (mem_univ i₀)).elim
        have hr_sum : (∑ i : Fin (n + 1),
            (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
          rw [sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀ _
          · intro j _ hj; exact Set.indicator_of_notMem (hnot j hj) _
          · intro h; exact (h (mem_univ i₀)).elim
        rw [hl, hr_sum]
        rcases Int.units_eq_one_or (ε i₀) with hε | hε <;> simp [hε]
      · push Not at hex
        have hl : (∑ i : Fin (n + 1),
            ε i • (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x) =
              0 :=
          sum_eq_zero fun i _ ↦ by rw [Set.indicator_of_notMem (hex i), smul_zero]
        have hr_sum : (∑ i : Fin (n + 1),
            (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
          sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
        rw [hl, hr_sum, norm_zero, Real.zero_rpow hr_pos.ne']
    have hpow : ‖g‖ ^ r.toReal = (n : ℝ) + 1 := by
      rw [Lp.norm_def, ← integral_norm_rpow_eq_eLpNorm_toReal_rpow hr0 hr (Lp.memLp g),
        integral_congr_ae hae,
        integral_finsetSum (univ : Finset (Fin (n + 1))) fun i _ ↦
          (integrableOn_const (volume_Ico_nat_ne_top (i : ℕ))).integrable_indicator
            measurableSet_Ico]
      have hterm (i : Fin (n + 1)) :
          ∫ x : ℝ, (Set.Ico ((i : ℕ) : ℝ) (((i : ℕ) : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x
            ∂volume = 1 := by
        rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
          measureReal_def, volume_Ico_nat (i : ℕ), ENNReal.toReal_one]
      simp_rw [hterm]
      simp [Nat.cast_add]
    rw [ENNReal.toReal_inv, ← one_div, ← hpow, ← Real.rpow_mul (norm_nonneg g),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  rw [rademacherSecondMoment_def]
  simp_rw [hnorm_sum]
  rw [expect_const univ_nonempty, Real.sqrt_sq (by positivity)]

/-- For every `1 ≤ p`, the Lebesgue space `Lp ℝ p (volume : Measure ℝ)` is nontrivial, witnessed
by the indicator function of `[0, 1)`. -/
theorem nontrivial_Lp_real_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Nontrivial (Lp ℝ p (volume : Measure ℝ)) := by
  refine ⟨⟨unitIntervalInd p 0, 0, fun h ↦ ?_⟩⟩
  have hnorm := congrArg norm h
  rw [norm_unitIntervalInd, norm_zero] at hnorm
  exact one_ne_zero hnorm

/-- Positive `[Nontrivial]` witness: for `1 ≤ p ≤ 2`, `Lp ℝ p (volume : Measure ℝ)` has Rademacher
cotype `2` with constant `√3`. -/
theorem hasCotype_Lp_two_real_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    HasCotype (Lp ℝ p (volume : Measure ℝ)) 2 (Real.toNNReal √3) :=
  hasCotype_Lp_two hp2

/-- Positive `[Nontrivial]` witness: for `1 ≤ p ≤ 2`, `Lp ℝ p (volume : Measure ℝ)` has Rademacher
type `p` with constant `1`. -/
theorem hasType_Lp_real_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    HasType (Lp ℝ p (volume : Measure ℝ)) p 1 :=
  hasType_Lp hp2

/-- **Sharpness of Rademacher cotype on `Lp ℝ r (volume : Measure ℝ)`.** For `1 ≤ r < ∞` and
`1 ≤ q`, if `Lp ℝ r (volume : Measure ℝ)` has Rademacher cotype `q` with constant `C`, then
`r ≤ q`. -/
theorem HasCotype.le_of_Lp_real_volume {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] {C : ℝ≥0}
    (hr : r ≠ ∞) (h : HasCotype (Lp ℝ r (volume : Measure ℝ)) q C) : r ≤ q := by
  have key : (q⁻¹).toReal ≤ (r⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := hasCotype_iff.1 h (n + 1) (fun i ↦ unitIntervalInd r (i : ℕ))
      rwa [rademacherSecondMoment_unitIntervalInd hr n, norm_toLp_unitIntervalInd n] at hn
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hq_inv : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hq_inv, ← ENNReal.ofReal_toReal hr_inv]
  exact ENNReal.ofReal_le_ofReal key

/-- **Sharpness of Rademacher type on `Lp ℝ r (volume : Measure ℝ)`.** For `1 ≤ r < ∞` and
`1 ≤ p`, if `Lp ℝ r (volume : Measure ℝ)` has Rademacher type `p` with constant `C`, then
`p ≤ r`. -/
theorem HasType.le_of_Lp_real_volume {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] {C : ℝ≥0}
    (hr : r ≠ ∞) (h : HasType (Lp ℝ r (volume : Measure ℝ)) p C) : p ≤ r := by
  have key : (r⁻¹).toReal ≤ (p⁻¹).toReal :=
    le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := hasType_iff.1 h (n + 1) (fun i ↦ unitIntervalInd r (i : ℕ))
      rwa [rademacherSecondMoment_unitIntervalInd hr n, norm_toLp_unitIntervalInd n] at hn
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp_inv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hr_inv, ← ENNReal.ofReal_toReal hp_inv]
  exact ENNReal.ofReal_le_ofReal key

/-- **Negative sharpness witness:** for every finite exponent `2 < p < ∞`, the Lebesgue space
`Lp ℝ p (volume : Measure ℝ)` does not have Rademacher cotype `2` for any constant `C`. -/
theorem not_hasCotype_Lp_two_real_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp_top : p ≠ ∞)
    (C : ℝ≥0) : ¬ HasCotype (Lp ℝ p (volume : Measure ℝ)) 2 C := fun h ↦
  not_le_of_gt hp2 (h.le_of_Lp_real_volume hp_top)

/-- **Negative sharpness witness:** for every exponent `1 ≤ p < 2`, the Lebesgue space
`Lp ℝ p (volume : Measure ℝ)` does not have Rademacher type `2` for any constant `C`. -/
theorem not_hasType_Lp_two_real_volume {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p < 2) (C : ℝ≥0) :
    ¬ HasType (Lp ℝ p (volume : Measure ℝ)) 2 C := fun h ↦
  not_le_of_gt hp2 (h.le_of_Lp_real_volume (ne_top_of_lt (hp2.trans_le le_top)))

end RealVolumeWitnesses

end TauCeti

end
