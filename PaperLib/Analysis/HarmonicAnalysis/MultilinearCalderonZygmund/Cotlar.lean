module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.WeakType
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.MaximalFunction
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.Interpolation.MultilinearWeighted
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multilinear Cotlar's Inequality

Pure-proof under standard Lean axioms of the multilinear Cotlar inequality controlling the maximal
truncated `m`-linear
Calderón–Zygmund operator `multilinearMaximalCZ K f` pointwise by the `r`-maximal function of `T f`
plus `(A + B)` times the multilinear Hardy–Littlewood maximal function
`TauCeti.multilinearMaximalFunction volume f`.

## Main declarations

* `MeasureTheory.IsMultilinearCZKernel.norm_sub_le_radialDecay`: `m`-step coordinatewise telescope
  from `z₁ - w` to `z₂ - w` turning the multilinear Hölder smoothness condition into a radial-decay
  bound against `(1 + (⨆ k, ‖z₁ - w k‖) / δ) ^ (-(m * n + ε₀))`.
* `MeasureTheory.IsMultilinearCalderonZygmundOp.ae_eq_multilinearTruncatedCZ_of_vanish_ball`:
  on `ball c₀ R₀`, if at least one coordinate of `g` vanishes on `ball c₀ R₁` (`0 < ε < R₁ - R₀`),
  then `T g z = multilinearTruncatedCZ K ε g z` for a.e. `z ∈ ball c₀ R₀`.
* `MeasureTheory.IsMultilinearCalderonZygmundOp.exists_multilinearMaximalCZ_le`: multilinear
  Cotlar inequality giving uniform pointwise domination for every `r > 0` and every `x : E`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

section KernelDifferenceAndOffSupport

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`m`-step kernel difference radial-decay bound**: for `IsMultilinearCZKernel K A ε₀`,
`0 < δ`, `‖z₁ - z₂‖ ≤ δ`, and any `w : Fin m → E` with some `k₀` satisfying
`4 * δ ≤ ‖z₁ - w k₀‖`, telescoping one coordinate at a time yields
`‖K (z₁ - w) - K (z₂ - w)‖ ≤ m * 2 ^ (m * n + ε₀) * A * δ ^ (-(m * n)) *
  (1 + (⨆ k, ‖z₁ - w k‖) / δ) ^ (-(m * n + ε₀))`. -/
theorem IsMultilinearCZKernel.norm_sub_le_radialDecay
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀) {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : E}
    (hz : ‖z₁ - z₂‖ ≤ δ) {w : Fin m → E} (hw : ∃ k₀ : Fin m, 4 * δ ≤ ‖z₁ - w k₀‖) :
    ‖K (WithLp.toLp 2 fun k ↦ z₁ - w k) - K (WithLp.toLp 2 fun k ↦ z₂ - w k)‖ ≤
      (m : ℝ) * (2 : ℝ) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀) * (A : ℝ) *
        (δ ^ (-((m * Module.finrank ℝ E : ℝ))) *
          (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-((m * Module.finrank ℝ E : ℝ) + ε₀))) := by
  obtain ⟨k₀, hk₀⟩ := hw
  have : Nonempty (Fin m) := ⟨k₀⟩
  have hε₀ : 0 < ε₀ := hK.1
  set n := Module.finrank ℝ E
  set p : ℝ := (m * n : ℝ) + ε₀
  have hp_pos : 0 < p := by positivity
  -- Define intermediate tuples `y l` switching coordinates `< l` from `z₁ - w k` to `z₂ - w k`
  let y : ℕ → PiLp 2 (fun _ : Fin m ↦ E) := fun l ↦
    WithLp.toLp 2 fun k : Fin m ↦ if k.1 < l then z₂ - w k else z₁ - w k
  have hy0 : y 0 = WithLp.toLp 2 fun k ↦ z₁ - w k := by ext k; simp [y]
  have hym : y m = WithLp.toLp 2 fun k ↦ z₂ - w k := by ext k; simp [y, Fin.is_lt]
  have hsup_nn : 0 ≤ ⨆ k : Fin m, ‖z₁ - w k‖ :=
    le_ciSup_of_le (Set.finite_range _).bddAbove k₀ (norm_nonneg _)
  -- Step bound for each `l < m`
  have hstep : ∀ l : ℕ, (hl : l < m) →
      ‖K (y l) - K (y (l + 1))‖ ≤
        (2 : ℝ) ^ p * (A : ℝ) *
          (δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-p)) := fun l hl ↦ by
    let j : Fin m := ⟨l, hl⟩
    have hy_upd : WithLp.toLp 2 (Function.update (y l).ofLp j (z₂ - w j)) = y (l + 1) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [y, j]
      · have hne : k.1 ≠ l := Fin.val_ne_of_ne hkj
        have hiff : k.1 < l + 1 ↔ k.1 < l := by omega
        simp [y, hkj, hiff]
    have hy_j : (y l) j = z₁ - w j := by simp [y, j]
    have hdiff_j : (y l) j - (z₂ - w j) = z₁ - z₂ := by rw [hy_j]; abel
    have hyk_lo : ∀ k : Fin m, ‖z₁ - w k‖ - δ ≤ ‖(y l) k‖ := fun k ↦ by
      dsimp [y]; split_ifs
      · have htri : ‖z₁ - w k‖ ≤ ‖z₂ - w k‖ + ‖z₁ - z₂‖ := by
          simpa [sub_add_sub_cancel] using
            (norm_add_le (z₁ - z₂) (z₂ - w k)).trans_eq (add_comm _ _)
        linarith
      · linarith
    have hyk0_lo : 3 * δ ≤ ‖(y l) k₀‖ := by linarith [hyk_lo k₀]
    have hyl_ne : y l ≠ 0 := fun h0 ↦ by
      have : (y l) k₀ = 0 := by simp [h0]
      rw [this, norm_zero] at hyk0_lo; linarith
    have h2y : ∃ k : Fin m, 2 * ‖(y l) j - (z₂ - w j)‖ ≤ ‖(y l) k‖ :=
      ⟨k₀, by rw [hdiff_j]; linarith⟩
    have hsm := hK.2.2.2 j (y l) (z₂ - w j) hyl_ne h2y
    rw [hy_upd, hdiff_j] at hsm
    -- Lower bound `(δ + ⨆ k, ‖z₁ - w k‖) / 2 ≤ ∑ k, ‖(y l) k‖`
    have hsum_lo : (δ + ⨆ k : Fin m, ‖z₁ - w k‖) / 2 ≤ ∑ k : Fin m, ‖(y l) k‖ := by
      have hsup_le : ⨆ k : Fin m, ‖z₁ - w k‖ ≤ ∑ k : Fin m, ‖(y l) k‖ + δ := by
        refine ciSup_le fun k ↦ ?_
        have h1 := hyk_lo k
        have h2 : ‖(y l) k‖ ≤ ∑ i : Fin m, ‖(y l) i‖ :=
          Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ k)
        linarith
      have h3 : 3 * δ ≤ ∑ k : Fin m, ‖(y l) k‖ :=
        hyk0_lo.trans (Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ k₀))
      linarith
    have hbase_pos : 0 < δ + ⨆ k : Fin m, ‖z₁ - w k‖ := add_pos_of_pos_of_nonneg hδ hsup_nn
    have hsum_pos : 0 < ∑ k : Fin m, ‖(y l) k‖ := lt_of_lt_of_le (half_pos hbase_pos) hsum_lo
    have hden : (∑ k : Fin m, ‖(y l) k‖) ^ (-p) ≤
        (2 : ℝ) ^ p * (δ + ⨆ k : Fin m, ‖z₁ - w k‖) ^ (-p) := by
      calc (∑ k : Fin m, ‖(y l) k‖) ^ (-p)
          ≤ ((δ + ⨆ k : Fin m, ‖z₁ - w k‖) / 2) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hbase_pos) hsum_lo (by linarith)
        _ = (2 : ℝ) ^ p * (δ + ⨆ k : Fin m, ‖z₁ - w k‖) ^ (-p) := by
            rw [div_eq_mul_inv, Real.mul_rpow hbase_pos.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    have hfactor : δ ^ ε₀ * (δ + ⨆ k : Fin m, ‖z₁ - w k‖) ^ (-p) =
        δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-p) := by
      have hrew : δ + ⨆ k : Fin m, ‖z₁ - w k‖ = δ * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) := by
        field_simp
      rw [hrew, Real.mul_rpow hδ.le (by positivity), ← mul_assoc, ← Real.rpow_add hδ]
      congr 2; dsimp [p]; ring
    calc ‖K (y l) - K (y (l + 1))‖
        ≤ (A : ℝ) * ‖z₁ - z₂‖ ^ ε₀ / (∑ k : Fin m, ‖(y l) k‖) ^ p := hsm
      _ = (A : ℝ) * ‖z₁ - z₂‖ ^ ε₀ * (∑ k : Fin m, ‖(y l) k‖) ^ (-p) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le]
      _ ≤ (A : ℝ) * δ ^ ε₀ * ((2 : ℝ) ^ p * (δ + ⨆ k : Fin m, ‖z₁ - w k‖) ^ (-p)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hε₀.le) A.coe_nonneg)
            hden (by positivity) (by positivity)
      _ = (2 : ℝ) ^ p * (A : ℝ) * (δ ^ ε₀ * (δ + ⨆ k : Fin m, ‖z₁ - w k‖) ^ (-p)) := by ring
      _ = _ := by rw [hfactor]
  have htel : K (y 0) - K (y m) = ∑ l ∈ Finset.range m, (K (y l) - K (y (l + 1))) :=
    (Finset.sum_range_sub' (fun l ↦ K (y l)) m).symm
  rw [← hy0, ← hym, htel]
  calc ‖∑ l ∈ Finset.range m, (K (y l) - K (y (l + 1)))‖
      ≤ ∑ l ∈ Finset.range m, ‖K (y l) - K (y (l + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range m, (2 : ℝ) ^ p * (A : ℝ) *
          (δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-p)) :=
        Finset.sum_le_sum fun l hl ↦ hstep l (Finset.mem_range.mp hl)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma kernel_prod_eq_zero_of_not_lt {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {g : Fin m → E → ℂ} {c₀ z : E} {R₀ R₁ ε : ℝ} (hε : ε < R₁ - R₀)
    (hz : z ∈ ball c₀ R₀) {j₀ : Fin m} (hvan : ∀ u ∈ ball c₀ R₁, g j₀ u = 0)
    {y : PiLp 2 (fun _ : Fin m ↦ E)} (hy : ¬ ε < ‖y‖) :
    K y * ∏ j : Fin m, g j (z - y j) = 0 := by
  have hzy : z - y j₀ ∈ ball c₀ R₁ := by
    rw [mem_ball, dist_eq_norm]
    have htri : ‖z - y j₀ - c₀‖ ≤ ‖z - c₀‖ + ‖y j₀‖ := by
      calc ‖z - y j₀ - c₀‖ = ‖(z - c₀) - y j₀‖ := by congr 1; abel
        _ ≤ ‖z - c₀‖ + ‖y j₀‖ := norm_sub_le _ _
    have hy0 : ‖y j₀‖ ≤ ‖y‖ := PiLp.norm_apply_le y j₀
    have hz0 : ‖z - c₀‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hz
    linarith
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hvan (z - y j₀) hzy), mul_zero]

/-- Off-support identification with `multilinearTruncatedCZ`: if `g j ∈ L_c^∞(E)` for all `j` and
some coordinate `g j₀` vanishes identically on `ball c₀ R₁`, then for `0 ≤ ε < R₁ - R₀` and a.e.
`z ∈ ball c₀ R₀`, `T g z = multilinearTruncatedCZ K ε g z`. -/
theorem IsMultilinearCalderonZygmundOp.ae_eq_multilinearTruncatedCZ_of_vanish_ball
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {g : Fin m → E → ℂ} (hg : ∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {c₀ : E} {R₀ R₁ ε : ℝ} (hεpos : 0 ≤ ε) (hε : ε < R₁ - R₀)
    {j₀ : Fin m} (hvan : ∀ u ∈ ball c₀ R₁, g j₀ u = 0) :
    ∀ᵐ z : E ∂volume, z ∈ ball c₀ R₀ → T g z = multilinearTruncatedCZ K ε g z := by
  have htsupp : tsupport (g j₀) ⊆ (ball c₀ R₁)ᶜ :=
    closure_minimal (fun u hu hm ↦ hu (hvan u hm)) isOpen_ball.isClosed_compl
  filter_upwards [hT.2.2.2.2.2.2.1 g hg] with z hz_rep hz
  have hR_lt : R₀ < R₁ := by linarith
  have hz_not : z ∉ ⋂ j : Fin m, tsupport (g j) := fun hmem ↦
    htsupp (mem_iInter.mp hmem j₀) (mem_ball.mpr ((mem_ball.mp hz).trans hR_lt))
  rw [hz_rep hz_not, multilinearTruncatedCZ_def, ← integral_indicator
    (measurableSet_lt measurable_const continuous_norm.measurable)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : ε < ‖y‖
  · symm; exact indicator_of_mem (show y ∈ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy)
      (fun y ↦ K y * ∏ j : Fin m, g j (z - y j))
  · rw [indicator_of_notMem (show y ∉ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy)]
    dsimp only; exact kernel_prod_eq_zero_of_not_lt hε hz hvan hy

/-- Change of variables `y ↦ (z - w_k)` for `multilinearTruncatedCZ K ε g z` when some coordinate
`g j₀` vanishes on `ball c₀ R₁` (`z ∈ ball c₀ R₀`, `ε < R₁ - R₀`). -/
theorem multilinearTruncatedCZ_eq_integral_pi_of_vanish_ball
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {g : Fin m → E → ℂ}
    {c₀ z : E} {R₀ R₁ ε : ℝ} (hε : ε < R₁ - R₀) (hz : z ∈ ball c₀ R₀)
    {j₀ : Fin m} (hvan : ∀ u ∈ ball c₀ R₁, g j₀ u = 0) :
    multilinearTruncatedCZ K ε g z =
      ∫ w : Fin m → E, K (WithLp.toLp 2 fun k ↦ z - w k) * ∏ k : Fin m, g k (w k) := by
  have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → E)) volume
      (volume : Measure (PiLp 2 (fun _ : Fin m ↦ E))) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin m ↦ E)).symm
  have hmp_shift : MeasurePreserving (fun w : Fin m → E ↦ fun k ↦ z - w k) volume volume :=
    volume_preserving_pi fun _ ↦ by
      convert (measurePreserving_add_left (volume : Measure E) z).comp
        (Measure.measurePreserving_neg (volume : Measure E)) using 1
      ext y; simp [sub_eq_add_neg]
  rw [multilinearTruncatedCZ_def, ← integral_indicator
    (measurableSet_lt measurable_const continuous_norm.measurable)]
  have hind : (∫ y : PiLp 2 (fun _ : Fin m ↦ E),
        ({y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}).indicator
          (fun y ↦ K y * ∏ j : Fin m, g j (z - y j)) y) =
      ∫ y : PiLp 2 (fun _ : Fin m ↦ E), K y * ∏ j : Fin m, g j (z - y j) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : ε < ‖y‖
    · exact indicator_of_mem (show y ∈ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy) _
    · rw [indicator_of_notMem (show y ∉ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy)]
      exact (kernel_prod_eq_zero_of_not_lt hε hz hvan hy).symm
  rw [hind, ← hmp_toLp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → E)).measurableEmbedding,
    ← hmp_shift.integral_comp (MeasurableEquiv.piCongrRight
      fun _ : Fin m ↦ (Homeomorph.subLeft z).toMeasurableEquiv).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp [sub_sub_cancel]

/-- Integrability of `w ↦ K (z - w) * ∏ k, g k (w k)` on `Fin m → E` when some coordinate `g j₀`
vanishes on `ball c₀ R₁` (`z ∈ ball c₀ R₀`, `0 < R₁ - R₀`). -/
theorem integrable_kernel_prod_of_vanish_ball
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀) {g : Fin m → E → ℂ}
    (hg : ∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {c₀ z : E} {R₀ R₁ : ℝ} (hR : R₀ < R₁) (hz : z ∈ ball c₀ R₀)
    {j₀ : Fin m} (hvan : ∀ u ∈ ball c₀ R₁, g j₀ u = 0) :
    Integrable (fun w : Fin m → E ↦
      K (WithLp.toLp 2 fun k ↦ z - w k) * ∏ k : Fin m, g k (w k)) volume := by
  have hε_pos : 0 < (R₁ - R₀) / 2 := half_pos (sub_pos.mpr hR)
  have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → E)) volume
      (volume : Measure (PiLp 2 (fun _ : Fin m ↦ E))) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin m ↦ E)).symm
  have hmp_shift : MeasurePreserving (fun w : Fin m → E ↦ fun k ↦ z - w k) volume volume :=
    volume_preserving_pi fun _ ↦ by
      convert (measurePreserving_add_left (volume : Measure E) z).comp
        (Measure.measurePreserving_neg (volume : Measure E)) using 1
      ext y; simp [sub_eq_add_neg]
  have hint_ind : Integrable
      (fun y : PiLp 2 (fun _ : Fin m ↦ E) ↦ K y * ∏ k : Fin m, g k (z - y k)) volume := by
    have h1 := (integrableOn_multilinearTruncatedCZ hK hε_pos hg z).integrable_indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)
    refine h1.congr (.of_forall fun y ↦ ?_)
    by_cases hy : (R₁ - R₀) / 2 < ‖y‖
    · exact indicator_of_mem (show y ∈ {y : PiLp 2 (fun _ : Fin m ↦ E) | (R₁ - R₀) / 2 < ‖y‖}
        from hy) _
    · rw [indicator_of_notMem (show y ∉ {y : PiLp 2 (fun _ : Fin m ↦ E) | (R₁ - R₀) / 2 < ‖y‖}
        from hy)]
      exact (kernel_prod_eq_zero_of_not_lt (half_lt_self (sub_pos.mpr hR)) hz hvan hy).symm
  have h2 := (hmp_shift.integrable_comp_emb (MeasurableEquiv.piCongrRight
    fun _ : Fin m ↦ (Homeomorph.subLeft z).toMeasurableEquiv).measurableEmbedding).mpr
    ((hmp_toLp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin m → E)).measurableEmbedding).mpr hint_ind)
  exact h2.congr (.of_forall fun w ↦ by simp [sub_sub_cancel])

/-- **Off-ball kernel difference bound on `Fin m → E`**: if `x ∈ ball c₀ R₀`, `z₁, z₂ ∈ ball c₀ R₀`,
`‖z₁ - z₂‖ ≤ δ`, `R₁ ≥ R₀ + 4 * δ`, and `g_σ` has some coordinate `j₀` supported in `(ball c₀ R₁)ᶜ`
and `‖g_σ k u‖ₑ ≤ ‖f k u‖ₑ`, then the difference of `multilinearTruncatedCZ` at `z₁` and `z₂` is
bounded by a uniform constant times `A * multilinearMaximalFunction volume f x`. -/
theorem enorm_sub_multilinearTruncatedCZ_le_multilinearMaximalFunction
    {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ} {A : ℝ≥0} {ε₀ : ℝ}
    (hK : IsMultilinearCZKernel K A ε₀)
    {f g : Fin m → E → ℂ}
    (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    (hg : ∀ j, g j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    (hgle : ∀ j u, ‖g j u‖ₑ ≤ ‖f j u‖ₑ)
    {c₀ x z₁ z₂ : E} {R₀ R₁ δ ε : ℝ} (hδ : 0 < δ) (hε : ε < R₁ - R₀)
    (hx : ‖x - z₁‖ ≤ δ) (hz₁ : z₁ ∈ ball c₀ R₀) (hz₂ : z₂ ∈ ball c₀ R₀)
    (hzz : ‖z₁ - z₂‖ ≤ δ) (hsep : R₀ + 4 * δ ≤ R₁)
    {j₀ : Fin m} (hvan : ∀ u ∈ ball c₀ R₁, g j₀ u = 0) :
    ‖multilinearTruncatedCZ K ε g z₁ - multilinearTruncatedCZ K ε g z₂‖ₑ ≤
      (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ ((m * Module.finrank ℝ E : ℝ) + ε₀)) *
        ((volume : Measure E) (ball (0 : E) 1) ^ m *
          (1 + ∑' k : ℕ, ENNReal.ofReal
            ((2 : ℝ) ^ (((k + 1 : ℕ) * m * Module.finrank ℝ E : ℕ) : ℝ) *
              (1 + (2 : ℝ) ^ k) ^ (-((m * Module.finrank ℝ E : ℝ) + ε₀)))))) *
        (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
  have : Nonempty (Fin m) := ⟨j₀⟩
  set n := Module.finrank ℝ E
  set p : ℝ := (m * n : ℝ) + ε₀
  have hε₀ : 0 < ε₀ := hK.1
  have hp_pos : 0 < p := by positivity
  have hR_lt : R₀ < R₁ := by linarith
  rw [multilinearTruncatedCZ_eq_integral_pi_of_vanish_ball hε hz₁ hvan,
    multilinearTruncatedCZ_eq_integral_pi_of_vanish_ball hε hz₂ hvan,
    ← integral_sub (integrable_kernel_prod_of_vanish_ball hK hg hR_lt hz₁ hvan)
      (integrable_kernel_prod_of_vanish_ball hK hg hR_lt hz₂ hvan)]
  have hpt : ∀ w : Fin m → E,
      ‖K (WithLp.toLp 2 fun k ↦ z₁ - w k) * (∏ k : Fin m, g k (w k)) -
        K (WithLp.toLp 2 fun k ↦ z₂ - w k) * (∏ k : Fin m, g k (w k))‖ₑ ≤
        (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞)) *
          (ENNReal.ofReal (δ ^ (-((m * n : ℝ))) *
            (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) *
            ∏ k : Fin m, ‖f k (w k)‖ₑ) := fun w ↦ by
    rw [← sub_mul, eNorm_mul]
    by_cases hw : w j₀ ∈ ball c₀ R₁
    · rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (hvan (w j₀) hw), eNorm_zero, mul_zero]
      exact zero_le
    · have hw_dist : R₁ ≤ ‖c₀ - w j₀‖ := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
      have hz1_dist : ‖z₁ - c₀‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hz₁
      have hz1w : 4 * δ ≤ ‖z₁ - w j₀‖ := by
        have htri : ‖c₀ - w j₀‖ ≤ ‖c₀ - z₁‖ + ‖z₁ - w j₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (c₀ - z₁) (z₁ - w j₀)
        rw [norm_sub_rev c₀ z₁] at htri; linarith
      have hker := hK.norm_sub_le_radialDecay hδ hzz ⟨j₀, hz1w⟩
      have hsup_cmp : 1 + (⨆ k : Fin m, ‖x - w k‖) / δ ≤
          2 * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) := by
        have h1 : ⨆ k : Fin m, ‖x - w k‖ ≤ δ + ⨆ k : Fin m, ‖z₁ - w k‖ := by
          refine ciSup_le fun k ↦ ?_
          have htri : ‖x - w k‖ ≤ ‖x - z₁‖ + ‖z₁ - w k‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - z₁) (z₁ - w k)
          have hle : ‖z₁ - w k‖ ≤ ⨆ i : Fin m, ‖z₁ - w i‖ :=
            le_ciSup (f := fun i : Fin m ↦ ‖z₁ - w i‖) (Set.finite_range _).bddAbove k
          linarith
        have h2 : (⨆ k : Fin m, ‖x - w k‖) / δ ≤ 1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ := by
          rw [div_le_iff₀ hδ]; field_simp; linarith
        have hnn : 0 ≤ (⨆ k : Fin m, ‖z₁ - w k‖) / δ :=
          div_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove j₀ (norm_nonneg _)) hδ.le
        linarith
      have hbase_x : 0 < 1 + (⨆ k : Fin m, ‖x - w k‖) / δ :=
        add_pos_of_pos_of_nonneg one_pos
          (div_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove j₀ (norm_nonneg _)) hδ.le)
      have hbase_z1 : 0 < 1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ :=
        add_pos_of_pos_of_nonneg one_pos
          (div_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove j₀ (norm_nonneg _)) hδ.le)
      have hrpow_cmp : (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-p) ≤
          (2 : ℝ) ^ p * (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p) := by
        have h1 : (2 * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ)) ^ (-p) ≤
            (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hbase_x hsup_cmp (by linarith)
        rw [Real.mul_rpow zero_le_two hbase_z1.le] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two p)
        rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
          at hmul
      have hker_x : ‖K (WithLp.toLp 2 fun k ↦ z₁ - w k) - K (WithLp.toLp 2 fun k ↦ z₂ - w k)‖ₑ ≤
          ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞) *
            ENNReal.ofReal (δ ^ (-((m * n : ℝ))) *
              (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (hker.trans ?_)
        have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
          rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
        calc (m : ℝ) * (2 : ℝ) ^ p * (A : ℝ) *
              (δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖z₁ - w k‖) / δ) ^ (-p))
            ≤ (m : ℝ) * (2 : ℝ) ^ p * (A : ℝ) *
              (δ ^ (-((m * n : ℝ))) * ((2 : ℝ) ^ p * (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)) (by positivity)
          _ = (m : ℝ) * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * (A : ℝ) *
              (δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) := by ring
          _ = _ := by rw [h4]
      have hprod_le : ‖∏ k : Fin m, g k (w k)‖ₑ ≤ ∏ k : Fin m, ‖f k (w k)‖ₑ := by
        have hmul_enorm : ∀ s : Finset (Fin m), ‖∏ k ∈ s, g k (w k)‖ₑ = ∏ k ∈ s, ‖g k (w k)‖ₑ := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]
        rw [hmul_enorm]
        exact Finset.prod_le_prod fun k _ ↦ hgle k (w k)
      calc ‖K (WithLp.toLp 2 fun k ↦ z₁ - w k) - K (WithLp.toLp 2 fun k ↦ z₂ - w k)‖ₑ *
            ‖∏ k : Fin m, g k (w k)‖ₑ
          ≤ (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞) *
              ENNReal.ofReal (δ ^ (-((m * n : ℝ))) *
                (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p))) *
              ∏ k : Fin m, ‖f k (w k)‖ₑ := mul_le_mul' hker_x hprod_le
        _ = _ := by ring
  have hrad := TauCeti.lintegral_radialDecay_prod_le_multilinearMaximalFunction
    (volume : Measure E) (L := p) (by dsimp [p]; linarith)
    (fun j ↦ ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp (hf j)).1.eNorm)
    x hδ
  have hmeas_rad : AEMeasurable (fun w : Fin m → E ↦
      ENNReal.ofReal (δ ^ (-((m * n : ℝ))) * (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) *
        ∏ k : Fin m, ‖f k (w k)‖ₑ) volume := by
    refine (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add
      ((Measurable.iSup fun k : Fin m ↦
        (continuous_const.sub (continuous_apply k)).norm.measurable).div_const δ)).pow_const
          (-p)))).aemeasurable.mul ?_
    exact Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦
      (((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
        (hf k)).1.eNorm).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ (volume : Measure E)) k)
  calc ‖∫ w : Fin m → E,
          (K (WithLp.toLp 2 fun k ↦ z₁ - w k) * (∏ k : Fin m, g k (w k)) -
            K (WithLp.toLp 2 fun k ↦ z₂ - w k) * (∏ k : Fin m, g k (w k)))‖ₑ
      ≤ ∫⁻ w : Fin m → E,
          (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞)) *
            (ENNReal.ofReal (δ ^ (-((m * n : ℝ))) *
              (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) *
              ∏ k : Fin m, ‖f k (w k)‖ₑ) ∂volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
    _ = (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞)) *
          ∫⁻ w : Fin m → E,
            ENNReal.ofReal (δ ^ (-((m * n : ℝ))) *
              (1 + (⨆ k : Fin m, ‖x - w k‖) / δ) ^ (-p)) *
              ∏ k : Fin m, ‖f k (w k)‖ₑ ∂volume :=
        lintegral_const_mul'' _ hmeas_rad
    _ ≤ (ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) * (A : ℝ≥0∞)) *
          ((volume : Measure E) (ball (0 : E) 1) ^ m *
            (1 + ∑' k : ℕ, ENNReal.ofReal
              ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) *
                (1 + (2 : ℝ) ^ k) ^ (-p))) *
            TauCeti.multilinearMaximalFunction volume f x) := by
          refine mul_le_mul_right hrad _
    _ = _ := by ring

end KernelDifferenceAndOffSupport

section CotlarInequality

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Monotonicity in exponent `0 < s ≤ r` of the `r`-power uncentered maximal function
`x ↦ (M_u (‖g‖ₑ ^ r) x) ^ r⁻¹`, via Jensen's inequality on every Euclidean ball. -/
theorem rpow_uncenteredMaximalFunction_mono {F : Type*} [ENorm F] (μ : Measure E)
    (g : E → F) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (x : E) :
    (TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ s) x) ^ s⁻¹ ≤
      (TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ r) x) ^ r⁻¹ := by
  have hr : 0 < r := hs.trans_le hsr
  have hq : 1 ≤ r / s := (one_le_div hs).mpr hsr
  have hle : TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ s) x ≤
      (TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ r) x) ^ (s / r) := by
    refine TauCeti.uncenteredMaximalFunction_le fun y R hx ↦ ?_
    have hj := TauCeti.rpow_laverage_le_laverage_rpow
      (μ := μ.restrict (ball y R)) (u := fun z ↦ ‖g z‖ₑ ^ s) hq
    have hpow_eq : (fun z ↦ (‖g z‖ₑ ^ s) ^ (r / s)) = fun z ↦ ‖g z‖ₑ ^ r := by
      ext z; rw [← ENNReal.rpow_mul, mul_div_cancel₀ r hs.ne']
    rw [hpow_eq] at hj
    have hball : ⨍⁻ z in ball y R, ‖g z‖ₑ ^ r ∂μ ≤
        TauCeti.uncenteredMaximalFunction μ (fun z ↦ ‖g z‖ₑ ^ r) x := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ ‖g z‖ₑ ^ r) hx
    have h1 := ENNReal.rpow_le_rpow (hj.trans hball) (div_nonneg hs.le hr.le)
    rw [← ENNReal.rpow_mul] at h1
    have hexp : r / s * (s / r) = 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv,
        show r * s⁻¹ * (s * r⁻¹) = (r * r⁻¹) * (s⁻¹ * s) by ring,
        mul_inv_cancel₀ hr.ne', inv_mul_cancel₀ hs.ne', mul_one]
    rw [hexp, ENNReal.rpow_one] at h1
    simpa only [eNorm_eq_self] using h1
  calc (TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ s) x) ^ s⁻¹
      ≤ ((TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ r) x) ^ (s / r)) ^ s⁻¹ :=
        ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hs.le)
    _ = (TauCeti.uncenteredMaximalFunction μ (fun y ↦ ‖g y‖ₑ ^ r) x) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul, div_eq_mul_inv, mul_comm s r⁻¹, mul_assoc,
          mul_inv_cancel₀ hs.ne', mul_one]

/-- Small-exponent Cotlar inequality (`0 < s < (m : ℝ)⁻¹`): intermediate form used to prove
`IsMultilinearCalderonZygmundOp.exists_multilinearMaximalCZ_le` for all `0 < r`. -/
private lemma exists_multilinearMaximalCZ_le_of_lt_inv [Nontrivial E]
    (hm : 0 < m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {s : ℝ} (hs : 0 < s) (hsm : s < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (f : Fin m → E → ℂ), (∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ x : E,
        multilinearMaximalCZ K f x ≤
          (C : ℝ≥0∞) *
            ((TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
              ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by
  set n := Module.finrank ℝ E
  set p : ℝ := (m * n : ℝ) + ε₀
  obtain ⟨C_kol, hC_kol⟩ :=
    IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_enorm_rpow_le
      (E := E) hm ε₀ hq hs hsm
  set C_S1 : ℝ≥0∞ := (volume : Measure E) (ball (0 : E) 1) ^ m * ENNReal.ofReal ((2 : ℝ) ^ (m * n))
  set C_rad : ℝ≥0∞ :=
    ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) *
      ((volume : Measure E) (ball (0 : E) 1) ^ m *
        (1 + ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-p))))
  set C_J1 : ℝ≥0∞ := (2 ^ m : ℝ≥0∞) * C_rad
  set C_loc : ℝ≥0∞ := (C_kol : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) ^ (m * n))
  set K_s : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 + s⁻¹)
  set C_tot : ℝ≥0∞ := C_S1 + C_J1 + K_s * (1 + C_loc)
  have hC_rad_lt : C_rad < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (TauCeti.radialDecay_const_lt_top (volume : Measure E) (by dsimp [p]; linarith))
  have hC_tot_lt : C_tot < ∞ := by
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.pow_lt_top measure_ball_lt_top) ENNReal.ofReal_lt_top,
       ENNReal.mul_lt_top (by finiteness) hC_rad_lt⟩,
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by finiteness))
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
          ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨C_tot.toNNReal + 1, fun A B T K hT f hf x ↦ ?_⟩
  have hC_ge : C_tot ≤ ((C_tot.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC_tot_lt.ne]; exact le_self_add
  rw [multilinearMaximalCZ_def]; refine iSup₂_le fun ε hε ↦ ?_
  -- Split `f_j = U.indicator (f j) + Uᶜ.indicator (f j)` on `U := ball x (2 * ε)`
  let U : Set E := ball x (2 * ε)
  have hU_meas : MeasurableSet U := isOpen_ball.measurableSet
  let f₁ : Fin m → E → ℂ := fun j ↦ U.indicator (f j)
  let f₂ : Fin m → E → ℂ := fun j ↦ Uᶜ.indicator (f j)
  have hf₁_bcs : ∀ j, f₁ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun j ↦ indicator_mem_boundedCompactSupportSubmodule (hf j) hU_meas
  have hf₂_bcs : ∀ j, f₂ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun j ↦ indicator_mem_boundedCompactSupportSubmodule (hf j) hU_meas.compl
  let f_σ : (Fin m → Bool) → Fin m → E → ℂ := fun σ j ↦ if σ j then f₁ j else f₂ j
  have hfσ_bcs : ∀ σ j, f_σ σ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun σ j ↦ by dsimp [f_σ]; split_ifs; exacts [hf₁_bcs j, hf₂_bcs j]
  have hfσ_le : ∀ σ j u, ‖f_σ σ j u‖ₑ ≤ ‖f j u‖ₑ := fun σ j u ↦ by
    dsimp [f_σ, f₁, f₂]; split_ifs
    · by_cases hu : u ∈ U
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu]
    · by_cases hu : u ∈ Uᶜ
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu]
  -- Boolean partition of `∏ j, f j (w j)` over `σ : Fin m → Bool`
  have hprod_expand : ∀ y : PiLp 2 (fun _ : Fin m ↦ E),
      (∏ j : Fin m, f j (x - y j)) = ∑ σ : Fin m → Bool, ∏ j : Fin m, f_σ σ j (x - y j) := by
    intro y
    have hsplit : ∀ j : Fin m, f j (x - y j) = f₁ j (x - y j) + f₂ j (x - y j) := fun j ↦ by
      dsimp [f₁, f₂]
      by_cases hu : x - y j ∈ U
      · rw [indicator_of_mem hu, indicator_of_notMem (notMem_compl_iff.mpr hu), add_zero]
      · rw [indicator_of_notMem hu, indicator_of_mem (mem_compl hu), zero_add]
    simp_rw [hsplit]
    rw [Fintype.prod_add]
    let e_bool : (Fin m → Bool) ≃ Finset (Fin m) :=
      { toFun := fun σ ↦ Finset.univ.filter fun j ↦ σ j = true
        invFun := fun s j ↦ decide (j ∈ s)
        left_inv := fun σ ↦ funext fun j ↦ by cases h : σ j <;> simp [h]
        right_inv := fun s ↦ by ext j; simp }
    rw [← Equiv.sum_comp e_bool.symm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod_split := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ s)
      (fun j ↦ f_σ (e_bool.symm s) j (x - y j))).symm
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hprod_split
    rw [hprod_split]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [f_σ, e_bool, hj]
    · refine Finset.prod_congr (by ext j; simp) fun j hj ↦ ?_
      have hj' : j ∉ s := by simpa using hj
      simp [f_σ, e_bool, hj']
  -- Decompose `multilinearTruncatedCZ K ε f x` into all-true piece `S₁` + off-box pieces `σ ≠ true`
  have htrunc_split : multilinearTruncatedCZ K ε f x =
      multilinearTruncatedCZ K ε f₁ x +
        ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true), multilinearTruncatedCZ K ε (f_σ σ) x := by
    simp only [multilinearTruncatedCZ_def]
    have hsum_int : (∫ y in {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖},
          K y * ∏ j : Fin m, f j (x - y j)) =
        ∑ σ : Fin m → Bool, ∫ y in {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖},
          K y * ∏ j : Fin m, f_σ σ j (x - y j) := by
      have hcongr : (fun y : PiLp 2 (fun _ : Fin m ↦ E) ↦ K y * ∏ j : Fin m, f j (x - y j)) =
          fun y ↦ ∑ σ : Fin m → Bool, K y * ∏ j : Fin m, f_σ σ j (x - y j) := by
        ext y; rw [hprod_expand, Finset.mul_sum]
      rw [hcongr]
      exact integral_finsetSum Finset.univ fun σ _ ↦
        integrableOn_multilinearTruncatedCZ hT.2.1 hε (hfσ_bcs σ) x
    rw [hsum_int, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ true))]
    rfl
  -- Part 1: bound `‖multilinearTruncatedCZ K ε f₁ x‖ₑ ≤ C_S1 * A * M f x`
  have hS1_bound : ‖multilinearTruncatedCZ K ε f₁ x‖ₑ ≤
      C_S1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
    have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → E)) volume
        (volume : Measure (PiLp 2 (fun _ : Fin m ↦ E))) :=
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin m ↦ E)).symm
    have hmp_shift : MeasurePreserving (fun w : Fin m → E ↦ fun k ↦ x - w k) volume volume :=
      volume_preserving_pi fun _ ↦ by
        convert (measurePreserving_add_left (volume : Measure E) x).comp
          (Measure.measurePreserving_neg (volume : Measure E)) using 1
        ext y; simp [sub_eq_add_neg]
    have hpt1 : ∀ y : PiLp 2 (fun _ : Fin m ↦ E),
        ({y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}).indicator
          (fun y ↦ ‖K y * ∏ j : Fin m, f₁ j (x - y j)‖ₑ) y ≤
        ((A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹) * ∏ j : Fin m, ‖f₁ j (x - y j)‖ₑ := fun y ↦ by
      by_cases hy : ε < ‖y‖
      · rw [indicator_of_mem (show y ∈ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy),
          eNorm_mul]
        have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy; linarith
        have hK_le : ‖K y‖ₑ ≤ (A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹ := by
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
          refine ENNReal.ofReal_le_ofReal ((hT.2.1.2.2.1 y hy_ne).trans ?_)
          have hnorm_sum : ‖y‖ ≤ ∑ k : Fin m, ‖y k‖ := by
            simpa only [PiLp.norm_eq_of_L2, Real.sqrt_le_left
              (Finset.sum_nonneg fun k _ ↦ norm_nonneg (y k))] using
              Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                (f := fun k : Fin m ↦ ‖y k‖) fun k _ ↦ norm_nonneg (y k)
          exact div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hε _)
            (pow_le_pow_left₀ hε.le (hy.le.trans hnorm_sum) _)
        have hprod_e : ‖∏ j : Fin m, f₁ j (x - y j)‖ₑ = ∏ j : Fin m, ‖f₁ j (x - y j)‖ₑ := by
          have : ∀ s : Finset (Fin m),
              ‖∏ j ∈ s, f₁ j (x - y j)‖ₑ = ∏ j ∈ s, ‖f₁ j (x - y j)‖ₑ := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]
          exact this Finset.univ
        rw [hprod_e]; gcongr
      · rw [indicator_of_notMem (show y ∉ {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖} from hy)]
        exact zero_le
    have hprod_f1 : ∫⁻ y : PiLp 2 (fun _ : Fin m ↦ E), ∏ j : Fin m, ‖f₁ j (x - y j)‖ₑ ∂volume =
        ∏ j : Fin m, ∫⁻ u in U, ‖f j u‖ₑ ∂volume := by
      rw [← hmp_toLp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin m → E)).measurableEmbedding,
        ← hmp_shift.lintegral_comp_emb (MeasurableEquiv.piCongrRight
          fun _ : Fin m ↦ (Homeomorph.subLeft x).toMeasurableEquiv).measurableEmbedding]
      have hcongr : (fun w : Fin m → E ↦
          ∏ j : Fin m, ‖f₁ j (x - ((MeasurableEquiv.toLp 2 (Fin m → E))
            (fun k ↦ x - w k)) j)‖ₑ) =
          fun w ↦ ∏ j : Fin m, ‖f₁ j (w j)‖ₑ := by ext w; simp [sub_sub_cancel]
      dsimp only [Function.comp_apply]; rw [hcongr]
      rw [show (volume : Measure (Fin m → E)) = Measure.pi (fun _ : Fin m ↦ (volume : Measure E))
          from rfl]
      rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin m ↦ (volume : Measure E))
        (fun j ↦ ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
          (hf₁_bcs j)).1.aemeasurable.eNorm)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← lintegral_indicator hU_meas]
      exact lintegral_congr fun u ↦ by by_cases hu : u ∈ U <;> simp [f₁, hu]
    have hvol_U : (volume : Measure E) U =
        ENNReal.ofReal ((2 * ε) ^ n) * (volume : Measure E) (ball (0 : E) 1) :=
      Measure.addHaar_ball_of_pos (volume : Measure E) x (by positivity)
    have havg_f1 : ∏ j : Fin m, ∫⁻ u in U, ‖f j u‖ₑ ∂volume ≤
        ((volume : Measure E) U) ^ m * TauCeti.multilinearMaximalFunction volume f x := by
      have hU_pos : (volume : Measure E) U ≠ 0 :=
        (Metric.measure_ball_pos volume x (by positivity)).ne'
      have hU_top : (volume : Measure E) U ≠ ∞ := measure_ball_lt_top.ne
      have hrew : ∏ j : Fin m, ∫⁻ u in U, ‖f j u‖ₑ ∂volume =
          ((volume : Measure E) U) ^ m * ∏ j : Fin m, ⨍⁻ u in U, ‖f j u‖ₑ ∂volume := by
        have hconst : ((volume : Measure E) U) ^ m = ∏ _j : Fin m, (volume : Measure E) U := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [setLAverage_eq, ENNReal.mul_div_cancel hU_pos hU_top]
      rw [hrew]; gcongr
      exact TauCeti.prod_setLAverage_le_multilinearMaximalFunction volume f
        (mem_ball_self (by positivity))
    have hvol_cancel : ENNReal.ofReal (ε ^ (m * n))⁻¹ * ((volume : Measure E) U) ^ m = C_S1 := by
      rw [hvol_U, mul_pow, ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm n m,
        mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div,
        mul_div_cancel_right₀ _ (pow_pos hε _).ne']
      dsimp [C_S1]; ring
    calc ‖multilinearTruncatedCZ K ε f₁ x‖ₑ
        ≤ ∫⁻ y in {y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖},
            ‖K y * ∏ j : Fin m, f₁ j (x - y j)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y : PiLp 2 (fun _ : Fin m ↦ E),
            ({y : PiLp 2 (fun _ : Fin m ↦ E) | ε < ‖y‖}).indicator
              (fun y ↦ ‖K y * ∏ j : Fin m, f₁ j (x - y j)‖ₑ) y ∂volume :=
          (lintegral_indicator
            (measurableSet_lt measurable_const continuous_norm.measurable) _).symm
      _ ≤ ∫⁻ y : PiLp 2 (fun _ : Fin m ↦ E),
            ((A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹) *
              ∏ j : Fin m, ‖f₁ j (x - y j)‖ₑ ∂volume := lintegral_mono hpt1
      _ = ((A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹) *
            ∏ j : Fin m, ∫⁻ u in U, ‖f j u‖ₑ ∂volume := by
          rw [lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top), hprod_f1]
      _ ≤ ((A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹) *
            (((volume : Measure E) U) ^ m * TauCeti.multilinearMaximalFunction volume f x) := by
          gcongr
      _ = C_S1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
          rw [show ((A : ℝ≥0∞) * ENNReal.ofReal (ε ^ (m * n))⁻¹) *
                (((volume : Measure E) U) ^ m * TauCeti.multilinearMaximalFunction volume f x) =
              (ENNReal.ofReal (ε ^ (m * n))⁻¹ * ((volume : Measure E) U) ^ m) * (A : ℝ≥0∞) *
                TauCeti.multilinearMaximalFunction volume f x by ring, hvol_cancel]
  -- Part 2: for a.e. `z ∈ ball x (ε / 4)`, bound off-box sum via `J₁(x, z) + (T f z - T f₁ z)`
  let B_z : Set E := ball x (ε / 4)
  have hJ2_ae : ∀ᵐ z : E ∂volume, z ∈ B_z →
      (∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true), multilinearTruncatedCZ K ε (f_σ σ) z) =
        T f z - T f₁ z := by
    have hσ_ae : ∀ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
        ∀ᵐ z : E ∂volume, z ∈ B_z → T (f_σ σ) z = multilinearTruncatedCZ K ε (f_σ σ) z := by
      intro σ hσ
      have hex_f : ∃ j₀ : Fin m, σ j₀ = false := by
        by_contra hall; push Not at hall
        exact Finset.ne_of_mem_erase hσ (funext fun k ↦ Bool.eq_false_iff.not_left.mp (hall k))
      obtain ⟨j₀, hj₀⟩ := hex_f
      refine hT.ae_eq_multilinearTruncatedCZ_of_vanish_ball (hfσ_bcs σ) (R₀ := ε / 4)
        (R₁ := 2 * ε) hε.le (by linarith) (j₀ := j₀) fun u hu ↦ ?_
      simp [f_σ, hj₀, f₂, indicator_of_notMem (show u ∉ Uᶜ from not_not.mpr hu)]
    have hf_sum : f = fun j ↦ f₁ j + f₂ j := funext fun j ↦ funext fun u ↦ by
      dsimp [f₁, f₂]
      by_cases hu : u ∈ U
      · rw [indicator_of_mem hu, indicator_of_notMem (notMem_compl_iff.mpr hu), add_zero]
      · rw [indicator_of_notMem hu, indicator_of_mem (mem_compl hu), zero_add]
    have hbool : T f =ᵐ[volume] fun z ↦ ∑ σ : Fin m → Bool, T (f_σ σ) z := by
      conv_lhs => rw [hf_sum]
      exact hT.ae_eq_sum_bool hf₁_bcs hf₂_bcs
    filter_upwards [hbool, (ae_ball_iff (Finset.countable_toSet _)).mpr hσ_ae] with
      z hz_bool hz_eq hzB
    rw [hz_bool, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ true))]
    have htop_eq : T (f_σ (fun _ ↦ true)) z = T f₁ z := rfl
    rw [htop_eq, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun σ hσ ↦ (hz_eq σ hσ hzB).symm
  -- Pointwise Cotlar split for a.e. `z ∈ B_z`
  have hpt_z : ∀ᵐ z : E ∂volume, z ∈ B_z →
      ‖multilinearTruncatedCZ K ε f x‖ₑ ≤
        (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x +
          (‖T f z‖ₑ + ‖T f₁ z‖ₑ) := by
    filter_upwards [hJ2_ae] with z hz_J2 hzB
    have hJ1_bound :
        ‖∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
          (multilinearTruncatedCZ K ε (f_σ σ) x - multilinearTruncatedCZ K ε (f_σ σ) z)‖ₑ ≤
        C_J1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
      calc ‖∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              (multilinearTruncatedCZ K ε (f_σ σ) x - multilinearTruncatedCZ K ε (f_σ σ) z)‖ₑ
          ≤ ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              ‖multilinearTruncatedCZ K ε (f_σ σ) x - multilinearTruncatedCZ K ε (f_σ σ) z‖ₑ :=
            eNorm_sum_le _ _
        _ ≤ ∑ _σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              C_rad * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
            refine Finset.sum_le_sum fun σ hσ ↦ ?_
            have hex_f : ∃ j₀ : Fin m, σ j₀ = false := by
              by_contra hall; push Not at hall
              exact Finset.ne_of_mem_erase hσ
                (funext fun k ↦ Bool.eq_false_iff.not_left.mp (hall k))
            obtain ⟨j₀, hj₀⟩ := hex_f
            have hxz : ‖x - z‖ ≤ ε / 4 := by
              have : ‖z - x‖ < ε / 4 := by simpa [B_z, mem_ball, dist_eq_norm] using hzB
              rw [norm_sub_rev]; exact this.le
            exact enorm_sub_multilinearTruncatedCZ_le_multilinearMaximalFunction hT.2.1 hf
              (hfσ_bcs σ) (hfσ_le σ) (c₀ := x) (R₀ := ε / 4) (R₁ := 2 * ε) (δ := ε / 4)
              (by positivity) (by linarith) (by simp only [sub_self, norm_zero]; positivity)
              (mem_ball_self (by positivity)) hzB hxz (by linarith) (j₀ := j₀)
              (fun u hu ↦ by
                simp [f_σ, hj₀, f₂, indicator_of_notMem (show u ∉ Uᶜ from not_not.mpr hu)])
        _ ≤ C_J1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
            refine mul_le_mul_left (mul_le_mul_left ?_ _) _
            have hcard : (Finset.univ.erase (fun _ : Fin m ↦ true)).card ≤ 2 ^ m :=
              (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
            exact mul_le_mul_left (by exact_mod_cast hcard) _
    have hsplit_eq : multilinearTruncatedCZ K ε f x =
        multilinearTruncatedCZ K ε f₁ x +
          (∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
            (multilinearTruncatedCZ K ε (f_σ σ) x - multilinearTruncatedCZ K ε (f_σ σ) z)) +
          (T f z - T f₁ z) := by
      rw [htrunc_split, ← hz_J2 hzB, Finset.sum_sub_distrib]; ring
    have hA_le : (A : ℝ≥0∞) ≤ (A : ℝ≥0∞) + B := le_self_add
    calc ‖multilinearTruncatedCZ K ε f x‖ₑ
        ≤ ‖multilinearTruncatedCZ K ε f₁ x‖ₑ +
            ‖∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              (multilinearTruncatedCZ K ε (f_σ σ) x - multilinearTruncatedCZ K ε (f_σ σ) z)‖ₑ +
            ‖T f z - T f₁ z‖ₑ := by
          rw [hsplit_eq]
          exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
      _ ≤ C_S1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x +
            C_J1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x +
            (‖T f z‖ₑ + ‖T f₁ z‖ₑ) :=
          add_le_add (add_le_add hS1_bound hJ1_bound) eNorm_sub_le
      _ ≤ (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x +
            (‖T f z‖ₑ + ‖T f₁ z‖ₑ) := by
          rw [show C_S1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x +
                C_J1 * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x =
              (C_S1 + C_J1) * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x by ring]
          gcongr
  -- Part 3: take the `L^s` average of `‖T f z‖ₑ + ‖T f₁ z‖ₑ` over `z ∈ B_z = ball x (ε / 4)`
  have h_avg_bound :
      (⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume) ^ s⁻¹ ≤
        K_s * ((TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
          C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by
    have hBz_pos : (volume : Measure E) B_z ≠ 0 :=
      (Metric.measure_ball_pos volume x (by positivity)).ne'
    have hBz_top : (volume : Measure E) B_z ≠ ∞ := measure_ball_lt_top.ne
    have havg_split : ⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume ≤
        (2 : ℝ≥0∞) ^ s * ((⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) +
          (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume)) := by
      have h1 : ⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume ≤
          ⨍⁻ z in B_z, (2 : ℝ≥0∞) ^ s * (‖T f z‖ₑ ^ s + ‖T f₁ z‖ₑ ^ s) ∂volume :=
        laverage_mono_ae (.of_forall fun z ↦
          ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs.le)
      refine h1.trans_eq ?_
      rw [TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hs.le (by finiteness)),
        setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div,
        lintegral_add_left' (((hT.2.2.2.1 f hf).eNorm.pow_const s).restrict)]
    have hTf_avg : (⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) ^ s⁻¹ ≤
        (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ := by
      refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hs.le)
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s)
          (mem_ball_self (by positivity) : x ∈ B_z)
    have hTf1_avg : (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume) ^ s⁻¹ ≤
        C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
      have hkol := hC_kol A B T K hT f₁ hf₁_bcs x (R := ε / 4) (by positivity)
      have hvol_ratio : (volume : Measure E) U / (volume : Measure E) B_z =
          ENNReal.ofReal ((8 : ℝ) ^ n) := by
        rw [Measure.addHaar_ball_of_pos (volume : Measure E) x (by positivity),
          Measure.addHaar_ball_of_pos (volume : Measure E) x (by positivity),
          show (2 * ε) = 8 * (ε / 4) by ring, mul_pow,
          ENNReal.ofReal_mul (by positivity), mul_assoc,
          ENNReal.mul_div_cancel_right (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (Metric.measure_ball_pos volume (0 : E) one_pos).ne')
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
      have hprod_f1_le : (∏ j : Fin m, ((volume B_z)⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume)) ≤
          ENNReal.ofReal ((8 : ℝ) ^ (m * n)) * TauCeti.multilinearMaximalFunction volume f x := by
        have hstep_j : ∀ j : Fin m, (volume B_z)⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume =
            ENNReal.ofReal ((8 : ℝ) ^ n) * ⨍⁻ y in U, ‖f j y‖ₑ ∂volume := fun j ↦ by
          have hint_eq : ∫⁻ y, ‖f₁ j y‖ₑ ∂volume = ∫⁻ y in U, ‖f j y‖ₑ ∂volume := by
            rw [← lintegral_indicator hU_meas]
            exact lintegral_congr fun u ↦ by by_cases hu : u ∈ U <;> simp [f₁, hu]
          have hU_pos : (volume : Measure E) U ≠ 0 :=
            (Metric.measure_ball_pos volume x (by positivity)).ne'
          have hU_top : (volume : Measure E) U ≠ ∞ := measure_ball_lt_top.ne
          rw [hint_eq, ← hvol_ratio, setLAverage_eq, div_eq_mul_inv, div_eq_mul_inv]
          calc (volume B_z)⁻¹ * ∫⁻ y in U, ‖f j y‖ₑ ∂volume
              = (volume U * (volume U)⁻¹) * (volume B_z)⁻¹ * ∫⁻ y in U, ‖f j y‖ₑ ∂volume := by
                rw [ENNReal.mul_inv_cancel hU_pos hU_top, one_mul]
            _ = volume U * (volume B_z)⁻¹ * ((∫⁻ y in U, ‖f j y‖ₑ ∂volume) * (volume U)⁻¹) := by
                ring
        simp_rw [hstep_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm n m]
        gcongr
        exact TauCeti.prod_setLAverage_le_multilinearMaximalFunction volume f
          (mem_ball_self (by positivity))
      calc (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume) ^ s⁻¹
          ≤ (C_kol : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
              ∏ j : Fin m, ((volume B_z)⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume) := hkol
        _ ≤ (C_kol : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
              (ENNReal.ofReal ((8 : ℝ) ^ (m * n)) *
                TauCeti.multilinearMaximalFunction volume f x) := by gcongr
        _ = C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
            dsimp [C_loc]; ring
    calc (⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume) ^ s⁻¹
        ≤ ((2 : ℝ≥0∞) ^ s * ((⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) +
            (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume))) ^ s⁻¹ :=
          ENNReal.rpow_le_rpow havg_split (inv_nonneg.mpr hs.le)
      _ = 2 * ((⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) +
            (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume)) ^ s⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
      _ ≤ 2 * ((2 : ℝ≥0∞) ^ s⁻¹ * ((⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) ^ s⁻¹ +
            (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume) ^ s⁻¹)) := by
          gcongr; exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (inv_nonneg.mpr hs.le)
      _ = K_s * ((⨍⁻ z in B_z, ‖T f z‖ₑ ^ s ∂volume) ^ s⁻¹ +
            (⨍⁻ z in B_z, ‖T f₁ z‖ₑ ^ s ∂volume) ^ s⁻¹) := by
          dsimp [K_s]; rw [← mul_assoc, ENNReal.rpow_add _ _ two_ne_zero (by finiteness),
            ENNReal.rpow_one]
      _ ≤ _ := by gcongr
  -- Extract a point or average the constant LHS over `B_z` using `⨍⁻ z in B_z, const = const`
  have hBz_ne0 : NeZero ((volume : Measure E).restrict B_z) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]
        exact (Metric.measure_ball_pos volume x (by positivity)).ne'⟩
  have hBz_fin : IsFiniteMeasure ((volume : Measure E).restrict B_z) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h_const_avg :
      ‖multilinearTruncatedCZ K ε f x‖ₑ ≤
        (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x +
          (⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume) ^ s⁻¹ := by
    have hinf_le : ‖multilinearTruncatedCZ K ε f x‖ₑ -
        (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x ≤
        (⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume) ^ s⁻¹ := by
      set L := ‖multilinearTruncatedCZ K ε f x‖ₑ -
        (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x
      have hae_L : ∀ᵐ z : E ∂(volume.restrict B_z), L ^ s ≤ (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s := by
        filter_upwards [ae_restrict_of_ae hpt_z, ae_restrict_mem isOpen_ball.measurableSet] with
          z hz hzB
        exact ENNReal.rpow_le_rpow (tsub_le_iff_left.mpr (hz hzB)) hs.le
      have havg_L : L ^ s ≤ ⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume := by
        rw [← laverage_const ((volume : Measure E).restrict B_z) (L ^ s)]
        exact laverage_mono_ae hae_L
      calc L = (L ^ s) ^ s⁻¹ := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
        _ ≤ (⨍⁻ z in B_z, (‖T f z‖ₑ + ‖T f₁ z‖ₑ) ^ s ∂volume) ^ s⁻¹ :=
            ENNReal.rpow_le_rpow havg_L (inv_nonneg.mpr hs.le)
    exact tsub_le_iff_left.mp hinf_le
  have h1 : K_s ≤ C_tot := by
    dsimp [C_tot]
    calc K_s = K_s * 1 := (mul_one _).symm
      _ ≤ K_s * (1 + C_loc) := by gcongr; exact le_self_add
      _ ≤ C_S1 + C_J1 + K_s * (1 + C_loc) := le_add_self
  have h2 : (C_S1 + C_J1) + K_s * C_loc ≤ C_tot := by
    dsimp [C_tot]; rw [mul_add, mul_one]
    exact add_le_add_right le_add_self _
  have h_step1 : (C_S1 + C_J1) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x +
        K_s * ((TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
          C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) =
      K_s * (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
        ((C_S1 + C_J1) + K_s * C_loc) *
          (((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by ring
  have h_step2 : K_s * (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
        ((C_S1 + C_J1) + K_s * C_loc) *
          (((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) ≤
      C_tot * (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
        C_tot * (((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) :=
    add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _)
  have h_step3 : C_tot * (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
        C_tot * (((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) =
      C_tot * ((TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ s) x) ^ s⁻¹ +
        ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by ring
  exact (((h_const_avg.trans (add_le_add le_rfl h_avg_bound)).trans_eq h_step1).trans
    h_step2).trans ((h_step3.le).trans (mul_le_mul_left hC_ge _))

/-- **Multilinear Cotlar's inequality**: for `0 < m`, `0 < ε₀`, `1 < q j`, and any `0 < r`,
there exists `C : ℝ≥0` (depending only on `m`, `E`, `ε₀`, `q`, `r`, uniform in `A`, `B`, `T`, `K`,
`f`, and `x`) such that for every `m`-linear Calderón–Zygmund operator `T` with constants `(A, B)`,
every `f_j ∈ L_c^∞(E)`, and every `x : E`,
`multilinearMaximalCZ K f x ≤ C * ((uncenteredMaximalFunction volume (‖T f ·‖ₑ ^ r) x) ^ r⁻¹ +
  (A + B) * multilinearMaximalFunction volume f x)`. -/
theorem IsMultilinearCalderonZygmundOp.exists_multilinearMaximalCZ_le [Nontrivial E]
    (hm : 0 < m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (f : Fin m → E → ℂ), (∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ x : E,
        multilinearMaximalCZ K f x ≤
          (C : ℝ≥0∞) *
            ((TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ r) x) ^ r⁻¹ +
              ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set s : ℝ := min (r / 2) ((2 * (m : ℝ))⁻¹)
  have hs : 0 < s := lt_min (half_pos hr) (inv_pos.mpr (by positivity))
  have hsr : s ≤ r := (min_le_left _ _).trans (by linarith)
  have hsm : s < (m : ℝ)⁻¹ :=
    (min_le_right _ _).trans_lt (by rw [inv_lt_inv₀ (by positivity) hm_real]; linarith)
  obtain ⟨C, hC⟩ := exists_multilinearMaximalCZ_le_of_lt_inv (E := E) hm hε₀ hq hs hsm
  refine ⟨C, fun A B T K hT f hf x ↦ (hC A B T K hT f hf x).trans ?_⟩
  gcongr
  exact rpow_uncenteredMaximalFunction_mono volume (T f) hs hsr x

end CotlarInequality

end MeasureTheory
