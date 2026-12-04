module

public import PaperLib.Analysis.NormedSpace.PrimaryLp
public import Mathlib.Analysis.Normed.Module.Complemented

import PaperLib.Analysis.BanachLocalTheory.LpTypeCotype
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classification of Complemented $L^q[0, 1]$ Subspaces of $L^p[0, 1]$

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the Pełczyński--Rosenthal / Albiac--Kalton classification of complemented $L^q([0, 1]; \mathbb{K})$
subspaces of $L^p([0, 1]; \mathbb{K})$ for $1 < p, q < \infty$ over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$:

`L^p([0, 1]; 𝕜)` contains a topologically complemented subspace isomorphic to `L^q([0, 1]; 𝕜)`
if and only if `q = p` or `q = 2`.

## Main declarations

- `MeasureTheory.nonempty_lpUnitInterval_two_equiv_lp_two`: topological linear isomorphism
  `lpUnitInterval 𝕜 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2` via separability of $L^2[0, 1]$.
- `NormedSpace.not_exists_boundedBelow_lp_lpUnitInterval`: for `2 < q < p < ∞`,
  `lp (fun _ : ℕ ↦ 𝕜) q` does not admit a bounded-below continuous linear embedding into
  `lpUnitInterval 𝕜 p` (Kadec--Pełczyński $L^p$ subsequence dichotomy).
- `NormedSpace.closedComplemented_equiv_lpUnitInterval_ennreal_iff`: full classification of
  complemented `lpUnitInterval 𝕜 q` subspaces inside `lpUnitInterval 𝕜 p` for `1 < p, q < ∞`.
- `NormedSpace.closedComplemented_equiv_lpUnitInterval_iff`: real-exponent form matching
  Albiac--Kalton, Theorem 6.4.21.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Module Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

/-! ### Section 1: Separable Hilbert Isomorphism `L^2[0, 1] ≃L ℓ^2(ℕ)` -/

namespace MeasureTheory

section HilbertIsoHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isProbabilityMeasure_Icc_unit :
    IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem countable_of_orthonormal_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [TopologicalSpace.SeparableSpace H] {w : Set H}
    (hw : Orthonormal 𝕜 ((↑) : w → H)) : Countable w := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  have hchoose : ∀ x : w, ∃ d : D, dist (x : H) d < (1 / 2 : ℝ) := fun x ↦ by
    obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.1 (hDd (x : H)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdx⟩
  choose f hf using hchoose
  refine Function.Injective.countable (f := f) fun x y hxy ↦ ?_
  by_contra hne
  have hinner0 : ⟪(x : H), (y : H)⟫_𝕜 = 0 := hw.2 hne
  have hnorm_sq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
    have hpyth := norm_sub_sq (𝕜 := 𝕜) (x : H) (y : H)
    rw [hw.1 x, hw.1 y, hinner0, map_zero] at hpyth
    linarith
  have htri : dist (x : H) (y : H) ≤ dist (x : H) (f x) + dist (y : H) (f y) := by
    rw [hxy]
    exact dist_triangle_right (x : H) (y : H) (f y : H)
  have hlt : ‖(x : H) - (y : H)‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (x : H) (y : H) ≤ dist (x : H) (f x) + dist (y : H) (f y) := htri
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf x) (hf y)
      _ = 1 := by norm_num
  nlinarith [norm_nonneg ((x : H) - (y : H))]

private noncomputable def reindexLpTwo {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : κ ↦ 𝕜) 2 := by
  let fwdMem : ∀ x : lp (fun _ : ι ↦ 𝕜) 2, Memℓp (x ∘ e.symm) 2 := fun x ↦ by
    have hinj : (Set.univ : Set κ).InjOn e.symm := fun _ _ _ _ h ↦ e.symm.injective h
    have hm := Memℓp.indicator_comp (lp.memℓp x) hinj
    rwa [Set.indicator_univ] at hm
  let invMem : ∀ y : lp (fun _ : κ ↦ 𝕜) 2, Memℓp (y ∘ e) 2 := fun y ↦ by
    have hinj : (Set.univ : Set ι).InjOn e := fun _ _ _ _ h ↦ e.injective h
    have hm := Memℓp.indicator_comp (lp.memℓp y) hinj
    rwa [Set.indicator_univ] at hm
  let eqv : lp (fun _ : ι ↦ 𝕜) 2 ≃ₗ[𝕜] lp (fun _ : κ ↦ 𝕜) 2 :=
    { toFun := fun x ↦ ⟨x ∘ e.symm, fwdMem x⟩
      invFun := fun y ↦ ⟨y ∘ e, invMem y⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext k; simp
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun c x ↦ by ext k; rfl }
  refine LinearIsometryEquiv.ofBounds eqv (fun x ↦ ?_) (fun y ↦ ?_)
  · refine lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := e.symm) (fun _ _ _ _ h ↦ e.symm.injective h) fun k ↦ ?_
    rw [Set.indicator_univ]
    rfl
  · refine lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := e) (fun _ _ _ _ h ↦ e.injective h) fun i ↦ ?_
    rw [Set.indicator_univ]
    rfl

end HilbertIsoHelpers

/-- `L^2([0, 1]; 𝕜)` is topologically linearly isomorphic to `ℓ²(ℕ, 𝕜)`. -/
theorem nonempty_lpUnitInterval_two_equiv_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Nonempty (lpUnitInterval 𝕜 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_Icc_unit
  have : TopologicalSpace.SeparableSpace (lpUnitInterval 𝕜 2) := inferInstance
  have hinf : ¬ FiniteDimensional 𝕜 (lpUnitInterval 𝕜 2) :=
    not_finiteDimensional_lpUnitInterval 𝕜 (by norm_num)
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 (lpUnitInterval 𝕜 2)
  have hw_ortho : Orthonormal 𝕜 ((↑) : w → lpUnitInterval 𝕜 2) := by
    simpa [hb] using b.orthonormal
  have hw_cnt : Countable w := countable_of_orthonormal_separable hw_ortho
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional 𝕜 (lp (fun _ : w ↦ 𝕜) 2) := by
      let : Fintype w := Fintype.ofFinite w
      exact (lpPiLpₗᵢ (fun _ : w ↦ 𝕜) 𝕜 (p := 2)).symm.toLinearEquiv.finiteDimensional
    exact hinf (b.repr.toLinearEquiv.symm.finiteDimensional)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := w) (β := ℕ)
  exact ⟨(b.repr.trans (reindexLpTwo e)).toContinuousLinearEquiv⟩

end MeasureTheory

/-! ### Section 2: Type and Cotype Sharpness on `L^r[0, 1]` -/

namespace NormedSpace

section TypeCotypeSharpness
open PaperLib.BanachLocalTheory

private def unitPartition (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Set.Ico ((i : ℝ) / ((n : ℝ) + 1)) (((i : ℝ) + 1) / ((n : ℝ) + 1))

private lemma measurableSet_unitPartition (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (unitPartition n i) :=
  measurableSet_Ico

private lemma unitPartition_subset_Icc (n : ℕ) (i : Fin (n + 1)) :
    unitPartition n i ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi_le : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast i.is_lt
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn.le) hx.1, ?_⟩
  exact le_trans hx.2.le ((div_le_one hn).2 hi_le)

private lemma pairwise_disjoint_unitPartition (n : ℕ) :
    Pairwise fun i j ↦ Disjoint (unitPartition n i) (unitPartition n j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by
    have := hxi.1.trans_lt hxj.2
    exact (div_lt_div_iff_of_pos_right hn).1 this
  have h2 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by
    have := hxj.1.trans_lt hxi.2
    exact (div_lt_div_iff_of_pos_right hn).1 this
  have hi1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
  have hj1 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
  exact hij (Fin.ext (by omega))

private lemma volume_restrict_unitPartition (n : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (unitPartition n i) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rw [Measure.restrict_apply (measurableSet_unitPartition n i),
    Set.inter_eq_left.2 (unitPartition_subset_Icc n i), unitPartition, Real.volume_Ico]
  congr 1
  ring

private lemma volume_restrict_unitPartition_ne_top (n : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (unitPartition n i) ≠ ∞ := by
  rw [volume_restrict_unitPartition]
  exact ENNReal.ofReal_ne_top

private lemma volume_restrict_unitPartition_ne_zero (n : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (unitPartition n i) ≠ 0 := by
  rw [volume_restrict_unitPartition, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

private def unitPartitionInd (𝕜 : Type*) [RCLike 𝕜] (r : ℝ≥0∞) (n : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.lpUnitInterval 𝕜 r :=
  indicatorConstLp r (measurableSet_unitPartition n i)
    (volume_restrict_unitPartition_ne_top n i) (1 : 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_unitPartitionInd {r : ℝ≥0∞} [Fact (1 ≤ r)] (n : ℕ) (i : Fin (n + 1)) :
    ‖unitPartitionInd 𝕜 r n i‖ = (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  rw [unitPartitionInd, norm_indicatorConstLp' hr0 (volume_restrict_unitPartition_ne_zero n i),
    norm_one, one_mul, measureReal_def, volume_restrict_unitPartition,
    ENNReal.toReal_ofReal (by positivity)]

private lemma norm_toLp_unitPartitionInd {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] (n : ℕ) :
    ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ unitPartitionInd 𝕜 r n i)‖ =
      (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * ((n : ℝ) + 1) ^ (p⁻¹).toReal := by
  let c₀ : ℝ := (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hnorm_i (i : Fin (n + 1)) : ‖unitPartitionInd 𝕜 r n i‖ = ‖(c₀ : ℝ)‖ := by
    rw [norm_unitPartitionInd, Real.norm_of_nonneg hc₀]
  have hcongr :
      ‖WithLp.toLp p (fun i : Fin (n + 1) ↦ unitPartitionInd 𝕜 r n i)‖ =
        ‖WithLp.toLp p (Function.const (Fin (n + 1)) c₀)‖ :=
    le_antisymm (PiLp.norm_mono fun i ↦ (hnorm_i i).le) (PiLp.norm_mono fun i ↦ (hnorm_i i).ge)
  rw [hcongr, PiLp.norm_toLp_const', Real.norm_of_nonneg hc₀, Fintype.card_fin, one_div, mul_comm]
  simp [c₀, Nat.cast_add, Nat.cast_one]

private lemma coeFn_sum_units_smul_lp {α 𝕜' ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜'] {p : ℝ≥0∞} [Fintype ι] (ε : ι → ℤˣ) (f : ι → Lp 𝕜' p μ) :
    ⇑(∑ k, ε k • f k) =ᵐ[μ] fun x ↦ ∑ k, ε k • (f k : α → 𝕜') x := by
  have hterm (k : ι) : ⇑(ε k • f k) =ᵐ[μ] fun x ↦ ε k • (f k : α → 𝕜') x := by
    rcases Int.units_eq_one_or (ε k) with h | h
    · filter_upwards with x; simp [h]
    · filter_upwards [Lp.coeFn_neg (f k)] with x hx
      simpa [h, Units.smul_def] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ ε k • f k),
    ae_all_iff.2 hterm] with x hx htx
  rw [hx]
  exact Finset.sum_congr rfl fun k _ ↦ htx k

private lemma rademacherSecondMoment_unitPartitionInd {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (n : ℕ) :
    TauCeti.rademacherSecondMoment (fun i : Fin (n + 1) ↦ unitPartitionInd 𝕜 r n i) =
      (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hdisj := pairwise_disjoint_unitPartition n
  have hnorm_sum (ε : Fin (n + 1) → ℤˣ) :
      ‖∑ i : Fin (n + 1), ε i • unitPartitionInd 𝕜 r n i‖ =
        (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * ((n : ℝ) + 1) ^ (r⁻¹).toReal := by
    set g : MeasureTheory.lpUnitInterval 𝕜 r :=
      ∑ i : Fin (n + 1), ε i • unitPartitionInd 𝕜 r n i
    have hae : (fun x : ℝ ↦ ‖(g : ℝ → 𝕜) x‖ ^ r.toReal) =ᵐ[μIcc]
        fun x ↦ ∑ i : Fin (n + 1), (unitPartition n i).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hind (i : Fin (n + 1)) :
          ⇑(unitPartitionInd 𝕜 r n i) =ᵐ[μIcc]
            (unitPartition n i).indicator (fun _ ↦ (1 : 𝕜)) :=
        indicatorConstLp_coeFn
      filter_upwards [coeFn_sum_units_smul_lp ε (fun i ↦ unitPartitionInd 𝕜 r n i),
        ae_all_iff.2 hind] with x hx hix
      rw [hx]
      have hrewrite :
          ∑ i : Fin (n + 1), ε i • (unitPartitionInd 𝕜 r n i : ℝ → 𝕜) x =
            ∑ i : Fin (n + 1), ε i • (unitPartition n i).indicator (fun _ ↦ (1 : 𝕜)) x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hix i]
      rw [hrewrite]
      by_cases hex : ∃ i₀ : Fin (n + 1), x ∈ unitPartition n i₀
      · obtain ⟨i₀, hi₀⟩ := hex
        have hnot (j : Fin (n + 1)) (hj : j ≠ i₀) : x ∉ unitPartition n j :=
          fun hxj ↦ Set.disjoint_left.1 (hdisj hj) hxj hi₀
        have hl : (∑ i : Fin (n + 1),
            ε i • (unitPartition n i).indicator (fun _ ↦ (1 : 𝕜)) x) = ((ε i₀ : ℤ) : 𝕜) := by
          rw [Finset.sum_eq_single i₀]
          · rw [Set.indicator_of_mem hi₀, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜,
              smul_eq_mul, mul_one]
          · intro j _ hj; rw [Set.indicator_of_notMem (hnot j hj), smul_zero]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        have hr_sum : (∑ i : Fin (n + 1),
            (unitPartition n i).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀ _
          · intro j _ hj; exact Set.indicator_of_notMem (hnot j hj) _
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hl, hr_sum]
        rcases Int.units_eq_one_or (ε i₀) with hε | hε <;> simp [hε]
      · push Not at hex
        have hl : (∑ i : Fin (n + 1),
            ε i • (unitPartition n i).indicator (fun _ ↦ (1 : 𝕜)) x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [Set.indicator_of_notMem (hex i), smul_zero]
        have hr_sum : (∑ i : Fin (n + 1),
            (unitPartition n i).indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
        rw [hl, hr_sum, norm_zero, Real.zero_rpow hr_pos.ne']
    have hpow : ‖g‖ ^ r.toReal = 1 := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hr0 hr g, integral_congr_ae hae,
        integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
          (integrableOn_const (volume_restrict_unitPartition_ne_top n i)).integrable_indicator
            (measurableSet_unitPartition n i)]
      have hterm (i : Fin (n + 1)) :
          ∫ x : ℝ, (unitPartition n i).indicator (fun _ ↦ (1 : ℝ)) x ∂μIcc =
            1 / ((n : ℝ) + 1) := by
        rw [integral_indicator_const _ (measurableSet_unitPartition n i), smul_eq_mul, mul_one,
          measureReal_def, volume_restrict_unitPartition n i,
          ENNReal.toReal_ofReal (by positivity)]
      dsimp only [μIcc] at hterm
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
      norm_cast
    have hnorm1 : ‖g‖ = 1 := by
      have hg1 : ‖g‖ = (‖g‖ ^ r.toReal) ^ (1 / r.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg g), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      rw [hg1, hpow, Real.one_rpow]
    rw [hnorm1, ENNReal.toReal_inv, one_div, Real.inv_rpow (by positivity), one_div]
    rw [inv_mul_cancel₀ (by positivity)]
  rw [TauCeti.rademacherSecondMoment_def]
  simp_rw [hnorm_sum]
  rw [Finset.expect_const Finset.univ_nonempty, Real.sqrt_sq (by positivity)]

private theorem hasCotype_le_of_lpUnitInterval {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    {C : ℝ≥0} (hr : r ≠ ∞) (h : TauCeti.HasCotype (MeasureTheory.lpUnitInterval 𝕜 r) q C) :
    r ≤ q := by
  have key : (q⁻¹).toReal ≤ (r⁻¹).toReal :=
    TauCeti.le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := TauCeti.hasCotype_iff.1 h (n + 1) (fun i ↦ unitPartitionInd 𝕜 r n i)
      rw [rademacherSecondMoment_unitPartitionInd hr n, norm_toLp_unitPartitionInd n] at hn
      have hc₀ : 0 < (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) := by positivity
      have hn' : (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * ((n : ℝ) + 1) ^ (q⁻¹).toReal ≤
          (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * (C * ((n : ℝ) + 1) ^ (r⁻¹).toReal) := by
        linarith
      exact le_of_mul_le_mul_left hn' hc₀
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hq_inv : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hq_inv, ← ENNReal.ofReal_toReal hr_inv]
  exact ENNReal.ofReal_le_ofReal key

private theorem hasType_le_of_lpUnitInterval {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]
    {C : ℝ≥0} (hr : r ≠ ∞) (h : TauCeti.HasType (MeasureTheory.lpUnitInterval 𝕜 r) p C) :
    p ≤ r := by
  have key : (r⁻¹).toReal ≤ (p⁻¹).toReal :=
    TauCeti.le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      have hn := TauCeti.hasType_iff.1 h (n + 1) (fun i ↦ unitPartitionInd 𝕜 r n i)
      rw [rademacherSecondMoment_unitPartitionInd hr n, norm_toLp_unitPartitionInd n] at hn
      have hc₀ : 0 < (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) := by positivity
      have hn' : (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * ((n : ℝ) + 1) ^ (r⁻¹).toReal ≤
          (1 / ((n : ℝ) + 1)) ^ (1 / r.toReal) * (C * ((n : ℝ) + 1) ^ (p⁻¹).toReal) := by
        linarith
      exact le_of_mul_le_mul_left hn' hc₀
  have hr_inv : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hp_inv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← ENNReal.inv_le_inv, ← ENNReal.ofReal_toReal hr_inv, ← ENNReal.ofReal_toReal hp_inv]
  exact ENNReal.ofReal_le_ofReal key

private theorem le_of_hasLeftInverse_lpUnitInterval_of_le_two {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    (hp2 : p ≤ 2) {J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p}
    {P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q}
    (hPJ : ∀ x, P (J x) = x) : p ≤ q ∧ q ≤ 2 := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hK : ∀ x : MeasureTheory.lpUnitInterval 𝕜 q, ‖x‖ ≤ ‖P‖₊ * ‖J x‖ := fun x ↦ by
    calc ‖x‖ = ‖P (J x)‖ := by rw [hPJ x]
      _ ≤ ‖P‖ * ‖J x‖ := P.le_opNorm (J x)
  have hM : ∀ x : MeasureTheory.lpUnitInterval 𝕜 q, ‖J x‖ ≤ ‖J‖₊ * ‖x‖ := fun x ↦ J.le_opNorm x
  have hTp : TauCeti.HasType (MeasureTheory.lpUnitInterval 𝕜 p) p 1 :=
    TauCeti.hasType_Lp (𝕜 := 𝕜) (μ := μIcc) hp2
  have hCp : TauCeti.HasCotype (MeasureTheory.lpUnitInterval 𝕜 p) 2 (Real.toNNReal √3) :=
    TauCeti.hasCotype_Lp_two (𝕜 := 𝕜) (μ := μIcc) hp2
  have hTq : TauCeti.HasType (MeasureTheory.lpUnitInterval 𝕜 q) p (‖P‖₊ * 1 * ‖J‖₊) :=
    hTp.of_map (J.restrictScalars ℝ) hK hM
  have hCq : TauCeti.HasCotype (MeasureTheory.lpUnitInterval 𝕜 q) 2
      (‖P‖₊ * Real.toNNReal √3 * ‖J‖₊) :=
    hCp.of_map (J.restrictScalars ℝ) hK hM
  exact ⟨hasType_le_of_lpUnitInterval hq_top hTq, hasCotype_le_of_lpUnitInterval hq_top hCq⟩

private theorem le_of_hasLeftInverse_lpUnitInterval_of_two_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hp2 : 2 ≤ p) {J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p}
    {P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q}
    (hPJ : ∀ x, P (J x) = x) : q ≤ p := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hK : ∀ x : MeasureTheory.lpUnitInterval 𝕜 q, ‖x‖ ≤ ‖P‖₊ * ‖J x‖ := fun x ↦ by
    calc ‖x‖ = ‖P (J x)‖ := by rw [hPJ x]
      _ ≤ ‖P‖ * ‖J x‖ := P.le_opNorm (J x)
  have hM : ∀ x : MeasureTheory.lpUnitInterval 𝕜 q, ‖J x‖ ≤ ‖J‖₊ * ‖x‖ := fun x ↦ J.le_opNorm x
  have hCp : TauCeti.HasCotype (MeasureTheory.lpUnitInterval 𝕜 p) p
      (Real.toNNReal (khintchineUpperConst p.toReal)) :=
    TauCeti.hasCotype_Lp (𝕜 := 𝕜) (μ := μIcc) hp2 hp_top
  have hCq : TauCeti.HasCotype (MeasureTheory.lpUnitInterval 𝕜 q) p
      (‖P‖₊ * Real.toNNReal (khintchineUpperConst p.toReal) * ‖J‖₊) :=
    hCp.of_map (J.restrictScalars ℝ) hK hM
  exact hasCotype_le_of_lpUnitInterval hq_top hCq

end TypeCotypeSharpness

/-! ### Section 3: Disjoint Dyadic Embedding `ℓ^q ↪ L^q[0, 1]` and Kadec--Pełczyński Dichotomy -/

section KadecPelczynski

private def dyadicHalf (n : ℕ) : Set ℝ :=
  Set.Ico ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)

private lemma measurableSet_dyadicHalf (n : ℕ) : MeasurableSet (dyadicHalf n) :=
  measurableSet_Ico

private lemma dyadicHalf_subset_Icc (n : ℕ) : dyadicHalf n ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  refine ⟨le_trans (by positivity) hx.1, le_trans hx.2.le ?_⟩
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma pairwise_disjoint_dyadicHalf :
    Pairwise fun m n ↦ Disjoint (dyadicHalf m) (dyadicHalf n) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm ((Nat.lt_or_gt_of_ne hmn).resolve_left hlt)).symm
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  linarith [hxm.1, hxn.2]

private lemma volume_restrict_dyadicHalf (n : ℕ) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (dyadicHalf n) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [Measure.restrict_apply (measurableSet_dyadicHalf n),
    Set.inter_eq_left.2 (dyadicHalf_subset_Icc n), dyadicHalf, Real.volume_Ico]
  congr 1
  rw [pow_succ]
  ring

private lemma volume_restrict_dyadicHalf_ne_top (n : ℕ) :
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) (dyadicHalf n) ≠ ∞ := by
  rw [volume_restrict_dyadicHalf]
  exact ENNReal.ofReal_ne_top

private def dyadicUnitVec (𝕜 : Type*) [RCLike 𝕜] (q : ℝ≥0∞) (n : ℕ) :
    MeasureTheory.lpUnitInterval 𝕜 q :=
  (((2 : ℝ) ^ ((n + 1 : ℝ) / q.toReal) : ℝ) : 𝕜) •
    indicatorConstLp q (measurableSet_dyadicHalf n)
      (volume_restrict_dyadicHalf_ne_top n) (1 : 𝕜)

section DyadicSeqHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_sum_dyadicUnitVec {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ s, a n • dyadicUnitVec 𝕜 q n‖ = (∑ n ∈ s, ‖a n‖ ^ q.toReal) ^ (1 / q.toReal) := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  set g : MeasureTheory.lpUnitInterval 𝕜 q := ∑ n ∈ s, a n • dyadicUnitVec 𝕜 q n
  let w : ℕ → 𝕜 := fun n ↦ a n * ((2 : ℝ) ^ ((n + 1 : ℝ) / q.toReal) : ℝ)
  have hterm (n : ℕ) : ⇑(a n • dyadicUnitVec 𝕜 q n) =ᵐ[μIcc]
      (dyadicHalf n).indicator (fun _ ↦ w n) := by
    filter_upwards [Lp.coeFn_smul (a n) (dyadicUnitVec 𝕜 q n),
      Lp.coeFn_smul (((2 : ℝ) ^ ((n + 1 : ℝ) / q.toReal) : ℝ) : 𝕜)
        (indicatorConstLp q (measurableSet_dyadicHalf n)
          (volume_restrict_dyadicHalf_ne_top n) (1 : 𝕜)),
      (indicatorConstLp_coeFn : ⇑(indicatorConstLp q (measurableSet_dyadicHalf n)
        (volume_restrict_dyadicHalf_ne_top n) (1 : 𝕜)) =ᵐ[μIcc] _)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, dyadicUnitVec, h2, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]
    by_cases hx : x ∈ dyadicHalf n <;> simp [hx, w]
  have hae : (fun x : ℝ ↦ ‖(g : ℝ → 𝕜) x‖ ^ q.toReal) =ᵐ[μIcc]
      fun x ↦ ∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ ‖w n‖ ^ q.toReal) x := by
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ a n • dyadicUnitVec 𝕜 q n),
      (eventually_all_finset s).2 fun n _ ↦ hterm n] with x hsum hn
    rw [hsum]
    have hrw : (∑ n ∈ s, (⇑(a n • dyadicUnitVec 𝕜 q n) : ℝ → 𝕜) x) =
        ∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ w n) x :=
      Finset.sum_congr rfl fun n hns ↦ hn n hns
    rw [hrw]
    by_cases hex : ∃ n₀ ∈ s, x ∈ dyadicHalf n₀
    · obtain ⟨n₀, hn₀, hxn₀⟩ := hex
      have hnot (n : ℕ) (hne : n ≠ n₀) : x ∉ dyadicHalf n :=
        fun hxn ↦ Set.disjoint_left.1 (pairwise_disjoint_dyadicHalf hne) hxn hxn₀
      have hl : (∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ w n) x) = w n₀ := by
        rw [Finset.sum_eq_single n₀]
        · exact Set.indicator_of_mem hxn₀ _
        · intro n _ hne; exact Set.indicator_of_notMem (hnot n hne) _
        · intro h; exact (h hn₀).elim
      have hr_sum : (∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ ‖w n‖ ^ q.toReal) x) =
          ‖w n₀‖ ^ q.toReal := by
        rw [Finset.sum_eq_single n₀]
        · exact Set.indicator_of_mem hxn₀ _
        · intro n _ hne; exact Set.indicator_of_notMem (hnot n hne) _
        · intro h; exact (h hn₀).elim
      rw [hl, hr_sum]
    · push Not at hex
      have hl : (∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ w n) x) = 0 :=
        Finset.sum_eq_zero fun n hns ↦ Set.indicator_of_notMem (hex n hns) _
      have hr_sum : (∑ n ∈ s, (dyadicHalf n).indicator (fun _ ↦ ‖w n‖ ^ q.toReal) x) = 0 :=
        Finset.sum_eq_zero fun n hns ↦ Set.indicator_of_notMem (hex n hns) _
      rw [hl, hr_sum, norm_zero, Real.zero_rpow hq_pos.ne']
  have hint (n : ℕ) :
      Integrable ((dyadicHalf n).indicator (fun _ ↦ ‖w n‖ ^ q.toReal)) μIcc :=
    (integrableOn_const (volume_restrict_dyadicHalf_ne_top n)).integrable_indicator
      (measurableSet_dyadicHalf n)
  have hpow : ‖g‖ ^ q.toReal = ∑ n ∈ s, ‖a n‖ ^ q.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq g, integral_congr_ae hae,
      integral_finsetSum s fun n _ ↦ hint n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_dyadicHalf n), smul_eq_mul, measureReal_def,
      volume_restrict_dyadicHalf n, ENNReal.toReal_ofReal (by positivity)]
    have hwn : ‖w n‖ = ‖a n‖ * (2 : ℝ) ^ ((n + 1 : ℝ) / q.toReal) := by
      dsimp [w]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    rw [hwn, Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hq_pos.ne',
      ← Real.rpow_natCast ((1 / 2 : ℝ)), one_div, Real.inv_rpow (by norm_num),
      Nat.cast_add, Nat.cast_one,
      mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  calc ‖g‖ = (‖g‖ ^ q.toReal) ^ (1 / q.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg g), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ = (∑ n ∈ s, ‖a n‖ ^ q.toReal) ^ (1 / q.toReal) := by rw [hpow]

private theorem summable_dyadicUnitVec_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (x : lp (fun _ : ℕ ↦ 𝕜) q) :
    Summable (fun n ↦ x n • dyadicUnitVec 𝕜 q n) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hsum_nat : Summable (fun n ↦ ‖x n‖ ^ q.toReal) := (lp.memℓp x).summable hq_pos
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsum_nat (ε ^ q.toReal) (by positivity)
  refine ⟨s, fun t hst ↦ ?_⟩
  have ht_pow : ∑ n ∈ t, ‖x n‖ ^ q.toReal < ε ^ q.toReal := by
    have hnn : 0 ≤ ∑ n ∈ t, ‖x n‖ ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    simpa [Real.norm_of_nonneg hnn] using hs t hst
  rw [norm_sum_dyadicUnitVec hq t x]
  calc (∑ n ∈ t, ‖x n‖ ^ q.toReal) ^ (1 / q.toReal)
      < (ε ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          ht_pow (one_div_pos.2 hq_pos)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

end DyadicSeqHelpers

private noncomputable def dyadicSeqEmbed (𝕜 : Type*) [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) : lp (fun _ : ℕ ↦ 𝕜) q →ₗᵢ[𝕜] MeasureTheory.lpUnitInterval 𝕜 q where
  toFun x := ∑' n, x n • dyadicUnitVec 𝕜 q n
  map_add' x y := by
    have hterm : (fun n ↦ (x + y) n • dyadicUnitVec 𝕜 q n) =
        fun n ↦ x n • dyadicUnitVec 𝕜 q n + y n • dyadicUnitVec 𝕜 q n := by
      ext n : 1
      rw [lp.coeFn_add, Pi.add_apply, add_smul]
    rw [hterm]
    exact (summable_dyadicUnitVec_smul hq x).tsum_add (summable_dyadicUnitVec_smul hq y)
  map_smul' c x := by
    have hterm : (fun n ↦ (c • x) n • dyadicUnitVec 𝕜 q n) =
        fun n ↦ c • (x n • dyadicUnitVec 𝕜 q n) := by
      ext n : 1
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [RingHom.id_apply, hterm]
    exact (summable_dyadicUnitVec_smul hq x).tsum_const_smul c
  norm_map' x := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hsum := (summable_dyadicUnitVec_smul hq x).hasSum
    have hx_pow : HasSum (fun n ↦ ‖x n‖ ^ q.toReal) (‖x‖ ^ q.toReal) :=
      lp.hasSum_norm hq_pos x
    have hlim_norm := hsum.norm
    have hlim_rpow :
        Tendsto (fun s : Finset ℕ ↦ (∑ n ∈ s, ‖x n‖ ^ q.toReal) ^ (1 / q.toReal))
          atTop (𝓝 ‖x‖) := by
      have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q.toReal)).tendsto
        (‖x‖ ^ q.toReal)).comp hx_pow
      rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at ht
      exact ht
    have heq : (fun s : Finset ℕ ↦ ‖∑ n ∈ s, x n • dyadicUnitVec 𝕜 q n‖) =
        fun s : Finset ℕ ↦ (∑ n ∈ s, ‖x n‖ ^ q.toReal) ^ (1 / q.toReal) := by
      ext s
      exact norm_sum_dyadicUnitVec hq s x
    rw [heq] at hlim_norm
    exact tendsto_nhds_unique hlim_norm hlim_rpow

private noncomputable def lpUnitIntervalEmbedTwo (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2 :=
  have : IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.isProbabilityMeasure_Icc_unit
  have hmem : ∀ f : MeasureTheory.lpUnitInterval 𝕜 p,
      MemLp (f : ℝ → 𝕜) 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := fun f ↦
    (Lp.memLp f).mono_exponent hp2
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (f : ℝ → 𝕜)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp (f : ℝ → 𝕜)) ((hmem g).toLp (g : ℝ → 𝕜)),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with t h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmem f).toLp (f : ℝ → 𝕜)), (hmem f).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le hp2)

section KadecPelczynskiHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_lpUnitIntervalEmbedTwo_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (f : MeasureTheory.lpUnitInterval 𝕜 p) : ‖lpUnitIntervalEmbedTwo 𝕜 hp2 f‖ ≤ ‖f‖ := by
  have hop : ‖lpUnitIntervalEmbedTwo 𝕜 hp2‖ ≤ 1 := by
    dsimp only [lpUnitIntervalEmbedTwo]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖lpUnitIntervalEmbedTwo 𝕜 hp2 f‖
      ≤ ‖lpUnitIntervalEmbedTwo 𝕜 hp2‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma lpUnitIntervalEmbedTwo_coeFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (f : MeasureTheory.lpUnitInterval 𝕜 p) :
    (⇑(lpUnitIntervalEmbedTwo 𝕜 hp2 f) : ℝ → 𝕜) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] (f : ℝ → 𝕜) :=
  ((Lp.memLp f).mono_exponent hp2).coeFn_toLp

private lemma norm_sum_lp_single {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {m : ℕ} {idx : Fin m → ℕ} (hidx : Function.Injective idx) :
    ‖∑ a : Fin m, lp.single (E := fun _ : ℕ ↦ 𝕜) q (idx a) (1 : 𝕜)‖ =
      (m : ℝ) ^ (1 / q.toReal) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hsum_eq : ∑ a : Fin m, lp.single (E := fun _ : ℕ ↦ 𝕜) q (idx a) (1 : 𝕜) =
      ∑ i ∈ Finset.univ.image idx, lp.single (E := fun _ : ℕ ↦ 𝕜) q i (1 : 𝕜) := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hidx h]
  have hpow :
      ‖∑ a : Fin m, lp.single (E := fun _ : ℕ ↦ 𝕜) q (idx a) (1 : 𝕜)‖ ^ q.toReal = (m : ℝ) := by
    rw [hsum_eq, lp.norm_sum_single hq_pos (fun _ ↦ (1 : 𝕜)) (Finset.univ.image idx)]
    simp [Finset.card_image_of_injective Finset.univ hidx]
  calc ‖∑ a : Fin m, lp.single (E := fun _ : ℕ ↦ 𝕜) q (idx a) (1 : 𝕜)‖
      = (‖∑ a : Fin m, lp.single (E := fun _ : ℕ ↦ 𝕜) q (idx a) (1 : 𝕜)‖ ^ q.toReal) ^
          (1 / q.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ = (m : ℝ) ^ (1 / q.toReal) := by rw [hpow]

private lemma exists_strictMono_almostOrthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (g : ℕ → H) (hweak : ∀ h : H, Tendsto (fun n ↦ ⟪h, g n⟫_𝕜) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hfreq : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ‖g n‖) (m : ℕ) :
    ∀ k : ℕ, ∃ idx : Fin k → ℕ, StrictMono idx ∧ (∀ a, δ ≤ ‖g (idx a)‖) ∧
      ∀ a b, a < b → ‖⟪g (idx a), g (idx b)⟫_𝕜‖ ≤ δ ^ 2 / (4 * ((m : ℝ) + 1)) := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ k ih =>
    obtain ⟨idx, hmono, hnorm, horth⟩ := ih
    let ε : ℝ := δ ^ 2 / (4 * ((m : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hev_pair : ∀ᶠ n in atTop, ∀ a : Fin k, ‖⟪g (idx a), g n⟫_𝕜‖ ≤ ε := by
      rw [Filter.eventually_all]
      intro a
      have ht := (hweak (g (idx a))).norm
      rw [norm_zero] at ht
      exact (ht.eventually (Metric.ball_mem_nhds 0 hε)).mono fun n hn ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn.le
    have hev_gt : ∀ᶠ n in atTop, ∀ a : Fin k, idx a < n := by
      rw [Filter.eventually_all]
      intro a
      exact eventually_gt_atTop (idx a)
    obtain ⟨N, hN⟩ := (hev_pair.and hev_gt).exists_forall_of_atTop
    obtain ⟨n_new, hnN, hgn⟩ := hfreq N
    have hpair_n := (hN n_new hnN).1
    have hgt_n := (hN n_new hnN).2
    let idx' : Fin (k + 1) → ℕ := Fin.snoc idx n_new
    refine ⟨idx', ?_, ?_, ?_⟩
    · refine Fin.lastCases (fun b hab ↦ False.elim (not_lt_of_ge (Fin.le_last _) hab))
        (fun a' ↦ Fin.lastCases (fun _ ↦ by simpa [idx'] using hgt_n a')
          (fun b' hab ↦ by simpa [idx'] using hmono (Fin.castSucc_lt_castSucc_iff.1 hab)))
    · refine Fin.lastCases (by simpa [idx'] using hgn) (fun a' ↦ by simpa [idx'] using hnorm a')
    · refine Fin.lastCases (fun b hab ↦ False.elim (not_lt_of_ge (Fin.le_last _) hab))
        (fun a' ↦ Fin.lastCases (fun _ ↦ by simpa [idx'] using hpair_n a')
          (fun b' hab ↦ by simpa [idx'] using horth a' b' (Fin.castSucc_lt_castSucc_iff.1 hab)))

private lemma exists_strictMono_disjointSupport {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) {m' : ℕ} (hm' : 0 < m') (f : ℕ → MeasureTheory.lpUnitInterval 𝕜 p)
    (hlim : Tendsto (fun n ↦ ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let φ : ℕ → ℝ → 𝕜 := fun n ↦ (Lp.aestronglyMeasurable (f n)).mk (f n : ℝ → 𝕜)
    let B : ℕ → Set ℝ := fun n ↦ {t : ℝ | 1 ≤ ‖φ n t‖}
    ∃ idx : Fin m' → ℕ, StrictMono idx ∧
      (∀ a : Fin m', ∫ t in (B (idx a))ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / 2) ∧
      (∀ a b : Fin m', b < a →
        ∫ t in B (idx a), ‖φ (idx b) t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / (2 * (m' : ℝ))) := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp2_real : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  let φ : ℕ → ℝ → 𝕜 := fun n ↦ (Lp.aestronglyMeasurable (f n)).mk (f n : ℝ → 𝕜)
  have hφ_meas (n : ℕ) : StronglyMeasurable (φ n) :=
    (Lp.aestronglyMeasurable (f n)).stronglyMeasurable_mk
  have hφ_ae (n : ℕ) : (f n : ℝ → 𝕜) =ᵐ[μIcc] φ n :=
    (Lp.aestronglyMeasurable (f n)).ae_eq_mk
  let B : ℕ → Set ℝ := fun n ↦ {t : ℝ | 1 ≤ ‖φ n t‖}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    isClosed_Ici.measurableSet.preimage (hφ_meas n).norm.measurable
  have hgn_sq (n : ℕ) : ∫ t, ‖φ n t‖ ^ 2 ∂μIcc = ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (lpUnitIntervalEmbedTwo 𝕜 hp2 (f n))]
    refine integral_congr_ae ?_
    filter_upwards [lpUnitIntervalEmbedTwo_coeFn hp2 (f n), hφ_ae n] with t ht1 ht2
    rw [ht1, ht2]
  have hB_meas_le (n : ℕ) :
      (μIcc (B n)).toReal ≤ ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖ ^ 2 := by
    rw [← hgn_sq n]
    have h1 : (μIcc (B n)).toReal = ∫ t in B n, (1 : ℝ) ∂μIcc := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [h1]
    have hint_sq : Integrable (fun t ↦ ‖φ n t‖ ^ 2) μIcc := by
      have hg := (Lp.memLp (lpUnitIntervalEmbedTwo 𝕜 hp2 (f n))).integrable_norm_pow two_ne_zero
      refine hg.congr ?_
      filter_upwards [lpUnitIntervalEmbedTwo_coeFn hp2 (f n), hφ_ae n] with t ht1 ht2
      rw [ht1, ht2]
    calc ∫ t in B n, (1 : ℝ) ∂μIcc
        ≤ ∫ t in B n, ‖φ n t‖ ^ 2 ∂μIcc := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top μIcc _))
            hint_sq.integrableOn (hB_meas n) fun t ht ↦ ?_
          have ht1 : 1 ≤ ‖φ n t‖ := ht
          nlinarith
      _ ≤ ∫ t, ‖φ n t‖ ^ 2 ∂μIcc :=
          setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ by positivity)
  have hB_tend : Tendsto (fun n ↦ μIcc (B n)) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun n ↦ ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hlim.pow 2
    have htoReal : Tendsto (fun n ↦ (μIcc (B n)).toReal) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
        (fun _ ↦ ENNReal.toReal_nonneg) hB_meas_le
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp htoReal
    rw [ENNReal.ofReal_zero] at h0
    exact h0.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top μIcc _)
  have hBc_le (n : ℕ) :
      ∫ t in (B n)ᶜ, ‖φ n t‖ ^ p.toReal ∂μIcc ≤ ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖ ^ 2 := by
    rw [← hgn_sq n]
    have hint_p : Integrable (fun t ↦ ‖φ n t‖ ^ p.toReal) μIcc := by
      have hp_int := (Lp.memLp (f n)).integrable_norm_rpow hp0 hp_top
      refine hp_int.congr ?_
      filter_upwards [hφ_ae n] with t ht
      rw [ht]
    have hint_sq : Integrable (fun t ↦ ‖φ n t‖ ^ 2) μIcc := by
      have hg := (Lp.memLp (lpUnitIntervalEmbedTwo 𝕜 hp2 (f n))).integrable_norm_pow two_ne_zero
      refine hg.congr ?_
      filter_upwards [lpUnitIntervalEmbedTwo_coeFn hp2 (f n), hφ_ae n] with t ht1 ht2
      rw [ht1, ht2]
    calc ∫ t in (B n)ᶜ, ‖φ n t‖ ^ p.toReal ∂μIcc
        ≤ ∫ t in (B n)ᶜ, ‖φ n t‖ ^ 2 ∂μIcc := by
          refine setIntegral_mono_on hint_p.integrableOn hint_sq.integrableOn
            (hB_meas n).compl fun t ht ↦ ?_
          have hlt : ‖φ n t‖ < 1 := not_le.1 ht
          rw [← Real.rpow_natCast ‖φ n t‖ 2, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hlt.le (by positivity) hp2_real
      _ ≤ ∫ t, ‖φ n t‖ ^ 2 ∂μIcc :=
          setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ by positivity)
  have hBc_tend : Tendsto (fun n ↦ ∫ t in (B n)ᶜ, ‖φ n t‖ ^ p.toReal ∂μIcc) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun n ↦ ‖lpUnitIntervalEmbedTwo 𝕜 hp2 (f n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hlim.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
      (fun n ↦ setIntegral_nonneg (hB_meas n).compl fun _ _ ↦ by positivity) hBc_le
  have hbuild : ∀ k : ℕ, ∃ idx : Fin k → ℕ, StrictMono idx ∧
      (∀ a : Fin k, ∫ t in (B (idx a))ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / 2) ∧
      (∀ a b : Fin k, b < a →
        ∫ t in B (idx a), ‖φ (idx b) t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / (2 * (m' : ℝ))) := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
    | succ k ih =>
      obtain ⟨idx, hmono, hBc, hB⟩ := ih
      have hev_Bc :
          ∀ᶠ n in atTop, ∫ t in (B n)ᶜ, ‖φ n t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / 2 :=
        hBc_tend.eventually (gt_mem_nhds (by positivity))
      have hev_B : ∀ᶠ n in atTop, ∀ b : Fin k,
          ∫ t in B n, ‖φ (idx b) t‖ ^ p.toReal ∂μIcc < η ^ p.toReal / (2 * (m' : ℝ)) := by
        rw [Filter.eventually_all]
        intro b
        have hint_b : Integrable (fun t ↦ ‖φ (idx b) t‖ ^ p.toReal) μIcc := by
          have hp_int := (Lp.memLp (f (idx b))).integrable_norm_rpow hp0 hp_top
          refine hp_int.congr ?_
          filter_upwards [hφ_ae (idx b)] with t ht
          rw [ht]
        exact (hint_b.tendsto_setIntegral_nhds_zero hB_tend).eventually
          (gt_mem_nhds (by positivity))
      have hev_gt : ∀ᶠ n in atTop, ∀ b : Fin k, idx b < n := by
        rw [Filter.eventually_all]
        intro b
        exact eventually_gt_atTop (idx b)
      obtain ⟨n_new, ⟨h_bc, h_b⟩, h_gt⟩ := ((hev_Bc.and hev_B).and hev_gt).exists
      refine ⟨Fin.snoc idx n_new, ?_, ?_, ?_⟩
      · refine Fin.lastCases (fun b hab ↦ False.elim (not_lt_of_ge (Fin.le_last _) hab))
          (fun a' ↦ Fin.lastCases (fun _ ↦ by simpa using h_gt a')
            (fun b' hab ↦ by simpa using hmono (Fin.castSucc_lt_castSucc_iff.1 hab)))
      · refine Fin.lastCases (by simpa using h_bc) (fun a' ↦ by simpa using hBc a')
      · refine Fin.lastCases
          (Fin.lastCases (fun h ↦ False.elim (lt_irrefl _ h))
            (fun b' _ ↦ by simpa using h_b b'))
          (fun a' ↦ Fin.lastCases (fun h ↦ False.elim (not_lt_of_ge (Fin.le_last _) h))
            (fun b' hba ↦ by simpa using hB a' b' (Fin.castSucc_lt_castSucc_iff.1 hba)))
  exact hbuild m'

end KadecPelczynskiHelpers

private lemma setIntegral_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) :
    ∫ x in S ∪ T, g x ∂μ ≤ (∫ x in S, g x ∂μ) + ∫ x in T, g x ∂μ := by
  rw [← integral_indicator (hS.union hT), ← integral_indicator hS, ← integral_indicator hT,
    ← integral_add (hg_int.indicator hS) (hg_int.indicator hT)]
  refine integral_mono (hg_int.indicator (hS.union hT))
    ((hg_int.indicator hS).add (hg_int.indicator hT)) fun x ↦ ?_
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
    simp [Set.indicator, hxS, hxT, hg_nn x]

private lemma setIntegral_iUnion_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {s : Finset ι} {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i))
    {g : α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) :
    ∫ x in ⋃ i ∈ s, S i, g x ∂μ ≤ ∑ i ∈ s, ∫ x in S i, g x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (setIntegral_union_le (hS a) (Finset.measurableSet_biUnion t fun i _ ↦ hS i)
      hg_nn hg_int).trans (add_le_add_right ih _)

/-- **Kadec--Pełczyński `ℓ^q ↪ L^p[0, 1]` impossibility (`2 < q < p < ∞`)**: for finite exponents
`2 < q < p < ∞`, `lp (fun _ : ℕ ↦ 𝕜) q` cannot admit a bounded-below continuous linear embedding
into `lpUnitInterval 𝕜 p`. -/
theorem not_exists_boundedBelow_lp_lpUnitInterval (𝕜 : Type*) [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : 2 < q) (hqp : q < p) (hp_top : p ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p)
    {c : ℝ} (hc_pos : 0 < c) (hc_bound : ∀ x, c * ‖x‖ ≤ ‖T x‖) : False := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_top : q ≠ ∞ := (hqp.trans_le (le_of_lt (lt_of_le_of_ne le_top hp_top))).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp2 : 2 ≤ p := (hq2.trans hqp).le
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) q := fun n ↦ lp.single q n (1 : 𝕜)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    simp [e, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ q))]
  have hT_pos : 0 < ‖T‖ := by
    have h1 : c ≤ ‖T‖ := by
      calc c = c * ‖e 0‖ := by rw [he_norm 0, mul_one]
        _ ≤ ‖T (e 0)‖ := hc_bound (e 0)
        _ ≤ ‖T‖ * ‖e 0‖ := T.le_opNorm _
        _ = ‖T‖ := by rw [he_norm 0, mul_one]
    exact lt_of_lt_of_le hc_pos h1
  let ι₂ : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2 :=
    lpUnitIntervalEmbedTwo 𝕜 hp2
  let f : ℕ → MeasureTheory.lpUnitInterval 𝕜 p := fun n ↦ T (e n)
  let g : ℕ → MeasureTheory.lpUnitInterval 𝕜 2 := fun n ↦ ι₂ (f n)
  by_cases hlim : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0)
  · have hbound : ∀ m : ℕ,
        ((m : ℝ) + 1) ^ (1 / q.toReal) ≤
          (‖T‖ / ((3 / 4 : ℝ) * c)) * ((m : ℝ) + 1) ^ (1 / p.toReal) := by
      intro m
      let m' : ℕ := m + 1
      let η : ℝ := c / (4 * (m' : ℝ))
      have hm'_pos : 0 < m' := Nat.succ_pos m
      have hη_pos : 0 < η := by positivity
      let φ : ℕ → ℝ → 𝕜 := fun n ↦ (Lp.aestronglyMeasurable (f n)).mk (f n : ℝ → 𝕜)
      let B : ℕ → Set ℝ := fun n ↦ {t : ℝ | 1 ≤ ‖φ n t‖}
      have hφ_meas (n : ℕ) : StronglyMeasurable (φ n) :=
        (Lp.aestronglyMeasurable (f n)).stronglyMeasurable_mk
      have hφ_ae (n : ℕ) : (f n : ℝ → 𝕜) =ᵐ[μIcc] φ n :=
        (Lp.aestronglyMeasurable (f n)).ae_eq_mk
      have hB_meas (n : ℕ) : MeasurableSet (B n) :=
        isClosed_Ici.measurableSet.preimage (hφ_meas n).norm.measurable
      obtain ⟨idx, hmono, hBc, hB⟩ :=
        exists_strictMono_disjointSupport hp2 hp_top hm'_pos f hlim hη_pos
      let D : Fin m' → Set ℝ := fun a ↦ B (idx a) \ ⋃ b ∈ Finset.Ioi a, B (idx b)
      have hD_meas (a : Fin m') : MeasurableSet (D a) :=
        (hB_meas (idx a)).diff (Finset.measurableSet_biUnion _ fun b _ ↦ hB_meas (idx b))
      have hD_disj : Pairwise fun a b ↦ Disjoint (D a) (D b) := by
        intro a b hab
        wlog hlt : a < b generalizing a b
        · exact (this hab.symm ((lt_or_gt_of_ne hab).resolve_left hlt)).symm
        rw [Set.disjoint_left]
        intro t hta htb
        exact hta.2 (Set.mem_biUnion (Finset.mem_Ioi.2 hlt) htb.1)
      let d : Fin m' → MeasureTheory.lpUnitInterval 𝕜 p := fun a ↦
        ((Lp.memLp (f (idx a))).indicator (hD_meas a).nullMeasurableSet).toLp
          ((D a).indicator (f (idx a) : ℝ → 𝕜))
      have hd_norm (a : Fin m') : ‖d a‖ ≤ ‖T‖ := by
        calc ‖d a‖ ≤ ‖f (idx a)‖ := by
              rw [Lp.norm_toLp, Lp.norm_def]
              refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
              refine eLpNorm_mono ((Lp.aestronglyMeasurable _).indicator (hD_meas a)) fun t ↦ ?_
              by_cases ht : t ∈ D a
              · simp [Set.indicator_of_mem ht]
              · simp [Set.indicator_of_notMem ht]
          _ ≤ ‖T‖ * ‖e (idx a)‖ := T.le_opNorm _
          _ = ‖T‖ := by rw [he_norm, mul_one]
      have hd_approx (a : Fin m') : ‖f (idx a) - d a‖ ≤ η := by
        have hdiff_ae : (⇑(f (idx a) - d a) : ℝ → 𝕜) =ᵐ[μIcc]
            (D a)ᶜ.indicator (φ (idx a)) := by
          filter_upwards [Lp.coeFn_sub (f (idx a)) (d a),
            ((Lp.memLp (f (idx a))).indicator (hD_meas a).nullMeasurableSet).coeFn_toLp,
            hφ_ae (idx a)] with t hsub hto hφt
          rw [hsub, Pi.sub_apply, hto]
          by_cases ht : t ∈ D a
          · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (Set.notMem_compl_iff.2 ht),
              hφt, sub_self]
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem (Set.mem_compl ht),
              hφt, sub_zero]
        have hint : Integrable (fun t ↦ ‖φ (idx a) t‖ ^ p.toReal) μIcc := by
          refine ((Lp.memLp (f (idx a))).integrable_norm_rpow hp0 hp_top).congr ?_
          filter_upwards [hφ_ae (idx a)] with t ht
          rw [ht]
        have hpow_lt : ‖f (idx a) - d a‖ ^ p.toReal ≤ η ^ p.toReal := by
          rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f (idx a) - d a)]
          have hset_eq : ∫ t, ‖(⇑(f (idx a) - d a) : ℝ → 𝕜) t‖ ^ p.toReal ∂μIcc =
              ∫ t in (D a)ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc := by
            rw [← integral_indicator (hD_meas a).compl]
            refine integral_congr_ae ?_
            filter_upwards [hdiff_ae] with t ht
            rw [ht]
            by_cases ht' : t ∈ (D a)ᶜ <;> simp [Set.indicator, ht', Real.zero_rpow hp_pos.ne']
          rw [hset_eq]
          have hsub : (D a)ᶜ ⊆ (B (idx a))ᶜ ∪ ⋃ b ∈ Finset.Ioi a, B (idx b) := by
            intro t ht
            rw [Set.mem_compl_iff] at ht
            by_cases htB : t ∈ B (idx a)
            · right
              by_contra hnu
              exact ht ⟨htB, hnu⟩
            · exact Or.inl htB
          have hnn : ∀ t, 0 ≤ ‖φ (idx a) t‖ ^ p.toReal := fun _ ↦ by positivity
          calc ∫ t in (D a)ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc
              ≤ ∫ t in (B (idx a))ᶜ ∪ ⋃ b ∈ Finset.Ioi a, B (idx b),
                  ‖φ (idx a) t‖ ^ p.toReal ∂μIcc :=
                setIntegral_mono_set hint.integrableOn (Eventually.of_forall hnn)
                  hsub.eventuallySubset
            _ ≤ ∫ t in (B (idx a))ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc +
                  ∫ t in ⋃ b ∈ Finset.Ioi a, B (idx b), ‖φ (idx a) t‖ ^ p.toReal ∂μIcc :=
                setIntegral_union_le (hB_meas (idx a)).compl
                  (Finset.measurableSet_biUnion _ fun b _ ↦ hB_meas (idx b)) hnn hint
            _ ≤ ∫ t in (B (idx a))ᶜ, ‖φ (idx a) t‖ ^ p.toReal ∂μIcc +
                  ∑ b ∈ Finset.Ioi a, ∫ t in B (idx b), ‖φ (idx a) t‖ ^ p.toReal ∂μIcc := by
                gcongr
                exact setIntegral_iUnion_le (fun b ↦ hB_meas (idx b)) hnn hint
            _ ≤ η ^ p.toReal / 2 + ∑ _b ∈ Finset.Ioi a, η ^ p.toReal / (2 * (m' : ℝ)) := by
                gcongr with b hb
                · exact (hBc a).le
                · exact (hB b a (Finset.mem_Ioi.1 hb)).le
            _ = η ^ p.toReal / 2 +
                  ((Finset.Ioi a).card : ℝ) * (η ^ p.toReal / (2 * (m' : ℝ))) := by
                simp
            _ ≤ η ^ p.toReal / 2 + (m' : ℝ) * (η ^ p.toReal / (2 * (m' : ℝ))) := by
                gcongr
                exact_mod_cast (Finset.card_le_univ (Finset.Ioi a)).trans_eq (Fintype.card_fin m')
            _ = η ^ p.toReal := by
                field_simp [show (m' : ℝ) ≠ 0 by positivity]
                ring
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) hη_pos.le hp_pos).1 hpow_lt
      have hd_sum_norm : ‖∑ a : Fin m', d a‖ ≤ ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) := by
        have hae_sum :
            (fun t : ℝ ↦ ‖(⇑(∑ a : Fin m', d a) : ℝ → 𝕜) t‖ ^ p.toReal) =ᵐ[μIcc]
              fun t ↦ ∑ a : Fin m', (D a).indicator (fun s ↦ ‖(d a : ℝ → 𝕜) s‖ ^ p.toReal) t := by
          have hda (a : Fin m') :
              (d a : ℝ → 𝕜) =ᵐ[μIcc] (D a).indicator (f (idx a) : ℝ → 𝕜) :=
            ((Lp.memLp (f (idx a))).indicator (hD_meas a).nullMeasurableSet).coeFn_toLp
          filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin m')) d,
            ae_all_iff.2 hda] with t ht hta
          rw [ht]
          by_cases hex : ∃ a₀ : Fin m', t ∈ D a₀
          · obtain ⟨a₀, ha₀⟩ := hex
            have hnot (a : Fin m') (hne : a ≠ a₀) : t ∉ D a :=
              fun hta' ↦ Set.disjoint_left.1 (hD_disj hne) hta' ha₀
            have hl : (∑ a : Fin m', (d a : ℝ → 𝕜) t) = (d a₀ : ℝ → 𝕜) t := by
              rw [Finset.sum_eq_single a₀]
              · intro a _ hne
                rw [hta a, Set.indicator_of_notMem (hnot a hne)]
              · intro h; exact (h (Finset.mem_univ a₀)).elim
            have hr_sum :
                (∑ a : Fin m', (D a).indicator (fun s ↦ ‖(d a : ℝ → 𝕜) s‖ ^ p.toReal) t) =
                  ‖(d a₀ : ℝ → 𝕜) t‖ ^ p.toReal := by
              rw [Finset.sum_eq_single a₀]
              · exact Set.indicator_of_mem ha₀ _
              · intro a _ hne; exact Set.indicator_of_notMem (hnot a hne) _
              · intro h; exact (h (Finset.mem_univ a₀)).elim
            rw [hl, hr_sum]
          · push Not at hex
            have hl : (∑ a : Fin m', (d a : ℝ → 𝕜) t) = 0 :=
              Finset.sum_eq_zero fun a _ ↦ by rw [hta a, Set.indicator_of_notMem (hex a)]
            have hr_sum :
                (∑ a : Fin m', (D a).indicator (fun s ↦ ‖(d a : ℝ → 𝕜) s‖ ^ p.toReal) t) = 0 :=
              Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (hex a) _
            rw [hl, hr_sum, norm_zero, Real.zero_rpow hp_pos.ne']
        have hint_d (a : Fin m') :
            Integrable ((D a).indicator (fun t ↦ ‖(d a : ℝ → 𝕜) t‖ ^ p.toReal)) μIcc :=
          ((Lp.memLp (d a)).integrable_norm_rpow hp0 hp_top).indicator (hD_meas a)
        have hda_norm_pow : ‖∑ a : Fin m', d a‖ ^ p.toReal ≤ (m' : ℝ) * ‖T‖ ^ p.toReal := by
          rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (∑ a : Fin m', d a),
            integral_congr_ae hae_sum, integral_finsetSum Finset.univ fun a _ ↦ hint_d a]
          calc ∑ a : Fin m', ∫ t, (D a).indicator (fun s ↦ ‖(d a : ℝ → 𝕜) s‖ ^ p.toReal) t ∂μIcc
              ≤ ∑ a : Fin m', ∫ t, ‖(d a : ℝ → 𝕜) t‖ ^ p.toReal ∂μIcc := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                exact integral_mono (hint_d a)
                  ((Lp.memLp (d a)).integrable_norm_rpow hp0 hp_top) fun t ↦ by
                    by_cases ht : t ∈ D a <;> simp [Set.indicator, ht, Real.rpow_nonneg]
            _ = ∑ a : Fin m', ‖d a‖ ^ p.toReal := Finset.sum_congr rfl fun a _ ↦ by
                rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (d a)]
            _ ≤ ∑ _a : Fin m', ‖T‖ ^ p.toReal := by
                gcongr with a
                exact hd_norm a
            _ = (m' : ℝ) * ‖T‖ ^ p.toReal := by simp
        calc ‖∑ a : Fin m', d a‖ = (‖∑ a : Fin m', d a‖ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ ((m' : ℝ) * ‖T‖ ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hda_norm_pow (by positivity)
          _ = ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
                ← Real.rpow_mul hT_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_comm]
      have hlow : c * (m' : ℝ) ^ (1 / q.toReal) ≤ ‖∑ a : Fin m', f (idx a)‖ := by
        have hx := hc_bound (∑ a : Fin m', e (idx a))
        rw [norm_sum_lp_single hq0 hq_top hmono.injective, map_sum] at hx
        exact hx
      have hupp : ‖∑ a : Fin m', f (idx a)‖ ≤ ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) + c / 4 := by
        calc ‖∑ a : Fin m', f (idx a)‖
            = ‖(∑ a : Fin m', d a) + ∑ a : Fin m', (f (idx a) - d a)‖ := by
              congr 1; simp [Finset.sum_sub_distrib]
          _ ≤ ‖∑ a : Fin m', d a‖ + ‖∑ a : Fin m', (f (idx a) - d a)‖ := norm_add_le _ _
          _ ≤ ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) + ∑ a : Fin m', ‖f (idx a) - d a‖ :=
              add_le_add hd_sum_norm (norm_sum_le _ _)
          _ ≤ ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) + ∑ _a : Fin m', η := by
              gcongr with a
              exact hd_approx a
          _ = ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) + c / 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [η]
              field_simp [show (m' : ℝ) ≠ 0 by positivity]
      have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) ^ (1 / q.toReal) :=
        Real.one_le_rpow (by exact_mod_cast hm'_pos) (by positivity)
      have hc4 : (3 / 4 : ℝ) * c * (m' : ℝ) ^ (1 / q.toReal) ≤
          ‖T‖ * (m' : ℝ) ^ (1 / p.toReal) := by
        have h1 : (c / 4) * 1 ≤ (c / 4) * (m' : ℝ) ^ (1 / q.toReal) :=
          mul_le_mul_of_nonneg_left hm'_ge1 (by positivity)
        linarith
      have hcoeff : 0 < (3 / 4 : ℝ) * c := by positivity
      calc ((m : ℝ) + 1) ^ (1 / q.toReal)
          = (m' : ℝ) ^ (1 / q.toReal) := by norm_cast
        _ ≤ (‖T‖ * (m' : ℝ) ^ (1 / p.toReal)) / ((3 / 4 : ℝ) * c) :=
            (le_div_iff₀ hcoeff).2 (by linarith)
        _ = (‖T‖ / ((3 / 4 : ℝ) * c)) * ((m : ℝ) + 1) ^ (1 / p.toReal) := by
            norm_cast; ring
    have hexp_le : 1 / q.toReal ≤ 1 / p.toReal := TauCeti.le_of_forall_rpow_le_mul_rpow hbound
    have hpq_real : p.toReal ≤ q.toReal :=
      (one_div_le_one_div hq_pos hp_pos).1 hexp_le
    exact not_lt_of_ge ((ENNReal.toReal_le_toReal hp_top hq_top).1 hpq_real) hqp
  · have hfreq : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ ≤ ‖g n‖ := by
      rw [Metric.tendsto_atTop] at hlim
      push Not at hlim
      obtain ⟨δ, hδ_pos, hδ⟩ := hlim
      refine ⟨δ, hδ_pos, fun N ↦ ?_⟩
      obtain ⟨n, hn, hgn⟩ := hδ N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hgn
      exact ⟨n, hn, hgn⟩
    obtain ⟨δ, hδ_pos, hfreqδ⟩ := hfreq
    have hweak : ∀ h : MeasureTheory.lpUnitInterval 𝕜 2,
        Tendsto (fun n ↦ ⟪h, g n⟫_𝕜) atTop (𝓝 0) := by
      intro h
      let ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) := (innerSL 𝕜 h).comp (ι₂.comp T)
      let q' : ℝ≥0∞ := q.conjExponent
      have hq1 : 1 < q := lt_trans (by norm_num) hq2
      have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hq1.le
      have : q'.HolderConjugate q := hqq'.symm
      have hq'1 : (1 : ℝ≥0∞) ≤ q' := this.one_le
      have hq'0 : q' ≠ 0 := (zero_lt_one.trans_le hq'1).ne'
      have hq'_top : q' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ q).2 hq1).ne
      have hq'_pos : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'_top
      have hsum_le : ∀ s : Finset ℕ, ∑ n ∈ s, ‖ψ (e n)‖ ^ q'.toReal ≤ ‖ψ‖ ^ q'.toReal :=
        ContinuousLinearMap.sum_norm_lp_single_rpow_le hq'_top ψ
      have hsumm : Summable (fun n ↦ ‖ψ (e n)‖ ^ q'.toReal) :=
        summable_of_sum_le (fun _ ↦ by positivity) hsum_le
      have hpow0 : Tendsto (fun n ↦ ‖ψ (e n)‖ ^ q'.toReal) atTop (𝓝 0) :=
        hsumm.tendsto_atTop_zero
      have hnorm0 : Tendsto (fun n ↦ ‖ψ (e n)‖) atTop (𝓝 0) := by
        have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q'.toReal)).tendsto
          0).comp hpow0
        rw [Real.zero_rpow (one_div_ne_zero hq'_pos.ne')] at ht
        refine ht.congr fun n ↦ ?_
        dsimp only [Function.comp_def]
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq'_pos.ne', Real.rpow_one]
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      exact hnorm0.congr fun n ↦ by simp [ψ, innerSL_apply_apply, ι₂, f, g]
    have hbound : ∀ m : ℕ,
        ((m : ℝ) + 1) ^ (1 / 2 : ℝ) ≤
          (‖T‖ / (Real.sqrt (3 / 4) * δ)) * ((m : ℝ) + 1) ^ (1 / q.toReal) := by
      intro m
      obtain ⟨idx, hmono, hnorm, horth⟩ :=
        exists_strictMono_almostOrthogonal g hweak hδ_pos hfreqδ m (m + 1)
      let u : MeasureTheory.lpUnitInterval 𝕜 2 := ∑ a : Fin (m + 1), g (idx a)
      have hu_sq : (3 / 4 : ℝ) * ((m : ℝ) + 1) * δ ^ 2 ≤ ‖u‖ ^ 2 := by
        have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_𝕜 := by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) u]
        rw [hre]
        dsimp [u]
        rw [sum_inner]
        simp_rw [inner_sum, map_sum]
        have hpair_ge (a b : Fin (m + 1)) :
            -(δ ^ 2 / (4 * ((m : ℝ) + 1))) ≤ RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 := by
          rcases lt_trichotomy a b with hab | rfl | hba
          · have h1 := (abs_le.1 (RCLike.abs_re_le_norm ⟪g (idx a), g (idx b)⟫_𝕜)).1
            linarith [horth a b hab]
          · rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]
            exact le_trans (neg_nonpos_of_nonneg (by positivity)) (sq_nonneg _)
          · have hnorm_symm : ‖⟪g (idx a), g (idx b)⟫_𝕜‖ = ‖⟪g (idx b), g (idx a)⟫_𝕜‖ := by
              rw [← inner_conj_symm, RCLike.norm_conj]
            have h1 := (abs_le.1 (RCLike.abs_re_le_norm ⟪g (idx a), g (idx b)⟫_𝕜)).1
            rw [hnorm_symm] at h1
            linarith [horth b a hba]
        have hsplit (a : Fin (m + 1)) :
            ∑ b : Fin (m + 1), RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 =
              RCLike.re ⟪g (idx a), g (idx a)⟫_𝕜 +
                ∑ b ∈ Finset.univ.erase a, RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hdiag : ((m : ℝ) + 1) * δ ^ 2 ≤
            ∑ a : Fin (m + 1), RCLike.re ⟪g (idx a), g (idx a)⟫_𝕜 := by
          calc ((m : ℝ) + 1) * δ ^ 2 = ∑ _a : Fin (m + 1), δ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_cast
            _ ≤ ∑ a : Fin (m + 1), ‖g (idx a)‖ ^ 2 := by
                gcongr with a
                exact hnorm a
            _ = ∑ a : Fin (m + 1), RCLike.re ⟪g (idx a), g (idx a)⟫_𝕜 :=
                Finset.sum_congr rfl fun a _ ↦ by rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]
        have hoff : -(((m : ℝ) + 1) * δ ^ 2 / 4) ≤
            ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
              RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 := by
          have hterm (a : Fin (m + 1)) :
              -((m : ℝ) * (δ ^ 2 / (4 * ((m : ℝ) + 1)))) ≤
                ∑ b ∈ Finset.univ.erase a, RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 := by
            calc -((m : ℝ) * (δ ^ 2 / (4 * ((m : ℝ) + 1))))
                = ∑ _b ∈ Finset.univ.erase a, -(δ ^ 2 / (4 * ((m : ℝ) + 1))) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_neg]
              _ ≤ ∑ b ∈ Finset.univ.erase a, RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 :=
                  Finset.sum_le_sum fun b _ ↦ hpair_ge a b
          have hsum_ge : ∑ _a : Fin (m + 1), -((m : ℝ) * (δ ^ 2 / (4 * ((m : ℝ) + 1)))) ≤
              ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
                RCLike.re ⟪g (idx a), g (idx b)⟫_𝕜 :=
            Finset.sum_le_sum fun a _ ↦ hterm a
          have heq : ∑ _a : Fin (m + 1), -((m : ℝ) * (δ ^ 2 / (4 * ((m : ℝ) + 1)))) =
              -((m : ℝ) * δ ^ 2 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
          have hle : -(((m : ℝ) + 1) * δ ^ 2 / 4) ≤ -((m : ℝ) * δ ^ 2 / 4) := by
            linarith [sq_nonneg δ]
          exact hle.trans (heq ▸ hsum_ge)
        linarith
      have hu_low : Real.sqrt (3 / 4) * δ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ ‖u‖ := by
        have hsq : (Real.sqrt (3 / 4) * δ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 =
            (3 / 4 : ℝ) * ((m : ℝ) + 1) * δ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            ← Real.rpow_natCast (((m : ℝ) + 1) ^ (1 / 2 : ℝ)) 2, Nat.cast_ofNat,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel two_ne_zero, Real.rpow_one]
          ring
        rw [← hsq] at hu_sq
        exact (sq_le_sq₀ (by positivity) (norm_nonneg u)).1 hu_sq
      have hu_upp : ‖u‖ ≤ ‖T‖ * ((m : ℝ) + 1) ^ (1 / q.toReal) := by
        have hu_eq : u = ι₂ (T (∑ a : Fin (m + 1), e (idx a))) := by
          simp [u, g, f, map_sum]
        rw [hu_eq]
        calc ‖ι₂ (T (∑ a : Fin (m + 1), e (idx a)))‖
            ≤ ‖T (∑ a : Fin (m + 1), e (idx a))‖ := norm_lpUnitIntervalEmbedTwo_le hp2 _
          _ ≤ ‖T‖ * ‖∑ a : Fin (m + 1), e (idx a)‖ := T.le_opNorm _
          _ = ‖T‖ * ((m : ℝ) + 1) ^ (1 / q.toReal) := by
              rw [norm_sum_lp_single hq0 hq_top hmono.injective]
              norm_cast
      have hcoeff : 0 < Real.sqrt (3 / 4) * δ :=
        mul_pos (Real.sqrt_pos.2 (by norm_num)) hδ_pos
      calc ((m : ℝ) + 1) ^ (1 / 2 : ℝ)
          ≤ (‖T‖ * ((m : ℝ) + 1) ^ (1 / q.toReal)) / (Real.sqrt (3 / 4) * δ) :=
            (le_div_iff₀ hcoeff).2 (by linarith)
        _ = (‖T‖ / (Real.sqrt (3 / 4) * δ)) * ((m : ℝ) + 1) ^ (1 / q.toReal) := by ring
    have hexp_le : (1 / 2 : ℝ) ≤ 1 / q.toReal := TauCeti.le_of_forall_rpow_le_mul_rpow hbound
    have hq_le2 : q.toReal ≤ 2 := (one_div_le_one_div two_pos hq_pos).1 hexp_le
    have hq_enn : q ≤ 2 := by
      simpa [ENNReal.toReal_ofNat] using (ENNReal.toReal_le_toReal hq_top ENNReal.ofNat_ne_top).1
        hq_le2
    exact not_le_of_gt hq2 hq_enn

end KadecPelczynski

/-! ### Section 4: Complemented $L^q[0, 1]$ Subspace Classification (Albiac--Kalton, Thm. 6.4.21) -/

section ClassificationHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem not_exists_leftInverse_lpUnitInterval_of_gt_two {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : 2 < q) (hqp : q < p) (hp_top : p ≠ ∞)
    (J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p)
    (P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q)
    (hPJ : ∀ x, P (J x) = x) : False := by
  have hq_top : q ≠ ∞ := (hqp.trans_le (le_of_lt (lt_of_le_of_ne le_top hp_top))).ne
  let ιq : lp (fun _ : ℕ ↦ 𝕜) q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q :=
    (dyadicSeqEmbed 𝕜 hq_top).toContinuousLinearMap
  let T : lp (fun _ : ℕ ↦ 𝕜) q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p := J.comp ιq
  have hP_pos : 0 < ‖P‖ + 1 := by positivity
  have hc_pos : 0 < (‖P‖ + 1)⁻¹ := inv_pos.2 hP_pos
  refine not_exists_boundedBelow_lp_lpUnitInterval 𝕜 hq2 hqp hp_top T hc_pos fun x ↦ ?_
  have hle : ‖x‖ ≤ (‖P‖ + 1) * ‖T x‖ := by
    calc ‖x‖ = ‖ιq x‖ := ((dyadicSeqEmbed 𝕜 hq_top).norm_map x).symm
      _ = ‖P (T x)‖ := by simp [T, ιq, hPJ]
      _ ≤ ‖P‖ * ‖T x‖ := P.le_opNorm _
      _ ≤ (‖P‖ + 1) * ‖T x‖ := by gcongr; linarith
  calc (‖P‖ + 1)⁻¹ * ‖x‖ ≤ (‖P‖ + 1)⁻¹ * ((‖P‖ + 1) * ‖T x‖) := by gcongr
    _ = ‖T x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul]

private lemma holderConjugate_lt_of_lt {r s r' s' : ℝ≥0∞} (hr : r.HolderConjugate r')
    (hs : s.HolderConjugate s') (hrs : r < s) : s' < r' := by
  by_contra hle
  push Not at hle
  have h1 : s⁻¹ < r⁻¹ := ENNReal.inv_lt_inv.2 hrs
  have h2 : s'⁻¹ ≤ r'⁻¹ := ENNReal.inv_le_inv.2 hle
  have hsum : s⁻¹ + s'⁻¹ < r⁻¹ + r'⁻¹ :=
    (add_le_add_right h2 (s⁻¹)).trans_lt
      (ENNReal.add_lt_add_right (ENNReal.inv_ne_top.2 hr.symm.ne_zero) h1)
  rw [hs.inv_add_inv_eq_one, hr.inv_add_inv_eq_one] at hsum
  exact lt_irrefl (1 : ℝ≥0∞) hsum

private lemma holderConjugate_lt_iff {r s r' s' : ℝ≥0∞} (hr : r.HolderConjugate r')
    (hs : s.HolderConjugate s') : s' < r' ↔ r < s :=
  ⟨fun h ↦ holderConjugate_lt_of_lt hs.symm hr.symm h,
   fun h ↦ holderConjugate_lt_of_lt hr hs h⟩

private theorem exists_leftInverse_dual_lpUnitInterval {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hq : 1 < q) (hq_top : q ≠ ∞)
    (J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p)
    (P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q)
    (hPJ : ∀ x, P (J x) = x) :
    let p' := p.conjExponent
    let q' := q.conjExponent
    ∃ (_ : Fact (1 ≤ p')) (_ : Fact (1 ≤ q'))
      (J' : MeasureTheory.lpUnitInterval 𝕜 q' →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p')
      (P' : MeasureTheory.lpUnitInterval 𝕜 p' →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q'),
      1 < p' ∧ p' ≠ ∞ ∧ 1 < q' ∧ q' ≠ ∞ ∧
        p.HolderConjugate p' ∧ q.HolderConjugate q' ∧
        ∀ y, P' (J' y) = y := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μIcc := MeasureTheory.isProbabilityMeasure_Icc_unit
  let p' := p.conjExponent
  let q' := q.conjExponent
  have hp_conj : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent hp.le
  have hq_conj : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hq.le
  have hp'_symm : p'.HolderConjugate p := hp_conj.symm
  have hq'_symm : q'.HolderConjugate q := hq_conj.symm
  have hp'1 : Fact (1 ≤ p') := ⟨hp_conj.symm.one_le⟩
  have hq'1 : Fact (1 ≤ q') := ⟨hq_conj.symm.one_le⟩
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp).ne
  have hq'_top : q' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ q).2 hq).ne
  have hp'_gt : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').1 hp_top.lt_top
  have hq'_gt : 1 < q' := (ENNReal.HolderConjugate.lt_top_iff_one_lt q q').1 hq_top.lt_top
  let e_p : MeasureTheory.lpUnitInterval 𝕜 p' ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (MeasureTheory.lpUnitInterval 𝕜 p) :=
    MeasureTheory.Lp.dualEquiv 𝕜 μIcc p' p hp hp_top
  let e_q : MeasureTheory.lpUnitInterval 𝕜 q' ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (MeasureTheory.lpUnitInterval 𝕜 q) :=
    MeasureTheory.Lp.dualEquiv 𝕜 μIcc q' q hq hq_top
  let J' : MeasureTheory.lpUnitInterval 𝕜 q' →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p' :=
    e_p.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 P).comp e_q.toContinuousLinearEquiv.toContinuousLinearMap)
  let P' : MeasureTheory.lpUnitInterval 𝕜 p' →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q' :=
    e_q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 J).comp e_p.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨hp'1, hq'1, J', P', hp'_gt, hp'_top, hq'_gt, hq'_top, hp_conj, hq_conj, fun y ↦ ?_⟩
  change e_q.symm ((ContinuousLinearMap.precomp 𝕜 J)
    (e_p (e_p.symm ((ContinuousLinearMap.precomp 𝕜 P) (e_q y))))) = y
  rw [e_p.apply_symm_apply]
  have hcomp : (ContinuousLinearMap.precomp 𝕜 J)
      ((ContinuousLinearMap.precomp 𝕜 P) (e_q y)) = e_q y :=
    ContinuousLinearMap.ext fun x ↦ by simp [hPJ x]
  rw [hcomp, e_q.symm_apply_apply]

private theorem eq_or_eq_two_of_hasLeftInverse_lpUnitInterval {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hq : 1 < q) (hq_top : q ≠ ∞)
    (J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p)
    (P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q)
    (hPJ : ∀ x, P (J x) = x) : q = p ∨ q = 2 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hqp_ne, hq2_ne⟩
  have h2_conj : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff]
    exact ENNReal.inv_two_add_inv_two
  rcases le_or_gt p 2 with hp2 | hp2
  · obtain ⟨hpq, hq2⟩ := le_of_hasLeftInverse_lpUnitInterval_of_le_two hq_top hp2 hPJ
    have hpq_lt : p < q := lt_of_le_of_ne hpq hqp_ne.symm
    have hq2_lt : q < 2 := lt_of_le_of_ne hq2 hq2_ne
    obtain ⟨hp'1, hq'1, J', P', hp'_gt, hp'_top, hq'_gt, hq'_top, hp_conj, hq_conj, hP'J'⟩ :=
      exists_leftInverse_dual_lpUnitInterval hp hp_top hq hq_top J P hPJ
    have h2_lt_q' : 2 < q.conjExponent := (holderConjugate_lt_iff hq_conj h2_conj).2 hq2_lt
    have hq'_lt_p' : q.conjExponent < p.conjExponent :=
      (holderConjugate_lt_iff hp_conj hq_conj).2 hpq_lt
    exact not_exists_leftInverse_lpUnitInterval_of_gt_two h2_lt_q' hq'_lt_p' hp'_top J' P' hP'J'
  · rcases le_or_gt q 2 with hq2 | hq2
    · have hq2_lt : q < 2 := lt_of_le_of_ne hq2 hq2_ne
      obtain ⟨hp'1, hq'1, J', P', hp'_gt, hp'_top, hq'_gt, hq'_top, hp_conj, hq_conj, hP'J'⟩ :=
        exists_leftInverse_dual_lpUnitInterval hp hp_top hq hq_top J P hPJ
      have hp'_lt_2 : p.conjExponent < 2 := (holderConjugate_lt_iff h2_conj hp_conj).2 hp2
      have h2_lt_q' : 2 < q.conjExponent := (holderConjugate_lt_iff hq_conj h2_conj).2 hq2_lt
      have hle2 :=
        (le_of_hasLeftInverse_lpUnitInterval_of_le_two hq'_top hp'_lt_2.le hP'J').2
      exact not_lt_of_ge hle2 h2_lt_q'
    · have hqp_le : q ≤ p :=
        le_of_hasLeftInverse_lpUnitInterval_of_two_le hp_top hq_top hp2.le hPJ
      have hqp_lt : q < p := lt_of_le_of_ne hqp_le hqp_ne
      exact not_exists_leftInverse_lpUnitInterval_of_gt_two hq2 hqp_lt hp_top J P hPJ

end ClassificationHelpers

/-- **Classification of complemented `L^q[0, 1]` subspaces of `L^p[0, 1]` (`1 < p, q < ∞`)**:
for finite exponents `1 < p, q < ∞` over `𝕜 ∈ {ℝ, ℂ}`, `lpUnitInterval 𝕜 p` contains a
topologically complemented subspace topologically linearly equivalent to `lpUnitInterval 𝕜 q` if
and only if `q = p` or `q = 2`. -/
theorem closedComplemented_equiv_lpUnitInterval_ennreal_iff (𝕜 : Type*) [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hq : 1 < q) (hq_top : q ≠ ∞) :
    (∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 p),
      W.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q)) ↔
      q = p ∨ q = 2 := by
  constructor
  · rintro ⟨W, ⟨P₀, hP₀⟩, ⟨e⟩⟩
    let J : MeasureTheory.lpUnitInterval 𝕜 q →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 p :=
      W.subtypeL.comp e.symm.toContinuousLinearMap
    let P : MeasureTheory.lpUnitInterval 𝕜 p →L[𝕜] MeasureTheory.lpUnitInterval 𝕜 q :=
      e.toContinuousLinearMap.comp P₀
    refine eq_or_eq_two_of_hasLeftInverse_lpUnitInterval hp hp_top hq hq_top J P fun x ↦ ?_
    have hx : P₀ (W.subtypeL (e.symm x)) = e.symm x := hP₀ (e.symm x)
    change e (P₀ (W.subtypeL (e.symm x))) = x
    rw [hx, e.apply_symm_apply]
  · rintro (hqp | hq2)
    · subst hqp
      exact ⟨⊤, Submodule.closedComplemented_top,
        ⟨{ toLinearEquiv :=
             Submodule.topEquiv (R := 𝕜) (M := MeasureTheory.lpUnitInterval 𝕜 q)
           continuous_toFun := continuous_subtype_val
           continuous_invFun := continuous_id.subtype_mk _ }⟩⟩
    · subst hq2
      obtain ⟨W, _, hW, ⟨eW⟩⟩ :=
        MeasureTheory.exists_closedComplemented_equiv_lp_two_lpUnitInterval 𝕜 hp hp_top
      obtain ⟨eL2⟩ := MeasureTheory.nonempty_lpUnitInterval_two_equiv_lp_two 𝕜
      exact ⟨W, hW, ⟨eW.trans eL2.symm⟩⟩

/-- Real-exponent form of `NormedSpace.closedComplemented_equiv_lpUnitInterval_ennreal_iff`
(Albiac--Kalton, *Topics in Banach Space Theory*, Theorem 6.4.21): for `1 < p, q`,
`L^p([0, 1]; 𝕜)` contains a topologically complemented subspace isomorphic to `L^q([0, 1]; 𝕜)` if
and only if `q = p` or `q = 2`. -/
theorem closedComplemented_equiv_lpUnitInterval_iff (𝕜 : Type*) [RCLike 𝕜]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    (∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)),
      W.ClosedComplemented ∧
        Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q))) ↔
      q = p ∨ q = 2 := by
  have hp' : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp
  have hq' : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).2 hq
  rw [closedComplemented_equiv_lpUnitInterval_ennreal_iff 𝕜 hp' ENNReal.ofReal_ne_top hq'
    ENNReal.ofReal_ne_top]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ENNReal.ofReal_eq_ofReal_iff (zero_lt_one.trans hq).le (zero_lt_one.trans hp).le,
    ENNReal.ofReal_eq_ofReal_iff (zero_lt_one.trans hq).le (by norm_num)]

end NormedSpace

end
