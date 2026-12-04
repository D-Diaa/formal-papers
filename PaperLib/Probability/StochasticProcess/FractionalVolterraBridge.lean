module

public import PaperLib.Analysis.Holder.WeightedPower
public import PaperLib.Probability.StochasticCalculus.KadotaShepp
public import PaperLib.Probability.StochasticCalculus.YershovEquivalence
public import PaperLib.Probability.StochasticProcess.FractionalVolterraBrownian
public import PaperLib.Probability.StochasticProcess.FractionalVolterraInversion

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Fractional Volterra Path-Space Bridge and Law Transfer Theorems

Constructs the Borel measurable pathwise Volterra transport map
`ProbabilityTheory.volterraPathMap` on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` sending the underlying
standard Brownian motion `B = fbmUnderlyingBrownian H W` to `x₀ + W` almost surely, computes
its action on linear and regular drifts, and proves the fractional Kadota--Shepp absolute
continuity and fractional Yershov equivalence transfer theorems on `C(Set.Icc (0 : ℝ≥0) T, ℝ)`.

## Main definitions

* `ProbabilityTheory.volterraPathMap H T x₀`: the Borel measurable pathwise inverse Volterra map
  on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` returning `t ↦ x₀ + bmPathToFBM H y t` on the Borel `F_σ` locus
  of paths vanishing at `0` with Hölder regularity strictly exceeding `|H - 1 / 2|` (and `0` off
  that locus).

## Main results

* `ProbabilityTheory.measurable_volterraPathMap`: Borel measurability of `volterraPathMap H T x₀`.
* `ProbabilityTheory.bmPathToFBM_congr`: pathwise locality of `bmPathToFBM H · t` on `[0, t]`.
* `ProbabilityTheory.ae_bmPathToFBM_fbmUnderlyingBrownian`,
  `ProbabilityTheory.ae_volterraPathMap_fbmUnderlyingBrownian`,
  `ProbabilityTheory.map_volterraPathMap_continuousPathLaw_fbmUnderlyingBrownian`: almost sure
  recovery of `x₀ + W` from `fbmUnderlyingBrownian H W` via `volterraPathMap H T x₀`.
* `ProbabilityTheory.fbmPathB_linearDrift`: exact image of a linear drift `s ↦ a * s` under the
  forward Brownian reduction operator `fbmPathB H`.
* `ProbabilityTheory.ae_volterraPathMap_add_integral`,
  `ProbabilityTheory.continuousPathLaw_absolutelyContinuous_of_underlyingBrownian`,
  `ProbabilityTheory.continuousPathLaw_equivalent_of_underlyingBrownian`: absolute continuity and
  mutual equivalence on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` via transport along `volterraPathMap`.
* `ProbabilityTheory.exists_volterraBridge_witness`: canonical fractional Brownian witness on
  `ℝ≥0 → ℝ` jointly satisfying all Volterra bridge and law equivalence hypotheses.
-/

open MeasureTheory Set Filter Topology NNReal ENNReal TauCeti TauCeti.Probability
open scoped Real ProbabilityTheory

public section

namespace ProbabilityTheory

/-! ### Private Hölder, Borel, and integral helpers -/

private noncomputable def volterraExp (H : ℝ) (n : ℕ) : ℝ :=
  |H - 1 / 2| + (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2)

private lemma volterraExp_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (n : ℕ) :
    0 < volterraExp H n := by
  have hhalf : |H - 1 / 2| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hpos : 0 < (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2) :=
    div_pos (sub_pos.mpr hhalf) (by positivity)
  exact add_pos_of_nonneg_of_pos (abs_nonneg _) hpos

private lemma abs_sub_half_lt_volterraExp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (n : ℕ) :
    |H - 1 / 2| < volterraExp H n := by
  have hhalf : |H - 1 / 2| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hhalf) (by positivity))

private lemma volterraExp_lt_half {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (n : ℕ) :
    volterraExp H n < 1 / 2 := by
  have hhalf : |H - 1 / 2| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hpos : 0 < 1 / 2 - |H - 1 / 2| := sub_pos.mpr hhalf
  have hdiv : (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2) < 1 / 2 - |H - 1 / 2| := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from n.cast_nonneg]
  dsimp only [volterraExp]; linarith

private lemma exists_volterraExp_le {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hγ : |H - 1 / 2| < γ) : ∃ n : ℕ, volterraExp H n ≤ γ := by
  have hhalf : |H - 1 / 2| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  set δ : ℝ := min γ (1 / 2) - |H - 1 / 2|
  have hδ : 0 < δ := sub_pos.mpr (lt_min hγ hhalf)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 2 - |H - 1 / 2|) / δ)
  refine ⟨n, ?_⟩
  have hlt : (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hn1 : 1 / 2 - |H - 1 / 2| < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    nlinarith
  have hδ_le : δ ≤ γ - |H - 1 / 2| := sub_le_sub_right (min_le_left _ _) _
  dsimp only [volterraExp]; linarith

private noncomputable def volterraExt (T : ℝ≥0) (y : C(Set.Icc (0 : ℝ≥0) T, ℝ)) (s : ℝ) : ℝ :=
  y ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩

private def volterraPathSet (H : ℝ) (T : ℝ≥0) : Set C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  {y | y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 ∧ ∃ n C : ℕ, ∀ s t : Set.Icc (0 : ℝ≥0) T,
    |y t - y s| ≤ (C : ℝ) * |(t : ℝ) - (s : ℝ)| ^ volterraExp H n}

private lemma measurableSet_volterraPathSet (H : ℝ) (T : ℝ≥0) :
    MeasurableSet (volterraPathSet H T) := by
  have heq : volterraPathSet H T =
      {y : C(Set.Icc (0 : ℝ≥0) T, ℝ) | y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0} ∩
      ⋃ n : ℕ, ⋃ C : ℕ, ⋂ s : Set.Icc (0 : ℝ≥0) T, ⋂ t : Set.Icc (0 : ℝ≥0) T,
        {y : C(Set.Icc (0 : ℝ≥0) T, ℝ) |
          |y t - y s| ≤ (C : ℝ) * |(t : ℝ) - (s : ℝ)| ^ volterraExp H n} := by
    ext y; simp [volterraPathSet]
  rw [heq]
  refine (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet.inter ?_
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun C ↦ IsClosed.measurableSet ?_
  refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ ?_
  exact isClosed_le
    ((continuous_eval_const t).sub (continuous_eval_const s)).abs continuous_const

private lemma holderOnWith_ext_of_mem {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {T : ℝ≥0}
    {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hy : y ∈ volterraPathSet H T) :
    volterraExt T y 0 = 0 ∧ ∃ n : ℕ, ∃ K : ℝ≥0,
      HolderOnWith K (volterraExp H n).toNNReal (volterraExt T y) (Icc (0 : ℝ) (T : ℝ)) := by
  obtain ⟨hy0, n, C, hC⟩ := hy
  refine ⟨by simpa [volterraExt] using hy0, n, (C : ℝ≥0), ?_⟩
  rw [holderOnWith_iff_dist_le]
  intro x hx z hz
  have hx_nn : x.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hx.2
  have hz_nn : z.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hz.2
  let x' : Set.Icc (0 : ℝ≥0) T := ⟨x.toNNReal, ⟨zero_le, hx_nn⟩⟩
  let z' : Set.Icc (0 : ℝ≥0) T := ⟨z.toNNReal, ⟨zero_le, hz_nn⟩⟩
  have hbx : volterraExt T y x = y x' := by
    dsimp only [volterraExt]; congr 1; exact Subtype.ext (min_eq_left hx_nn)
  have hbz : volterraExt T y z = y z' := by
    dsimp only [volterraExt]; congr 1; exact Subtype.ext (min_eq_left hz_nn)
  rw [Real.dist_eq, Real.dist_eq, hbx, hbz,
    Real.coe_toNNReal _ (volterraExp_pos hH0 hH1 n).le, NNReal.coe_natCast]
  have hxz : (x'.1 : ℝ) - (z'.1 : ℝ) = x - z := by
    dsimp only [x', z']; rw [Real.coe_toNNReal x hx.1, Real.coe_toNNReal z hz.1]
  simpa only [hxz] using hC z' x'

private lemma mem_volterraPathSet_of_bound {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {T : ℝ≥0}
    {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hy0 : y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0)
    {γ C : ℝ} (hγ : |H - 1 / 2| < γ)
    (hhold : ∀ s t : Set.Icc (0 : ℝ≥0) T, |y t - y s| ≤ C * |(t : ℝ) - (s : ℝ)| ^ γ) :
    y ∈ volterraPathSet H T := by
  obtain ⟨n, hn⟩ := exists_volterraExp_le hH0 hH1 hγ
  have hε : 0 < volterraExp H n := volterraExp_pos hH0 hH1 n
  let M : ℕ := Nat.ceil (max C 0 * (max (T : ℝ) 1) ^ (γ - volterraExp H n))
  refine ⟨hy0, n, M, fun s t ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with hd0 | hd_pos
  · have hts : t = s := by
      have hsub : (t : ℝ) - (s : ℝ) = 0 := abs_eq_zero.mp hd0.symm
      exact Subtype.ext (NNReal.coe_injective (sub_eq_zero.mp hsub))
    subst hts
    simp only [sub_self, abs_zero]
    positivity
  have hd_le : |(t : ℝ) - (s : ℝ)| ≤ max (T : ℝ) 1 := by
    have h1 : |(t : ℝ) - (s : ℝ)| ≤ (T : ℝ) := abs_le.mpr
      ⟨by linarith [t.2.1, s.2.2, show (0 : ℝ) ≤ (t.1 : ℝ) from t.1.coe_nonneg,
        show (s.1 : ℝ) ≤ (T : ℝ) from s.2.2],
       by linarith [t.2.2, s.2.1, show (0 : ℝ) ≤ (s.1 : ℝ) from s.1.coe_nonneg,
        show (t.1 : ℝ) ≤ (T : ℝ) from t.2.2]⟩
    exact h1.trans (le_max_left _ _)
  have hpow : |(t : ℝ) - (s : ℝ)| ^ γ =
      |(t : ℝ) - (s : ℝ)| ^ volterraExp H n *
        |(t : ℝ) - (s : ℝ)| ^ (γ - volterraExp H n) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hdiff_pow : |(t : ℝ) - (s : ℝ)| ^ (γ - volterraExp H n) ≤
      (max (T : ℝ) 1) ^ (γ - volterraExp H n) :=
    Real.rpow_le_rpow hd_pos.le hd_le (sub_nonneg.mpr hn)
  have hbase : |y t - y s| ≤ max C 0 * |(t : ℝ) - (s : ℝ)| ^ γ :=
    (hhold s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hd_pos.le _))
  calc
    |y t - y s| ≤ max C 0 * (|(t : ℝ) - (s : ℝ)| ^ volterraExp H n *
          |(t : ℝ) - (s : ℝ)| ^ (γ - volterraExp H n)) := by rwa [← hpow]
    _ ≤ max C 0 * (|(t : ℝ) - (s : ℝ)| ^ volterraExp H n *
          (max (T : ℝ) 1) ^ (γ - volterraExp H n)) := by
          gcongr
    _ = (max C 0 * (max (T : ℝ) 1) ^ (γ - volterraExp H n)) *
          |(t : ℝ) - (s : ℝ)| ^ volterraExp H n := by ring
    _ ≤ (M : ℝ) * |(t : ℝ) - (s : ℝ)| ^ volterraExp H n :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg hd_pos.le _)

private lemma continuous_volterraPath_of_mem {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {T : ℝ≥0}
    (x₀ : ℝ) {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hy : y ∈ volterraPathSet H T) :
    Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦
      x₀ + bmPathToFBM H (volterraExt T y) (t.1 : ℝ)) := by
  obtain ⟨hy0, n, K, hhold⟩ := holderOnWith_ext_of_mem hH0 hH1 hy
  have hcont := (bmPathToFBM_continuousOn hH0 hH1 T.coe_nonneg hy0
    (volterraExp_pos hH0 hH1 n) (abs_sub_half_lt_volterraExp hH0 hH1 n) hhold).2
  have hsub : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ (t.1 : ℝ)) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  exact continuous_const.add (hcont.comp_continuous hsub fun t ↦ ⟨t.1.coe_nonneg, t.2.2⟩)

private lemma stronglyMeasurable_bmPathToY_uncurry (H : ℝ) (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      bmPathToY H (volterraExt T p.2) p.1) := by
  let b_eval : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ := fun q ↦
    q.2 ⟨min q.1.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩
  have hb_cont : Continuous b_eval := by
    refine continuous_eval.comp (Continuous.prodMk continuous_snd ?_)
    exact Continuous.subtype_mk
      ((continuous_real_toNNReal.comp continuous_fst).min continuous_const) _
  have hb_sm : StronglyMeasurable b_eval := hb_cont.measurable.stronglyMeasurable
  have hb_q : StronglyMeasurable
      (fun q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦ b_eval (q.1, q.2.2)) :=
    hb_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hb_p : StronglyMeasurable
      (fun q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦ b_eval (q.2.1, q.2.2)) :=
    hb_sm.comp_measurable measurable_snd
  have hker : StronglyMeasurable
      (fun q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦
        (q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)) :=
    (by fun_prop : Measurable fun q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦
      (q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)).stronglyMeasurable
  have hS1 : MeasurableSet
      {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) | 0 < q.1 ∧ q.1 < q.2.1 / 2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_fst.comp measurable_snd).div_const 2))
  have hS2 : MeasurableSet
      {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) | q.2.1 / 2 < q.1 ∧ q.1 < q.2.1} :=
    (measurableSet_lt ((measurable_fst.comp measurable_snd).div_const 2) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
  have hI1 : StronglyMeasurable (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      ∫ s in Ioo 0 (p.1 / 2), (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
        volterraExt T p.2 s) := by
    have h := StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ))
      (f := fun (s : ℝ) (p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦
        Set.indicator {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) |
          0 < q.1 ∧ q.1 < q.2.1 / 2}
          (fun q ↦ ((q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)) *
            b_eval (q.1, q.2.2)) (s, p))
      ((hker.mul hb_q).indicator hS1)
    have heq : (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        ∫ s in Ioo 0 (p.1 / 2), (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          volterraExt T p.2 s) =
        fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦ ∫ s : ℝ,
          Set.indicator {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) |
            0 < q.1 ∧ q.1 < q.2.1 / 2}
            (fun q ↦ ((q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)) *
              b_eval (q.1, q.2.2)) (s, p) := by
      ext p; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]; congr 1
    rw [heq]; exact h
  have hI2 : StronglyMeasurable (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      ∫ s in Ioo (p.1 / 2) p.1, (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
        (volterraExt T p.2 s - volterraExt T p.2 p.1)) := by
    have h := StronglyMeasurable.integral_prod_left (μ := (volume : Measure ℝ))
      (f := fun (s : ℝ) (p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) ↦
        Set.indicator {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) |
          q.2.1 / 2 < q.1 ∧ q.1 < q.2.1}
          (fun q ↦ ((q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)) *
            (b_eval (q.1, q.2.2) - b_eval (q.2.1, q.2.2))) (s, p))
      ((hker.mul (hb_q.sub hb_p)).indicator hS2)
    have heq : (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        ∫ s in Ioo (p.1 / 2) p.1, (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          (volterraExt T p.2 s - volterraExt T p.2 p.1)) =
        fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦ ∫ s : ℝ,
          Set.indicator {q : ℝ × (ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ)) |
            q.2.1 / 2 < q.1 ∧ q.1 < q.2.1}
            (fun q ↦ ((q.2.1 - q.1) ^ (H - 3 / 2) * q.1 ^ (-1 / 2 - H)) *
              (b_eval (q.1, q.2.2) - b_eval (q.2.1, q.2.2))) (s, p) := by
      ext p; rw [← MeasureTheory.integral_indicator measurableSet_Ioo]; congr 1
    rw [heq]; exact h
  have hinner : StronglyMeasurable (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      fbmConstCH H * (b_eval p - (1 / 2 - H) * p.1 * (
        (∫ s in Ioo 0 (p.1 / 2), (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          volterraExt T p.2 s) +
        ∫ s in Ioo (p.1 / 2) p.1, (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          (volterraExt T p.2 s - volterraExt T p.2 p.1)))) :=
    stronglyMeasurable_const.mul
      (hb_sm.sub ((stronglyMeasurable_const.mul measurable_fst.stronglyMeasurable).mul
        (hI1.add hI2)))
  have hite : StronglyMeasurable (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      if p.1 ≤ 0 then 0 else fbmConstCH H * (b_eval p - (1 / 2 - H) * p.1 * (
        (∫ s in Ioo 0 (p.1 / 2), (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          volterraExt T p.2 s) +
        ∫ s in Ioo (p.1 / 2) p.1, (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
          (volterraExt T p.2 s - volterraExt T p.2 p.1)))) :=
    StronglyMeasurable.ite (measurableSet_le measurable_fst measurable_const)
      stronglyMeasurable_const hinner
  have heq : (fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦ bmPathToY H (volterraExt T p.2) p.1) =
      fun p : ℝ × C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        if p.1 ≤ 0 then 0 else fbmConstCH H * (b_eval p - (1 / 2 - H) * p.1 * (
          (∫ s in Ioo 0 (p.1 / 2), (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
            volterraExt T p.2 s) +
          ∫ s in Ioo (p.1 / 2) p.1, (p.1 - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) *
            (volterraExt T p.2 s - volterraExt T p.2 p.1))) := by
    ext p
    by_cases hp : p.1 ≤ 0
    · rw [bmPathToY_of_le hp]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
    · rw [bmPathToY_apply_of_pos (lt_of_not_ge hp)]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm
  rw [heq]; exact hite

private lemma integrableOn_Ioc_nnvolume_iff {f : ℝ≥0 → ℝ} {T : ℝ≥0} :
    IntegrableOn f (Set.Ioc 0 T) nnvolume ↔
      IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  have hIoc_inter : Set.Ioc (0 : ℝ) (T : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (T : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ)) = Set.Ioc 0 T := by ext x; simp
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff
    (f := fun s : ℝ ↦ f s.toNNReal) (μ := nnvolume) (s := Set.Ioc (0 : ℝ) (T : ℝ))
  rw [hpre] at h1
  have hfun : ((fun s : ℝ ↦ f s.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ)) = f :=
    funext fun x ↦ by rw [Function.comp_apply, Real.toNNReal_coe]
  rw [hfun] at h1
  rw [IntegrableOn, map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    hIoc_inter] at h1
  exact h1.symm.trans (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).symm

private lemma integral_Ioc_nnvolume_eq_Ioo {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf_meas : AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal)
      (volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ)))) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), f s.toNNReal := by
  have hIoc_inter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ)) = Set.Ioc 0 t := by ext x; simp
  have hres_eq : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc 0 (t : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hIoc_inter]
  set g : ℝ → ℝ := hf_meas.mk (fun s ↦ f s.toNNReal)
  have hg_meas : Measurable g := hf_meas.stronglyMeasurable_mk.measurable
  have hmap_res : (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc, hres_eq]
  have hae_nn : (fun s : ℝ≥0 ↦ f s) =ᵐ[nnvolume.restrict (Set.Ioc 0 t)] fun s ↦ g (s : ℝ) := by
    have h1 : (fun x : ℝ ↦ f x.toNNReal) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))] g := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hf_meas.ae_eq_mk
    rw [← hmap_res] at h1
    filter_upwards [ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1] with s hs
    simpa [Real.toNNReal_coe] using hs
  change (∫ s : ℝ≥0, f s ∂(nnvolume.restrict (Set.Ioc 0 t))) = _
  rw [integral_congr_ae hae_nn,
    ← integral_map NNReal.continuous_coe.measurable.aemeasurable hg_meas.aestronglyMeasurable,
    hmap_res, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact (integral_congr_ae hf_meas.ae_eq_mk).symm

private lemma holderOnWith_setIntegral_rpow_bound {T M p : ℝ} {β' : ℝ → ℝ}
    (_hT : 0 ≤ T) (hp : -1 < p)
    (hβ'_meas : AEStronglyMeasurable β' (volume.restrict (Set.Ioo 0 T)))
    (hβ'_bdd : ∀ s ∈ Set.Ioo 0 T, |β' s| ≤ M * s ^ p) :
    IntegrableOn β' (Set.Ioo 0 T) ∧
      ∃ C : ℝ, ∀ u v : ℝ, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T →
        |(∫ r in Set.Ioo 0 v, β' r) - ∫ r in Set.Ioo 0 u, β' r| ≤
          C * |v - u| ^ (min 1 (p + 1)) := by
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hdom : IntegrableOn (fun s : ℝ ↦ M₀ * s ^ p) (Set.Ioo 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := T)).1.mono_set
      Ioo_subset_Ioc_self).const_mul M₀
  have hβ'_int : IntegrableOn β' (Set.Ioo 0 T) := by
    refine hdom.mono' hβ'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hβ'_bdd s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _))
  have hsplit : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      (∫ r in Set.Ioo 0 b, β' r) - ∫ r in Set.Ioo 0 a, β' r = ∫ r in Set.Ioo a b, β' r := by
    intro a b ha hab hbT
    have hgb : IntegrableOn β' (Set.Ioc 0 b) :=
      (hβ'_int.mono_set (Ioo_subset_Ioo_right hbT)).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc ha hab,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hgb.mono_set (Ioc_subset_Ioc_right hab)) (hgb.mono_set (Ioc_subset_Ioc_left ha))]
    ring
  have hle : ∀ {u v : ℝ}, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T → u ≤ v →
      |(∫ r in Set.Ioo 0 v, β' r) - ∫ r in Set.Ioo 0 u, β' r| ≤
        max (M₀ / (p + 1)) (M₀ * T ^ p) * |v - u| ^ (min 1 (p + 1)) := by
    intro u v hu hv huv
    rw [hsplit hu.1 huv hv.2, abs_of_nonneg (sub_nonneg.mpr huv)]
    have hdom_uv : IntegrableOn (fun s : ℝ ↦ M₀ * s ^ p) (Set.Ioo u v) :=
      hdom.mono_set (Ioo_subset_Ioo hu.1 hv.2)
    have hβ'_uv : IntegrableOn β' (Set.Ioo u v) := hβ'_int.mono_set (Ioo_subset_Ioo hu.1 hv.2)
    have h1 : |∫ r in Set.Ioo u v, β' r| ≤ ∫ r in Set.Ioo u v, M₀ * r ^ p := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hβ'_uv.norm hdom_uv measurableSet_Ioo fun r hr ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hβ'_bdd r ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hu.1.trans hr.1.le) _))
    by_cases hp0 : p ≤ 0
    · have hmin : min 1 (p + 1) = p + 1 := min_eq_right (by linarith)
      rw [hmin]
      have hpow_int : (∫ r in Set.Ioo u v, M₀ * r ^ p) =
          (M₀ / (p + 1)) * (v ^ (p + 1) - u ^ (p + 1)) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le huv, integral_rpow (Or.inl hp)]
        ring
      have hsub : v ^ (p + 1) - u ^ (p + 1) ≤ (v - u) ^ (p + 1) := by
        have hadd := Real.rpow_add_le_add_rpow hu.1 (sub_nonneg.mpr huv) (by linarith : 0 ≤ p + 1)
          (by linarith : p + 1 ≤ 1)
        rw [add_sub_cancel] at hadd; linarith
      refine h1.trans (hpow_int.symm ▸ ?_)
      refine (mul_le_mul_of_nonneg_left hsub (div_nonneg hM₀_nn (by linarith))).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
    · have hp_pos : 0 < p := lt_of_not_ge hp0
      have hmin : min 1 (p + 1) = 1 := min_eq_left (by linarith)
      rw [hmin, Real.rpow_one]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ M₀ * T ^ p) (Set.Ioo u v) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have h2 : (∫ r in Set.Ioo u v, M₀ * r ^ p) ≤ ∫ _ in Set.Ioo u v, M₀ * T ^ p := by
        refine setIntegral_mono_on hdom_uv hconst_int measurableSet_Ioo fun r hr ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hu.1.trans hr.1.le) (hr.2.le.trans hv.2) hp_pos.le) hM₀_nn
      have h3 : (∫ _ in Set.Ioo u v, M₀ * T ^ p) = (M₀ * T ^ p) * (v - u) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huv), mul_comm]
      exact h1.trans (h2.trans (h3.symm ▸
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr huv)))
  refine ⟨hβ'_int, max (M₀ / (p + 1)) (M₀ * T ^ p), fun u v hu hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · exact hle hu hv huv
  · rw [abs_sub_comm (∫ r in Set.Ioo 0 v, β' r), abs_sub_comm v u]
    exact hle hv hu hvu

private lemma aestronglyMeasurable_toNNReal_of_isProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β' : ℝ≥0 → Ω → ℝ} (hβ'_prog : IsProgressive ℱ β') (T : ℝ≥0)
    (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ β' s.toNNReal ω)
      (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))) := by
  let _ : MeasurableSpace Ω := ℱ T
  have hm_pair : Measurable (fun s : ℝ ↦ ((⟨min s.toNNReal T, min_le_right _ _⟩ : Set.Iic T), ω)) :=
    ((continuous_real_toNNReal.min continuous_const).measurable.subtype_mk).prodMk measurable_const
  have hm : Measurable (fun s : ℝ ↦ β' (min s.toNNReal T) ω) :=
    (hβ'_prog T).comp hm_pair
  refine hm.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)]

private lemma adapted_integral_Ioc_of_isProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {β' : ℝ≥0 → Ω → ℝ} (hβ'_prog : IsProgressive ℱ β') :
    Adapted ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  let F : ℝ≥0 → Ω → ℝ := fun s ω ↦ if 0 < s ∧ s ≤ t then β' (min s t) ω else 0
  have hf_meas : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ t} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    have hsub : Measurable (fun p : ℝ≥0 × Ω ↦ (⟨min p.1 t, min_le_right p.1 t⟩ : Set.Iic t)) :=
      (measurable_fst.min measurable_const).subtype_mk
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦ β' (min p.1 t) p.2) :=
      (hβ'_prog t).comp (hsub.prodMk measurable_snd)
    exact Measurable.ite hS hm measurable_const
  have hsm := StronglyMeasurable.integral_prod_left (μ := nnvolume) hf_meas.stronglyMeasurable
  have heq : (fun ω ↦ ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume) =
      fun ω ↦ ∫ s : ℝ≥0, F s ω ∂nnvolume := by
    ext ω
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : 0 < s ∧ s ≤ t
    · rw [Set.indicator_of_mem hs]
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs hn), min_eq_left hs.2]
    · rw [Set.indicator_of_notMem hs]
      dsimp only [F]
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hs)]
  change Measurable (fun ω ↦ ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume)
  rw [heq]; exact hsm.measurable

private lemma holderOnWith_real_toNNReal {γ C : ℝ≥0} {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : HolderOnWith C γ f (Icc 0 T)) :
    HolderOnWith C γ (fun s : ℝ ↦ f s.toNNReal) (Icc (0 : ℝ) (T : ℝ)) := by
  intro x hx y hy
  have hx' : x.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
  have hy' : y.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hy.2⟩
  have hed : edist x.toNNReal y.toNNReal = edist x y := by
    rw [edist_dist, edist_dist, NNReal.dist_eq, Real.dist_eq,
      Real.coe_toNNReal x hx.1, Real.coe_toNNReal y hy.1]
  simpa only [hed] using hf x.toNNReal hx' y.toNNReal hy'

private lemma holderOnWith_to_forall_le {γ C : ℝ≥0} {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : HolderOnWith C γ f (Icc 0 T)) :
    ∀ s t : Set.Icc (0 : ℝ≥0) T, |f t.1 - f s.1| ≤ (C : ℝ) * |(t.1 : ℝ) - (s.1 : ℝ)| ^ (γ : ℝ) := by
  rw [holderOnWith_iff_dist_le] at hf
  intro s t
  simpa only [Real.dist_eq, NNReal.dist_eq] using hf t.1 t.2 s.1 s.2

/-! ### Path-space Volterra transport map and Borel measurability -/

/-- The Borel measurable pathwise Volterra transport map on `C(Set.Icc (0 : ℝ≥0) T, ℝ)`,
sending paths vanishing at `0` with Hölder exponent strictly above `|H - 1 / 2|` (for
`0 < H < 1`) to `t ↦ x₀ + bmPathToFBM H y t`, and defaulting to `0` off that Borel `F_σ` locus. -/
noncomputable def volterraPathMap (H : ℝ) (T : ℝ≥0) (x₀ : ℝ)
    (y : C(Set.Icc (0 : ℝ≥0) T, ℝ)) : C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  let _ := Classical.propDecidable
  if 0 < H ∧ H < 1 ∧
      y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 ∧ ∃ n C : ℕ, ∀ s t : Set.Icc (0 : ℝ≥0) T,
        |y t - y s| ≤ (C : ℝ) *
          |(t : ℝ) - (s : ℝ)| ^ (|H - 1 / 2| + (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2)) then
    ContinuousMap.mkD
      (fun t : Set.Icc (0 : ℝ≥0) T ↦
        x₀ + bmPathToFBM H
          (fun s : ℝ ↦ y ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩) (t.1 : ℝ)) 0
  else 0

/-- Definitional unfolding of `ProbabilityTheory.volterraPathMap`. -/
theorem volterraPathMap_def (H : ℝ) (T : ℝ≥0) (x₀ : ℝ) :
    volterraPathMap H T x₀ = fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
      let _ := Classical.propDecidable
      if 0 < H ∧ H < 1 ∧
          y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 ∧ ∃ n C : ℕ, ∀ s t : Set.Icc (0 : ℝ≥0) T,
            |y t - y s| ≤ (C : ℝ) *
              |(t : ℝ) - (s : ℝ)| ^ (|H - 1 / 2| + (1 / 2 - |H - 1 / 2|) / ((n : ℝ) + 2)) then
        ContinuousMap.mkD (fun t : Set.Icc (0 : ℝ≥0) T ↦
          x₀ + bmPathToFBM H
            (fun s : ℝ ↦ y ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩) (t.1 : ℝ)) 0
      else 0 := by
  rfl

private lemma volterraPathMap_of_mem {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T : ℝ≥0) (x₀ : ℝ)
    {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hy : y ∈ volterraPathSet H T) :
    volterraPathMap H T x₀ y =
      ContinuousMap.mkD
        (fun t : Set.Icc (0 : ℝ≥0) T ↦ x₀ + bmPathToFBM H (volterraExt T y) (t.1 : ℝ)) 0 := by
  rw [volterraPathMap_def]
  dsimp only
  split_ifs with hc
  · rfl
  · exact absurd ⟨hH0, hH1, hy.1, hy.2⟩ hc

private lemma volterraPathMap_of_not_mem (H : ℝ) (T : ℝ≥0) (x₀ : ℝ)
    {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (h : ¬ (0 < H ∧ H < 1 ∧ y ∈ volterraPathSet H T)) :
    volterraPathMap H T x₀ y = 0 := by
  rw [volterraPathMap_def]
  dsimp only
  split_ifs with hc
  · exact absurd ⟨hc.1, hc.2.1, hc.2.2⟩ h
  · rfl

/-- Pointwise evaluation of `volterraPathMap H T x₀ y` on any path `y` vanishing at `0` and
satisfying a Hölder bound of exponent `γ > |H - 1 / 2|` on `Set.Icc (0 : ℝ≥0) T`. -/
theorem volterraPathMap_apply {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (T : ℝ≥0) (x₀ : ℝ)
    {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)} (hy0 : y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0)
    {γ C : ℝ} (hγ : |H - 1 / 2| < γ)
    (hhold : ∀ s t : Set.Icc (0 : ℝ≥0) T, |y t - y s| ≤ C * |(t : ℝ) - (s : ℝ)| ^ γ)
    (t : Set.Icc (0 : ℝ≥0) T) :
    volterraPathMap H T x₀ y t =
      x₀ + bmPathToFBM H
        (fun s : ℝ ↦ y ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩) (t.1 : ℝ) := by
  have hy : y ∈ volterraPathSet H T := mem_volterraPathSet_of_bound hH0 hH1 hy0 hγ hhold
  rw [volterraPathMap_of_mem hH0 hH1 T x₀ hy,
    ContinuousMap.mkD_of_continuous (continuous_volterraPath_of_mem hH0 hH1 x₀ hy)]
  rfl

/-- Pathwise locality of `bmPathToFBM H · t`: if `b₁` and `b₂` agree on `Set.Icc 0 t`, then
`bmPathToFBM H b₁ t = bmPathToFBM H b₂ t`. -/
theorem bmPathToFBM_congr {H t : ℝ} {b₁ b₂ : ℝ → ℝ}
    (hb : ∀ s ∈ Icc 0 t, b₁ s = b₂ s) :
    bmPathToFBM H b₁ t = bmPathToFBM H b₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bmPathToFBM_apply, bmPathToFBM_apply, yPathToFBM_of_le ht, yPathToFBM_of_le ht]
  have hY : ∀ u ∈ Ioc 0 t, bmPathToY H b₁ u = bmPathToY H b₂ u := by
    intro u hu
    have hI1 :
        (∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₁ s) =
        ∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₂ s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hb s ⟨hs.1.le, hs.2.le.trans ((half_lt_self hu.1).le.trans hu.2)⟩]
    have hI2 :
        (∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s - b₁ u)) =
        ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₂ s - b₂ u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hb s ⟨(half_pos hu.1).le.trans hs.1.le, hs.2.le.trans hu.2⟩, hb u ⟨hu.1.le, hu.2⟩]
    rw [bmPathToY_apply_of_pos hu.1, bmPathToY_apply_of_pos hu.1,
      hI1, hI2, hb u ⟨hu.1.le, hu.2⟩]
  have hInt :
      (∫ u in Ioo 0 t, u ^ (H - 3 / 2) * bmPathToY H b₁ u) =
      ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * bmPathToY H b₂ u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hY u ⟨hu.1, hu.2.le⟩]
  rw [bmPathToFBM_apply, bmPathToFBM_apply, yPathToFBM_apply_of_pos ht,
    yPathToFBM_apply_of_pos ht, hY t ⟨ht, le_rfl⟩, hInt]

/-- Non-anticipativity of `volterraPathMap`: for `t ≤ r` and any `γ`-Hölder path `y` vanishing
at `0` (`|H - 1 / 2| < γ`), `volterraPathMap H T x₀ (truncateContinuousPath T r y) t` agrees
with `volterraPathMap H T x₀ y t`. -/
theorem volterraPathMap_truncateContinuousPath_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (T r : ℝ≥0) (x₀ : ℝ) {y : C(Set.Icc (0 : ℝ≥0) T, ℝ)}
    (hy0 : y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0) {γ C : ℝ} (hγ : |H - 1 / 2| < γ)
    (hhold : ∀ s t : Set.Icc (0 : ℝ≥0) T, |y t - y s| ≤ C * |(t : ℝ) - (s : ℝ)| ^ γ)
    {t : Set.Icc (0 : ℝ≥0) T} (htr : t.1 ≤ r) :
    volterraPathMap H T x₀ (truncateContinuousPath T r y) t = volterraPathMap H T x₀ y t := by
  have hy_tr0 : truncateContinuousPath T r y ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 := by
    rw [truncateContinuousPath_apply]
    convert hy0 using 2
    exact Subtype.ext (min_eq_left zero_le)
  have hγ_pos : 0 < γ := (abs_nonneg _).trans_lt hγ
  have hhold_tr : ∀ u v : Set.Icc (0 : ℝ≥0) T,
      |truncateContinuousPath T r y v - truncateContinuousPath T r y u| ≤
        C * |(v : ℝ) - (u : ℝ)| ^ γ := by
    intro u v
    rw [truncateContinuousPath_apply, truncateContinuousPath_apply]
    let u' : Set.Icc (0 : ℝ≥0) T := ⟨min u.1 r, ⟨zero_le, (min_le_left _ _).trans u.2.2⟩⟩
    let v' : Set.Icc (0 : ℝ≥0) T := ⟨min v.1 r, ⟨zero_le, (min_le_left _ _).trans v.2.2⟩⟩
    have h1 := hhold u' v'
    have hdiff : |(v'.1 : ℝ) - (u'.1 : ℝ)| ≤ |(v.1 : ℝ) - (u.1 : ℝ)| := by
      dsimp only [u', v']; rw [NNReal.coe_min, NNReal.coe_min, abs_le]
      rcases le_total (u.1 : ℝ) (r : ℝ) with hu | hu <;>
        rcases le_total (v.1 : ℝ) (r : ℝ) with hv | hv
      · simp [min_eq_left hu, min_eq_left hv, abs_le.mp le_rfl]
      · simp only [min_eq_left hu, min_eq_right hv]
        exact ⟨by linarith [abs_nonneg ((v.1 : ℝ) - (u.1 : ℝ))],
          (by linarith : (r : ℝ) - u.1 ≤ v.1 - u.1).trans (le_abs_self _)⟩
      · simp only [min_eq_right hu, min_eq_left hv]
        exact ⟨(neg_abs_le ((v.1 : ℝ) - (u.1 : ℝ))).trans (by linarith),
          by linarith [abs_nonneg ((v.1 : ℝ) - (u.1 : ℝ))]⟩
      · simp [min_eq_right hu, min_eq_right hv]
    have hrpow : |(v'.1 : ℝ) - (u'.1 : ℝ)| ^ γ ≤ |(v.1 : ℝ) - (u.1 : ℝ)| ^ γ :=
      Real.rpow_le_rpow (abs_nonneg _) hdiff hγ_pos.le
    rcases le_or_gt 0 C with hC | hC
    · exact h1.trans (mul_le_mul_of_nonneg_left hrpow hC)
    · have h0 : |y v' - y u'| = 0 := le_antisymm
        (h1.trans (mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)))
        (abs_nonneg _)
      have h0' : |y v - y u| = 0 := le_antisymm
        ((hhold u v).trans
          (mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)))
        (abs_nonneg _)
      rw [h0]
      exact h0'.symm.le.trans (hhold u v)
  rw [volterraPathMap_apply hH0 hH1 T x₀ hy_tr0 hγ hhold_tr t,
    volterraPathMap_apply hH0 hH1 T x₀ hy0 hγ hhold t]
  congr 1
  refine bmPathToFBM_congr fun s hs ↦ ?_
  rw [truncateContinuousPath_apply]
  congr 1; apply Subtype.ext
  have hs_le : min s.toNNReal T ≤ r :=
    (min_le_left _ _).trans ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htr)
  exact min_eq_left hs_le

/-- Joint Borel measurability of `volterraPathMap H T x₀ : C(Set.Icc 0 T, ℝ) → C(Set.Icc 0 T, ℝ)`.
-/
theorem measurable_volterraPathMap (H : ℝ) (T : ℝ≥0) (x₀ : ℝ) :
    Measurable (volterraPathMap H T x₀) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  by_cases hH : 0 < H ∧ H < 1
  · have hS := measurableSet_volterraPathSet H T
    have hY := stronglyMeasurable_bmPathToY_uncurry H T
    let r : ℝ := (t.1 : ℝ)
    have hF_meas : Measurable (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
        x₀ + bmPathToFBM H (volterraExt T y) r) := by
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from t.1.coe_nonneg) with hr0 | hr_pos
      · have heq : (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
            x₀ + bmPathToFBM H (volterraExt T y) r) = fun _ ↦ x₀ := by
          ext y; rw [← hr0, bmPathToFBM_apply, yPathToFBM_of_le le_rfl, add_zero]
        rw [heq]; exact measurable_const
      have hYr : StronglyMeasurable (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
          bmPathToY H (volterraExt T y) r) :=
        hY.comp_measurable (measurable_const.prodMk measurable_id)
      have hInt : StronglyMeasurable (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
          ∫ u in Ioo 0 r, u ^ (H - 3 / 2) * bmPathToY H (volterraExt T y) u) :=
        StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioo 0 r))
          ((((by fun_prop : Measurable fun u : ℝ ↦ u ^ (H - 3 / 2)).comp
            measurable_fst).stronglyMeasurable).mul hY)
      have hsm : StronglyMeasurable (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
          x₀ + bmPathToFBM H (volterraExt T y) r) := by
        have h := (stronglyMeasurable_const (b := x₀)).add
          ((hYr.const_mul (r ^ (H - 1 / 2))).sub (hInt.const_mul (H - 1 / 2)))
        have heq : (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦
            x₀ + bmPathToFBM H (volterraExt T y) r) =
            fun y ↦ x₀ + (r ^ (H - 1 / 2) * bmPathToY H (volterraExt T y) r -
              (H - 1 / 2) * ∫ u in Ioo 0 r, u ^ (H - 3 / 2) * bmPathToY H (volterraExt T y) u) := by
          ext y; rw [bmPathToFBM_apply, yPathToFBM_apply_of_pos hr_pos]
        rw [heq]; exact h
      exact hsm.measurable
    have hev : (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦ volterraPathMap H T x₀ y t) =
        (volterraPathSet H T).indicator
          (fun y ↦ x₀ + bmPathToFBM H (volterraExt T y) r) := by
      ext y
      by_cases hy : y ∈ volterraPathSet H T
      · rw [volterraPathMap_of_mem hH.1 hH.2 T x₀ hy,
          ContinuousMap.mkD_of_continuous (continuous_volterraPath_of_mem hH.1 hH.2 x₀ hy),
          Set.indicator_of_mem hy]
        rfl
      · rw [volterraPathMap_of_not_mem H T x₀ fun hc ↦ hy hc.2.2,
          Set.indicator_of_notMem hy]
        rfl
    rw [hev]
    exact hF_meas.indicator hS
  · have hev : (fun y : C(Set.Icc (0 : ℝ≥0) T, ℝ) ↦ volterraPathMap H T x₀ y t) = fun _ ↦ 0 := by
      ext y
      exact congrFun (congrArg DFunLike.coe
        (volterraPathMap_of_not_mem H T x₀ fun hc ↦ hH ⟨hc.1, hc.2.1⟩)) t
    rw [hev]; exact measurable_const

/-! ### Almost sure recovery of fractional Brownian motion and linear drift identity -/

/-- **Almost sure pathwise recovery of `W` from `fbmUnderlyingBrownian H W`**: for any
`0 < H < 1`, fractional Brownian motion `W` under `P`, and horizon `T : ℝ≥0`, `bmPathToFBM H`
applied to `fbmUnderlyingBrownian H W` recovers `W` on `Set.Icc 0 T` `P`-almost surely. -/
theorem ae_bmPathToFBM_fbmUnderlyingBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      bmPathToFBM H (fun s ↦ fbmUnderlyingBrownian H W s.toNNReal ω) (t : ℝ) = W t ω := by
  let B : ℝ≥0 → Ω → ℝ := fbmUnderlyingBrownian H W
  have hB_fbm : IsFractionalBrownianMotion (1 / 2) B P :=
    isBrownianReal_iff_isFractionalBrownianMotion_half.mp
      (isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW)
  let γ₁ : ℝ := (max 0 (2 * H - 1) + H) / 2
  have hγ₁0 : 0 < γ₁ := by
    have := le_max_left (0 : ℝ) (2 * H - 1); dsimp only [γ₁]; linarith
  have hγ₁2H : 2 * H - 1 < γ₁ := by
    have := le_max_right (0 : ℝ) (2 * H - 1); dsimp only [γ₁]; linarith
  have hγ₁H : γ₁ < H := by
    have : max 0 (2 * H - 1) < H := max_lt hH0 (by linarith); dsimp only [γ₁]; linarith
  let γ₂ : ℝ := volterraExp H 0
  have hγ₂0 : 0 < γ₂ := volterraExp_pos hH0 hH1 0
  have hγ₂_abs : |H - 1 / 2| < γ₂ := abs_sub_half_lt_volterraExp hH0 hH1 0
  have hγ₂_half : γ₂ < 1 / 2 := volterraExp_lt_half hH0 hH1 0
  filter_upwards [hW.ae_eval_zero_and_memHolderOn_Icc hH0,
    hB_fbm.ae_eval_zero_and_memHolderOn_Icc (by norm_num)] with
      ω ⟨hW0, hWh⟩ ⟨_, hBh⟩
  intro t ht
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    rw [NNReal.coe_zero, bmPathToFBM_apply, yPathToFBM_of_le le_rfl, hW0]
  have hγ₁_coe : (γ₁.toNNReal : ℝ) = γ₁ := Real.coe_toNNReal γ₁ hγ₁0.le
  have hγ₂_coe : (γ₂.toNNReal : ℝ) = γ₂ := Real.coe_toNNReal γ₂ hγ₂0.le
  obtain ⟨C₁, hC₁⟩ := hWh γ₁.toNNReal (by rwa [hγ₁_coe]) (by rwa [hγ₁_coe]) T
  obtain ⟨C₂, hC₂⟩ := hBh γ₂.toNNReal (by rwa [hγ₂_coe]) (by rwa [hγ₂_coe]) T
  have hW_hol : HolderOnWith C₁ γ₁.toNNReal (fun s : ℝ ↦ W s.toNNReal ω) (Icc 0 (T : ℝ)) :=
    holderOnWith_real_toNNReal hC₁
  have hB_hol : HolderOnWith C₂ γ₂.toNNReal
      (fbmPathB H (fun s : ℝ ↦ W s.toNNReal ω)) (Icc 0 (T : ℝ)) := by
    intro x hx y hy
    have h := holderOnWith_real_toNNReal hC₂ x hx y hy
    dsimp only [B] at h
    rwa [fbmUnderlyingBrownian_apply, Real.coe_toNNReal x hx.1,
      fbmUnderlyingBrownian_apply, Real.coe_toNNReal y hy.1] at h
  have hinv := bmPathToFBM_fbmPathB hH0 hH1 (NNReal.coe_pos.mpr hT_pos)
    (by simpa using hW0) hγ₁0 hγ₁2H hW_hol hγ₂0 hγ₂_abs hB_hol (t : ℝ)
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
  have hcongr : bmPathToFBM H (fun s ↦ B s.toNNReal ω) (t : ℝ) =
      bmPathToFBM H (fbmPathB H (fun s : ℝ ↦ W s.toNNReal ω)) (t : ℝ) := by
    refine bmPathToFBM_congr fun s hs ↦ ?_
    dsimp only [B]
    rw [fbmUnderlyingBrownian_apply, Real.coe_toNNReal s hs.1]
  rw [hcongr, hinv, Real.toNNReal_coe]

/-- Almost sure equality `volterraPathMap H T x₀ (continuousPathMap T B ω) =
continuousPathMap T (fun t ω ↦ x₀ + W t ω) ω` for `B = fbmUnderlyingBrownian H W`. -/
theorem ae_volterraPathMap_fbmUnderlyingBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} {W : ℝ≥0 → Ω → ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hW : IsFractionalBrownianMotion H W P) (T : ℝ≥0) (x₀ : ℝ) :
    ∀ᵐ ω ∂P,
      volterraPathMap H T x₀ (continuousPathMap T (fbmUnderlyingBrownian H W) ω) =
        continuousPathMap T (fun t ω ↦ x₀ + W t ω) ω := by
  let B : ℝ≥0 → Ω → ℝ := fbmUnderlyingBrownian H W
  have hB_fbm : IsFractionalBrownianMotion (1 / 2) B P :=
    isBrownianReal_iff_isFractionalBrownianMotion_half.mp
      (isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW)
  let γ₂ : ℝ := volterraExp H 0
  have hγ₂0 : 0 < γ₂ := volterraExp_pos hH0 hH1 0
  have hγ₂_abs : |H - 1 / 2| < γ₂ := abs_sub_half_lt_volterraExp hH0 hH1 0
  have hγ₂_half : γ₂ < 1 / 2 := volterraExp_lt_half hH0 hH1 0
  have hγ₂_coe : (γ₂.toNNReal : ℝ) = γ₂ := Real.coe_toNNReal γ₂ hγ₂0.le
  filter_upwards [hW.ae_continuous, ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW,
    hB_fbm.ae_eval_zero_and_memHolderOn_Icc (by norm_num),
      ae_bmPathToFBM_fbmUnderlyingBrownian hH0 hH1 hW T]
    with ω hWc hBc ⟨_, hBh⟩ hrec
  obtain ⟨C₂, hC₂⟩ := hBh γ₂.toNNReal (by rwa [hγ₂_coe]) (by rwa [hγ₂_coe]) T
  have hy0 : continuousPathMap T B ω ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 := by
    rw [continuousPathMap_apply_of_continuousOn hBc.continuousOn]
    exact fbmUnderlyingBrownian_zero H W ω
  have hhold : ∀ s t : Set.Icc (0 : ℝ≥0) T,
      |continuousPathMap T B ω t - continuousPathMap T B ω s| ≤
        (C₂ : ℝ) * |(t : ℝ) - (s : ℝ)| ^ γ₂ := by
    intro s t
    rw [continuousPathMap_apply_of_continuousOn hBc.continuousOn,
      continuousPathMap_apply_of_continuousOn hBc.continuousOn]
    simpa only [hγ₂_coe] using holderOnWith_to_forall_le hC₂ s t
  ext t
  rw [volterraPathMap_apply hH0 hH1 T x₀ hy0 hγ₂_abs hhold t,
    continuousPathMap_apply_of_continuousOn (continuous_const.add hWc).continuousOn t]
  have hcongr : bmPathToFBM H
      (fun s : ℝ ↦ continuousPathMap T B ω ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩)
      (t.1 : ℝ) = bmPathToFBM H (fun s : ℝ ↦ B s.toNNReal ω) (t.1 : ℝ) := by
    refine bmPathToFBM_congr fun s hs ↦ ?_
    rw [continuousPathMap_apply_of_continuousOn hBc.continuousOn]
    congr 1
    exact min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans t.2.2)
  rw [hcongr, hrec t.1 t.2]

/-- Pushing forward the continuous path law of `fbmUnderlyingBrownian H W` along
`volterraPathMap H T x₀` recovers the continuous path law of `t ↦ x₀ + W t`. -/
theorem map_volterraPathMap_continuousPathLaw_fbmUnderlyingBrownian {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hW : IsFractionalBrownianMotion H W P) (T : ℝ≥0) (x₀ : ℝ) :
    (continuousPathLaw P T (fbmUnderlyingBrownian H W)).map (volterraPathMap H T x₀) =
      continuousPathLaw P T (fun t ω ↦ x₀ + W t ω) := by
  have hB_bm := isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW
  rw [map_continuousPathLaw (fun t _ ↦ (hB_bm.toIsPreBrownianReal.hasLaw_eval t).aemeasurable)
    ((ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW).mono fun _ h ↦ h.continuousOn)
    (measurable_volterraPathMap H T x₀)]
  simp_rw [Function.comp_def]
  rw [Measure.map_congr (ae_volterraPathMap_fbmUnderlyingBrownian hH0 hH1 hW T x₀),
    continuousPathLaw_def]

/-- **Forward Brownian reduction of linear drift**: for `0 < H < 1`, `a : ℝ`, and `0 ≤ t`,
`fbmPathB H (fun s ↦ a * s) t = ∫ s in Ioo 0 t, (c_H / (2 H)) * a * s ^ (1 / 2 - H)`. -/
theorem fbmPathB_linearDrift {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fbmPathB H (fun s ↦ a * s) t =
      ∫ s in Ioo 0 t, (fbmConstCH H / (2 * H)) * a * s ^ (1 / 2 - H) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [fbmPathB_apply]
  have hM_val : ∀ u ∈ Icc 0 t,
      fbmPathM H (fun s ↦ a * s) u = a * (fbmConstC2 H) ^ 2 * u ^ (2 - 2 * H) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [fbmPathM_of_le le_rfl, Real.zero_rpow (by linarith : 2 - 2 * H ≠ 0), mul_zero]
    have hcongr : fbmPathM H (fun s ↦ a * s) u =
        fbmPathM H (fun s ↦ ∫ _ in Ioo 0 s, a) u := by
      have hint_s : ∀ s : ℝ, 0 ≤ s → (∫ _ in Ioo 0 s, a) = a * s := fun s hs ↦ by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hs, mul_comm]
      rw [fbmPathM_apply_of_pos hu_pos, fbmPathM_apply_of_pos hu_pos, hint_s u hu.1]
      congr 1
      · congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hint_s s hs.1.le]
      · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hint_s s ((half_pos hu_pos).le.trans hs.1.le)]
    rw [hcongr, fbmPathM_integral hH0 hH1 hu.1
      aemeasurable_const.aestronglyMeasurable (M := |a|) (fun _ _ ↦ le_rfl) u ⟨hu.1, le_rfl⟩]
    simp_rw [mul_comm _ a]
    rw [integral_const_mul, integral_fbmWeightKernel_Ioo hH0 hH1 hu.1]
    ring
  rw [fbmPathB_apply, fbmPathBFromM_apply_of_pos ht_pos, hM_val t ⟨ht, le_rfl⟩]
  have hI : (∫ s in Ioo 0 t, s ^ (H - 3 / 2) * fbmPathM H (fun r ↦ a * r) s) =
      a * (fbmConstC2 H) ^ 2 * ∫ s in Ioo 0 t, s ^ (1 / 2 - H) := by
    have heq : (fun s ↦ s ^ (H - 3 / 2) * fbmPathM H (fun r ↦ a * r) s) =ᵐ[
          volume.restrict (Ioo 0 t)]
        fun s ↦ a * (fbmConstC2 H) ^ 2 * s ^ (1 / 2 - H) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hM_val s ⟨hs.1.le, hs.2.le⟩]
      have hpow : s ^ (H - 3 / 2) * s ^ (2 - 2 * H) = s ^ (1 / 2 - H) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      rw [← hpow]; ring
    rw [integral_congr_ae heq, integral_const_mul]
  have hpow_int : (∫ s in Ioo 0 t, s ^ (1 / 2 - H)) = t ^ (3 / 2 - H) / (3 / 2 - H) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_rpow (Or.inl (by linarith : -1 < 1 / 2 - H)),
      Real.zero_rpow (by linarith : (1 / 2 - H) + 1 ≠ 0), sub_zero,
      show (1 / 2 - H) + 1 = 3 / 2 - H by ring]
  have hpow_t : t ^ (H - 1 / 2) * t ^ (2 - 2 * H) = t ^ (3 / 2 - H) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  rw [hI, hpow_int, integral_const_mul, hpow_int]
  have hc4 := four_mul_sq_fbmConstC2 hH0 hH1
  have hcH : fbmConstCH H ≠ 0 := (fbmConstCH_pos hH0 hH1).ne'
  have hH_ne : H ≠ 0 := hH0.ne'
  have h32 : 3 / 2 - H ≠ 0 := by linarith
  have h12 : 1 - (H - 1 / 2) / (3 / 2 - H) = (2 - 2 * H) / (3 / 2 - H) := by
    rw [one_sub_div h32]; congr 1; ring
  have hcoeff : (2 * H / fbmConstCH H) * ((fbmConstC2 H) ^ 2 * (2 - 2 * H)) =
      fbmConstCH H / (2 * H) := by
    calc
      (2 * H / fbmConstCH H) * ((fbmConstC2 H) ^ 2 * (2 - 2 * H))
          = (4 * H ^ 2 * (2 - 2 * H) * (fbmConstC2 H) ^ 2) / (2 * H * fbmConstCH H) := by
            field_simp [hcH, hH_ne]; ring
      _ = (fbmConstCH H) ^ 2 / (2 * H * fbmConstCH H) := by rw [hc4]
      _ = fbmConstCH H / (2 * H) := by field_simp [hcH, hH_ne]
  calc
    (2 * H / fbmConstCH H) *
        (t ^ (H - 1 / 2) * (a * (fbmConstC2 H) ^ 2 * t ^ (2 - 2 * H)) -
          (H - 1 / 2) * (a * (fbmConstC2 H) ^ 2 * (t ^ (3 / 2 - H) / (3 / 2 - H))))
        = (2 * H / fbmConstCH H) * (a * (fbmConstC2 H) ^ 2 * t ^ (3 / 2 - H) *
            (1 - (H - 1 / 2) / (3 / 2 - H))) := by
          rw [← hpow_t]; ring
    _ = ((2 * H / fbmConstCH H) * ((fbmConstC2 H) ^ 2 * (2 - 2 * H))) *
          a * (t ^ (3 / 2 - H) / (3 / 2 - H)) := by
          rw [h12]; ring
    _ = (fbmConstCH H / (2 * H)) * a * (t ^ (3 / 2 - H) / (3 / 2 - H)) := by
          rw [hcoeff]

/-! ### Path-space Volterra law transfer theorems -/

/-- Almost sure equality `volterraPathMap H T x₀ (continuousPathMap T Y ω) =
continuousPathMap T X ω` when `Y = fbmUnderlyingBrownian H W + ∫ β'` and
`X_t = x₀ + W_t + ∫ fbmVolterraKernel H t s * β'_s`. -/
theorem ae_volterraPathMap_add_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {W β' X : ℝ≥0 → Ω → ℝ} (hW : IsFractionalBrownianMotion H W P) (T : ℝ≥0) (x₀ : ℝ)
    (hβ'_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ β' s.toNNReal ω)
      (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))))
    (hβ'_pow : ∀ᵐ ω ∂P, ∃ (M p : ℝ), max (-1) (max (H - 3 / 2) (-1 / 2 - H)) < p ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) (T : ℝ), |β' s.toNNReal ω| ≤ M * s ^ p)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, X t ω = x₀ + W t ω +
      ∫ s in Ioo (0 : ℝ) (t : ℝ), fbmVolterraKernel H (t : ℝ) s * β' s.toNNReal ω) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦
      fbmUnderlyingBrownian H W t ω + ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume
    ∀ᵐ ω ∂P, volterraPathMap H T x₀ (continuousPathMap T Y ω) = continuousPathMap T X ω := by
  intro Y
  let B : ℝ≥0 → Ω → ℝ := fbmUnderlyingBrownian H W
  have hB_fbm : IsFractionalBrownianMotion (1 / 2) B P :=
    isBrownianReal_iff_isFractionalBrownianMotion_half.mp
      (isBrownianReal_fbmUnderlyingBrownian hH0 hH1 hW)
  let γ₂ : ℝ := volterraExp H 0
  have hγ₂0 : 0 < γ₂ := volterraExp_pos hH0 hH1 0
  have hγ₂_abs : |H - 1 / 2| < γ₂ := abs_sub_half_lt_volterraExp hH0 hH1 0
  have hγ₂_half : γ₂ < 1 / 2 := volterraExp_lt_half hH0 hH1 0
  have hγ₂_coe : (γ₂.toNNReal : ℝ) = γ₂ := Real.coe_toNNReal γ₂ hγ₂0.le
  filter_upwards [ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW,
    hB_fbm.ae_eval_zero_and_memHolderOn_Icc (by norm_num),
    ae_bmPathToFBM_fbmUnderlyingBrownian hH0 hH1 hW T,
    hβ'_meas, hβ'_pow, hX_eq] with ω hBc ⟨_, hBh⟩ hrec hmeas ⟨M, p, hp, hbdd⟩ heq
  have hp1 : -1 < p := (le_max_left _ _).trans_lt hp
  have hp2 : H - 3 / 2 < p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp
  have hp3 : -1 / 2 - H < p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp
  obtain ⟨hβ'_int, C_d, hC_d⟩ := holderOnWith_setIntegral_rpow_bound T.coe_nonneg hp1 hmeas hbdd
  let d : ℝ → ℝ := fun s ↦ ∫ r in Ioo 0 s, β' r.toNNReal ω
  let γ_d : ℝ := min 1 (p + 1)
  have hγ_d_abs : |H - 1 / 2| < γ_d := by
    refine lt_min (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩) ?_
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hγ_d_pos : 0 < γ_d := (abs_nonneg _).trans_lt hγ_d_abs
  have hd_eq : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      (∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume) = d (t : ℝ) := fun t ht ↦
    integral_Ioc_nnvolume_eq_Ioo (hmeas.mono_set (Ioo_subset_Ioo_right ht.2))
  let δ : ℝ := min γ₂ γ_d
  have hδ_abs : |H - 1 / 2| < δ := lt_min hγ₂_abs hγ_d_abs
  have hδ_pos : 0 < δ := (abs_nonneg _).trans_lt hδ_abs
  have hδ_coe : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal δ hδ_pos.le
  obtain ⟨C_B, hC_B⟩ := hBh γ₂.toNNReal (by rwa [hγ₂_coe]) (by rwa [hγ₂_coe]) T
  have hB_hol_real : HolderOnWith C_B γ₂.toNNReal
      (fun s : ℝ ↦ B s.toNNReal ω) (Icc 0 (T : ℝ)) :=
    holderOnWith_real_toNNReal hC_B
  have hB_hol_δ : HolderOnWith
      (C_B * ((T : ℝ) - 0).toNNReal ^ ((γ₂.toNNReal - δ.toNNReal : ℝ≥0) : ℝ))
      δ.toNNReal (fun s : ℝ ↦ B s.toNNReal ω) (Icc 0 (T : ℝ)) :=
    Metric.holderOnWith_Icc_of_le_exponent hB_hol_real
      (Real.toNNReal_le_toNNReal (min_le_left _ _))
  set C_B' : ℝ≥0 := C_B * ((T : ℝ) - 0).toNNReal ^ ((γ₂.toNNReal - δ.toNNReal : ℝ≥0) : ℝ)
  have hd_hol_γd : HolderOnWith (max C_d 0).toNNReal γ_d.toNNReal d (Icc 0 (T : ℝ)) := by
    rw [holderOnWith_iff_dist_le]
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hγ_d_pos.le]
    refine (hC_d v u hv hu).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact le_max_left _ _
  have hd_hol_δ : HolderOnWith
      ((max C_d 0).toNNReal * ((T : ℝ) - 0).toNNReal ^ ((γ_d.toNNReal - δ.toNNReal : ℝ≥0) : ℝ))
      δ.toNNReal d (Icc 0 (T : ℝ)) :=
    Metric.holderOnWith_Icc_of_le_exponent hd_hol_γd
      (Real.toNNReal_le_toNNReal (min_le_right _ _))
  set C_d' : ℝ≥0 :=
    (max C_d 0).toNNReal * ((T : ℝ) - 0).toNNReal ^ ((γ_d.toNNReal - δ.toNNReal : ℝ≥0) : ℝ)
  have hY_cont : ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
    have hd_cont : ContinuousOn (fun t : ℝ≥0 ↦ d (t : ℝ)) (Set.Icc 0 T) :=
      (hd_hol_γd.continuousOn (Real.toNNReal_pos.mpr hγ_d_pos)).comp
        NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩
    refine hBc.continuousOn.add (hd_cont.congr fun t ht ↦ hd_eq t ht)
  have hy0 : continuousPathMap T Y ω ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 := by
    rw [continuousPathMap_apply_of_continuousOn hY_cont]
    dsimp only [Y, B]
    rw [fbmUnderlyingBrownian_zero, Ioc_self, setIntegral_empty, add_zero]
  have hy_hold : ∀ s t : Set.Icc (0 : ℝ≥0) T,
      |continuousPathMap T Y ω t - continuousPathMap T Y ω s| ≤
        ((C_B' : ℝ) + (C_d' : ℝ)) * |(t : ℝ) - (s : ℝ)| ^ δ := by
    intro s t
    rw [continuousPathMap_apply_of_continuousOn hY_cont,
      continuousPathMap_apply_of_continuousOn hY_cont]
    have h1 := holderOnWith_to_forall_le hC_B
    have hB_δ := (holderOnWith_iff_dist_le.mp hB_hol_δ) (t.1 : ℝ) ⟨t.1.coe_nonneg, t.2.2⟩
      (s.1 : ℝ) ⟨s.1.coe_nonneg, s.2.2⟩
    have hd_δ := (holderOnWith_iff_dist_le.mp hd_hol_δ) (t.1 : ℝ) ⟨t.1.coe_nonneg, t.2.2⟩
      (s.1 : ℝ) ⟨s.1.coe_nonneg, s.2.2⟩
    rw [Real.dist_eq, Real.dist_eq, Real.toNNReal_coe, Real.toNNReal_coe, hδ_coe] at hB_δ
    rw [Real.dist_eq, Real.dist_eq, hδ_coe] at hd_δ
    have hsub : Y t.1 ω - Y s.1 ω =
        (B t.1 ω - B s.1 ω) + (d (t.1 : ℝ) - d (s.1 : ℝ)) := by
      dsimp only [Y]; rw [hd_eq t.1 t.2, hd_eq s.1 s.2]; ring
    rw [hsub]
    exact (abs_add_le _ _).trans ((add_le_add hB_δ hd_δ).trans_eq (by ring))
  have hY_sum : ∀ t : Set.Icc (0 : ℝ≥0) T,
      volterraPathMap H T x₀ (continuousPathMap T Y ω) t = X t.1 ω := by
    intro t
    rw [volterraPathMap_apply hH0 hH1 T x₀ hy0 hδ_abs hy_hold t]
    have hcongr : bmPathToFBM H
        (fun s : ℝ ↦ continuousPathMap T Y ω ⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩)
        (t.1 : ℝ) = bmPathToFBM H (fun s : ℝ ↦ B s.toNNReal ω + d s) (t.1 : ℝ) := by
      refine bmPathToFBM_congr fun s hs ↦ ?_
      rw [continuousPathMap_apply_of_continuousOn hY_cont]
      have hsub :
          (⟨min s.toNNReal T, ⟨zero_le, min_le_right _ _⟩⟩ : Set.Icc (0 : ℝ≥0) T).1 =
            s.toNNReal :=
        min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans t.2.2)
      rw [hsub]
      dsimp only [Y]
      rw [hd_eq s.toNNReal ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans t.2.2⟩,
        Real.coe_toNNReal s hs.1]
    have hB0 : (fun s : ℝ ↦ B s.toNNReal ω) 0 = 0 := by
      dsimp only [B]; rw [Real.toNNReal_zero, fbmUnderlyingBrownian_zero]
    obtain ⟨_, _, hB_y, _⟩ :=
      bmPathToY_abs_le_and_continuousOn hH0 hH1 T.coe_nonneg hB0 hγ₂0 hγ₂_abs hB_hol_real
    obtain ⟨hB_f, _⟩ :=
      bmPathToFBM_continuousOn hH0 hH1 T.coe_nonneg hB0 hγ₂0 hγ₂_abs hB_hol_real
    have hd0 : d 0 = 0 := by simp [d]
    obtain ⟨_, _, hd_y, _⟩ :=
      bmPathToY_abs_le_and_continuousOn hH0 hH1 T.coe_nonneg hd0 hγ_d_pos hγ_d_abs hd_hol_γd
    obtain ⟨hd_f, _⟩ :=
      bmPathToFBM_continuousOn hH0 hH1 T.coe_nonneg hd0 hγ_d_pos hγ_d_abs hd_hol_γd
    have hadd : bmPathToFBM H (fun s : ℝ ↦ B s.toNNReal ω + d s) (t.1 : ℝ) =
        bmPathToFBM H (fun s : ℝ ↦ B s.toNNReal ω) (t.1 : ℝ) + bmPathToFBM H d (t.1 : ℝ) :=
      bmPathToFBM_add
        (fun u hu ↦ (hB_y u ⟨hu.1.le, hu.2.trans t.2.2⟩).1)
        (fun u hu ↦ (hB_y u ⟨hu.1.le, hu.2.trans t.2.2⟩).2.1)
        (fun u hu ↦ (hd_y u ⟨hu.1.le, hu.2.trans t.2.2⟩).1)
        (fun u hu ↦ (hd_y u ⟨hu.1.le, hu.2.trans t.2.2⟩).2.1)
        (Or.inr (hB_f (t.1 : ℝ) ⟨t.1.coe_nonneg, t.2.2⟩))
        (Or.inr (hd_f (t.1 : ℝ) ⟨t.1.coe_nonneg, t.2.2⟩))
    have hint := (bmPathToFBM_integral hH0 hH1 T.coe_nonneg hp1 hp2 hp3 hmeas hbdd
      (t.1 : ℝ) ⟨t.1.coe_nonneg, t.2.2⟩).2
    rw [hcongr, hadd, hrec t.1 t.2, hint, heq t.1 t.2]; ring
  have hX_cont : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
    have hcont_sub : Continuous (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) := by
      have heq_fun : (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) =
          fun t ↦ volterraPathMap H T x₀ (continuousPathMap T Y ω) t :=
        funext fun t ↦ (hY_sum t).symm
      rw [heq_fun]
      exact (volterraPathMap H T x₀ (continuousPathMap T Y ω)).continuous
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  ext t
  rw [hY_sum t, continuousPathMap_apply_of_continuousOn hX_cont t]

/-- **Fractional Kadota--Shepp transfer via `fbmUnderlyingBrownian`**: if `0 < H < 1`,
`B = fbmUnderlyingBrownian H W` is a filtered pre-Brownian motion under `(ℱ, P)`, `β'` is
`ℱ`-progressive with `∫₀ᵀ (β'_s)² ds < ∞` a.s. and polynomial growth `|β'_s| ≤ M s^p`
(`p > max (-1) (max (H - 3 / 2) (-1 / 2 - H))`), and `X_t = x₀ + W_t + ∫₀ᵗ K_H(t, s) β'_s ds`,
then `continuousPathLaw P T X ≪ continuousPathLaw P T (fun t ω ↦ x₀ + W t ω)`. -/
theorem continuousPathLaw_absolutelyContinuous_of_underlyingBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFractionalBrownianMotion H W P)
    (hB : IsFilteredPreBrownianReal ℱ (fbmUnderlyingBrownian H W) P)
    {T : ℝ≥0} (x₀ : ℝ) {β' X : ℝ≥0 → Ω → ℝ}
    (hβ'_prog : IsProgressive ℱ β')
    (hβ'_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (β' s ω) ^ 2) (Set.Ioc 0 T) nnvolume)
    (hβ'_pow : ∀ᵐ ω ∂P, ∃ (M p : ℝ), max (-1) (max (H - 3 / 2) (-1 / 2 - H)) < p ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) (T : ℝ), |β' s.toNNReal ω| ≤ M * s ^ p)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, X t ω = x₀ + W t ω +
      ∫ s in Ioo (0 : ℝ) (t : ℝ), fbmVolterraKernel H (t : ℝ) s * β' s.toNNReal ω) :
    continuousPathLaw P T X ≪ continuousPathLaw P T (fun t ω ↦ x₀ + W t ω) := by
  let B : ℝ≥0 → Ω → ℝ := fbmUnderlyingBrownian H W
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω + ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume
  have hY_ac : continuousPathLaw P T Y ≪ continuousPathLaw P T B :=
    kadota_shepp_absolutelyContinuous hB (ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW)
      hβ'_prog hβ'_sq (ae_of_all _ fun _ _ _ ↦ rfl)
  have hmap_ac : (continuousPathLaw P T Y).map (volterraPathMap H T x₀) ≪
      (continuousPathLaw P T B).map (volterraPathMap H T x₀) :=
    hY_ac.map (measurable_volterraPathMap H T x₀)
  have hβ'_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ β' s.toNNReal ω)
      (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))) :=
    ae_of_all _ (aestronglyMeasurable_toNNReal_of_isProgressive hβ'_prog T)
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) := by
    filter_upwards [ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW, hβ'_meas, hβ'_pow] with
        ω hBc hmeas ⟨M, p, hp, hbdd⟩
    have hp1 : -1 < p := (le_max_left _ _).trans_lt hp
    obtain ⟨_, C_d, hC_d⟩ := holderOnWith_setIntegral_rpow_bound T.coe_nonneg hp1 hmeas hbdd
    let γ_d : ℝ := min 1 (p + 1)
    have hγ_d_pos : 0 < γ_d := lt_min one_pos (by linarith)
    have hd_hol : HolderOnWith (max C_d 0).toNNReal γ_d.toNNReal
        (fun s : ℝ ↦ ∫ r in Ioo 0 s, β' r.toNNReal ω) (Icc 0 (T : ℝ)) := by
      rw [holderOnWith_iff_dist_le]; intro u hu v hv
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hγ_d_pos.le,
        Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hC_d v u hv hu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hd_cont : ContinuousOn (fun t : ℝ≥0 ↦ ∫ r in Ioo 0 (t : ℝ), β' r.toNNReal ω)
        (Set.Icc 0 T) :=
      (hd_hol.continuousOn (Real.toNNReal_pos.mpr hγ_d_pos)).comp
        NNReal.continuous_coe.continuousOn fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩
    refine hBc.continuousOn.add (hd_cont.congr fun t ht ↦ ?_)
    exact integral_Ioc_nnvolume_eq_Ioo (hmeas.mono_set (Ioo_subset_Ioo_right ht.2))
  have hY_aem : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, AEMeasurable (Y t) P := fun t _ ↦
    ((hB.hasLaw_eval t).aemeasurable).add
      (((adapted_integral_Ioc_of_isProgressive hβ'_prog t).mono (ℱ.le t) le_rfl).aemeasurable)
  have hmap_Y :
      (continuousPathLaw P T Y).map (volterraPathMap H T x₀) = continuousPathLaw P T X := by
    rw [map_continuousPathLaw hY_aem hY_cont (measurable_volterraPathMap H T x₀)]
    simp_rw [Function.comp_def]
    rw [Measure.map_congr (ae_volterraPathMap_add_integral hH0 hH1 hW T x₀ hβ'_meas hβ'_pow hX_eq),
      continuousPathLaw_def]
  rw [hmap_Y, map_volterraPathMap_continuousPathLaw_fbmUnderlyingBrownian hH0 hH1 hW T x₀]
    at hmap_ac
  exact hmap_ac

/-- **Fractional Yershov transfer via `fbmUnderlyingBrownian`**: under the non-anticipative
Brownian path-space SDE for `Y` with drift `γ(s, Y)` and Volterra pathwise representation of `X`,
`continuousPathLaw P T X` and `continuousPathLaw P T (fun t ω ↦ x₀ + W t ω)` are mutually
absolutely continuous. -/
theorem continuousPathLaw_equivalent_of_underlyingBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFractionalBrownianMotion H W P)
    (hB : IsFilteredPreBrownianReal ℱ (fbmUnderlyingBrownian H W) P)
    {T : ℝ≥0} (x₀ : ℝ) {Y X : ℝ≥0 → Ω → ℝ}
    {γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) T, ℝ) → ℝ}
    (hγ_meas : Measurable (Function.uncurry γ))
    (hγ_nonant : IsNonAnticipativePathFunctional T γ)
    (hY_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Measurable[ℱ t] (Y t))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T))
    (hY_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap T Y ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hB_sq : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ (γ s (continuousPathMap T (fbmUnderlyingBrownian H W) ω)) ^ 2)
      (Set.Ioc 0 T) nnvolume)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Y t ω = fbmUnderlyingBrownian H W t ω +
      ∫ s in Set.Ioc 0 t, γ s (continuousPathMap T Y ω) ∂nnvolume)
    (hY_pow : ∀ᵐ ω ∂P, ∃ (M p : ℝ), max (-1) (max (H - 3 / 2) (-1 / 2 - H)) < p ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) (T : ℝ), |γ s.toNNReal (continuousPathMap T Y ω)| ≤ M * s ^ p)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, X t ω = x₀ + W t ω +
      ∫ s in Ioo (0 : ℝ) (t : ℝ),
        fbmVolterraKernel H (t : ℝ) s * γ s.toNNReal (continuousPathMap T Y ω)) :
    continuousPathLaw P T X ≪ continuousPathLaw P T (fun t ω ↦ x₀ + W t ω) ∧
      continuousPathLaw P T (fun t ω ↦ x₀ + W t ω) ≪ continuousPathLaw P T X := by
  let B : ℝ≥0 → Ω → ℝ := fbmUnderlyingBrownian H W
  have heqv := yershov_equivalent hB (ae_continuous_fbmUnderlyingBrownian hH0 hH1 hW)
    hγ_meas hγ_nonant hY_adapt hY_cont hY_sq hB_sq hY_eq
  let Φ := volterraPathMap H T x₀
  have hΦ := measurable_volterraPathMap H T x₀
  have h1 : (continuousPathLaw P T Y).map Φ ≪ (continuousPathLaw P T B).map Φ := heqv.1.map hΦ
  have h2 : (continuousPathLaw P T B).map Φ ≪ (continuousPathLaw P T Y).map Φ := heqv.2.map hΦ
  let β' : ℝ≥0 → Ω → ℝ := fun s ω ↦ γ s (continuousPathMap T Y ω)
  have hβ'_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ β' s.toNNReal ω)
      (volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hm : Measurable (fun s : ℝ ↦ γ s.toNNReal (continuousPathMap T Y ω)) :=
      (hγ_meas.comp (measurable_id.prodMk measurable_const)).comp
        continuous_real_toNNReal.measurable
    exact hm.stronglyMeasurable.aestronglyMeasurable
  let Y' : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω + ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume
  have hY_eq_Y' : continuousPathLaw P T Y = continuousPathLaw P T Y' :=
    continuousPathLaw_congr hY_eq
  have hY'_aem : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, AEMeasurable (Y' t) P := fun t ht ↦
    (hY_adapt t ht |>.mono (ℱ.le t) le_rfl).aemeasurable.congr
      (hY_eq.mono fun ω hω ↦ hω t ht)
  have hY'_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y' t ω) (Set.Icc 0 T) := by
    filter_upwards [hY_cont, hY_eq] with ω hc heq
    exact hc.congr fun t ht ↦ (heq t ht).symm
  have hmap_Y : (continuousPathLaw P T Y).map Φ = continuousPathLaw P T X := by
    rw [hY_eq_Y', map_continuousPathLaw hY'_aem hY'_cont hΦ]
    simp_rw [Function.comp_def]
    rw [Measure.map_congr (ae_volterraPathMap_add_integral hH0 hH1 hW T x₀ hβ'_meas hY_pow hX_eq),
      continuousPathLaw_def]
  rw [hmap_Y, map_volterraPathMap_continuousPathLaw_fbmUnderlyingBrownian hH0 hH1 hW T x₀] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Canonical fractional Brownian bridge witness -/

private lemma exists_measurable_continuous_isFractionalBrownianMotion {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion H W P ∧
      (∀ t, StronglyMeasurable (W t)) ∧
      (∀ ω, Continuous (W · ω)) := by
  classical
  obtain ⟨P, hP, X, hX, hX_cont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  let Ψ (n : ℕ) : (ℝ≥0 → ℝ) → C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), ℝ) :=
    (aemeasurable_continuousPathMap (fun t _ ↦ hX.aemeasurable t)
      (hX.ae_continuous.mono fun _ h ↦ h.continuousOn)).mk (continuousPathMap (n : ℝ≥0) X)
  have hΨ_meas (n : ℕ) : Measurable (Ψ n) :=
    (aemeasurable_continuousPathMap (fun t _ ↦ hX.aemeasurable t)
      (hX.ae_continuous.mono fun _ h ↦ h.continuousOn)).measurable_mk
  have hΨ_ae (n : ℕ) : ∀ᵐ ω ∂P, Ψ n ω = continuousPathMap (n : ℝ≥0) X ω :=
    (aemeasurable_continuousPathMap (fun t _ ↦ hX.aemeasurable t)
      (hX.ae_continuous.mono fun _ h ↦ h.continuousOn)).ae_eq_mk.symm
  let qnn (q : ℚ) (hq : (0 : ℚ) ≤ q) : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq⟩
  have qnn_le {q : ℚ} (hq0 : (0 : ℚ) ≤ q) {k : ℕ} (hqk : q ≤ (k : ℚ)) :
      qnn q hq0 ≤ (k : ℝ≥0) :=
    NNReal.coe_le_coe.mp (show (q : ℝ) ≤ (k : ℝ) by exact_mod_cast hqk)
  let Good : Set (ℝ≥0 → ℝ) :=
    ⋂ n : ℕ, ⋂ m : ℕ, ⋂ (hnm : n ≤ m),
      ⋂ q : ℚ, ⋂ (hq : (0 : ℚ) ≤ q ∧ q ≤ (n : ℚ)),
        {ω | Ψ n ω ⟨qnn q hq.1, ⟨zero_le, qnn_le hq.1 hq.2⟩⟩ =
            Ψ m ω ⟨qnn q hq.1,
              ⟨zero_le, (qnn_le hq.1 hq.2).trans (Nat.cast_le.mpr hnm)⟩⟩}
  have hGood_meas : MeasurableSet Good := by
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun hnm ↦ MeasurableSet.iInter fun q ↦
        MeasurableSet.iInter fun hq ↦ ?_
    exact measurableSet_eq_fun ((continuous_eval_const _).measurable.comp (hΨ_meas n))
      ((continuous_eval_const _).measurable.comp (hΨ_meas m))
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr hΨ_ae] with ω hω
    simp only [Good, mem_iInter, mem_ofPred_eq]
    intro n m hnm q hq
    rw [hω n, hω m,
      continuousPathMap_apply_of_continuousOn (hX_cont ω).continuousOn,
      continuousPathMap_apply_of_continuousOn (hX_cont ω).continuousOn]
  have hGood_eq : ∀ ω ∈ Good, ∀ {n m : ℕ} (hnm : n ≤ m),
      ∀ t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0),
        Ψ n ω t = Ψ m ω ⟨t.1, t.2.1, t.2.2.trans (Nat.cast_le.mpr hnm)⟩ := by
    intro ω hω n m hnm t
    have hq_all : ∀ q : ℚ, ∀ hq0 : (0 : ℚ) ≤ q, ∀ hqn : q ≤ (n : ℚ),
        Ψ n ω ⟨qnn q hq0, ⟨zero_le, qnn_le hq0 hqn⟩⟩ =
        Ψ m ω ⟨qnn q hq0, ⟨zero_le, (qnn_le hq0 hqn).trans (Nat.cast_le.mpr hnm)⟩⟩ := by
      intro q hq0 hqn
      simp only [Good, mem_iInter, mem_ofPred_eq] at hω
      exact hω n m hnm q ⟨hq0, hqn⟩
    let f : Set.Icc (0 : ℝ≥0) (n : ℝ≥0) → ℝ := fun u ↦ Ψ n ω u
    let g : Set.Icc (0 : ℝ≥0) (n : ℝ≥0) → ℝ :=
      fun u ↦ Ψ m ω ⟨u.1, u.2.1, u.2.2.trans (Nat.cast_le.mpr hnm)⟩
    have hf : Continuous f := (Ψ n ω).continuous
    have hg : Continuous g := (Ψ m ω).continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)
    rcases eq_or_lt_of_le (Nat.zero_le n) with hn0 | hn_pos
    · have ht0 : t = ⟨0, ⟨le_rfl, zero_le⟩⟩ :=
        Subtype.ext (le_antisymm (by simpa [← hn0] using t.2.2) t.2.1)
      rw [ht0]
      have h0q := hq_all 0 le_rfl (by exact_mod_cast Nat.zero_le n)
      have hq0_eq : qnn 0 le_rfl = 0 := NNReal.coe_injective (by change ((0 : ℚ) : ℝ) = 0; simp)
      have hsub1 : (⟨0, ⟨le_rfl, zero_le⟩⟩ : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) =
          ⟨qnn 0 le_rfl, ⟨zero_le, qnn_le le_rfl (by exact_mod_cast Nat.zero_le n)⟩⟩ :=
        Subtype.ext hq0_eq.symm
      have hsub2 : (⟨(0 : ℝ≥0), zero_le, zero_le.trans (Nat.cast_le.mpr hnm)⟩ :
            Set.Icc (0 : ℝ≥0) (m : ℝ≥0)) =
          ⟨qnn 0 le_rfl, ⟨zero_le, (qnn_le le_rfl (by exact_mod_cast Nat.zero_le n)).trans
            (Nat.cast_le.mpr hnm)⟩⟩ :=
        Subtype.ext hq0_eq.symm
      dsimp only [f, g]
      exact (congrArg (Ψ n ω) hsub1).trans (h0q.trans (congrArg (Ψ m ω) hsub2.symm))
    have hdense : Dense {u : Set.Icc (0 : ℝ≥0) (n : ℝ≥0) | ∃ q : ℚ,
        (0 : ℚ) ≤ q ∧ q ≤ (n : ℚ) ∧ (u.1 : ℝ) = q} := by
      intro u
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [Metric.mem_nhds_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU
      let a : ℝ := max 0 ((u.1 : ℝ) - ε / 2)
      let b : ℝ := min (n : ℝ) ((u.1 : ℝ) + ε / 2)
      have hab : a < b := by
        have h1 : (0 : ℝ) ≤ (u.1 : ℝ) := u.1.coe_nonneg
        have h2 : (u.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast u.2.2
        have h3 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        dsimp only [a, b]
        rw [lt_min_iff, max_lt_iff, max_lt_iff]
        refine ⟨⟨h3, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left (0 : ℝ) _).trans hqa.le
      have hqn : q ≤ (n : ℚ) := by exact_mod_cast hqb.le.trans (min_le_left _ _)
      let u' : Set.Icc (0 : ℝ≥0) (n : ℝ≥0) :=
        ⟨qnn q hq0, ⟨zero_le, qnn_le hq0 hqn⟩⟩
      refine ⟨u', hball ?_, ⟨q, hq0, hqn, rfl⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq, NNReal.dist_eq]
      have ha1 : (u.1 : ℝ) - ε / 2 ≤ (q : ℝ) := (le_max_right _ _).trans hqa.le
      have hb1 : (q : ℝ) ≤ (u.1 : ℝ) + ε / 2 := hqb.le.trans (min_le_right _ _)
      have hu' : (u'.1 : ℝ) = (q : ℝ) := rfl
      rw [abs_lt, hu']
      exact ⟨by linarith, by linarith⟩
    exact congrFun (hf.ext_on hdense hg fun u ⟨q, hq0, hqn, hqu⟩ ↦ by
      have hu_eq : u = ⟨qnn q hq0, ⟨zero_le, qnn_le hq0 hqn⟩⟩ :=
        Subtype.ext (NNReal.coe_injective hqu)
      rw [hu_eq]; exact hq_all q hq0 hqn) t
  let W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦
    if ω ∈ Good then Ψ (Nat.ceil t) ω ⟨t, zero_le, Nat.le_ceil t⟩ else 0
  have hW_sm : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (Measurable.ite hGood_meas
      ((continuous_eval_const _).measurable.comp (hΨ_meas (Nat.ceil t)))
      measurable_const).stronglyMeasurable
  have hW_cont : ∀ ω, Continuous (W · ω) := fun ω ↦ by
    by_cases hω : ω ∈ Good
    · rw [continuous_iff_continuousAt]
      intro t₀
      set n : ℕ := Nat.ceil t₀ + 1
      have ht₀_lt : t₀ < (n : ℝ≥0) := by
        have h1 : t₀ ≤ (Nat.ceil t₀ : ℝ≥0) := Nat.le_ceil t₀
        have h2 : (Nat.ceil t₀ : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self _
        exact h1.trans_lt h2
      have hmem : Set.Iio (n : ℝ≥0) ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds ht₀_lt
      have hcontOn : ContinuousOn (fun t : ℝ≥0 ↦ W t ω) (Set.Iio (n : ℝ≥0)) := by
        have hΨcont : ContinuousOn (fun t : ℝ≥0 ↦ Ψ n ω ⟨min t n, zero_le, min_le_right _ _⟩)
            (Set.Iio (n : ℝ≥0)) :=
          ((Ψ n ω).continuous.comp (Continuous.subtype_mk
            (continuous_id.min continuous_const) _)).continuousOn
        refine hΨcont.congr fun t ht ↦ ?_
        have htn : t ≤ (n : ℝ≥0) := le_of_lt ht
        have hmn : Nat.ceil t ≤ n := Nat.ceil_le.mpr htn
        simp only [W, ite_eq_left_iff.mpr (fun hn ↦ absurd hω hn), min_eq_left htn]
        exact (hGood_eq ω hω hmn ⟨t, zero_le, Nat.le_ceil t⟩).trans
          (congrArg (Ψ n ω) (Subtype.ext rfl))
      exact hcontOn.continuousAt hmem
    · have h0 : (W · ω) = fun _ ↦ 0 := funext fun t ↦ ite_eq_right_iff.mpr (fun hm ↦ absurd hm hω)
      rw [h0]; exact continuous_const
  have hWX : IsModification P X W := isModification_iff.mpr fun t ↦ by
    filter_upwards [hGood_ae, hΨ_ae (Nat.ceil t)] with ω hω hψ
    simp only [W, ite_eq_left_iff.mpr (fun hn ↦ absurd hω hn)]
    rw [hψ, continuousPathMap_apply_of_continuousOn (hX_cont ω).continuousOn]
  exact ⟨P, hP, W, hX.congr hWX (.of_forall hW_cont), hW_sm, hW_cont⟩

/-- **Canonical fractional Volterra bridge witness**: on `(ℝ≥0 → ℝ)` with `H = 1 / 3`, `T = 1`,
and linear drift `β'(s, ω) = (c_H / (2 H)) * s ^ (1 / 2 - H)`, there exist a probability measure
`P`, a filtration `ℱ`, and continuous fractional Brownian motion `W` such that
`X_t = 1 + W_t + t` satisfies both the forward Kadota--Shepp and Yershov law-equivalence transfer
hypotheses on `C([0, 1], ℝ)`. -/
theorem exists_volterraBridge_witness :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (W β' X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (1 / 3) W P ∧
      IsFilteredPreBrownianReal ℱ (fbmUnderlyingBrownian (1 / 3) W) P ∧
      (∀ ω, Continuous (W · ω)) ∧
      (∀ ω, Continuous (X · ω)) ∧
      IsProgressive ℱ β' ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (β' s ω) ^ 2) (Set.Ioc 0 1) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
        X t ω = 1 + W t ω +
          ∫ s in Ioo (0 : ℝ) (t : ℝ), fbmVolterraKernel (1 / 3) (t : ℝ) s * β' s.toNNReal ω) ∧
      continuousPathLaw P 1 X ≪ continuousPathLaw P 1 (fun t ω ↦ 1 + W t ω) ∧
      continuousPathLaw P 1 (fun t ω ↦ 1 + W t ω) ≪ continuousPathLaw P 1 X := by
  obtain ⟨P, hP, W, hW, hW_sm, hW_cont⟩ :=
    exists_measurable_continuous_isFractionalBrownianMotion (H := 1 / 3) (by norm_num) (by norm_num)
  let ℱ := Filtration.natural W hW_sm
  have hB := isFilteredPreBrownianReal_fbmUnderlyingBrownian (by norm_num) (by norm_num) hW hW_sm
    hW_cont
  let β' : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
    fun s _ ↦ (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * 1 * (s : ℝ) ^ (1 / 2 - (1 / 3 : ℝ))
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ 1 + W t ω + (t : ℝ)
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦
    (continuous_const.add (hW_cont ω)).add NNReal.continuous_coe
  have hβ'_prog : IsProgressive ℱ β' := fun t ↦ by
    let _ : MeasurableSpace (ℝ≥0 → ℝ) := ℱ t
    have hm : Measurable (fun s : ℝ≥0 ↦
        (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * 1 * (s : ℝ) ^ (1 / 2 - (1 / 3 : ℝ))) :=
      measurable_const.mul (NNReal.continuous_coe.measurable.pow_const _)
    exact hm.comp (measurable_subtype_coe.comp measurable_fst)
  have hlin := integral_fbmVolterraKernel_linearDrift (H := 1 / 3) (by norm_num) (by norm_num) 1
  have hβ'_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (β' s ω) ^ 2) (Set.Ioc 0 1) nnvolume := by
    refine ae_of_all _ fun ω ↦ integrableOn_Ioc_nnvolume_iff.mpr ?_
    have h1 := (hlin.1 1 zero_le_one).1
    refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only [β']; rw [Real.coe_toNNReal s hs.1.le]
  have hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      X t ω = 1 + W t ω +
        ∫ s in Ioo (0 : ℝ) (t : ℝ), fbmVolterraKernel (1 / 3) (t : ℝ) s * β' s.toNNReal ω := by
    refine ae_of_all _ fun ω t _ ↦ ?_
    have h2 := (hlin.2 (t : ℝ) t.coe_nonneg).2
    have hcongr : (∫ s in Ioo (0 : ℝ) (t : ℝ),
        fbmVolterraKernel (1 / 3) (t : ℝ) s * β' s.toNNReal ω) = (t : ℝ) := by
      have heq : EqOn
          (fun s : ℝ ↦ fbmVolterraKernel (1 / 3) (t : ℝ) s * β' s.toNNReal ω)
          (fun s : ℝ ↦ fbmVolterraKernel (1 / 3) (t : ℝ) s *
            ((fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * 1 * s ^ (1 / 2 - (1 / 3 : ℝ))))
          (Ioo 0 (t : ℝ)) := fun s hs ↦ by
        dsimp only [β']; rw [Real.coe_toNNReal s hs.1.le]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, h2, one_mul]
    rw [hcongr]
  let γ : ℝ≥0 → C(Set.Icc (0 : ℝ≥0) 1, ℝ) → ℝ := fun s _ ↦ β' s fun _ ↦ 0
  have hγ_meas : Measurable (Function.uncurry γ) := by
    have hm : Measurable (fun s : ℝ≥0 ↦ β' s fun _ ↦ 0) :=
      measurable_const.mul (NNReal.continuous_coe.measurable.pow_const _)
    exact hm.comp measurable_fst
  have hγ_nonant : IsNonAnticipativePathFunctional 1 γ :=
    (isNonAnticipativePathFunctional_def 1 γ).mpr fun _ _ _ _ _ ↦ rfl
  let Y : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦
    fbmUnderlyingBrownian (1 / 3) W t ω + ∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume
  have hY_adapt : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, Measurable[ℱ t] (Y t) := fun t _ ↦
    (hB.adapted t).add (adapted_integral_Ioc_of_isProgressive hβ'_prog t)
  have hβ'_pow : ∀ᵐ ω ∂P, ∃ (M p : ℝ),
      max (-1) (max ((1 / 3 : ℝ) - 3 / 2) (-1 / 2 - (1 / 3 : ℝ))) < p ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) ((1 : ℝ≥0) : ℝ), |β' s.toNNReal ω| ≤ M * s ^ p := by
    refine ae_of_all _ fun ω ↦
      ⟨|fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))|, 1 / 2 - (1 / 3 : ℝ), by norm_num, fun s hs ↦ ?_⟩
    dsimp only [β']
    rw [Real.coe_toNNReal s hs.1.le, mul_one, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 1) := by
    have hd_cont : Continuous (fun t : ℝ≥0 ↦
        (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * ((t : ℝ) ^ (7 / 6 : ℝ) / (7 / 6 : ℝ))) :=
      continuous_const.mul
        ((NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr (by norm_num)).div_const _)
    have hd_eq (ω : ℝ≥0 → ℝ) (t : ℝ≥0) :
        (∫ s in Set.Ioc 0 t, β' s ω ∂nnvolume) =
          (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * ((t : ℝ) ^ (7 / 6 : ℝ) / (7 / 6 : ℝ)) := by
      have hm : AEStronglyMeasurable (fun s : ℝ ↦ β' s.toNNReal ω)
          (volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))) :=
        (by fun_prop : Measurable fun s : ℝ ↦
          (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * 1 * (s.toNNReal : ℝ) ^ (1 / 2 - (1 / 3 : ℝ)))
          |>.stronglyMeasurable.aestronglyMeasurable
      rw [integral_Ioc_nnvolume_eq_Ioo hm]
      have hcongr : EqOn (fun s : ℝ ↦ β' s.toNNReal ω)
          (fun s : ℝ ↦ (fbmConstCH (1 / 3) / (2 * (1 / 3 : ℝ))) * s ^ (1 / 6 : ℝ))
          (Ioo 0 (t : ℝ)) := fun s hs ↦ by
        dsimp only [β']; rw [Real.coe_toNNReal s hs.1.le, mul_one]; norm_num
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.coe_nonneg,
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
      norm_num
    filter_upwards [ae_continuous_fbmUnderlyingBrownian (H := 1 / 3) (by norm_num) (by norm_num) hW]
      with ω hBc
    refine hBc.continuousOn.add (hd_cont.continuousOn.congr fun t _ ↦ hd_eq ω t)
  have hY_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (γ s (continuousPathMap 1 Y ω)) ^ 2)
      (Set.Ioc 0 1) nnvolume := by
    filter_upwards [hβ'_sq] with ω hsq
    simpa only [γ] using hsq
  have hB_sq : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ (γ s (continuousPathMap 1 (fbmUnderlyingBrownian (1 / 3) W) ω)) ^ 2)
      (Set.Ioc 0 1) nnvolume := by
    filter_upwards [hβ'_sq] with ω hsq
    simpa only [γ] using hsq
  have hY_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      Y t ω = fbmUnderlyingBrownian (1 / 3) W t ω +
        ∫ s in Set.Ioc 0 t, γ s (continuousPathMap 1 Y ω) ∂nnvolume :=
    ae_of_all _ fun _ _ _ ↦ rfl
  have heqv := continuousPathLaw_equivalent_of_underlyingBrownian (H := 1 / 3)
    (by norm_num) (by norm_num) hW hB 1 hγ_meas hγ_nonant hY_adapt hY_cont hY_sq hB_sq hY_eq
    hβ'_pow hX_eq
  exact ⟨P, hP, ℱ, W, β', X, hW, hB, hW_cont, hX_cont, hβ'_prog, hβ'_sq, hX_eq, heqv.1, heqv.2⟩

end ProbabilityTheory
