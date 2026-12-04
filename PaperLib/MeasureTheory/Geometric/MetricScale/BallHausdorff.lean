module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff

import Mathlib.Order.Filter.ENNReal

/-!
# Hausdorff Functions and Radius-Weighted Open-Ball Hausdorff Measures

This module develops continuous Hausdorff gauge functions $\phi \in \mathbb{H}$
(`PaperLib.MeasureTheory.IsHausdorffFunction`), radius-weighted open-ball Hausdorff pre-measures
$\mathcal{H}_\varepsilon^\phi$ (`PaperLib.MeasureTheory.ballHausdorffPreMeasure`), the resulting
metric outer measure (`PaperLib.MeasureTheory.ballHausdorffOuterMeasure`) and Borel measure
(`PaperLib.MeasureTheory.ballHausdorffMeasure`), and lower and upper $\phi$-densities of Borel
measures (`PaperLib.MeasureTheory.lowerGaugeDensity`, `PaperLib.MeasureTheory.upperGaugeDensity`).

Following Rogers and Helfter, coverings are indexed by countable collections of open balls
$B(x_i, r_i)$ with $0 < r_i \le \varepsilon$ and weighted by $\phi(r_i)$ rather than diameter.
Because $\mathcal{H}^\phi$ is a Borel-regular metric outer measure, it restricts to a Borel measure
agreeing with the outer measure on all subsets.

## Main definitions

- `PaperLib.MeasureTheory.IsHausdorffFunction`: continuous non-decreasing gauge functions on
  $[0, \infty)$ vanishing at $0$ and positive on $(0, \infty)$.
- `PaperLib.Metric.IsOpenBallCover`: countable $\varepsilon$-open-ball covers.
- `PaperLib.MeasureTheory.ballHausdorffPreMeasure`,
  `PaperLib.MeasureTheory.ballHausdorffOuterMeasure`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure`: radius-weighted open-ball Hausdorff pre-measure,
  outer measure, and Borel measure.
- `PaperLib.MeasureTheory.lowerGaugeDensity`, `PaperLib.MeasureTheory.upperGaugeDensity`: lower
  and upper $\phi$-densities of a measure.

## Main results

- `PaperLib.MeasureTheory.IsHausdorffFunction.isDimensionFunction`
- `PaperLib.MeasureTheory.ballHausdorffOuterMeasure_isMetric`,
  `PaperLib.MeasureTheory.trim_ballHausdorffOuterMeasure`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure_apply`
- `PaperLib.MeasureTheory.ballHausdorffMeasure_const_mul`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure_le_smul_of_eventually_le`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure_eq_zero_of_tendsto_div_zero`
- `PaperLib.MeasureTheory.isHausdorffFunction_id`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure_id_Icc_pos`,
  `PaperLib.MeasureTheory.ballHausdorffMeasure_id_Icc_lt_top`

## References

- C. A. Rogers, *Hausdorff Measures*, Cambridge University Press, 1998, ISBN 0-521-62491-6.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley,
  2014, ISBN 978-1-119-94239-9.
- M. Helfter, *Sets with arbitrary Hausdorff and packing scales in infinite dimensional Banach
  spaces*, Journal of Fractal Geometry (2025), `doi:10.4171/jfg/177`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Hausdorff Gauge Functions -/

section HausdorffFunction

/-- A *Hausdorff function* $\phi \in \mathbb{H}$ is a continuous non-decreasing function on
$[0, \infty)$ satisfying $\phi(0) = 0$ and $\phi(r) > 0$ for all $r > 0$. -/
def IsHausdorffFunction (ϕ : ℝ → ℝ) : Prop :=
  ContinuousOn ϕ (Set.Ici 0) ∧ MonotoneOn ϕ (Set.Ici 0) ∧ ϕ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ϕ r

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsHausdorffFunction`. -/
theorem isHausdorffFunction_def (ϕ : ℝ → ℝ) :
    IsHausdorffFunction ϕ =
      (ContinuousOn ϕ (Set.Ici 0) ∧ MonotoneOn ϕ (Set.Ici 0) ∧
        ϕ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ϕ r) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsHausdorffFunction`. -/
@[grind =]
theorem isHausdorffFunction_iff {ϕ : ℝ → ℝ} :
    IsHausdorffFunction ϕ ↔
      ContinuousOn ϕ (Set.Ici 0) ∧ MonotoneOn ϕ (Set.Ici 0) ∧
        ϕ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ϕ r := Iff.rfl

/-- A Hausdorff function is continuous on $[0, \infty)$. -/
theorem IsHausdorffFunction.continuousOn {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) :
    ContinuousOn ϕ (Set.Ici 0) := hϕ.1

/-- A Hausdorff function is monotone on $[0, \infty)$. -/
theorem IsHausdorffFunction.monotoneOn {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) :
    MonotoneOn ϕ (Set.Ici 0) := hϕ.2.1

/-- A Hausdorff function vanishes at $0$. -/
theorem IsHausdorffFunction.apply_zero {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) : ϕ 0 = 0 :=
  hϕ.2.2.1

/-- A Hausdorff function is strictly positive on $(0, \infty)$. -/
theorem IsHausdorffFunction.pos {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) {r : ℝ} (hr : 0 < r) :
    0 < ϕ r := hϕ.2.2.2 r hr

/-- A Hausdorff function is nonnegative on $[0, \infty)$. -/
theorem IsHausdorffFunction.nonneg {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ϕ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [hϕ.apply_zero]
  · exact (hϕ.pos hpos).le

/-- A Hausdorff function tends to $0$ as $r \to 0^+$. -/
theorem IsHausdorffFunction.tendsto_zero {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) :
    Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0) := by
  have h0 : ContinuousWithinAt ϕ (Set.Ici 0) 0 := hϕ.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  rw [ContinuousWithinAt, hϕ.apply_zero] at h0
  exact h0.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Every Hausdorff function satisfies `MeasureTheory.IsDimensionFunction`. -/
theorem IsHausdorffFunction.isDimensionFunction {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) :
    IsDimensionFunction ϕ :=
  ⟨hϕ.monotoneOn.mono Set.Ioi_subset_Ici_self, hϕ.continuousOn.mono Set.Ioi_subset_Ici_self,
    hϕ.2.2.2, hϕ.tendsto_zero⟩

/-- Scaling a Hausdorff function by a positive constant preserves `IsHausdorffFunction`. -/
theorem IsHausdorffFunction.const_mul {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) {c : ℝ}
    (hc : 0 < c) : IsHausdorffFunction (fun r ↦ c * ϕ r) :=
  ⟨hϕ.continuousOn.const_smul c, fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left
    (hϕ.monotoneOn ha hb hab) hc.le, by simp [hϕ.apply_zero], fun r hr ↦ mul_pos hc (hϕ.pos hr)⟩

/-- Rescaling the input of a Hausdorff function by a positive constant preserves
`IsHausdorffFunction`. -/
theorem IsHausdorffFunction.comp_mul_pos {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) {c : ℝ}
    (hc : 0 < c) : IsHausdorffFunction (fun r ↦ ϕ (c * r)) := by
  refine ⟨hϕ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      (fun r hr ↦ mul_nonneg hc.le hr),
    fun a ha b hb hab ↦ hϕ.monotoneOn (mul_nonneg hc.le ha) (mul_nonneg hc.le hb)
      (mul_le_mul_of_nonneg_left hab hc.le),
    by simp [hϕ.apply_zero], fun r hr ↦ hϕ.pos (mul_pos hc hr)⟩

/-- Clamping the input of a Hausdorff function at $R > 0$ via $r \mapsto \phi(\min(r, R))$
preserves `IsHausdorffFunction`. -/
theorem IsHausdorffFunction.comp_min {ϕ : ℝ → ℝ} (hϕ : IsHausdorffFunction ϕ) {R : ℝ}
    (hR : 0 < R) : IsHausdorffFunction (fun r ↦ ϕ (min r R)) := by
  refine ⟨hϕ.continuousOn.comp (continuous_id.min continuous_const).continuousOn
      (fun r hr ↦ le_min hr hR.le),
    fun a ha b hb hab ↦ hϕ.monotoneOn (le_min ha hR.le) (le_min hb hR.le) (min_le_min_right R hab),
    by simp [min_eq_left hR.le, hϕ.apply_zero],
    fun r hr ↦ hϕ.pos (lt_min hr hR)⟩

/-- Every positive power $r \mapsto r^s$ ($s > 0$) is a Hausdorff function. -/
theorem isHausdorffFunction_rpow {s : ℝ} (hs : 0 < s) :
    IsHausdorffFunction (fun r : ℝ ↦ r ^ s) :=
  ⟨(Real.continuous_rpow_const hs.le).continuousOn,
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hs.le,
    Real.zero_rpow hs.ne', fun _ hr ↦ Real.rpow_pos_of_pos hr s⟩

/-- The identity function $r \mapsto r$ is a Hausdorff function. -/
theorem isHausdorffFunction_id : IsHausdorffFunction (id : ℝ → ℝ) :=
  ⟨continuous_id.continuousOn, fun _ _ _ _ hab ↦ hab, rfl, fun _ hr ↦ hr⟩

end HausdorffFunction

end PaperLib.MeasureTheory

/-! ### Open-Ball Covers -/

namespace PaperLib.Metric

section OpenBallCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A countable $\varepsilon$-cover of $S \subseteq X$ by open balls of positive radii at most
$\varepsilon$, represented by `c : ℕ → Option (X × ℝ)` where `none` contributes the empty set. -/
def IsOpenBallCover (ε : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) : Prop :=
  (∀ n x r, c n = some (x, r) → 0 < r ∧ r ≤ ε) ∧
    S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ Metric.ball p.1 p.2

/-- Definitional unfolding of `PaperLib.Metric.IsOpenBallCover`. -/
theorem isOpenBallCover_def (ε : ℝ) (S : Set X) (c : ℕ → Option (X × ℝ)) :
    IsOpenBallCover ε S c =
      ((∀ n x r, c n = some (x, r) → 0 < r ∧ r ≤ ε) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ Metric.ball p.1 p.2) := by rfl

/-- Characterization of `PaperLib.Metric.IsOpenBallCover`. -/
@[grind =]
theorem isOpenBallCover_iff {ε : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)} :
    IsOpenBallCover ε S c ↔
      (∀ n x r, c n = some (x, r) → 0 < r ∧ r ≤ ε) ∧
        S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ Metric.ball p.1 p.2 := Iff.rfl

/-- An $\varepsilon_1$-cover is also an $\varepsilon_2$-cover when
$\varepsilon_1 \le \varepsilon_2$. -/
theorem IsOpenBallCover.mono_scale {ε₁ ε₂ : ℝ} {S : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsOpenBallCover ε₁ S c) (hε : ε₁ ≤ ε₂) : IsOpenBallCover ε₂ S c :=
  ⟨fun n x r hcn ↦ ⟨(hc.1 n x r hcn).1, (hc.1 n x r hcn).2.trans hε⟩, hc.2⟩

/-- An $\varepsilon$-cover of $T$ covers every subset $S \subseteq T$. -/
theorem IsOpenBallCover.mono_set {ε : ℝ} {S T : Set X} {c : ℕ → Option (X × ℝ)}
    (hc : IsOpenBallCover ε T c) (hST : S ⊆ T) : IsOpenBallCover ε S c :=
  ⟨hc.1, hST.trans hc.2⟩

/-- The trivial empty cover `fun _ ↦ none` is an $\varepsilon$-cover of $\emptyset$. -/
theorem isOpenBallCover_empty (ε : ℝ) : IsOpenBallCover ε (∅ : Set X) (fun _ ↦ none) :=
  ⟨fun _ _ _ h ↦ by simp at h, Set.empty_subset _⟩

end OpenBallCover

end PaperLib.Metric

/-! ### Open-Ball Hausdorff Pre-Measure, Outer Measure, and Borel Measure -/

namespace PaperLib.MeasureTheory

section BallHausdorff

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\varepsilon$-scale open-ball Hausdorff pre-measure $\mathcal{H}_\varepsilon^\phi(S)$ on
a pseudometric space $X$. -/
noncomputable def ballHausdorffPreMeasure (ε : ℝ) (ϕ : ℝ → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (X × ℝ)) (_ : PaperLib.Metric.IsOpenBallCover ε S c),
    ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballHausdorffPreMeasure`. -/
theorem ballHausdorffPreMeasure_def (ε : ℝ) (ϕ : ℝ → ℝ) (S : Set X) :
    ballHausdorffPreMeasure ε ϕ S =
      ⨅ (c : ℕ → Option (X × ℝ)) (_ : PaperLib.Metric.IsOpenBallCover ε S c),
        ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := by rfl

@[simp]
theorem ballHausdorffPreMeasure_empty (ε : ℝ) (ϕ : ℝ → ℝ) :
    ballHausdorffPreMeasure ε ϕ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [ballHausdorffPreMeasure_def]
  exact (iInf₂_le (fun _ ↦ none) (PaperLib.Metric.isOpenBallCover_empty ε)).trans_eq (by simp)

/-- Monotonicity of `PaperLib.MeasureTheory.ballHausdorffPreMeasure` with respect to set
inclusion. -/
theorem ballHausdorffPreMeasure_mono_set (ε : ℝ) (ϕ : ℝ → ℝ) {S T : Set X} (hST : S ⊆ T) :
    ballHausdorffPreMeasure ε ϕ S ≤ ballHausdorffPreMeasure ε ϕ T := by
  rw [ballHausdorffPreMeasure_def, ballHausdorffPreMeasure_def]
  exact le_iInf₂ fun c hc ↦ iInf₂_le c (hc.mono_set hST)

/-- Antitonicity of `PaperLib.MeasureTheory.ballHausdorffPreMeasure` with respect to the scale
bound. -/
theorem ballHausdorffPreMeasure_anti_scale {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (ϕ : ℝ → ℝ) (S : Set X) :
    ballHausdorffPreMeasure ε₂ ϕ S ≤ ballHausdorffPreMeasure ε₁ ϕ S := by
  rw [ballHausdorffPreMeasure_def, ballHausdorffPreMeasure_def]
  exact le_iInf₂ fun c hc ↦ iInf₂_le c (hc.mono_scale hε)

/-- Countable subadditivity of `PaperLib.MeasureTheory.ballHausdorffPreMeasure` at a fixed
scale. -/
theorem ballHausdorffPreMeasure_iUnion_nat_le (ε : ℝ) (ϕ : ℝ → ℝ) (S : ℕ → Set X) :
    ballHausdorffPreMeasure ε ϕ (⋃ k, S k) ≤ ∑' k, ballHausdorffPreMeasure ε ϕ (S k) := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hsum_ne ↦ ?_
  obtain ⟨δ', hδ'_pos, hδ'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hδ.ne') ℕ
  have hcover : ∀ k, ∃ c : ℕ → Option (X × ℝ), PaperLib.Metric.IsOpenBallCover ε (S k) c ∧
      (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)) ≤
        ballHausdorffPreMeasure ε ϕ (S k) + δ' k := fun k ↦ by
    have hk_ne : ballHausdorffPreMeasure ε ϕ (S k) ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_ne.ne (le_tsum (fun m ↦ ballHausdorffPreMeasure ε ϕ (S m)) k)
    have hlt : ballHausdorffPreMeasure ε ϕ (S k) < ballHausdorffPreMeasure ε ϕ (S k) + δ' k :=
      ENNReal.lt_add_right hk_ne (ENNReal.coe_ne_zero.mpr (hδ'_pos k).ne')
    rw [ballHausdorffPreMeasure_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc, hcsum⟩ := hlt
    exact ⟨c, hc, hcsum.le⟩
  choose c hc_cov hc_sum using hcover
  let e := Nat.pairEquiv
  let c' : ℕ → Option (X × ℝ) := fun m ↦ c (e.symm m).1 (e.symm m).2
  have hc'_cov : PaperLib.Metric.IsOpenBallCover ε (⋃ k, S k) c' := by
    refine ⟨fun m x r hm ↦ (hc_cov (e.symm m).1).1 (e.symm m).2 x r hm, fun x hx ↦ ?_⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp ((hc_cov k).2 hxk)
    refine mem_iUnion.mpr ⟨e (k, n), ?_⟩
    simpa [c', Equiv.symm_apply_apply] using hxn
  have hsum_c' :
      (∑' m, Option.elim (c' m) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)) =
        ∑' k, ∑' n, Option.elim (c k n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := by
    dsimp only [c']
    have he := e.symm.tsum_eq (fun p : ℕ × ℕ ↦
      Option.elim (c p.1 p.2) 0 fun q ↦ ENNReal.ofReal (ϕ q.2))
    rw [he]
    exact tsum_prod' (f := fun p : ℕ × ℕ ↦ Option.elim (c p.1 p.2) 0 fun q ↦ ENNReal.ofReal (ϕ q.2))
  calc ballHausdorffPreMeasure ε ϕ (⋃ k, S k)
      ≤ ∑' m, Option.elim (c' m) 0 (fun p ↦ ENNReal.ofReal (ϕ p.2)) := by
          rw [ballHausdorffPreMeasure_def]; exact iInf₂_le c' hc'_cov
    _ = ∑' k, ∑' n, Option.elim (c k n) 0 (fun p ↦ ENNReal.ofReal (ϕ p.2)) := hsum_c'
    _ ≤ ∑' k, (ballHausdorffPreMeasure ε ϕ (S k) + δ' k) := tsum_le_tsum hc_sum
    _ = (∑' k, ballHausdorffPreMeasure ε ϕ (S k)) + ∑' k, (δ' k : ℝ≥0∞) := tsum_add
    _ ≤ (∑' k, ballHausdorffPreMeasure ε ϕ (S k)) + δ := by gcongr

/-- The radius-weighted open-ball Hausdorff outer measure $\mathcal{H}^\phi$ on a pseudometric
space $X$. -/
noncomputable def ballHausdorffOuterMeasure (ϕ : ℝ → ℝ) : OuterMeasure X where
  measureOf S := ⨆ (ε : ℝ) (_ : 0 < ε), ballHausdorffPreMeasure ε ϕ S
  empty := by simp
  mono h := iSup₂_mono fun ε _ ↦ ballHausdorffPreMeasure_mono_set ε ϕ h
  iUnion_nat S _ := by
    refine iSup₂_le fun ε hε ↦ (ballHausdorffPreMeasure_iUnion_nat_le ε ϕ S).trans ?_
    exact tsum_le_tsum fun k ↦
      le_iSup₂ (f := fun r (_ : 0 < r) ↦ ballHausdorffPreMeasure r ϕ (S k)) ε hε

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballHausdorffOuterMeasure`. -/
theorem ballHausdorffOuterMeasure_def (ϕ : ℝ → ℝ) (S : Set X) :
    ballHausdorffOuterMeasure ϕ S =
      ⨆ (ε : ℝ) (_ : 0 < ε), ballHausdorffPreMeasure ε ϕ S := by rfl

/-- Monotone-limit characterization: $\mathcal{H}_\varepsilon^\phi(S) \to \mathcal{H}^\phi(S)$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_ballHausdorffPreMeasure (ϕ : ℝ → ℝ) (S : Set X) :
    Filter.Tendsto (fun ε : ℝ ↦ ballHausdorffPreMeasure ε ϕ S) (𝓝[>] 0)
      (𝓝 (ballHausdorffOuterMeasure ϕ S)) := by
  rw [ballHausdorffOuterMeasure_def]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha
    obtain ⟨ε₀, hε₀, haε⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact haε.trans_le (ballHausdorffPreMeasure_anti_scale hε.2.le ϕ S)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (le_iSup₂ (f := fun r (_ : 0 < r) ↦ ballHausdorffPreMeasure r ϕ S) ε hε).trans_lt hb

/-- `PaperLib.MeasureTheory.ballHausdorffOuterMeasure` is additive on metrically separated sets. -/
theorem ballHausdorffOuterMeasure_union_of_areSeparated (ϕ : ℝ → ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    ballHausdorffOuterMeasure ϕ (A ∪ B) =
      ballHausdorffOuterMeasure ϕ A + ballHausdorffOuterMeasure ϕ B := by
  classical
  obtain ⟨r, hr0, hr⟩ := hAB
  refine le_antisymm (measure_union_le A B) ?_
  rw [ballHausdorffOuterMeasure_def, ballHausdorffOuterMeasure_def, ballHausdorffOuterMeasure_def]
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · have hbot : A = ∅ ∨ B = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨a, ha⟩ := hne.1
      obtain ⟨b, hb⟩ := hne.2
      exact edist_ne_top a b (top_le_iff.mp (hr a ha b hb))
    rcases hbot with rfl | rfl <;> simp
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hle_pre : ∀ ε : ℝ, 0 < ε → ε ≤ r.toReal / 3 →
      ballHausdorffPreMeasure ε ϕ A + ballHausdorffPreMeasure ε ϕ B ≤
        ballHausdorffPreMeasure ε ϕ (A ∪ B) := fun ε _ hεr ↦ by
    rw [ballHausdorffPreMeasure_def ε ϕ (A ∪ B)]
    refine le_iInf₂ fun c hc ↦ ?_
    let cA : ℕ → Option (X × ℝ) := fun n ↦
      match c n with
      | none => none
      | some p => if (Metric.ball p.1 p.2 ∩ A).Nonempty then some p else none
    let cB : ℕ → Option (X × ℝ) := fun n ↦
      match c n with
      | none => none
      | some p => if (Metric.ball p.1 p.2 ∩ B).Nonempty then some p else none
    have hcA : PaperLib.Metric.IsOpenBallCover ε A cA := by
      refine ⟨fun n x ρ hn ↦ ?_, fun a ha ↦ ?_⟩
      · cases hcn : c n with
        | none => simp [cA, hcn] at hn
        | some q =>
          simp only [cA, hcn] at hn
          split_ifs at hn
          simp only [Option.some.injEq] at hn
          rcases hn with rfl
          exact hc.1 n x ρ hcn
      · obtain ⟨n, hna⟩ := mem_iUnion.mp (hc.2 (Or.inl ha))
        cases hcn : c n with
        | none => simp [hcn] at hna
        | some q =>
          simp only [hcn, Option.elim_some] at hna
          have hne : (Metric.ball q.1 q.2 ∩ A).Nonempty := ⟨a, hna, ha⟩
          refine mem_iUnion.mpr ⟨n, ?_⟩
          simpa [cA, hcn, hne] using hna
    have hcB : PaperLib.Metric.IsOpenBallCover ε B cB := by
      refine ⟨fun n x ρ hn ↦ ?_, fun b hb ↦ ?_⟩
      · cases hcn : c n with
        | none => simp [cB, hcn] at hn
        | some q =>
          simp only [cB, hcn] at hn
          split_ifs at hn
          simp only [Option.some.injEq] at hn
          rcases hn with rfl
          exact hc.1 n x ρ hcn
      · obtain ⟨n, hnb⟩ := mem_iUnion.mp (hc.2 (Or.inr hb))
        cases hcn : c n with
        | none => simp [hcn] at hnb
        | some q =>
          simp only [hcn, Option.elim_some] at hnb
          have hne : (Metric.ball q.1 q.2 ∩ B).Nonempty := ⟨b, hnb, hb⟩
          refine mem_iUnion.mpr ⟨n, ?_⟩
          simpa [cB, hcn, hne] using hnb
    have hdisj : ∀ n,
        Option.elim (cA n) 0 (fun p ↦ ENNReal.ofReal (ϕ p.2)) +
          Option.elim (cB n) 0 (fun p ↦ ENNReal.ofReal (ϕ p.2)) ≤
          Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := fun n ↦ by
      cases hcn : c n with
      | none => simp [cA, cB, hcn]
      | some q =>
        by_cases hA : (Metric.ball q.1 q.2 ∩ A).Nonempty <;>
          by_cases hB : (Metric.ball q.1 q.2 ∩ B).Nonempty
        · exfalso
          obtain ⟨a, ha_ball, haA⟩ := hA
          obtain ⟨b, hb_ball, hbB⟩ := hB
          have hq_le : q.2 ≤ r.toReal / 3 := (hc.1 n q.1 q.2 hcn).2.trans hεr
          have hdist_ab : dist a b < r.toReal := by
            have := dist_triangle a q.1 b
            rw [dist_comm a q.1] at this
            rw [Metric.mem_ball, dist_comm] at ha_ball hb_ball
            linarith
          have hed_ab : edist a b < r := by
            rw [edist_dist, ← ENNReal.ofReal_toReal hr_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hdist_ab
          exact (hr a haA b hbB).not_gt hed_ab
        · simp [cA, cB, hcn, hA, hB]
        · simp [cA, cB, hcn, hA, hB]
        · simp [cA, cB, hcn, hA, hB]
    have hA_le : ballHausdorffPreMeasure ε ϕ A ≤
        ∑' n, Option.elim (cA n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := by
      rw [ballHausdorffPreMeasure_def]
      exact iInf₂_le cA hcA
    have hB_le : ballHausdorffPreMeasure ε ϕ B ≤
        ∑' n, Option.elim (cB n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := by
      rw [ballHausdorffPreMeasure_def]
      exact iInf₂_le cB hcB
    calc ballHausdorffPreMeasure ε ϕ A + ballHausdorffPreMeasure ε ϕ B
        ≤ (∑' n, Option.elim (cA n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)) +
            ∑' n, Option.elim (cB n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := add_le_add hA_le hB_le
      _ = ∑' n, (Option.elim (cA n) 0 (fun p ↦ ENNReal.ofReal (ϕ p.2)) +
            Option.elim (cB n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)) := tsum_add.symm
      _ ≤ ∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2) := tsum_le_tsum hdisj
  have htend : Filter.Tendsto (fun ε : ℝ ↦
      ballHausdorffPreMeasure ε ϕ A + ballHausdorffPreMeasure ε ϕ B) (𝓝[>] 0)
      (𝓝 ((⨆ (ε : ℝ) (_ : 0 < ε), ballHausdorffPreMeasure ε ϕ A) +
        ⨆ (ε : ℝ) (_ : 0 < ε), ballHausdorffPreMeasure ε ϕ B)) := by
    rw [← ballHausdorffOuterMeasure_def, ← ballHausdorffOuterMeasure_def]
    exact (tendsto_ballHausdorffPreMeasure ϕ A).add (tendsto_ballHausdorffPreMeasure ϕ B)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < r.toReal / 3 by positivity)] with ε hε
  exact (hle_pre ε hε.1 hε.2).trans
    (le_iSup₂ (f := fun r (_ : 0 < r) ↦ ballHausdorffPreMeasure r ϕ (A ∪ B)) ε hε.1)

/-- On any metric space, `PaperLib.MeasureTheory.ballHausdorffOuterMeasure` is a metric outer
measure. -/
theorem ballHausdorffOuterMeasure_isMetric {Y : Type*} [MetricSpace Y] (ϕ : ℝ → ℝ) :
    (ballHausdorffOuterMeasure ϕ : OuterMeasure Y).IsMetric :=
  fun _ _ ↦ ballHausdorffOuterMeasure_union_of_areSeparated ϕ

/-- The Borel measure associated to `PaperLib.MeasureTheory.ballHausdorffOuterMeasure` on a
metric space. -/
noncomputable def ballHausdorffMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) : Measure Y :=
  (ballHausdorffOuterMeasure ϕ).toMeasure (ballHausdorffOuterMeasure_isMetric ϕ).le_caratheodory

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballHausdorffMeasure`. -/
theorem ballHausdorffMeasure_def {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) :
    (ballHausdorffMeasure ϕ : Measure Y) =
      (ballHausdorffOuterMeasure ϕ).toMeasure
        (ballHausdorffOuterMeasure_isMetric ϕ).le_caratheodory := by
  rfl

/-- Borel regularity of `PaperLib.MeasureTheory.ballHausdorffOuterMeasure`: trimming to the Borel
$\sigma$-algebra leaves `ballHausdorffOuterMeasure` unchanged. -/
@[simp]
theorem trim_ballHausdorffOuterMeasure [MeasurableSpace X] [BorelSpace X] (ϕ : ℝ → ℝ) :
    (ballHausdorffOuterMeasure ϕ : OuterMeasure X).trim = ballHausdorffOuterMeasure ϕ := by
  refine le_antisymm (fun S ↦ ?_) (OuterMeasure.le_trim _)
  by_cases htop : ballHausdorffOuterMeasure ϕ S = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hcover_k : ∀ k : ℕ, ∃ c : ℕ → Option (X × ℝ),
      PaperLib.Metric.IsOpenBallCover (1 / ((k : ℝ) + 1)) S c ∧
        (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (ϕ p.2)) ≤
          ballHausdorffOuterMeasure ϕ S + η := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk_le : ballHausdorffPreMeasure (1 / ((k : ℝ) + 1)) ϕ S ≤
        ballHausdorffOuterMeasure ϕ S := by
      rw [ballHausdorffOuterMeasure_def]
      exact le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ ballHausdorffPreMeasure ε ϕ S) _ hpos
    have hlt : ballHausdorffPreMeasure (1 / ((k : ℝ) + 1)) ϕ S <
        ballHausdorffOuterMeasure ϕ S + η :=
      hk_le.trans_lt (ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.mpr hη.ne'))
    rw [ballHausdorffPreMeasure_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc, hsum⟩ := hlt
    exact ⟨c, hc, hsum.le⟩
  choose c hc_cov hc_sum using hcover_k
  let U : ℕ → Set X := fun k ↦ ⋃ n, Option.elim (c k n) ∅ fun p ↦ Metric.ball p.1 p.2
  let B : Set X := ⋂ k, U k
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun k ↦
    (isOpen_iUnion fun n ↦ by
      cases c k n with
      | none => exact isOpen_empty
      | some p => exact Metric.isOpen_ball).measurableSet
  have hSB : S ⊆ B := subset_iInter fun k ↦ (hc_cov k).2
  have hB_le : ballHausdorffOuterMeasure ϕ B ≤ ballHausdorffOuterMeasure ϕ S + η := by
    rw [ballHausdorffOuterMeasure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk_le : 1 / ((k : ℝ) + 1) ≤ ε := by simpa [one_div] using hk.le
    have hk_Uk : PaperLib.Metric.IsOpenBallCover (1 / ((k : ℝ) + 1)) (U k) (c k) :=
      ⟨(hc_cov k).1, subset_rfl⟩
    have hk_cov : PaperLib.Metric.IsOpenBallCover ε B (c k) :=
      (hk_Uk.mono_set (iInter_subset U k)).mono_scale hk_le
    rw [ballHausdorffPreMeasure_def]
    exact (iInf₂_le (c k) hk_cov).trans (hc_sum k)
  rw [OuterMeasure.trim_eq_iInf]
  exact (iInf₂_le B hSB).trans ((iInf_le _ hB_meas).trans hB_le)

/-- By Borel regularity, `PaperLib.MeasureTheory.ballHausdorffMeasure` agrees with
`PaperLib.MeasureTheory.ballHausdorffOuterMeasure` on all subsets $S \subseteq Y$. -/
@[simp, grind =]
theorem ballHausdorffMeasure_apply {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) (S : Set Y) :
    ballHausdorffMeasure ϕ S = ballHausdorffOuterMeasure ϕ S := by
  rw [ballHausdorffMeasure_def, ← Measure.coe_toOuterMeasure,
    toMeasure_toOuterMeasure, trim_ballHausdorffOuterMeasure]

/-- Scaling a gauge by a positive constant $c > 0$ scales `ballHausdorffMeasure` by $c$. -/
theorem ballHausdorffMeasure_const_mul {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (ballHausdorffMeasure (fun r ↦ c * ϕ r) : Measure Y) =
      ENNReal.ofReal c • ballHausdorffMeasure ϕ := by
  ext S _
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [ballHausdorffMeasure_apply, smul_apply, smul_eq_mul, ballHausdorffOuterMeasure_def]
  rw [ENNReal.mul_iSup]
  congr 1; funext ε
  rw [ENNReal.mul_iSup]
  congr 1; funext hε
  rw [ballHausdorffPreMeasure_def, ballHausdorffPreMeasure_def,
    ENNReal.mul_iInf_of_ne hc0 hctop]
  congr 1; funext cover
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  congr 1; funext hcover
  rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal c)]
  refine tsum_congr fun n ↦ ?_
  cases cover n with
  | none => simp
  | some p => simp [ENNReal.ofReal_mul hc.le]

/-- Local asymptotic dominance $\phi(r) \le c\,\psi(r)$ as $r \to 0^+$ with $c > 0$ implies
$\mathcal{H}^\phi \le c\,\mathcal{H}^\psi$. -/
theorem ballHausdorffMeasure_le_smul_of_eventually_le {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ϕ ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ c * ψ r) :
    (ballHausdorffMeasure ϕ : Measure Y) ≤ ENNReal.ofReal c • ballHausdorffMeasure ψ := by
  obtain ⟨δ, hδ, hδ_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hle
  refine Measure.le_iff'.mpr fun S ↦ ?_
  simp only [ballHausdorffMeasure_apply, smul_apply, smul_eq_mul]
  have h_pre : ∀ ε : ℝ, 0 < ε → ε < δ →
      ballHausdorffPreMeasure ε ϕ S ≤ ENNReal.ofReal c * ballHausdorffPreMeasure ε ψ S :=
    fun ε _ hεδ ↦ by
      have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      rw [ballHausdorffPreMeasure_def, ballHausdorffPreMeasure_def,
        ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun cover ↦ ?_
      rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hcover ↦ ?_
      refine (iInf₂_le cover hcover).trans ?_
      rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal c)]
      refine tsum_le_tsum fun n ↦ ?_
      cases hcn : cover n with
      | none => simp
      | some p =>
        have hp_pos : 0 < p.2 := (hcover.1 n p.1 p.2 hcn).1
        have hp_lt : p.2 < δ := (hcover.1 n p.1 p.2 hcn).2.trans_lt hεδ
        simp only [Option.elim_some, ← ENNReal.ofReal_mul hc.le]
        exact ENNReal.ofReal_le_ofReal (hδ_le ⟨hp_pos, hp_lt⟩)
  have htend1 : Filter.Tendsto (fun ε : ℝ ↦ ballHausdorffPreMeasure ε ϕ S) (𝓝[>] 0)
      (𝓝 (ballHausdorffOuterMeasure ϕ S)) := tendsto_ballHausdorffPreMeasure ϕ S
  have htend2 : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal c * ballHausdorffPreMeasure ε ψ S)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * ballHausdorffOuterMeasure ψ S)) :=
    ENNReal.Tendsto.const_mul (tendsto_ballHausdorffPreMeasure ψ S) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto htend1 htend2
    (Eventually.mono (Ioo_mem_nhdsGT hδ) fun ε hε ↦ h_pre ε hε.1 hε.2)

/-- If $\phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\psi(r) > 0$ for small $r > 0$), then every
set of finite $\mathcal{H}^\psi$-measure has $\mathcal{H}^\phi$-measure zero. -/
theorem ballHausdorffMeasure_eq_zero_of_tendsto_div_zero {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ϕ ψ : ℝ → ℝ} (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {S : Set Y} (hS : ballHausdorffMeasure ψ S < ⊤) :
    ballHausdorffMeasure ϕ S = 0 := by
  by_contra hne
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.exists_nnreal_pos_mul_lt hS.ne hne
  have hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ (c : ℝ) * ψ r := by
    filter_upwards [htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hc_pos)), hψ] with r hr hψr
    exact ((div_lt_iff₀ hψr).mp hr).le
  have hbound := Measure.le_iff'.mp
    (ballHausdorffMeasure_le_smul_of_eventually_le (Y := Y) (NNReal.coe_pos.mpr hc_pos) hle) S
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_coe_nnreal] at hbound
  exact hc_lt.not_ge hbound

end BallHausdorff

/-! ### Lower and Upper Gauge Densities -/

section GaugeDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *lower $\phi$-density* of a measure $\mu$ at $x \in X$:
$\underline{D}_\mu^\phi(x) := \liminf_{r \to 0^+} \mu(B(x, r)) / \phi(r) \in [0, \infty]$. -/
noncomputable def lowerGaugeDensity (μ : Measure X) (ϕ : ℝ → ℝ) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) (𝓝[>] 0)

/-- The *upper $\phi$-density* of a measure $\mu$ at $x \in X$:
$\overline{D}_\mu^\phi(x) := \limsup_{r \to 0^+} \mu(B(x, r)) / \phi(r) \in [0, \infty]$. -/
noncomputable def upperGaugeDensity (μ : Measure X) (ϕ : ℝ → ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) (𝓝[>] 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.lowerGaugeDensity`. -/
theorem lowerGaugeDensity_def (μ : Measure X) (ϕ : ℝ → ℝ) (x : X) :
    lowerGaugeDensity μ ϕ x =
      liminf (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) (𝓝[>] 0) := by rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperGaugeDensity`. -/
theorem upperGaugeDensity_def (μ : Measure X) (ϕ : ℝ → ℝ) (x : X) :
    upperGaugeDensity μ ϕ x =
      limsup (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) (𝓝[>] 0) := by rfl

/-- The lower $\phi$-density never exceeds the upper $\phi$-density. -/
theorem lowerGaugeDensity_le_upperGaugeDensity (μ : Measure X) (ϕ : ℝ → ℝ) (x : X) :
    lowerGaugeDensity μ ϕ x ≤ upperGaugeDensity μ ϕ x := liminf_le_limsup

/-- The zero measure has lower $\phi$-density `0` everywhere. -/
@[simp]
theorem lowerGaugeDensity_zero (ϕ : ℝ → ℝ) (x : X) :
    lowerGaugeDensity (0 : Measure X) ϕ x = 0 := by simp [lowerGaugeDensity]

/-- The zero measure has upper $\phi$-density `0` everywhere. -/
@[simp]
theorem upperGaugeDensity_zero (ϕ : ℝ → ℝ) (x : X) :
    upperGaugeDensity (0 : Measure X) ϕ x = 0 := by simp [upperGaugeDensity]

/-- Scaling the gauge by $c > 0$ scales `lowerGaugeDensity` by $c^{-1}$. -/
theorem lowerGaugeDensity_const_mul (μ : Measure X) (ϕ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x : X) :
    lowerGaugeDensity μ (fun r ↦ c * ϕ r) x = (ENNReal.ofReal c)⁻¹ * lowerGaugeDensity μ ϕ x := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [lowerGaugeDensity]
  have hfun : (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (c * ϕ r)) =
      fun r : ℝ ↦ (ENNReal.ofReal c)⁻¹ * (μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) := by
    ext r
    by_cases hϕ : ϕ r ≤ 0
    · have hmul : c * ϕ r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hϕ
      rw [ENNReal.ofReal_eq_zero.mpr hmul, ENNReal.ofReal_eq_zero.mpr hϕ]
      by_cases hμ : μ (Metric.ball x r) = 0
      · simp [hμ]
      · simp [ENNReal.div_zero, hμ, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hctop)]
    · push Not at hϕ
      rw [ENNReal.ofReal_mul hc.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
      ac_rfl
  rw [hfun]
  exact ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr hc0)

/-- Scaling the gauge by $c > 0$ scales `upperGaugeDensity` by $c^{-1}$. -/
theorem upperGaugeDensity_const_mul (μ : Measure X) (ϕ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x : X) :
    upperGaugeDensity μ (fun r ↦ c * ϕ r) x = (ENNReal.ofReal c)⁻¹ * upperGaugeDensity μ ϕ x := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  simp only [upperGaugeDensity]
  have hfun : (fun r : ℝ ↦ μ (Metric.ball x r) / ENNReal.ofReal (c * ϕ r)) =
      fun r : ℝ ↦ (ENNReal.ofReal c)⁻¹ * (μ (Metric.ball x r) / ENNReal.ofReal (ϕ r)) := by
    ext r
    by_cases hϕ : ϕ r ≤ 0
    · have hmul : c * ϕ r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hϕ
      rw [ENNReal.ofReal_eq_zero.mpr hmul, ENNReal.ofReal_eq_zero.mpr hϕ]
      by_cases hμ : μ (Metric.ball x r) = 0
      · simp [hμ]
      · simp [ENNReal.div_zero, hμ, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hctop)]
    · push Not at hϕ
      rw [ENNReal.ofReal_mul hc.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
      ac_rfl
  rw [hfun]
  exact ENNReal.limsup_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr hc0)

end GaugeDensity

/-! ### Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: $\mathcal{H}_{\mathrm{ball}}^{\mathrm{id}}([0, 1]) > 0$. -/
theorem ballHausdorffMeasure_id_Icc_pos :
    0 < ballHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) := by
  have hle : (1 : ℝ≥0∞) ≤ 2 * ballHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) := by
    rw [ballHausdorffMeasure_apply, ballHausdorffOuterMeasure_def]
    refine le_trans ?_ (mul_le_mul_right
      (le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ ballHausdorffPreMeasure ε id (Set.Icc 0 1))
        (1 : ℝ) zero_lt_one) 2)
    rw [ballHausdorffPreMeasure_def, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    refine le_iInf fun c ↦ ?_
    rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    refine le_iInf fun hc ↦ ?_
    have hvol : volume (Set.Icc (0 : ℝ) 1) ≤
        ∑' n, volume (Option.elim (c n) (∅ : Set ℝ) fun p ↦ Metric.ball p.1 p.2) :=
      (measure_mono hc.2).trans (measure_iUnion_le _)
    have h1 : (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
    rw [h1]
    refine hvol.trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    cases hcn : c n with
    | none => simp
    | some p =>
      simp only [Option.elim_some, Real.volume_ball, id_eq]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at hle
  norm_num at hle

/-- Finite witness on `ℝ`: $\mathcal{H}_{\mathrm{ball}}^{\mathrm{id}}([0, 1]) < \infty$. -/
theorem ballHausdorffMeasure_id_Icc_lt_top :
    ballHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) < ⊤ := by
  have hle : ballHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) ≤ 1 := by
    rw [ballHausdorffMeasure_apply, ballHausdorffOuterMeasure_def]
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let r : ℝ := 1 / ((N : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ ε := hN.le
    let c : ℕ → Option (ℝ × ℝ) := fun n ↦
      if n < N + 1 then some (((n : ℝ) + 1 / 2) / ((N : ℝ) + 1), r) else none
    have hc : PaperLib.Metric.IsOpenBallCover ε (Set.Icc (0 : ℝ) 1) c := by
      refine ⟨fun n x ρ hn ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp [c] at hn
        split_ifs at hn
        simp only [Option.some.injEq] at hn
        rcases Prod.ext_iff.mp hn with ⟨_, rfl⟩
        exact ⟨hr_pos, hr_le⟩
      · let k : ℕ := min N (Nat.floor (x * ((N : ℝ) + 1)))
        have hkN : k < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
        refine mem_iUnion.mpr ⟨k, ?_⟩
        simp only [c, hkN, ↓reduceIte, Option.elim_some, Metric.mem_ball, Real.dist_eq]
        have hx0 : 0 ≤ x := hx.1
        have hx1 : x ≤ 1 := hx.2
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hfloor : (Nat.floor (x * ((N : ℝ) + 1)) : ℝ) ≤ x * ((N : ℝ) + 1) :=
          Nat.floor_le (mul_nonneg hx0 hN1.le)
        have hlt_floor : x * ((N : ℝ) + 1) < (Nat.floor (x * ((N : ℝ) + 1)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hbounds : (k : ℝ) ≤ x * ((N : ℝ) + 1) ∧ x * ((N : ℝ) + 1) ≤ (k : ℝ) + 1 := by
          rcases le_total N (Nat.floor (x * ((N : ℝ) + 1))) with hleN | hleF
          · have hk_eq : k = N := min_eq_left hleN
            rw [hk_eq]
            refine ⟨(Nat.cast_le.mpr hleN).trans hfloor, ?_⟩
            nlinarith
          · have hk_eq : k = Nat.floor (x * ((N : ℝ) + 1)) := min_eq_right hleF
            rw [hk_eq]
            exact ⟨hfloor, hlt_floor.le⟩
        have habs : |x - ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1)| ≤ 1 / (2 * ((N : ℝ) + 1)) := by
          rw [abs_le]
          have h1 : x - ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1) =
              (x * ((N : ℝ) + 1) - ((k : ℝ) + 1 / 2)) / ((N : ℝ) + 1) := by
            field_simp [hN1.ne']
          rw [h1]
          constructor
          · have : -(1 : ℝ) / 2 ≤ x * ((N : ℝ) + 1) - ((k : ℝ) + 1 / 2) := by linarith
            have hd := div_le_div_of_nonneg_right this hN1.le
            have heq : (-(1 : ℝ) / 2) / ((N : ℝ) + 1) = -(1 / (2 * ((N : ℝ) + 1))) := by
              field_simp [hN1.ne']
            linarith
          · have : x * ((N : ℝ) + 1) - ((k : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
            have hd := div_le_div_of_nonneg_right this hN1.le
            have heq : (1 / 2 : ℝ) / ((N : ℝ) + 1) = 1 / (2 * ((N : ℝ) + 1)) := by
              field_simp [hN1.ne']
            linarith
        have hstrict : 1 / (2 * ((N : ℝ) + 1)) < r := by
          dsimp [r]
          rw [one_div_lt_one_div (by positivity) hN1]
          linarith
        exact habs.trans_lt hstrict
    rw [ballHausdorffPreMeasure_def]
    refine (iInf₂_le c hc).trans ?_
    have hsum : (∑' n, Option.elim (c n) 0 fun p ↦ ENNReal.ofReal (id p.2)) =
        ∑ _ ∈ Finset.range (N + 1), ENNReal.ofReal r := by
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt : n < N + 1 := Finset.mem_range.mp hn
        simp only [c, hlt, ↓reduceIte, Option.elim_some, id_eq]
      · intro n hn
        have hge : ¬ n < N + 1 := Finset.mem_range.not.mp hn
        simp only [c, hge, ↓reduceIte, Option.elim_none]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_one.mpr ?_
    dsimp [r]
    push_cast
    rw [mul_one_div_cancel (by positivity)]
  exact hle.trans_lt ENNReal.one_lt_top

end Witnesses

end PaperLib.MeasureTheory
