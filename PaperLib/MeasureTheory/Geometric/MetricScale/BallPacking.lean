module

public import PaperLib.MeasureTheory.Geometric.MetricScale.BallHausdorff

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radius-Weighted Open-Ball Packing Measures

This module develops open-ball $\varepsilon$-packings (`PaperLib.Metric.IsOpenBallPacking`), the
$\varepsilon$-approximating radius-weighted open-ball packing pre-measure
`PaperLib.MeasureTheory.ballPackingPreMeasureAux`, the packing pre-measure
`PaperLib.MeasureTheory.ballPackingPreMeasure`, the outer measure
`PaperLib.MeasureTheory.ballPackingOuterMeasure`, and the Borel packing measure
`PaperLib.MeasureTheory.ballPackingMeasure` weighted by an arbitrary gauge
$\phi : \mathbb{R} \to \mathbb{R}$.

Following Tricot, Cutler, and Helfter, packings consist of countable families of pairwise disjoint
open balls $B(x_i, r_i)$ centered in the target set $S$ with $0 < r_i \le \varepsilon$, weighted by
$\phi(r_i)$. On any pseudometric space, `ballPackingPreMeasure` is finitely subadditive,
superadditive across metrically separated intersections, and closure-invariant for gauges
continuous on $(0, \infty)$. Consequently, `ballPackingOuterMeasure` is a Borel-regular metric
outer measure whose Borel trim agrees with `ballPackingOuterMeasure` on all subsets. We also
establish the universal maximal-separated-net comparison
$\mathcal{H}^\phi \le \mathcal{P}^{\phi(2\,\cdot)}$ on arbitrary pseudometric spaces and
nontrivial witnesses on $[0, 1] \subseteq \mathbb{R}$.

## Main definitions

- `PaperLib.Metric.IsOpenBallPacking`: countable pairwise-disjoint $\varepsilon$-open-ball
  packings.
- `PaperLib.MeasureTheory.ballPackingPreMeasureAux`,
  `PaperLib.MeasureTheory.ballPackingPreMeasure`,
  `PaperLib.MeasureTheory.ballPackingOuterMeasure`,
  `PaperLib.MeasureTheory.ballPackingMeasure`: radius-weighted open-ball packing pre-measure,
  outer measure, and Borel measure.

## Main results

- `PaperLib.MeasureTheory.ballPackingPreMeasure_closure`
- `PaperLib.MeasureTheory.ballPackingOuterMeasure_isMetric`,
  `PaperLib.MeasureTheory.trim_ballPackingOuterMeasure`,
  `PaperLib.MeasureTheory.ballPackingMeasure_apply`
- `PaperLib.MeasureTheory.ballPackingOuterMeasure_const_mul`,
  `PaperLib.MeasureTheory.ballPackingMeasure_const_mul`,
  `PaperLib.MeasureTheory.ballPackingOuterMeasure_le_smul_of_eventually_le`,
  `PaperLib.MeasureTheory.ballPackingMeasure_le_smul_of_eventually_le`,
  `PaperLib.MeasureTheory.ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero`,
  `PaperLib.MeasureTheory.ballPackingMeasure_eq_zero_of_tendsto_div_zero`
- `PaperLib.MeasureTheory.ballHausdorffOuterMeasure_le_ballPackingOuterMeasure_two_mul`,
  `PaperLib.MeasureTheory.ballPackingMeasure_id_Icc_pos`,
  `PaperLib.MeasureTheory.ballPackingMeasure_id_Icc_lt_top`

## References

- C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge Philos. Soc. 91
  (1982), 57–74, `doi:10.1017/s0305004100059119`.
- C. D. Cutler, *The density theorem and Hausdorff inequality for packing measure in general
  metric spaces*, Illinois J. Math. 39 (1995), 676–694, `doi:10.1215/ijm/1255986272`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/cbo9780511623813`.
- M. Helfter, *Sets with arbitrary Hausdorff and packing scales in infinite dimensional Banach
  spaces*, Journal of Fractal Geometry (2025), `doi:10.4171/jfg/177`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Open-Ball Packings -/

namespace PaperLib.Metric

section OpenBallPacking

variable {X : Type*} [PseudoMetricSpace X]

/-- A countable $\varepsilon$-packing of $S \subseteq X$ by pairwise disjoint open balls centered
in $S$ with positive radii at most $\varepsilon$, represented by `p : ℕ → Option (X × ℝ)`. -/
def IsOpenBallPacking (ε : ℝ) (S : Set X) (p : ℕ → Option (X × ℝ)) : Prop :=
  (∀ n x r, p n = some (x, r) → x ∈ S ∧ 0 < r ∧ r ≤ ε) ∧
    Pairwise fun i j ↦
      Disjoint (Option.elim (p i) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2)
        (Option.elim (p j) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2)

/-- Definitional unfolding of `PaperLib.Metric.IsOpenBallPacking`. -/
theorem isOpenBallPacking_def (ε : ℝ) (S : Set X) (p : ℕ → Option (X × ℝ)) :
    IsOpenBallPacking ε S p =
      ((∀ n x r, p n = some (x, r) → x ∈ S ∧ 0 < r ∧ r ≤ ε) ∧
        Pairwise fun i j ↦
          Disjoint (Option.elim (p i) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2)
            (Option.elim (p j) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2)) := by rfl

/-- Characterization of `PaperLib.Metric.IsOpenBallPacking`. -/
@[grind =]
theorem isOpenBallPacking_iff {ε : ℝ} {S : Set X} {p : ℕ → Option (X × ℝ)} :
    IsOpenBallPacking ε S p ↔
      (∀ n x r, p n = some (x, r) → x ∈ S ∧ 0 < r ∧ r ≤ ε) ∧
        Pairwise fun i j ↦
          Disjoint (Option.elim (p i) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2)
            (Option.elim (p j) (∅ : Set X) fun q ↦ Metric.ball q.1 q.2) := by rfl

/-- The trivial empty packing `fun _ ↦ none` is an $\varepsilon$-packing of any $S \subseteq X$. -/
theorem isOpenBallPacking_empty (ε : ℝ) (S : Set X) :
    IsOpenBallPacking ε S (fun _ ↦ none) :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ ↦ by simp⟩

/-- Monotonicity of `PaperLib.Metric.IsOpenBallPacking` in the scale bound and target set. -/
theorem IsOpenBallPacking.mono {ε₁ ε₂ : ℝ} {S T : Set X} {p : ℕ → Option (X × ℝ)}
    (hp : IsOpenBallPacking ε₁ S p) (hε : ε₁ ≤ ε₂) (hST : S ⊆ T) :
    IsOpenBallPacking ε₂ T p :=
  ⟨fun n x r hn ↦
    let h := hp.1 n x r hn
    ⟨hST h.1, h.2.1, h.2.2.trans hε⟩, hp.2⟩

/-- Restricting an open-ball packing to a predicate on indices yields an open-ball packing. -/
theorem IsOpenBallPacking.filter {ε : ℝ} {S : Set X} {p : ℕ → Option (X × ℝ)}
    (hp : IsOpenBallPacking ε S p) (P : ℕ → Prop) [DecidablePred P] :
    IsOpenBallPacking ε S (fun n ↦ if P n then p n else none) := by
  refine ⟨fun n x r hn ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hP : P n
    · simp only [hP, ↓reduceIte] at hn
      exact hp.1 n x r hn
    · simp [hP] at hn
  · by_cases hi : P i <;> by_cases hj : P j <;> simp only [hi, hj, ↓reduceIte, Option.elim_none]
    · exact hp.2 hij
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left

/-- Distinct balls in an open-ball packing have centers at distance at least the maximum radius. -/
theorem IsOpenBallPacking.max_radius_le_dist {ε : ℝ} {S : Set X} {p : ℕ → Option (X × ℝ)}
    (hp : IsOpenBallPacking ε S p) {i j : ℕ} (hij : i ≠ j) {xi xj : X} {ri rj : ℝ}
    (hi : p i = some (xi, ri)) (hj : p j = some (xj, rj)) :
    max ri rj ≤ dist xi xj := by
  have hdisj := hp.2 hij
  simp only [hi, hj, Option.elim_some] at hdisj
  have hxi_not : xi ∉ Metric.ball xj rj :=
    disjoint_left.mp hdisj (Metric.mem_ball_self (hp.1 i xi ri hi).2.1)
  have hxj_not : xj ∉ Metric.ball xi ri :=
    disjoint_right.mp hdisj (Metric.mem_ball_self (hp.1 j xj rj hj).2.1)
  rw [Metric.mem_ball, not_lt] at hxi_not
  rw [Metric.mem_ball, not_lt, dist_comm] at hxj_not
  exact max_le hxj_not hxi_not

end OpenBallPacking

end PaperLib.Metric

/-! ### Open-Ball Packing Pre-Measure, Outer Measure, and Borel Measure -/

namespace PaperLib.MeasureTheory

section BallPackingPreMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\varepsilon$-scale open-ball packing pre-measure $\mathcal{P}_\varepsilon^\phi(S)$ on
a pseudometric space $X$. -/
noncomputable def ballPackingPreMeasureAux (ε : ℝ) (ϕ : ℝ → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ (p : ℕ → Option (X × ℝ)) (_ : PaperLib.Metric.IsOpenBallPacking ε S p),
    ∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballPackingPreMeasureAux`. -/
theorem ballPackingPreMeasureAux_def (ε : ℝ) (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingPreMeasureAux ε ϕ S =
      ⨆ (p : ℕ → Option (X × ℝ)) (_ : PaperLib.Metric.IsOpenBallPacking ε S p),
        ∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := by rfl

/-- Any $\varepsilon$-packing of $S$ bounds `ballPackingPreMeasureAux ε ϕ S` from below. -/
theorem le_ballPackingPreMeasureAux_of_isOpenBallPacking {ε : ℝ} {ϕ : ℝ → ℝ} {S : Set X}
    {p : ℕ → Option (X × ℝ)} (hp : PaperLib.Metric.IsOpenBallPacking ε S p) :
    (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) ≤
      ballPackingPreMeasureAux ε ϕ S := by
  rw [ballPackingPreMeasureAux_def]
  exact le_iSup₂ (f := fun q (_ : PaperLib.Metric.IsOpenBallPacking ε S q) ↦
    ∑' n, Option.elim (q n) 0 fun r ↦ ENNReal.ofReal (ϕ r.2)) p hp

@[simp]
theorem ballPackingPreMeasureAux_empty (ε : ℝ) (ϕ : ℝ → ℝ) :
    ballPackingPreMeasureAux ε ϕ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [ballPackingPreMeasureAux_def]
  refine iSup₂_le fun p hp ↦ ?_
  have hnone : ∀ n, p n = none := fun n ↦ by
    cases hpn : p n with
    | none => rfl
    | some q => exact False.elim (hp.1 n q.1 q.2 hpn).1
  simp [hnone]

/-- Monotonicity of `ballPackingPreMeasureAux` with respect to set inclusion. -/
theorem ballPackingPreMeasureAux_mono_set (ε : ℝ) (ϕ : ℝ → ℝ) {S T : Set X} (hST : S ⊆ T) :
    ballPackingPreMeasureAux ε ϕ S ≤ ballPackingPreMeasureAux ε ϕ T := by
  rw [ballPackingPreMeasureAux_def]
  exact iSup₂_le fun p hp ↦ le_ballPackingPreMeasureAux_of_isOpenBallPacking (hp.mono le_rfl hST)

/-- Monotonicity of `ballPackingPreMeasureAux` with respect to the scale bound. -/
theorem ballPackingPreMeasureAux_mono_scale {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingPreMeasureAux ε₁ ϕ S ≤ ballPackingPreMeasureAux ε₂ ϕ S := by
  rw [ballPackingPreMeasureAux_def]
  exact iSup₂_le fun p hp ↦ le_ballPackingPreMeasureAux_of_isOpenBallPacking (hp.mono hε Subset.rfl)

/-- Binary subadditivity of `ballPackingPreMeasureAux`. -/
theorem ballPackingPreMeasureAux_union_le (ε : ℝ) (ϕ : ℝ → ℝ) (A B : Set X) :
    ballPackingPreMeasureAux ε ϕ (A ∪ B) ≤
      ballPackingPreMeasureAux ε ϕ A + ballPackingPreMeasureAux ε ϕ B := by
  classical
  rw [ballPackingPreMeasureAux_def]
  refine iSup₂_le fun p hp ↦ ?_
  let P : ℕ → Prop := fun n ↦ Option.elim (p n) False fun q ↦ q.1 ∈ A
  let pA : ℕ → Option (X × ℝ) := fun n ↦ if P n then p n else none
  let pB : ℕ → Option (X × ℝ) := fun n ↦ if ¬ P n then p n else none
  have hpA : PaperLib.Metric.IsOpenBallPacking ε A pA := by
    refine ⟨fun n x r hn ↦ ?_, (hp.filter P).2⟩
    by_cases hP : P n
    · simp only [pA, hP, ↓reduceIte] at hn
      exact ⟨by simpa [P, hn] using hP, (hp.1 n x r hn).2.1, (hp.1 n x r hn).2.2⟩
    · simp [pA, hP] at hn
  have hpB : PaperLib.Metric.IsOpenBallPacking ε B pB := by
    refine ⟨fun n x r hn ↦ ?_, (hp.filter fun n ↦ ¬ P n).2⟩
    by_cases hP : P n
    · simp [pB, hP] at hn
    · simp only [pB, hP, not_false_eq_true, ↓reduceIte] at hn
      rcases (hp.1 n x r hn).1 with hxA | hxB
      · exact False.elim (hP (by simpa [P, hn] using hxA))
      · exact ⟨hxB, (hp.1 n x r hn).2.1, (hp.1 n x r hn).2.2⟩
  have hsplit : ∀ n,
      Option.elim (p n) (0 : ℝ≥0∞) (fun q ↦ ENNReal.ofReal (ϕ q.2)) ≤
        Option.elim (pA n) 0 (fun q ↦ ENNReal.ofReal (ϕ q.2)) +
          Option.elim (pB n) 0 (fun q ↦ ENNReal.ofReal (ϕ q.2)) := fun n ↦ by
    by_cases hP : P n <;> simp [pA, pB, hP]
  calc (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2))
      ≤ ∑' n, (Option.elim (pA n) 0 (fun q ↦ ENNReal.ofReal (ϕ q.2)) +
          Option.elim (pB n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) := tsum_le_tsum hsplit
    _ = (∑' n, Option.elim (pA n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) +
          ∑' n, Option.elim (pB n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := tsum_add
    _ ≤ ballPackingPreMeasureAux ε ϕ A + ballPackingPreMeasureAux ε ϕ B :=
        add_le_add (le_ballPackingPreMeasureAux_of_isOpenBallPacking hpA)
          (le_ballPackingPreMeasureAux_of_isOpenBallPacking hpB)

/-- Closure invariance of `ballPackingPreMeasureAux` at any fixed scale when $\phi$ is continuous
on $(0, \infty)$. -/
theorem ballPackingPreMeasureAux_closure (ε : ℝ) {ϕ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0))
    (S : Set X) :
    ballPackingPreMeasureAux ε ϕ (closure S) = ballPackingPreMeasureAux ε ϕ S := by
  classical
  refine le_antisymm ?_ (ballPackingPreMeasureAux_mono_set ε ϕ subset_closure)
  rw [ballPackingPreMeasureAux_def]
  refine iSup₂_le fun p hp ↦ ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let I : Finset ℕ := s.filter fun n ↦ (p n).isSome
  have hsum_eq : (∑ n ∈ s, Option.elim (p n) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ q.2)) =
      ∑ n ∈ I, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ (p n).isSome)]
    have hzero : (∑ n ∈ s.filter (fun n ↦ ¬ (p n).isSome),
        Option.elim (p n) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ q.2)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hnot : (p n).isSome = false := by simpa using (Finset.mem_filter.mp hn).2
        cases hpn : p n with
        | none => rfl
        | some q => simp [hpn] at hnot
    rw [hzero, add_zero]
  rw [hsum_eq]
  rcases I.eq_empty_or_nonempty with hI_empty | hIne
  · simp [hI_empty]
  have hr_pos : ∀ n ∈ I, ∃ q : X × ℝ, p n = some q ∧ q.1 ∈ closure S ∧ 0 < q.2 ∧ q.2 ≤ ε :=
    fun n hn ↦ by
      have hsome := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hn).2
      obtain ⟨q, hq⟩ := hsome
      exact ⟨q, hq, hp.1 n q.1 q.2 hq⟩
  choose q hq_eq hq_mem hq_pos hq_le using fun n : I ↦ hr_pos n.1 n.2
  have hAtt : I.attach.Nonempty := hIne.attach
  let rmin : ℝ := I.attach.inf' hAtt fun n ↦ (q n).2
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hAtt).mpr fun n _ ↦ hq_pos n
  let rad : I → ℝ → ℝ := fun n η ↦ (q n).2 - η
  have hpack_η : ∀ η : ℝ, 0 < η → η < rmin →
      (∑ n : I, ENNReal.ofReal (ϕ (rad n η))) ≤ ballPackingPreMeasureAux ε ϕ S :=
    fun η hη_pos hη_lt ↦ by
      have hy : ∀ n : I, ∃ y ∈ S, dist y (q n).1 < η := fun n ↦ by
        obtain ⟨y, hyS, hyd⟩ := Metric.mem_closure_iff.mp (hq_mem n) η hη_pos
        exact ⟨y, hyS, by rwa [dist_comm] at hyd⟩
      choose y hy_mem hy_dist using hy
      let e : I ≃ Fin I.card := Finset.equivFin I
      let p' : ℕ → Option (X × ℝ) := fun m ↦
        if hm : m < I.card then
          let n := e.symm ⟨m, hm⟩
          some (y n, rad n η)
        else none
      have hr_sub : ∀ n : I, rad n η > 0 ∧ rad n η ≤ ε := fun n ↦ by
        have hrn : rmin ≤ (q n).2 := Finset.inf'_le _ (Finset.mem_attach _ n)
        exact ⟨sub_pos.mpr (hη_lt.trans_le hrn), (sub_le_self _ hη_pos.le).trans (hq_le n)⟩
      have hball_sub : ∀ n : I, Metric.ball (y n) (rad n η) ⊆ Metric.ball (q n).1 (q n).2 :=
        fun n z hz ↦ by
          rw [Metric.mem_ball] at hz ⊢
          exact (dist_triangle z (y n) (q n).1).trans_lt (by linarith [hy_dist n])
      have hp' : PaperLib.Metric.IsOpenBallPacking ε S p' := by
        refine ⟨fun m a r hm ↦ ?_, fun i j hij ↦ ?_⟩
        · dsimp only [p'] at hm
          split_ifs at hm with him
          simp only [Option.some.injEq] at hm
          rcases Prod.ext_iff.mp hm with ⟨rfl, rfl⟩
          exact ⟨hy_mem _, hr_sub _⟩
        · by_cases hi : i < I.card <;> by_cases hj : j < I.card
          · simp only [p', hi, hj, ↓reduceDIte, Option.elim_some]
            have hne_idx : (e.symm ⟨i, hi⟩).1 ≠ (e.symm ⟨j, hj⟩).1 := by
              intro heq
              apply hij
              have heq' : e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ := Subtype.ext heq
              have := congrArg (fun k ↦ (e k).1) heq'
              simpa using this
            exact (hp.2 hne_idx).mono (by
              rw [hq_eq (e.symm ⟨i, hi⟩)]; exact hball_sub _) (by
              rw [hq_eq (e.symm ⟨j, hj⟩)]; exact hball_sub _)
          · simp only [p', hi, hj, ↓reduceDIte, Option.elim_none]
            exact disjoint_bot_right
          · simp only [p', hi, hj, ↓reduceDIte, Option.elim_none]
            exact disjoint_bot_left
          · simp only [p', hi, hj, ↓reduceDIte, Option.elim_none]
            exact disjoint_bot_left
      have hle' := le_ballPackingPreMeasureAux_of_isOpenBallPacking (ϕ := ϕ) hp'
      have hsum_p' :
          (∑' m, Option.elim (p' m) (0 : ℝ≥0∞) fun r ↦ ENNReal.ofReal (ϕ r.2)) =
            ∑ n : I, ENNReal.ofReal (ϕ (rad n η)) := by
        rw [tsum_eq_sum (s := Finset.range I.card)]
        · have hfin : (∑ m ∈ Finset.range I.card,
              Option.elim (p' m) (0 : ℝ≥0∞) fun r ↦ ENNReal.ofReal (ϕ r.2)) =
              ∑ k : Fin I.card, ENNReal.ofReal (ϕ (rad (e.symm k) η)) := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [p', k.isLt]
          rw [hfin]
          exact e.symm.sum_comp (fun n : I ↦ ENNReal.ofReal (ϕ (rad n η)))
        · intro m hm
          have hge : ¬ m < I.card := Finset.mem_range.not.mp hm
          simp [p', hge]
      exact hsum_p' ▸ hle'
  have htend : Filter.Tendsto (fun η : ℝ ↦ ∑ n : I, ENNReal.ofReal (ϕ (rad n η)))
      (𝓝[>] 0) (𝓝 (∑ n : I, ENNReal.ofReal (ϕ (q n).2))) := by
    have htend_pt : ∀ n : I, Filter.Tendsto (fun η : ℝ ↦ ENNReal.ofReal (ϕ (rad n η)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (ϕ (q n).2))) := fun n ↦ by
      have hcont : ContinuousAt ϕ (q n).2 := hϕ.continuousAt (isOpen_Ioi.mem_nhds (hq_pos n))
      have hsub_tend : Filter.Tendsto (rad n) (𝓝[>] 0) (𝓝 ((q n).2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [sub_zero] at hsub_tend
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont.tendsto.comp hsub_tend)
    suffices hfin : ∀ s' : Finset I,
        Filter.Tendsto (fun η : ℝ ↦ ∑ n ∈ s', ENNReal.ofReal (ϕ (rad n η)))
          (𝓝[>] 0) (𝓝 (∑ n ∈ s', ENNReal.ofReal (ϕ (q n).2))) from hfin Finset.univ
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (htend_pt a).add ih
  have hlim : (∑ n : I, ENNReal.ofReal (ϕ (q n).2)) ≤ ballPackingPreMeasureAux ε ϕ S := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hrmin_pos] with η hη
    exact hpack_η η hη.1 hη.2
  have hsum_I : (∑ n ∈ I, Option.elim (p n) (0 : ℝ≥0∞) fun r ↦ ENNReal.ofReal (ϕ r.2)) =
      ∑ n : I, ENNReal.ofReal (ϕ (q n).2) := by
    rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hq_eq n]; rfl
  exact hsum_I ▸ hlim

/-- Superadditivity of `ballPackingPreMeasureAux` across metrically separated intersections at
scales at most one third of the separation distance. -/
theorem ballPackingPreMeasureAux_inter_add_inter_le_of_areSeparated {A B : Set X}
    (hAB : Metric.AreSeparated A B) {ε : ℝ} (hε : (ENNReal.ofReal (3 * ε) : ℝ≥0∞) ≤ hAB.choose)
    (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingPreMeasureAux ε ϕ (S ∩ A) + ballPackingPreMeasureAux ε ϕ (S ∩ B) ≤
      ballPackingPreMeasureAux ε ϕ S := by
  classical
  have hsep : ∀ a ∈ A, ∀ b ∈ B, hAB.choose ≤ edist a b := hAB.choose_spec.2
  rw [ballPackingPreMeasureAux_def, ballPackingPreMeasureAux_def, ENNReal.iSup_add]
  refine iSup_le fun pA ↦ ?_
  by_cases hpA : PaperLib.Metric.IsOpenBallPacking ε (S ∩ A) pA
  · simp only [hpA, iSup_pos, ENNReal.add_iSup]
    refine iSup_le fun pB ↦ ?_
    by_cases hpB : PaperLib.Metric.IsOpenBallPacking ε (S ∩ B) pB
    · simp only [hpB, iSup_pos]
      let p : ℕ → Option (X × ℝ) := fun n ↦
        if Even n then pA (n / 2) else pB (n / 2)
      have hp : PaperLib.Metric.IsOpenBallPacking ε S p := by
        refine ⟨fun n x r hn ↦ ?_, fun i j hij ↦ ?_⟩
        · by_cases hi : Even n
          · simp only [p, hi, ↓reduceIte] at hn
            have h := hpA.1 (n / 2) x r hn
            exact ⟨h.1.1, h.2.1, h.2.2⟩
          · simp only [p, hi, ↓reduceIte] at hn
            have h := hpB.1 (n / 2) x r hn
            exact ⟨h.1.1, h.2.1, h.2.2⟩
        · have hcross : ∀ a ∈ S ∩ A, ∀ b ∈ S ∩ B, ∀ ra rb : ℝ,
              0 < ra → ra ≤ ε → 0 < rb → rb ≤ ε →
              Disjoint (Metric.ball a ra) (Metric.ball b rb) := fun a ha b hb ra rb _ _ _ _ ↦
            disjoint_left.mpr fun z hza hzb ↦ by
              rw [Metric.mem_ball] at hza hzb
              have hdist : dist a b < 2 * ε := by
                have htri := dist_triangle a z b
                rw [dist_comm a z] at htri
                linarith
              have hed_lt : edist a b < ENNReal.ofReal (3 * ε) := by
                rw [edist_dist]
                refine ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ?_
                linarith
              exact (hε.trans (hsep a ha.2 b hb.2)).not_gt hed_lt
          by_cases hi : Even i <;> by_cases hj : Even j <;> simp only [p, hi, hj, ↓reduceIte]
          · refine hpA.2 fun hdiv ↦ hij ?_
            rcases hi with ⟨ki, rfl⟩
            rcases hj with ⟨kj, rfl⟩
            omega
          · cases hiA : pA (i / 2) with
            | none => simp
            | some qa =>
              cases hjB : pB (j / 2) with
              | none => simp
              | some qb =>
                have ha := hpA.1 (i / 2) qa.1 qa.2 hiA
                have hb := hpB.1 (j / 2) qb.1 qb.2 hjB
                exact hcross qa.1 ha.1 qb.1 hb.1 qa.2 qb.2 ha.2.1 ha.2.2 hb.2.1 hb.2.2
          · cases hiB : pB (i / 2) with
            | none => simp
            | some qb =>
              cases hjA : pA (j / 2) with
              | none => simp
              | some qa =>
                have ha := hpA.1 (j / 2) qa.1 qa.2 hjA
                have hb := hpB.1 (i / 2) qb.1 qb.2 hiB
                exact (hcross qa.1 ha.1 qb.1 hb.1 qa.2 qb.2 ha.2.1 ha.2.2 hb.2.1 hb.2.2).symm
          · refine hpB.2 fun hdiv ↦ hij ?_
            obtain ⟨ki, rfl⟩ := Nat.not_even_iff_odd.mp hi
            obtain ⟨kj, rfl⟩ := Nat.not_even_iff_odd.mp hj
            omega
      have hsum :
          (∑' n, Option.elim (pA n) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ q.2)) +
            (∑' n, Option.elim (pB n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) =
            ∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := by
        let w : ℕ → ℝ≥0∞ := fun n ↦ Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)
        have hsplit := tsum_even_add_odd (f := w) CompleteLattice.summable CompleteLattice.summable
        have hev : (∑' k, w (2 * k)) =
            ∑' n, Option.elim (pA n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := by
          refine tsum_congr fun k ↦ ?_
          simp [w, p]
        have hodd : (∑' k, w (2 * k + 1)) =
            ∑' n, Option.elim (pB n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2) := by
          refine tsum_congr fun k ↦ ?_
          have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [w, p, hnot, hdiv]
        rw [← hev, ← hodd, hsplit]
      exact hsum.symm ▸ le_ballPackingPreMeasureAux_of_isOpenBallPacking hp
    · have hzero : (⨆ (_ : PaperLib.Metric.IsOpenBallPacking ε (S ∩ B) pB),
          ∑' n, Option.elim (pB n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) = 0 :=
        iSup_eq_bot.mpr fun h ↦ absurd h hpB
      rw [hzero, add_zero]
      exact (le_ballPackingPreMeasureAux_of_isOpenBallPacking hpA).trans
        (ballPackingPreMeasureAux_mono_set ε ϕ inter_subset_left)
  · have hzero : (⨆ (_ : PaperLib.Metric.IsOpenBallPacking ε (S ∩ A) pA),
        ∑' n, Option.elim (pA n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) = 0 :=
      iSup_eq_bot.mpr fun h ↦ absurd h hpA
    rw [hzero, zero_add]
    exact (ballPackingPreMeasureAux_mono_set ε ϕ inter_subset_left).trans_eq'
      (ballPackingPreMeasureAux_def ε ϕ (S ∩ B)).symm

/-- The open-ball packing pre-measure $\mathcal{P}_0^\phi(S) := \inf_{\varepsilon > 0}
\mathcal{P}_\varepsilon^\phi(S)$ on a pseudometric space $X$. -/
noncomputable def ballPackingPreMeasure (ϕ : ℝ → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), ballPackingPreMeasureAux ε ϕ S

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballPackingPreMeasure`. -/
theorem ballPackingPreMeasure_def (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingPreMeasure ϕ S = ⨅ (ε : ℝ) (_ : 0 < ε), ballPackingPreMeasureAux ε ϕ S := by rfl

@[simp]
theorem ballPackingPreMeasure_empty (ϕ : ℝ → ℝ) :
    ballPackingPreMeasure ϕ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [ballPackingPreMeasure_def]
  exact (iInf₂_le (1 : ℝ) zero_lt_one).trans_eq (ballPackingPreMeasureAux_empty 1 ϕ)

/-- Monotonicity of `ballPackingPreMeasure` with respect to set inclusion. -/
theorem ballPackingPreMeasure_mono (ϕ : ℝ → ℝ) {S T : Set X} (hST : S ⊆ T) :
    ballPackingPreMeasure ϕ S ≤ ballPackingPreMeasure ϕ T := by
  rw [ballPackingPreMeasure_def, ballPackingPreMeasure_def]
  exact iInf₂_mono fun ε _ ↦ ballPackingPreMeasureAux_mono_set ε ϕ hST

/-- Monotone-limit characterization: $\mathcal{P}_\varepsilon^\phi(S) \to \mathcal{P}_0^\phi(S)$
as $\varepsilon \to 0^+$. -/
theorem tendsto_ballPackingPreMeasureAux (ϕ : ℝ → ℝ) (S : Set X) :
    Filter.Tendsto (fun ε : ℝ ↦ ballPackingPreMeasureAux ε ϕ S) (𝓝[>] 0)
      (𝓝 (ballPackingPreMeasure ϕ S)) := by
  rw [ballPackingPreMeasure_def]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha.trans_le (iInf₂_le ε hε)
  · simp only [iInf_lt_iff, exists_prop] at hb
    obtain ⟨ε₀, hε₀, hlt⟩ := hb
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (ballPackingPreMeasureAux_mono_scale hε.2.le ϕ S).trans_lt hlt

/-- Finite subadditivity of `ballPackingPreMeasure`. -/
theorem ballPackingPreMeasure_union_le (ϕ : ℝ → ℝ) (A B : Set X) :
    ballPackingPreMeasure ϕ (A ∪ B) ≤
      ballPackingPreMeasure ϕ A + ballPackingPreMeasure ϕ B := by
  rw [ballPackingPreMeasure_def, ballPackingPreMeasure_def, ballPackingPreMeasure_def,
    ENNReal.iInf₂_add]
  refine le_iInf fun ε₁ ↦ le_iInf fun hε₁ ↦ ?_
  rw [ENNReal.add_iInf₂]
  refine le_iInf fun ε₂ ↦ le_iInf fun hε₂ ↦ ?_
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  calc ⨅ (ε' : ℝ) (_ : 0 < ε'), ballPackingPreMeasureAux ε' ϕ (A ∪ B)
      ≤ ballPackingPreMeasureAux ε ϕ (A ∪ B) := iInf₂_le ε hε
    _ ≤ ballPackingPreMeasureAux ε ϕ A + ballPackingPreMeasureAux ε ϕ B :=
        ballPackingPreMeasureAux_union_le ε ϕ A B
    _ ≤ ballPackingPreMeasureAux ε₁ ϕ A + ballPackingPreMeasureAux ε₂ ϕ B :=
        add_le_add (ballPackingPreMeasureAux_mono_scale (min_le_left _ _) ϕ A)
          (ballPackingPreMeasureAux_mono_scale (min_le_right _ _) ϕ B)

/-- Closure invariance of `ballPackingPreMeasure` when $\phi$ is continuous on $(0, \infty)$. -/
theorem ballPackingPreMeasure_closure {ϕ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0)) (S : Set X) :
    ballPackingPreMeasure ϕ (closure S) = ballPackingPreMeasure ϕ S := by
  rw [ballPackingPreMeasure_def, ballPackingPreMeasure_def]
  congr 1; funext ε
  congr 1; funext _
  exact ballPackingPreMeasureAux_closure ε hϕ S

/-- Superadditivity of `ballPackingPreMeasure` across metrically separated intersections. -/
theorem ballPackingPreMeasure_inter_add_inter_le_of_areSeparated {A B : Set X}
    (hAB : Metric.AreSeparated A B) (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingPreMeasure ϕ (S ∩ A) + ballPackingPreMeasure ϕ (S ∩ B) ≤
      ballPackingPreMeasure ϕ S := by
  have hr0 : 0 < hAB.choose := pos_iff_ne_zero.mpr hAB.choose_spec.1
  by_cases hr_top : hAB.choose = ⊤
  · have hbot : A = ∅ ∨ B = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨a, ha⟩ := hne.1
      obtain ⟨b, hb⟩ := hne.2
      exact edist_ne_top a b (top_le_iff.mp (hr_top ▸ hAB.choose_spec.2 a ha b hb))
    rcases hbot with rfl | rfl
    · simp only [inter_empty, ballPackingPreMeasure_empty, zero_add]
      exact ballPackingPreMeasure_mono ϕ inter_subset_left
    · simp only [inter_empty, ballPackingPreMeasure_empty, add_zero]
      exact ballPackingPreMeasure_mono ϕ inter_subset_left
  have hr_pos : 0 < hAB.choose.toReal := ENNReal.toReal_pos hr0.ne' hr_top
  have htend : Filter.Tendsto (fun ε : ℝ ↦
      ballPackingPreMeasureAux ε ϕ (S ∩ A) + ballPackingPreMeasureAux ε ϕ (S ∩ B)) (𝓝[>] 0)
      (𝓝 (ballPackingPreMeasure ϕ (S ∩ A) + ballPackingPreMeasure ϕ (S ∩ B))) :=
    (tendsto_ballPackingPreMeasureAux ϕ (S ∩ A)).add (tendsto_ballPackingPreMeasureAux ϕ (S ∩ B))
  refine le_of_tendsto_of_tendsto htend (tendsto_ballPackingPreMeasureAux ϕ S) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < hAB.choose.toReal / 3 by positivity)] with ε hε
  have hε_le : ENNReal.ofReal (3 * ε) ≤ hAB.choose := by
    rw [← ENNReal.ofReal_toReal hr_top]
    exact ENNReal.ofReal_le_ofReal (by linarith [hε.2])
  exact ballPackingPreMeasureAux_inter_add_inter_le_of_areSeparated hAB hε_le ϕ S

/-- Scaling a gauge by $c > 0$ scales `ballPackingPreMeasure` by $c$. -/
theorem ballPackingPreMeasure_const_mul (ϕ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (S : Set X) :
    ballPackingPreMeasure (fun r ↦ c * ϕ r) S = ENNReal.ofReal c * ballPackingPreMeasure ϕ S := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ballPackingPreMeasure_def, ballPackingPreMeasure_def, ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun ε ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun _ ↦ ?_
  rw [ballPackingPreMeasureAux_def, ballPackingPreMeasureAux_def, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  cases p n with
  | none => simp
  | some q => simp [ENNReal.ofReal_mul hc.le]

/-- Local asymptotic dominance $\phi(r) \le c\,\psi(r)$ as $r \to 0^+$ implies
$\mathcal{P}_0^\phi(S) \le c\,\mathcal{P}_0^\psi(S)$. -/
theorem ballPackingPreMeasure_le_smul_of_eventually_le {ϕ ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ c * ψ r) (S : Set X) :
    ballPackingPreMeasure ϕ S ≤ ENNReal.ofReal c * ballPackingPreMeasure ψ S := by
  obtain ⟨δ, hδ, hδ_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hle
  have haux : ∀ ε : ℝ, 0 < ε → ε < δ →
      ballPackingPreMeasureAux ε ϕ S ≤ ENNReal.ofReal c * ballPackingPreMeasureAux ε ψ S :=
    fun ε _ hεδ ↦ by
      rw [ballPackingPreMeasureAux_def]
      refine iSup₂_le fun p hp ↦ ?_
      have hle_sum : (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ϕ q.2)) ≤
          ENNReal.ofReal c * ∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (ψ q.2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun n ↦ ?_
        cases hpn : p n with
        | none => simp
        | some q =>
          have hq_pos : 0 < q.2 := (hp.1 n q.1 q.2 hpn).2.1
          have hq_lt : q.2 < δ := (hp.1 n q.1 q.2 hpn).2.2.trans_lt hεδ
          simp only [Option.elim_some, ← ENNReal.ofReal_mul hc.le]
          exact ENNReal.ofReal_le_ofReal (hδ_le ⟨hq_pos, hq_lt⟩)
      exact hle_sum.trans
        (mul_le_mul_right (le_ballPackingPreMeasureAux_of_isOpenBallPacking hp) _)
  have htend2 : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal c * ballPackingPreMeasureAux ε ψ S)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * ballPackingPreMeasure ψ S)) :=
    ENNReal.Tendsto.const_mul (tendsto_ballPackingPreMeasureAux ψ S) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto (tendsto_ballPackingPreMeasureAux ϕ S) htend2
    (Eventually.mono (Ioo_mem_nhdsGT hδ) fun ε hε ↦ haux ε hε.1 hε.2)

end BallPackingPreMeasure

/-! ### Packing Outer Measure and Borel Packing Measure -/

section BallPackingOuterMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- The radius-weighted open-ball packing outer measure $\mathcal{P}^\phi$ on a pseudometric
space $X$. -/
noncomputable def ballPackingOuterMeasure (ϕ : ℝ → ℝ) : OuterMeasure X :=
  OuterMeasure.ofFunction (ballPackingPreMeasure ϕ) (ballPackingPreMeasure_empty ϕ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballPackingOuterMeasure`. -/
theorem ballPackingOuterMeasure_def (ϕ : ℝ → ℝ) :
    (ballPackingOuterMeasure ϕ : OuterMeasure X) =
      OuterMeasure.ofFunction (ballPackingPreMeasure ϕ) (ballPackingPreMeasure_empty ϕ) := by rfl

/-- Evaluation of `ballPackingOuterMeasure` as the infimum over countable coverings. -/
@[grind =]
theorem ballPackingOuterMeasure_apply (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingOuterMeasure ϕ S =
      ⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n), ∑' n, ballPackingPreMeasure ϕ (t n) := by
  exact OuterMeasure.ofFunction_apply _ _ _

/-- The packing outer measure is bounded above by the packing pre-measure:
$\mathcal{P}^\phi(S) \le \mathcal{P}_0^\phi(S)$. -/
theorem ballPackingOuterMeasure_le_ballPackingPreMeasure (ϕ : ℝ → ℝ) (S : Set X) :
    ballPackingOuterMeasure ϕ S ≤ ballPackingPreMeasure ϕ S := by
  exact OuterMeasure.ofFunction_le S

/-- Universal property of `ballPackingOuterMeasure`. -/
theorem le_ballPackingOuterMeasure_iff {μ : OuterMeasure X} {ϕ : ℝ → ℝ} :
    μ ≤ ballPackingOuterMeasure ϕ ↔ ∀ S, μ S ≤ ballPackingPreMeasure ϕ S := by
  exact OuterMeasure.le_ofFunction

/-- `PaperLib.MeasureTheory.ballPackingOuterMeasure` is additive on metrically separated sets. -/
theorem ballPackingOuterMeasure_union_of_areSeparated (ϕ : ℝ → ℝ) {A B : Set X}
    (hAB : Metric.AreSeparated A B) :
    ballPackingOuterMeasure ϕ (A ∪ B) =
      ballPackingOuterMeasure ϕ A + ballPackingOuterMeasure ϕ B := by
  refine le_antisymm (measure_union_le A B) ?_
  rw [ballPackingOuterMeasure_apply ϕ (A ∪ B)]
  refine le_iInf₂ fun t ht ↦ ?_
  have htA : A ⊆ ⋃ n, t n ∩ A := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (ht (Or.inl hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  have htB : B ⊆ ⋃ n, t n ∩ B := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (ht (Or.inr hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  exact ((add_le_add (iInf₂_le (fun n ↦ t n ∩ A) htA)
    (iInf₂_le (fun n ↦ t n ∩ B) htB)).trans_eq tsum_add.symm).trans
    (tsum_le_tsum fun n ↦ ballPackingPreMeasure_inter_add_inter_le_of_areSeparated hAB ϕ (t n))

/-- On any metric space, `PaperLib.MeasureTheory.ballPackingOuterMeasure` is a metric outer
measure. -/
theorem ballPackingOuterMeasure_isMetric {Y : Type*} [MetricSpace Y] (ϕ : ℝ → ℝ) :
    (ballPackingOuterMeasure ϕ : OuterMeasure Y).IsMetric :=
  fun _ _ ↦ ballPackingOuterMeasure_union_of_areSeparated ϕ

/-- The Borel measure associated to `PaperLib.MeasureTheory.ballPackingOuterMeasure` on a
metric space. -/
noncomputable def ballPackingMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) : Measure Y :=
  (ballPackingOuterMeasure ϕ).toMeasure (ballPackingOuterMeasure_isMetric ϕ).le_caratheodory

/-- Definitional unfolding of `PaperLib.MeasureTheory.ballPackingMeasure`. -/
theorem ballPackingMeasure_def {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ϕ : ℝ → ℝ) :
    (ballPackingMeasure ϕ : Measure Y) =
      (ballPackingOuterMeasure ϕ).toMeasure
        (ballPackingOuterMeasure_isMetric ϕ).le_caratheodory := by
  rfl

/-- Borel regularity of `PaperLib.MeasureTheory.ballPackingOuterMeasure` for gauges continuous on
$(0, \infty)$: trimming to the Borel $\sigma$-algebra leaves `ballPackingOuterMeasure` unchanged. -/
@[simp]
theorem trim_ballPackingOuterMeasure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ϕ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0)) :
    (ballPackingOuterMeasure ϕ : OuterMeasure Y).trim = ballPackingOuterMeasure ϕ := by
  refine le_antisymm (fun S ↦ ?_) (OuterMeasure.le_trim _)
  rw [ballPackingOuterMeasure_apply]
  refine le_iInf₂ fun t ht ↦ ?_
  calc (ballPackingOuterMeasure ϕ).trim S
      ≤ (ballPackingOuterMeasure ϕ).trim (⋃ n, closure (t n)) :=
        ((ballPackingOuterMeasure ϕ).trim).mono (ht.trans (iUnion_mono fun _ ↦ subset_closure))
    _ = ballPackingOuterMeasure ϕ (⋃ n, closure (t n)) :=
        OuterMeasure.trim_eq _ (MeasurableSet.iUnion fun _ ↦ isClosed_closure.measurableSet)
    _ ≤ ∑' n, ballPackingOuterMeasure ϕ (closure (t n)) := measure_iUnion_le _
    _ ≤ ∑' n, ballPackingPreMeasure ϕ (closure (t n)) :=
        tsum_le_tsum fun n ↦ ballPackingOuterMeasure_le_ballPackingPreMeasure ϕ (closure (t n))
    _ = ∑' n, ballPackingPreMeasure ϕ (t n) :=
        tsum_congr fun n ↦ ballPackingPreMeasure_closure hϕ (t n)

/-- By Borel regularity, `PaperLib.MeasureTheory.ballPackingMeasure` agrees with
`PaperLib.MeasureTheory.ballPackingOuterMeasure` on all subsets $S \subseteq Y$ when $\phi$ is
continuous on $(0, \infty)$. -/
@[simp, grind =]
theorem ballPackingMeasure_apply {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ϕ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0)) (S : Set Y) :
    ballPackingMeasure ϕ S = ballPackingOuterMeasure ϕ S := by
  rw [ballPackingMeasure_def, ← Measure.coe_toOuterMeasure,
    toMeasure_toOuterMeasure, trim_ballPackingOuterMeasure hϕ]

/-- Scaling a gauge by a positive constant $c > 0$ scales `ballPackingOuterMeasure` by $c$. -/
theorem ballPackingOuterMeasure_const_mul (ϕ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (S : Set X) :
    ballPackingOuterMeasure (fun r ↦ c * ϕ r) S =
      ENNReal.ofReal c * ballPackingOuterMeasure ϕ S := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ballPackingOuterMeasure_apply, ballPackingOuterMeasure_apply,
    ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun _ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n ↦ ballPackingPreMeasure_const_mul ϕ hc (t n)

/-- Scaling a gauge continuous on $(0, \infty)$ by $c > 0$ scales `ballPackingMeasure` by $c$. -/
theorem ballPackingMeasure_const_mul {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ϕ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0)) {c : ℝ} (hc : 0 < c) :
    (ballPackingMeasure (fun r ↦ c * ϕ r) : Measure Y) =
      ENNReal.ofReal c • ballPackingMeasure ϕ := by
  ext S _
  have hcont : ContinuousOn (fun r ↦ c * ϕ r) (Set.Ioi 0) := continuousOn_const.mul hϕ
  rw [ballPackingMeasure_apply hcont, smul_apply, smul_eq_mul,
    ballPackingMeasure_apply hϕ, ballPackingOuterMeasure_const_mul ϕ hc]

/-- Local asymptotic dominance $\phi(r) \le c\,\psi(r)$ as $r \to 0^+$ implies
$\mathcal{P}^\phi(S) \le c\,\mathcal{P}^\psi(S)$. -/
theorem ballPackingOuterMeasure_le_smul_of_eventually_le {ϕ ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ c * ψ r) (S : Set X) :
    ballPackingOuterMeasure ϕ S ≤ ENNReal.ofReal c * ballPackingOuterMeasure ψ S := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [ballPackingOuterMeasure_apply, ballPackingOuterMeasure_apply,
    ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun ht ↦ ?_
  refine (iInf₂_le t ht).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n ↦ ballPackingPreMeasure_le_smul_of_eventually_le hc hle (t n)

/-- Local asymptotic dominance $\phi(r) \le c\,\psi(r)$ as $r \to 0^+$ implies
$\mathcal{P}^\phi \le c\,\mathcal{P}^\psi$ as Borel measures. -/
theorem ballPackingMeasure_le_smul_of_eventually_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ϕ ψ : ℝ → ℝ} (hϕ : ContinuousOn ϕ (Set.Ioi 0))
    (hψ : ContinuousOn ψ (Set.Ioi 0)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ c * ψ r) :
    (ballPackingMeasure ϕ : Measure Y) ≤ ENNReal.ofReal c • ballPackingMeasure ψ := by
  refine Measure.le_iff'.mpr fun S ↦ ?_
  rw [ballPackingMeasure_apply hϕ, smul_apply, smul_eq_mul, ballPackingMeasure_apply hψ]
  exact ballPackingOuterMeasure_le_smul_of_eventually_le hc hle S

/-- If $\phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\psi(r) > 0$ for small $r > 0$), then every
set of finite $\mathcal{P}^\psi$ outer measure has $\mathcal{P}^\phi$ outer measure zero. -/
theorem ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero {ϕ ψ : ℝ → ℝ}
    (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {S : Set X} (hS : ballPackingOuterMeasure ψ S < ⊤) :
    ballPackingOuterMeasure ϕ S = 0 := by
  by_contra hne
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.exists_nnreal_pos_mul_lt hS.ne hne
  have hle : ∀ᶠ r in 𝓝[>] 0, ϕ r ≤ (c : ℝ) * ψ r := by
    filter_upwards [htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hc_pos)), hψ] with r hr hψr
    exact ((div_lt_iff₀ hψr).mp hr).le
  have hbound := ballPackingOuterMeasure_le_smul_of_eventually_le (NNReal.coe_pos.mpr hc_pos) hle S
  rw [ENNReal.ofReal_coe_nnreal] at hbound
  exact hc_lt.not_ge hbound

/-- If $\phi(r)/\psi(r) \to 0$ as $r \to 0^+$ (with $\psi(r) > 0$ for small $r > 0$), then every
set of finite Borel $\mathcal{P}^\psi$-measure has $\mathcal{P}^\phi$-measure zero. -/
theorem ballPackingMeasure_eq_zero_of_tendsto_div_zero {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ϕ ψ : ℝ → ℝ}
    (hϕ : ContinuousOn ϕ (Set.Ioi 0)) (hψ_cont : ContinuousOn ψ (Set.Ioi 0))
    (hψ : ∀ᶠ r in 𝓝[>] 0, 0 < ψ r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ ϕ r / ψ r) (𝓝[>] 0) (𝓝 0))
    {S : Set Y} (hS : ballPackingMeasure ψ S < ⊤) :
    ballPackingMeasure ϕ S = 0 := by
  rw [ballPackingMeasure_apply hϕ]
  rw [ballPackingMeasure_apply hψ_cont] at hS
  exact ballPackingOuterMeasure_eq_zero_of_tendsto_div_zero hψ htend hS

end BallPackingOuterMeasure

/-! ### Comparison with Open-Ball Hausdorff Measure and Witnesses on `ℝ` -/

section ComparisonAndWitnesses

variable {X : Type*} [PseudoMetricSpace X]

private lemma ballHausdorffOuterMeasure_le_ballPackingPreMeasure_two_mul {ϕ : ℝ → ℝ}
    (hϕ_pos : ∀ r : ℝ, 0 < r → 0 < ϕ r) (E : Set X) :
    ballHausdorffOuterMeasure ϕ E ≤ ballPackingPreMeasure (fun r ↦ ϕ (2 * r)) E := by
  rw [ballHausdorffOuterMeasure_def, ballPackingPreMeasure_def]
  refine iSup₂_le fun ε hε ↦ le_iInf₂ fun δ₀ hδ₀ ↦ ?_
  by_cases htop : ballPackingPreMeasureAux δ₀ (fun r ↦ ϕ (2 * r)) E = ⊤
  · rw [htop]; exact le_top
  let r : ℝ := min (ε / 2) δ₀
  have hr_pos : 0 < r := lt_min (half_pos hε) hδ₀
  have h2r_pos : 0 < 2 * r := by positivity
  let sepSets : Set (Set X) := {F : Set X | F ⊆ E ∧ F.Pairwise fun x y ↦ 2 * r ≤ dist x y}
  obtain ⟨F, hF_mem, hF_max⟩ := zorn_subset sepSets fun c hc_sub hc_chain ↦ by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc_sub hs).1, ?_⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro x ⟨sx, hsx, hxs⟩ y ⟨sy, hsy, hys⟩ hne
    rcases hc_chain.total hsx hsy with hxy | hyx
    · exact (hc_sub hsy).2 (hxy hxs) hys hne
    · exact (hc_sub hsx).2 hxs (hyx hys) hne
  have hF_fin_bound : ∀ (F₀ : Finset X), (F₀ : Set X) ⊆ F →
      (F₀.card : ℝ≥0∞) * ENNReal.ofReal (ϕ (2 * r)) ≤
        ballPackingPreMeasureAux δ₀ (fun t ↦ ϕ (2 * t)) E := fun F₀ hF₀ ↦ by
    let e : Fin F₀.card ≃ F₀ := (Finset.equivFin F₀).symm
    let p : ℕ → Option (X × ℝ) := fun m ↦
      if hm : m < F₀.card then some ((e ⟨m, hm⟩).1, r) else none
    have hp : PaperLib.Metric.IsOpenBallPacking δ₀ E p := by
      refine ⟨fun m x ρ hm ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [p] at hm
        split_ifs at hm with him
        simp only [Option.some.injEq] at hm
        rcases Prod.ext_iff.mp hm with ⟨rfl, rfl⟩
        exact ⟨hF_mem.1 (hF₀ (e ⟨m, him⟩).2), hr_pos, min_le_right _ _⟩
      · by_cases hi : i < F₀.card <;> by_cases hj : j < F₀.card
        · simp only [p, hi, hj, ↓reduceDIte, Option.elim_some]
          refine disjoint_left.mpr fun z hzi hzj ↦ ?_
          rw [Metric.mem_ball] at hzi hzj
          have hne_pt : (e ⟨i, hi⟩).1 ≠ (e ⟨j, hj⟩).1 := by
            intro heq
            apply hij
            have heq' : (e ⟨i, hi⟩ : F₀) = e ⟨j, hj⟩ := Subtype.ext heq
            exact congrArg Fin.val (e.injective heq')
          have hdist := hF_mem.2 (hF₀ (e ⟨i, hi⟩).2) (hF₀ (e ⟨j, hj⟩).2) hne_pt
          have htri := dist_triangle (e ⟨i, hi⟩).1 z (e ⟨j, hj⟩).1
          rw [dist_comm (e ⟨i, hi⟩).1 z] at htri
          linarith
        · simp only [p, hi, hj, ↓reduceDIte, Option.elim_none]; exact disjoint_bot_right
        · simp only [p, hi, hj, ↓reduceDIte, Option.elim_none]; exact disjoint_bot_left
        · simp only [p, hi, hj, ↓reduceDIte, Option.elim_none]; exact disjoint_bot_left
    have hsum : (∑' m, Option.elim (p m) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ (2 * q.2))) =
        (F₀.card : ℝ≥0∞) * ENNReal.ofReal (ϕ (2 * r)) := by
      rw [tsum_eq_sum (s := Finset.range F₀.card)]
      · have hfin : (∑ m ∈ Finset.range F₀.card,
            Option.elim (p m) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ (2 * q.2))) =
            ∑ _ ∈ Finset.range F₀.card, ENNReal.ofReal (ϕ (2 * r)) :=
          Finset.sum_congr rfl fun m hm ↦ by simp [p, Finset.mem_range.mp hm]
        rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro m hm
        simp [p, Finset.mem_range.not.mp hm]
    exact hsum ▸ le_ballPackingPreMeasureAux_of_isOpenBallPacking (ϕ := fun t ↦ ϕ (2 * t)) hp
  have hF_fin : F.Finite := by
    by_contra hinf
    let w : ℝ≥0∞ := ENNReal.ofReal (ϕ (2 * r))
    have hw_pos : 0 < w := ENNReal.ofReal_pos.mpr (hϕ_pos (2 * r) h2r_pos)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hw_pos.ne' htop
    obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hle := hF_fin_bound F₀ hF₀_sub
    rw [hF₀_card] at hle
    exact hN.not_ge hle
  have hF_cov : E ⊆ ⋃ x ∈ hF_fin.toFinset, Metric.ball x (2 * r) := by
    intro y hyE
    by_cases hyF : y ∈ F
    · exact mem_iUnion₂.mpr ⟨y, hF_fin.mem_toFinset.mpr hyF, Metric.mem_ball_self h2r_pos⟩
    · by_contra hnot
      simp only [mem_iUnion, exists_prop, not_exists, not_and, Metric.mem_ball, not_lt] at hnot
      have hins_mem : insert y F ∈ sepSets := by
        refine ⟨Set.insert_subset hyE hF_mem.1, Set.pairwise_insert.mpr ⟨hF_mem.2, fun z hz _ ↦ ?_⟩⟩
        have hzy : 2 * r ≤ dist y z := hnot z (hF_fin.mem_toFinset.mpr hz)
        exact ⟨hzy, by rw [dist_comm]; exact hzy⟩
      have hsub := hF_max hins_mem (Set.subset_insert y F)
      exact hyF (hsub (Set.mem_insert y F))
  let Ff : Finset X := hF_fin.toFinset
  let e : Fin Ff.card ≃ Ff := (Finset.equivFin Ff).symm
  let cov : ℕ → Option (X × ℝ) := fun m ↦
    if hm : m < Ff.card then some ((e ⟨m, hm⟩).1, 2 * r) else none
  have hcov : PaperLib.Metric.IsOpenBallCover ε E cov := by
    rw [PaperLib.Metric.isOpenBallCover_iff]
    refine ⟨fun m x ρ hm ↦ ?_, fun y hyE ↦ ?_⟩
    · dsimp only [cov] at hm
      split_ifs at hm with him
      simp only [Option.some.injEq] at hm
      rcases Prod.ext_iff.mp hm with ⟨rfl, rfl⟩
      refine ⟨h2r_pos, ?_⟩
      have : r ≤ ε / 2 := min_le_left _ _
      linarith
    · obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hyE)
      let k : Fin Ff.card := e.symm ⟨x, hxF⟩
      refine mem_iUnion.mpr ⟨k.1, ?_⟩
      have hsub : (e ⟨k.1, k.isLt⟩).1 = x := by
        change (e k).1 = x
        simp [k]
      simpa only [cov, k.isLt, ↓reduceDIte, Option.elim_some, hsub] using hyx
  have hsum_cov :
      (∑' m, Option.elim (cov m) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ q.2)) =
        (Ff.card : ℝ≥0∞) * ENNReal.ofReal (ϕ (2 * r)) := by
    rw [tsum_eq_sum (s := Finset.range Ff.card)]
    · have hfin : (∑ m ∈ Finset.range Ff.card,
          Option.elim (cov m) (0 : ℝ≥0∞) fun q ↦ ENNReal.ofReal (ϕ q.2)) =
          ∑ _ ∈ Finset.range Ff.card, ENNReal.ofReal (ϕ (2 * r)) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [cov, Finset.mem_range.mp hm]
      rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro m hm
      simp [cov, Finset.mem_range.not.mp hm]
  rw [ballHausdorffPreMeasure_def]
  exact (iInf₂_le cov hcov).trans (hsum_cov ▸ hF_fin_bound Ff (by simp [Ff]))

/-- **Universal open-ball Hausdorff-to-packing bound**: on any pseudometric space $X$ and for any
gauge $\phi : \mathbb{R} \to \mathbb{R}$ strictly positive on $(0, \infty)$,
$\mathcal{H}^\phi(S) \le \mathcal{P}^{\phi(2\,\cdot)}(S)$. -/
theorem ballHausdorffOuterMeasure_le_ballPackingOuterMeasure_two_mul {ϕ : ℝ → ℝ}
    (hϕ_pos : ∀ r : ℝ, 0 < r → 0 < ϕ r) (S : Set X) :
    ballHausdorffOuterMeasure ϕ S ≤ ballPackingOuterMeasure (fun r ↦ ϕ (2 * r)) S := by
  rw [ballPackingOuterMeasure_apply]
  refine le_iInf₂ fun t ht ↦ ?_
  calc ballHausdorffOuterMeasure ϕ S
      ≤ ballHausdorffOuterMeasure ϕ (⋃ n, t n) := (ballHausdorffOuterMeasure ϕ).mono ht
    _ ≤ ∑' n, ballHausdorffOuterMeasure ϕ (t n) := measure_iUnion_le _
    _ ≤ ∑' n, ballPackingPreMeasure (fun r ↦ ϕ (2 * r)) (t n) :=
        tsum_le_tsum fun n ↦ ballHausdorffOuterMeasure_le_ballPackingPreMeasure_two_mul hϕ_pos (t n)

/-- Positive witness on `ℝ`: $\mathcal{P}_{\mathrm{ball}}^{\mathrm{id}}([0, 1]) > 0$. -/
theorem ballPackingMeasure_id_Icc_pos :
    0 < ballPackingMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) := by
  rw [ballPackingMeasure_apply (isHausdorffFunction_id.continuousOn.mono Set.Ioi_subset_Ici_self)]
  have hle : ballHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) ≤
      2 * ballPackingOuterMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) := by
    rw [ballHausdorffMeasure_apply]
    have hcomp := ballHausdorffOuterMeasure_le_ballPackingOuterMeasure_two_mul
      (fun r hr ↦ by simpa using hr) (Set.Icc (0 : ℝ) 1)
    have hmul := ballPackingOuterMeasure_const_mul (id : ℝ → ℝ) zero_lt_two (Set.Icc (0 : ℝ) 1)
    have hfun : (fun r : ℝ ↦ (id : ℝ → ℝ) (2 * r)) = fun r : ℝ ↦ 2 * (id : ℝ → ℝ) r := rfl
    change ballHausdorffOuterMeasure id (Set.Icc 0 1) ≤
        ballPackingOuterMeasure (fun r ↦ id (2 * r)) (Set.Icc 0 1) at hcomp
    rw [hfun, hmul, ENNReal.ofReal_ofNat] at hcomp
    exact hcomp
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at hle
  exact (ballHausdorffMeasure_id_Icc_pos.trans_le hle).false

/-- Finite witness on `ℝ`: $\mathcal{P}_{\mathrm{ball}}^{\mathrm{id}}([0, 1]) < \infty$. -/
theorem ballPackingMeasure_id_Icc_lt_top :
    ballPackingMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) < ⊤ := by
  rw [ballPackingMeasure_apply (isHausdorffFunction_id.continuousOn.mono Set.Ioi_subset_Ici_self)]
  have hpre : ballPackingPreMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) ≤ 1 := by
    refine le_of_tendsto (tendsto_ballPackingPreMeasureAux id (Set.Icc (0 : ℝ) 1)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    rw [ballPackingPreMeasureAux_def]
    refine iSup₂_le fun p hp ↦ ?_
    have hsub : (⋃ n, Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2) ⊆
        Set.Icc (-ε) (1 + ε) := by
      refine iUnion_subset fun n y hy ↦ ?_
      cases hpn : p n with
      | none => simp [hpn] at hy
      | some q =>
        simp only [hpn, Option.elim_some, Metric.mem_ball, Real.dist_eq] at hy
        have hq := hp.1 n q.1 q.2 hpn
        have hq_dist := abs_lt.mp hy
        exact ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.2]⟩
    have hmeas : ∀ n, MeasurableSet (Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2) :=
      fun n ↦ by
        cases p n with
        | none => exact MeasurableSet.empty
        | some q => exact Metric.isOpen_ball.measurableSet
    have hvol_union : (∑' n, volume (Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2)) =
        volume (⋃ n, Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2) :=
      (measure_iUnion hp.2 hmeas).symm
    have hvol_le : volume (⋃ n, Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2) ≤
        ENNReal.ofReal (1 + 2 * ε) := by
      refine (measure_mono hsub).trans_eq ?_
      rw [Real.volume_Icc]
      congr 1
      ring
    have h2 : (2 : ℝ≥0∞) * (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (id q.2)) ≤
        ENNReal.ofReal (1 + 2 * ε) := by
      rw [← ENNReal.tsum_mul_left]
      have hterm : (∑' n, (2 : ℝ≥0∞) * Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (id q.2)) =
          ∑' n, volume (Option.elim (p n) (∅ : Set ℝ) fun q ↦ Metric.ball q.1 q.2) := by
        refine tsum_congr fun n ↦ ?_
        cases p n with
        | none => simp
        | some q =>
          simp only [Option.elim_some, Real.volume_ball, id_eq]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      exact hterm ▸ hvol_union ▸ hvol_le
    have hε_le : ENNReal.ofReal (1 + 2 * ε) ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith [hε.2])
    have h2' : (2 : ℝ≥0∞) * (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (id q.2)) ≤ 2 :=
      h2.trans hε_le
    calc (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (id q.2))
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) *
            (∑' n, Option.elim (p n) 0 fun q ↦ ENNReal.ofReal (id q.2))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 2 := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  exact ((ballPackingOuterMeasure_le_ballPackingPreMeasure id _).trans hpre).trans_lt
    ENNReal.one_lt_top

end ComparisonAndWitnesses

end PaperLib.MeasureTheory
