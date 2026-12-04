module

public import PaperLib.Analysis.QuantitativeRectifiability.UniformRectifiability

import PaperLib.Analysis.QuantitativeRectifiability.AzzamProof
import PaperLib.Analysis.QuantitativeRectifiability.AzzamSchulProof
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Azzam–Schul $(\mathrm{BP})^2\mathrm{LG}$ and David–Semmes Big-Pieces Theorems

This module establishes (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples for the codimension-one Azzam–Schul and David–Semmes Big-Pieces theorems, proves
both the Azzam–Schul quantitative $\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$ theorem and
the David–Semmes quantitative Big-Pieces stability theorem under standard Lean axioms, and derives
their unconditional equivalences and qualitative rectifiability consequences across all dimensions
$n \in \mathbb{N}$:

1. **Base-case witnesses and hypothesis-sharpness counterexamples**: horizontal hyperplane slices
   and arbitrary rotated $M$-Lipschitz graphs satisfy $\mathrm{UR}$, $\mathrm{BP}(\mathrm{UR})$,
   and $(\mathrm{BP})^2\mathrm{LG}$ across all $n \in \mathbb{N}$;
   `MeasureTheory.parallelHyperplanePair` $n$ separates $(\mathrm{BP})^2\mathrm{LG}$ from single
   rotated Lipschitz graphs (`HasIteratedBPLG n 0`); `MeasureTheory.harmonicPointStack` $n$
   ($n \ge 1$) shows that compactness, positive diameter, and qualitative countable
   $n$-rectifiability do not imply $n$-ADR, $n$-UR, $(\mathrm{BP})^2\mathrm{LG}$, or
   $\mathrm{BP}(\mathrm{UR})$; and `Set.univ` in $\mathbb{R}^{n+1}$ shows that uniform $n$-UR
   pieces on all balls do not imply $n$-ADR or $n$-UR when Ahlfors–David regularity is dropped.
2. **Main theorems**: the Azzam–Schul quantitative $\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$
   theorem (`MeasureTheory.azzamSchul_ur_to_bp2lg`) and the David–Semmes quantitative Big-Pieces
   stability theorem (`MeasureTheory.davidSemmes_bigPieces_ur`) for all positive codimension-one
   dimensions $n \ge 1$.
3. **Unconditional consequences**: all-$(n, k)$ quantitative upgrades between $\mathrm{UR}$ and
   $(\mathrm{BP})^k\mathrm{LG}$; unconditional equivalences $\mathrm{UR} \iff
   \mathrm{BP}(\mathrm{UR}) \iff (\mathrm{BP})^k\mathrm{LG} \iff (\mathrm{BP})^2\mathrm{LG}$ for
   all $k \ge 2$; Hausdorff Borel bi-Lipschitz covers; and qualitative countable $n$-rectifiability
   for $(\mathrm{BP})^k\mathrm{LG}$ and $\mathrm{BP}(\mathrm{UR})$ sets.

## Main declarations

* `MeasureTheory.isUniformlyRectifiableSet_and_hasIteratedBPLG_two_hyperplaneSlice`,
  `MeasureTheory.exists_hasIteratedBPLGWith_two_of_isRotatedLipschitzGraph`,
  `MeasureTheory.parallelHyperplanePair_ur_bp2lg_not_graph`,
  `MeasureTheory.harmonicPointStack_countablyRectifiable_not_ur_not_bp2lg`,
  `MeasureTheory.univ_hasUniformURPieces_and_not_isUniformlyRectifiableSet`: witnesses and
  hypothesis-sharpness counterexamples.
* `MeasureTheory.azzamSchul_ur_to_bp2lg`: Azzam–Schul quantitative
  $\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$ theorem.
* `MeasureTheory.davidSemmes_bigPieces_ur`: David–Semmes quantitative Big-Pieces stability theorem.
* `MeasureTheory.exists_isUniformlyRectifiableSetWith_of_hasIteratedBPLG`,
  `MeasureTheory.HasIteratedBPLG.toIsUniformlyRectifiableSet`,
  `MeasureTheory.HasBigPiecesOfUR.isUniformlyRectifiableSet`,
  `MeasureTheory.isUniformlyRectifiableSet_iff_hasBigPiecesOfUR`,
  `MeasureTheory.HasIteratedBPLG.countablyRectifiable`,
  `MeasureTheory.HasBigPiecesOfUR.countablyRectifiable`,
  `MeasureTheory.IsUniformlyRectifiableSet.exists_bilipschitz_cover_hausdorffMeasure`:
  unconditional David–Semmes consequences.
* `MeasureTheory.exists_hasIteratedBPLGWith_of_ur`,
  `MeasureTheory.IsUniformlyRectifiableSet.hasIteratedBPLG_of_two_le`,
  `MeasureTheory.IsUniformlyRectifiableSet.hasBP2LG`,
  `MeasureTheory.isUniformlyRectifiableSet_iff_hasIteratedBPLG_of_two_le`,
  `MeasureTheory.isUniformlyRectifiableSet_iff_hasBP2LG`,
  `MeasureTheory.hasIteratedBPLG_iff_hasBP2LG`: unconditional Azzam–Schul consequences.
-/

public section

open Set Metric MeasureTheory Measure
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

/-- **Base case (under standard Lean axioms) (horizontal hyperplanes).** For every $n \in
  \mathbb{N}$
and height
$t \in \mathbb{R}$, the horizontal hyperplane $\{(u, t) : u \in \mathbb{R}^n\} \subseteq
\mathbb{R}^{n+1}$ is uniformly $n$-rectifiable, has Big Pieces of UR sets, and satisfies
$(\mathrm{BP})^2\mathrm{LG}$. -/
theorem isUniformlyRectifiableSet_and_hasIteratedBPLG_two_hyperplaneSlice (n : ℕ) (t : ℝ) :
    IsUniformlyRectifiableSet n (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) ∧
      HasBigPiecesOfUR n (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) ∧
      HasIteratedBPLG n 2 (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) := by
  have hBPLG : HasBPLG n (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords t) := by
    rw [EuclideanSpace.range_snocCoords_const]
    exact ⟨_, _, _, (isRotatedLipschitzGraphWith_hyperplaneSlice n t 0).hasBPLGWith⟩
  exact ⟨hBPLG.isUniformlyRectifiableSet, hBPLG.isUniformlyRectifiableSet.hasBigPiecesOfUR,
    (hasIteratedBPLG_one_iff.mpr hBPLG).succ_of_pos le_rfl⟩

/-- **Base case (under standard Lean axioms) (rotated Lipschitz graphs).** For every $n \in
\mathbb{N}$ and
$M \in [0, \infty)$, every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$ is
uniformly $n$-rectifiable, has Big Pieces of UR sets, and satisfies $(\mathrm{BP})^2\mathrm{LG}$. -/
theorem exists_hasIteratedBPLGWith_two_of_isRotatedLipschitzGraph {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    IsUniformlyRectifiableSet n Γ ∧ HasBigPiecesOfUR n Γ ∧ HasIteratedBPLG n 2 Γ := by
  have hBPLG : HasBPLG n Γ := ⟨_, _, _, hΓ.hasBPLGWith⟩
  exact ⟨hBPLG.isUniformlyRectifiableSet, hBPLG.isUniformlyRectifiableSet.hasBigPiecesOfUR,
    (hasIteratedBPLG_one_iff.mpr hBPLG).succ_of_pos le_rfl⟩

/-- **Base-case (under standard Lean axioms) and depth-sharpness witness.** For every $n \in
\mathbb{N}$,
`MeasureTheory.parallelHyperplanePair` $n$ is uniformly $n$-rectifiable, satisfies
$\mathrm{BP}(\mathrm{UR})$ and $(\mathrm{BP})^2\mathrm{LG}$, yet is not a single rotated Lipschitz
graph and fails depth-$0$ iterated BPLG. -/
theorem parallelHyperplanePair_ur_bp2lg_not_graph (n : ℕ) :
    IsUniformlyRectifiableSet n (parallelHyperplanePair n) ∧
      HasBigPiecesOfUR n (parallelHyperplanePair n) ∧
      HasIteratedBPLG n 2 (parallelHyperplanePair n) ∧
      ¬ IsRotatedLipschitzGraph (parallelHyperplanePair n) ∧
      ¬ HasIteratedBPLG n 0 (parallelHyperplanePair n) :=
  ⟨isUniformlyRectifiableSet_parallelHyperplanePair n,
    hasBigPiecesOfUR_parallelHyperplanePair n,
    (hasIteratedBPLG_one_iff.mpr (hasBPLG_parallelHyperplanePair n)).succ_of_pos le_rfl,
    not_isRotatedLipschitzGraph_parallelHyperplanePair n,
    fun ⟨_, _, M, h0⟩ ↦
      not_isRotatedLipschitzGraph_parallelHyperplanePair n
        ⟨M, (hasIteratedBPLGWith_zero_iff.mp h0).2.2.2⟩⟩

/-- **Hypothesis-sharpness counterexample for `MeasureTheory.azzamSchul_ur_to_bp2lg`.** For every
$n \ge 1$, the harmonic point stack `MeasureTheory.harmonicPointStack` $n$ in $\mathbb{R}^{n+1}$ is
compact, closed, nonempty, has extended diameter $1$, and is countably $n$-rectifiable
(`TauCeti.CountablyRectifiable`), yet fails $n$-ADR, uniform $n$-rectifiability,
$(\mathrm{BP})^2\mathrm{LG}$, and $\mathrm{BP}(\mathrm{UR})$. -/
theorem harmonicPointStack_countablyRectifiable_not_ur_not_bp2lg {n : ℕ} (hn : 1 ≤ n) :
    IsCompact (harmonicPointStack n) ∧
      IsClosed (harmonicPointStack n) ∧
      (harmonicPointStack n).Nonempty ∧
      Metric.ediam (harmonicPointStack n) = 1 ∧
      TauCeti.CountablyRectifiable n (harmonicPointStack n) ∧
      ¬ IsADRegularSet n (harmonicPointStack n) ∧
      ¬ IsUniformlyRectifiableSet n (harmonicPointStack n) ∧
      ¬ HasIteratedBPLG n 2 (harmonicPointStack n) ∧
      ¬ HasBigPiecesOfUR n (harmonicPointStack n) := by
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (n + 1)))
    (Nat.cast_pos.mpr hn)
  have hnull : μH[n] (harmonicPointStack n) = 0 :=
    (countable_harmonicPointStack n).measure_zero _
  exact ⟨isCompact_harmonicPointStack n,
    isClosed_harmonicPointStack n,
    nonempty_harmonicPointStack n,
    ediam_harmonicPointStack n,
    TauCeti.CountablyRectifiable.of_null (Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr hnull),
    not_isADRegularSet_harmonicPointStack n n,
    not_isUniformlyRectifiableSet_harmonicPointStack n n,
    PaperLib.MeasureTheory.not_hasIteratedBPLG_harmonicPointStack n 2,
    not_hasBigPiecesOfUR_harmonicPointStack n⟩

private lemma not_isADRegularSet_univ_succ (n : ℕ) :
    ¬ IsADRegularSet n (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rintro ⟨C, hC⟩
  have hediam : Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
    let p : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (R : ℝ)
    have hd : dist p 0 = (R : ℝ) := by
      rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg R.coe_nonneg]
    calc (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ = edist p 0 := by rw [edist_dist, hd]
      _ ≤ Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
          Metric.edist_le_ediam_of_mem (mem_univ p) (mem_univ 0)
  have hup : μH[n] ((Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball 0 1) ≤
      ENNReal.ofReal (C * (1 : ℝ) ^ n) :=
    hC.upper_bound (mem_univ 0) zero_lt_one (by simp [hediam])
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {x | x (Fin.last n) = t k} ∩
      Metric.ball ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (t k)) (1 / 2)
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    (EuclideanSpace.isClosed_hyperplaneSlice n (t k)).measurableSet.inter measurableSet_ball
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    disjoint_left.mpr fun x hxi hxj ↦ hij (by
      have ht : t i = t j := hxi.1.symm.trans hxj.1
      have heq : (i : ℝ) + 2 = (j : ℝ) + 2 := by
        simpa [t, one_div, inv_inj] using ht
      exact Nat.cast_injective (R := ℝ) (add_right_cancel heq))
  have hS_sub : ⋃ k : ℕ, S k ⊆
      (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball 0 1 := by
    refine iUnion_subset fun k x hx ↦ ⟨mem_univ x, mem_ball.mpr ?_⟩
    have hx_eq : x = x.initCoords.snocCoords (t k) := by
      rw [← hx.1]; exact (EuclideanSpace.snocCoords_initCoords_last x).symm
    have hinit : ‖x.initCoords‖ < 1 / 2 := by
      have hball : dist (x.initCoords.snocCoords (t k))
          ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (t k)) < 1 / 2 := by
        simpa [← hx_eq] using mem_ball.mp hx.2
      rwa [(EuclideanSpace.isometry_snocCoords_const n (t k)).dist_eq, dist_zero_right] at hball
    have htk_pos : 0 < t k := by dsimp [t]; positivity
    have htk_le : t k ≤ 1 / 2 := by
      dsimp [t]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hsq : ‖x‖ ^ 2 < 1 ^ 2 := by
      rw [hx_eq, EuclideanSpace.norm_sq_snocCoords]
      have h1 : ‖x.initCoords‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg x.initCoords]) hinit
      have h2 : (t k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) htk_le
      nlinarith
    rw [dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  have hS_img (k : ℕ) :
      S k = (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (t k)) '' Metric.ball 0 (1 / 2) := by
    ext x
    refine ⟨fun hx ↦ ⟨x.initCoords, mem_ball.mpr ?_, ?_⟩, ?_⟩
    · have hx_eq : x = x.initCoords.snocCoords (t k) := by
        rw [← hx.1]; exact (EuclideanSpace.snocCoords_initCoords_last x).symm
      have hball : dist (x.initCoords.snocCoords (t k))
          ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (t k)) < 1 / 2 := by
        simpa [← hx_eq] using mem_ball.mp hx.2
      rwa [(EuclideanSpace.isometry_snocCoords_const n (t k)).dist_eq] at hball
    · rw [← hx.1]; exact EuclideanSpace.snocCoords_initCoords_last x
    · rintro ⟨u, hu, rfl⟩
      refine ⟨EuclideanSpace.snocCoords_last u (t k), mem_ball.mpr ?_⟩
      rw [(EuclideanSpace.isometry_snocCoords_const n (t k)).dist_eq]
      exact mem_ball.mp hu
  set c : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hc_ne_zero : c ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (hausdorffMeasure_unitBall_pos n).ne'
  have hS_meas_eq (k : ℕ) : μH[n] (S k) = c := by
    rw [hS_img k,
      (EuclideanSpace.isometry_snocCoords_const n (t k)).hausdorffMeasure_image
        (Or.inl (Nat.cast_nonneg n)),
      hausdorffMeasure_ball_euclidean n 0 (by norm_num)]
  have htop_le : ⊤ ≤ ENNReal.ofReal (C * (1 : ℝ) ^ n) := by
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne_zero).symm
      _ = ∑' k : ℕ, μH[n] (S k) := by simp [hS_meas_eq]
      _ = μH[n] (⋃ k : ℕ, S k) := (measure_iUnion hS_disj hS_meas).symm
      _ ≤ μH[n] ((Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball 0 1) :=
          measure_mono hS_sub
      _ ≤ ENNReal.ofReal (C * (1 : ℝ) ^ n) := hup
  exact not_top_lt (htop_le.trans_lt ENNReal.ofReal_lt_top)

/-- **Hypothesis-sharpness counterexample for `MeasureTheory.davidSemmes_bigPieces_ur`.** For every
$n \in \mathbb{N}$, the full ambient space `Set.univ` in $\mathbb{R}^{n+1}$ meets uniform $n$-UR
hyperplane slices with uniform positive measure fraction on every ball, yet fails $n$-ADR and
uniform $n$-rectifiability, proving that the Ahlfors–David regularity hypothesis cannot be omitted
from `MeasureTheory.HasBigPiecesOfURWith`. -/
theorem univ_hasUniformURPieces_and_not_isUniformlyRectifiableSet (n : ℕ) :
    ∃ (δ C_Ω θ_Ω : ℝ) (M_Ω : ℝ≥0), 0 < δ ∧ 0 < C_Ω ∧ 0 < θ_Ω ∧ 0 < (M_Ω : ℝ) ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ∀ r : ℝ, 0 < r →
          ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
          ∃ Ω : Set (EuclideanSpace ℝ (Fin (n + 1))),
            IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω ∧
            ENNReal.ofReal (δ * r ^ n) ≤
              μH[n] ((Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x r ∩ Ω)) ∧
      ¬ IsADRegularSet n (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      ¬ IsUniformlyRectifiableSet n (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
    (hausdorffMeasure_unitBall_lt_top n).ne
  have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
  let C_Ω : ℝ := lipschitzGraphADRConst n 1
  let θ_Ω : ℝ := (lipschitzGraphADRConst n 1)⁻¹
  let M_Ω : ℝ≥0 := 2 * Real.toNNReal (Real.sqrt (1 + ((max (1 : ℝ≥0) 1 : ℝ≥0) : ℝ) ^ 2))
  have hΩ_sample : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω
      {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = 0} :=
    (isRotatedLipschitzGraphWith_hyperplaneSlice n 0 1).hasBPLGWith.isUniformlyRectifiableSetWith
  refine ⟨ω, C_Ω, θ_Ω, M_Ω, hω_pos, lipschitzGraphADRConst_pos n 1,
    inv_pos.mpr (lipschitzGraphADRConst_pos n 1), hΩ_sample.lip_pos, ?_,
    not_isADRegularSet_univ_succ n,
    fun h ↦ not_isADRegularSet_univ_succ n h.isADRegularSet⟩
  intro x _ r hr _
  let c : ℝ := x (Fin.last n)
  let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | y (Fin.last n) = c}
  have hΩ : IsUniformlyRectifiableSetWith n C_Ω θ_Ω M_Ω Ω :=
    (isRotatedLipschitzGraphWith_hyperplaneSlice n c 1).hasBPLGWith.isUniformlyRectifiableSetWith
  refine ⟨Ω, hΩ, ?_⟩
  have hiso : Isometry (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) :=
    EuclideanSpace.isometry_snocCoords_const n c
  have himg_sub : (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) ''
      Metric.ball x.initCoords r ⊆
      (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x r ∩ Ω := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨mem_univ _, mem_ball.mpr ?_⟩, EuclideanSpace.snocCoords_last u c⟩
    have hx_eq : x = x.initCoords.snocCoords c :=
      (EuclideanSpace.snocCoords_initCoords_last x).symm
    rw [hx_eq, hiso.dist_eq]
    exact mem_ball.mp hu
  refine le_trans ?_ (measure_mono himg_sub)
  rw [hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
    hausdorffMeasure_ball_euclidean n x.initCoords hr, hunit,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_comm]

end StandardAxiomsWitnesses

/-! ### Section 2: Main Azzam–Schul and David–Semmes Theorems -/

section MainTheorems

/-- **Azzam–Schul quantitative $\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$ theorem (2012).**
For every positive codimension-one dimension $n \ge 1$ and quantitative parameters $C, \theta > 0$
and $M \in (0, \infty)$, there exist $\varepsilon' > 0$ and $M' \in (0, \infty)$ depending only on
$(n, C, \theta, M)$ such that every $(n, C, \theta, M)$-uniformly rectifiable set
$E \subseteq \mathbb{R}^{n+1}$ satisfies $(\mathrm{BP})^2\mathrm{LG}(C, \varepsilon', M')$.

Reference: J. Azzam and R. Schul, *Hard Sard: quantitative implicit function and extension theorems
for Lipschitz maps*, Geom. Funct. Anal. 22 (2012), 1062–1123. -/
theorem azzamSchul_ur_to_bp2lg {n : ℕ} (hn : 1 ≤ n) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsUniformlyRectifiableSetWith n C θ M E → HasIteratedBPLGWith n 2 C ε' M' E :=
  azzamSchul_ur_to_bp2lg_proof hn hC hθ hM

/-- **David–Semmes quantitative Big-Pieces stability theorem (1993).** For every positive
codimension-one dimension $n \ge 1$ and quantitative parameters $C, \delta, C_\Omega, \theta_\Omega
> 0$ and $M_\Omega \in (0, \infty)$, there exist $\theta' > 0$ and $M' \in (0, \infty)$ depending
only on $(n, C, \delta, C_\Omega, \theta_\Omega, M_\Omega)$ such that every set
$E \subseteq \mathbb{R}^{n+1}$ having $\delta$-Big Pieces of
$(n, C_\Omega, \theta_\Omega, M_\Omega)$-UR sets with ADR constant $C$ is
$(n, C, \theta', M')$-uniformly rectifiable.

Reference: G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical
Surveys and Monographs, vol. 38, American Mathematical Society, Providence, RI, 1993. -/
theorem davidSemmes_bigPieces_ur {n : ℕ} (hn : 1 ≤ n) {C δ C_Ω θ_Ω : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (hC_Ω : 0 < C_Ω) (hθ_Ω : 0 < θ_Ω) {M_Ω : ℝ≥0} (hM_Ω : 0 < (M_Ω : ℝ)) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E → IsUniformlyRectifiableSetWith n C θ' M' E :=
  davidSemmes_bigPieces_ur_proof hn hC hδ hC_Ω hθ_Ω hM_Ω

end MainTheorems

/-! ### Section 3: Unconditional Corollaries -/

section Corollaries

/-- Unconditional all-dimension quantitative upgrade
$\mathrm{UR} \implies (\mathrm{BP})^k\mathrm{LG}$ for every $n \in \mathbb{N}$ and depth
$k \ge 2$. -/
theorem exists_hasIteratedBPLGWith_of_ur (n : ℕ) {k : ℕ} (hk : 2 ≤ k) {C θ : ℝ} (hC : 0 < C)
    (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsUniformlyRectifiableSetWith n C θ M E → HasIteratedBPLGWith n k C ε' M' E := by
  have h2 : ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsUniformlyRectifiableSetWith n C θ M E → HasIteratedBPLGWith n 2 C ε' M' E := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact PaperLib.MeasureTheory.azzamSchulBP2LG_zero hC hθ hM
    · exact azzamSchul_ur_to_bp2lg hn hC hθ hM
  obtain ⟨ε', M', hε', hM', hall⟩ := h2
  refine ⟨min ε' C⁻¹, max (Real.toNNReal C) M', lt_min hε' (inv_pos.mpr hC),
    hM'.trans_le (NNReal.coe_le_coe.mpr (le_max_right _ _)), fun _ hE ↦
      PaperLib.MeasureTheory.hasIteratedBPLGWith_of_two hk hC (hall hE)⟩

/-- Unconditional qualitative upgrade $\mathrm{UR} \implies (\mathrm{BP})^k\mathrm{LG}$ for every
$n \in \mathbb{N}$ and depth $k \ge 2$. -/
theorem IsUniformlyRectifiableSet.hasIteratedBPLG_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsUniformlyRectifiableSet n E) :
    HasIteratedBPLG n k E := by
  obtain ⟨C, θ, M, hUR⟩ := isUniformlyRectifiableSet_iff.mp hE
  obtain ⟨ε', M', -, -, hall⟩ := exists_hasIteratedBPLGWith_of_ur n hk
    hUR.isADRegularSetWith.pos_constant hUR.theta_pos hUR.lip_pos
  exact hasIteratedBPLG_iff.mpr ⟨C, ε', M', hall hUR⟩

/-- Every uniformly $n$-rectifiable subset $E \subseteq \mathbb{R}^{n+1}$ ($n \in \mathbb{N}$)
satisfies $(\mathrm{BP})^2\mathrm{LG}$. -/
theorem IsUniformlyRectifiableSet.hasBP2LG {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsUniformlyRectifiableSet n E) : HasIteratedBPLG n 2 E :=
  hE.hasIteratedBPLG_of_two_le le_rfl

/-- Unconditional all-$(n, k)$ quantitative upgrade
$(\mathrm{BP})^k\mathrm{LG} \implies \mathrm{UR}$ across all $n, k \in \mathbb{N}$. -/
theorem exists_isUniformlyRectifiableSetWith_of_hasIteratedBPLG (n k : ℕ) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        HasIteratedBPLGWith n k C ε M E → IsUniformlyRectifiableSetWith n C θ' M' E := by
  induction k using Nat.strong_induction_on generalizing C ε M with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨C⁻¹, 2 * Real.toNNReal (Real.sqrt (1 + ((max M 1 : ℝ≥0) : ℝ) ^ 2)),
        inv_pos.mpr hC, PaperLib.MeasureTheory.two_mul_toNNReal_sqrt_one_add_sq_pos _,
        fun _ hE ↦ PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_zero
          hE⟩
    · exact ⟨ε, 2 * Real.toNNReal (Real.sqrt (1 + (M : ℝ) ^ 2)),
        hε, PaperLib.MeasureTheory.two_mul_toNNReal_sqrt_one_add_sq_pos _,
        fun _ hE ↦ PaperLib.MeasureTheory.isUniformlyRectifiableSetWith_of_hasIteratedBPLGWith_one
          hE⟩
    · obtain ⟨θ_Ω, M_Ω, hθ_Ω, hM_Ω, hall_Ω⟩ := ih (k + 1) (Nat.lt_succ_self (k + 1)) hM hε hM
      have hBP : ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
          ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
            HasBigPiecesOfURWith n C ε (M : ℝ) θ_Ω M_Ω E →
              IsUniformlyRectifiableSetWith n C θ' M' E := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact PaperLib.MeasureTheory.davidSemmesBigPieces_zero hC hε hM hθ_Ω hM_Ω
        · exact davidSemmes_bigPieces_ur hn hC hε hM hθ_Ω hM_Ω
      obtain ⟨θ', M', hθ', hM', hBP_up⟩ := hBP
      exact ⟨θ', M', hθ', hM', fun _ hE ↦ hBP_up
        (PaperLib.MeasureTheory.hasBigPiecesOfURWith_of_hasIteratedBPLGWith_add_two
          hθ_Ω hM_Ω hE hall_Ω)⟩

/-- Every subset $E \subseteq \mathbb{R}^{n+1}$ satisfying $(\mathrm{BP})^k\mathrm{LG}$ at any
depth $k \in \mathbb{N}$ is uniformly $n$-rectifiable. -/
theorem HasIteratedBPLG.toIsUniformlyRectifiableSet {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLG n k E) :
    IsUniformlyRectifiableSet n E := by
  obtain ⟨C, ε, M, hIt⟩ := hasIteratedBPLG_iff.mp hE
  obtain ⟨θ', M', -, -, hall⟩ := exists_isUniformlyRectifiableSetWith_of_hasIteratedBPLG n k
    hIt.isADRegularSetWith.pos_constant hIt.eps_pos hIt.lip_pos
  exact isUniformlyRectifiableSet_iff.mpr ⟨C, θ', M', hall hIt⟩

/-- Every subset $E \subseteq \mathbb{R}^{n+1}$ ($n \in \mathbb{N}$) having Big Pieces of
uniformly $n$-rectifiable sets is uniformly $n$-rectifiable. -/
theorem HasBigPiecesOfUR.isUniformlyRectifiableSet {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasBigPiecesOfUR n E) :
    IsUniformlyRectifiableSet n E := by
  obtain ⟨C, δ, C_Ω, θ_Ω, M_Ω, hBP⟩ := hasBigPiecesOfUR_iff.mp hE
  have hUR : ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        HasBigPiecesOfURWith n C δ C_Ω θ_Ω M_Ω E →
          IsUniformlyRectifiableSetWith n C θ' M' E := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact PaperLib.MeasureTheory.davidSemmesBigPieces_zero hBP.isADRegularSetWith.pos_constant
        hBP.delta_pos hBP.piece_adr_pos hBP.piece_theta_pos hBP.piece_lip_pos
    · exact davidSemmes_bigPieces_ur hn hBP.isADRegularSetWith.pos_constant
        hBP.delta_pos hBP.piece_adr_pos hBP.piece_theta_pos hBP.piece_lip_pos
  obtain ⟨θ', M', -, -, hup⟩ := hUR
  exact isUniformlyRectifiableSet_iff.mpr ⟨C, θ', M', hup hBP⟩

/-- Unconditional equivalence $\mathrm{UR} \iff \mathrm{BP}(\mathrm{UR})$ for codimension-one
subsets $E \subseteq \mathbb{R}^{n+1}$ across all $n \in \mathbb{N}$. -/
theorem isUniformlyRectifiableSet_iff_hasBigPiecesOfUR {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsUniformlyRectifiableSet n E ↔ HasBigPiecesOfUR n E :=
  ⟨IsUniformlyRectifiableSet.hasBigPiecesOfUR, HasBigPiecesOfUR.isUniformlyRectifiableSet⟩

/-- Unconditional equivalence $\mathrm{UR} \iff (\mathrm{BP})^k\mathrm{LG}$ for every
$n \in \mathbb{N}$ and depth $k \ge 2$. -/
theorem isUniformlyRectifiableSet_iff_hasIteratedBPLG_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsUniformlyRectifiableSet n E ↔ HasIteratedBPLG n k E :=
  ⟨fun h ↦ h.hasIteratedBPLG_of_two_le hk, fun h ↦ h.toIsUniformlyRectifiableSet⟩

/-- Unconditional Azzam–Schul equivalence $\mathrm{UR} \iff (\mathrm{BP})^2\mathrm{LG}$ for every
$n \in \mathbb{N}$ and subset $E \subseteq \mathbb{R}^{n+1}$. -/
theorem isUniformlyRectifiableSet_iff_hasBP2LG {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsUniformlyRectifiableSet n E ↔ HasIteratedBPLG n 2 E :=
  isUniformlyRectifiableSet_iff_hasIteratedBPLG_of_two_le le_rfl

/-- Collapse of the iterated Big-Pieces hierarchy at depth $k \ge 2$: for every $n \in \mathbb{N}$,
$k \ge 2$, and $E \subseteq \mathbb{R}^{n+1}$, $(\mathrm{BP})^k\mathrm{LG}$ holds if and only if
$(\mathrm{BP})^2\mathrm{LG}$ holds. -/
theorem hasIteratedBPLG_iff_hasBP2LG {n k : ℕ} (hk : 2 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasIteratedBPLG n k E ↔ HasIteratedBPLG n 2 E :=
  (isUniformlyRectifiableSet_iff_hasIteratedBPLG_of_two_le hk).symm.trans
    isUniformlyRectifiableSet_iff_hasBP2LG

/-- Every subset $E \subseteq \mathbb{R}^{n+1}$ satisfying $(\mathrm{BP})^k\mathrm{LG}$ at any
depth $k \in \mathbb{N}$ is countably $n$-rectifiable (`TauCeti.CountablyRectifiable`). -/
theorem HasIteratedBPLG.countablyRectifiable {n k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasIteratedBPLG n k E) :
    TauCeti.CountablyRectifiable n E :=
  hE.toIsUniformlyRectifiableSet.countablyRectifiable

/-- Every subset $E \subseteq \mathbb{R}^{n+1}$ ($n \in \mathbb{N}$) having Big Pieces of
uniformly $n$-rectifiable sets is countably $n$-rectifiable (`TauCeti.CountablyRectifiable`). -/
theorem HasBigPiecesOfUR.countablyRectifiable {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : HasBigPiecesOfUR n E) :
    TauCeti.CountablyRectifiable n E :=
  hE.isUniformlyRectifiableSet.countablyRectifiable

/-- Unconditional Hausdorff-measure Borel bi-Lipschitz cover of uniformly rectifiable Euclidean
sets: every uniformly $d$-rectifiable subset $E \subseteq \mathbb{R}^m$ admits countably many Borel
subsets $A_i \subseteq \mathbb{R}^d$ and globally Lipschitz maps $f_i : \mathbb{R}^d \to
\mathbb{R}^m$ whose restrictions to $A_i$ are bi-Lipschitz and cover $E$ up to a
$\mathcal{H}^d$-null set ($\mathcal{H}^d(E \setminus \bigcup_i f_i(A_i)) = 0$). -/
theorem IsUniformlyRectifiableSet.exists_bilipschitz_cover_hausdorffMeasure {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsUniformlyRectifiableSet d E) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
      (∀ i, MeasurableSet (A i)) ∧
      (∀ i, ∃ K L : ℝ≥0,
        LipschitzWith K (f i) ∧ AntilipschitzWith L ((A i).domRestrict (f i))) ∧
      μH[d] (E \ ⋃ i, f i '' A i) = 0 := by
  obtain ⟨A, f, hA, hf, hnull⟩ := hE.exists_bilipschitz_cover
  exact ⟨A, f, hA, hf, Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hnull⟩

end Corollaries

end MeasureTheory
