module

public import PaperLib.Geometry.Discrete.MassPartition.Basic

import PaperLib.Topology.BorsukUlam.CubicalOddZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Ham Sandwich Theorem and Recursive Orthogonal Equipartitions

Unconditional simultaneous hyperplane bisections and recursive orthogonal $(k, n)$-equipartitions
of finite hyperplane-null Borel measures in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), proved
under standard Lean axioms via Borsuk--Ulam and signed Walsh moments:

1. **Ham Sandwich Theorem (`PaperLib.MeasureTheory.exists_hyperplane_bisect_fin`)**: for $1 \le d$
   and $m \le d$, any $m$ finite hyperplane-null Borel measures on `EuclideanSpace ℝ (Fin d)` admit
   a unit normal $u \in S^{d-1}$ and offset $c \in \mathbb{R}$ simultaneously bisecting each one.
2. **Subspace Ham Sandwich Theorem (`PaperLib.MeasureTheory.exists_hyperplane_bisect_subspace`)**:
   given an orthonormal $j$-frame $u_1, \dots, u_j$ in $\mathbb{R}^d$ and $M \le d - j$ finite
   hyperplane-null Borel measures ($1 \le d - j$), there exists a unit vector $w$ orthogonal to
   every $u_i$ and an offset $c \in \mathbb{R}$ simultaneously bisecting all $M$ measures.
3. **Orthogonal $(k, 1)$- and $(k, n)$-equipartition bounds**: unconditional admissibility
   `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_of_add_le` ($k \le d$ and
   $m + k - 1 \le d$) and
   `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_of_two_pow_mul_add_le` ($n \le k$ and
   $m \cdot 2^k + k \le d$), together with unconditional upper bounds on
   `PaperLib.MeasureTheory.orthEquipartitionDim` and a geometric finite-volume body bisection
   corollary.

## Main declarations

- `PaperLib.MeasureTheory.exists_hyperplane_bisect_fin`
- `PaperLib.MeasureTheory.exists_hyperplane_bisect_subspace`
- `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_of_add_le`
- `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_of_two_pow_mul_add_le`
- `PaperLib.MeasureTheory.admitsOrthogonalEquipartition_zero_measures`
- `PaperLib.MeasureTheory.orthEquipartitionDim_le_add`
- `PaperLib.MeasureTheory.orthEquipartitionDim_le_two_pow_mul_add`
- `PaperLib.MeasureTheory.exists_hyperplane_bisect_volume_restrict`

## Formalization Notes

None.
-/

public section

open scoped MeasureTheory RealInnerProductSpace Topology
open MeasureTheory

namespace PaperLib

open PaperLib.MeasureTheory

/-! ### 1. Auxiliary Open-Positive Measure and Single-Coordinate Walsh Helpers -/

private noncomputable def auxWeight (d j : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ j /
    ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))).toReal + 1)

private lemma auxWeight_pos (d j : ℕ) : 0 < auxWeight d j := by
  dsimp only [auxWeight]; positivity

private lemma auxWeight_mul_volume_ball_le (d j : ℕ) :
    auxWeight d j *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))).toReal ≤
      (2⁻¹ : ℝ) ^ j := by
  dsimp only [auxWeight]
  set V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  calc
    (2⁻¹ : ℝ) ^ j / (V + 1) * V = (2⁻¹ : ℝ) ^ j * (V / (V + 1)) := by ring
    _ ≤ (2⁻¹ : ℝ) ^ j * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
    _ = (2⁻¹ : ℝ) ^ j := mul_one _

private noncomputable def openPosAuxMeasure (d : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (auxWeight d j) •
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))

private lemma isFiniteMeasure_openPosAuxMeasure (d : ℕ) :
    IsFiniteMeasure (openPosAuxMeasure d) := by
  refine ⟨?_⟩
  rw [openPosAuxMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hle : ∀ j : ℕ,
      (ENNReal.ofReal (auxWeight d j) •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))) Set.univ ≤
        (2⁻¹ : ENNReal) ^ j := fun j ↦ by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)) < ⊤ :=
      measure_ball_lt_top
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul (auxWeight_pos d j).le]
    calc
      ENNReal.ofReal (auxWeight d j *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))).toReal)
        ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ j) :=
          ENNReal.ofReal_le_ofReal (auxWeight_mul_volume_ball_le d j)
      _ = (2⁻¹ : ENNReal) ^ j := by
        rw [ENNReal.ofReal_pow (by positivity)]; simp [ENNReal.ofReal_inv_of_pos zero_lt_two]
  calc
    (∑' j : ℕ, (ENNReal.ofReal (auxWeight d j) •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))) Set.univ)
      ≤ ∑' j : ℕ, (2⁻¹ : ENNReal) ^ j := tsum_le_tsum hle
    _ = 2 := by rw [ENNReal.tsum_geometric]; norm_num
    _ < ⊤ := by norm_num

private lemma isOpenPosMeasure_openPosAuxMeasure (d : ℕ) :
    (openPosAuxMeasure d).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
  have hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hUB_pos :
      0 < volume (U ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)) :=
    (hU.inter Metric.isOpen_ball).measure_pos volume ⟨x, hx, hxB⟩
  have hcomp :
      ENNReal.ofReal (auxWeight d j) *
          volume (U ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)) ≤
        openPosAuxMeasure d U := by
    have hle := Measure.le_sum (fun k : ℕ ↦ ENNReal.ofReal (auxWeight d k) •
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1))) j U
    rwa [smul_apply, smul_eq_mul, Measure.restrict_apply hU.measurableSet] at hle
  have hw_pos : (0 : ENNReal) < ENNReal.ofReal (auxWeight d j) :=
    ENNReal.ofReal_pos.mpr (auxWeight_pos d j)
  exact (lt_of_lt_of_le (ENNReal.mul_pos hw_pos.ne' hUB_pos.ne') hcomp).ne'

private lemma isHyperplaneNull_openPosAuxMeasure (d : ℕ) :
    IsHyperplaneNull (openPosAuxMeasure d) := by
  intro H hH
  obtain ⟨u, c, hu, rfl⟩ := hH.exists_unit_normal
  have hHset : (EuclideanSpace.hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) =
      {x | inner ℝ u x = c} := by
    ext x; exact EuclideanSpace.mem_hyperplaneOfNormal_iff hu
  have hHmeas :
      MeasurableSet (EuclideanSpace.hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hHset]; exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [openPosAuxMeasure, Measure.sum_apply _ hHmeas]
  refine tsum_eq_zero_iff.mpr fun j ↦ ?_
  rw [smul_apply, smul_eq_mul]
  have hvol0 : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))
      (EuclideanSpace.hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans
      (isHyperplaneNull_volume d _
        (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal hu c)).le)
  rw [hvol0, mul_zero]

private lemma walshMoment_fin_one_eq_of_ne_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (c : ℝ) :
    walshMoment μ (fun _ : Fin 1 ↦ v) (fun _ ↦ c) Finset.univ =
      μ.real Set.univ - 2 * μ.real {x | inner ℝ v x < c} := by
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinj : ∀ a b : ℝ, (‖v‖⁻¹ * a < ‖v‖⁻¹ * b ↔ a < b) := fun a b ↦
    mul_lt_mul_iff_right₀ (inv_pos.mpr hn)
  have hwalsh : walshMoment μ (fun _ : Fin 1 ↦ v) (fun _ ↦ c) Finset.univ =
      walshMoment μ (fun _ : Fin 1 ↦ u) (fun _ ↦ ‖v‖⁻¹ * c) Finset.univ := by
    simp only [walshMoment_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have h1 : inner ℝ u x = ‖v‖⁻¹ * inner ℝ v x := by simp [u, inner_smul_left]
    rw [h1]; simp only [hinj]
  have hlt_eq : {x : EuclideanSpace ℝ (Fin d) | inner ℝ v x < c} =
      {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < ‖v‖⁻¹ * c} := by
    ext x
    have h1 : inner ℝ u x = ‖v‖⁻¹ * inner ℝ v x := by simp [u, inner_smul_left]
    simp only [Set.mem_ofPred_eq, h1]
    exact (hinj _ _).symm
  rw [hwalsh, hlt_eq, walshMoment_eq_sum_openOrthant hμ (fun _ _ ↦ hu)]
  have hsum := sum_measureReal_openOrthant_eq_univ hμ
    (u := fun _ : Fin 1 ↦ u) (c := fun _ ↦ ‖v‖⁻¹ * c) (I := Finset.univ) (fun _ _ ↦ hu)
  let e : (↥(Finset.univ : Finset (Fin 1)) → Bool) ≃ Bool :=
    { toFun := fun ε ↦ ε ⟨0, Finset.mem_univ 0⟩
      invFun := fun b _ ↦ b
      left_inv := fun ε ↦ by ext ⟨i, hi⟩; simp [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl }
  have he_t : e.symm true = fun _ ↦ true := rfl
  have he_f : e.symm false = fun _ ↦ false := rfl
  have horth_t : EuclideanSpace.openOrthant (fun _ : Fin 1 ↦ u) (fun _ ↦ ‖v‖⁻¹ * c) Finset.univ
      (fun _ ↦ true) = {x | ‖v‖⁻¹ * c < inner ℝ u x} := by
    ext x; simp [EuclideanSpace.mem_openOrthant_iff]
  have horth_f : EuclideanSpace.openOrthant (fun _ : Fin 1 ↦ u) (fun _ ↦ ‖v‖⁻¹ * c) Finset.univ
      (fun _ ↦ false) = {x | inner ℝ u x < ‖v‖⁻¹ * c} := by
    ext x; simp [EuclideanSpace.mem_openOrthant_iff]
  have h1 : (∑ ε : ↥(Finset.univ : Finset (Fin 1)) → Bool,
      (∏ i : ↥(Finset.univ : Finset (Fin 1)), if ε i then (1 : ℝ) else -1) *
        μ.real (EuclideanSpace.openOrthant (fun _ : Fin 1 ↦ u) (fun _ ↦ ‖v‖⁻¹ * c)
          Finset.univ ε)) =
      μ.real {x | ‖v‖⁻¹ * c < inner ℝ u x} - μ.real {x | inner ℝ u x < ‖v‖⁻¹ * c} := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, he_t, he_f, horth_t, horth_f]
    have hp1 : (∏ _ : ↥(Finset.univ : Finset (Fin 1)), if true then (1 : ℝ) else -1) = 1 := by
      simp
    have hp2 : (∏ _ : ↥(Finset.univ : Finset (Fin 1)), if false then (1 : ℝ) else -1) = -1 := by
      simp
    rw [hp1, hp2]; ring
  have h2 : μ.real {x | ‖v‖⁻¹ * c < inner ℝ u x} + μ.real {x | inner ℝ u x < ‖v‖⁻¹ * c} =
      μ.real Set.univ := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, he_t, he_f, horth_t, horth_f] at hsum
    exact hsum
  linarith

private lemma walshMoment_fin_one_eq_zero_iff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (c : ℝ) :
    walshMoment μ (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ = 0 ↔
      2 * μ {x | c < inner ℝ u x} = μ Set.univ ∧
        2 * μ {x | inner ℝ u x < c} = μ Set.univ := by
  have hu0 : u ≠ 0 := fun h0 ↦ one_ne_zero (hu.symm.trans (h0 ▸ norm_zero))
  have hnorm := isNormalEquipartition_iff_walshMoment_eq_zero (μ := fun _ : Fin 1 ↦ μ)
    (fun _ ↦ hμ) (u := fun _ : Fin 1 ↦ u) (c := fun _ ↦ c) (fun _ ↦ hu) le_rfl
  constructor
  · intro hw
    have heq : IsNormalEquipartition 1 (fun _ : Fin 1 ↦ u) (fun _ ↦ c) (fun _ : Fin 1 ↦ μ) :=
      hnorm.mpr fun _ I hI1 _ ↦ by
        have hI : I = Finset.univ := Finset.eq_univ_of_card I (by
          simpa using le_antisymm (by simpa using Finset.card_le_univ I) hI1)
        rwa [hI]
    refine ⟨?_, ?_⟩
    · simpa [EuclideanSpace.openOrthant_def] using heq 0 Finset.univ (by simp) (fun _ ↦ true)
    · simpa [EuclideanSpace.openOrthant_def] using heq 0 Finset.univ (by simp) (fun _ ↦ false)
  · rintro ⟨_, hlt⟩
    rw [walshMoment_fin_one_eq_of_ne_zero hμ hu0 c]
    have hlt_real := congr_arg ENNReal.toReal hlt
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hlt_real
    change 2 * μ.real {x | inner ℝ u x < c} = μ.real Set.univ at hlt_real
    linarith

private lemma walshMoment_fin_one_neg {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    walshMoment μ (fun _ : Fin 1 ↦ -u) (fun _ ↦ -c) Finset.univ =
      -walshMoment μ (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ := by
  simp only [walshMoment_def, Fin.prod_univ_one, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_neg_left]; split_ifs <;> linarith

private lemma continuousAt_halfSpace_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1) (c₀ : ℝ) :
    ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ.real {x | inner ℝ p.1 x < p.2}) (u₀, c₀) := by
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    (μ.real Set.univ - walshMoment μ (fun _ : Fin 1 ↦ p.1) (fun _ ↦ p.2) Finset.univ) / 2
  have hF_cont : ContinuousAt F (u₀, c₀) := by
    let Φ : EuclideanSpace ℝ (Fin d) × ℝ → (Fin 1 → EuclideanSpace ℝ (Fin d)) × (Fin 1 → ℝ) :=
      fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2)
    have hΦ : Continuous Φ :=
      (continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd)
    have hwm : ContinuousAt (fun q : (Fin 1 → EuclideanSpace ℝ (Fin d)) × (Fin 1 → ℝ) ↦
        walshMoment μ q.1 q.2 Finset.univ) (Φ (u₀, c₀)) :=
      continuousAt_walshMoment hμ (I := Finset.univ) (u₀ := fun _ ↦ u₀) (c₀ := fun _ ↦ c₀)
        (fun _ _ ↦ hu₀)
    have hw : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        walshMoment μ (fun _ : Fin 1 ↦ p.1) (fun _ ↦ p.2) Finset.univ) (u₀, c₀) := by
      change ContinuousAt ((fun q : (Fin 1 → EuclideanSpace ℝ (Fin d)) × (Fin 1 → ℝ) ↦
        walshMoment μ q.1 q.2 Finset.univ) ∘ Φ) (u₀, c₀)
      exact hwm.comp hΦ.continuousAt
    exact (continuousAt_const.sub hw).div_const 2
  refine hF_cont.congr ?_
  have hne : u₀ ≠ 0 := fun h0 ↦ one_ne_zero (hu₀.symm.trans (h0 ▸ norm_zero))
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hne] with p hp
  dsimp only [F]; rw [walshMoment_fin_one_eq_of_ne_zero hμ hp p.2]; ring

private lemma strictMono_halfSpace_of_openPos {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    StrictMono fun c : ℝ ↦ μ.real {x | inner ℝ u x < c} := by
  intro c₁ c₂ hc₁₂
  have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x := by fun_prop
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | c₁ < inner ℝ u x ∧ inner ℝ u x < c₂}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const hin).inter (isOpen_lt hin continuous_const)
  have hS_ne : S.Nonempty := ⟨((c₁ + c₂) / 2) • u, by
    have hval : inner ℝ u (((c₁ + c₂) / 2) • u) = (c₁ + c₂) / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    simp only [S, Set.mem_ofPred_eq, hval]; constructor <;> linarith⟩
  have hS_pos : 0 < μ.real S :=
    ENNReal.toReal_pos (hS_open.measure_pos μ hS_ne).ne' (measure_ne_top μ S)
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} S :=
    Set.disjoint_left.mpr fun _ (hx₁ : _ < _) hx₂ ↦ lt_asymm hx₁ hx₂.1
  have hsub : {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} ∪ S ⊆
      {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₂} :=
    fun _ hx ↦ hx.elim (fun h : _ < _ ↦ lt_trans h hc₁₂) And.right
  have hle : μ.real {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₁} + μ.real S ≤
      μ.real {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c₂} := by
    rw [← measureReal_union hdisj hS_open.measurableSet]; exact measureReal_mono hsub
  linarith

private noncomputable def bisectOffset {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Classical.epsilon fun c : ℝ ↦
    2 * μ {x | c < inner ℝ u x} = μ Set.univ ∧ 2 * μ {x | inner ℝ u x < c} = μ Set.univ

private lemma bisectOffset_spec {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    2 * μ {x | bisectOffset μ u < inner ℝ u x} = μ Set.univ ∧
      2 * μ {x | inner ℝ u x < bisectOffset μ u} = μ Set.univ :=
  Classical.epsilon_spec (exists_offset_bisect hμ hu)

private lemma bisectOffset_real_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    μ.real {x | inner ℝ u x < bisectOffset μ u} = μ.real Set.univ / 2 := by
  have h := congr_arg ENNReal.toReal (bisectOffset_spec hμ hu).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  change 2 * μ.real {x | inner ℝ u x < bisectOffset μ u} = μ.real Set.univ at h; linarith

private lemma bisectOffset_real_gt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsHyperplaneNull μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    μ.real {x | bisectOffset μ u < inner ℝ u x} = μ.real Set.univ / 2 := by
  have h := congr_arg ENNReal.toReal (bisectOffset_spec hμ hu).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  change 2 * μ.real {x | bisectOffset μ u < inner ℝ u x} = μ.real Set.univ at h; linarith

private lemma bisectOffset_neg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : IsHyperplaneNull μ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    bisectOffset μ (-u) = -bisectOffset μ u := by
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hset : {x : EuclideanSpace ℝ (Fin d) | inner ℝ (-u) x < -bisectOffset μ u} =
      {x : EuclideanSpace ℝ (Fin d) | bisectOffset μ u < inner ℝ u x} := by
    ext x; simp only [Set.mem_ofPred_eq, inner_neg_left, neg_lt_neg_iff]
  exact (strictMono_halfSpace_of_openPos hnu).injective
    ((bisectOffset_real_lt hμ hnu).trans (hset ▸ bisectOffset_real_gt hμ hu).symm)

private lemma continuousOn_bisectOffset {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : IsHyperplaneNull μ) :
    ContinuousOn (bisectOffset μ) {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1} := by
  intro u₀ hu₀
  rw [Set.mem_ofPred_eq] at hu₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let c₀ := bisectOffset μ u₀
  have hsm₀ := strictMono_halfSpace_of_openPos (μ := μ) hu₀
  have hlow : μ.real {x | inner ℝ u₀ x < c₀ - ε} < μ.real Set.univ / 2 :=
    (bisectOffset_real_lt hμ hu₀) ▸ hsm₀ (by linarith)
  have hhigh : μ.real Set.univ / 2 < μ.real {x | inner ℝ u₀ x < c₀ + ε} :=
    (bisectOffset_real_lt hμ hu₀) ▸ hsm₀ (by linarith)
  let ψ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun u ↦ (u, c₀ - ε)
  let ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun u ↦ (u, c₀ + ε)
  have hψ₁ : ContinuousAt ψ₁ u₀ := (continuous_id.prodMk continuous_const).continuousAt
  have hψ₂ : ContinuousAt ψ₂ u₀ := (continuous_id.prodMk continuous_const).continuousAt
  have hcont_low : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ μ.real {x | inner ℝ u x < c₀ - ε}) u₀ := by
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        μ.real {x | inner ℝ p.1 x < p.2}) (ψ₁ u₀) :=
      continuousAt_halfSpace_lt hμ hu₀ (c₀ - ε)
    exact h1.comp hψ₁
  have hcont_high : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ μ.real {x | inner ℝ u x < c₀ + ε}) u₀ := by
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        μ.real {x | inner ℝ p.1 x < p.2}) (ψ₂ u₀) :=
      continuousAt_halfSpace_lt hμ hu₀ (c₀ + ε)
    exact h2.comp hψ₂
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.1 hcont_low).2 _ hlow)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.1 hcont_high).1 _ hhigh)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hu
  have hsm := strictMono_halfSpace_of_openPos (μ := μ) hu
  have hlt₁ : c₀ - ε < bisectOffset μ u := hsm.lt_iff_lt.mp
    ((bisectOffset_real_lt hμ hu).symm ▸ hball₁ (lt_of_lt_of_le hdist (min_le_left _ _)))
  have hlt₂ : bisectOffset μ u < c₀ + ε := hsm.lt_iff_lt.mp
    ((bisectOffset_real_lt hμ hu) ▸ hball₂ (lt_of_lt_of_le hdist (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩


/-! ### 2. Ham Sandwich Theorem via Perturbation and Borsuk--Ulam -/

private noncomputable def approxMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ + ENNReal.ofReal (1 / ((N : ℝ) + 1)) • openPosAuxMeasure d

private lemma isFiniteMeasure_approxMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (N : ℕ) :
    IsFiniteMeasure (approxMeasure μ N) := by
  have := isFiniteMeasure_openPosAuxMeasure d
  refine ⟨?_⟩
  rw [approxMeasure, add_apply, smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩

private lemma isOpenPosMeasure_approxMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    (approxMeasure μ N).IsOpenPosMeasure := by
  have := isOpenPosMeasure_openPosAuxMeasure d
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [approxMeasure, add_apply, smul_apply, smul_eq_mul]
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / ((N : ℝ) + 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hγpos : openPosAuxMeasure d U ≠ 0 := (hU.measure_pos (openPosAuxMeasure d) hUne).ne'
  exact (lt_of_lt_of_le (ENNReal.mul_pos hpos.ne' hγpos) le_add_self).ne'

private lemma isHyperplaneNull_approxMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsHyperplaneNull μ) (N : ℕ) :
    IsHyperplaneNull (approxMeasure μ N) := by
  intro H hH
  rw [approxMeasure, add_apply, smul_apply, smul_eq_mul,
    hμ H hH, isHyperplaneNull_openPosAuxMeasure d H hH, mul_zero, add_zero]

private lemma exists_radius_closedBall_three_fourths {d : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      (3 / 4 : ℝ) * μ₀.real Set.univ ≤ μ₀.real (Metric.closedBall 0 R₀) ∧
      (3 / 4 : ℝ) * (openPosAuxMeasure d).real Set.univ <
        (openPosAuxMeasure d).real (Metric.closedBall 0 R₀) := by
  have := isFiniteMeasure_openPosAuxMeasure d
  have := isOpenPosMeasure_openPosAuxMeasure d
  have hγ_pos : 0 < (openPosAuxMeasure d).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos (openPosAuxMeasure d) ⟨0, Set.mem_univ _⟩).ne'
      (measure_ne_top _ Set.univ)
  have htend_of : ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν],
      Filter.Tendsto
        (fun n : ℕ ↦ ν.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)))
        Filter.atTop (𝓝 (ν.real Set.univ)) := fun ν _ ↦ by
    have hm : Monotone fun n : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) :=
      fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
    have ht := tendsto_measure_iUnion_atTop (μ := ν) hm
    rw [Metric.iUnion_closedBall_nat] at ht
    simpa only [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ Set.univ)).comp ht
  have hev_γ : ∀ᶠ n : ℕ in Filter.atTop,
      (3 / 4 : ℝ) * (openPosAuxMeasure d).real Set.univ <
        (openPosAuxMeasure d).real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) :=
    (tendsto_order.1 (htend_of (openPosAuxMeasure d))).1 _ (by linarith)
  have hev_μ : ∀ᶠ n : ℕ in Filter.atTop,
      (3 / 4 : ℝ) * μ₀.real Set.univ ≤
        μ₀.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ₀.real Set.univ) with h0 | hpos
    · exact Filter.Eventually.of_forall fun n ↦ by rw [← h0, mul_zero]; exact measureReal_nonneg
    · exact ((tendsto_order.1 (htend_of μ₀)).1 _ (by linarith)).mono fun _ hn ↦ hn.le
  obtain ⟨R, hR1, hRμ, hRγ⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and (hev_μ.and hev_γ)).exists
  exact ⟨(R : ℝ), by exact_mod_cast hR1, hRμ, hRγ⟩

private lemma abs_bisectOffset_approxMeasure_le {d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    (hμ₀ : IsHyperplaneNull μ₀) {R₀ : ℝ}
    (hμR : (3 / 4 : ℝ) * μ₀.real Set.univ ≤ μ₀.real (Metric.closedBall 0 R₀))
    (hγR : (3 / 4 : ℝ) * (openPosAuxMeasure d).real Set.univ <
      (openPosAuxMeasure d).real (Metric.closedBall 0 R₀))
    (N : ℕ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    |bisectOffset (approxMeasure μ₀ N) u| ≤ R₀ := by
  have := isFiniteMeasure_approxMeasure μ₀ N
  have := isOpenPosMeasure_approxMeasure μ₀ N
  have := isFiniteMeasure_openPosAuxMeasure d
  have hν_null := isHyperplaneNull_approxMeasure hμ₀ N
  have hα_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have hν_def : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      (approxMeasure μ₀ N).real s =
        μ₀.real s + (1 / ((N : ℝ) + 1)) * (openPosAuxMeasure d).real s := fun s ↦ by
    simp only [approxMeasure, measureReal_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le]
  have hball_gt : (approxMeasure μ₀ N).real Set.univ / 2 <
      (approxMeasure μ₀ N).real (Metric.closedBall 0 R₀) := by
    have h1 : (3 / 4 : ℝ) * (approxMeasure μ₀ N).real Set.univ <
        (approxMeasure μ₀ N).real (Metric.closedBall 0 R₀) := by
      rw [hν_def Set.univ, hν_def (Metric.closedBall 0 R₀)]; nlinarith
    have hν_pos : 0 < (approxMeasure μ₀ N).real Set.univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos (approxMeasure μ₀ N) ⟨0, Set.mem_univ _⟩).ne'
        (measure_ne_top (approxMeasure μ₀ N) Set.univ)
    linarith
  have hc_lt := bisectOffset_real_lt hν_null hu
  have hc_gt := bisectOffset_real_gt hν_null hu
  have hcs : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀, |inner ℝ u x| ≤ R₀ :=
    fun x hx ↦ (abs_real_inner_le_norm u x).trans (by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [hu, one_mul]; exact hx)
  rw [abs_le]
  constructor
  · by_contra hlt; push Not at hlt
    have hsub₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆
        {x | bisectOffset (approxMeasure μ₀ N) u < inner ℝ u x} := fun x hx ↦ by
      change bisectOffset (approxMeasure μ₀ N) u < inner ℝ u x
      linarith [(abs_le.mp (hcs x hx)).1]
    have hle := measureReal_mono (μ := approxMeasure μ₀ N) hsub₁
    linarith
  · by_contra hlt; push Not at hlt
    have hsub₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆
        {x | inner ℝ u x < bisectOffset (approxMeasure μ₀ N) u} := fun x hx ↦ by
      change inner ℝ u x < bisectOffset (approxMeasure μ₀ N) u
      linarith [(abs_le.mp (hcs x hx)).2]
    have hle := measureReal_mono (μ := approxMeasure μ₀ N) hsub₂
    linarith

private lemma exists_bisect_approxMeasure {d m : ℕ} (_hd : 1 ≤ d) (hm : m ≤ d) (_hm2 : 2 ≤ m)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ r, IsFiniteMeasure (μ r)] (hμ : ∀ r, IsHyperplaneNull (μ r)) (N : ℕ) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ r : Fin m,
      walshMoment (approxMeasure (μ r) N) (fun _ : Fin 1 ↦ u.1)
        (fun _ ↦ bisectOffset (approxMeasure (μ ⟨0, by omega⟩) N) u.1) Finset.univ = 0 := by
  let r0 : Fin m := ⟨0, by omega⟩
  have := isFiniteMeasure_approxMeasure (μ r0) N
  have := isOpenPosMeasure_approxMeasure (μ r0) N
  have hν0_null := isHyperplaneNull_approxMeasure (hμ r0) N
  let cOf : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ bisectOffset (approxMeasure (μ r0) N) u
  have hcOf_cont : ContinuousOn cOf (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (continuousOn_bisectOffset hν0_null).mono fun _ hu ↦ mem_sphere_zero_iff_norm.mp hu
  have hcOf_odd : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, cOf (-u) = -cOf u :=
    fun u hu ↦ bisectOffset_neg hν0_null (mem_sphere_zero_iff_norm.mp hu)
  let g : EuclideanSpace ℝ (Fin d) → (Fin (m - 1) → ℝ) := fun u i ↦
    walshMoment (approxMeasure (μ ⟨i.1 + 1, by omega⟩) N)
      (fun _ : Fin 1 ↦ u) (fun _ ↦ cOf u) Finset.univ
  have hg_cont : ContinuousOn g (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [continuousOn_pi]
    intro i u₀ hu₀
    let ri : Fin m := ⟨i.1 + 1, by omega⟩
    have := isFiniteMeasure_approxMeasure (μ ri) N
    have hνi_null := isHyperplaneNull_approxMeasure (hμ ri) N
    let Φ : EuclideanSpace ℝ (Fin d) → (Fin 1 → EuclideanSpace ℝ (Fin d)) × (Fin 1 → ℝ) :=
      fun u ↦ (fun _ ↦ u, fun _ ↦ cOf u)
    have hΦ : ContinuousWithinAt Φ (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) u₀ :=
      (continuousWithinAt_pi.mpr fun _ ↦ continuousWithinAt_id).prodMk
        (continuousWithinAt_pi.mpr fun _ ↦ hcOf_cont u₀ hu₀)
    have hwm : ContinuousAt (fun q : (Fin 1 → EuclideanSpace ℝ (Fin d)) × (Fin 1 → ℝ) ↦
        walshMoment (approxMeasure (μ ri) N) q.1 q.2 Finset.univ) (Φ u₀) :=
      continuousAt_walshMoment hνi_null (I := Finset.univ) (u₀ := fun _ ↦ u₀)
        (c₀ := fun _ ↦ cOf u₀) (fun _ _ ↦ mem_sphere_zero_iff_norm.mp hu₀)
    exact hwm.comp_continuousWithinAt hΦ
  have hg_odd : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g (-u) = -g u :=
    fun u hu ↦ by
      ext i
      simp only [g, Pi.neg_apply, hcOf_odd u hu]
      exact walshMoment_fin_one_neg _ u (cOf u)
  obtain ⟨u, hu_mem, hu⟩ := EuclideanSpace.exists_zero_of_continuousOn_odd_sphere
    (by omega : m - 1 < d) hg_cont hg_odd
  refine ⟨⟨u, hu_mem⟩, fun r ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r.1 with hr0 | _
  · have hr : r = r0 := Fin.ext hr0
    rw [hr]
    exact (walshMoment_fin_one_eq_zero_iff hν0_null (mem_sphere_zero_iff_norm.mp hu_mem)
      (cOf u)).mpr (bisectOffset_spec hν0_null (mem_sphere_zero_iff_norm.mp hu_mem))
  · have hi := congr_fun hu ⟨r.1 - 1, by omega⟩
    have hri : (⟨(⟨r.1 - 1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩ : Fin m) = r := by
      ext; simp; omega
    simpa [g, hri] using hi

private lemma walshMoment_approxMeasure_sub {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (N : ℕ) (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    walshMoment (approxMeasure μ N) (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ =
      walshMoment μ (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ +
        (1 / ((N : ℝ) + 1)) *
          walshMoment (openPosAuxMeasure d) (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ := by
  have := isFiniteMeasure_openPosAuxMeasure d
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∏ _ : Fin 1, if c < inner ℝ u x then (1 : ℝ) else if inner ℝ u x < c then -1 else 0
  have hf_meas : Measurable f := by
    have hin : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x := by fun_prop
    exact Finset.measurable_prod _ fun _ _ ↦
      Measurable.ite (isOpen_lt continuous_const hin).measurableSet measurable_const
        (Measurable.ite (isOpen_lt hin continuous_const).measurableSet measurable_const
          measurable_const)
  have hf_norm : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
    dsimp only [f]; rw [Fin.prod_univ_one]; split_ifs <;> norm_num
  have hf_int_μ : Integrable f μ :=
    ⟨hf_meas.aestronglyMeasurable, .of_bounded (Filter.Eventually.of_forall hf_norm)⟩
  have hf_int_γ : Integrable f (ENNReal.ofReal (1 / ((N : ℝ) + 1)) • openPosAuxMeasure d) := by
    have : IsFiniteMeasure (ENNReal.ofReal (1 / ((N : ℝ) + 1)) • openPosAuxMeasure d) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩
    exact ⟨hf_meas.aestronglyMeasurable, .of_bounded (Filter.Eventually.of_forall hf_norm)⟩
  simp only [walshMoment_def]
  change (∫ x, f x ∂(approxMeasure μ N)) =
    (∫ x, f x ∂μ) + (1 / ((N : ℝ) + 1)) * ∫ x, f x ∂(openPosAuxMeasure d)
  rw [approxMeasure, integral_add_measure hf_int_μ hf_int_γ,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma abs_walshMoment_le_measureReal {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    |walshMoment μ (fun _ : Fin 1 ↦ u) (fun _ ↦ c) Finset.univ| ≤ μ.real Set.univ := by
  rw [walshMoment_def, ← Real.norm_eq_abs]
  have hle : ‖∫ x, ∏ _ : Fin 1,
      (if c < inner ℝ u x then (1 : ℝ) else if inner ℝ u x < c then -1 else 0) ∂μ‖ ≤
      (1 : ℝ) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
      rw [Fin.prod_univ_one]; split_ifs <;> norm_num)
  simpa only [one_mul] using hle

/-- **Ham Sandwich Theorem**: for `1 ≤ d` and `m ≤ d`, any `m` finite hyperplane-null Borel
measures `μ r` on `EuclideanSpace ℝ (Fin d)` admit a unit vector `u` and offset `c : ℝ` such that
every `μ r` is bisected by the affine hyperplane `{x | inner ℝ u x = c}`. -/
theorem MeasureTheory.exists_hyperplane_bisect_fin {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ r, IsFiniteMeasure (μ r)] (hμ : ∀ r, IsHyperplaneNull (μ r)) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖u‖ = 1 ∧
      ∀ r : Fin m, 2 * μ r {x | c < inner ℝ u x} = μ r Set.univ ∧
        2 * μ r {x | inner ℝ u x < c} = μ r Set.univ := by
  rcases m with _ | m
  · refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩, fun r ↦ r.elim0⟩
  rcases m with _ | m
  · let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have hu : ‖u₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
    obtain ⟨c, hc⟩ := exists_offset_bisect (hμ 0) hu
    exact ⟨u₀, c, hu, fun r ↦ by fin_cases r; exact hc⟩
  obtain ⟨R₀, -, hμR, hγR⟩ := exists_radius_closedBall_three_fourths (μ 0)
  choose uSeq huSeq using fun N : ℕ ↦ exists_bisect_approxMeasure hd hm (by omega) hμ N
  let cSeq : ℕ → ℝ := fun N ↦ bisectOffset (approxMeasure (μ 0) N) (uSeq N).1
  have hc_mem : ∀ N : ℕ, cSeq N ∈ Set.Icc (-R₀) R₀ := fun N ↦
    abs_le.mp (abs_bisectOffset_approxMeasure_le (hμ 0) hμR hγR N
      (mem_sphere_zero_iff_norm.mp (uSeq N).2))
  have hcompact : IsCompact
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (-R₀) R₀) :=
    (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨⟨uLim, cLim⟩, ⟨huLim, _⟩, φ, hφ_mono, hφ_tend⟩ :=
    hcompact.tendsto_subseq (x := fun N ↦ ((uSeq N).1, cSeq N)) fun N ↦ ⟨(uSeq N).2, hc_mem N⟩
  have huLim_norm : ‖uLim‖ = 1 := mem_sphere_zero_iff_norm.mp huLim
  refine ⟨uLim, cLim, huLim_norm, fun r ↦ ?_⟩
  rw [← walshMoment_fin_one_eq_zero_iff (hμ r) huLim_norm cLim]
  have hw_tend : Filter.Tendsto
      (fun k ↦ walshMoment (μ r) (fun _ : Fin 1 ↦ (uSeq (φ k)).1) (fun _ ↦ cSeq (φ k))
        Finset.univ)
      Filter.atTop (𝓝 (walshMoment (μ r) (fun _ : Fin 1 ↦ uLim) (fun _ ↦ cLim) Finset.univ)) :=
    (continuousAt_walshMoment (hμ r) (I := Finset.univ)
      (u₀ := fun _ ↦ uLim) (c₀ := fun _ ↦ cLim) (fun _ _ ↦ huLim_norm)).tendsto.comp
        ((tendsto_pi_nhds.mpr fun _ ↦
          continuous_fst.continuousAt.tendsto.comp hφ_tend).prodMk_nhds
          (tendsto_pi_nhds.mpr fun _ ↦ continuous_snd.continuousAt.tendsto.comp hφ_tend))
  have hzero_tend : Filter.Tendsto
      (fun k ↦ walshMoment (μ r) (fun _ : Fin 1 ↦ (uSeq (φ k)).1) (fun _ ↦ cSeq (φ k))
        Finset.univ)
      Filter.atTop (𝓝 0) := by
    have := isFiniteMeasure_openPosAuxMeasure d
    have hbound : ∀ k : ℕ,
        ‖walshMoment (μ r) (fun _ : Fin 1 ↦ (uSeq (φ k)).1) (fun _ ↦ cSeq (φ k)) Finset.univ‖ ≤
          (openPosAuxMeasure d).real Set.univ / ((k : ℝ) + 1) := fun k ↦ by
      have hsub := walshMoment_approxMeasure_sub (μ r) (φ k) (uSeq (φ k)).1 (cSeq (φ k))
      have h0 : walshMoment (approxMeasure (μ r) (φ k)) (fun _ : Fin 1 ↦ (uSeq (φ k)).1)
          (fun _ ↦ cSeq (φ k)) Finset.univ = 0 := huSeq (φ k) r
      rw [h0] at hsub
      have heq : walshMoment (μ r) (fun _ : Fin 1 ↦ (uSeq (φ k)).1) (fun _ ↦ cSeq (φ k))
          Finset.univ = -(1 / ((φ k : ℝ) + 1)) *
            walshMoment (openPosAuxMeasure d) (fun _ : Fin 1 ↦ (uSeq (φ k)).1)
              (fun _ ↦ cSeq (φ k)) Finset.univ := by linarith
      rw [heq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
      have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      calc
        1 / ((φ k : ℝ) + 1) * |walshMoment (openPosAuxMeasure d) _ _ _|
          ≤ 1 / ((k : ℝ) + 1) * (openPosAuxMeasure d).real Set.univ := by
            gcongr; exact abs_walshMoment_le_measureReal (openPosAuxMeasure d) _ _
        _ = (openPosAuxMeasure d).real Set.univ / ((k : ℝ) + 1) := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  exact tendsto_nhds_unique hw_tend hzero_tend

/-! ### 3. Subspace Ham Sandwich Theorem via Orthogonal Projection -/

/-- **Subspace Ham Sandwich Theorem**: given an orthonormal `j`-frame `u` in
`EuclideanSpace ℝ (Fin d)` and `M ≤ d - j` finite hyperplane-null Borel measures `ν r`
(`1 ≤ d - j`), there exist a unit vector `w` orthogonal to every `u i` and an offset `c : ℝ`
such that the hyperplane `{x | inner ℝ w x = c}` simultaneously bisects every `ν r`. -/
theorem MeasureTheory.exists_hyperplane_bisect_subspace {d j M : ℕ} (hdj : 1 ≤ d - j)
    (hMj : M ≤ d - j) {u : Fin j → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u)
    (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ r, IsFiniteMeasure (ν r)] (hν : ∀ r, IsHyperplaneNull (ν r)) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖w‖ = 1 ∧ (∀ i : Fin j, inner ℝ (u i) w = 0) ∧
      ∀ r : Fin M, 2 * ν r {x | c < inner ℝ w x} = ν r Set.univ ∧
        2 * ν r {x | inner ℝ w x < c} = ν r Set.univ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range u)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Sᗮ
  have hfin_S : Module.finrank ℝ S = j := by
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hsum_dim : Module.finrank ℝ S + Module.finrank ℝ V = d := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rwa [finrank_euclideanSpace_fin] at h
  have hfin_V : Module.finrank ℝ V = d - j := by omega
  let b : OrthonormalBasis (Fin (d - j)) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hfin_V)
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - j)) := b.repr
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - j)) :=
    e.toLinearIsometry.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  let ι : EuclideanSpace ℝ (Fin (d - j)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    V.subtypeₗᵢ.comp e.symm.toLinearIsometry
  have hadj : ∀ (v' : EuclideanSpace ℝ (Fin (d - j))) (x : EuclideanSpace ℝ (Fin d)),
      inner ℝ v' (π x) = inner ℝ (ι v') x := fun v' x ↦ by
    have h1 : inner ℝ v' (π x) = inner ℝ (e (e.symm v')) (e (V.orthogonalProjectionOnto x)) := by
      simp [π]
    rw [h1, e.inner_map_map]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e.symm v') x
  have hι_orth : ∀ (v' : EuclideanSpace ℝ (Fin (d - j))) (i : Fin j),
      inner ℝ (u i) (ι v') = 0 := fun v' i ↦
    (Submodule.mem_orthogonal S (ι v')).mp (e.symm v').2 (u i)
      (Submodule.subset_span (Set.mem_range_self i))
  have hπ_meas : Measurable π := π.continuous.measurable
  have hν_map_null : ∀ r : Fin M, IsHyperplaneNull ((ν r).map π) := fun r H' hH' ↦ by
    obtain ⟨v', c', hv', rfl⟩ := hH'.exists_unit_normal
    have hH'_meas : MeasurableSet (EuclideanSpace.hyperplaneOfNormal v' c' :
        Set (EuclideanSpace ℝ (Fin (d - j)))) := by
      have hset : (EuclideanSpace.hyperplaneOfNormal v' c' :
          Set (EuclideanSpace ℝ (Fin (d - j)))) = {y | inner ℝ v' y = c'} := by
        ext y; exact EuclideanSpace.mem_hyperplaneOfNormal_iff hv'
      rw [hset]; exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.map_apply hπ_meas hH'_meas]
    have hιv'_norm : ‖ι v'‖ = 1 := by rw [ι.norm_map, hv']
    have hpre : π ⁻¹' (EuclideanSpace.hyperplaneOfNormal v' c' :
        Set (EuclideanSpace ℝ (Fin (d - j)))) =
        (EuclideanSpace.hyperplaneOfNormal (ι v') c' : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
        EuclideanSpace.mem_hyperplaneOfNormal_iff hv',
        EuclideanSpace.mem_hyperplaneOfNormal_iff hιv'_norm, hadj]
    rw [hpre]
    exact hν r _ (EuclideanSpace.isEuclideanHyperplane_hyperplaneOfNormal hιv'_norm c')
  obtain ⟨v', c, hv', hbis⟩ :=
    exists_hyperplane_bisect_fin hdj hMj (fun r ↦ (ν r).map π) hν_map_null
  refine ⟨ι v', c, by rw [ι.norm_map, hv'], hι_orth v', fun r ↦ ?_⟩
  have hgt_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin (d - j)) | c < inner ℝ v' y} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hlt_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin (d - j)) | inner ℝ v' y < c} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hpre_gt : π ⁻¹' {y | c < inner ℝ v' y} = {x | c < inner ℝ (ι v') x} := by
    ext x; simp [hadj]
  have hpre_lt : π ⁻¹' {y | inner ℝ v' y < c} = {x | inner ℝ (ι v') x < c} := by
    ext x; simp [hadj]
  have hbis_r := hbis r
  rwa [Measure.map_apply hπ_meas hgt_meas, Measure.map_apply hπ_meas hlt_meas,
    Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, hpre_gt, hpre_lt] at hbis_r

/-! ### 4. Recursive Orthogonal Equipartitions and Dimension Bounds -/

private lemma orthonormal_snoc {d j : ℕ} {u : Fin j → EuclideanSpace ℝ (Fin d)}
    (hu : Orthonormal ℝ u) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (horth : ∀ i : Fin j, inner ℝ (u i) w = 0) :
    Orthonormal ℝ (Fin.snoc u w) := by
  refine ⟨fun i ↦ ?_, fun {a b} hab ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [Fin.snoc_last] using hw
    · simpa [Fin.snoc_castSucc] using hu.1 i'
  · revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
    · exact absurd rfl hab
    · rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]; exact horth b'
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact horth a'
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hu.2 fun hEq ↦ hab (congrArg Fin.castSucc hEq)

private lemma isNormalEquipartition_one_of_forall_bisect {d m k : ℕ}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {u : Fin k → EuclideanSpace ℝ (Fin d)} {c : Fin k → ℝ}
    (hc : ∀ (i : Fin k) (r : Fin m),
      2 * μ r {x | c i < inner ℝ (u i) x} = μ r Set.univ ∧
        2 * μ r {x | inner ℝ (u i) x < c i} = μ r Set.univ) :
    IsNormalEquipartition 1 u c μ := by
  rw [isNormalEquipartition_def]
  intro r I hI ε
  rw [pow_one]
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hI
  let idx₀ : ({i₀} : Finset (Fin k)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hsingleton : ∀ (b : Bool) (_ : ε idx₀ = b),
      EuclideanSpace.openOrthant u c {i₀} ε =
        {x | if b then c i₀ < inner ℝ (u i₀) x else inner ℝ (u i₀) x < c i₀} := fun b hε ↦ by
    ext x
    rw [EuclideanSpace.mem_openOrthant_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ hε ▸ hx idx₀, fun hx j ↦ ?_⟩
    have hj : j = idx₀ := Subtype.ext (Finset.mem_singleton.mp j.2)
    rw [hj, hε]; exact hx
  cases hε : ε idx₀
  · rw [hsingleton false hε]; exact (hc i₀ r).2
  · rw [hsingleton true hε]; exact (hc i₀ r).1

/-- **Recursive Orthogonal Bisection Equipartitions**: whenever `k ≤ d` and `m + k - 1 ≤ d`,
dimension `d` admits orthogonal `(k, 1)`-equipartitions of any `m` finite hyperplane-null Borel
measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem MeasureTheory.admitsOrthogonalEquipartition_of_add_le {d m k : ℕ}
    (hkd : k ≤ d) (hmk : m + k - 1 ≤ d) :
    AdmitsOrthogonalEquipartition d m k 1 := by
  rw [admitsOrthogonalEquipartition_def]
  intro μ hfin hnull
  have : ∀ r, IsFiniteMeasure (μ r) := hfin
  have hrec : ∀ j : ℕ, j ≤ k →
      ∃ (u : Fin j → EuclideanSpace ℝ (Fin d)) (c : Fin j → ℝ),
        Orthonormal ℝ u ∧ ∀ (i : Fin j) (r : Fin m),
          2 * μ r {x | c i < inner ℝ (u i) x} = μ r Set.univ ∧
            2 * μ r {x | inner ℝ (u i) x < c i} = μ r Set.univ := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun i ↦ i.elim0⟩
    | succ j ih =>
      obtain ⟨u, c, hu, hc⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨w, cNew, hw, horth, hbis⟩ :=
        exists_hyperplane_bisect_subspace (by omega) (by omega) hu μ hnull
      refine ⟨Fin.snoc u w, Fin.snoc c cNew, orthonormal_snoc hu hw horth, fun i r ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [Fin.snoc_last] using hbis r
      · simpa [Fin.snoc_castSucc] using hc i' r
  obtain ⟨u, c, hu, hc⟩ := hrec k le_rfl
  exact (exists_isOrthogonalEquipartition_iff μ).mpr
    ⟨u, c, hu, isNormalEquipartition_one_of_forall_bisect hc⟩

private lemma openOrthant_snoc_univ {d j : ℕ}
    (u : Fin j → EuclideanSpace ℝ (Fin d)) (c : Fin j → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (cNew : ℝ)
    (δ : ↥(Finset.univ : Finset (Fin (j + 1))) → Bool) :
    EuclideanSpace.openOrthant (Fin.snoc u w) (Fin.snoc c cNew) Finset.univ δ =
      {x | if δ ⟨Fin.last j, Finset.mem_univ _⟩
          then cNew < inner ℝ w x else inner ℝ w x < cNew} ∩
        EuclideanSpace.openOrthant u c Finset.univ
          (fun i : ↥(Finset.univ : Finset (Fin j)) ↦
            δ ⟨i.1.castSucc, Finset.mem_univ _⟩) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, EuclideanSpace.mem_openOrthant_iff]
  constructor
  · intro hx
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa [Fin.snoc_last] using hx ⟨Fin.last j, Finset.mem_univ _⟩
    · simpa [Fin.snoc_castSucc] using hx ⟨i.1.castSucc, Finset.mem_univ _⟩
  · rintro ⟨hlast, hinit⟩ ⟨i, _⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simpa [Fin.snoc_castSucc] using hinit ⟨i', Finset.mem_univ _⟩
    · simpa [Fin.snoc_last] using hlast

private lemma isNormalEquipartition_le {d m k n : ℕ} (hnk : n ≤ k)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ r, IsFiniteMeasure (μ r)] (hμ : ∀ r, IsHyperplaneNull (μ r))
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : ∀ i, ‖u i‖ = 1) {c : Fin k → ℝ}
    (hk : IsNormalEquipartition k u c μ) :
    IsNormalEquipartition n u c μ := by
  rw [isNormalEquipartition_iff_walshMoment_eq_zero hμ hu hnk]
  have hwk := (isNormalEquipartition_iff_walshMoment_eq_zero hμ hu le_rfl).mp hk
  exact fun r I hI1 hIn ↦ hwk r I hI1 (hIn.trans hnk)

/-- **Inductive Orthogonal $(k, n)$-Equipartition Theorem**: whenever `n ≤ k` and
`m * 2 ^ k + k ≤ d`, dimension `d` admits orthogonal `(k, n)`-equipartitions of any `m` finite
hyperplane-null Borel measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem MeasureTheory.admitsOrthogonalEquipartition_of_two_pow_mul_add_le {d m k n : ℕ}
    (hnk : n ≤ k) (hm : m * 2 ^ k + k ≤ d) :
    AdmitsOrthogonalEquipartition d m k n := by
  rw [admitsOrthogonalEquipartition_def]
  intro μ hfin hnull
  have : ∀ r, IsFiniteMeasure (μ r) := hfin
  have hrec : ∀ j : ℕ, j ≤ k →
      ∃ (u : Fin j → EuclideanSpace ℝ (Fin d)) (c : Fin j → ℝ),
        Orthonormal ℝ u ∧ ∀ (r : Fin m) (ε : ↥(Finset.univ : Finset (Fin j)) → Bool),
          (2 : ENNReal) ^ j * μ r (EuclideanSpace.openOrthant u c Finset.univ ε) =
            μ r Set.univ := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, fun r ε ↦ ?_⟩
      have huniv : EuclideanSpace.openOrthant (d := d) Fin.elim0 Fin.elim0 Finset.univ ε =
          Set.univ := by
        ext x; simp only [EuclideanSpace.mem_openOrthant_iff, Set.mem_univ, iff_true]
        intro i; exact i.1.elim0
      rw [huniv, pow_zero, one_mul]
    | succ j ih =>
      obtain ⟨u, c, hu, horth⟩ := ih (Nat.le_of_succ_le hj)
      have hpow : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_succ_le hj)
      have hMj : m * 2 ^ j ≤ d - j := by
        have hmul : m * 2 ^ j ≤ m * 2 ^ k := Nat.mul_le_mul_left m hpow; omega
      let idxEquiv : (Fin m × (↥(Finset.univ : Finset (Fin j)) → Bool)) ≃ Fin (m * 2 ^ j) :=
        Fintype.equivFinOfCardEq (by simp)
      let ν : Fin (m * 2 ^ j) → Measure (EuclideanSpace ℝ (Fin d)) := fun idx ↦
        (μ (idxEquiv.symm idx).1).restrict
          (EuclideanSpace.openOrthant u c Finset.univ (idxEquiv.symm idx).2)
      have hν_fin : ∀ idx, IsFiniteMeasure (ν idx) := fun idx ↦ by dsimp only [ν]; infer_instance
      have hν_null : ∀ idx, IsHyperplaneNull (ν idx) := fun idx H hH ↦
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans
          (hnull (idxEquiv.symm idx).1 H hH).le)
      obtain ⟨w, cNew, hw, hw_orth, hbis⟩ :=
        exists_hyperplane_bisect_subspace (by omega) hMj hu ν hν_null
      refine ⟨Fin.snoc u w, Fin.snoc c cNew, orthonormal_snoc hu hw hw_orth, fun r δ ↦ ?_⟩
      let ε : ↥(Finset.univ : Finset (Fin j)) → Bool := fun i ↦
        δ ⟨i.1.castSucc, Finset.mem_univ _⟩
      let idx := idxEquiv (r, ε)
      have hidx_eq : idxEquiv.symm idx = (r, ε) := Equiv.symm_apply_apply idxEquiv (r, ε)
      have horth_meas := EuclideanSpace.measurableSet_openOrthant u c Finset.univ ε
      have hsplit := openOrthant_snoc_univ u c w cNew δ
      have hbis_idx := hbis idx
      have hν_set : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
          ν idx s = μ r (s ∩ EuclideanSpace.openOrthant u c Finset.univ ε) := fun s ↦ by
        dsimp only [ν]; rw [hidx_eq, Measure.restrict_apply' horth_meas]
      simp only [hν_set, Set.univ_inter] at hbis_idx
      have hhalf : 2 * μ r (EuclideanSpace.openOrthant (Fin.snoc u w) (Fin.snoc c cNew)
          Finset.univ δ) = μ r (EuclideanSpace.openOrthant u c Finset.univ ε) := by
        rw [hsplit]
        cases hlast : δ ⟨Fin.last j, Finset.mem_univ _⟩
        · simpa [hlast] using hbis_idx.2
        · simpa [hlast] using hbis_idx.1
      rw [pow_succ, mul_assoc, hhalf, horth r ε]
  obtain ⟨u, c, hu, hfull⟩ := hrec k le_rfl
  have hk_eq : IsNormalEquipartition k u c μ := by
    rw [isNormalEquipartition_def]
    intro r I hI ε
    have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    subst hIu
    exact hfull r ε
  exact (exists_isOrthogonalEquipartition_iff μ).mpr
    ⟨u, c, hu, isNormalEquipartition_le hnk hnull hu.1 hk_eq⟩

/-! ### 5. Unconditional Dimension Bounds and Geometric Corollaries -/

/-- When `m = 0` and `k ≤ d`, dimension `d` admits orthogonal `(k, n)`-equipartitions for every
`n : ℕ`. -/
theorem MeasureTheory.admitsOrthogonalEquipartition_zero_measures {d k n : ℕ} (hkd : k ≤ d) :
    AdmitsOrthogonalEquipartition d 0 k n := by
  rw [admitsOrthogonalEquipartition_def]
  intro μ _ _
  let u : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hkd i) (1 : ℝ)
  have hu : Orthonormal ℝ u :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp _ (Fin.castLE_injective hkd)
  exact (exists_isOrthogonalEquipartition_iff μ).mpr ⟨u, fun _ ↦ 0, hu, fun r ↦ r.elim0⟩

/-- Unconditional upper bound $\Delta^*(m, k, 1) \le m + k - 1$ for `1 ≤ m` and `1 ≤ k`. -/
theorem MeasureTheory.orthEquipartitionDim_le_add {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    orthEquipartitionDim m k 1 ≤ m + k - 1 := by
  rw [orthEquipartitionDim_def]
  exact Nat.sInf_le (admitsOrthogonalEquipartition_of_add_le (by omega) le_rfl)

/-- Unconditional upper bound $\Delta^*(m, k, n) \le m \cdot 2^k + k$ for all `n ≤ k`. -/
theorem MeasureTheory.orthEquipartitionDim_le_two_pow_mul_add {m k n : ℕ} (hnk : n ≤ k) :
    orthEquipartitionDim m k n ≤ m * 2 ^ k + k := by
  rw [orthEquipartitionDim_def]
  exact Nat.sInf_le (admitsOrthogonalEquipartition_of_two_pow_mul_add_le hnk le_rfl)

/-- **Geometric Ham Sandwich Theorem for Finite-Volume Sets**: for `1 ≤ d` and `m ≤ d`, any `m`
subsets `S r` of `EuclideanSpace ℝ (Fin d)` of finite Lebesgue measure admit an affine hyperplane
simultaneously bisecting every `S r` by volume. -/
theorem MeasureTheory.exists_hyperplane_bisect_volume_restrict {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d)
    {S : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hS : ∀ r, volume (S r) ≠ ⊤) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖u‖ = 1 ∧
      ∀ r : Fin m, 2 * volume ({x | c < inner ℝ u x} ∩ S r) = volume (S r) ∧
        2 * volume ({x | inner ℝ u x < c} ∩ S r) = volume (S r) := by
  let μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)) := fun r ↦ volume.restrict (S r)
  have hfin : ∀ r, IsFiniteMeasure (μ r) := fun r ↦
    ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ, lt_top_iff_ne_top] using hS r⟩
  have hnull : ∀ r, IsHyperplaneNull (μ r) := fun r ↦
    IsHyperplaneNull.of_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨u, c, hu, hbis⟩ := exists_hyperplane_bisect_fin hd hm μ hnull
  refine ⟨u, c, hu, fun r ↦ ?_⟩
  have hgt_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | c < inner ℝ u x} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hlt_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | inner ℝ u x < c} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  simpa [μ, Measure.restrict_apply hgt_meas, Measure.restrict_apply hlt_meas,
    Measure.restrict_apply MeasurableSet.univ] using hbis r

end PaperLib
