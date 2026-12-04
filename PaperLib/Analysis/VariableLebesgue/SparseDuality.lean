/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.SparseCorona

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Sparse Linearization Duality, Shifted Dyadic Cubes, and Conjugate Class-$\mathscr{B}$ Invariance

Establishes Diening's conjugate maximal-boundedness theorem ($p \in \mathscr{B}(\mathbb{R}^n)
\implies p' \in \mathscr{B}(\mathbb{R}^n)$) under standard Lean axioms by combining the uniform
$L^{p(\cdot)}$ sparse corona bound from `PaperLib.Analysis.VariableLebesgue.SparseCorona` with
Calderón–Zygmund dyadic sparse linearization, Young–Hölder norming duality, and $6^n$
ternary-shifted dyadic grids:

1. **Bounded-depth dyadic maximal operator and sparse domination**:
   defines `dyadicMaximalTrunc Q₀ K g`, constructs $\frac{1}{2}$-sparse principal stopping cubes
   dominating `dyadicMaximalTrunc Q₀ K g` up to factor $2$, and transfers the $L^{p(\cdot)}$ sparse
   operator bound by norming duality to a uniform $L^{p'(\cdot)}(\mathbb{R}^n)$ estimate.
2. **Ternary-shifted dyadic grids and global maximal boundedness**:
   introduces $6^n$ shifted root cubes `shiftedRootCube N α m` at scale $L_N = 4^{N+1}$, proves
   exact dyadic tree nesting across scales $N \mapsto N + 1$, covers arbitrary Euclidean cubes by
   comparable shifted dyadic cells, and passes to the limit by monotone convergence to obtain
   `memClassB_conjExponent_of_memClassB`.

## Main declarations

- `MeasureTheory.VariableLebesgue.dyadicMaximalTrunc`
- `MeasureTheory.VariableLebesgue.varLpNormENNReal_dyadicMaximalTrunc_le_of_bdd`
- `MeasureTheory.VariableLebesgue.shiftedRootCube`
- `MeasureTheory.VariableLebesgue.memClassB_conjExponent_of_memClassB`
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Bounded-depth dyadic maximal operator and sparse duality on $L^{p'(\cdot)}$ -/

section DyadicDuality

variable {n : ℕ}

/-- Bounded-depth dyadic maximal operator up to generation `K` on `Q₀.toIco`. -/
noncomputable def dyadicMaximalTrunc (Q₀ : AxisCube n) (K : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ α : DyadicNode n K,
    (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) g) x

/-- Definitional unfolding of `dyadicMaximalTrunc`. -/
lemma dyadicMaximalTrunc_def (Q₀ : AxisCube n) (K : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    dyadicMaximalTrunc Q₀ K g x =
      ⨆ α : DyadicNode n K,
        (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) g) x := rfl

lemma measurable_dyadicMaximalTrunc (Q₀ : AxisCube n) (K : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Measurable (dyadicMaximalTrunc Q₀ K g) :=
  Measurable.iSup fun α ↦ measurable_const.indicator (measurableSet_nodeCell Q₀ α)

lemma dyadicMaximalTrunc_eq_zero_of_notMem (Q₀ : AxisCube n) (K : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Q₀.toIco) :
    dyadicMaximalTrunc Q₀ K g x = 0 := by
  rw [dyadicMaximalTrunc_def]
  refine le_antisymm (iSup_le fun α ↦ ?_) zero_le
  have hxα : x ∉ nodeCell Q₀ α := fun h ↦ hx (Q₀.dyadicSubcube_toIco_subset (α.1 : ℕ) α.2 h)
  rw [Set.indicator_of_notMem hxα]

lemma dyadicMaximalTrunc_le_const (Q₀ : AxisCube n) (K : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    dyadicMaximalTrunc Q₀ K g x ≤ c := by
  rw [dyadicMaximalTrunc_def]
  refine iSup_le fun α ↦ ?_
  by_cases hx : x ∈ nodeCell Q₀ α
  · rw [Set.indicator_of_mem hx]
    exact (cubeAverageENNReal_mono (nodeCube Q₀ α) fun y _ ↦ hg y).trans_eq
      (cubeAverageENNReal_const (nodeCube Q₀ α) c)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

lemma cubeAverageENNReal_le_dyadicMaximalTrunc (Q₀ : AxisCube n) {K : ℕ}
    (α : DyadicNode n K) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nodeCell Q₀ α) :
    cubeAverageENNReal (nodeCube Q₀ α) g ≤ dyadicMaximalTrunc Q₀ K g x :=
  le_iSup_of_le α (by rw [Set.indicator_of_mem hx])

/-- Calderón–Zygmund $\frac{1}{2}$-sparse domination of `dyadicMaximalTrunc Q₀ K g` for bounded
functions `g`. -/
private lemma dyadicMaximalTrunc_sparse_domination (Q₀ : AxisCube n) (K : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {B : ℝ} (hg_bdd : ∀ y, g y ≤ ENNReal.ofReal B) :
    ∃ (S : Finset (DyadicNode n K)) (E : DyadicNode n K → Set (EuclideanSpace ℝ (Fin n))),
      (∀ q ∈ S, MeasurableSet (E q)) ∧
      (∀ q ∈ S, E q ⊆ nodeCell Q₀ q) ∧
      (∀ q ∈ S, volume (nodeCell Q₀ q) ≤ 2 * volume (E q)) ∧
      (S : Set (DyadicNode n K)).PairwiseDisjoint E ∧
      ∀ x, dyadicMaximalTrunc Q₀ K g x ≤
        2 * ∑ q ∈ S,
          (nodeCell Q₀ q).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x := by
  classical
  have havg_nt : ∀ α : DyadicNode n K, cubeAverageENNReal (nodeCube Q₀ α) g ≠ ⊤ := fun α ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      (cubeAverageENNReal_mono (nodeCube Q₀ α) fun y _ ↦ hg_bdd y).trans_eq
        (cubeAverageENNReal_const (nodeCube Q₀ α) _)
  let gAvg (α : DyadicNode n K) : ℝ := (cubeAverageENNReal (nodeCube Q₀ α) g).toReal
  let Tpos : Finset (DyadicNode n K) := Finset.univ.filter (fun α ↦ 0 < gAvg α)
  have hgAvg_pos : ∀ α ∈ Tpos, 0 < gAvg α := fun _ hα ↦ (Finset.mem_filter.mp hα).2
  have hgAvg_nn : ∀ α ∈ Tpos, 0 ≤ gAvg α := fun α hα ↦ (hgAvg_pos α hα).le
  let π := principalAnc Tpos gAvg
  let S : Finset (DyadicNode n K) := Tpos.filter (fun q ↦ π q = q)
  let DescS (q : DyadicNode n K) : Finset (DyadicNode n K) := S.filter (fun p' ↦ NodeLT p' q)
  let MaxChild (q : DyadicNode n K) : Finset (DyadicNode n K) :=
    (DescS q).filter (fun p' ↦ ∀ r ∈ DescS q, ¬ NodeLT p' r)
  let Bad (q : DyadicNode n K) : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ p' ∈ MaxChild q, nodeCell Q₀ p'
  let E (q : DyadicNode n K) : Set (EuclideanSpace ℝ (Fin n)) := nodeCell Q₀ q \ Bad q
  have hBad_meas : ∀ q, MeasurableSet (Bad q) := fun q ↦
    (MaxChild q).measurableSet_biUnion fun p' _ ↦ measurableSet_nodeCell Q₀ p'
  have hBad_sub : ∀ q, Bad q ⊆ nodeCell Q₀ q := by
    intro q x hx
    simp only [Bad, mem_iUnion, exists_prop] at hx
    obtain ⟨p', hp', hxp'⟩ := hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2.1.nodeCell_subset Q₀ hxp'
  have hdisj_E : (S : Set (DyadicNode n K)).PairwiseDisjoint E := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hnon
    obtain ⟨x, ⟨hx₁D, hx₁B⟩, ⟨hx₂D, hx₂B⟩⟩ := Set.nonempty_iff_ne_empty.mpr hnon
    have hcontra : ∀ {a b : DyadicNode n K}, a ∈ S → b ∈ S → a ≠ b →
        x ∈ nodeCell Q₀ a → x ∈ nodeCell Q₀ b → x ∉ Bad b → (b.1 : ℕ) ≤ (a.1 : ℕ) → False := by
      intro a b ha hb hab hxa hxb hnotB hle
      have hlt_ab : NodeLT a b := by
        rcases nodeLE_iff_le_or_lt.mp (nodeLE_of_nonempty_inter ⟨x, hxa, hxb⟩ hle) with rfl | hlt
        · exact absurd rfl hab
        · exact hlt
      let cand := (DescS b).filter (fun r ↦ NodeLE a r)
      have hcand_ne : cand.Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, hlt_ab⟩, NodeLE.refl a⟩⟩
      obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := cand.exists_min_image (fun r ↦ (r.1 : ℕ)) hcand_ne
      obtain ⟨hr₀D, hle_ar₀⟩ := Finset.mem_filter.mp hr₀_mem
      have hr₀_mc : r₀ ∈ MaxChild b := Finset.mem_filter.mpr ⟨hr₀D, fun r hr hlt_r₀r ↦ by
        have hr_cand : r ∈ cand := Finset.mem_filter.mpr ⟨hr, hle_ar₀.trans hlt_r₀r.1⟩
        exact Nat.not_le_of_gt hlt_r₀r.2 (hr₀_min r hr_cand)⟩
      exact hnotB (by
        simp only [Bad, mem_iUnion, exists_prop]
        exact ⟨r₀, hr₀_mc, hle_ar₀.nodeCell_subset Q₀ hxa⟩)
    rcases le_total (q₂.1 : ℕ) (q₁.1 : ℕ) with hle | hle
    · exact hcontra hq₁ hq₂ hne hx₁D hx₂D hx₂B hle
    · exact hcontra hq₂ hq₁ hne.symm hx₂D hx₁D hx₁B hle
  have hvol_E : ∀ q ∈ S, volume (nodeCell Q₀ q) ≤ 2 * volume (E q) := by
    intro q hq
    obtain ⟨hqT, hπq⟩ := Finset.mem_filter.mp hq
    have hq_pos : 0 < gAvg q := hgAvg_pos q hqT
    have hmc_disj : (MaxChild q : Set (DyadicNode n K)).PairwiseDisjoint (nodeCell Q₀) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      by_contra hnon
      have hinter := Set.nonempty_iff_ne_empty.mpr hnon
      rcases le_total (p₂.1 : ℕ) (p₁.1 : ℕ) with hle | hle
      · rcases nodeLE_iff_le_or_lt.mp (nodeLE_of_nonempty_inter hinter hle) with rfl | hlt
        · exact hne rfl
        · exact (Finset.mem_filter.mp hp₁).2 p₂ (Finset.mem_filter.mp hp₂).1 hlt
      · rcases nodeLE_iff_le_or_lt.mp
          (nodeLE_of_nonempty_inter (Set.inter_comm _ _ ▸ hinter) hle) with rfl | hlt
        · exact hne rfl
        · exact (Finset.mem_filter.mp hp₂).2 p₁ (Finset.mem_filter.mp hp₁).1 hlt
    have hcell_int : ∀ α : DyadicNode n K,
        ∫⁻ y in nodeCell Q₀ α, g y = ENNReal.ofReal (gAvg α) * volume (nodeCell Q₀ α) := fun α ↦ by
      rw [nodeCell_def, (nodeCube Q₀ α).setLIntegral_toIco, (nodeCube Q₀ α).measure_toIco,
        ENNReal.ofReal_toReal (havg_nt α), cubeAverageENNReal_def, mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (nodeCube Q₀ α).volume_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    have hBad_int : ENNReal.ofReal (2 * gAvg q) * volume (Bad q) ≤
        ENNReal.ofReal (gAvg q) * volume (nodeCell Q₀ q) := by
      calc ENNReal.ofReal (2 * gAvg q) * volume (Bad q)
          = ∑ p' ∈ MaxChild q, ENNReal.ofReal (2 * gAvg q) * volume (nodeCell Q₀ p') := by
            dsimp only [Bad]
            rw [measure_biUnion_finset hmc_disj (fun p' _ ↦ measurableSet_nodeCell Q₀ p'),
              Finset.mul_sum]
        _ ≤ ∑ p' ∈ MaxChild q, ∫⁻ y in nodeCell Q₀ p', g y := by
            refine Finset.sum_le_sum fun p' hp' ↦ ?_
            obtain ⟨hp'D, _⟩ := Finset.mem_filter.mp hp'
            obtain ⟨hp'S, hlt_p'q⟩ := Finset.mem_filter.mp hp'D
            obtain ⟨hp'T, hπp'⟩ := Finset.mem_filter.mp hp'S
            have hjump := principalAnc_lacunary hgAvg_pos hp'T hπp' hqT hπq hlt_p'q
            rw [hcell_int p']
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hjump.le) _
        _ = ∫⁻ y in Bad q, g y :=
            (lintegral_biUnion_finset hmc_disj (fun p' _ ↦ measurableSet_nodeCell Q₀ p') g).symm
        _ ≤ ∫⁻ y in nodeCell Q₀ q, g y :=
            lintegral_mono' (Measure.restrict_mono (hBad_sub q) le_rfl) le_rfl
        _ = ENNReal.ofReal (gAvg q) * volume (nodeCell Q₀ q) := hcell_int q
    have hD_nt : volume (nodeCell Q₀ q) ≠ ⊤ := (nodeCube Q₀ q).measure_toIco_ne_top
    have hB_nt : volume (Bad q) ≠ ⊤ := ne_top_of_le_ne_top hD_nt (measure_mono (hBad_sub q))
    have hE_nt : volume (E q) ≠ ⊤ := ne_top_of_le_ne_top hD_nt (measure_mono Set.sdiff_subset)
    have htr_bad := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_nt) hBad_int
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * gAvg q),
      ENNReal.toReal_ofReal hq_pos.le] at htr_bad
    have h2bad : 2 * (volume (Bad q)).toReal ≤ (volume (nodeCell Q₀ q)).toReal := by
      nlinarith
    have hsdiff : volume (E q) = volume (nodeCell Q₀ q) - volume (Bad q) :=
      measure_sdiff (hBad_sub q) (hBad_meas q).nullMeasurableSet hB_nt
    have htr_E : (volume (E q)).toReal =
        (volume (nodeCell Q₀ q)).toReal - (volume (Bad q)).toReal := by
      rw [hsdiff, ENNReal.toReal_sub_of_le (measure_mono (hBad_sub q)) hD_nt]
    calc volume (nodeCell Q₀ q)
        = ENNReal.ofReal (volume (nodeCell Q₀ q)).toReal := (ENNReal.ofReal_toReal hD_nt).symm
      _ ≤ ENNReal.ofReal (2 * (volume (E q)).toReal) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * volume (E q) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hE_nt]
  refine ⟨S, E, fun q _ ↦ (measurableSet_nodeCell Q₀ q).diff (hBad_meas q),
    fun _ _ ↦ Set.sdiff_subset, hvol_E, hdisj_E, fun x ↦ ?_⟩
  rw [dyadicMaximalTrunc_def]
  refine iSup_le fun α ↦ ?_
  by_cases hx : x ∈ nodeCell Q₀ α
  · rw [Set.indicator_of_mem hx]
    by_cases hpos : 0 < gAvg α
    · have hαT : α ∈ Tpos := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hpos⟩
      obtain ⟨hqT, hπq, hle_αq, havg_le⟩ := principalAnc_props hgAvg_nn hαT
      have hqS : π α ∈ S := Finset.mem_filter.mpr ⟨hqT, hπq⟩
      have hxq : x ∈ nodeCell Q₀ (π α) := hle_αq.nodeCell_subset Q₀ hx
      calc cubeAverageENNReal (nodeCube Q₀ α) g
          = ENNReal.ofReal (gAvg α) := (ENNReal.ofReal_toReal (havg_nt α)).symm
        _ ≤ ENNReal.ofReal (2 * gAvg (π α)) := ENNReal.ofReal_le_ofReal havg_le
        _ = 2 * cubeAverageENNReal (nodeCube Q₀ (π α)) g := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_toReal (havg_nt (π α))]
        _ = 2 * (nodeCell Q₀ (π α)).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ (π α)) g) x := by
            rw [Set.indicator_of_mem hxq]
        _ ≤ 2 * ∑ q ∈ S, (nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x :=
            mul_le_mul_right (Finset.single_le_sum
              (f := fun q ↦ (nodeCell Q₀ q).indicator
                (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x)
              (fun _ _ ↦ zero_le) hqS) 2
    · have h0 : cubeAverageENNReal (nodeCube Q₀ α) g = 0 := by
        have htr0 : gAvg α = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_toReal (havg_nt α)]
        change ENNReal.ofReal (gAvg α) = 0
        rw [htr0, ENNReal.ofReal_zero]
      rw [h0]; exact zero_le
  · rw [Set.indicator_of_notMem hx]; exact zero_le

private lemma lintegral_sum_finset {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : ∀ i ∈ s, Measurable (u i)) :
    ∫⁻ x, ∑ i ∈ s, u i x = ∑ i ∈ s, ∫⁻ x, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hu a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

/-- Uniform $L^{p'(\cdot)}$ bound for `dyadicMaximalTrunc Q₀ K g` on bounded measurable `g`,
transferred by Young–Hölder norming duality from the $L^{p(\cdot)}$ sparse corona bound. -/
theorem varLpNormENNReal_dyadicMaximalTrunc_le_of_bdd {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : MemP p) {C_sp : ℝ} (hC_sp : 0 < C_sp)
    (hsparse : ∀ (Q₀ : AxisCube n) (K : ℕ) (S : Finset (DyadicNode n K))
      (E : DyadicNode n K → Set (EuclideanSpace ℝ (Fin n))),
      (∀ α ∈ S, MeasurableSet (E α)) →
      (∀ α ∈ S, E α ⊆ nodeCell Q₀ α) →
      (∀ α ∈ S, volume (nodeCell Q₀ α) ≤ 2 * volume (E α)) →
      (S : Set (DyadicNode n K)).PairwiseDisjoint E →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable f →
        varLpNormENNReal p Set.univ f < ⊤ →
        varLpNormENNReal p Set.univ
          (fun x ↦ ∑ α ∈ S,
            (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) f) x) ≤
          ENNReal.ofReal C_sp * varLpNormENNReal p Set.univ f)
    (Q₀ : AxisCube n) (K : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ y, g y ≤ ENNReal.ofReal B) :
    varLpNormENNReal (conjExponent p) Set.univ (dyadicMaximalTrunc Q₀ K g) ≤
      ENNReal.ofReal (8 * C_sp) * varLpNormENNReal (conjExponent p) Set.univ g := by
  let H := dyadicMaximalTrunc Q₀ K g
  by_cases hgt : varLpNormENNReal (conjExponent p) Set.univ g = ⊤
  · rw [hgt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hg_fin : varLpNormENNReal (conjExponent p) Set.univ g < ⊤ := lt_top_iff_ne_top.mpr hgt
  by_cases hH0 : varLpNormENNReal (conjExponent p) Set.univ H = 0
  · rw [hH0]; exact zero_le
  have hH_pos : 0 < varLpNormENNReal (conjExponent p) Set.univ H := pos_iff_ne_zero.mpr hH0
  obtain ⟨f, hf_meas, hf_norm, hpair⟩ := exists_norming_varLpNormENNReal_conj hp Q₀
    (measurable_dyadicMaximalTrunc Q₀ K g)
    (fun _ hx ↦ dyadicMaximalTrunc_eq_zero_of_notMem Q₀ K g hx)
    (dyadicMaximalTrunc_le_const Q₀ K hg_bdd) hH_pos
  have hf_fin : varLpNormENNReal p Set.univ f < ⊤ := hf_norm.trans_lt ENNReal.one_lt_top
  obtain ⟨S, E, hE_meas, hE_sub, hE_vol, hE_disj, hdom⟩ :=
    dyadicMaximalTrunc_sparse_domination Q₀ K hg_bdd
  let Tf (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∑ q ∈ S, (nodeCell Q₀ q).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) f) y
  have hTf_meas : Measurable Tf :=
    Finset.measurable_sum S fun q _ ↦ measurable_const.indicator (measurableSet_nodeCell Q₀ q)
  have hTf_norm : varLpNormENNReal p Set.univ Tf ≤ ENNReal.ofReal C_sp := by
    calc varLpNormENNReal p Set.univ Tf
        ≤ ENNReal.ofReal C_sp * varLpNormENNReal p Set.univ f :=
          hsparse Q₀ K S E hE_meas hE_sub hE_vol hE_disj f hf_meas hf_fin
      _ ≤ ENNReal.ofReal C_sp * 1 := mul_le_mul_right hf_norm _
      _ = ENNReal.ofReal C_sp := mul_one _
  have hTf_fin : varLpNormENNReal p Set.univ Tf < ⊤ :=
    hTf_norm.trans_lt ENNReal.ofReal_lt_top
  have hsymm : ∀ q : DyadicNode n K,
      ∫⁻ x, (nodeCell Q₀ q).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x =
      ∫⁻ y, g y * (nodeCell Q₀ q).indicator
        (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) f) y := fun q ↦ by
    have hm := measurableSet_nodeCell Q₀ q
    have hl : (fun x ↦ (nodeCell Q₀ q).indicator
          (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x) =
        (nodeCell Q₀ q).indicator (fun x ↦ cubeAverageENNReal (nodeCube Q₀ q) g * f x) := by
      ext x; by_cases hx : x ∈ nodeCell Q₀ q <;> simp [hx]
    have hr : (fun y ↦ g y * (nodeCell Q₀ q).indicator
          (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) f) y) =
        (nodeCell Q₀ q).indicator (fun y ↦ g y * cubeAverageENNReal (nodeCube Q₀ q) f) := by
      ext y; by_cases hy : y ∈ nodeCell Q₀ q <;> simp [hy]
    rw [hl, hr, lintegral_indicator hm, lintegral_indicator hm,
      lintegral_const_mul _ hf_meas, lintegral_mul_const _ hg_meas,
      cubeAverageENNReal_def, cubeAverageENNReal_def,
      ← (nodeCube Q₀ q).setLIntegral_toIco, ← (nodeCube Q₀ q).setLIntegral_toIco]
    change ((ENNReal.ofReal (nodeCube Q₀ q).volume)⁻¹ * ∫⁻ y in nodeCell Q₀ q, g y) *
        ∫⁻ x in nodeCell Q₀ q, f x =
      (∫⁻ y in nodeCell Q₀ q, g y) *
        ((ENNReal.ofReal (nodeCube Q₀ q).volume)⁻¹ * ∫⁻ x in nodeCell Q₀ q, f x)
    ac_rfl
  have hint_dom : ∫⁻ x, H x * f x ≤ 2 * ∫⁻ y, g y * Tf y := by
    calc ∫⁻ x, H x * f x
        ≤ ∫⁻ x, (2 * ∑ q ∈ S, (nodeCell Q₀ q).indicator
            (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x) * f x :=
          lintegral_mono fun x ↦ mul_le_mul_left (hdom x) (f x)
      _ = 2 * ∫⁻ x, ∑ q ∈ S,
            ((nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x) := by
          have hexp : ∀ x, (2 * ∑ q ∈ S, (nodeCell Q₀ q).indicator
                (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x) * f x =
              2 * ∑ q ∈ S, ((nodeCell Q₀ q).indicator
                (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x) := fun x ↦ by
            rw [mul_assoc, Finset.sum_mul]
          simp_rw [hexp]
          exact lintegral_const_mul 2 (Finset.measurable_sum S fun q _ ↦
            (measurable_const.indicator (measurableSet_nodeCell Q₀ q)).mul hf_meas)
      _ = 2 * ∑ q ∈ S, ∫⁻ x,
            ((nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x) := by
          rw [lintegral_sum_finset S
            (u := fun q x ↦ (nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) g) x * f x)
            fun q _ ↦ (measurable_const.indicator (measurableSet_nodeCell Q₀ q)).mul hf_meas]
      _ = 2 * ∑ q ∈ S, ∫⁻ y,
            g y * (nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) f) y := by
          simp_rw [hsymm]
      _ = 2 * ∫⁻ y, g y * Tf y := by
          rw [← lintegral_sum_finset S
            (u := fun q y ↦ g y * (nodeCell Q₀ q).indicator
              (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ q) f) y)
            fun q _ ↦ hg_meas.mul (measurable_const.indicator (measurableSet_nodeCell Q₀ q))]
          congr 1; refine lintegral_congr fun y ↦ (Finset.mul_sum _ _ _).symm
  have hhalf : 2⁻¹ * varLpNormENNReal (conjExponent p) Set.univ H ≤
      ENNReal.ofReal (4 * C_sp) * varLpNormENNReal (conjExponent p) Set.univ g := by
    calc 2⁻¹ * varLpNormENNReal (conjExponent p) Set.univ H
        ≤ ∫⁻ x, H x * f x := hpair
      _ ≤ 2 * ∫⁻ y, g y * Tf y := hint_dom
      _ ≤ 2 * (2 * varLpNormENNReal (conjExponent p) Set.univ g *
            varLpNormENNReal p Set.univ Tf) :=
          mul_le_mul_right
            (lintegral_mul_le_two_mul_varLpNormENNReal hp hg_meas hTf_meas hg_fin hTf_fin) 2
      _ ≤ 2 * (2 * varLpNormENNReal (conjExponent p) Set.univ g * ENNReal.ofReal C_sp) :=
          mul_le_mul_right (mul_le_mul_right hTf_norm _) 2
      _ = ENNReal.ofReal (4 * C_sp) * varLpNormENNReal (conjExponent p) Set.univ g := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          calc ENNReal.ofReal 2 *
                (ENNReal.ofReal 2 * varLpNormENNReal (conjExponent p) Set.univ g *
                  ENNReal.ofReal C_sp)
              = (ENNReal.ofReal 2 * (ENNReal.ofReal 2 * ENNReal.ofReal C_sp)) *
                  varLpNormENNReal (conjExponent p) Set.univ g := by ac_rfl
            _ = ENNReal.ofReal (4 * C_sp) * varLpNormENNReal (conjExponent p) Set.univ g := by
                rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two]
                congr 2; ring
  have hmul2 := mul_le_mul_right hhalf 2
  rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hmul2
  refine hmul2.trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
    ← ENNReal.ofReal_mul zero_le_two]
  congr 2; ring

end DyadicDuality

/-! ### $6^n$ ternary-shifted root cubes, tree nesting, and global $p' \in \mathscr{B}$ -/

section ShiftedDyadicReduction

/-- Scale-$N$ root side length $L_N = 4^{N+1}$. -/
def scaleL (N : ℕ) : ℝ := (4 : ℝ) ^ (N + 1)

@[simp]
lemma scaleL_zero : scaleL 0 = 4 := by norm_num [scaleL]

/-- Scale-$N$ maximum dyadic generation $K_N = 4 (N + 1)$. -/
def scaleK (N : ℕ) : ℕ := 4 * (N + 1)

lemma scaleL_pos (N : ℕ) : 0 < scaleL N := by dsimp [scaleL]; positivity

/-- Ternary-shifted dyadic root cube at scale `N`, ternary shift `α ∈ (Fin 3)^n`, and sign index
`m ∈ (Fin 2)^n`. -/
noncomputable def shiftedRootCube {n : ℕ} (N : ℕ) (α : Fin n → Fin 3) (m : Fin n → Fin 2) :
    AxisCube n where
  center := WithLp.toLp 2 fun i ↦
    scaleL N * (((m i : ℝ) - 1) + (α i : ℝ) / 3) + scaleL N / 2
  sideLength := scaleL N
  sideLength_pos := scaleL_pos N

/-- Pointwise supremum over the $6^n$ shifted bounded-depth dyadic maximal operators at scale
`N`. -/
noncomputable def supShiftedMaximal {n : ℕ} (N : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ (α : Fin n → Fin 3) (m : Fin n → Fin 2),
    dyadicMaximalTrunc (shiftedRootCube N α m) (scaleK N) g x

private def nextShiftM (a : Fin 3) (b : Fin 2) : Fin 2 :=
  if a.1 = 0 ∧ b.1 = 1 then 1 else 0

private def nextShiftQ (a : Fin 3) (b : Fin 2) : Fin 4 :=
  if h : a.1 = 0 ∧ b.1 = 1 then 0 else ⟨3 + b.1 - a.1, by have := a.isLt; have := b.isLt; omega⟩

private lemma nextShift_ident (a : Fin 3) (b : Fin 2) :
    4 * (((nextShiftM a b : ℕ) : ℝ) - 1) + (a : ℝ) + ((nextShiftQ a b : ℕ) : ℝ) =
      ((b : ℕ) : ℝ) - 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [nextShiftM, nextShiftQ]

private lemma nextShiftQ_index_lt (q : Fin 4) (d : ℕ) (k : Fin (2 ^ d)) :
    (q : ℕ) * 2 ^ d + (k : ℕ) < 2 ^ (d + 2) := by
  calc (q : ℕ) * 2 ^ d + (k : ℕ)
      ≤ 3 * 2 ^ d + (k : ℕ) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ q.isLt)) _
    _ < 3 * 2 ^ d + 2 ^ d := Nat.add_lt_add_left k.isLt _
    _ = 2 ^ (d + 2) := by ring

private lemma shiftedRootCube_dyadicSubcube_succ {n : ℕ} (N : ℕ) (α : Fin n → Fin 3)
    (m : Fin n → Fin 2) (d : ℕ) (idx : Fin n → Fin (2 ^ d)) :
    (shiftedRootCube N α m).dyadicSubcube d idx =
      (shiftedRootCube (N + 1) α (fun i ↦ nextShiftM (α i) (m i))).dyadicSubcube (d + 2)
        (fun i ↦ ⟨(nextShiftQ (α i) (m i) : ℕ) * 2 ^ d + (idx i : ℕ),
          nextShiftQ_index_lt (nextShiftQ (α i) (m i)) d (idx i)⟩) := by
  have hside : scaleL (N + 1) / (2 : ℝ) ^ (d + 2) = scaleL N / (2 : ℝ) ^ d := by
    dsimp [scaleL]; rw [pow_succ', pow_add]; norm_num; field_simp; ring
  ext i
  · change (scaleL N * ((((m i : ℕ) : ℝ) - 1) + (α i : ℝ) / 3) + scaleL N / 2) - scaleL N / 2 +
        (((idx i : ℕ) : ℝ) + 1 / 2) * (scaleL N / (2 : ℝ) ^ d) =
      (scaleL (N + 1) * ((((nextShiftM (α i) (m i) : ℕ) : ℝ) - 1) + (α i : ℝ) / 3) +
        scaleL (N + 1) / 2) - scaleL (N + 1) / 2 +
        ((((nextShiftQ (α i) (m i) : ℕ) * 2 ^ d + (idx i : ℕ) : ℕ) : ℝ) + 1 / 2) *
          (scaleL (N + 1) / (2 : ℝ) ^ (d + 2))
    rw [hside]
    have hLsucc : scaleL (N + 1) = 4 * scaleL N := by dsimp [scaleL]; ring
    have h2d : ((2 ^ d : ℕ) : ℝ) * (scaleL N / (2 : ℝ) ^ d) = scaleL N := by
      push_cast; exact mul_div_cancel₀ _ (by positivity)
    have hid := nextShift_ident (α i) (m i)
    rw [hLsucc]; push_cast
    calc scaleL N * ((((m i : ℕ) : ℝ) - 1) + ((α i : ℕ) : ℝ) / 3) + scaleL N / 2 -
            scaleL N / 2 + (((idx i : ℕ) : ℝ) + 1 / 2) * (scaleL N / (2 : ℝ) ^ d)
        = scaleL N * ((4 * (((nextShiftM (α i) (m i) : ℕ) : ℝ) - 1) +
            ((α i : ℕ) : ℝ) + ((nextShiftQ (α i) (m i) : ℕ) : ℝ)) + ((α i : ℕ) : ℝ) / 3) +
            (((idx i : ℕ) : ℝ) + 1 / 2) * (scaleL N / (2 : ℝ) ^ d) := by rw [hid]; ring
      _ = 4 * scaleL N * ((((nextShiftM (α i) (m i) : ℕ) : ℝ) - 1) + ((α i : ℕ) : ℝ) / 3) +
            ((nextShiftQ (α i) (m i) : ℕ) : ℝ) * ((2 : ℝ) ^ d * (scaleL N / (2 : ℝ) ^ d)) +
            (((idx i : ℕ) : ℝ) + 1 / 2) * (scaleL N / (2 : ℝ) ^ d) := by
          rw [show (2 : ℝ) ^ d * (scaleL N / (2 : ℝ) ^ d) = scaleL N from
            mul_div_cancel₀ _ (by positivity)]
          ring
      _ = _ := by ring
  · exact hside.symm

private lemma supShiftedMaximal_mono {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Monotone (fun N ↦ supShiftedMaximal N g) := by
  refine monotone_nat_of_le_succ fun N x ↦ ?_
  dsimp only [supShiftedMaximal]
  refine iSup₂_le fun α m ↦ ?_
  rw [dyadicMaximalTrunc_def]
  refine iSup_le fun ⟨d, idx⟩ ↦ ?_
  let m' : Fin n → Fin 2 := fun i ↦ nextShiftM (α i) (m i)
  let idx' : Fin n → Fin (2 ^ ((d : ℕ) + 2)) := fun i ↦
    ⟨(nextShiftQ (α i) (m i) : ℕ) * 2 ^ (d : ℕ) + (idx i : ℕ),
      nextShiftQ_index_lt (nextShiftQ (α i) (m i)) (d : ℕ) (idx i)⟩
  let node' : DyadicNode n (scaleK (N + 1)) :=
    ⟨⟨(d : ℕ) + 2, by have := d.isLt; dsimp [scaleK] at *; omega⟩, idx'⟩
  have hcube_eq : nodeCube (shiftedRootCube N α m) ⟨d, idx⟩ =
      nodeCube (shiftedRootCube (N + 1) α m') node' :=
    shiftedRootCube_dyadicSubcube_succ N α m (d : ℕ) idx
  have hcell_eq : nodeCell (shiftedRootCube N α m) ⟨d, idx⟩ =
      nodeCell (shiftedRootCube (N + 1) α m') node' := by
    rw [nodeCell_def, nodeCell_def, hcube_eq]
  refine le_iSup₂_of_le α m' ?_
  rw [dyadicMaximalTrunc_def]
  refine le_iSup_of_le node' ?_
  rw [hcell_eq, hcube_eq]

private lemma four_pow_mod_three (d : ℕ) : 4 ^ d % 3 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => omega

private lemma exists_dyadic_scale {L len : ℝ} {K : ℕ}
    (hlen_pos : 0 < len) (hlen_lo : 2 * (L / (2 : ℝ) ^ K) ≤ len) (hlen_hi : len < L / 8) :
    ∃ d : ℕ, d ≤ K ∧ 2 * len ≤ L / (2 : ℝ) ^ d ∧ L / (2 : ℝ) ^ d ≤ 4 * len := by
  classical
  have hex : ∃ m : ℕ, L / (2 : ℝ) ^ m < 2 * len := ⟨K, by linarith⟩
  let m₀ := Nat.find hex
  have hm₀_spec : L / (2 : ℝ) ^ m₀ < 2 * len := Nat.find_spec hex
  have hm₀_le_K : m₀ ≤ K := Nat.find_min' hex (by linarith)
  have hm₀_ne0 : m₀ ≠ 0 := fun hm0 ↦ by
    rw [hm0, pow_zero, div_one] at hm₀_spec; linarith
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne0
  rw [Nat.succ_eq_add_one] at hd_eq
  have hd_lt_m₀ : d < m₀ := by omega
  have hd_ge : 2 * len ≤ L / (2 : ℝ) ^ d := not_lt.mp (Nat.find_min hex hd_lt_m₀)
  have hd_lt : L / (2 : ℝ) ^ d < 4 * len := by
    rw [hd_eq] at hm₀_spec
    have hstep : L / (2 : ℝ) ^ (d + 1) = (L / (2 : ℝ) ^ d) / 2 := by rw [pow_succ]; ring
    linarith
  exact ⟨d, by omega, hd_ge, hd_lt.le⟩

private lemma shifted_interval_at_scale {L a b : ℝ} (hL : 0 < L) (d : ℕ)
    (hh_lt : L / (2 : ℝ) ^ d < L / 2) (hab : a < b)
    (hlen : 2 * (b - a) ≤ L / (2 : ℝ) ^ d) (ha : -L / 8 ≤ a) (hb : b ≤ L / 8) :
    ∃ (α : Fin 3) (m : Fin 2) (k : Fin (2 ^ d)),
      L * (((m : ℝ) - 1) + (α : ℝ) / 3) + (k : ℝ) * (L / (2 : ℝ) ^ d) ≤ a ∧
      b < L * (((m : ℝ) - 1) + (α : ℝ) / 3) + ((k : ℝ) + 1) * (L / (2 : ℝ) ^ d) := by
  set h := L / (2 : ℝ) ^ d
  have hh_pos : 0 < h := div_pos hL (by positivity)
  set u := h / 3
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < L / 6 := by dsimp [u]; linarith
  let M : ℤ := Int.floor (a / u)
  have hMu_le : (M : ℝ) * u ≤ a := (le_div_iff₀ hu_pos).mp (Int.floor_le (a / u))
  have ha_lt_Mu : a < ((M : ℝ) + 1) * u := by
    simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hu_pos).mp (Int.lt_floor_add_one (a / u))
  have hMu_gt : -L / 3 < (M : ℝ) * u := by linarith
  have hMu_lt : (M : ℝ) * u < L := by linarith
  have hb_lt_Muh : b < (M : ℝ) * u + h := by
    have : h = 3 * u := by dsimp [u]; ring
    linarith
  let r_nat : ℕ := (M % 3).toNat
  have hr_lt3 : r_nat < 3 := by
    have h0 : 0 ≤ M % 3 := Int.emod_nonneg M (by decide)
    have h3 : M % 3 < 3 := Int.emod_lt_of_pos M (by decide)
    omega
  have hr_int : (r_nat : ℤ) = M % 3 := Int.toNat_of_nonneg (Int.emod_nonneg M (by decide))
  let α_nat : ℕ := (2 ^ d * r_nat) % 3
  let α : Fin 3 := ⟨α_nat, Nat.mod_lt _ (by decide)⟩
  have hmod_nat : (2 ^ d * α_nat) % 3 = r_nat := by
    have hpow_mul : 2 ^ d * (2 ^ d * r_nat) = 4 ^ d * r_nat := by
      calc 2 ^ d * (2 ^ d * r_nat) = (2 * 2) ^ d * r_nat := by rw [mul_pow]; ring
        _ = 4 ^ d * r_nat := by norm_num
    dsimp only [α_nat]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hpow_mul, Nat.mul_mod, four_pow_mod_three,
      one_mul, Nat.mod_eq_of_lt hr_lt3, Nat.mod_eq_of_lt hr_lt3]
  have hdiv3 : ((3 : ℤ) ∣ M - (2 ^ d : ℤ) * (α_nat : ℤ)) := by
    refine Int.dvd_iff_emod_eq_zero.mpr ?_
    have h2 : ((2 ^ d : ℤ) * (α_nat : ℤ)) % 3 = M % 3 := by
      have hc : (((2 ^ d * α_nat) % 3 : ℕ) : ℤ) = (r_nat : ℤ) := by rw [hmod_nat]
      push_cast at hc
      exact hc.trans hr_int
    omega
  let N_idx : ℤ := (M - (2 ^ d : ℤ) * (α_nat : ℤ)) / 3
  have hM_eq : M = 3 * N_idx + (2 ^ d : ℤ) * (α_nat : ℤ) := by
    have hmul := Int.mul_ediv_cancel' hdiv3
    dsimp only [N_idx]; omega
  have hMu_decomp : (M : ℝ) * u = (N_idx : ℝ) * h + L * ((α_nat : ℝ) / 3) := by
    have hM_r : (M : ℝ) = 3 * (N_idx : ℝ) + (2 : ℝ) ^ d * (α_nat : ℝ) := by exact_mod_cast hM_eq
    have h2d_h : (2 : ℝ) ^ d * h = L := mul_div_cancel₀ _ (by positivity)
    calc (M : ℝ) * u
        = (3 * (N_idx : ℝ) + (2 : ℝ) ^ d * (α_nat : ℝ)) * (h / 3) := by rw [hM_r]
      _ = (N_idx : ℝ) * h + ((2 : ℝ) ^ d * h) * ((α_nat : ℝ) / 3) := by ring
      _ = (N_idx : ℝ) * h + L * ((α_nat : ℝ) / 3) := by rw [h2d_h]
  have hα_le2 : (α_nat : ℝ) ≤ 2 := by
    have : α_nat ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact_mod_cast this
  have hα_nn : (0 : ℝ) ≤ (α_nat : ℝ) := Nat.cast_nonneg _
  have hN_gt : (-(2 ^ d : ℤ) : ℝ) < (N_idx : ℝ) := by
    have hL_eq : L = ((2 ^ d : ℤ) : ℝ) * h := by
      push_cast; exact (mul_div_cancel₀ _ (by positivity)).symm
    have hprod : (-(2 ^ d : ℤ) : ℝ) * h < (N_idx : ℝ) * h := by nlinarith
    exact (mul_lt_mul_iff_left₀ hh_pos).mp hprod
  have hN_lt : (N_idx : ℝ) < ((2 ^ d : ℤ) : ℝ) := by
    have hL_eq : L = ((2 ^ d : ℤ) : ℝ) * h := by
      push_cast; exact (mul_div_cancel₀ _ (by positivity)).symm
    have hprod : (N_idx : ℝ) * h < ((2 ^ d : ℤ) : ℝ) * h := by nlinarith
    exact (mul_lt_mul_iff_left₀ hh_pos).mp hprod
  have hN_lo : -((2 ^ d : ℕ) : ℤ) ≤ N_idx := Int.le_of_lt (by exact_mod_cast hN_gt)
  have hN_hi : N_idx < ((2 ^ d : ℕ) : ℤ) := by exact_mod_cast hN_lt
  by_cases hneg : N_idx < 0
  · let k_nat : ℕ := (N_idx + ((2 ^ d : ℕ) : ℤ)).toNat
    have hk_lt : k_nat < 2 ^ d := by omega
    have hk_cast : (k_nat : ℝ) = (N_idx : ℝ) + (2 : ℝ) ^ d := by
      have hk_int : (k_nat : ℤ) = N_idx + ((2 ^ d : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hk_int
    refine ⟨α, 0, ⟨k_nat, hk_lt⟩, ?_, ?_⟩
    · have hgrid : L * (((((0 : Fin 2) : ℕ) : ℝ) - 1) + (α_nat : ℝ) / 3) + (k_nat : ℝ) * h =
          (M : ℝ) * u := by
        simp only [Fin.val_zero, Nat.cast_zero]
        rw [hk_cast, hMu_decomp]
        have h2d_h : (2 : ℝ) ^ d * h = L := mul_div_cancel₀ _ (by positivity)
        linear_combination h2d_h
      exact hgrid.trans_le hMu_le
    · have hgrid : L * (((((0 : Fin 2) : ℕ) : ℝ) - 1) + (α_nat : ℝ) / 3) +
          ((k_nat : ℝ) + 1) * h = (M : ℝ) * u + h := by
        simp only [Fin.val_zero, Nat.cast_zero]
        rw [hk_cast, hMu_decomp]
        have h2d_h : (2 : ℝ) ^ d * h = L := mul_div_cancel₀ _ (by positivity)
        linear_combination h2d_h
      exact hb_lt_Muh.trans_eq hgrid.symm
  · push Not at hneg
    let k_nat : ℕ := N_idx.toNat
    have hk_lt : k_nat < 2 ^ d := by omega
    have hk_cast : (k_nat : ℝ) = (N_idx : ℝ) := by
      have hk_int : (k_nat : ℤ) = N_idx := Int.toNat_of_nonneg hneg
      exact_mod_cast hk_int
    refine ⟨α, 1, ⟨k_nat, hk_lt⟩, ?_, ?_⟩
    · have hgrid : L * (((((1 : Fin 2) : ℕ) : ℝ) - 1) + (α_nat : ℝ) / 3) + (k_nat : ℝ) * h =
          (M : ℝ) * u := by
        simp only [Fin.val_one, Nat.cast_one]
        rw [hk_cast, hMu_decomp]; ring
      exact hgrid.trans_le hMu_le
    · have hgrid : L * (((((1 : Fin 2) : ℕ) : ℝ) - 1) + (α_nat : ℝ) / 3) +
          ((k_nat : ℝ) + 1) * h = (M : ℝ) * u + h := by
        simp only [Fin.val_one, Nat.cast_one]
        rw [hk_cast, hMu_decomp]; ring
      exact hb_lt_Muh.trans_eq hgrid.symm

private lemma hardyLittlewoodMaximalENNReal_le_iSup_supShiftedMaximal {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal g x ≤
      ENNReal.ofReal ((4 : ℝ) ^ n) * ⨆ N : ℕ, supShiftedMaximal N g x := by
  rw [hardyLittlewoodMaximalENNReal_def]
  refine iSup₂_le fun P hxP ↦ ?_
  have hpow4 : Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hinv_lim : Tendsto (fun N : ℕ ↦ 2 * (scaleL N / (2 : ℝ) ^ (scaleK N))) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ 2 * (scaleL N / (2 : ℝ) ^ (scaleK N))) =
        fun N : ℕ ↦ (1 / 2 : ℝ) * ((4 : ℝ)⁻¹) ^ N := by
      ext N; dsimp [scaleL, scaleK]
      rw [pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num]
      have h16 : (16 : ℝ) ^ (N + 1) = (4 : ℝ) ^ (N + 1) * (4 : ℝ) ^ (N + 1) := by
        rw [← mul_pow]; norm_num
      rw [h16, div_mul_eq_div_div, div_self (by positivity), pow_succ]
      calc 2 * (1 / ((4 : ℝ) ^ N * 4))
          = (1 / 2 : ℝ) * (((4 : ℝ) ^ N)⁻¹) := by field_simp; ring
        _ = (1 / 2 : ℝ) * ((4 : ℝ)⁻¹) ^ N := by rw [inv_pow]
    rw [heq]
    have h0 : Tendsto (fun N : ℕ ↦ ((4 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul (1 / 2 : ℝ)
  have hgrow : Tendsto (fun N : ℕ ↦ scaleL N / 8) atTop atTop := by
    have heq : (fun N : ℕ ↦ scaleL N / 8) = fun N : ℕ ↦ ((4 : ℝ) ^ N) * (1 / 2 : ℝ) := by
      ext N; dsimp [scaleL]; rw [pow_succ]; ring
    rw [heq]
    exact hpow4.atTop_mul_const (by norm_num)
  set R_bound : ℝ := max P.sideLength
    (∑ i : Fin n, (|P.center i - P.sideLength / 2| + |P.center i + P.sideLength / 2|))
  have hev1 : ∀ᶠ N in atTop, 2 * (scaleL N / (2 : ℝ) ^ (scaleK N)) ≤ P.sideLength :=
    hinv_lim.eventually (Iic_mem_nhds P.sideLength_pos)
  have hev2 : ∀ᶠ N in atTop, R_bound < scaleL N / 8 :=
    hgrow.eventually_gt_atTop R_bound
  obtain ⟨N, hlo, hhi_R⟩ := (hev1.and hev2).exists
  have hlen_hi : P.sideLength < scaleL N / 8 := (le_max_left _ _).trans_lt hhi_R
  obtain ⟨d, hd_le, hd_lo, hd_hi⟩ := exists_dyadic_scale P.sideLength_pos hlo hlen_hi
  have hh_lt : scaleL N / (2 : ℝ) ^ d < scaleL N / 2 := by linarith
  have hcoord : ∀ i : Fin n, ∃ p : Fin 3 × Fin 2 × Fin (2 ^ d),
      scaleL N * (((p.2.1 : ℝ) - 1) + (p.1 : ℝ) / 3) +
        (p.2.2 : ℝ) * (scaleL N / (2 : ℝ) ^ d) ≤ P.center i - P.sideLength / 2 ∧
      P.center i + P.sideLength / 2 <
        scaleL N * (((p.2.1 : ℝ) - 1) + (p.1 : ℝ) / 3) +
          ((p.2.2 : ℝ) + 1) * (scaleL N / (2 : ℝ) ^ d) := fun i ↦ by
    have hsum_ge : |P.center i - P.sideLength / 2| + |P.center i + P.sideLength / 2| ≤ R_bound :=
      (Finset.single_le_sum
        (f := fun j : Fin n ↦ |P.center j - P.sideLength / 2| + |P.center j + P.sideLength / 2|)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans (le_max_right _ _)
    have ha_ge : -scaleL N / 8 ≤ P.center i - P.sideLength / 2 := by
      linarith [neg_abs_le (P.center i - P.sideLength / 2),
        abs_nonneg (P.center i + P.sideLength / 2)]
    have hb_le : P.center i + P.sideLength / 2 ≤ scaleL N / 8 := by
      linarith [le_abs_self (P.center i + P.sideLength / 2),
        abs_nonneg (P.center i - P.sideLength / 2)]
    obtain ⟨αi, mi, ki, h1, h2⟩ := shifted_interval_at_scale (scaleL_pos N) d hh_lt
      (by linarith [P.half_sideLength_pos])
      (by simpa [show (P.center i + P.sideLength / 2) - (P.center i - P.sideLength / 2) =
        P.sideLength by ring] using hd_lo) ha_ge hb_le
    exact ⟨⟨αi, mi, ki⟩, h1, h2⟩
  choose tup htup using hcoord
  let α : Fin n → Fin 3 := fun i ↦ (tup i).1
  let m : Fin n → Fin 2 := fun i ↦ (tup i).2.1
  let idx : Fin n → Fin (2 ^ d) := fun i ↦ (tup i).2.2
  let node : DyadicNode n (scaleK N) := ⟨⟨d, Nat.lt_succ_of_le hd_le⟩, idx⟩
  have hP_sub : P.toSet ⊆ nodeCell (shiftedRootCube N α m) node := by
    intro y hy
    rw [nodeCell_def, nodeCube_def, AxisCube.mem_dyadicSubcube_toIco]
    intro i
    obtain ⟨hy_lo, hy_hi⟩ := (P.mem_toSet_iff_Icc.mp hy) i
    have hc_left : (shiftedRootCube N α m).center i - (shiftedRootCube N α m).sideLength / 2 =
        scaleL N * (((m i : ℝ) - 1) + (α i : ℝ) / 3) := by
      change (scaleL N * (((m i : ℝ) - 1) + (α i : ℝ) / 3) + scaleL N / 2) - scaleL N / 2 = _
      ring
    rw [hc_left, show (shiftedRootCube N α m).sideLength = scaleL N from rfl]
    exact ⟨(htup i).1.trans hy_lo, hy_hi.trans_lt (htup i).2⟩
  have hvol_le : (nodeCube (shiftedRootCube N α m) node).volume ≤ (4 : ℝ) ^ n * P.volume := by
    rw [AxisCube.volume_def, P.volume_def, ← mul_pow]
    exact pow_le_pow_left₀ (nodeCube (shiftedRootCube N α m) node).sideLength_nonneg hd_hi n
  have havg_comp : cubeAverageENNReal P g ≤
      ENNReal.ofReal ((4 : ℝ) ^ n) *
        cubeAverageENNReal (nodeCube (shiftedRootCube N α m) node) g := by
    set D := nodeCube (shiftedRootCube N α m) node
    rw [cubeAverageENNReal_def, cubeAverageENNReal_def]
    have hint_le : ∫⁻ y in P.toSet, g y ≤ ∫⁻ y in D.toSet, g y :=
      lintegral_mono' (Measure.restrict_mono (hP_sub.trans D.toIco_subset_toSet) le_rfl) le_rfl
    have hvol_inv : (ENNReal.ofReal P.volume)⁻¹ ≤
        ENNReal.ofReal ((4 : ℝ) ^ n) * (ENNReal.ofReal D.volume)⁻¹ := by
      have h1 : ENNReal.ofReal D.volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ n) * ENNReal.ofReal P.volume := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hvol_le
      have h2 : (ENNReal.ofReal P.volume)⁻¹ * ENNReal.ofReal D.volume ≤
          ENNReal.ofReal ((4 : ℝ) ^ n) := by
        calc (ENNReal.ofReal P.volume)⁻¹ * ENNReal.ofReal D.volume
            ≤ ENNReal.ofReal ((4 : ℝ) ^ n) *
                (ENNReal.ofReal P.volume * (ENNReal.ofReal P.volume)⁻¹) := by
              simpa [mul_assoc, mul_comm] using
                mul_le_mul_left h1 ((ENNReal.ofReal P.volume)⁻¹)
          _ = ENNReal.ofReal ((4 : ℝ) ^ n) := by
              rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr P.volume_pos).ne'
                ENNReal.ofReal_ne_top, mul_one]
      have h3 := mul_le_mul_left h2 ((ENNReal.ofReal D.volume)⁻¹)
      rwa [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr D.volume_pos).ne'
        ENNReal.ofReal_ne_top, mul_one] at h3
    calc (ENNReal.ofReal P.volume)⁻¹ * ∫⁻ y in P.toSet, g y
        ≤ (ENNReal.ofReal ((4 : ℝ) ^ n) * (ENNReal.ofReal D.volume)⁻¹) *
            ∫⁻ y in D.toSet, g y := mul_le_mul hvol_inv hint_le zero_le zero_le
      _ = ENNReal.ofReal ((4 : ℝ) ^ n) * ((ENNReal.ofReal D.volume)⁻¹ * ∫⁻ y in D.toSet, g y) :=
          mul_assoc ..
  refine havg_comp.trans (mul_le_mul_right ?_ _)
  refine le_iSup_of_le N (le_iSup₂_of_le α m ?_)
  exact cubeAverageENNReal_le_dyadicMaximalTrunc (shiftedRootCube N α m) node g (hP_sub hxP)

private lemma hardyLittlewoodMaximalENNReal_eq_iSup_min {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hH_meas : Measurable H)
    (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal H x =
      ⨆ M : ℕ, hardyLittlewoodMaximalENNReal (fun y ↦ min (H y) (M : ℝ≥0∞)) x := by
  refine le_antisymm ?_ (iSup_le fun M ↦
    hardyLittlewoodMaximalENNReal_mono (fun _ ↦ min_le_left _ _) x)
  rw [hardyLittlewoodMaximalENNReal_def]
  refine iSup₂_le fun R hxR ↦ ?_
  have hsup_pt : ∀ y, H y = ⨆ M : ℕ, min (H y) (M : ℝ≥0∞) := fun y ↦ by
    refine le_antisymm ?_ (iSup_le fun _ ↦ min_le_left _ _)
    by_cases hy : H y = ⊤
    · rw [hy]; simp [ENNReal.iSup_natCast]
    · let M₀ : ℕ := Nat.ceil (H y).toReal
      have hle : H y ≤ (M₀ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      exact (min_eq_left hle).symm.trans_le (le_iSup (fun M : ℕ ↦ min (H y) (M : ℝ≥0∞)) M₀)
  have havg_sup : cubeAverageENNReal R H =
      ⨆ M : ℕ, cubeAverageENNReal R (fun y ↦ min (H y) (M : ℝ≥0∞)) := by
    rw [cubeAverageENNReal_def]
    conv_lhs => enter [2, 2, y]; rw [hsup_pt y]
    rw [lintegral_iSup (fun M ↦ hH_meas.min measurable_const)
      (fun _ _ hjk y ↦ min_le_min_left (H y) (Nat.cast_le.mpr hjk)), ENNReal.mul_iSup]
    simp_rw [← cubeAverageENNReal_def]
  rw [havg_sup]
  exact iSup_le fun M ↦ le_iSup_of_le M
    (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal R hxR)

private lemma varLpNormENNReal_supShiftedMaximal_le_of_bdd {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hpP : MemP p) {C_sp : ℝ} (hC_sp : 0 < C_sp)
    (hsparse : ∀ (Q₀ : AxisCube n) (K : ℕ) (S : Finset (DyadicNode n K))
      (E : DyadicNode n K → Set (EuclideanSpace ℝ (Fin n))),
      (∀ α ∈ S, MeasurableSet (E α)) →
      (∀ α ∈ S, E α ⊆ nodeCell Q₀ α) →
      (∀ α ∈ S, volume (nodeCell Q₀ α) ≤ 2 * volume (E α)) →
      (S : Set (DyadicNode n K)).PairwiseDisjoint E →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Measurable f →
        varLpNormENNReal p Set.univ f < ⊤ →
        varLpNormENNReal p Set.univ
          (fun x ↦ ∑ α ∈ S,
            (nodeCell Q₀ α).indicator (fun _ ↦ cubeAverageENNReal (nodeCube Q₀ α) f) x) ≤
          ENNReal.ofReal C_sp * varLpNormENNReal p Set.univ f)
    (N : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ y, g y ≤ ENNReal.ofReal B) :
    varLpNormENNReal (conjExponent p) Set.univ (supShiftedMaximal N g) ≤
      ENNReal.ofReal ((6 : ℝ) ^ n * (8 * C_sp)) *
        varLpNormENNReal (conjExponent p) Set.univ g := by
  have hp' : MemP (conjExponent p) := hpP.conjExponent
  have hsup_le_sum : ∀ x, supShiftedMaximal N g x ≤
      ∑ α : Fin n → Fin 3, ∑ m : Fin n → Fin 2,
        dyadicMaximalTrunc (shiftedRootCube N α m) (scaleK N) g x := fun x ↦
    iSup₂_le fun α m ↦ (Finset.single_le_sum
      (f := fun m' ↦ dyadicMaximalTrunc (shiftedRootCube N α m') (scaleK N) g x)
      (fun _ _ ↦ zero_le) (Finset.mem_univ m)).trans
      (Finset.single_le_sum
        (f := fun α' ↦ ∑ m' : Fin n → Fin 2,
          dyadicMaximalTrunc (shiftedRootCube N α' m') (scaleK N) g x)
        (fun _ _ ↦ zero_le) (Finset.mem_univ α))
  refine (varLpNormENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le) hsup_le_sum).trans ?_
  calc varLpNormENNReal (conjExponent p) Set.univ
        (fun x ↦ ∑ α : Fin n → Fin 3, ∑ m : Fin n → Fin 2,
          dyadicMaximalTrunc (shiftedRootCube N α m) (scaleK N) g x)
      ≤ ∑ α : Fin n → Fin 3, varLpNormENNReal (conjExponent p) Set.univ
          (fun x ↦ ∑ m : Fin n → Fin 2,
            dyadicMaximalTrunc (shiftedRootCube N α m) (scaleK N) g x) :=
        varLpNormENNReal_finset_sum_le hp'.memP1 _ fun _ _ ↦
          Finset.measurable_sum _ fun _ _ ↦ measurable_dyadicMaximalTrunc _ _ _
    _ ≤ ∑ _α : Fin n → Fin 3, ∑ _m : Fin n → Fin 2,
          ENNReal.ofReal (8 * C_sp) * varLpNormENNReal (conjExponent p) Set.univ g :=
        Finset.sum_le_sum fun α _ ↦
          (varLpNormENNReal_finset_sum_le hp'.memP1 _ fun _ _ ↦
            measurable_dyadicMaximalTrunc _ _ _).trans
            (Finset.sum_le_sum fun m _ ↦
              varLpNormENNReal_dyadicMaximalTrunc_le_of_bdd hpP hC_sp hsparse
                (shiftedRootCube N α m) (scaleK N) hg_meas hg_bdd)
    _ = ENNReal.ofReal ((6 : ℝ) ^ n * (8 * C_sp)) *
          varLpNormENNReal (conjExponent p) Set.univ g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul]
        have h6 : ((3 ^ n : ℕ) : ℝ≥0∞) * (((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (8 * C_sp)) =
            ENNReal.ofReal ((6 : ℝ) ^ n * (8 * C_sp)) := by
          rw [← mul_assoc, ← Nat.cast_mul, ← mul_pow, show 3 * 2 = 6 by rfl,
            ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
            ← ENNReal.ofReal_mul (by positivity)]
        rw [← mul_assoc (a := ((2 ^ n : ℕ) : ℝ≥0∞)), ← mul_assoc, h6]

/-- Diening's conjugate maximal-boundedness theorem: if $p \in \mathscr{B}(\mathbb{R}^n)$, then
$p' \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem memClassB_conjExponent_of_memClassB {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : MemClassB p) : MemClassB (conjExponent p) := by
  by_cases hn0 : n = 0
  · subst hn0; exact memClassB_zero_dim hp.memP.conjExponent
  obtain ⟨hpP, C₀, hC₀, hbd₀⟩ := memClassB_iff.mp hp
  have hp' : MemP (conjExponent p) := hpP.conjExponent
  set A : ℝ := max 1 C₀
  have hA1 : 1 ≤ A := le_max_left 1 C₀
  have hM : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, varLpNormENNReal p Set.univ f < ⊤ →
      varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal f) ≤
        ENNReal.ofReal A * varLpNormENNReal p Set.univ f := fun f hf ↦
    (hbd₀ f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C₀)) _)
  obtain ⟨C_sp, hC_sp, hsparse⟩ := varLpNormENNReal_sparse_le hpP hA1 hM
  set C_fin : ℝ := (4 : ℝ) ^ n * ((6 : ℝ) ^ n * (8 * C_sp))
  refine memClassB_iff.mpr ⟨hp', C_fin, by positivity, ?_⟩
  intro G _
  obtain ⟨H, hH_meas, hHG, hMH⟩ := exists_measurable_le_maximal_eq G
  have hH_norm : varLpNormENNReal (conjExponent p) Set.univ H ≤
      varLpNormENNReal (conjExponent p) Set.univ G :=
    varLpNormENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le) hHG
  let H_tr (M : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ := min (H y) (M : ℝ≥0∞)
  have hH_tr_meas : ∀ M, Measurable (H_tr M) := fun _ ↦ hH_meas.min measurable_const
  have hM_step : ∀ M : ℕ,
      varLpNormENNReal (conjExponent p) Set.univ (hardyLittlewoodMaximalENNReal (H_tr M)) ≤
        ENNReal.ofReal C_fin * varLpNormENNReal (conjExponent p) Set.univ G := fun M ↦ by
    have hbdd_M : ∀ y, H_tr M y ≤ ENNReal.ofReal (M : ℝ) := fun _ ↦
      (min_le_right _ _).trans (by simp)
    have htr_le_G : varLpNormENNReal (conjExponent p) Set.univ (H_tr M) ≤
        varLpNormENNReal (conjExponent p) Set.univ G :=
      (varLpNormENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le)
        fun _ ↦ min_le_left _ _).trans hH_norm
    have hN_step : ∀ N : ℕ,
        varLpNormENNReal (conjExponent p) Set.univ (supShiftedMaximal N (H_tr M)) ≤
          ENNReal.ofReal ((6 : ℝ) ^ n * (8 * C_sp)) *
            varLpNormENNReal (conjExponent p) Set.univ G := fun N ↦
      (varLpNormENNReal_supShiftedMaximal_le_of_bdd hpP hC_sp hsparse N (hH_tr_meas M)
        hbdd_M).trans (mul_le_mul_right htr_le_G _)
    have hsupN_meas : ∀ N, Measurable (supShiftedMaximal N (H_tr M)) := fun N ↦
      Measurable.iSup fun α ↦ Measurable.iSup fun m ↦
        measurable_dyadicMaximalTrunc (shiftedRootCube N α m) (scaleK N) (H_tr M)
    have hsupN_norm := varLpNormENNReal_iSup_le hp'.memP1.memP0 hsupN_meas
      (supShiftedMaximal_mono (H_tr M)) hN_step
    calc varLpNormENNReal (conjExponent p) Set.univ (hardyLittlewoodMaximalENNReal (H_tr M))
        ≤ varLpNormENNReal (conjExponent p) Set.univ
            (fun x ↦ ENNReal.ofReal ((4 : ℝ) ^ n) * ⨆ N, supShiftedMaximal N (H_tr M) x) :=
          varLpNormENNReal_mono (fun x ↦ (hp'.memP1.memP0.pos x).le)
            (hardyLittlewoodMaximalENNReal_le_iSup_supShiftedMaximal (H_tr M))
      _ = ENNReal.ofReal ((4 : ℝ) ^ n) * varLpNormENNReal (conjExponent p) Set.univ
            (fun x ↦ ⨆ N, supShiftedMaximal N (H_tr M) x) :=
          varLpNormENNReal_const_mul hp'.memP1.memP0.pos ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) *
            (ENNReal.ofReal ((6 : ℝ) ^ n * (8 * C_sp)) *
              varLpNormENNReal (conjExponent p) Set.univ G) :=
          mul_le_mul_right hsupN_norm _
      _ = ENNReal.ofReal C_fin * varLpNormENNReal (conjExponent p) Set.univ G := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [← hMH, funext (hardyLittlewoodMaximalENNReal_eq_iSup_min hH_meas)]
  exact varLpNormENNReal_iSup_le hp'.memP1.memP0
    (fun M ↦ measurable_hardyLittlewoodMaximalENNReal (H_tr M))
    (fun _ _ hjk x ↦ hardyLittlewoodMaximalENNReal_mono
      (fun y ↦ min_le_min_left (H y) (Nat.cast_le.mpr hjk)) x)
    hM_step

end ShiftedDyadicReduction

end MeasureTheory.VariableLebesgue
