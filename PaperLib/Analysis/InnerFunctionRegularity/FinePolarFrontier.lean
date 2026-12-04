module

public import PaperLib.Analysis.InnerFunctionRegularity.FinePolarGrid

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fine Polar Contour Open Region and Frontier Coverage

Defines the sublevel cell union `fineContourSet` and its interior `fineContourOpen` for any
boolean cell coloring on `GarnettFineCell`, proves openness, unit-disc containment, and cell
witnesses for points in `fineContourOpen` and its complement inside `Metric.ball (0 : ℂ) 1`, and
proves that `frontier (fineContourOpen r_core color) ∩ Metric.ball 0 1` is covered by the closed
arcs of boundary edges of `GarnettFineEdge` under standard Lean axioms.

## Main declarations

- **Contour region**: `PaperLib.Analysis.InnerFunctionRegularity.fineContourSet`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineContourSet_def`,
  `PaperLib.Analysis.InnerFunctionRegularity.mem_fineContourSet_iff`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineContourOpen`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineContourOpen_def`,
  `PaperLib.Analysis.InnerFunctionRegularity.isOpen_fineContourOpen`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineContourOpen_subset_ball`
- **Cell witnesses and frontier coverage**:
  `PaperLib.Analysis.InnerFunctionRegularity.mem_fineContourOpen_exists_cell`,
  `PaperLib.Analysis.InnerFunctionRegularity.notMem_fineContourOpen_exists_cell`,
  `PaperLib.Analysis.InnerFunctionRegularity.mem_frontier_fineContourOpen_exists_cells`,
  `PaperLib.Analysis.InnerFunctionRegularity.fineContour_frontier_subset`
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Function MeasureTheory Metric Real Set Filter Topology

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arg_norm_mul_exp_Ico (z : ℂ) :
    ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), z = pcirc ‖z‖ θ := by
  refine ⟨if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi, ?_, ?_⟩
  · split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  · split_ifs
    · exact (Complex.norm_mul_exp_arg_mul_I z).symm
    · rw [pcirc, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hper : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [hper, mul_one]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-! ### 1. Open Sublevel Union and Complement Cell Witnesses -/

section FrontierSets

/-- Union of all fine polar cells colored `true`. -/
@[expose] noncomputable def fineContourSet {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) : Set ℂ :=
  ⋃ (c : GarnettFineCell M_rad N_rad N_sub) (_ : color c = true), c.cellSet r_core

lemma fineContourSet_def {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) :
    fineContourSet r_core color =
      ⋃ (c : GarnettFineCell M_rad N_rad N_sub) (_ : color c = true), c.cellSet r_core := rfl

lemma mem_fineContourSet_iff {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    {color : GarnettFineCell M_rad N_rad N_sub → Bool} {z : ℂ} :
    z ∈ fineContourSet r_core color ↔
      ∃ c : GarnettFineCell M_rad N_rad N_sub, color c = true ∧ z ∈ c.cellSet r_core := by
  simp [fineContourSet_def]

/-- Open sublevel domain defined as the interior of the union of `true`-colored fine cells. -/
@[expose] noncomputable def fineContourOpen {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) : Set ℂ :=
  interior (fineContourSet r_core color)

lemma fineContourOpen_def {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) :
    fineContourOpen r_core color = interior (fineContourSet r_core color) := rfl

/-- `fineContourOpen r_core color` is open in $\mathbb{C}$. -/
lemma isOpen_fineContourOpen {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) :
    IsOpen (fineContourOpen r_core color) :=
  isOpen_interior

/-- When $0 \le r_{\mathrm{core}} < 1 - \pi/16$, `fineContourOpen` is contained in $\mathbb{D}$. -/
lemma fineContourOpen_subset_ball {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) :
    fineContourOpen r_core color ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  obtain ⟨c, _, hzc⟩ := mem_fineContourSet_iff.mp (interior_subset hz)
  exact GarnettFineCell.cellSet_subset_ball hr0 hr1 c hzc

/-- Every point of `fineContourOpen` belongs to at least one `true`-colored fine cell. -/
lemma mem_fineContourOpen_exists_cell {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    {color : GarnettFineCell M_rad N_rad N_sub → Bool} {z : ℂ}
    (hz : z ∈ fineContourOpen r_core color) :
    ∃ c : GarnettFineCell M_rad N_rad N_sub, color c = true ∧ z ∈ c.cellSet r_core :=
  mem_fineContourSet_iff.mp (interior_subset hz)

/-- Every point of $\mathbb{D} \setminus \Omega$ belongs to at least one `false`-colored cell. -/
lemma notMem_fineContourOpen_exists_cell {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (_hr0 : 0 ≤ r_core) (_hr1 : r_core < annulusRadLo)
    (hM : 0 < M_rad) (hN : 0 < N_rad) (hS : 0 < N_sub)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz_not : z ∉ fineContourOpen r_core color) :
    ∃ c : GarnettFineCell M_rad N_rad N_sub, color c = false ∧ z ∈ c.cellSet r_core := by
  by_contra! hno
  set R : ℝ := (1 + ‖z‖) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  let F_false : Set (GarnettFineCell M_rad N_rad N_sub) :=
    {c | color c = false ∧ (c.cellSet r_core ∩ ball (0 : ℂ) R).Nonempty}
  have hF_fin : F_false.Finite :=
    (GarnettFineCell.cellSet_locallyFinite_ball r_core hR_lt).subset fun _ hc ↦ hc.2
  let K : Set ℂ := ⋃ c ∈ F_false, c.cellSet r_core
  have hK_closed : IsClosed K :=
    hF_fin.isClosed_biUnion fun c _ ↦ GarnettFineCell.isClosed_cellSet r_core c
  have hzK : z ∉ K := by
    rintro hmem
    obtain ⟨c, hcF, hzc⟩ := mem_iUnion₂.mp hmem
    exact hno c hcF.1 hzc
  let U : Set ℂ := ball (0 : ℂ) R ∩ Kᶜ
  have hU_open : IsOpen U := isOpen_ball.inter hK_closed.isOpen_compl
  have hzU : z ∈ U := ⟨hzR, hzK⟩
  have hU_sub : U ⊆ fineContourSet r_core color := by
    intro w ⟨hwR, hwK⟩
    have hw_ball : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR_lt.le hwR
    obtain ⟨c, hwc⟩ := GarnettFineCell.exists_cell_mem_of_mem_ball hM hN hS hw_ball
    refine mem_fineContourSet_iff.mpr ⟨c, ?_, hwc⟩
    cases hc : color c
    · exfalso
      exact hwK (mem_iUnion₂.mpr ⟨c, ⟨hc, w, hwc, hwR⟩, hwc⟩)
    · rfl
  exact hz_not (mem_interior_iff_mem_nhds.mpr (hU_open.mem_nhds hzU |> fun h ↦
    Filter.mem_of_superset h hU_sub))

/-- Every frontier point of `fineContourOpen` inside $\mathbb{D}$ belongs simultaneously to a
`true`-colored cell and a `false`-colored cell. -/
lemma mem_frontier_fineContourOpen_exists_cells {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo)
    (hM : 0 < M_rad) (hN : 0 < N_rad) (hS : 0 < N_sub)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) {z : ℂ}
    (hz : z ∈ frontier (fineContourOpen r_core color) ∩ ball (0 : ℂ) 1) :
    ∃ c₁ c₂ : GarnettFineCell M_rad N_rad N_sub,
      color c₁ = true ∧ z ∈ c₁.cellSet r_core ∧ color c₂ = false ∧ z ∈ c₂.cellSet r_core := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.2
  have hz_not : z ∉ fineContourOpen r_core color := by
    intro hmem
    have h1 := hz.1.2
    rw [(isOpen_fineContourOpen r_core color).interior_eq] at h1
    exact h1 hmem
  obtain ⟨c₂, hc₂_col, hc₂_mem⟩ :=
    notMem_fineContourOpen_exists_cell hr0 hr1 hM hN hS color hz_ball hz_not
  have hz_cl : z ∈ closure (fineContourSet r_core color) :=
    closure_mono interior_subset hz.1.1
  set R : ℝ := (1 + ‖z‖) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  let F_true : Set (GarnettFineCell M_rad N_rad N_sub) :=
    {c | color c = true ∧ (c.cellSet r_core ∩ ball (0 : ℂ) R).Nonempty}
  have hF_fin : F_true.Finite :=
    (GarnettFineCell.cellSet_locallyFinite_ball r_core hR_lt).subset fun _ hc ↦ hc.2
  let K : Set ℂ := ⋃ c ∈ F_true, c.cellSet r_core
  have hK_closed : IsClosed K :=
    hF_fin.isClosed_biUnion fun c _ ↦ GarnettFineCell.isClosed_cellSet r_core c
  have hzK : z ∈ K := by
    by_contra hnot
    let U : Set ℂ := ball (0 : ℂ) R ∩ Kᶜ
    have hU_open : IsOpen U := isOpen_ball.inter hK_closed.isOpen_compl
    obtain ⟨w, ⟨hwR, hwK⟩, hw_set⟩ :=
      mem_closure_iff.mp hz_cl U hU_open ⟨hzR, hnot⟩
    obtain ⟨c, hc_col, hwc⟩ := mem_fineContourSet_iff.mp hw_set
    exact hwK (mem_iUnion₂.mpr ⟨c, ⟨hc_col, w, hwc, hwR⟩, hwc⟩)
  obtain ⟨c₁, hc₁F, hc₁_mem⟩ := mem_iUnion₂.mp hzK
  exact ⟨c₁, c₂, hc₁F.1, hc₁_mem, hc₂_col, hc₂_mem⟩

end FrontierSets

/-! ### 2. Frontier Edge Coverage -/

section FrontierEdges

private lemma cellSet_inner_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineCell.inner k j : GarnettFineCell M_rad N_rad N_sub).cellSet r_core =
      garnettPolarBox
        (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma cellSet_outer_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineCell.outer b i j : GarnettFineCell M_rad N_rad N_sub).cellSet r_core =
      garnettPolarBox
        (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma leftCell_coreCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.coreCirc j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS = .core :=
  rfl

private lemma rightCell_coreCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.coreCirc j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .inner ⟨0, by omega⟩ j := rfl

private lemma leftCell_innerCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (k : Fin (M_rad - 1)) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerCirc k j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      .inner ⟨k.1, by omega⟩ j := rfl

private lemma rightCell_innerCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (k : Fin (M_rad - 1)) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerCirc k j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .inner ⟨k.1 + 1, by have := k.isLt; omega⟩ j := rfl

private lemma leftCell_annCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.annCirc j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      .inner ⟨M_rad - 1, by omega⟩ j := rfl

private lemma rightCell_annCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.annCirc j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .outer ⟨0, j.1 / (2 * N_sub), by
        have hj := j.isLt; have hS' : 0 < 2 * N_sub := by omega
        simpa using (Nat.div_lt_iff_lt_mul hS').mpr (by nlinarith)⟩
        ⟨0, by omega⟩ ⟨j.1 % (2 * N_sub), Nat.mod_lt _ (by omega)⟩ := rfl

private lemma leftCell_innerRad_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerRad k j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      .inner k ⟨if j.1 = 0 then 64 * N_sub - 1 else j.1 - 1, by
        have hj := j.isLt; split_ifs <;> omega⟩ := rfl

private lemma rightCell_innerRad_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerRad k j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .inner k j := rfl

private lemma leftCell_outerCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (i : Fin (N_rad - 1)) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      .outer b ⟨i.1, by omega⟩ j := rfl

private lemma rightCell_outerCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (i : Fin (N_rad - 1)) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .outer b ⟨i.1 + 1, by have := i.isLt; omega⟩ j := rfl

private lemma leftCell_outerTransCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc b hb j :
        GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      .outer (b.parent hb) ⟨N_rad - 1, by omega⟩ ⟨(b.idx % 2) * N_sub + j.1 / 2, by
        have hj := j.isLt
        have hm : b.idx % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt b.idx two_pos)
        have hdiv : j.1 / 2 < N_sub := Nat.div_lt_of_lt_mul (by omega)
        nlinarith⟩ := rfl

private lemma rightCell_outerTransCirc_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc b hb j :
        GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .outer b ⟨0, by omega⟩ j := rfl

private lemma leftCell_outerRad_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M_rad N_rad N_sub).leftCell hM hN hS =
      if j.1 = 0 then
        .outer
          ⟨b.depth, if b.idx = 0 then 32 * 2 ^ b.depth - 1 else b.idx - 1, by
            have := b.idx_lt; have hpow : 0 < 32 * 2 ^ b.depth := by positivity
            split_ifs <;> omega⟩
          i ⟨2 * N_sub - 1, by omega⟩
      else
        .outer b i ⟨j.1 - 1, by have := j.isLt; omega⟩ := rfl

private lemma rightCell_outerRad_eq {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M_rad N_rad N_sub).rightCell hM hN hS =
      .outer b i j := rfl

private lemma toSubarc_coreCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.coreCirc j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular r_core ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_innerCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin (M_rad - 1)) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerCirc k j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub) (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_annCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.annCirc j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular annulusRadLo ((j.1 : ℝ) * fineInnerAngStep N_sub)
        (((j.1 : ℝ) + 1) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_innerRad_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (k : Fin M_rad) (j : Fin (64 * N_sub)) :
    (GarnettFineEdge.innerRad k j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .radial (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
        (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad)
        ((j.1 : ℝ) * fineInnerAngStep N_sub) := rfl

private lemma toSubarc_outerCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin (N_rad - 1)) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerCirc b i j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma toSubarc_outerTransCirc_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerTransCirc b hb j :
        GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .circular b.radLo
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b N_sub) := rfl

private lemma toSubarc_outerRad_eq {M_rad N_rad N_sub : ℕ} (r_core : ℝ)
    (b : GarnettDyadicBox) (i : Fin N_rad) (j : Fin (2 * N_sub)) :
    (GarnettFineEdge.outerRad b i j : GarnettFineEdge M_rad N_rad N_sub).toSubarc r_core =
      .radial (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub) := rfl

private lemma pcirc_eq_iff_angle {r θ θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi))
    (heq : pcirc r θ = pcirc r θ₀) :
    θ = θ₀ ∨ (θ = 2 * Real.pi ∧ θ₀ = 0) := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : (((θ - θ₀ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; linear_combination hk
  have him : θ - θ₀ - (k : ℝ) * (2 * Real.pi) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
  have hk_lo : -1 < (k : ℝ) := by nlinarith [Real.two_pi_pos, hθ.1, hθ₀.2]
  have hk_hi : (k : ℝ) ≤ 1 := by nlinarith [Real.two_pi_pos, hθ.2, hθ₀.1]
  have hk_int : -1 < k ∧ k ≤ 1 := ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩
  rcases eq_or_lt_of_le hk_int.2 with rfl | hk_lt
  · right
    norm_num at him
    exact ⟨by linarith [him, hθ.2, hθ₀.1], by linarith [him, hθ.2, hθ₀.1]⟩
  · have hk0 : k = 0 := by omega
    left; simp only [hk0, Int.cast_zero, zero_mul, sub_zero] at him; linarith

private lemma angleHitsCell_cases {K : ℕ} (hK : 0 < K) {r θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) {m : Fin K} :
    (∃ θ ∈ Icc ((m.1 : ℝ) * (2 * Real.pi / K)) (((m.1 : ℝ) + 1) * (2 * Real.pi / K)),
      pcirc r θ = pcirc r θ₀) →
    θ₀ ∈ Icc ((m.1 : ℝ) * (2 * Real.pi / K)) (((m.1 : ℝ) + 1) * (2 * Real.pi / K)) ∨
      (θ₀ = 0 ∧ m.1 = K - 1) := by
  rintro ⟨θ, hθ, heq⟩
  set Δ : ℝ := 2 * Real.pi / (K : ℝ)
  have hΔ : 0 < Δ := by positivity
  have hm_le : (m.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast m.isLt
  have hKΔ : (K : ℝ) * Δ = 2 * Real.pi := by
    dsimp [Δ]; field_simp [Nat.cast_ne_zero.mpr hK.ne']
  have hθ_Icc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨le_trans (by positivity) hθ.1, hθ.2.trans ?_⟩
    rw [← hKΔ]; exact mul_le_mul_of_nonneg_right hm_le hΔ.le
  rcases pcirc_eq_iff_angle hr hθ₀ hθ_Icc heq with rfl | ⟨rfl, rfl⟩
  · exact Or.inl hθ
  · right; refine ⟨rfl, ?_⟩
    have hge : (K : ℝ) * Δ ≤ ((m.1 : ℝ) + 1) * Δ := by linarith [hKΔ, hθ.2]
    have hK_le : K ≤ m.1 + 1 := by exact_mod_cast le_of_mul_le_mul_right hge hΔ
    have := m.isLt; omega

private lemma exists_adj_pair_of_hits {K : ℕ} (hK : 2 ≤ K) {r θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) {m₁ m₂ : Fin K} (hm : m₁ ≠ m₂)
    (h₁ : ∃ θ ∈ Icc ((m₁.1 : ℝ) * (2 * Real.pi / K)) (((m₁.1 : ℝ) + 1) * (2 * Real.pi / K)),
      pcirc r θ = pcirc r θ₀)
    (h₂ : ∃ θ ∈ Icc ((m₂.1 : ℝ) * (2 * Real.pi / K)) (((m₂.1 : ℝ) + 1) * (2 * Real.pi / K)),
      pcirc r θ = pcirc r θ₀) :
    ∃ m_l m_r : Fin K, (m_l = m₁ ∧ m_r = m₂ ∨ m_l = m₂ ∧ m_r = m₁) ∧
      m_l.1 = (if m_r.1 = 0 then K - 1 else m_r.1 - 1) ∧
      pcirc r ((m_r.1 : ℝ) * (2 * Real.pi / K)) = pcirc r θ₀ := by
  have hK0 : 0 < K := by omega
  set Δ : ℝ := 2 * Real.pi / (K : ℝ)
  have hΔ : 0 < Δ := by positivity
  have ha₁ := angleHitsCell_cases hK0 hr hθ₀ h₁
  have ha₂ := angleHitsCell_cases hK0 hr hθ₀ h₂
  by_cases hz0 : θ₀ = 0
  · subst hz0
    have hzero : ∀ m : Fin K,
        (0 ∈ Icc ((m.1 : ℝ) * Δ) (((m.1 : ℝ) + 1) * Δ) ∨ (0 : ℝ) = 0 ∧ m.1 = K - 1) →
        m.1 = 0 ∨ m.1 = K - 1 := fun m hm_hit ↦ by
      rcases hm_hit with ⟨hlo, _⟩ | ⟨_, hmK⟩
      · left; by_contra hne
        have hpos : (1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
      · exact Or.inr hmK
    rcases hzero m₁ ha₁ with hm₁ | hm₁ <;> rcases hzero m₂ ha₂ with hm₂ | hm₂
    · exact absurd (Fin.ext (hm₁.trans hm₂.symm)) hm
    · exact ⟨m₂, m₁, Or.inr ⟨rfl, rfl⟩, by simp [hm₁, hm₂], by simp [hm₁]⟩
    · exact ⟨m₁, m₂, Or.inl ⟨rfl, rfl⟩, by simp [hm₁, hm₂], by simp [hm₂]⟩
    · exact absurd (Fin.ext (hm₁.trans hm₂.symm)) hm
  · have hmem₁ : θ₀ ∈ Icc ((m₁.1 : ℝ) * Δ) (((m₁.1 : ℝ) + 1) * Δ) :=
      ha₁.resolve_right fun h ↦ hz0 h.1
    have hmem₂ : θ₀ ∈ Icc ((m₂.1 : ℝ) * Δ) (((m₂.1 : ℝ) + 1) * Δ) :=
      ha₂.resolve_right fun h ↦ hz0 h.1
    have hne : m₁.1 ≠ m₂.1 := fun h ↦ hm (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h12 : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
      have heq_mul : ((m₁.1 : ℝ) + 1) * Δ = (m₂.1 : ℝ) * Δ := by
        nlinarith [hmem₁.2, hmem₂.1]
      have hsucc : m₁.1 + 1 = m₂.1 := by
        exact_mod_cast mul_right_cancel₀ hΔ.ne' heq_mul
      have hm₂0 : m₂.1 ≠ 0 := by omega
      have hθ_eq : (m₂.1 : ℝ) * Δ = θ₀ := by linarith [hmem₁.2, hmem₂.1]
      exact ⟨m₁, m₂, Or.inl ⟨rfl, rfl⟩, by simp [hm₂0]; omega, by rw [hθ_eq]⟩
    · have h21 : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hgt
      have heq_mul : ((m₂.1 : ℝ) + 1) * Δ = (m₁.1 : ℝ) * Δ := by
        nlinarith [hmem₂.2, hmem₁.1]
      have hsucc : m₂.1 + 1 = m₁.1 := by
        exact_mod_cast mul_right_cancel₀ hΔ.ne' heq_mul
      have hm₁0 : m₁.1 ≠ 0 := by omega
      have hθ_eq : (m₁.1 : ℝ) * Δ = θ₀ := by linarith [hmem₂.2, hmem₁.1]
      exact ⟨m₂, m₁, Or.inr ⟨rfl, rfl⟩, by simp [hm₁0]; omega, by rw [hθ_eq]⟩

private lemma inner_same_k_diff_color {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool)
    {k : Fin M_rad} {j₁ j₂ : Fin (64 * N_sub)} {z : ℂ}
    (hz₁ : z ∈ (GarnettFineCell.inner k j₁ : GarnettFineCell M_rad N_rad N_sub).cellSet r_core)
    (hz₂ : z ∈ (GarnettFineCell.inner k j₂ : GarnettFineCell M_rad N_rad N_sub).cellSet r_core)
    (hcol : color (.inner k j₁) ≠ color (.inner k j₂)) :
    ∃ e : GarnettFineEdge M_rad N_rad N_sub,
      color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧ z ∈ (e.toSubarc r_core).arc := by
  have hjne : j₁ ≠ j₂ := fun h ↦ hcol (by subst h; rfl)
  obtain ⟨θ₀, hθ₀, hzeq⟩ := arg_norm_mul_exp_Ico z
  rw [cellSet_inner_eq, mem_garnettPolarBox_iff] at hz₁ hz₂
  rcases hz₁ with ⟨r₁, hr₁, θ₁, hθ₁, hz₁_eq⟩
  rcases hz₂ with ⟨r₂, hr₂, θ₂, hθ₂, hz₂_eq⟩
  have hrStep := fineInnerRadStep_nonneg hr1 M_rad
  have hr₁_nn : 0 ≤ r₁ := by nlinarith [hr0, hr₁.1]
  have hr₂_nn : 0 ≤ r₂ := by nlinarith [hr0, hr₂.1]
  have hr₁_eq : r₁ = ‖z‖ := by rw [← hz₁_eq, norm_pcirc hr₁_nn]
  have hr₂_eq : r₂ = ‖z‖ := by rw [← hz₂_eq, norm_pcirc hr₂_nn]
  have hz_pos : 0 < ‖z‖ := hr₁_eq ▸ lt_of_lt_of_le hr0 (by nlinarith [hr₁.1])
  have hΔ_eq : fineInnerAngStep N_sub = 2 * Real.pi / ((64 * N_sub : ℕ) : ℝ) := by
    rw [fineInnerAngStep_def]; push_cast; ring
  have hit₁ : ∃ θ ∈ Icc ((j₁.1 : ℝ) * (2 * Real.pi / (64 * N_sub : ℕ)))
      (((j₁.1 : ℝ) + 1) * (2 * Real.pi / (64 * N_sub : ℕ))),
      pcirc ‖z‖ θ = pcirc ‖z‖ θ₀ :=
    ⟨θ₁, hΔ_eq ▸ hθ₁, by
      calc pcirc ‖z‖ θ₁ = pcirc r₁ θ₁ := by rw [hr₁_eq]
        _ = z := hz₁_eq
        _ = pcirc ‖z‖ θ₀ := hzeq⟩
  have hit₂ : ∃ θ ∈ Icc ((j₂.1 : ℝ) * (2 * Real.pi / (64 * N_sub : ℕ)))
      (((j₂.1 : ℝ) + 1) * (2 * Real.pi / (64 * N_sub : ℕ))),
      pcirc ‖z‖ θ = pcirc ‖z‖ θ₀ :=
    ⟨θ₂, hΔ_eq ▸ hθ₂, by
      calc pcirc ‖z‖ θ₂ = pcirc r₂ θ₂ := by rw [hr₂_eq]
        _ = z := hz₂_eq
        _ = pcirc ‖z‖ θ₀ := hzeq⟩
  obtain ⟨j_l, j_r, hord, hadj, hz_ang⟩ :=
    exists_adj_pair_of_hits (by omega : 2 ≤ 64 * N_sub) hz_pos hθ₀ hjne hit₁ hit₂
  refine ⟨GarnettFineEdge.innerRad k j_r, ?_, ?_⟩
  · have hl_eq : (GarnettFineEdge.innerRad k j_r).leftCell hM hN hS = .inner k j_l := by
      rw [leftCell_innerRad_eq]; congr 1; exact Fin.ext hadj.symm
    rw [hl_eq, rightCell_innerRad_eq]
    rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcol
    · exact hcol.symm
  · rw [toSubarc_innerRad_eq, DiskCarlesonSubarc.arc_radial]
    refine ⟨‖z‖, hr₁_eq ▸ hr₁, ?_⟩
    rw [hΔ_eq]; exact hz_ang.trans hzeq.symm

private lemma outer_same_d_i_ordered {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (color : GarnettFineCell M_rad N_rad N_sub → Bool)
    {d : ℕ} {i : Fin N_rad} {b_l b_r : GarnettDyadicBox}
    (hd_l : b_l.depth = d) (hd_r : b_r.depth = d)
    {j_l j_r : Fin (2 * N_sub)} {z : ℂ}
    (hz_r :
      z ∈ (GarnettFineCell.outer b_r i j_r : GarnettFineCell M_rad N_rad N_sub).cellSet r_core)
    (hcol : color (.outer b_l i j_l) ≠ color (.outer b_r i j_r))
    (hadj : b_l.idx * (2 * N_sub) + j_l.1 =
      if b_r.idx * (2 * N_sub) + j_r.1 = 0 then
        32 * 2 ^ d * (2 * N_sub) - 1
      else b_r.idx * (2 * N_sub) + j_r.1 - 1)
    (hz_ang : pcirc ‖z‖ (((b_r.idx * (2 * N_sub) + j_r.1 : ℕ) : ℝ) *
      (2 * Real.pi / ((32 * 2 ^ d * (2 * N_sub) : ℕ) : ℝ))) = z) :
    ∃ e : GarnettFineEdge M_rad N_rad N_sub,
      color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧ z ∈ (e.toSubarc r_core).arc := by
  have hS0 : 0 < 2 * N_sub := by omega
  let K : ℕ := 32 * 2 ^ d * (2 * N_sub)
  let m_l : ℕ := b_l.idx * (2 * N_sub) + j_l.1
  let m_r : ℕ := b_r.idx * (2 * N_sub) + j_r.1
  have hleft_is_l : (GarnettFineEdge.outerRad b_r i j_r).leftCell hM hN hS = .outer b_l i j_l := by
    rw [leftCell_outerRad_eq]
    by_cases hj0 : j_r.1 = 0
    · rw [ite_eq_left hj0]
      by_cases hbr0 : b_r.idx = 0
      · have hmr0 : m_r = 0 := by dsimp [m_r]; rw [hbr0, hj0, zero_mul, add_zero]
        have hml_val : m_l = K - 1 := by simpa [m_l, m_r, K, hmr0] using hadj
        have hpow : 0 < 32 * 2 ^ d := by positivity
        have h2S : (2 * N_sub - 1) + 1 = 2 * N_sub := by omega
        have hK1 : K - 1 = (2 * N_sub) * (32 * 2 ^ d - 1) + (2 * N_sub - 1) := by
          calc K - 1 = (32 * 2 ^ d * (2 * N_sub)) - 1 := rfl
            _ = (((32 * 2 ^ d - 1) + 1) * (2 * N_sub)) - 1 := by
                rw [Nat.sub_add_cancel hpow]
            _ = ((32 * 2 ^ d - 1) * (2 * N_sub) + ((2 * N_sub - 1) + 1)) - 1 := by
                rw [add_mul, one_mul, h2S]
            _ = (2 * N_sub) * (32 * 2 ^ d - 1) + (2 * N_sub - 1) := by
                rw [mul_comm (32 * 2 ^ d - 1)]; omega
        have hdiv : m_l / (2 * N_sub) = 32 * 2 ^ d - 1 := by
          rw [hml_val, hK1, Nat.mul_add_div hS0,
            Nat.div_eq_of_lt (by omega : 2 * N_sub - 1 < 2 * N_sub), add_zero]
        have hmod : m_l % (2 * N_sub) = 2 * N_sub - 1 := by
          rw [hml_val, hK1, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : 2 * N_sub - 1 < 2 * N_sub)]
        have hm_l_div : m_l / (2 * N_sub) = b_l.idx := by
          dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_div hS0,
            Nat.div_eq_of_lt j_l.isLt, add_zero]
        have hm_l_mod : m_l % (2 * N_sub) = j_l.1 := by
          dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_mod, Nat.mod_eq_of_lt j_l.isLt]
        have hb_eq : (⟨b_r.depth, if b_r.idx = 0 then 32 * 2 ^ b_r.depth - 1 else b_r.idx - 1,
            by have := b_r.idx_lt; split_ifs; omega⟩ : GarnettDyadicBox) = b_l :=
          GarnettDyadicBox.ext (hd_r.trans hd_l.symm)
            (by dsimp; rw [ite_eq_left hbr0, hd_r, ← hdiv, hm_l_div])
        have hj_eq : (⟨2 * N_sub - 1, by omega⟩ : Fin (2 * N_sub)) = j_l :=
          Fin.ext (by dsimp; rw [← hmod, hm_l_mod])
        rw [hb_eq, hj_eq]
      · have hmr_pos : m_r ≠ 0 := by
          intro h0; have : b_r.idx * (2 * N_sub) + j_r.1 = 0 := h0
          have : b_r.idx * (2 * N_sub) = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with hb0 | h20
          · exact hbr0 hb0
          · omega
        have hml_val : m_l = m_r - 1 := hadj.trans (ite_eq_right hmr_pos)
        have hbr_pos : 0 < b_r.idx := Nat.pos_of_ne_zero hbr0
        have h2S : (2 * N_sub - 1) + 1 = 2 * N_sub := by omega
        have hml_split : m_l = (2 * N_sub) * (b_r.idx - 1) + (2 * N_sub - 1) := by
          calc m_l = m_r - 1 := hml_val
            _ = (b_r.idx * (2 * N_sub) + 0) - 1 := by simp [m_r, hj0]
            _ = (((b_r.idx - 1) + 1) * (2 * N_sub)) - 1 := by
                rw [add_zero, Nat.sub_add_cancel hbr_pos]
            _ = ((b_r.idx - 1) * (2 * N_sub) + ((2 * N_sub - 1) + 1)) - 1 := by
                rw [add_mul, one_mul, h2S]
            _ = (2 * N_sub) * (b_r.idx - 1) + (2 * N_sub - 1) := by
                rw [mul_comm (b_r.idx - 1)]; omega
        have hdiv : m_l / (2 * N_sub) = b_r.idx - 1 := by
          rw [hml_split, Nat.mul_add_div hS0,
            Nat.div_eq_of_lt (by omega : 2 * N_sub - 1 < 2 * N_sub), add_zero]
        have hmod : m_l % (2 * N_sub) = 2 * N_sub - 1 := by
          rw [hml_split, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : 2 * N_sub - 1 < 2 * N_sub)]
        have hm_l_div : m_l / (2 * N_sub) = b_l.idx := by
          dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_div hS0,
            Nat.div_eq_of_lt j_l.isLt, add_zero]
        have hm_l_mod : m_l % (2 * N_sub) = j_l.1 := by
          dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_mod, Nat.mod_eq_of_lt j_l.isLt]
        have hb_eq : (⟨b_r.depth, if b_r.idx = 0 then 32 * 2 ^ b_r.depth - 1 else b_r.idx - 1,
            by have := b_r.idx_lt; split_ifs; omega⟩ : GarnettDyadicBox) = b_l :=
          GarnettDyadicBox.ext (hd_r.trans hd_l.symm)
            (by dsimp; rw [ite_eq_right hbr0, ← hdiv, hm_l_div])
        have hj_eq : (⟨2 * N_sub - 1, by omega⟩ : Fin (2 * N_sub)) = j_l :=
          Fin.ext (by dsimp; rw [← hmod, hm_l_mod])
        rw [hb_eq, hj_eq]
    · rw [ite_eq_right hj0]
      have hmr_pos : m_r ≠ 0 := by
        intro h0; have : b_r.idx * (2 * N_sub) + j_r.1 = 0 := h0; omega
      have hml_val : m_l = m_r - 1 := hadj.trans (ite_eq_right hmr_pos)
      have hml_split : m_l = (2 * N_sub) * b_r.idx + (j_r.1 - 1) := by
        calc m_l = m_r - 1 := hml_val
          _ = (b_r.idx * (2 * N_sub) + j_r.1) - 1 := rfl
          _ = (2 * N_sub) * b_r.idx + (j_r.1 - 1) := by
              rw [mul_comm b_r.idx]; have := Nat.pos_of_ne_zero hj0; omega
      have hdiv : m_l / (2 * N_sub) = b_r.idx := by
        rw [hml_split, Nat.mul_add_div hS0,
          Nat.div_eq_of_lt (by have := j_r.isLt; omega : j_r.1 - 1 < 2 * N_sub), add_zero]
      have hmod : m_l % (2 * N_sub) = j_r.1 - 1 := by
        rw [hml_split, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by have := j_r.isLt; omega : j_r.1 - 1 < 2 * N_sub)]
      have hm_l_div : m_l / (2 * N_sub) = b_l.idx := by
        dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_div hS0,
          Nat.div_eq_of_lt j_l.isLt, add_zero]
      have hm_l_mod : m_l % (2 * N_sub) = j_l.1 := by
        dsimp [m_l]; rw [mul_comm b_l.idx, Nat.mul_add_mod, Nat.mod_eq_of_lt j_l.isLt]
      have hb_eq : b_r = b_l :=
        GarnettDyadicBox.ext (hd_r.trans hd_l.symm) (by rw [← hdiv, hm_l_div])
      have hj_eq : (⟨j_r.1 - 1, by have := j_r.isLt; omega⟩ : Fin (2 * N_sub)) = j_l :=
        Fin.ext (by dsimp; rw [← hmod, hm_l_mod])
      rw [hb_eq, hj_eq]
  refine ⟨GarnettFineEdge.outerRad b_r i j_r, ?_, ?_⟩
  · rw [hleft_is_l, rightCell_outerRad_eq]; exact hcol
  · rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hz_r
    rcases hz_r with ⟨r, hr, _, _, rfl⟩
    have hrStep := fineOuterRadStep_nonneg b_r N_rad
    have hr_nn : 0 ≤ r := by nlinarith [b_r.radLo_pos, hr.1]
    rw [norm_pcirc hr_nn] at hz_ang
    have hleft : b_r.angleLeft + (j_r.1 : ℝ) * fineOuterAngStep b_r N_sub =
        ((b_r.idx * (2 * N_sub) + j_r.1 : ℕ) : ℝ) *
          (2 * Real.pi / ((32 * 2 ^ d * (2 * N_sub) : ℕ) : ℝ)) := by
      have h1 : fineOuterAngStep b_r N_sub =
          2 * Real.pi / ((32 * 2 ^ d * (2 * N_sub) : ℕ) : ℝ) := by
        rw [fineOuterAngStep_def, GarnettDyadicBox.width_def, hd_r]
        push_cast; ring
      have h2 : b_r.angleLeft = ((b_r.idx * (2 * N_sub) : ℕ) : ℝ) *
          (2 * Real.pi / ((32 * 2 ^ d * (2 * N_sub) : ℕ) : ℝ)) := by
        rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def, hd_r]; push_cast
        field_simp [pow_ne_zero, show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]
      rw [h1, h2]; push_cast; ring
    rw [toSubarc_outerRad_eq, DiskCarlesonSubarc.arc_radial]
    refine ⟨r, hr, ?_⟩
    rw [hleft]; exact hz_ang

private lemma outer_same_d_i_diff_color {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (color : GarnettFineCell M_rad N_rad N_sub → Bool)
    {d : ℕ} {i : Fin N_rad} {b₁ b₂ : GarnettDyadicBox} (hd₁ : b₁.depth = d) (hd₂ : b₂.depth = d)
    {j₁ j₂ : Fin (2 * N_sub)} {z : ℂ}
    (hz₁ : z ∈ (GarnettFineCell.outer b₁ i j₁ : GarnettFineCell M_rad N_rad N_sub).cellSet r_core)
    (hz₂ : z ∈ (GarnettFineCell.outer b₂ i j₂ : GarnettFineCell M_rad N_rad N_sub).cellSet r_core)
    (hcol : color (.outer b₁ i j₁) ≠ color (.outer b₂ i j₂)) :
    ∃ e : GarnettFineEdge M_rad N_rad N_sub,
      color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧ z ∈ (e.toSubarc r_core).arc := by
  have hS0 : 0 < 2 * N_sub := by omega
  let K : ℕ := 32 * 2 ^ d * (2 * N_sub)
  have hK2 : 2 ≤ K := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    dsimp [K]; nlinarith
  let m₁ : Fin K := ⟨b₁.idx * (2 * N_sub) + j₁.1, by
    have := hd₁ ▸ b₁.idx_lt; have := j₁.isLt; dsimp [K]; nlinarith⟩
  let m₂ : Fin K := ⟨b₂.idx * (2 * N_sub) + j₂.1, by
    have := hd₂ ▸ b₂.idx_lt; have := j₂.isLt; dsimp [K]; nlinarith⟩
  have hmne : m₁ ≠ m₂ := fun hm ↦ by
    have hval : m₁.1 = m₂.1 := congrArg Fin.val hm
    have hb₁ := Nat.mul_add_div hS0 b₁.idx j₁.1
    have hb₂ := Nat.mul_add_div hS0 b₂.idx j₂.1
    rw [mul_comm (2 * N_sub)] at hb₁ hb₂
    rw [Nat.div_eq_of_lt j₁.isLt, add_zero] at hb₁
    rw [Nat.div_eq_of_lt j₂.isLt, add_zero] at hb₂
    have hidx : b₁.idx = b₂.idx := by dsimp [m₁, m₂] at hval; rw [hval] at hb₁; omega
    have hb_eq : b₁ = b₂ := GarnettDyadicBox.ext (hd₁.trans hd₂.symm) hidx
    have hj_eq : j₁ = j₂ := Fin.ext (by dsimp [m₁, m₂] at hval; rw [hidx] at hval; omega)
    subst hb_eq hj_eq; exact hcol rfl
  obtain ⟨θ₀, hθ₀, hzeq⟩ := arg_norm_mul_exp_Ico z
  have hz₁' := hz₁; have hz₂' := hz₂
  rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hz₁' hz₂'
  rcases hz₁' with ⟨r₁, hr₁, θ₁, hθ₁, hz₁_eq⟩
  rcases hz₂' with ⟨r₂, hr₂, θ₂, hθ₂, hz₂_eq⟩
  have hrStep₁ := fineOuterRadStep_nonneg b₁ N_rad
  have hrStep₂ := fineOuterRadStep_nonneg b₂ N_rad
  have hr₁_eq : r₁ = ‖z‖ := by
    rw [← hz₁_eq, norm_pcirc (by nlinarith [b₁.radLo_pos, hr₁.1])]
  have hr₂_eq : r₂ = ‖z‖ := by
    rw [← hz₂_eq, norm_pcirc (by nlinarith [b₂.radLo_pos, hr₂.1])]
  have hz_pos : 0 < ‖z‖ := hr₁_eq ▸ lt_of_lt_of_le b₁.radLo_pos (by nlinarith [hr₁.1])
  have ang_eq : ∀ (b : GarnettDyadicBox) (hb : b.depth = d) (j : Fin (2 * N_sub)),
      fineOuterAngStep b N_sub = 2 * Real.pi / (K : ℝ) ∧
      b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub =
        ((b.idx * (2 * N_sub) + j.1 : ℕ) : ℝ) * (2 * Real.pi / (K : ℝ)) := fun b hb j ↦ by
    have h1 : fineOuterAngStep b N_sub = 2 * Real.pi / (K : ℝ) := by
      rw [fineOuterAngStep_def, GarnettDyadicBox.width_def, hb]
      dsimp [K]; push_cast; ring
    have h2 : b.angleLeft = ((b.idx * (2 * N_sub) : ℕ) : ℝ) * (2 * Real.pi / (K : ℝ)) := by
      rw [GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def, hb]
      dsimp [K]; push_cast
      field_simp [pow_ne_zero, show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]
    refine ⟨h1, ?_⟩; rw [h1, h2]; push_cast; ring
  have hθ₁' : θ₁ ∈ Icc ((m₁.1 : ℝ) * (2 * Real.pi / (K : ℝ)))
      (((m₁.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))) := by
    obtain ⟨ha, hl⟩ := ang_eq b₁ hd₁ j₁
    have hm₁_eq : (m₁.1 : ℝ) * (2 * Real.pi / (K : ℝ)) =
        b₁.angleLeft + (j₁.1 : ℝ) * fineOuterAngStep b₁ N_sub := hl.symm
    rw [add_mul, one_mul, hm₁_eq, ← ha]
    exact ⟨hθ₁.1, by linarith [hθ₁.2]⟩
  have hθ₂' : θ₂ ∈ Icc ((m₂.1 : ℝ) * (2 * Real.pi / (K : ℝ)))
      (((m₂.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))) := by
    obtain ⟨ha, hl⟩ := ang_eq b₂ hd₂ j₂
    have hm₂_eq : (m₂.1 : ℝ) * (2 * Real.pi / (K : ℝ)) =
        b₂.angleLeft + (j₂.1 : ℝ) * fineOuterAngStep b₂ N_sub := hl.symm
    rw [add_mul, one_mul, hm₂_eq, ← ha]
    exact ⟨hθ₂.1, by linarith [hθ₂.2]⟩
  have hit₁ : ∃ θ ∈ Icc ((m₁.1 : ℝ) * (2 * Real.pi / (K : ℝ)))
      (((m₁.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))), pcirc ‖z‖ θ = pcirc ‖z‖ θ₀ :=
    ⟨θ₁, hθ₁', by
      calc pcirc ‖z‖ θ₁ = pcirc r₁ θ₁ := by rw [hr₁_eq]
        _ = z := hz₁_eq
        _ = pcirc ‖z‖ θ₀ := hzeq⟩
  have hit₂ : ∃ θ ∈ Icc ((m₂.1 : ℝ) * (2 * Real.pi / (K : ℝ)))
      (((m₂.1 : ℝ) + 1) * (2 * Real.pi / (K : ℝ))), pcirc ‖z‖ θ = pcirc ‖z‖ θ₀ :=
    ⟨θ₂, hθ₂', by
      calc pcirc ‖z‖ θ₂ = pcirc r₂ θ₂ := by rw [hr₂_eq]
        _ = z := hz₂_eq
        _ = pcirc ‖z‖ θ₀ := hzeq⟩
  obtain ⟨m_l, m_r, hord, hadj, hz_ang⟩ :=
    exists_adj_pair_of_hits hK2 hz_pos hθ₀ hmne hit₁ hit₂
  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact outer_same_d_i_ordered hM hN hS color hd₁ hd₂ hz₂ hcol hadj (hz_ang.trans hzeq.symm)
  · exact outer_same_d_i_ordered hM hN hS color hd₂ hd₁ hz₁ hcol.symm hadj (hz_ang.trans hzeq.symm)

private lemma dyadRad_eq_radLo (b : GarnettDyadicBox) :
    b.radLo = 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) := by
  rw [GarnettDyadicBox.radLo_def, GarnettDyadicBox.width_def]

private lemma dyadRad_eq_radHi (b : GarnettDyadicBox) :
    b.radHi = 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (b.depth + 1)) := by
  rw [GarnettDyadicBox.radHi_def, GarnettDyadicBox.width_def, pow_succ]; ring

private lemma cell_norm_bounds {M_rad N_rad N_sub : ℕ} {r_core : ℝ}
    (_hr0 : 0 ≤ r_core) (hr1 : r_core < annulusRadLo)
    {c : GarnettFineCell M_rad N_rad N_sub} {z : ℂ} (hz : z ∈ c.cellSet r_core) :
    match c with
    | .core => ‖z‖ ≤ r_core
    | .inner k _ =>
        ‖z‖ ∈ Icc (r_core + (k.1 : ℝ) * fineInnerRadStep r_core M_rad)
          (r_core + ((k.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad) ∧
        r_core ≤ ‖z‖ ∧ ‖z‖ ≤ annulusRadLo
    | .outer b i _ =>
        ‖z‖ ∈ Icc (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N_rad)
          (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_rad) ∧
        b.radLo ≤ ‖z‖ ∧ ‖z‖ ≤ b.radHi ∧ annulusRadLo ≤ ‖z‖ := by
  cases c with
  | core => simpa [GarnettFineCell.cellSet_core, mem_closedBall_zero_iff] using hz
  | inner k j =>
      rw [cellSet_inner_eq, mem_garnettPolarBox_iff] at hz
      rcases hz with ⟨r, hr, _, _, rfl⟩
      have hM : 0 < M_rad := Nat.zero_lt_of_lt k.isLt
      have hrStep := fineInnerRadStep_nonneg hr1 M_rad
      have hr_nn : 0 ≤ r := by nlinarith [hr.1]
      rw [norm_pcirc hr_nn]
      have hhi := fineInner_rad_hi_le hr1 k.isLt hM; push_cast at hhi
      exact ⟨hr, by nlinarith [hr.1], hr.2.trans hhi⟩
  | outer b i j =>
      rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hz
      rcases hz with ⟨r, hr, _, _, rfl⟩
      have hN : 0 < N_rad := Nat.zero_lt_of_lt i.isLt
      have hrStep := fineOuterRadStep_nonneg b N_rad
      have hr_nn : 0 ≤ r := by nlinarith [b.radLo_pos, hr.1]
      rw [norm_pcirc hr_nn]
      have hhi := fineOuter_rad_hi_le b i.isLt hN; push_cast at hhi
      exact ⟨hr, by nlinarith [hr.1], hr.2.trans hhi,
        (garnettDyadicBox_annulusRadLo_le_radLo b).trans (by nlinarith [hr.1])⟩

private lemma exists_boundary_edge_of_cells_mem {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) {z : ℂ}
    (c₁ c₂ : GarnettFineCell M_rad N_rad N_sub)
    (hz₁ : z ∈ c₁.cellSet r_core) (hz₂ : z ∈ c₂.cellSet r_core)
    (hcol : color c₁ ≠ color c₂) :
    ∃ e : GarnettFineEdge M_rad N_rad N_sub,
      color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧ z ∈ (e.toSubarc r_core).arc := by
  have hcore_core : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
      ‖z‖ < r_core → c = .core := fun c hc hzlt ↦ by
    cases c with
    | core => rfl
    | inner k j => have hbd := cell_norm_bounds hr0.le hr1 hc; linarith [hbd.2.1]
    | outer b i j => have hbd := cell_norm_bounds hr0.le hr1 hc; linarith [hbd.2.2.2]
  have hnorm_ge_core : r_core ≤ ‖z‖ := by
    by_contra! hlt
    exact hcol (by rw [hcore_core c₁ hz₁ hlt, hcore_core c₂ hz₂ hlt])
  rcases eq_or_lt_of_le hnorm_ge_core with hr_eq_core | hr_gt_core
  · have hstep := fineInnerRadStep_pos hr1 (by omega : 0 < M_rad)
    have hcore_edge : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
        color c ≠ color .core →
        ∃ e : GarnettFineEdge M_rad N_rad N_sub,
          color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧
          z ∈ (e.toSubarc r_core).arc := fun c hc hcc ↦ by
      cases c with
      | core => exact absurd rfl hcc
      | outer b i j => have hbd := cell_norm_bounds hr0.le hr1 hc; linarith [hbd.2.2.2]
      | inner k j =>
          have hbd := cell_norm_bounds hr0.le hr1 hc
          have hk0 : k.1 = 0 := by
            by_contra hk
            have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
            nlinarith [hbd.1.1]
          have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          refine ⟨.coreCirc j, ?_, ?_⟩
          · rw [leftCell_coreCirc_eq, rightCell_coreCirc_eq, ← hkeq]
            exact hcc.symm
          · rw [cellSet_inner_eq, mem_garnettPolarBox_iff] at hc
            rcases hc with ⟨r, hr, θ, hθ, rfl⟩
            have hr_nn : 0 ≤ r := by nlinarith [hr.1, hstep]
            rw [norm_pcirc hr_nn] at hr_eq_core
            rw [toSubarc_coreCirc_eq, DiskCarlesonSubarc.arc_circular]
            exact ⟨θ, hθ, by rw [hr_eq_core]⟩
    by_cases hc1 : color c₁ ≠ color .core
    · exact hcore_edge c₁ hz₁ hc1
    · push Not at hc1
      exact hcore_edge c₂ hz₂ (by rw [← hc1]; exact hcol.symm)
  · rcases lt_trichotomy ‖z‖ annulusRadLo with hr_lt_ann | hr_eq_ann | hr_gt_ann
    · have only_inner : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
          ∃ k j, c = .inner k j := fun c hc ↦ by
        cases c with
        | core => have := cell_norm_bounds hr0.le hr1 hc; linarith
        | inner k j => exact ⟨k, j, rfl⟩
        | outer b i j => have := cell_norm_bounds hr0.le hr1 hc; linarith [this.2.2.2]
      obtain ⟨k₁, j₁, rfl⟩ := only_inner c₁ hz₁
      obtain ⟨k₂, j₂, rfl⟩ := only_inner c₂ hz₂
      have reduce_inner : ∀ (ka : Fin M_rad) (ja : Fin (64 * N_sub)) (kb : Fin M_rad)
          (jb : Fin (64 * N_sub)),
          z ∈ (GarnettFineCell.inner ka ja : GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
          z ∈ (GarnettFineCell.inner kb jb : GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
          color (.inner ka ja) ≠ color (.inner kb jb) → ka.1 ≤ kb.1 →
          ∃ e : GarnettFineEdge M_rad N_rad N_sub,
            color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧
            z ∈ (e.toSubarc r_core).arc := fun ka ja kb jb hza hzb hcc hle ↦ by
        rcases eq_or_lt_of_le hle with hkeq | hklt
        · have hk : ka = kb := Fin.ext hkeq
          subst hk
          exact inner_same_k_diff_color hM hN hS hr0 hr1 color hza hzb hcc
        · have hstep := fineInnerRadStep_pos hr1 (by omega : 0 < M_rad)
          have hbda := (cell_norm_bounds hr0.le hr1 hza).1
          have hbdb := (cell_norm_bounds hr0.le hr1 hzb).1
          have hle_mul : (kb.1 : ℝ) * fineInnerRadStep r_core M_rad ≤
              ((ka.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad := by linarith [hbda.2, hbdb.1]
          have hkb_le : kb.1 ≤ ka.1 + 1 :=
            by exact_mod_cast le_of_mul_le_mul_right hle_mul hstep
          have hsucc : kb.1 = ka.1 + 1 := by omega
          have hcast : (kb.1 : ℝ) = (ka.1 : ℝ) + 1 := by exact_mod_cast hsucc
          rw [hcast] at hbdb
          have hr_eq : ‖z‖ = r_core + ((ka.1 : ℝ) + 1) * fineInnerRadStep r_core M_rad := by
            linarith [hbda.2, hbdb.1]
          let k' : Fin (M_rad - 1) := ⟨ka.1, by have := kb.isLt; omega⟩
          let e : GarnettFineEdge M_rad N_rad N_sub := .innerCirc k' jb
          have he_left : e.leftCell hM hN hS = .inner ka jb := by
            rw [leftCell_innerCirc_eq]
          have he_right : e.rightCell hM hN hS = .inner kb jb := by
            rw [rightCell_innerCirc_eq]; congr 1; exact Fin.ext hsucc.symm
          have hz_arc : z ∈ (e.toSubarc r_core).arc := by
            rw [cellSet_inner_eq, mem_garnettPolarBox_iff] at hzb
            rcases hzb with ⟨r, hr, θ, hθ, rfl⟩
            have hr_nn : 0 ≤ r := by nlinarith [hr.1]
            rw [norm_pcirc hr_nn] at hr_eq
            rw [toSubarc_innerCirc_eq, DiskCarlesonSubarc.arc_circular]
            exact ⟨θ, hθ, by rw [hr_eq]⟩
          by_cases hmid : color (.inner ka jb) = color (.inner kb jb)
          · have hz_mid := fineEdge_arc_subset_leftCell hM hN hS hr0.le hr1 e hz_arc
            rw [he_left] at hz_mid
            exact inner_same_k_diff_color hM hN hS hr0 hr1 color hza hz_mid
              (by rw [hmid]; exact hcc)
          · exact ⟨e, by rw [he_left, he_right]; exact hmid, hz_arc⟩
      rcases le_total k₁.1 k₂.1 with h12 | h21
      · exact reduce_inner k₁ j₁ k₂ j₂ hz₁ hz₂ hcol h12
      · exact reduce_inner k₂ j₂ k₁ j₁ hz₂ hz₁ hcol.symm h21
    · have to_inner_top : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
          (∃ j : Fin (64 * N_sub), c = .inner ⟨M_rad - 1, by omega⟩ j) ∨
          (∃ e : GarnettFineEdge M_rad N_rad N_sub,
            e.rightCell hM hN hS = c ∧ z ∈ (e.toSubarc r_core).arc ∧
            ∃ j : Fin (64 * N_sub), e.leftCell hM hN hS = .inner ⟨M_rad - 1, by omega⟩ j) :=
        fun c hc ↦ by
        cases c with
        | core => have := cell_norm_bounds hr0.le hr1 hc; linarith
        | inner k j =>
            have hstep := fineInnerRadStep_pos hr1 (by omega : 0 < M_rad)
            have hbd := (cell_norm_bounds hr0.le hr1 hc).1
            have hM0 : 0 < M_rad := by omega
            have hfull : r_core + (M_rad : ℝ) * fineInnerRadStep r_core M_rad = annulusRadLo := by
              rw [fineInnerRadStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM0.ne')]; ring
            have hle : (M_rad : ℝ) ≤ (k.1 : ℝ) + 1 := by nlinarith [hbd.2, hr_eq_ann, hfull]
            have hk_ge : M_rad ≤ k.1 + 1 := by exact_mod_cast hle
            have hklt := k.isLt
            have hk_eq : k = ⟨M_rad - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Or.inl ⟨j, by rw [hk_eq]⟩
        | outer b i j =>
            have hb0 : b.depth = 0 := by
              by_contra hne
              have := garnettDyadicBox_annulusRadLo_lt_radLo (Nat.pos_of_ne_zero hne)
              have hbd := cell_norm_bounds hr0.le hr1 hc
              linarith [hbd.2.1]
            have hstep := fineOuterRadStep_pos b (by omega : 0 < N_rad)
            have hbd := (cell_norm_bounds hr0.le hr1 hc).1
            have hbrad : b.radLo = annulusRadLo := garnettDyadicBox_radLo_eq_annulusRadLo hb0
            have hi0 : i.1 = 0 := by
              by_contra hi
              have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
              nlinarith [hbd.1, hbrad, hr_eq_ann]
            have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
            have hS0 : 0 < 2 * N_sub := by omega
            let j_ann : Fin (64 * N_sub) := ⟨b.idx * (2 * N_sub) + j.1, by
              have hb32 : b.idx < 32 := by simpa [hb0] using b.idx_lt
              have := j.isLt; nlinarith⟩
            refine Or.inr ⟨.annCirc j_ann, ?_, ?_, j_ann, ?_⟩
            · rw [rightCell_annCirc_eq]
              have hdiv : j_ann.1 / (2 * N_sub) = b.idx := by
                dsimp [j_ann]; rw [mul_comm b.idx, Nat.mul_add_div hS0,
                  Nat.div_eq_of_lt j.isLt, add_zero]
              have hmod : j_ann.1 % (2 * N_sub) = j.1 := by
                dsimp [j_ann]; rw [mul_comm b.idx, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
              have hbeq : (⟨0, j_ann.1 / (2 * N_sub), by
                  have hj := j_ann.isLt
                  simpa using (Nat.div_lt_iff_lt_mul hS0).mpr (by nlinarith)⟩ : GarnettDyadicBox) =
                  b := GarnettDyadicBox.ext hb0.symm hdiv
              have hjeq : (⟨j_ann.1 % (2 * N_sub), Nat.mod_lt _ hS0⟩ : Fin (2 * N_sub)) = j :=
                Fin.ext hmod
              rw [hbeq, hieq, hjeq]
            · rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hc
              rcases hc with ⟨r, hr, θ, hθ, rfl⟩
              have hr_nn : 0 ≤ r := by nlinarith [b.radLo_pos, hr.1, hstep]
              rw [norm_pcirc hr_nn] at hr_eq_ann
              have hang : fineOuterAngStep b N_sub = fineInnerAngStep N_sub := by
                rw [fineOuterAngStep_def, fineInnerAngStep_def,
                  GarnettDyadicBox.width_def, hb0, pow_zero, mul_one]; ring
              have hleft : (j_ann.1 : ℝ) * fineInnerAngStep N_sub =
                  b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b N_sub := by
                dsimp [j_ann]
                rw [hang, GarnettDyadicBox.angleLeft_def, GarnettDyadicBox.width_def, hb0,
                  pow_zero, mul_one, fineInnerAngStep_def]
                push_cast
                field_simp [show (N_sub : ℝ) ≠ 0 by exact_mod_cast (by omega : N_sub ≠ 0)]; ring
              rw [toSubarc_annCirc_eq, DiskCarlesonSubarc.arc_circular]
              refine ⟨θ, ?_, ?_⟩
              · refine ⟨by linarith [hθ.1], ?_⟩
                rw [add_mul, one_mul, hleft, ← hang]
                linarith [hθ.2]
              · rw [hr_eq_ann]
            · rw [leftCell_annCirc_eq]
      have step_to_inner : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
          (∃ e : GarnettFineEdge M_rad N_rad N_sub,
            color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧
            z ∈ (e.toSubarc r_core).arc) ∨
          (∃ j : Fin (64 * N_sub),
            z ∈ (GarnettFineCell.inner ⟨M_rad - 1, by omega⟩ j :
              GarnettFineCell M_rad N_rad N_sub).cellSet r_core ∧
            color (.inner ⟨M_rad - 1, by omega⟩ j) = color c) := fun c hc ↦ by
        rcases to_inner_top c hc with ⟨j, rfl⟩ | ⟨e, her, harc, j, hel⟩
        · exact Or.inr ⟨j, hc, rfl⟩
        · by_cases hce : color (e.leftCell hM hN hS) = color (e.rightCell hM hN hS)
          · have hz_l := fineEdge_arc_subset_leftCell hM hN hS hr0.le hr1 e harc
            rw [hel] at hz_l hce
            rw [her] at hce
            exact Or.inr ⟨j, hz_l, hce⟩
          · exact Or.inl ⟨e, hce, harc⟩
      rcases step_to_inner c₁ hz₁ with hwin | ⟨j₁, hz₁', hcol₁⟩
      · exact hwin
      · rcases step_to_inner c₂ hz₂ with hwin | ⟨j₂, hz₂', hcol₂⟩
        · exact hwin
        · exact inner_same_k_diff_color hM hN hS hr0 hr1 color hz₁' hz₂'
            (by rw [hcol₁, hcol₂]; exact hcol)
    · have only_outer : ∀ c : GarnettFineCell M_rad N_rad N_sub, z ∈ c.cellSet r_core →
          ∃ b i j, c = .outer b i j := fun c hc ↦ by
        cases c with
        | core => have := cell_norm_bounds hr0.le hr1 hc; linarith
        | inner k j => have := cell_norm_bounds hr0.le hr1 hc; linarith [this.2.2]
        | outer b i j => exact ⟨b, i, j, rfl⟩
      obtain ⟨b₁, i₁, j₁, rfl⟩ := only_outer c₁ hz₁
      obtain ⟨b₂, i₂, j₂, rfl⟩ := only_outer c₂ hz₂
      have reduce_outer : ∀ (ba : GarnettDyadicBox) (ia : Fin N_rad) (ja : Fin (2 * N_sub))
          (bb : GarnettDyadicBox) (ib : Fin N_rad) (jb : Fin (2 * N_sub)),
          z ∈ (GarnettFineCell.outer ba ia ja : GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
          z ∈ (GarnettFineCell.outer bb ib jb : GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
          color (.outer ba ia ja) ≠ color (.outer bb ib jb) → ba.depth ≤ bb.depth →
          ∃ e : GarnettFineEdge M_rad N_rad N_sub,
            color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧
            z ∈ (e.toSubarc r_core).arc := fun ba ia ja bb ib jb hza hzb hcc hde ↦ by
        rcases eq_or_lt_of_le hde with hdeq | hdlt
        · have same_i : ∀ (b_x b_y : GarnettDyadicBox) (ix iy : Fin N_rad)
              (jx jy : Fin (2 * N_sub)), b_x.depth = b_y.depth →
              z ∈ (GarnettFineCell.outer b_x ix jx :
                GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
              z ∈ (GarnettFineCell.outer b_y iy jy :
                GarnettFineCell M_rad N_rad N_sub).cellSet r_core →
              color (.outer b_x ix jx) ≠ color (.outer b_y iy jy) → ix.1 ≤ iy.1 →
              ∃ e : GarnettFineEdge M_rad N_rad N_sub,
                color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS) ∧
                z ∈ (e.toSubarc r_core).arc := fun bx by_ ix iy jx jy hbd hzx hzy hcy hile ↦ by
            rcases eq_or_lt_of_le hile with hieq | hilt
            · have hi : ix = iy := Fin.ext hieq
              subst hi
              exact outer_same_d_i_diff_color hM hN hS color rfl hbd.symm hzx hzy hcy
            · have hwx : bx.width = by_.width := by simp [GarnettDyadicBox.width_def, hbd]
              have hrx : bx.radLo = by_.radLo := by simp [GarnettDyadicBox.radLo_def, hwx]
              have hrs : fineOuterRadStep bx N_rad = fineOuterRadStep by_ N_rad := by
                simp [fineOuterRadStep_def, hwx]
              have hstep := fineOuterRadStep_pos by_ (by omega : 0 < N_rad)
              have hbdx := (cell_norm_bounds hr0.le hr1 hzx).1
              have hbdy := (cell_norm_bounds hr0.le hr1 hzy).1
              rw [hrx, hrs] at hbdx
              have hmul : (iy.1 : ℝ) * fineOuterRadStep by_ N_rad ≤
                  ((ix.1 : ℝ) + 1) * fineOuterRadStep by_ N_rad := by linarith [hbdx.2, hbdy.1]
              have hiy_le : iy.1 ≤ ix.1 + 1 := by exact_mod_cast le_of_mul_le_mul_right hmul hstep
              have hsucc : iy.1 = ix.1 + 1 := by omega
              have hcast : (iy.1 : ℝ) = (ix.1 : ℝ) + 1 := by exact_mod_cast hsucc
              rw [hcast] at hbdy
              have hr_eq : ‖z‖ = by_.radLo + ((ix.1 : ℝ) + 1) * fineOuterRadStep by_ N_rad := by
                linarith [hbdx.2, hbdy.1]
              let i' : Fin (N_rad - 1) := ⟨ix.1, by have := iy.isLt; omega⟩
              let e : GarnettFineEdge M_rad N_rad N_sub := .outerCirc by_ i' jy
              have he_left : e.leftCell hM hN hS = .outer by_ ix jy := by
                rw [leftCell_outerCirc_eq]
              have he_right : e.rightCell hM hN hS = .outer by_ iy jy := by
                rw [rightCell_outerCirc_eq]; congr 1; exact Fin.ext hsucc.symm
              have hz_arc : z ∈ (e.toSubarc r_core).arc := by
                rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hzy
                rcases hzy with ⟨r, hr, θ, hθ, rfl⟩
                have hr_nn : 0 ≤ r := by nlinarith [by_.radLo_pos, hr.1]
                rw [norm_pcirc hr_nn] at hr_eq
                rw [toSubarc_outerCirc_eq, DiskCarlesonSubarc.arc_circular]
                exact ⟨θ, hθ, by rw [hr_eq]⟩
              by_cases hmid : color (.outer by_ ix jy) = color (.outer by_ iy jy)
              · have hz_mid := fineEdge_arc_subset_leftCell hM hN hS hr0.le hr1 e hz_arc
                rw [he_left] at hz_mid
                exact outer_same_d_i_diff_color hM hN hS color rfl hbd.symm hzx hz_mid
                  (by rw [hmid]; exact hcy)
              · exact ⟨e, by rw [he_left, he_right]; exact hmid, hz_arc⟩
          rcases le_total ia.1 ib.1 with h12 | h21
          · exact same_i ba bb ia ib ja jb hdeq hza hzb hcc h12
          · exact same_i bb ba ib ia jb ja hdeq.symm hzb hza hcc.symm h21
        · have hbda := cell_norm_bounds hr0.le hr1 hza
          have hbdb := cell_norm_bounds hr0.le hr1 hzb
          have hpow : (2 : ℝ) ^ (ba.depth + 1) ≤ (2 : ℝ) ^ bb.depth :=
            pow_le_pow_right₀ one_le_two hdlt
          have hrad_le : ba.radHi ≤ bb.radLo := by
            rw [dyadRad_eq_radHi, dyadRad_eq_radLo]
            have hden : 32 * (2 : ℝ) ^ (ba.depth + 1) ≤ 32 * (2 : ℝ) ^ bb.depth := by linarith
            linarith [div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
              (by positivity) hden]
          have hz_rad : ‖z‖ = bb.radLo := by linarith [hbda.2.2.1, hbdb.2.1, hrad_le]
          have hba_hi : ‖z‖ = ba.radHi := by linarith [hbda.2.2.1, hbdb.2.1, hrad_le]
          have hpow_eq : (2 : ℝ) ^ (ba.depth + 1) = (2 : ℝ) ^ bb.depth := by
            by_contra hne
            have hlt : (2 : ℝ) ^ (ba.depth + 1) < (2 : ℝ) ^ bb.depth :=
              lt_of_le_of_ne hpow hne
            have hstrict : ba.radHi < bb.radLo := by
              rw [dyadRad_eq_radHi, dyadRad_eq_radLo]
              linarith [div_lt_div_of_pos_left (by positivity : (0 : ℝ) < 2 * Real.pi)
                (by positivity) (by linarith : 32 * (2 : ℝ) ^ (ba.depth + 1) <
                  32 * (2 : ℝ) ^ bb.depth)]
            linarith
          have hsucc : ba.depth + 1 = bb.depth := by
            have hlt : ba.depth + 1 ≤ bb.depth := hdlt
            rcases eq_or_lt_of_le hlt with heq | hstrict
            · exact heq
            · have : (2 : ℝ) ^ (ba.depth + 1) < (2 : ℝ) ^ bb.depth :=
                pow_lt_pow_right₀ one_lt_two hstrict
              linarith
          have hbb_pos : 0 < bb.depth := by omega
          have hN0 : 0 < N_rad := by omega
          have hstep_b := fineOuterRadStep_pos bb hN0
          have hib0 : ib.1 = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ (ib.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
            nlinarith [hbdb.1.1, hz_rad]
          have hib_eq : ib = ⟨0, hN0⟩ := Fin.ext hib0
          have hia_eq : ia = ⟨N_rad - 1, by omega⟩ := by
            have hstep_a := fineOuterRadStep_pos ba hN0
            have hfull : ba.radLo + (N_rad : ℝ) * fineOuterRadStep ba N_rad = ba.radHi := by
              rw [fineOuterRadStep_def, GarnettDyadicBox.radHi_def,
                GarnettDyadicBox.radLo_def]
              field_simp [Nat.cast_ne_zero.mpr hN0.ne']; ring
            have hle : (N_rad : ℝ) ≤ (ia.1 : ℝ) + 1 := by
              nlinarith [hbda.1.2, hba_hi, hfull]
            have hN_le : N_rad ≤ ia.1 + 1 := by exact_mod_cast hle
            exact Fin.ext (by have := ia.isLt; dsimp; omega)
          let e : GarnettFineEdge M_rad N_rad N_sub := .outerTransCirc bb hbb_pos jb
          have he_right : e.rightCell hM hN hS = .outer bb ib jb := by
            rw [rightCell_outerTransCirc_eq, ← hib_eq]
          have hz_arc : z ∈ (e.toSubarc r_core).arc := by
            rw [cellSet_outer_eq, mem_garnettPolarBox_iff] at hzb
            rcases hzb with ⟨r, hr, θ, hθ, rfl⟩
            have hr_nn : 0 ≤ r := by nlinarith [bb.radLo_pos, hr.1]
            rw [norm_pcirc hr_nn] at hz_rad
            rw [toSubarc_outerTransCirc_eq, DiskCarlesonSubarc.arc_circular]
            exact ⟨θ, hθ, by rw [hz_rad]⟩
          by_cases hmid : color (e.leftCell hM hN hS) = color (e.rightCell hM hN hS)
          · have hz_mid := fineEdge_arc_subset_leftCell hM hN hS hr0.le hr1 e hz_arc
            rw [leftCell_outerTransCirc_eq] at hz_mid hmid
            rw [he_right] at hmid
            have hpar_d : (bb.parent hbb_pos).depth = ba.depth := by
              simp [GarnettDyadicBox.parent_depth]; omega
            have hia_match : (⟨N_rad - 1, by omega⟩ : Fin N_rad) = ia := hia_eq.symm
            rw [hia_match] at hz_mid hmid
            exact outer_same_d_i_diff_color hM hN hS color rfl hpar_d hza hz_mid
              (by rw [hmid]; exact hcc)
          · exact ⟨e, hmid, hz_arc⟩
      rcases le_total b₁.depth b₂.depth with h12 | h21
      · exact reduce_outer b₁ i₁ j₁ b₂ i₂ j₂ hz₁ hz₂ hcol h12
      · exact reduce_outer b₂ i₂ j₂ b₁ i₁ j₁ hz₂ hz₁ hcol.symm h21

/-- Every point of $\partial \Omega \cap \mathbb{D}$ lies on the closed subarc of a boundary fine
edge connecting two cells of opposite colors. -/
theorem fineContour_frontier_subset {M_rad N_rad N_sub : ℕ}
    (hM : 2 ≤ M_rad) (hN : 2 ≤ N_rad) (hS : 1 ≤ N_sub)
    {r_core : ℝ} (hr0 : 0 < r_core) (hr1 : r_core < annulusRadLo)
    (color : GarnettFineCell M_rad N_rad N_sub → Bool) :
    frontier (fineContourOpen r_core color) ∩ ball (0 : ℂ) 1 ⊆
      ⋃ (e : GarnettFineEdge M_rad N_rad N_sub)
        (_ : color (e.leftCell hM hN hS) ≠ color (e.rightCell hM hN hS)),
        (e.toSubarc r_core).arc := by
  intro z hz
  obtain ⟨c₁, c₂, hc₁_col, hc₁_mem, hc₂_col, hc₂_mem⟩ :=
    mem_frontier_fineContourOpen_exists_cells hr0.le hr1 (by omega) (by omega) (by omega) color hz
  have hcol : color c₁ ≠ color c₂ := by rw [hc₁_col, hc₂_col]; decide
  obtain ⟨e, he_col, he_arc⟩ :=
    exists_boundary_edge_of_cells_mem hM hN hS hr0 hr1 color c₁ c₂ hc₁_mem hc₂_mem hcol
  exact mem_iUnion₂.mpr ⟨e, he_col, he_arc⟩

end FrontierEdges

end PaperLib.Analysis.InnerFunctionRegularity
