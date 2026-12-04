/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import TauCeti.Order.Interval.Set.ProjIcc

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Coordinate-Box Linear Maximization, Parametric Continuity, and Box Least Squares

Closed-form linear maximization over nonnegative coordinate hyperrectangles `coordBox d`,
parametric continuity of coordinate-box suprema via unit-box reparameterization, bilinear-box
cancellation minimax optimality, and box-constrained separable linear least squares via interval
clipping (`Set.projIcc`).

## Main definitions

- `PaperLib.Optimization.coordBox`: nonnegative coordinate box `∏ i, [0, d i]`.
- `PaperLib.Optimization.coordBoxLinearMaximizer`: explicit bang-bang maximizer for linear
  objectives on `coordBox d`.
- `PaperLib.Optimization.boxLeastSquaresObj`: separable box-constrained linear least-squares
  objective `∑ i, (σ i + ω i * κ i) ^ 2`.

## Main results

- `PaperLib.Optimization.coordBox_def`, `PaperLib.Optimization.mem_coordBox_iff`,
  `PaperLib.Optimization.nonempty_coordBox_iff`, `PaperLib.Optimization.zero_mem_coordBox`,
  `PaperLib.Optimization.convex_coordBox`, `PaperLib.Optimization.isCompact_coordBox`,
  `PaperLib.Optimization.isClosed_coordBox`, `PaperLib.Optimization.coordBox_eq_image_unitBox`:
  nonnegative coordinate boxes and geometric permanence.
- `PaperLib.Optimization.coordBoxLinearMaximizer_def`,
  `PaperLib.Optimization.coordBoxLinearMaximizer_apply`,
  `PaperLib.Optimization.coordBoxLinearMaximizer_mem`,
  `PaperLib.Optimization.add_sum_coordBoxLinearMaximizer_eq`,
  `PaperLib.Optimization.isMaxOn_add_sum_coordBoxLinearMaximizer`,
  `PaperLib.Optimization.exists_isMaxOn_add_sum_coordBox`,
  `PaperLib.Optimization.sSup_add_sum_coordBox`,
  `PaperLib.Optimization.isMaxOn_add_sum_coordBox_iff`,
  `PaperLib.Optimization.isMaxOn_add_sum_coordBox_iff_of_mem`: separable linear maximization over
  `coordBox d`.
- `PaperLib.Optimization.continuous_sSup_coordBox`,
  `PaperLib.Optimization.continuousOn_sSup_coordBox`,
  `PaperLib.Optimization.continuous_sInf_coordBox`,
  `PaperLib.Optimization.continuousOn_sInf_coordBox`: continuity of parametric coordinate-box
  suprema and infima.
- `PaperLib.Optimization.isMinOn_box_cancellation_minimax`,
  `PaperLib.Optimization.isMinOn_add_sum_max_zero_mul_of_nonpos`: bilinear-box cancellation
  minimax.
- `PaperLib.Optimization.boxLeastSquaresObj_def`,
  `PaperLib.Optimization.boxLeastSquaresObj_nonneg`,
  `PaperLib.Optimization.boxLeastSquaresObj_zero`,
  `PaperLib.Optimization.isMinOn_boxLeastSquaresObj_projIcc`,
  `PaperLib.Optimization.add_mul_projIcc_eq_zero_of_mem_Ioo`: box-constrained separable linear
  least squares optimality, uniqueness, and interior residual vanishing.

## References

- A. Ben-Tal and A. Nemirovski, *Robust convex optimization*, Mathematics of Operations Research
  23(4) (1998), 769--805, doi:10.1287/moor.23.4.769.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- P. H. Calamai and J. J. Moré, *Projected gradient methods for linearly constrained problems*,
  Mathematical Programming 39(1) (1987), 93--116, doi:10.1007/bf02592073.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
-/

public section

namespace PaperLib.Optimization

open Filter Finset Set
open scoped Topology

/-! ### Nonnegative coordinate boxes -/

section CoordBox

variable {I : Type*}

/-- The nonnegative coordinate box `∏ i, [0, d i]` in `I → ℝ`. -/
@[expose] def coordBox (d : I → ℝ) : Set (I → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc 0 (d i)

/-- Definitional unfolding of `coordBox`. -/
lemma coordBox_def (d : I → ℝ) :
    coordBox d = Set.pi Set.univ fun i ↦ Set.Icc 0 (d i) := rfl

/-- Membership characterization for `coordBox`. -/
@[grind =]
lemma mem_coordBox_iff {d p : I → ℝ} :
    p ∈ coordBox d ↔ ∀ i, 0 ≤ p i ∧ p i ≤ d i := by
  simp only [coordBox, Set.mem_univ_pi, Set.mem_Icc]

/-- The origin belongs to `coordBox d` whenever `0 ≤ d i` for all `i`. -/
theorem zero_mem_coordBox {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (0 : I → ℝ) ∈ coordBox d :=
  mem_coordBox_iff.2 fun i ↦ ⟨le_rfl, hd i⟩

/-- Nonemptiness characterization for `coordBox`. -/
@[grind =]
lemma nonempty_coordBox_iff {d : I → ℝ} :
    (coordBox d).Nonempty ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun ⟨p, hp⟩ i ↦ ?_, fun hd ↦ ⟨0, zero_mem_coordBox hd⟩⟩
  have hpi := (mem_coordBox_iff.1 hp) i
  exact hpi.1.trans hpi.2

/-- Every coordinate box `coordBox d` is convex. -/
theorem convex_coordBox (d : I → ℝ) : Convex ℝ (coordBox d) :=
  convex_pi fun i _ ↦ convex_Icc 0 (d i)

/-- Every coordinate box `coordBox d` is compact in the product topology on `I → ℝ`. -/
theorem isCompact_coordBox (d : I → ℝ) : IsCompact (coordBox d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every coordinate box `coordBox d` is closed in the product topology on `I → ℝ`. -/
theorem isClosed_coordBox (d : I → ℝ) : IsClosed (coordBox d) :=
  (isCompact_coordBox d).isClosed

/-- Reparameterization of `coordBox d` as the coordinatewise scaling of the unit box `[0, 1]^I`
when `0 ≤ d i` for all `i`. -/
theorem coordBox_eq_image_unitBox {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    coordBox d = (fun z : I → ℝ ↦ fun i ↦ d i * z i) '' coordBox (fun _ ↦ 1) := by
  classical
  ext p
  simp only [mem_image, mem_coordBox_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨z, hz, hpz⟩ i ↦ ?_⟩
  · refine ⟨fun i ↦ if d i = 0 then 0 else p i / d i, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs with hdi
      · exact ⟨le_rfl, zero_le_one⟩
      · have hdi_pos : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hdi)
        exact ⟨div_nonneg (hp i).1 hdi_pos.le, (div_le_one hdi_pos).2 (hp i).2⟩
    · dsimp only
      split_ifs with hdi
      · have hpi0 : p i = 0 := le_antisymm (hdi ▸ (hp i).2) (hp i).1
        rw [hdi, mul_zero, hpi0]
      · exact mul_div_cancel₀ (p i) hdi
  · rw [← hpz]
    exact ⟨mul_nonneg (hd i) (hz i).1, mul_le_of_le_one_right (hd i) (hz i).2⟩

end CoordBox

/-! ### Separable box linear maximization -/

section LinearMaximization

private lemma mul_le_max_zero_mul {c q d : ℝ} (hq0 : 0 ≤ q) (hqd : q ≤ d) :
    c * q ≤ max c 0 * d := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc]
    exact mul_le_mul_of_nonneg_left hqd hc
  · rw [max_eq_right hc, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hc hq0

private lemma mul_ite_pos_eq_max_zero_mul (c d : ℝ) :
    c * (if 0 < c then d else 0) = max c 0 * d := by
  split_ifs with hc
  · rw [max_eq_left hc.le]
  · rw [max_eq_right (not_lt.1 hc), mul_zero, zero_mul]

/-- Explicit coordinatewise maximizer `i ↦ if 0 < c i then d i else 0` for linear maximization
over `coordBox d`. -/
@[expose] noncomputable def coordBoxLinearMaximizer {I : Type*} (d c : I → ℝ) (i : I) : ℝ :=
  if 0 < c i then d i else 0

/-- Definitional unfolding of `coordBoxLinearMaximizer`. -/
lemma coordBoxLinearMaximizer_def {I : Type*} (d c : I → ℝ) :
    coordBoxLinearMaximizer d c = fun i ↦ if 0 < c i then d i else 0 := rfl

/-- Coordinate evaluation of `coordBoxLinearMaximizer`. -/
@[grind =]
lemma coordBoxLinearMaximizer_apply {I : Type*} (d c : I → ℝ) (i : I) :
    coordBoxLinearMaximizer d c i = if 0 < c i then d i else 0 := rfl

/-- Membership of `coordBoxLinearMaximizer d c` in `coordBox d` when `0 ≤ d`. -/
theorem coordBoxLinearMaximizer_mem {I : Type*} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (c : I → ℝ) :
    coordBoxLinearMaximizer d c ∈ coordBox d := by
  rw [mem_coordBox_iff]
  intro i
  simp only [coordBoxLinearMaximizer_apply]
  split_ifs
  · exact ⟨hd i, le_rfl⟩
  · exact ⟨le_rfl, hd i⟩

/-- Objective value of `coordBoxLinearMaximizer d c` for `q ↦ α + ∑ i, c i * q i`. -/
theorem add_sum_coordBoxLinearMaximizer_eq {I : Type*} [Fintype I] (α : ℝ) (d c : I → ℝ) :
    α + ∑ i, c i * coordBoxLinearMaximizer d c i = α + ∑ i, max (c i) 0 * d i := by
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_ite_pos_eq_max_zero_mul (c i) (d i)

/-- Optimality of `coordBoxLinearMaximizer d c` for maximizing `q ↦ α + ∑ i, c i * q i` over
`coordBox d`. -/
theorem isMaxOn_add_sum_coordBoxLinearMaximizer {I : Type*} [Fintype I]
    (α : ℝ) (d c : I → ℝ) :
    IsMaxOn (fun q ↦ α + ∑ i, c i * q i) (coordBox d) (coordBoxLinearMaximizer d c) := by
  intro q hq
  rw [mem_coordBox_iff] at hq
  change α + ∑ i, c i * q i ≤ α + ∑ i, c i * coordBoxLinearMaximizer d c i
  rw [add_sum_coordBoxLinearMaximizer_eq]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) α
  exact mul_le_max_zero_mul (hq i).1 (hq i).2

/-- Existence of an explicit maximizer `pOpt i := if 0 < c i then d i else 0` in `coordBox d`
achieving the closed-form maximum `α + ∑ i, max (c i) 0 * d i`. -/
theorem exists_isMaxOn_add_sum_coordBox {I : Type*} [Fintype I] {d : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) (α : ℝ) (c : I → ℝ) :
    ∃ p ∈ coordBox d,
      IsMaxOn (fun q ↦ α + ∑ i, c i * q i) (coordBox d) p ∧
        α + ∑ i, c i * p i = α + ∑ i, max (c i) 0 * d i :=
  ⟨coordBoxLinearMaximizer d c, coordBoxLinearMaximizer_mem hd c,
    isMaxOn_add_sum_coordBoxLinearMaximizer α d c, add_sum_coordBoxLinearMaximizer_eq α d c⟩

/-- Closed-form supremum of `p ↦ α + ∑ i, c i * p i` over `coordBox d` for `0 ≤ d`. -/
theorem sSup_add_sum_coordBox {I : Type*} [Fintype I] {d : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) (α : ℝ) (c : I → ℝ) :
    sSup ((fun p ↦ α + ∑ i, c i * p i) '' coordBox d) = α + ∑ i, max (c i) 0 * d i := by
  obtain ⟨p, hp_mem, hp_max, hp_val⟩ := exists_isMaxOn_add_sum_coordBox hd α c
  have hgreatest : IsGreatest ((fun q ↦ α + ∑ i, c i * q i) '' coordBox d)
      (α + ∑ i, c i * p i) :=
    ⟨mem_image_of_mem _ hp_mem, fun y ⟨q, hq, hy⟩ ↦ hy ▸ hp_max hq⟩
  exact hgreatest.csSup_eq.trans hp_val

/-- Complete characterization of maximizers of `q ↦ α + ∑ i, c i * q i` inside `coordBox d`
when `0 < d i` for all `i`. -/
theorem isMaxOn_add_sum_coordBox_iff {I : Type*} [Fintype I] {d : I → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (c p : I → ℝ) :
    p ∈ coordBox d ∧ IsMaxOn (fun q ↦ α + ∑ i, c i * q i) (coordBox d) p ↔
      ∀ i, (0 < c i → p i = d i) ∧ (c i < 0 → p i = 0) ∧
        (c i = 0 → p i ∈ Set.Icc 0 (d i)) := by
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  refine ⟨fun ⟨hp, hmax⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have hpi_mem : p i ∈ Set.Icc 0 (d i) := (mem_coordBox_iff.1 hp) i
    refine ⟨fun hci ↦ ?_, fun hci ↦ ?_, fun _ ↦ hpi_mem⟩
    · obtain ⟨pOpt, hpOpt_mem, _, hpOpt_val⟩ := exists_isMaxOn_add_sum_coordBox hd0 α c
      have hle_sum : ∑ j, max (c j) 0 * d j ≤ ∑ j, c j * p j := by
        have hle := hmax hpOpt_mem
        change α + ∑ j, c j * pOpt j ≤ α + ∑ j, c j * p j at hle
        rw [hpOpt_val] at hle
        exact le_of_add_le_add_left hle
      have hterm_le : ∀ j ∈ Finset.univ, c j * p j ≤ max (c j) 0 * d j := fun j _ ↦
        mul_le_max_zero_mul ((mem_coordBox_iff.1 hp) j).1 ((mem_coordBox_iff.1 hp) j).2
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1
        (le_antisymm (Finset.sum_le_sum hterm_le) hle_sum) i (Finset.mem_univ i)
      rw [max_eq_left hci.le] at hterm_eq
      exact mul_left_cancel₀ hci.ne' hterm_eq
    · obtain ⟨pOpt, hpOpt_mem, _, hpOpt_val⟩ := exists_isMaxOn_add_sum_coordBox hd0 α c
      have hle_sum : ∑ j, max (c j) 0 * d j ≤ ∑ j, c j * p j := by
        have hle := hmax hpOpt_mem
        change α + ∑ j, c j * pOpt j ≤ α + ∑ j, c j * p j at hle
        rw [hpOpt_val] at hle
        exact le_of_add_le_add_left hle
      have hterm_le : ∀ j ∈ Finset.univ, c j * p j ≤ max (c j) 0 * d j := fun j _ ↦
        mul_le_max_zero_mul ((mem_coordBox_iff.1 hp) j).1 ((mem_coordBox_iff.1 hp) j).2
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1
        (le_antisymm (Finset.sum_le_sum hterm_le) hle_sum) i (Finset.mem_univ i)
      rw [max_eq_right hci.le, zero_mul] at hterm_eq
      exact (mul_eq_zero.1 hterm_eq).resolve_left hci.ne
  · rw [mem_coordBox_iff]
    intro i
    rcases lt_trichotomy (c i) 0 with hci | hci | hci
    · rw [(h i).2.1 hci]
      exact ⟨le_rfl, hd0 i⟩
    · exact (h i).2.2 hci
    · rw [(h i).1 hci]
      exact ⟨hd0 i, le_rfl⟩
  · intro q hq
    rw [mem_coordBox_iff] at hq
    change α + ∑ i, c i * q i ≤ α + ∑ i, c i * p i
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) α
    have hterm : c i * p i = max (c i) 0 * d i := by
      rcases lt_trichotomy (c i) 0 with hci | hci | hci
      · rw [(h i).2.1 hci, max_eq_right hci.le, mul_zero, zero_mul]
      · rw [hci, zero_mul, max_self, zero_mul]
      · rw [(h i).1 hci, max_eq_left hci.le]
    rw [hterm]
    exact mul_le_max_zero_mul (hq i).1 (hq i).2

/-- Characterization of `IsMaxOn` for a point already known to lie in `coordBox d`. -/
theorem isMaxOn_add_sum_coordBox_iff_of_mem {I : Type*} [Fintype I] {d : I → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (c p : I → ℝ) (hp : p ∈ coordBox d) :
    IsMaxOn (fun q ↦ α + ∑ i, c i * q i) (coordBox d) p ↔
      ∀ i, (0 < c i → p i = d i) ∧ (c i < 0 → p i = 0) := by
  have h := isMaxOn_add_sum_coordBox_iff hd α c p
  simp only [hp, true_and] at h
  rw [h]
  refine forall_congr' fun i ↦ and_congr_right fun _ ↦ and_iff_left ?_
  intro _
  exact (mem_coordBox_iff.1 hp) i

end LinearMaximization

/-! ### Parametric box supremum continuity -/

section ParametricContinuity

/-- Continuity of the parametric coordinate-box supremum `θ ↦ sSup (f θ '' coordBox (d θ))`
when `d` is continuous and nonnegative and `f` is jointly continuous. -/
theorem continuous_sSup_coordBox {I Θ : Type*} [TopologicalSpace Θ]
    {d : Θ → I → ℝ} (hd : ∀ θ i, 0 ≤ d θ i) (hd_cont : Continuous d)
    {f : Θ → (I → ℝ) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun θ ↦ sSup (f θ '' coordBox (d θ)) := by
  let unitBox : Set (I → ℝ) := coordBox (fun _ ↦ 1)
  have hK : IsCompact unitBox := isCompact_coordBox (fun _ ↦ 1)
  let g : Θ → (I → ℝ) → ℝ := fun θ z ↦ f θ (fun i ↦ d θ i * z i)
  have hg : Continuous (Function.uncurry g) := by
    have hpair : Continuous fun q : Θ × (I → ℝ) ↦ (q.1, fun i ↦ d q.1 i * q.2 i) := by
      refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
      exact ((continuous_apply i).comp (hd_cont.comp continuous_fst)).mul
        ((continuous_apply i).comp continuous_snd)
    exact hf.comp hpair
  have hcont_g : Continuous fun θ ↦ sSup (g θ '' unitBox) := hK.continuous_sSup hg
  have heq : (fun θ ↦ sSup (g θ '' unitBox)) = fun θ ↦ sSup (f θ '' coordBox (d θ)) := by
    ext θ
    rw [coordBox_eq_image_unitBox (hd θ), Set.image_image]
  rwa [heq] at hcont_g

/-- Restricted continuity on `K : Set Θ` of the parametric coordinate-box supremum
`θ ↦ sSup (f θ '' coordBox (d θ))`. -/
theorem continuousOn_sSup_coordBox {I Θ : Type*} [TopologicalSpace Θ]
    {K : Set Θ} {d : Θ → I → ℝ} (hd : ∀ θ ∈ K, ∀ i, 0 ≤ d θ i)
    (hd_cont : ContinuousOn d K) {f : Θ → (I → ℝ) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Set.univ)) :
    ContinuousOn (fun θ ↦ sSup (f θ '' coordBox (d θ))) K := by
  rw [continuousOn_iff_continuous_domRestrict] at hd_cont ⊢
  have hdK : ∀ (θ : K) i, 0 ≤ K.domRestrict d θ i := fun θ i ↦ hd θ.1 θ.2 i
  let fK : K → (I → ℝ) → ℝ := fun θ p ↦ f θ.1 p
  have hfK : Continuous (Function.uncurry fK) := by
    have hmap : Continuous fun q : K × (I → ℝ) ↦ (q.1.1, q.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hf.comp_continuous hmap fun q ↦ ⟨q.1.2, trivial⟩
  exact continuous_sSup_coordBox hdK hd_cont hfK

/-- Continuity of the parametric coordinate-box infimum `θ ↦ sInf (f θ '' coordBox (d θ))`
when `d` is continuous and nonnegative and `f` is jointly continuous. -/
theorem continuous_sInf_coordBox {I Θ : Type*} [TopologicalSpace Θ]
    {d : Θ → I → ℝ} (hd : ∀ θ i, 0 ≤ d θ i) (hd_cont : Continuous d)
    {f : Θ → (I → ℝ) → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun θ ↦ sInf (f θ '' coordBox (d θ)) := by
  let unitBox : Set (I → ℝ) := coordBox (fun _ ↦ 1)
  have hK : IsCompact unitBox := isCompact_coordBox (fun _ ↦ 1)
  have : CompactSpace unitBox := isCompact_iff_compactSpace.mp hK
  let g : unitBox × Θ → ℝ := fun p ↦ f p.2 (fun i ↦ d p.2 i * p.1.1 i)
  have hg : Continuous g := by
    have hpair : Continuous fun q : unitBox × Θ ↦ (q.2, fun i ↦ d q.2 i * q.1.1 i) := by
      refine continuous_snd.prodMk (continuous_pi fun i ↦ ?_)
      exact ((continuous_apply i).comp (hd_cont.comp continuous_snd)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    exact hf.comp hpair
  have hcont_g : Continuous fun θ ↦ ⨅ z : unitBox, f θ (fun i ↦ d θ i * z.1 i) :=
    Continuous.iInf_of_compactSpace hg
  have heq : (fun θ ↦ ⨅ z : unitBox, f θ (fun i ↦ d θ i * z.1 i)) =
      fun θ ↦ sInf (f θ '' coordBox (d θ)) := by
    ext θ
    rw [← sInf_range]
    congr 1
    ext y
    simp [coordBox_eq_image_unitBox (hd θ), unitBox]
  rwa [heq] at hcont_g

/-- Restricted continuity on `K : Set Θ` of the parametric coordinate-box infimum
`θ ↦ sInf (f θ '' coordBox (d θ))`. -/
theorem continuousOn_sInf_coordBox {I Θ : Type*} [TopologicalSpace Θ]
    {K : Set Θ} {d : Θ → I → ℝ} (hd : ∀ θ ∈ K, ∀ i, 0 ≤ d θ i)
    (hd_cont : ContinuousOn d K) {f : Θ → (I → ℝ) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Set.univ)) :
    ContinuousOn (fun θ ↦ sInf (f θ '' coordBox (d θ))) K := by
  rw [continuousOn_iff_continuous_domRestrict] at hd_cont ⊢
  have hdK : ∀ (θ : K) i, 0 ≤ K.domRestrict d θ i := fun θ i ↦ hd θ.1 θ.2 i
  let fK : K → (I → ℝ) → ℝ := fun θ p ↦ f θ.1 p
  have hfK : Continuous (Function.uncurry fK) := by
    have hmap : Continuous fun q : K × (I → ℝ) ↦ (q.1.1, q.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hf.comp_continuous hmap fun q ↦ ⟨q.1.2, trivial⟩
  exact continuous_sInf_coordBox hdK hd_cont hfK

end ParametricContinuity

/-! ### Bilinear-box cancellation minimax and box least squares -/

section MinimaxAndLeastSquares

/-- Bilinear-box cancellation minimax theorem: if `α ≤ I θ` for all `θ ∈ K` and `θOpt ∈ K`
satisfies `I θOpt = α + ∑ i, max (σ i + ω i * θOpt i) 0 * d i` with `0 ≤ d` and
`σ i + ω i * θOpt i ≤ 0` for all `i`, then `θOpt` minimizes `I` on `K` with value `α`. -/
theorem isMinOn_box_cancellation_minimax {ι : Type*} [Fintype ι]
    {I : (ι → ℝ) → ℝ} {K : Set (ι → ℝ)} {α : ℝ} {θOpt : ι → ℝ} {σ ω d : ι → ℝ}
    (hlb : ∀ θ ∈ K, α ≤ I θ) (hθK : θOpt ∈ K)
    (hI_eq : I θOpt = α + ∑ i, max (σ i + ω i * θOpt i) 0 * d i)
    (hd : ∀ i, 0 ≤ d i) (hnonpos : ∀ i, σ i + ω i * θOpt i ≤ 0) :
    IsMinOn I K θOpt ∧ I θOpt = α := by
  have hsum0 : ∑ i, max (σ i + ω i * θOpt i) 0 * d i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ le_antisymm ?_ ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (max_le (hnonpos i) le_rfl) (hd i)
    · exact mul_nonneg (le_max_right _ _) (hd i)
  have hval : I θOpt = α :=
    le_antisymm (by rw [hI_eq, hsum0, add_zero]) (hlb θOpt hθK)
  refine ⟨fun θ hθ ↦ ?_, hval⟩
  change I θOpt ≤ I θ
  rw [hval]
  exact hlb θ hθ

/-- Closed-form specialization of `isMinOn_box_cancellation_minimax` to the explicit objective
`θ ↦ α + ∑ i, max (σ i + ω i * θ i) 0 * d i`. -/
theorem isMinOn_add_sum_max_zero_mul_of_nonpos {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (α : ℝ) (σ ω d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {θOpt : ι → ℝ} (hθK : θOpt ∈ K) (hnonpos : ∀ i, σ i + ω i * θOpt i ≤ 0) :
    θOpt ∈ K ∧
      IsMinOn (fun θ ↦ α + ∑ i, max (σ i + ω i * θ i) 0 * d i) K θOpt ∧
        α + ∑ i, max (σ i + ω i * θOpt i) 0 * d i = α := by
  have hlb : ∀ θ ∈ K, α ≤ α + ∑ i, max (σ i + ω i * θ i) 0 * d i := fun θ _ ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hd i))
  obtain ⟨hmin, hval⟩ := isMinOn_box_cancellation_minimax hlb hθK rfl hd hnonpos
  exact ⟨hθK, hmin, hval⟩

/-- Separable box-constrained linear least-squares objective `∑ i, (σ i + ω i * κ i) ^ 2`. -/
@[expose] def boxLeastSquaresObj {I : Type*} [Fintype I] (σ ω κ : I → ℝ) : ℝ :=
  ∑ i, (σ i + ω i * κ i) ^ 2

/-- Definitional unfolding of `boxLeastSquaresObj`. -/
lemma boxLeastSquaresObj_def {I : Type*} [Fintype I] (σ ω κ : I → ℝ) :
    boxLeastSquaresObj σ ω κ = ∑ i, (σ i + ω i * κ i) ^ 2 := rfl

/-- Nonnegativity of `boxLeastSquaresObj`. -/
theorem boxLeastSquaresObj_nonneg {I : Type*} [Fintype I] (σ ω κ : I → ℝ) :
    0 ≤ boxLeastSquaresObj σ ω κ :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i + ω i * κ i)

/-- Evaluation of `boxLeastSquaresObj` at `0`. -/
@[simp, grind =]
lemma boxLeastSquaresObj_zero {I : Type*} [Fintype I] (σ ω : I → ℝ) :
    boxLeastSquaresObj σ ω 0 = ∑ i, σ i ^ 2 := by
  simp [boxLeastSquaresObj]

private lemma sq_add_mul_projIcc_add_le {l u σ ω x : ℝ} (hlu : l ≤ u) (hω : ω ≠ 0)
    (hx : x ∈ Set.Icc l u) :
    let xHat : ℝ := Set.projIcc l u hlu (-σ / ω)
    (σ + ω * xHat) ^ 2 + ω ^ 2 * (x - xHat) ^ 2 ≤ (σ + ω * x) ^ 2 := by
  intro xHat
  set xOpt : ℝ := -σ / ω
  have hσ : σ = -ω * xOpt := by
    have hmul : ω * (-σ / ω) = -σ := mul_div_cancel₀ (-σ) hω
    linarith
  have hcross : 0 ≤ (xHat - xOpt) * (x - xHat) := by
    rcases le_total xOpt l with hxl | hlx
    · have hxHat : xHat = l := congrArg Subtype.val (Set.projIcc_of_le_left hlu hxl)
      rw [hxHat]
      exact mul_nonneg (sub_nonneg.2 hxl) (sub_nonneg.2 hx.1)
    · rcases le_total u xOpt with hux | hxu
      · have hxHat : xHat = u := congrArg Subtype.val (Set.projIcc_of_right_le hlu hux)
        rw [hxHat]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hux) (sub_nonpos.2 hx.2)
      · have hxHat : xHat = xOpt := congrArg Subtype.val (Set.projIcc_of_mem hlu ⟨hlx, hxu⟩)
        rw [hxHat, sub_self, zero_mul]
  have hdiff : (σ + ω * x) ^ 2 - ((σ + ω * xHat) ^ 2 + ω ^ 2 * (x - xHat) ^ 2) =
      2 * ω ^ 2 * ((xHat - xOpt) * (x - xHat)) := by
    rw [hσ]
    ring
  have hnonneg : 0 ≤ 2 * ω ^ 2 * ((xHat - xOpt) * (x - xHat)) :=
    mul_nonneg (by positivity) hcross
  linarith

/-- Optimality and uniqueness of the interval-projected minimizer
`κHat i := Set.projIcc (l i) (u i) (hlu i) (-σ i / ω i)` for `boxLeastSquaresObj σ ω` over the
coordinate box `Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)`. -/
theorem isMinOn_boxLeastSquaresObj_projIcc {I : Type*} [Fintype I]
    (σ : I → ℝ) {ω l u : I → ℝ} (hlu : ∀ i, l i ≤ u i) (hω : ∀ i, ω i ≠ 0) :
    let κHat : I → ℝ := fun i ↦ Set.projIcc (l i) (u i) (hlu i) (-σ i / ω i)
    κHat ∈ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) ∧
      IsMinOn (boxLeastSquaresObj σ ω)
        (Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)) κHat ∧
      ∀ κ ∈ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)),
        IsMinOn (boxLeastSquaresObj σ ω)
          (Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)) κ → κ = κHat := by
  intro κHat
  have hmem : κHat ∈ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) := fun i _ ↦
    (Set.projIcc (l i) (u i) (hlu i) (-σ i / ω i)).2
  have hgrowth : ∀ κ ∈ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)),
      boxLeastSquaresObj σ ω κHat + ∑ i, ω i ^ 2 * (κ i - κHat i) ^ 2 ≤
        boxLeastSquaresObj σ ω κ := by
    intro κ hκ
    rw [boxLeastSquaresObj_def, boxLeastSquaresObj_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      sq_add_mul_projIcc_add_le (hlu i) (hω i) (hκ i (Set.mem_univ i))
  refine ⟨hmem, fun κ hκ ↦ ?_, fun κ hκ hmin ↦ funext fun i ↦ ?_⟩
  · change boxLeastSquaresObj σ ω κHat ≤ boxLeastSquaresObj σ ω κ
    have hquad_nonneg : 0 ≤ ∑ i, ω i ^ 2 * (κ i - κHat i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith [hgrowth κ hκ]
  · have hle : boxLeastSquaresObj σ ω κ ≤ boxLeastSquaresObj σ ω κHat := hmin hmem
    have hquad_le : ∑ j, ω j ^ 2 * (κ j - κHat j) ^ 2 ≤ 0 := by linarith [hgrowth κ hκ]
    have hquad_nonneg : ∀ j ∈ Finset.univ, 0 ≤ ω j ^ 2 * (κ j - κHat j) ^ 2 := fun j _ ↦ by
      positivity
    have hterm_zero : ω i ^ 2 * (κ i - κHat i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hquad_nonneg).1
        (le_antisymm hquad_le (Finset.sum_nonneg hquad_nonneg)) i (Finset.mem_univ i)
    have hsq_zero : (κ i - κHat i) ^ 2 = 0 :=
      (mul_eq_zero.1 hterm_zero).resolve_left (pow_ne_zero 2 (hω i))
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero)

/-- At any coordinate where the interval-projected least-squares minimizer lies in the open
interval `(l i, u i)`, the linear residual `σ i + ω i * κHat i` vanishes. -/
theorem add_mul_projIcc_eq_zero_of_mem_Ioo {l u σ ω : ℝ} (hlu : l ≤ u) (hω : ω ≠ 0)
    (hmem : (Set.projIcc l u hlu (-σ / ω) : ℝ) ∈ Set.Ioo l u) :
    σ + ω * (Set.projIcc l u hlu (-σ / ω) : ℝ) = 0 := by
  have heq : -σ / ω = (Set.projIcc l u hlu (-σ / ω) : ℝ) :=
    Set.eq_of_coe_projIcc_eq rfl hmem
  rw [← heq, mul_div_cancel₀ (-σ) hω, add_neg_cancel]

end MinimaxAndLeastSquares

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity and sharpness witness for `isMinOn_boxLeastSquaresObj_projIcc`,
exhibiting an interior coordinate with zero residual and an upper-clipped coordinate with strictly
positive objective value. -/
private theorem exists_boxLeastSquares_interior_and_clipped_witness :
    ∃ (σ ω l u : Fin 2 → ℝ) (hlu : ∀ i, l i ≤ u i),
      (∀ i, ω i ≠ 0) ∧
      let κHat : Fin 2 → ℝ := fun i ↦ Set.projIcc (l i) (u i) (hlu i) (-σ i / ω i)
      κHat ∈ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) ∧
        IsMinOn (boxLeastSquaresObj σ ω)
          (Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)) κHat ∧
        κHat 0 ∈ Set.Ioo (l 0) (u 0) ∧
        σ 0 + ω 0 * κHat 0 = 0 ∧
        κHat 1 = u 1 ∧
        0 < boxLeastSquaresObj σ ω κHat := by
  let σ : Fin 2 → ℝ := ![(-2 : ℝ), -3]
  let ω : Fin 2 → ℝ := ![(2 : ℝ), 1]
  let l : Fin 2 → ℝ := ![(0 : ℝ), 0]
  let u : Fin 2 → ℝ := ![(2 : ℝ), 1]
  have hlu : ∀ i, l i ≤ u i := Fin.forall_fin_two.2 ⟨by dsimp [l, u]; norm_num,
    by dsimp [l, u]; norm_num⟩
  have hω : ∀ i, ω i ≠ 0 := Fin.forall_fin_two.2 ⟨by dsimp [ω]; norm_num,
    by dsimp [ω]; norm_num⟩
  refine ⟨σ, ω, l, u, hlu, hω, ?_⟩
  intro κHat
  obtain ⟨hmem, hmin, _⟩ := isMinOn_boxLeastSquaresObj_projIcc σ hlu hω
  have h0_eq : κHat 0 = 1 := by
    have hval : -σ 0 / ω 0 = 1 := by dsimp [σ, ω]; norm_num
    have hmem0 : (1 : ℝ) ∈ Set.Icc (l 0) (u 0) := by dsimp [l, u]; norm_num
    change (Set.projIcc (l 0) (u 0) (hlu 0) (-σ 0 / ω 0) : ℝ) = 1
    rw [hval]
    exact congrArg Subtype.val (Set.projIcc_of_mem (hlu 0) hmem0)
  have h0_Ioo : κHat 0 ∈ Set.Ioo (l 0) (u 0) := by
    rw [h0_eq]
    dsimp [l, u]
    norm_num
  have hres0 : σ 0 + ω 0 * κHat 0 = 0 :=
    add_mul_projIcc_eq_zero_of_mem_Ioo (hlu 0) (hω 0) h0_Ioo
  have h1_eq : κHat 1 = u 1 := by
    have hle : u 1 ≤ -σ 1 / ω 1 := by dsimp [σ, ω, u]; norm_num
    exact congrArg Subtype.val (Set.projIcc_of_right_le (hlu 1) hle)
  have hpos : 0 < boxLeastSquaresObj σ ω κHat := by
    rw [boxLeastSquaresObj_def, Fin.sum_univ_two, h0_eq, h1_eq]
    dsimp [σ, ω, u]
    norm_num
  exact ⟨hmem, hmin, h0_Ioo, hres0, h1_eq, hpos⟩

/-- Concrete `Fin 2` non-vacuity and sharpness witness for `coordBox` linear maximization and
bilinear-box cancellation minimax optimality. -/
private theorem exists_coordBox_max_and_minimax_witness_fin2 :
    ∃ (d c σ ω θOpt : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      (∀ i, 0 < d i) ∧
      sSup ((fun p ↦ (3 : ℝ) + ∑ i, c i * p i) '' coordBox d) = 7 ∧
      θOpt ∈ K ∧
      IsMinOn (fun θ ↦ sSup ((fun p ↦ (3 : ℝ) + ∑ i, (σ i + ω i * θ i) * p i) '' coordBox d))
        K θOpt ∧
      sSup ((fun p ↦ (3 : ℝ) + ∑ i, (σ i + ω i * θOpt i) * p i) '' coordBox d) = 3 := by
  let d : Fin 2 → ℝ := ![(2 : ℝ), 5]
  let c : Fin 2 → ℝ := ![(2 : ℝ), -1]
  let σ : Fin 2 → ℝ := ![(-1 : ℝ), 2]
  let ω : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let θOpt : Fin 2 → ℝ := ![(1 : ℝ), 2]
  let K : Set (Fin 2 → ℝ) := Set.univ
  have hd_pos : ∀ i, 0 < d i := Fin.forall_fin_two.2 ⟨by dsimp [d]; norm_num,
    by dsimp [d]; norm_num⟩
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd_pos i).le
  refine ⟨d, c, σ, ω, θOpt, K, hd_pos, ?_, Set.mem_univ θOpt, ?_⟩
  · rw [sSup_add_sum_coordBox hd_nonneg, Fin.sum_univ_two]
    dsimp [d, c]
    norm_num
  · let I : (Fin 2 → ℝ) → ℝ := fun θ ↦
      sSup ((fun p ↦ (3 : ℝ) + ∑ i, (σ i + ω i * θ i) * p i) '' coordBox d)
    have hlb : ∀ θ ∈ K, (3 : ℝ) ≤ I θ := fun θ _ ↦ by
      dsimp [I]
      rw [sSup_add_sum_coordBox hd_nonneg]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_right _ _) (hd_nonneg i))
    have hI_eq : I θOpt = (3 : ℝ) + ∑ i, max (σ i + ω i * θOpt i) 0 * d i :=
      sSup_add_sum_coordBox hd_nonneg 3 (fun i ↦ σ i + ω i * θOpt i)
    have hnonpos : ∀ i, σ i + ω i * θOpt i ≤ 0 :=
      Fin.forall_fin_two.2 ⟨by dsimp [σ, ω, θOpt]; norm_num, by dsimp [σ, ω, θOpt]; norm_num⟩
    exact isMinOn_box_cancellation_minimax hlb (Set.mem_univ θOpt) hI_eq hd_nonneg hnonpos

end Witnesses

end PaperLib.Optimization

end
