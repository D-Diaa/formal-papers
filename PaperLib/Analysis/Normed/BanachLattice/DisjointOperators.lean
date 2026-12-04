/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.Inessential
public import TauCeti.MeasureTheory.Function.Lp.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Normed.BanachLattice.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Disjointly Strictly Singular Operators and M/L-Weak Compactness on Banach Lattices

This module develops disjointness-based operator classes on normed Riesz spaces and Banach function
lattices, all proved under standard Lean axioms:
1. **Disjointness calculus and linear independence**
   (`PaperLib.HasSolidNorm.linearIndependent_of_pairwise_disjoint`,
   `PaperLib.HasSolidNorm.not_module_finite_topologicalClosure_span_of_disjoint`): every family of
   pairwise disjoint nonzero vectors in a real solid normed lattice is linearly independent over
   `ℝ`, and the closed span of a pairwise disjoint nonzero sequence is infinite-dimensional.
2. **Disjointly strictly singular operators**
   (`PaperLib.ContinuousLinearMap.IsDisjointlyStrictlySingular`): algebraic-span, normalized, and
   `ε`-unit-vector characterizations, left ideal stability, inclusion of strictly singular
   operators, and a concrete sharpness witness on `L²(ℝ)`.
3. **M-weakly compact operators, Banach function lattices, and L-weakly compact operators**
   (`PaperLib.ContinuousLinearMap.IsMWeaklyCompact`, `PaperLib.MeasureTheory.FunctionLattice`,
   `PaperLib.ContinuousLinearMap.IsLWeaklyCompact`): unit-ball and normalized characterizations of
   M-weak compactness, `IsMWeaklyCompact → IsDisjointlyStrictlySingular`, axiomatic Banach
   function lattices with Boolean-algebra set-restriction projections and disjoint measurable
   support extraction, the canonical realization on `MeasureTheory.Lp ℝ r μ` (`1 ≤ r`), finite-
   measure `μ (A n) → 0` equivalence, and `IsLWeaklyCompact → IsMWeaklyCompact` under restriction
   commutation.

## Main definitions
* `PaperLib.ContinuousLinearMap.IsDisjointlyStrictlySingular`
* `PaperLib.ContinuousLinearMap.IsMWeaklyCompact`
* `PaperLib.MeasureTheory.FunctionLattice`
* `PaperLib.MeasureTheory.Lp.setRestrict`
* `PaperLib.ContinuousLinearMap.IsLWeaklyCompact`

## Main results
* `PaperLib.HasSolidNorm.linearIndependent_of_pairwise_disjoint`,
  `PaperLib.HasSolidNorm.not_module_finite_topologicalClosure_span_of_disjoint`
* `PaperLib.ContinuousLinearMap.isDisjointlyStrictlySingular_iff_span`,
  `PaperLib.ContinuousLinearMap.isDisjointlyStrictlySingular_iff_normalized`,
  `PaperLib.ContinuousLinearMap.isDisjointlyStrictlySingular_iff_forall_eps`,
  `PaperLib.ContinuousLinearMap.isDisjointlyStrictlySingular_iff_forall_eps_lt`,
  `PaperLib.ContinuousLinearMap.IsDisjointlyStrictlySingular.comp_left`,
  `PaperLib.ContinuousLinearMap.IsStrictlySingular.isDisjointlyStrictlySingular`
* `PaperLib.ContinuousLinearMap.isMWeaklyCompact_iff_norm_le_one`,
  `PaperLib.ContinuousLinearMap.isMWeaklyCompact_iff_norm_eq_one`,
  `PaperLib.ContinuousLinearMap.IsMWeaklyCompact.comp_left`,
  `PaperLib.ContinuousLinearMap.IsMWeaklyCompact.isDisjointlyStrictlySingular`
* `PaperLib.MeasureTheory.FunctionLattice.setRestrict_comp_self`,
  `PaperLib.MeasureTheory.AEEqFun.exists_disjoint_measurableSet_of_disjoint`,
  `PaperLib.MeasureTheory.Lp.instFunctionLattice`
* `PaperLib.ContinuousLinearMap.isLWeaklyCompact_iff_forall_eps`,
  `PaperLib.ContinuousLinearMap.isLWeaklyCompact_iff_measure_tendsto_zero`,
  `PaperLib.ContinuousLinearMap.IsLWeaklyCompact.isMWeaklyCompact`
* `PaperLib.ContinuousLinearMap.not_isDisjointlyStrictlySingular_id_lp_real`

## References
* P. Meyer-Nieberg, *Banach Lattices*, Universitext, Springer-Verlag, 1991,
  DOI `10.1007/978-3-642-76724-1`.
* C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006,
  DOI `10.1007/978-1-4020-5008-4`.
* F. L. Hernández and B. Rodríguez-Salinas, *On `ℓ^p`-complemented copies in Orlicz spaces*,
  Israel J. Math. **62** (1988), 37–55, DOI `10.1007/bf02767352`.
* J. Flores and F. L. Hernández, *Domination by positive disjointly strictly singular operators*,
  Proc. Amer. Math. Soc. **129** (2001), 1679–1686, DOI `10.1090/s0002-9939-00-05948-7`.
-/

public section
noncomputable section

open _root_.MeasureTheory Filter Set Topology Function
open scoped ENNReal NNReal

namespace PaperLib

private def extractSubseq (P : ℕ → ℕ → Prop) (hex : ∀ k N : ℕ, ∃ n ≥ N, P k n) : ℕ → ℕ
  | 0 => Classical.choose (hex 0 0)
  | k + 1 => Classical.choose (hex (k + 1) (extractSubseq P hex k + 1))

private lemma strictMono_extractSubseq {P : ℕ → ℕ → Prop} (hex : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    StrictMono (extractSubseq P hex) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (k + 1) (extractSubseq P hex k + 1))).left

private lemma extractSubseq_spec {P : ℕ → ℕ → Prop} (hex : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ∀ k, P k (extractSubseq P hex k)
  | 0 => (Classical.choose_spec (hex 0 0)).right
  | k + 1 => (Classical.choose_spec (hex (k + 1) (extractSubseq P hex k + 1))).right

/-! ### 1. Disjointness Calculus and Linear Independence in Solid Normed Lattices -/
section DisjointLinearIndependence

private lemma nonneg_of_two_pow_smul_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] : ∀ (k : ℕ) {y : E}, 0 ≤ ((2 : ℝ) ^ k) • y → 0 ≤ y
  | 0, _, hy => by simpa using hy
  | k + 1, y, hy => by
    let a : E := ((2 : ℝ) ^ k) • y
    have ha : 0 ≤ a + a := by
      simpa [a, pow_succ', mul_smul, show (2 : ℝ) = 1 + 1 by norm_num, add_smul] using hy
    have hle1 : (a ⊓ 0) + (a ⊓ 0) ≤ a ⊓ 0 := add_le_of_nonpos_right inf_le_right
    have hle2 : a ⊓ 0 ≤ (a ⊓ 0) + (a ⊓ 0) := by
      rw [add_inf, inf_add, inf_add, zero_add, add_zero, zero_add]
      exact le_inf (le_inf (inf_le_right.trans ha) inf_le_left) le_rfl
    have h0 : a ⊓ 0 = 0 := by simpa using congrArg (· - (a ⊓ 0)) (le_antisymm hle1 hle2)
    exact nonneg_of_two_pow_smul_nonneg k (inf_eq_right.mp h0)

private lemma smul_nonneg_of_hasSolidNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {c : ℝ} (hc : 0 ≤ c) {x : E}
    (hx : 0 ≤ x) : 0 ≤ c • x := by
  let q : ℕ → ℝ := fun k ↦ (⌊c * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k
  have hq_nn : ∀ k, 0 ≤ q k • x := fun k ↦ nonneg_of_two_pow_smul_nonneg k <| by
    have hpow : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    rw [smul_smul, mul_div_cancel₀ _ hpow, Nat.cast_smul_eq_nsmul]
    exact nsmul_nonneg hx _
  have hq_lim : Tendsto q atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k : ℕ ↦ c - (1 / 2 : ℝ) ^ k)
      (h := fun _ ↦ c) ?_ tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
    · simpa using (tendsto_const_nhds (x := c)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
    · change c - (1 / 2 : ℝ) ^ k ≤ (⌊c * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k
      have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv := (div_lt_div_iff_of_pos_right hp).mpr (Nat.sub_one_lt_floor (c * (2 : ℝ) ^ k))
      rw [one_div_pow]
      rw [sub_div, mul_div_cancel_right₀ c hp.ne'] at hdiv
      linarith [hdiv.le]
    · have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hc hp.le))
  exact isClosed_nonneg.mem_of_tendsto (hq_lim.smul tendsto_const_nhds) (Eventually.of_forall hq_nn)

private lemma abs_smul_le_smul_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {M : ℝ} (a : ℝ) (hMa : |a| ≤ M) (x : E) :
    |a • x| ≤ M • |x| := by
  have hmono : ∀ {r : ℝ}, 0 ≤ r → ∀ {u v : E}, u ≤ v → r • u ≤ r • v := fun hr _ _ huv ↦ by
    rw [← sub_nonneg, ← smul_sub]
    exact smul_nonneg_of_hasSolidNorm hr (sub_nonneg.mpr huv)
  refine (sup_le ?_ ?_).trans (by
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg_of_hasSolidNorm (sub_nonneg.mpr hMa) (abs_nonneg x))
  · rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact hmono ha (le_abs_self x)
    · rw [abs_of_neg ha, show a • x = (-a) • (-x) by simp]
      exact hmono (by linarith) (neg_le_abs x)
  · rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha, ← smul_neg]; exact hmono ha (neg_le_abs x)
    · rw [abs_of_neg ha, show -(a • x) = (-a) • x by simp]
      exact hmono (by linarith) (le_abs_self x)

private lemma abs_smul_inf_abs_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {x y : E} (h : |x| ⊓ |y| = 0)
    (a b : ℝ) : |a • x| ⊓ |b • y| = 0 := by
  have hmono : ∀ {r : ℝ}, 0 ≤ r → ∀ {u v : E}, u ≤ v → r • u ≤ r • v := fun hr _ _ huv ↦ by
    rw [← sub_nonneg, ← smul_sub]
    exact smul_nonneg_of_hasSolidNorm hr (sub_nonneg.mpr huv)
  let M : ℝ := |a| + |b| + 1
  have hM : 0 < M := by positivity
  let e : E ≃o E :=
    { toFun := fun u ↦ M • u, invFun := fun u ↦ M⁻¹ • u
      left_inv := fun u ↦ inv_smul_smul₀ hM.ne' u, right_inv := fun u ↦ smul_inv_smul₀ hM.ne' u
      map_rel_iff' := fun {u v} ↦
        ⟨fun huv ↦ by simpa [inv_smul_smul₀ hM.ne'] using hmono (inv_nonneg.mpr hM.le) huv,
          hmono hM.le⟩ }
  have hMinf : M • |x| ⊓ M • |y| = 0 :=
    (e.map_inf |x| |y|).symm.trans (by rw [h]; exact smul_zero M)
  exact le_antisymm ((inf_le_inf (abs_smul_le_smul_abs a (by dsimp [M]; linarith [abs_nonneg b]) x)
      (abs_smul_le_smul_abs b (by dsimp [M]; linarith [abs_nonneg a]) y)).trans_eq hMinf)
    (le_inf (abs_nonneg _) (abs_nonneg _))

private lemma inf_finset_sum_eq_zero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {ι : Type*} {w : G} (hw : 0 ≤ w) (s : Finset ι) (f : ι → G)
    (hf_nn : ∀ i ∈ s, 0 ≤ f i) (hf_disj : ∀ i ∈ s, w ⊓ f i = 0) : w ⊓ (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [inf_of_le_right hw]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hz₁ := hf_nn a (Finset.mem_insert_self a t)
    have hz₂ := Finset.sum_nonneg fun i hi ↦ hf_nn i (Finset.mem_insert_of_mem hi)
    have h1 := hf_disj a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi ↦ hf_nn i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_disj i (Finset.mem_insert_of_mem hi))
    have hsub : w ⊓ (f a + ∑ i ∈ t, f i) - f a ≤ 0 := by
      rw [inf_sub, add_sub_cancel_left]
      exact (inf_le_inf_right _ (sub_le_self w hz₁)).trans_eq h2
    exact le_antisymm ((le_inf inf_le_left (sub_nonpos.mp hsub)).trans_eq h1)
      (le_inf hw (add_nonneg hz₁ hz₂))

private lemma abs_finset_sum_le {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {ι : Type*} (s : Finset ι) (f : ι → G) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le (f a) _).trans (by gcongr)

namespace HasSolidNorm

/-- In a normed lattice with solid norm, any family of pairwise disjoint nonzero vectors is
linearly independent over `ℝ`. -/
theorem linearIndependent_of_pairwise_disjoint {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {x : ι → E} (hx : ∀ i, x i ≠ 0) (hdisj : Pairwise (fun i j ↦ |x i| ⊓ |x j| = 0)) :
    LinearIndependent ℝ x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i₀ hi₀
  let rest : E := ∑ j ∈ s.erase i₀, g j • x j
  have hsum_zero : |g i₀ • x i₀| ⊓ (∑ j ∈ s.erase i₀, |g j • x j|) = 0 :=
    inf_finset_sum_eq_zero (abs_nonneg _) (s.erase i₀) (fun j ↦ |g j • x j|)
      (fun _ _ ↦ abs_nonneg _) fun j hj ↦
        abs_smul_inf_abs_smul_eq_zero (hdisj (Finset.ne_of_mem_erase hj).symm) (g i₀) (g j)
  have hdisj_rest : |g i₀ • x i₀| ⊓ |rest| = 0 := le_antisymm
    ((inf_le_inf_left _ (abs_finset_sum_le (s.erase i₀) _)).trans_eq hsum_zero)
    (le_inf (abs_nonneg _) (abs_nonneg _))
  have hle : ‖g i₀ • x i₀‖ ≤ ‖∑ j ∈ s, g j • x j‖ := by
    rw [← Finset.add_sum_erase s (fun j ↦ g j • x j) hi₀,
      norm_add_eq_norm_abs_add_abs_of_abs_inf_eq_zero hdisj_rest,
      ← norm_abs_eq_norm (g i₀ • x i₀)]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg rest))
  rw [hsum, norm_zero, norm_smul, Real.norm_eq_abs] at hle
  exact abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_right
    (norm_ne_zero_iff.mpr (hx i₀)))

/-- The closed linear span of a sequence of pairwise disjoint nonzero vectors in a solid normed
lattice is infinite-dimensional. -/
theorem not_module_finite_topologicalClosure_span_of_disjoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {x : ℕ → E} (hx : ∀ n, x n ≠ 0) (hdisj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0)) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range x)).topologicalClosure := fun _ ↦ by
  let M : Submodule ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  let y : ℕ → M := fun n ↦
    ⟨x n, (Submodule.span ℝ (Set.range x)).le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)⟩
  have : Finite ℕ := (LinearIndependent.of_comp M.subtype (v := y)
    (linearIndependent_of_pairwise_disjoint hx hdisj)).finite
  exact _root_.not_finite ℕ

end HasSolidNorm

end DisjointLinearIndependence

/-! ### 2. Disjointly Strictly Singular and M-Weakly Compact Operators -/

namespace ContinuousLinearMap

section DisjointlyStrictlySingularDefs

variable {E Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A continuous linear operator `T : E →L[ℝ] Y` from a normed lattice `E` to a normed space `Y`
is **disjointly strictly singular** (`DSS`) if it is not bounded below on the closed linear span
of any sequence of pairwise disjoint nonzero vectors in `E`. -/
def IsDisjointlyStrictlySingular (T : E →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ≠ 0) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : (Submodule.span ℝ (Set.range x)).topologicalClosure, c * ‖v‖ ≤ ‖T v‖

/-- Characterization of `PaperLib.ContinuousLinearMap.IsDisjointlyStrictlySingular`. -/
@[grind =] theorem isDisjointlyStrictlySingular_iff (T : E →L[ℝ] Y) :
    IsDisjointlyStrictlySingular T ↔
      ∀ x : ℕ → E, (∀ n, x n ≠ 0) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : (Submodule.span ℝ (Set.range x)).topologicalClosure,
          c * ‖v‖ ≤ ‖T v‖ := Iff.rfl

/-- Algebraic-span characterization of `IsDisjointlyStrictlySingular` without closure. -/
theorem isDisjointlyStrictlySingular_iff_span (T : E →L[ℝ] Y) :
    IsDisjointlyStrictlySingular T ↔
      ∀ x : ℕ → E, (∀ n, x n ≠ 0) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : Submodule.span ℝ (Set.range x), c * ‖v‖ ≤ ‖T v‖ := by
  refine ⟨fun hT x hx hdisj ⟨c, hc, hbd⟩ ↦ hT x hx hdisj ⟨c, hc, fun v ↦ ?_⟩,
    fun h x hx hdisj ⟨c, hc, hbd⟩ ↦ h x hx hdisj ⟨c, hc, fun v ↦
      hbd ⟨v.val, (Submodule.span ℝ (Set.range x)).le_topologicalClosure v.property⟩⟩⟩
  exact closure_minimal (s := (Submodule.span ℝ (Set.range x) : Set E)) (fun y hy ↦ hbd ⟨y, hy⟩)
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_norm.comp T.continuous))
    v.property

/-- Left ideal stability: postcomposing a disjointly strictly singular operator with a continuous
linear map preserves `IsDisjointlyStrictlySingular`. -/
theorem IsDisjointlyStrictlySingular.comp_left {T : E →L[ℝ] Y}
    (hT : IsDisjointlyStrictlySingular T) (S : Y →L[ℝ] Z) :
    IsDisjointlyStrictlySingular (S.comp T) := by
  intro x hx hdisj ⟨c, hc, hbd⟩
  refine hT x hx hdisj ⟨c / (‖S‖ + 1), div_pos hc (by positivity), fun v ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * ‖v‖ ≤ ‖S (T v)‖ := hbd v
    _ ≤ ‖S‖ * ‖T v‖ := S.le_opNorm (T v)
    _ ≤ ‖T v‖ * (‖S‖ + 1) := by nlinarith [norm_nonneg (T v)]

/-- A continuous linear operator `T : E →L[ℝ] Y` from a normed lattice `E` to a normed space `Y`
is **M-weakly compact** if `‖T (x n)‖ → 0` for every norm-bounded pairwise disjoint sequence
`x : ℕ → E`. -/
def IsMWeaklyCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → E, Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
    Bornology.IsBounded (Set.range x) → Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0)

/-- Characterization of `PaperLib.ContinuousLinearMap.IsMWeaklyCompact`. -/
@[grind =] theorem isMWeaklyCompact_iff (T : E →L[ℝ] Y) :
    IsMWeaklyCompact T ↔ ∀ x : ℕ → E, Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
      Bornology.IsBounded (Set.range x) → Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := Iff.rfl

/-- Left ideal stability: postcomposing an M-weakly compact operator with a continuous linear map
preserves `IsMWeaklyCompact`. -/
theorem IsMWeaklyCompact.comp_left {T : E →L[ℝ] Y} (hT : IsMWeaklyCompact T) (S : Y →L[ℝ] Z) :
    IsMWeaklyCompact (S.comp T) := fun x hdisj hbdd ↦
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ S.le_opNorm (T (x n)))
    (by simpa using tendsto_const_nhds.mul (hT x hdisj hbdd))

end DisjointlyStrictlySingularDefs

private lemma not_exists_pos_lower_bound_iff_forall_eps {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : Submodule ℝ E) (T : E →L[ℝ] Y) :
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ v : M, c * ‖v‖ ≤ ‖T v‖) ↔
      ∀ ε > 0, ∃ v ∈ M, ‖v‖ = 1 ∧ ‖T v‖ ≤ ε := by
  refine ⟨fun hnot ε hε ↦ ?_, fun h ⟨c, hc, hbd⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    refine hnot ⟨ε, hε, fun v ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr fun h0 ↦ hv0 (Subtype.ext h0)
      let w : E := ‖(v : E)‖⁻¹ • (v : E)
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hTw : ε < ‖(v : E)‖⁻¹ * ‖T v‖ := by
        simpa [w, map_smul, norm_smul, abs_of_pos (inv_pos.mpr hv_pos)] using
          hno w (M.smul_mem _ v.property) hw_norm
      calc ε * ‖v‖ ≤ (‖(v : E)‖⁻¹ * ‖T v‖) * ‖(v : E)‖ :=
            mul_le_mul_of_nonneg_right hTw.le hv_pos.le
        _ = ‖T v‖ := by field_simp [hv_pos.ne']
  · obtain ⟨v, hvM, hv_norm, hTv⟩ := h (c / 2) (half_pos hc)
    have h1 : c * ‖v‖ ≤ ‖T v‖ := hbd ⟨v, hvM⟩
    rw [hv_norm, mul_one] at h1
    linarith

section SolidDisjointOperators

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Normalized-sequence characterization of `IsDisjointlyStrictlySingular` in a solid normed
lattice: it suffices to test pairwise disjoint unit vectors `‖x n‖ = 1`. -/
theorem isDisjointlyStrictlySingular_iff_normalized (T : E →L[ℝ] Y) :
    IsDisjointlyStrictlySingular T ↔
      ∀ x : ℕ → E, (∀ n, ‖x n‖ = 1) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
        ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : (Submodule.span ℝ (Set.range x)).topologicalClosure,
          c * ‖v‖ ≤ ‖T v‖ := by
  refine ⟨fun hT x hx ↦ hT x fun n h0 ↦ by simpa [h0] using hx n, fun h x hx hdisj ↦ ?_⟩
  let y : ℕ → E := fun n ↦ ‖x n‖⁻¹ • x n
  have hy_norm : ∀ n, ‖y n‖ = 1 := fun n ↦ by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx n))]
  have hy_disj : Pairwise (fun m n ↦ |y m| ⊓ |y n| = 0) := fun m n hmn ↦
    abs_smul_inf_abs_smul_eq_zero (hdisj hmn) _ _
  have hspan : Submodule.span ℝ (Set.range y) = Submodule.span ℝ (Set.range x) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨n, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      have hxn : x n = ‖x n‖ • y n := by simp [y, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hx n))]
      rw [hxn]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hy := h y hy_norm hy_disj
  rwa [hspan] at hy

/-- Quantitative `≤ ε` unit-vector characterization of `IsDisjointlyStrictlySingular` on normalized
pairwise disjoint sequences. -/
theorem isDisjointlyStrictlySingular_iff_forall_eps (T : E →L[ℝ] Y) :
    IsDisjointlyStrictlySingular T ↔
      ∀ x : ℕ → E, (∀ n, ‖x n‖ = 1) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
        ∀ ε > 0, ∃ v ∈ Submodule.span ℝ (Set.range x), ‖v‖ = 1 ∧ ‖T v‖ ≤ ε := by
  rw [isDisjointlyStrictlySingular_iff_normalized]
  refine forall₃_congr fun x _ _ ↦ ?_
  rw [← not_exists_pos_lower_bound_iff_forall_eps]
  refine not_congr ⟨fun ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun v ↦ hbd ⟨v.val,
      (Submodule.span ℝ (Set.range x)).le_topologicalClosure v.property⟩⟩,
    fun ⟨c, hc, hbd⟩ ↦ ⟨c, hc, fun v ↦ closure_minimal (s := (Submodule.span ℝ (Set.range x) :
      Set E)) (fun y hy ↦ hbd ⟨y, hy⟩) (isClosed_le (continuous_const.mul continuous_norm)
        (continuous_norm.comp T.continuous)) v.property⟩⟩

/-- Strict `< ε` unit-vector characterization of `IsDisjointlyStrictlySingular` on normalized
pairwise disjoint sequences. -/
theorem isDisjointlyStrictlySingular_iff_forall_eps_lt (T : E →L[ℝ] Y) :
    IsDisjointlyStrictlySingular T ↔
      ∀ x : ℕ → E, (∀ n, ‖x n‖ = 1) → Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
        ∀ ε > 0, ∃ v ∈ Submodule.span ℝ (Set.range x), ‖v‖ = 1 ∧ ‖T v‖ < ε := by
  rw [isDisjointlyStrictlySingular_iff_forall_eps]
  refine forall₃_congr fun _ _ _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨v, hv, hvn, hle⟩ := h (ε / 2) (half_pos hε)
    exact ⟨v, hv, hvn, hle.trans_lt (half_lt_self hε)⟩
  · obtain ⟨v, hv, hvn, hlt⟩ := h ε hε
    exact ⟨v, hv, hvn, hlt.le⟩

/-- Every strictly singular operator on a solid normed lattice is disjointly strictly singular. -/
theorem IsStrictlySingular.isDisjointlyStrictlySingular {T : E →L[ℝ] Y}
    (hT : _root_.ContinuousLinearMap.IsStrictlySingular T) :
    IsDisjointlyStrictlySingular T := fun x hx hdisj ↦
  hT (Submodule.span ℝ (Set.range x)).topologicalClosure
    (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure
    (PaperLib.HasSolidNorm.not_module_finite_topologicalClosure_span_of_disjoint hx hdisj)

/-- Closed-unit-ball characterization of `IsMWeaklyCompact`: `‖T (x n)‖ → 0` for every pairwise
disjoint sequence in the closed unit ball `‖x n‖ ≤ 1`. -/
theorem isMWeaklyCompact_iff_norm_le_one (T : E →L[ℝ] Y) :
    IsMWeaklyCompact T ↔ ∀ x : ℕ → E, Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
      (∀ n, ‖x n‖ ≤ 1) → Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := by
  refine ⟨fun hT x hdisj hx1 ↦ hT x hdisj <| (Metric.isBounded_closedBall (x := (0 : E))
      (r := 1)).subset (by rintro _ ⟨n, rfl⟩; simpa [mem_closedBall_zero_iff] using hx1 n),
    fun h x hdisj hbdd ↦ ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let C : ℝ := max 1 M
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  let y : ℕ → E := fun n ↦ C⁻¹ • x n
  have hy_disj : Pairwise (fun m n ↦ |y m| ⊓ |y n| = 0) := fun m n hmn ↦
    abs_smul_inf_abs_smul_eq_zero (hdisj hmn) _ _
  have hy1 : ∀ n, ‖y n‖ ≤ 1 := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, mul_one]
    exact (hM (x n) ⟨n, rfl⟩).trans (le_max_right 1 M)
  have heq : (fun n ↦ ‖T (x n)‖) = fun n ↦ C * ‖T (y n)‖ := funext fun n ↦ by
    have hxn : x n = C • y n := by simp [y, smul_inv_smul₀ hC.ne']
    rw [hxn, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hC]
  rw [heq]
  simpa using tendsto_const_nhds.mul (h y hy_disj hy1)

/-- Normalized-sequence characterization of `IsMWeaklyCompact`: `T` is M-weakly compact if and only
if `‖T (x n)‖ → 0` for every normalized pairwise disjoint sequence `‖x n‖ = 1`. -/
theorem isMWeaklyCompact_iff_norm_eq_one (T : E →L[ℝ] Y) :
    IsMWeaklyCompact T ↔ ∀ x : ℕ → E, Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
      (∀ n, ‖x n‖ = 1) → Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := by
  rw [isMWeaklyCompact_iff_norm_le_one]
  refine ⟨fun h x hdisj hx1 ↦ h x hdisj fun n ↦ (hx1 n).le, fun h x hdisj hx1 ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex0⟩ := hnot
  have hex : ∀ _ N : ℕ, ∃ n ≥ N, ε ≤ ‖T (x n)‖ := fun _ N ↦ by
    obtain ⟨n, hn, hd⟩ := hex0 N
    exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd⟩
  let φ : ℕ → ℕ := extractSubseq (fun _ n ↦ ε ≤ ‖T (x n)‖) hex
  have hφ_ge : ∀ k, ε ≤ ‖T (x (φ k))‖ := extractSubseq_spec hex
  have hz_pos : ∀ k, 0 < ‖x (φ k)‖ := fun k ↦
    norm_pos_iff.mpr fun h0 ↦ by
      have hk := hφ_ge k
      simp only [h0, map_zero, norm_zero] at hk
      linarith
  let y : ℕ → E := fun k ↦ ‖x (φ k)‖⁻¹ • x (φ k)
  have hy_disj : Pairwise (fun j k ↦ |y j| ⊓ |y k| = 0) := fun j k hjk ↦
    abs_smul_inf_abs_smul_eq_zero (hdisj ((strictMono_extractSubseq hex).injective.ne hjk)) _ _
  have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ by simp [y, norm_smul, inv_mul_cancel₀ (hz_pos k).ne']
  have hTy_ge : ∀ k, ε ≤ ‖T (y k)‖ := fun k ↦ by
    calc ε ≤ ‖T (x (φ k))‖ := hφ_ge k
      _ = ‖x (φ k)‖ * ‖T (y k)‖ := by
        have hxk : x (φ k) = ‖x (φ k)‖ • y k := by simp [y, smul_inv_smul₀ (hz_pos k).ne']
        conv_lhs => rw [hxk, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hz_pos k)]
      _ ≤ ‖T (y k)‖ := (mul_le_mul_of_nonneg_right (hx1 (φ k)) (norm_nonneg _)).trans_eq (one_mul _)
  linarith [ge_of_tendsto' (h y hy_disj hy_norm) hTy_ge]

/-- Every M-weakly compact operator on a solid normed lattice is disjointly strictly singular. -/
theorem IsMWeaklyCompact.isDisjointlyStrictlySingular {T : E →L[ℝ] Y}
    (hT : IsMWeaklyCompact T) : IsDisjointlyStrictlySingular T := by
  rw [isDisjointlyStrictlySingular_iff_normalized]
  intro x hx_norm hdisj ⟨c, hc, hbd⟩
  obtain ⟨n, hn⟩ := (((isMWeaklyCompact_iff_norm_eq_one T).mp hT x hdisj hx_norm).eventually
    (gt_mem_nhds hc)).exists
  have hxn : c * ‖x n‖ ≤ ‖T (x n)‖ := hbd ⟨x n,
    (Submodule.span ℝ (Set.range x)).le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)⟩
  rw [hx_norm n, mul_one] at hxn
  linarith

end SolidDisjointOperators
end ContinuousLinearMap

/-! ### 3. `PaperLib.MeasureTheory.FunctionLattice` and L-Weakly Compact Operators -/

namespace MeasureTheory

/-- A real Banach lattice `F` equipped with a Boolean-algebra family of contractive positive
measurable-set restriction projections `setRestrict s hs : F →L[ℝ] F` (`f ↦ 1_s · f`) and
disjoint measurable support extraction for pairwise disjoint sequences. -/
class FunctionLattice (α : Type*) [MeasurableSpace α] (μ : outParam (Measure α))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] [CompleteSpace F] where
  /-- Continuous linear restriction `f ↦ 1_s · f` to a measurable set `s`. -/
  setRestrict : ∀ (s : Set α), MeasurableSet s → F →L[ℝ] F
  /-- `setRestrict s hs` is norm-contractive (`‖setRestrict s hs f‖ ≤ ‖f‖`). -/
  norm_setRestrict_le : ∀ (s : Set α) (hs : MeasurableSet s) (f : F),
    ‖setRestrict s hs f‖ ≤ ‖f‖
  /-- Restriction to the empty set is the zero operator (`P_∅ = 0`). -/
  setRestrict_empty : setRestrict ∅ MeasurableSet.empty = 0
  /-- Restriction to a `μ`-null measurable set is the zero operator (`μ A = 0 → P_A = 0`). -/
  setRestrict_of_measure_zero :
    ∀ {s : Set α} (hs : MeasurableSet s), μ s = 0 → setRestrict s hs = 0
  /-- Restriction to the whole space is the identity operator (`P_Ω = Id`). -/
  setRestrict_univ :
    setRestrict Set.univ MeasurableSet.univ = _root_.ContinuousLinearMap.id ℝ F
  /-- Multiplicative intersection law (`P_{A ∩ B} = P_A ∘ P_B`). -/
  setRestrict_inter : ∀ {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t),
    setRestrict (s ∩ t) (hs.inter ht) = (setRestrict s hs).comp (setRestrict t ht)
  /-- Additivity on disjoint measurable sets (`P_{A ∪ B} = P_A + P_B`). -/
  setRestrict_union_of_disjoint :
    ∀ {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → setRestrict (s ∪ t) (hs.union ht) = setRestrict s hs + setRestrict t ht
  /-- Positivity of set restriction (`0 ≤ f → 0 ≤ P_A f`). -/
  setRestrict_nonneg : ∀ (s : Set α) (hs : MeasurableSet s) {f : F},
    0 ≤ f → 0 ≤ setRestrict s hs f
  /-- Disjointness of restrictions to disjoint measurable sets (`|P_A u| ⊓ |P_B v| = 0`). -/
  abs_setRestrict_inf_eq_zero_of_disjoint :
    ∀ {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t), Disjoint s t →
      ∀ u v : F, |setRestrict s hs u| ⊓ |setRestrict t ht v| = 0
  /-- Every pairwise disjoint sequence in `F` is supported on a sequence of pairwise disjoint
  measurable sets. -/
  exists_disjoint_measurableSet_of_disjoint :
    ∀ x : ℕ → F, Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) →
      ∃ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
        Pairwise (Disjoint on A) ∧ ∀ n, setRestrict (A n) (hA n) (x n) = x n

/-- Idempotence of measurable-set restriction (`P_A ∘ P_A = P_A`). -/
theorem FunctionLattice.setRestrict_comp_self {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] [CompleteSpace F]
    [FunctionLattice α μ F] (s : Set α) (hs : MeasurableSet s) :
    (FunctionLattice.setRestrict (α := α) (μ := μ) (F := F) s hs).comp
        (FunctionLattice.setRestrict s hs) =
      FunctionLattice.setRestrict s hs := by
  simpa only [Set.inter_self] using
    (FunctionLattice.setRestrict_inter (α := α) (μ := μ) (F := F) hs hs).symm

namespace AEEqFun

/-- Any pairwise disjoint sequence `x : ℕ → (α →ₘ[μ] ℝ)` admits pairwise disjoint measurable sets
`A : ℕ → Set α` such that `(A n).indicator (x n) =ᵐ[μ] x n` for every `n`. -/
theorem exists_disjoint_measurableSet_of_disjoint {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (x : ℕ → α →ₘ[μ] ℝ) (hdisj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0)) :
    ∃ (A : ℕ → Set α) (_ : ∀ n, MeasurableSet (A n)),
      Pairwise (Disjoint on A) ∧ ∀ n, (A n).indicator (x n) =ᵐ[μ] x n := by
  let S : ℕ → Set α := fun n ↦ {t : α | x n t ≠ 0}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (x n).measurable (measurableSet_singleton (0 : ℝ)).compl
  have hS_null : ∀ {m n : ℕ}, m ≠ n → μ (S m ∩ S n) = 0 := fun {m n} hmn ↦ by
    have h0 : |x m| ⊓ |x n| = 0 := hdisj hmn
    have hae : ∀ᵐ t ∂μ, |x m t| ⊓ |x n t| = 0 := by
      filter_upwards [_root_.MeasureTheory.AEEqFun.coeFn_inf |x m| |x n|,
        _root_.MeasureTheory.AEEqFun.coeFn_abs (x m), _root_.MeasureTheory.AEEqFun.coeFn_abs (x n),
        h0 ▸ (_root_.MeasureTheory.AEEqFun.coeFn_zero : ⇑(0 : α →ₘ[μ] ℝ) =ᵐ[μ] 0)]
        with t hinf habs_m habs_n hz
      rw [← habs_m, ← habs_n]; exact (hinf.symm.trans hz).trans rfl
    refine measure_mono_null (t := {t | ¬ (|x m t| ⊓ |x n t| = 0)}) (fun t ⟨hm, hn⟩ ht ↦ ?_)
      (ae_iff.mp hae)
    rcases le_total |x m t| |x n t| with hle | hle
    · exact hm (abs_eq_zero.mp (inf_of_le_left hle ▸ ht))
    · exact hn (abs_eq_zero.mp (inf_of_le_right hle ▸ ht))
  let A : ℕ → Set α := fun n ↦ S n \ ⋃ m ∈ Finset.range n, S m
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (hS_meas n).diff ((Finset.range n).measurableSet_biUnion fun m _ ↦ hS_meas m)
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ Set.disjoint_left.mpr fun t htm htn ↦ by
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · exact htn.right (mem_biUnion (Finset.mem_range.mpr hlt) htm.left)
    · exact htm.right (mem_biUnion (Finset.mem_range.mpr hgt) htn.left)
  refine ⟨A, hA_meas, hA_disj, fun n ↦ ?_⟩
  have hdiff_null : μ (S n \ A n) = 0 := by
    have hsub : S n \ A n ⊆ ⋃ m ∈ Finset.range n, S m ∩ S n := fun t ⟨htS, htA⟩ ↦ by
      obtain ⟨m, hm, htm⟩ := mem_iUnion₂.mp (by by_contra hnot; exact htA ⟨htS, hnot⟩)
      exact mem_biUnion hm ⟨htm, htS⟩
    exact measure_mono_null hsub <| (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr
      fun m hm ↦ hS_null (Finset.mem_range.mp hm).ne
  change ∀ᵐ t ∂μ, (A n).indicator (x n) t = x n t
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hdiff_null
  by_cases htA : t ∈ A n
  · exact (ht (indicator_of_mem htA _)).elim
  · exact ⟨fun hx0 ↦ ht (by simp [htA, hx0]), htA⟩

end AEEqFun

namespace Lp

/-- Underlying linear map `f ↦ 1_s · f` on `MeasureTheory.Lp ℝ r μ`. -/
def setRestrictLinearMap {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞}
    (s : Set α) (hs : MeasurableSet s) :
    _root_.MeasureTheory.Lp ℝ r μ →ₗ[ℝ] _root_.MeasureTheory.Lp ℝ r μ where
  toFun f := ((_root_.MeasureTheory.Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
  map_add' f g := by
    ext1
    have hmf := _root_.MeasureTheory.Lp.memLp f
    have hmg := _root_.MeasureTheory.Lp.memLp g
    filter_upwards [MemLp.coeFn_toLp ((_root_.MeasureTheory.Lp.memLp (f + g)).indicator
        hs.nullMeasurableSet),
      _root_.MeasureTheory.Lp.coeFn_add ((hmf.indicator hs.nullMeasurableSet).toLp (s.indicator f))
        ((hmg.indicator hs.nullMeasurableSet).toLp (s.indicator g)),
      MemLp.coeFn_toLp (hmf.indicator hs.nullMeasurableSet),
      MemLp.coeFn_toLp (hmg.indicator hs.nullMeasurableSet),
      _root_.MeasureTheory.Lp.coeFn_add f g] with t hfg hadd hf hg hsum
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    by_cases hts : t ∈ s
    · rw [indicator_of_mem hts, indicator_of_mem hts, indicator_of_mem hts, hsum, Pi.add_apply]
    · simp [hts]
  map_smul' c f := by
    ext1
    have hmf := _root_.MeasureTheory.Lp.memLp f
    filter_upwards [MemLp.coeFn_toLp ((_root_.MeasureTheory.Lp.memLp (c • f)).indicator
        hs.nullMeasurableSet),
      _root_.MeasureTheory.Lp.coeFn_smul c
        ((hmf.indicator hs.nullMeasurableSet).toLp (s.indicator f)),
      MemLp.coeFn_toLp (hmf.indicator hs.nullMeasurableSet),
      _root_.MeasureTheory.Lp.coeFn_smul c f] with t hcf hsmul hf hcs
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
    by_cases hts : t ∈ s
    · rw [indicator_of_mem hts, indicator_of_mem hts, hcs, Pi.smul_apply]
    · simp [hts]

/-- Measurable-set restriction operator `f ↦ 1_s · f` on `MeasureTheory.Lp ℝ r μ` (`1 ≤ r`). -/
def setRestrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (s : Set α) (hs : MeasurableSet s) :
    _root_.MeasureTheory.Lp ℝ r μ →L[ℝ] _root_.MeasureTheory.Lp ℝ r μ :=
  (setRestrictLinearMap s hs).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    refine _root_.MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
    have hmf := (_root_.MeasureTheory.Lp.memLp f).indicator hs.nullMeasurableSet
    filter_upwards [MemLp.coeFn_toLp hmf] with t ht
    change ‖(hmf.toLp (s.indicator f) : _root_.MeasureTheory.Lp ℝ r μ) t‖ ≤ _
    rw [ht]
    exact norm_indicator_le_norm_self f t

/-- Almost-everywhere formula for `PaperLib.MeasureTheory.Lp.setRestrict`. -/
theorem coeFn_setRestrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (s : Set α) (hs : MeasurableSet s) (f : _root_.MeasureTheory.Lp ℝ r μ) :
    ⇑(Lp.setRestrict s hs f) =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((_root_.MeasureTheory.Lp.memLp f).indicator hs.nullMeasurableSet)

private lemma exists_disjoint_measurableSet_of_disjoint {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : ℕ → _root_.MeasureTheory.Lp ℝ r μ)
    (hdisj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0)) :
    ∃ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
      Pairwise (Disjoint on A) ∧ ∀ n, Lp.setRestrict (A n) (hA n) (x n) = x n := by
  obtain ⟨A, hA, hdisjA, hind⟩ := AEEqFun.exists_disjoint_measurableSet_of_disjoint
    (fun n ↦ (x n : α →ₘ[μ] ℝ)) fun m n hmn ↦ congrArg Subtype.val (hdisj hmn)
  exact ⟨A, hA, hdisjA,
    fun n ↦ _root_.MeasureTheory.Lp.ext ((coeFn_setRestrict (A n) (hA n) (x n)).trans (hind n))⟩

/-- `MeasureTheory.Lp ℝ r μ` (`1 ≤ r`) is a `PaperLib.MeasureTheory.FunctionLattice`. -/
instance instFunctionLattice {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : FunctionLattice α μ (_root_.MeasureTheory.Lp ℝ r μ) where
  setRestrict := Lp.setRestrict
  norm_setRestrict_le s hs f := _root_.MeasureTheory.Lp.norm_le_norm_of_ae_le <|
    (coeFn_setRestrict s hs f).mono fun t ht ↦ ht.symm ▸ norm_indicator_le_norm_self f t
  setRestrict_empty := by
    refine _root_.ContinuousLinearMap.ext fun f ↦ _root_.MeasureTheory.Lp.ext ?_
    filter_upwards [coeFn_setRestrict ∅ MeasurableSet.empty f,
      _root_.MeasureTheory.Lp.coeFn_zero ℝ r μ] with t ht hz
    change (Lp.setRestrict ∅ MeasurableSet.empty f) t = (0 : _root_.MeasureTheory.Lp ℝ r μ) t
    rw [ht, hz, Set.indicator_empty, Pi.zero_apply]
  setRestrict_of_measure_zero {s} hs hμs := by
    refine _root_.ContinuousLinearMap.ext fun f ↦ _root_.MeasureTheory.Lp.ext ?_
    have hnot : ∀ᵐ t ∂μ, t ∉ s := by simpa [ae_iff] using hμs
    filter_upwards [coeFn_setRestrict s hs f,
      _root_.MeasureTheory.Lp.coeFn_zero ℝ r μ, hnot] with t ht hz hts
    change (Lp.setRestrict s hs f) t = (0 : _root_.MeasureTheory.Lp ℝ r μ) t
    rw [ht, hz, Set.indicator_of_notMem hts, Pi.zero_apply]
  setRestrict_univ := by
    refine _root_.ContinuousLinearMap.ext fun f ↦ _root_.MeasureTheory.Lp.ext ?_
    filter_upwards [coeFn_setRestrict Set.univ MeasurableSet.univ f] with t ht
    change (Lp.setRestrict Set.univ MeasurableSet.univ f) t = f t
    rw [ht, Set.indicator_univ]
  setRestrict_inter {s t} hs ht := by
    refine _root_.ContinuousLinearMap.ext fun f ↦ _root_.MeasureTheory.Lp.ext ?_
    filter_upwards [coeFn_setRestrict (s ∩ t) (hs.inter ht) f,
      coeFn_setRestrict s hs (Lp.setRestrict t ht f),
      coeFn_setRestrict t ht f] with x hst hsx htx
    change (Lp.setRestrict (s ∩ t) (hs.inter ht) f) x =
      (Lp.setRestrict s hs (Lp.setRestrict t ht f)) x
    rw [hst, hsx]
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · have hxst : x ∈ s ∩ t := ⟨hxs, hxt⟩
        rw [Set.indicator_of_mem hxst, Set.indicator_of_mem hxs, htx, Set.indicator_of_mem hxt]
      · have hxst : x ∉ s ∩ t := fun h ↦ hxt h.right
        rw [Set.indicator_of_notMem hxst, Set.indicator_of_mem hxs, htx,
          Set.indicator_of_notMem hxt]
    · have hxst : x ∉ s ∩ t := fun h ↦ hxs h.left
      rw [Set.indicator_of_notMem hxst, Set.indicator_of_notMem hxs]
  setRestrict_union_of_disjoint {s t} hs ht hdisj := by
    refine _root_.ContinuousLinearMap.ext fun f ↦ _root_.MeasureTheory.Lp.ext ?_
    filter_upwards [coeFn_setRestrict (s ∪ t) (hs.union ht) f,
      _root_.MeasureTheory.Lp.coeFn_add (Lp.setRestrict s hs f) (Lp.setRestrict t ht f),
      coeFn_setRestrict s hs f,
      coeFn_setRestrict t ht f] with x hun hadd hsx htx
    change (Lp.setRestrict (s ∪ t) (hs.union ht) f) x =
      (Lp.setRestrict s hs f + Lp.setRestrict t ht f) x
    rw [hun, hadd, Pi.add_apply, hsx, htx]
    by_cases hxs : x ∈ s
    · have hxt : x ∉ t := hdisj.notMem_of_mem_left hxs
      have hxst : x ∈ s ∪ t := Or.inl hxs
      rw [Set.indicator_of_mem hxst, Set.indicator_of_mem hxs, Set.indicator_of_notMem hxt,
        add_zero]
    · by_cases hxt : x ∈ t
      · have hxst : x ∈ s ∪ t := Or.inr hxt
        rw [Set.indicator_of_mem hxst, Set.indicator_of_notMem hxs, Set.indicator_of_mem hxt,
          zero_add]
      · have hxst : x ∉ s ∪ t := by rintro (h | h) <;> contradiction
        rw [Set.indicator_of_notMem hxst, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxt,
          add_zero]
  setRestrict_nonneg s hs f hf := by
    rw [← _root_.MeasureTheory.Lp.coeFn_le] at hf ⊢
    filter_upwards [coeFn_setRestrict s hs f,
      _root_.MeasureTheory.Lp.coeFn_zero ℝ r μ, hf] with t ht hz hft
    rw [ht]
    rw [hz, Pi.zero_apply] at hft ⊢
    exact Set.indicator_nonneg (fun _ _ ↦ hft) t
  abs_setRestrict_inf_eq_zero_of_disjoint {s t} hs ht hdisj u v := by
    apply _root_.MeasureTheory.Lp.ext
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_inf |Lp.setRestrict s hs u|
        |Lp.setRestrict t ht v|,
      _root_.MeasureTheory.Lp.coeFn_abs (Lp.setRestrict s hs u),
      _root_.MeasureTheory.Lp.coeFn_abs (Lp.setRestrict t ht v),
      coeFn_setRestrict s hs u, coeFn_setRestrict t ht v,
      _root_.MeasureTheory.Lp.coeFn_zero ℝ r μ] with x hinf habsu habsv hux hvx hz
    rw [hinf, Pi.inf_apply, habsu, habsv, hux, hvx, hz, Pi.zero_apply]
    by_cases hxs : x ∈ s
    · have hxt : x ∉ t := hdisj.notMem_of_mem_left hxs
      rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hxt, abs_zero]
      exact min_eq_right (abs_nonneg _)
    · rw [Set.indicator_of_notMem hxs, abs_zero]
      exact min_eq_left (abs_nonneg _)
  exists_disjoint_measurableSet_of_disjoint := by exact exists_disjoint_measurableSet_of_disjoint

end Lp
end MeasureTheory

namespace ContinuousLinearMap

section LWeaklyCompact

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [HasSolidNorm F] [CompleteSpace F]
  [PaperLib.MeasureTheory.FunctionLattice α μ F]

variable (μ) in
/-- A continuous linear operator `T : E →L[ℝ] F` into a `PaperLib.MeasureTheory.FunctionLattice`
`F` on `(α, μ)` is **L-weakly compact** if `sup_{‖f‖ ≤ 1} ‖1_{A_n} T f‖ → 0` for every sequence of
measurable sets `A : ℕ → Set α` whose indicator functions converge `μ`-almost everywhere to `0`. -/
def IsLWeaklyCompact (T : E →L[ℝ] F) : Prop :=
  ∀ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
    (∀ᵐ t ∂μ, Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ) t) atTop (𝓝 0)) →
    Tendsto (fun n ↦ sSup ((fun f : E ↦
      ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖) ''
        Metric.closedBall (0 : E) 1)) atTop (𝓝 0)

variable (μ) in
/-- Characterization of `PaperLib.ContinuousLinearMap.IsLWeaklyCompact`. -/
@[grind =] theorem isLWeaklyCompact_iff (T : E →L[ℝ] F) :
    IsLWeaklyCompact μ T ↔ ∀ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
      (∀ᵐ t ∂μ, Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ) t) atTop (𝓝 0)) →
      Tendsto (fun n ↦ sSup ((fun f : E ↦
        ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖) ''
          Metric.closedBall (0 : E) 1)) atTop (𝓝 0) := Iff.rfl

private lemma bddAbove_setRestrict_closedBall (s : Set α) (hs : MeasurableSet s) (T : E →L[ℝ] F) :
    BddAbove ((fun f : E ↦ ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict s hs (T f)‖) ''
      Metric.closedBall (0 : E) 1) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (PaperLib.MeasureTheory.FunctionLattice.norm_setRestrict_le s hs (T f)).trans
    ((T.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg T)
      (by simpa [mem_closedBall_zero_iff] using hf)))

private lemma sSup_setRestrict_closedBall_nonneg (s : Set α) (hs : MeasurableSet s)
    (T : E →L[ℝ] F) :
    0 ≤ sSup ((fun f : E ↦ ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict s hs (T f)‖) ''
      Metric.closedBall (0 : E) 1) :=
  le_csSup (bddAbove_setRestrict_closedBall s hs T)
    ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩

variable (μ) in
/-- Quantitative `ε`-ball characterization of `IsLWeaklyCompact`. -/
theorem isLWeaklyCompact_iff_forall_eps (T : E →L[ℝ] F) :
    IsLWeaklyCompact μ T ↔ ∀ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
      (∀ᵐ t ∂μ, Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ) t) atTop (𝓝 0)) →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ f : E, ‖f‖ ≤ 1 →
        ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖ ≤ ε := by
  refine ⟨fun hT A hA hae ε hε ↦ ?_, fun h A hA hae ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hT A hA hae)) ε hε
    refine ⟨N, fun n hn f hf1 ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sSup_setRestrict_closedBall_nonneg (A n) (hA n) T)]
      at hlt
    exact (le_csSup (bddAbove_setRestrict_closedBall (A n) (hA n) T)
      ⟨f, by simpa [mem_closedBall_zero_iff] using hf1, rfl⟩).trans hlt.le
  · obtain ⟨N, hN⟩ := h A hA hae (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sSup_setRestrict_closedBall_nonneg (A n) (hA n) T)]
    refine (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_).trans_lt
      (half_lt_self hε)
    rintro _ ⟨f, hf, rfl⟩
    exact hN n hn f (by simpa [mem_closedBall_zero_iff] using hf)

variable (μ) in
/-- On a finite measure space, `T : E →L[ℝ] F` is L-weakly compact if and only if
`sup_{‖f‖ ≤ 1} ‖1_{A_n} T f‖ → 0` for every sequence of measurable sets with `μ (A n) → 0`. -/
theorem isLWeaklyCompact_iff_measure_tendsto_zero [IsFiniteMeasure μ] (T : E →L[ℝ] F) :
    IsLWeaklyCompact μ T ↔ ∀ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ sSup ((fun f : E ↦
        ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖) ''
          Metric.closedBall (0 : E) 1)) atTop (𝓝 0) := by
  refine ⟨fun hT A hA hμ ↦ ?_, fun h A hA hae ↦ h A hA ?_⟩
  · let u : ℕ → ℝ := fun n ↦ sSup ((fun f : E ↦
      ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖) ''
        Metric.closedBall (0 : E) 1)
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hex0⟩ := hnot
    have hex_u : ∀ _ N : ℕ, ∃ n ≥ N, ε ≤ u n := fun _ N ↦ by
      obtain ⟨n, hn, hd⟩ := hex0 N
      exact ⟨n, hn, by
        simpa [u, Real.dist_eq, abs_of_nonneg (sSup_setRestrict_closedBall_nonneg (A n) (hA n) T)]
          using hd⟩
    let ψ : ℕ → ℕ := extractSubseq (fun _ n ↦ ε ≤ u n) hex_u
    have hψ_ge : ∀ k, ε ≤ u (ψ k) := extractSubseq_spec hex_u
    have hμψ : Tendsto (fun k ↦ μ (A (ψ k))) atTop (𝓝 0) :=
      hμ.comp (strictMono_extractSubseq hex_u).tendsto_atTop
    have hex_m : ∀ j N : ℕ, ∃ k ≥ N, μ (A (ψ k)) ≤ (1 / 2 : ℝ≥0∞) ^ j := fun j N ↦ by
      have hp : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j :=
        pos_iff_ne_zero.mpr (pow_ne_zero j (by norm_num))
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hμψ.eventually (Iio_mem_nhds hp))
      exact ⟨max N M, le_max_left N M, (hM (max N M) (le_max_right N M)).le⟩
    let χ : ℕ → ℕ := extractSubseq (fun j k ↦ μ (A (ψ k)) ≤ (1 / 2 : ℝ≥0∞) ^ j) hex_m
    let C : ℕ → Set α := fun j ↦ A (ψ (χ j))
    have htsum : (∑' j, μ (C j)) ≠ ∞ := by
      have hle : (fun j ↦ μ (C j)) ≤ fun j : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ j := extractSubseq_spec hex_m
      refine ((tsum_le_tsum hle).trans_lt ?_).ne
      rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num]
      simp
    have hae_C : ∀ᵐ t ∂μ, Tendsto (fun j ↦ (C j).indicator (1 : α → ℝ) t) atTop (𝓝 0) := by
      filter_upwards [ae_eventually_notMem htsum] with t ht
      exact tendsto_const_nhds.congr' (ht.mono fun _ hj ↦ (indicator_of_notMem hj _).symm)
    linarith [ge_of_tendsto' (hT C (fun j ↦ hA (ψ (χ j))) hae_C) fun j ↦ hψ_ge (χ j)]
  · have hlim_enn : ∀ᵐ t ∂μ,
        Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ≥0∞) t) atTop (𝓝 ((0 : α → ℝ≥0∞) t)) := by
      filter_upwards [hae] with t ht
      have hev : ∀ᶠ n in atTop, |(A n).indicator (1 : α → ℝ) t| < 1 / 2 := by
        simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht) (1 / 2) (by norm_num)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      by_cases htA : t ∈ A n
      · simp only [Set.indicator_of_mem htA, Pi.one_apply, abs_one] at hn
        linarith
      · simp [htA]
    have hdom := tendsto_lintegral_of_dominated_convergence
      (F := fun n ↦ (A n).indicator (1 : α → ℝ≥0∞)) (f := 0) (bound := fun _ ↦ 1)
      (fun n ↦ measurable_const.indicator (hA n))
      (fun n ↦ Eventually.of_forall fun t ↦ by by_cases h : t ∈ A n <;> simp [h])
      (by simp [measure_ne_top μ Set.univ]) hlim_enn
    simpa [lintegral_indicator_one, hA] using hdom

variable (μ) in
/-- On a finite measure space, `T : E →L[ℝ] F` is L-weakly compact if and only if `T` maps the
closed unit ball uniformly small on measurable sets of sufficiently small measure (`ε`-`δ`
characterization). -/
theorem isLWeaklyCompact_iff_forall_eps_exists_delta [IsFiniteMeasure μ] (T : E →L[ℝ] F) :
    IsLWeaklyCompact μ T ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (A : Set α) (hA : MeasurableSet A), μ A < δ →
        sSup ((fun f : E ↦
          ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict A hA (T f)‖) ''
            Metric.closedBall (0 : E) 1) < ε := by
  rw [isLWeaklyCompact_iff_measure_tendsto_zero μ]
  refine ⟨fun hT ε hε ↦ ?_, fun h A hA hμ ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hδ : ∀ n : ℕ, (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
      ENNReal.ofReal_pos.mpr (by positivity)
    choose A hA hAμ hAsup using fun n : ℕ ↦ hnot (ENNReal.ofReal (1 / ((n : ℝ) + 1))) (hδ n)
    have hμ_lim : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ bot_le) (fun n ↦ (hAμ n).le)
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
    linarith [ge_of_tendsto' (hT A hA hμ_lim) hAsup]
  · obtain ⟨δ, hδ, hδ_lt⟩ := h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.eventually (Iio_mem_nhds hδ))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (sSup_setRestrict_closedBall_nonneg (A n) (hA n) T)]
    exact hδ_lt (A n) (hA n) (hN n hn)

/-- An L-weakly compact operator `T : E →L[ℝ] F` between two
`PaperLib.MeasureTheory.FunctionLattice`s on `(α, μ)` that commutes with measurable-set restrictions
`FunctionLattice.setRestrict` is M-weakly compact. -/
theorem IsLWeaklyCompact.isMWeaklyCompact [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [CompleteSpace E]
    [PaperLib.MeasureTheory.FunctionLattice α μ E] {T : E →L[ℝ] F} (hT : IsLWeaklyCompact μ T)
    (hcomm : ∀ (s : Set α) (hs : MeasurableSet s) (v : E),
      T (PaperLib.MeasureTheory.FunctionLattice.setRestrict s hs v) =
        PaperLib.MeasureTheory.FunctionLattice.setRestrict s hs (T v)) :
    IsMWeaklyCompact T := by
  intro x hdisj hbdd
  obtain ⟨A, hA, hdisjA, hxA⟩ :=
    PaperLib.MeasureTheory.FunctionLattice.exists_disjoint_measurableSet_of_disjoint (α := α) x
      hdisj
  have hae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ (A n).indicator (1 : α → ℝ) t) atTop (𝓝 0) :=
    Eventually.of_forall fun t ↦ by
      by_cases hex : ∃ n₀, t ∈ A n₀
      · obtain ⟨n₀, hn₀⟩ := hex
        refine tendsto_const_nhds.congr' ((eventually_gt_atTop n₀).mono fun n hn ↦ ?_)
        have ht_not : t ∉ A n := fun htn ↦ (hdisjA hn.ne').le_bot ⟨htn, hn₀⟩
        simp [ht_not]
      · push Not at hex; simp [hex]
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max 1 M₀
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := M)).mul (hT A hA hae))
  let u : E := M⁻¹ • x n
  have hu1 : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
    exact (hM₀ (x n) ⟨n, rfl⟩).trans (le_max_right 1 M₀)
  have hTxn :
      T (x n) = M • PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T u) := by
    calc T (x n) = T (PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (x n)) := by
          rw [hxA n]
      _ = PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T (x n)) :=
          hcomm (A n) (hA n) _
      _ = M • PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T u) := by
          have hxu : x n = M • u := by simp [u, smul_inv_smul₀ hM.ne']
          conv_lhs => rw [hxu, map_smul, map_smul]
  rw [hTxn, norm_smul, Real.norm_eq_abs, abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_setRestrict_closedBall (A n) (hA n) T)
      ⟨u, by simpa [mem_closedBall_zero_iff] using hu1, rfl⟩) hM.le

end LWeaklyCompact

/-! ### 4. Concrete Infinite-Dimensional Sharpness and Non-Vacuity Witnesses -/

/-- Sharpness witness on infinite-dimensional `L²(ℝ)`: the identity operator on
`MeasureTheory.Lp ℝ 2 volume` is **not** disjointly strictly singular. -/
theorem not_isDisjointlyStrictlySingular_id_lp_real :
    ¬ IsDisjointlyStrictlySingular
        (_root_.ContinuousLinearMap.id ℝ (_root_.MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))) := by
  intro hid
  let μ : Measure ℝ := volume
  have hmeas : ∀ n : ℕ, MeasurableSet (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := fun _ ↦ measurableSet_Ico
  have hfin : ∀ n : ℕ, μ (Set.Ico (n : ℝ) ((n : ℝ) + 1)) ≠ ∞ := fun n ↦ by
    simp [μ, Real.volume_Ico]
  let x : ℕ → _root_.MeasureTheory.Lp ℝ 2 μ :=
    fun n ↦ indicatorConstLp 2 (hmeas n) (hfin n) (1 : ℝ)
  have hx_ne : ∀ n, x n ≠ 0 := fun n h0 ↦ by
    have hn : ‖x n‖ = 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by simp)]
      simp [μ, measureReal_def, Real.volume_Ico]
    simp [h0] at hn
  have hdisj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0) := fun m n hmn ↦ by
    ext1
    filter_upwards [_root_.MeasureTheory.Lp.coeFn_inf |x m| |x n|,
      _root_.MeasureTheory.Lp.coeFn_abs (x m), _root_.MeasureTheory.Lp.coeFn_abs (x n),
      indicatorConstLp_coeFn (p := 2) (hs := hmeas m) (hμs := hfin m) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := hmeas n) (hμs := hfin n) (c := (1 : ℝ)),
      _root_.MeasureTheory.Lp.coeFn_zero ℝ 2 μ] with t hinf habs_m habs_n hm hn hz
    rw [hinf, Pi.inf_apply, habs_m, habs_n, hm, hn, hz, Pi.zero_apply]
    by_cases htm : t ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)
    · have htn : t ∉ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
        rintro ⟨hn1, hn2⟩
        have h1 : m < n + 1 := by exact_mod_cast hm1_lt (htm.left.trans_lt hn2)
        have h2 : n < m + 1 := by exact_mod_cast hm1_lt (hn1.trans_lt htm.right)
        exact hmn (by omega)
      simp [htm, htn]
    · simp [htm]
  exact hid x hx_ne hdisj ⟨1, zero_lt_one, fun v ↦ by simp⟩
where
  hm1_lt {a b : ℕ} (h : (a : ℝ) < (b : ℝ) + 1) : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by
    push_cast; exact h

-- Non-vacuity witness on infinite-dimensional `L²((0, 1))`: there exists a nonzero continuous
-- linear operator on `MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo 0 1))` satisfying
-- `IsLWeaklyCompact`.
example :
    let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    ∃ T : _root_.MeasureTheory.Lp ℝ 2 μ₀ →L[ℝ] _root_.MeasureTheory.Lp ℝ 2 μ₀,
      T ≠ 0 ∧ IsLWeaklyCompact μ₀ T := by
  intro μ₀
  have hfin_univ : μ₀ Set.univ < ∞ := by simp [μ₀, Real.volume_Ioo]
  have : IsFiniteMeasure μ₀ := ⟨hfin_univ⟩
  let g₀ : _root_.MeasureTheory.Lp ℝ 2 μ₀ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ _) (1 : ℝ)
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    simp [μ₀, measureReal_def, Real.volume_Ioo]
  obtain ⟨φ, hφ_norm, hφ_g₀⟩ := exists_dual_vector ℝ g₀ (by intro h; simp [h] at hg₀_norm)
  let T : _root_.MeasureTheory.Lp ℝ 2 μ₀ →L[ℝ] _root_.MeasureTheory.Lp ℝ 2 μ₀ := φ.smulRight g₀
  refine ⟨T, fun h0 ↦ ?_, ?_⟩
  · have hTg := congrArg
      (fun S : _root_.MeasureTheory.Lp ℝ 2 μ₀ →L[ℝ] _root_.MeasureTheory.Lp ℝ 2 μ₀ ↦ ‖S g₀‖) h0
    simp [T, hφ_g₀, hg₀_norm] at hTg
  · rw [isLWeaklyCompact_iff_measure_tendsto_zero μ₀]
    intro A hA hμ
    have hbound : ∀ n, sSup ((fun f : _root_.MeasureTheory.Lp ℝ 2 μ₀ ↦
        ‖PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f)‖) ''
          Metric.closedBall 0 1) ≤ (μ₀.real (A n)) ^ (1 / (2 : ℝ)) := fun n ↦ by
      refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hf
      have hind : PaperLib.MeasureTheory.FunctionLattice.setRestrict (A n) (hA n) (T f) =
          φ f • indicatorConstLp 2 (hA n) (measure_ne_top μ₀ _) (1 : ℝ) := by
        change PaperLib.MeasureTheory.Lp.setRestrict (A n) (hA n) (φ f • g₀) = _
        rw [map_smul]; congr 1; ext1
        filter_upwards [PaperLib.MeasureTheory.Lp.coeFn_setRestrict (A n) (hA n) g₀,
          indicatorConstLp_coeFn (p := 2) (μ := μ₀) (hs := MeasurableSet.univ)
            (hμs := measure_ne_top μ₀ _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ₀) (hs := hA n)
            (hμs := measure_ne_top μ₀ _) (c := (1 : ℝ))] with t h1 h2 h3
        rw [h1, h3]
        by_cases htA : t ∈ A n
        · rw [indicator_of_mem htA, indicator_of_mem htA]
          exact h2.trans (indicator_of_mem (mem_univ t) _)
        · simp [htA]
      dsimp only
      rw [hind, norm_smul, norm_indicatorConstLp (by norm_num) (by simp)]
      simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
      calc ‖φ f‖ * μ₀.real (A n) ^ (1 / (2 : ℝ))
          ≤ (‖φ‖ * ‖f‖) * μ₀.real (A n) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (φ.le_opNorm f) (by positivity)
        _ ≤ μ₀.real (A n) ^ (1 / (2 : ℝ)) := by
            rw [hφ_norm, one_mul]
            exact (mul_le_mul_of_nonneg_right hf1 (by positivity)).trans_eq (one_mul _)
    refine squeeze_zero (fun n ↦ sSup_setRestrict_closedBall_nonneg (A n) (hA n) T) hbound ?_
    have hreal : Tendsto (fun n ↦ μ₀.real (A n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμ
    have hrpow : Tendsto (fun n ↦ μ₀.real (A n) ^ (1 / (2 : ℝ))) atTop
        (𝓝 ((0 : ℝ) ^ (1 / (2 : ℝ)))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (1 / (2 : ℝ)) (Or.inr (by positivity))).tendsto.comp
        hreal
    simpa using hrpow

end ContinuousLinearMap
end PaperLib
