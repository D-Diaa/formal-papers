/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Weighted $\ell^1$ Banach Spaces, Schauder-Basis Norms, and Infinite Matrix Operators

This module develops weighted $\ell^1$ Banach sequence spaces (`BanachAlgebra.WeightedLpOne`),
weighted $\ell^1$ Schauder-basis operator-norm and subspace-partition identities on
`SchauderBasis`, and truncation-projection and infinite-matrix continuous linear operators on
`BanachAlgebra.WeightedLpOne` under standard Lean axioms.

## Main declarations

* `BanachAlgebra.PositiveWeight`, `BanachAlgebra.WeightedLpOne`,
  `BanachAlgebra.WeightedLpOne.single`, `BanachAlgebra.WeightedLpOne.coordCLM`,
  `BanachAlgebra.WeightedLpOne.truncProj`, `BanachAlgebra.WeightedLpOne.equivLp`,
  `BanachAlgebra.WeightedLpOne.curryLinearIsometryEquiv`,
  `BanachAlgebra.WeightedLpOne.unconditionalSchauderBasis`,
  `BanachAlgebra.WeightedLpOne.schauderBasis`.
* `SchauderBasis.norm_basis_eq_weight`, `SchauderBasis.bddAbove_range_norm_apply_basis_div`,
  `SchauderBasis.opNorm_eq_ciSup_of_tsum_norm`, `SchauderBasis.subspaceOf`,
  `SchauderBasis.opNorm_comp_subspaceOf_eq_ciSup`,
  `SchauderBasis.opNorm_eq_max_comp_subspaceOf_of_union_eq_univ`,
  `SchauderBasis.opNorm_eq_max_comp_subspaceOf_compl`.
* `BanachAlgebra.WeightedLpOne.opNorm_eq_max_comp_truncProj`,
  `BanachAlgebra.WeightedLpOne.opNorm_comp_truncProj_eq_range`,
  `BanachAlgebra.WeightedLpOne.matrixCLM`, `BanachAlgebra.WeightedLpOne.mulMatrixCLM`,
  `BanachAlgebra.WeightedLpOne.norm_mulMatrixCLM_eq`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace BanachAlgebra

/-! ### 1. Positive Weights and Weighted $\ell^1$ Banach Spaces -/

/-- A weight function `w : ι → ℝ` is strictly positive if `0 < w i` for every index `i : ι`. -/
class PositiveWeight {ι : Type*} (w : ι → ℝ) : Prop where
  /-- Strict positivity of the weight at every index. -/
  pos : ∀ i : ι, 0 < w i

namespace PositiveWeight

variable {ι : Type*} {w : ι → ℝ}

theorem pos_apply [PositiveWeight w] (i : ι) : 0 < w i := PositiveWeight.pos i

theorem nonneg_apply [PositiveWeight w] (i : ι) : 0 ≤ w i := (pos_apply i).le

theorem ne_zero_apply [PositiveWeight w] (i : ι) : w i ≠ 0 := (pos_apply i).ne'

instance instConstOne : PositiveWeight (fun _ : ι ↦ (1 : ℝ)) := ⟨fun _ ↦ one_pos⟩

instance instOne : PositiveWeight (1 : ι → ℝ) := ⟨fun _ ↦ one_pos⟩

theorem of_geometric {η : ℝ} (hη : 0 < η) : PositiveWeight (fun n : ℕ ↦ η ^ n) :=
  ⟨fun n ↦ pow_pos hη n⟩

instance instGeometricNat {η : ℝ} [hη : Fact (0 < η)] : PositiveWeight (fun n : ℕ ↦ η ^ n) :=
  of_geometric hη.out

theorem of_bilateralGeometric {ν : ℝ} (hν : 0 < ν) :
    PositiveWeight (fun k : ℤ ↦ ν ^ k.natAbs) := ⟨fun k ↦ pow_pos hν k.natAbs⟩

instance instBilateralGeometricInt {ν : ℝ} [hν : Fact (0 < ν)] :
    PositiveWeight (fun k : ℤ ↦ ν ^ k.natAbs) := of_bilateralGeometric hν.out

instance instProd {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    [PositiveWeight w₁] [PositiveWeight w₂] :
    PositiveWeight (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) :=
  ⟨fun p ↦ mul_pos (pos_apply p.1) (pos_apply p.2)⟩

instance instMul {w₁ w₂ : ι → ℝ} [PositiveWeight w₁] [PositiveWeight w₂] :
    PositiveWeight (fun i : ι ↦ w₁ i * w₂ i) := ⟨fun i ↦ mul_pos (pos_apply i) (pos_apply i)⟩

instance instInv [PositiveWeight w] : PositiveWeight (fun i : ι ↦ (w i)⁻¹) :=
  ⟨fun i ↦ inv_pos.mpr (pos_apply i)⟩

theorem const_mul [PositiveWeight w] {c : ℝ} (hc : 0 < c) :
    PositiveWeight (fun i : ι ↦ c * w i) := ⟨fun i ↦ mul_pos hc (pos_apply i)⟩

instance instConstMul [PositiveWeight w] {c : ℝ} [hc : Fact (0 < c)] :
    PositiveWeight (fun i : ι ↦ c * w i) := const_mul hc.out

end PositiveWeight

/-- The weighted $\ell^1$ space $\ell^1_w(\iota; E)$ of families `u : ι → E` whose weighted norm
series $\sum_{i \in \iota} \|u_i\| w(i)$ is summable. -/
structure WeightedLpOne {ι : Type*} (w : ι → ℝ) (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying family of elements indexed by `ι`. -/
  toFun : ι → E
  /-- Summability of the weighted coordinate norms `i ↦ ‖toFun i‖ * w i`. -/
  summable' : Summable (fun i : ι ↦ ‖toFun i‖ * w i)

namespace WeightedLpOne

section BanachSpace

variable {ι : Type*} {w : ι → ℝ} {E : Type*} [NormedAddCommGroup E]

instance instCoeFun : CoeFun (WeightedLpOne w E) (fun _ ↦ ι → E) := ⟨toFun⟩

@[simp] theorem coe_mk (f : ι → E) (hf : Summable (fun i ↦ ‖f i‖ * w i)) :
    ((⟨f, hf⟩ : WeightedLpOne w E) : ι → E) = f := by rfl

@[ext] theorem ext {u v : WeightedLpOne w E} (h : ∀ i : ι, u i = v i) : u = v := by
  cases u; cases v; congr; exact funext h

theorem summable_norm_mul_weight (u : WeightedLpOne w E) :
    Summable (fun i : ι ↦ ‖u i‖ * w i) := u.summable'

variable [PositiveWeight w]

instance instAddCommGroup : AddCommGroup (WeightedLpOne w E) where
  zero := ⟨0, by simp⟩
  neg u := ⟨-⇑u, by simpa using u.summable'⟩
  add u v := ⟨⇑u + ⇑v, Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i))
    (fun i ↦ (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (PositiveWeight.nonneg_apply i)).trans_eq (add_mul _ _ _)) (u.summable'.add v.summable')⟩
  sub u v := ⟨⇑u - ⇑v, Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i))
    (fun i ↦ (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (PositiveWeight.nonneg_apply i)).trans_eq (add_mul _ _ _)) (u.summable'.add v.summable')⟩
  nsmul n u := ⟨n • ⇑u, Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i))
    (fun i ↦ (mul_le_mul_of_nonneg_right (norm_nsmul_le : ‖n • u i‖ ≤ (n : ℝ) * ‖u i‖)
      (PositiveWeight.nonneg_apply i)).trans_eq (mul_assoc _ _ _))
    (u.summable'.mul_left (n : ℝ))⟩
  zsmul z u := ⟨z • ⇑u, Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i))
    (fun i ↦ (mul_le_mul_of_nonneg_right (norm_zsmul_le z (u i))
      (PositiveWeight.nonneg_apply i)).trans_eq (mul_assoc _ _ _)) (u.summable'.mul_left ‖z‖)⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ zero_smul ℕ _
  nsmul_succ n u := ext fun i ↦ succ_nsmul (u i) n
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  zsmul_zero' _ := ext fun _ ↦ zero_smul ℤ _
  zsmul_succ' n u := ext fun i ↦ SubNegMonoid.zsmul_succ' n (u i)
  zsmul_neg' n u := ext fun i ↦ SubNegMonoid.zsmul_neg' n (u i)
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

@[simp, grind =] theorem coe_zero : ⇑(0 : WeightedLpOne w E) = 0 := by rfl

@[simp, grind =] theorem coe_add (u v : WeightedLpOne w E) : ⇑(u + v) = ⇑u + ⇑v := by rfl

@[simp, grind =] theorem coe_neg (u : WeightedLpOne w E) : ⇑(-u) = -⇑u := by rfl

@[simp, grind =] theorem coe_sub (u v : WeightedLpOne w E) : ⇑(u - v) = ⇑u - ⇑v := by rfl

@[simp, grind =] theorem coe_sum {α : Type*} (s : Finset α) (f : α → WeightedLpOne w E) :
    ⇑(∑ a ∈ s, f a) = ∑ a ∈ s, ⇑(f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, coe_add, ih, Finset.sum_insert ha]

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedLpOne w E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ∑' i : ι, ‖u i‖ * w i
      map_zero' := by simp
      add_le' := fun u v ↦ by
        rw [← u.summable'.tsum_add v.summable']
        exact (u + v).summable'.tsum_le_tsum
          (fun i ↦ (mul_le_mul_of_nonneg_right (norm_add_le _ _)
            (PositiveWeight.nonneg_apply i)).trans_eq (add_mul _ _ _))
          (u.summable'.add v.summable')
      neg' := fun _ ↦ by simp
      eq_zero_of_map_eq_zero' := fun u hu ↦ ext fun i ↦ by
        have hi : ‖u i‖ * w i ≤ 0 := hu ▸ u.summable'.le_tsum i fun j _ ↦
          mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply j)
        have h0 := le_antisymm hi (mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i))
        exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (PositiveWeight.ne_zero_apply i)) }

theorem norm_eq_tsum (u : WeightedLpOne w E) : ‖u‖ = ∑' i : ι, ‖u i‖ * w i := by rfl

theorem hasSum_norm_mul_weight (u : WeightedLpOne w E) :
    HasSum (fun i : ι ↦ ‖u i‖ * w i) ‖u‖ := u.summable'.hasSum

theorem norm_apply_mul_le_norm (u : WeightedLpOne w E) (i : ι) : ‖u i‖ * w i ≤ ‖u‖ :=
  u.summable'.le_tsum i fun j _ ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply j)

theorem norm_apply_le_div_weight (u : WeightedLpOne w E) (i : ι) : ‖u i‖ ≤ ‖u‖ / w i :=
  (le_div_iff₀ (PositiveWeight.pos_apply i)).mpr (norm_apply_mul_le_norm u i)

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (WeightedLpOne w E) where
  smul c u := ⟨c • ⇑u, (u.summable'.mul_left ‖c‖).congr fun i ↦ by
    change ‖c‖ * (‖u i‖ * w i) = ‖c • u i‖ * w i; rw [norm_smul, mul_assoc]⟩
  one_smul u := ext fun i ↦ one_smul 𝕜 (u i)
  mul_smul c₁ c₂ u := ext fun i ↦ mul_smul c₁ c₂ (u i)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c u v := ext fun i ↦ smul_add c (u i) (v i)
  add_smul c₁ c₂ u := ext fun i ↦ add_smul c₁ c₂ (u i)
  zero_smul u := ext fun i ↦ zero_smul 𝕜 (u i)
  norm_smul_le c u := by
    change (∑' i : ι, ‖c • u i‖ * w i) ≤ ‖c‖ * ∑' i : ι, ‖u i‖ * w i
    rw [← tsum_mul_left]; exact le_of_eq <| tsum_congr fun i ↦ by rw [norm_smul, mul_assoc]

@[simp, grind =] theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (u : WeightedLpOne w E) : ⇑(c • u) = c • ⇑u := by rfl

instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [SMulCommClass 𝕜₁ 𝕜₂ E] :
    SMulCommClass 𝕜₁ 𝕜₂ (WeightedLpOne w E) := ⟨fun c₁ c₂ u ↦ ext fun i ↦ smul_comm c₁ c₂ (u i)⟩

instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [SMul 𝕜₁ 𝕜₂]
    [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [IsScalarTower 𝕜₁ 𝕜₂ E] :
    IsScalarTower 𝕜₁ 𝕜₂ (WeightedLpOne w E) := ⟨fun c₁ c₂ u ↦ ext fun i ↦ smul_assoc c₁ c₂ (u i)⟩

private lemma tendsto_sum_finset {α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (WeightedLpOne w E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ i : ι, CauchySeq (fun n ↦ u n i) := fun i ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * w i) (mul_pos hε (PositiveWeight.pos_apply i))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_right ((norm_apply_mul_le_norm (u n - u m) i).trans_lt
      (by simpa [dist_eq_norm] using hN n hn m hm)) (PositiveWeight.nonneg_apply i)
  choose f hf using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have hbound : ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ * w i ≤ ‖u N₀‖ + 1 := fun s ↦ by
    refine le_of_tendsto (tendsto_sum_finset s fun i _ ↦ (hf i).norm.mul_const (w i))
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have h1 := (u n).summable'.sum_le_tsum s fun i _ ↦
      mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)
    rw [← norm_eq_tsum] at h1
    have h2 : ‖u n - u N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn N₀ le_rfl
    have h3 : ‖u n‖ ≤ ‖u n - u N₀‖ + ‖u N₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (u n - u N₀) (u N₀)
    linarith
  let u_lim : WeightedLpOne w E := ⟨f, summable_of_sum_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)) hbound⟩
  refine ⟨u_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hs_le : ∀ s : Finset ι, ∑ i ∈ s, ‖(u n - u_lim) i‖ * w i ≤ ε / 2 := fun s ↦
    le_of_tendsto (tendsto_sum_finset s fun i _ ↦ ((tendsto_const_nhds.sub (hf i)).norm).mul_const
      (w i)) (eventually_atTop.mpr ⟨N, fun m hm ↦ ((u n - u m).summable'.sum_le_tsum s fun i _ ↦
        mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)).trans
        ((show ‖u n - u m‖ < ε / 2 by simpa [dist_eq_norm] using hN n hn m hm).le)⟩)
  exact ((u n - u_lim).summable'.tsum_le_of_sum_le hs_le).trans_lt (half_lt_self hε)

end BanachSpace

section Single

variable {ι : Type*} (w : ι → ℝ) {E : Type*} [NormedAddCommGroup E]

/-- Point mass `single w i x` supported at index `i : ι` with value `x : E`. -/
def single (i : ι) (x : E) : WeightedLpOne w E :=
  ⟨fun j ↦ by classical exact if j = i then x else (0 : E), by
    classical
    refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hj (Finset.mem_singleton.mpr h)
    simp [hji]⟩

theorem single_apply [DecidableEq ι] (i : ι) (x : E) (j : ι) :
    single w i x j = Pi.single (M := fun _ : ι ↦ E) i x j := by
  simp only [single, coe_mk]; by_cases h : j = i <;> simp [h]

@[simp, grind =] theorem single_apply_self (i : ι) (x : E) :
    single w i x i = x := by simp [single]

@[simp, grind =] theorem single_apply_of_ne {i j : ι} (x : E)
    (h : j ≠ i) : single w i x j = 0 := by simp [single, h]

variable [PositiveWeight w]

@[simp] theorem single_zero (i : ι) : single w i (0 : E) = 0 := by
  ext j; by_cases h : j = i <;> simp [h]

theorem single_add (i : ι) (x y : E) :
    single w i (x + y) = single w i x + single w i y := by
  ext j; by_cases h : j = i <;> simp [h]

theorem single_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (i : ι) (c : 𝕜) (x : E) : single w i (c • x) = c • single w i x := by
  ext j; by_cases h : j = i <;> simp [h]

@[simp, grind =] theorem norm_single (i : ι) (x : E) :
    ‖single w i x‖ = ‖x‖ * w i := by
  rw [norm_eq_tsum, tsum_eq_single i]
  · simp
  · intro j hj; simp [hj]

variable {w}

instance instNontrivial [Nonempty ι] [Nontrivial E] : Nontrivial (WeightedLpOne w E) := by
  obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨single w i x, 0, fun h ↦ hx (by simpa using congr_arg (fun u ↦ u i) h)⟩⟩

/-- Every `u : WeightedLpOne w E` is the unconditional sum of `single w i (u i)`. -/
theorem hasSum_single (u : WeightedLpOne w E) : HasSum (fun i : ι ↦ single w i (u i)) u := by
  classical
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hnorm := u.hasSum_norm_mul_weight
  rw [HasSum, Metric.tendsto_nhds] at hnorm
  filter_upwards [hnorm ε hε] with s hs
  rw [dist_eq_norm]
  have hval : ∀ j : ι, (∑ i ∈ s, single w i (u i) - u) j = if j ∈ s then 0 else -u j := fun j ↦ by
    simp only [coe_sub, coe_sum, Pi.sub_apply, Finset.sum_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ single_apply_of_ne w (u i) hij.symm)
        (fun h ↦ absurd hj h), single_apply_self, sub_self]
    · rw [Finset.sum_eq_zero (fun i hi ↦
        single_apply_of_ne w (u i) (fun hji : j = i ↦ hj (hji ▸ hi))), zero_sub]
  have hfin : Summable (fun j : ι ↦ if j ∈ s then ‖u j‖ * w j else 0) :=
    summable_of_ne_finset_zero (s := s) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have hsplit : ‖∑ i ∈ s, single w i (u i) - u‖ + ∑ i ∈ s, ‖u i‖ * w i = ‖u‖ := by
    have htsum : (∑' j : ι, if j ∈ s then ‖u j‖ * w j else 0) = ∑ i ∈ s, ‖u i‖ * w i := by
      rw [tsum_eq_sum (s := s) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
    rw [norm_eq_tsum, norm_eq_tsum, ← htsum,
      ← (∑ i ∈ s, single w i (u i) - u).summable'.tsum_add hfin]
    exact tsum_congr fun j ↦ by rw [hval j]; split_ifs <;> simp
  rw [Real.dist_eq] at hs
  linarith [norm_nonneg (∑ i ∈ s, single w i (u i) - u), abs_lt.mp hs]

end Single

section CoordAndBases

/-- Coordinate evaluation at `i : ι` as a continuous `𝕜`-linear map on `WeightedLpOne w E`. -/
def coordCLM {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} (w : ι → ℝ) [PositiveWeight w]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (i : ι) :
    WeightedLpOne w E →L[𝕜] E :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ u i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (w i)⁻¹ fun u ↦ by
    rw [inv_mul_eq_div]; exact norm_apply_le_div_weight u i

@[simp, grind =] theorem coordCLM_apply {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} (w : ι → ℝ)
    [PositiveWeight w] (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (i : ι) (u : WeightedLpOne w E) :
    coordCLM (𝕜 := 𝕜) w E i u = u i := by simp [coordCLM]

theorem norm_coordCLM_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} (w : ι → ℝ)
    [PositiveWeight w] (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (i : ι) :
    ‖coordCLM (𝕜 := 𝕜) w E i‖ ≤ (w i)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (PositiveWeight.nonneg_apply i)) _

/-- Canonical unconditional Schauder basis `(single w i 1)_{i : ι}` of scalar-valued
`WeightedLpOne w 𝕜`. -/
def unconditionalSchauderBasis {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} (w : ι → ℝ)
    [PositiveWeight w] : UnconditionalSchauderBasis ι 𝕜 (WeightedLpOne w 𝕜) where
  basis i := single w i 1
  coord i := coordCLM (𝕜 := 𝕜) w 𝕜 i
  ortho i j := by
    classical
    by_cases hij : i = j <;> simp [hij]
  expansion u := by
    have hfun : (fun i : ι ↦ single w i (u i)) =
        fun i : ι ↦ coordCLM (𝕜 := 𝕜) w 𝕜 i u • single w i (1 : 𝕜) :=
      funext fun i ↦ by rw [coordCLM_apply, ← single_smul, smul_eq_mul, mul_one]
    exact hfun ▸ hasSum_single u

@[simp, grind =] theorem unconditionalSchauderBasis_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} (w : ι → ℝ) [PositiveWeight w] (i : ι) :
    unconditionalSchauderBasis (𝕜 := 𝕜) w i = single w i 1 := by rfl

@[simp, grind =] theorem unconditionalSchauderBasis_coord_apply {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {ι : Type*} (w : ι → ℝ) [PositiveWeight w]
    (i : ι) (u : WeightedLpOne w 𝕜) :
    (unconditionalSchauderBasis (𝕜 := 𝕜) w).coord i u = u i := by rfl

/-- Canonical `ℕ`-indexed Schauder basis `(single w j 1)_{j : ℕ}` of scalar-valued
`WeightedLpOne w 𝕜`. -/
def schauderBasis {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → ℝ) [PositiveWeight w] :
    SchauderBasis 𝕜 (WeightedLpOne w 𝕜) where
  basis j := single w j 1
  coord j := coordCLM (𝕜 := 𝕜) w 𝕜 j
  ortho i j := by
    by_cases hij : i = j <;> simp [hij]
  expansion u :=
    ((unconditionalSchauderBasis (𝕜 := 𝕜) w).expansion u).mono_left SummationFilter.le_atTop

@[simp, grind =] theorem schauderBasis_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℕ → ℝ) [PositiveWeight w] (j : ℕ) :
    schauderBasis (𝕜 := 𝕜) w j = single w j 1 := by rfl

@[simp, grind =] theorem schauderBasis_coord_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℕ → ℝ) [PositiveWeight w] (j : ℕ) (u : WeightedLpOne w 𝕜) :
    (schauderBasis (𝕜 := 𝕜) w).coord j u = u j := by rfl

theorem norm_eq_tsum_schauderBasis_coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℕ → ℝ) [PositiveWeight w] (u : WeightedLpOne w 𝕜) :
    ‖u‖ = ∑' j : ℕ, ‖(schauderBasis (𝕜 := 𝕜) w).coord j u‖ * w j := by rfl

end CoordAndBases

section LinearAPI

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma trunc_summable (S : Set ι) (u : WeightedLpOne w E) :
    Summable (fun i : ι ↦ ‖(by classical exact if i ∈ S then u i else (0 : E))‖ * w i) := by
  classical
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)) (fun i ↦ ?_) u.summable'
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)

/-- Subset coordinate truncation projection `truncProj S` on `WeightedLpOne w E`. -/
def truncProj (S : Set ι) : WeightedLpOne w E →L[𝕜] WeightedLpOne w E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ by classical exact if i ∈ S then u i else (0 : E),
        trunc_summable S u⟩
      map_add' := fun u v ↦ ext fun i ↦ by
        classical simp only [coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u ↦ ext fun i ↦ by
        classical simp only [coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    1 fun u ↦ by
      classical
      rw [one_mul, norm_eq_tsum, norm_eq_tsum]
      refine (trunc_summable S u).tsum_le_tsum (fun i ↦ ?_) u.summable'
      change ‖if i ∈ S then u i else (0 : E)‖ * w i ≤ ‖u i‖ * w i
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)

theorem truncProj_apply (S : Set ι) [DecidablePred (· ∈ S)] (u : WeightedLpOne w E) (i : ι) :
    truncProj (𝕜 := 𝕜) S u i = if i ∈ S then u i else 0 := by
  simp only [truncProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, coe_mk]
  by_cases h : i ∈ S <;> simp [h]

@[simp, grind =] theorem truncProj_apply_of_mem {S : Set ι} {i : ι} (hi : i ∈ S)
    (u : WeightedLpOne w E) : truncProj (𝕜 := 𝕜) S u i = u i := by
  classical rw [truncProj_apply]; simp [hi]

@[simp, grind =] theorem truncProj_apply_of_notMem {S : Set ι} {i : ι} (hi : i ∉ S)
    (u : WeightedLpOne w E) : truncProj (𝕜 := 𝕜) S u i = 0 := by
  classical rw [truncProj_apply]; simp [hi]

theorem norm_truncProj_apply_le (S : Set ι) (u : WeightedLpOne w E) :
    ‖truncProj (𝕜 := 𝕜) S u‖ ≤ ‖u‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  refine (truncProj (𝕜 := 𝕜) S u).summable'.tsum_le_tsum (fun i ↦ ?_) u.summable'
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [truncProj_apply_of_notMem hi, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply i)

@[simp] theorem truncProj_idem (S : Set ι) :
    (truncProj S : WeightedLpOne w E →L[𝕜] WeightedLpOne w E).comp (truncProj S) =
      truncProj S := by ext u i; by_cases hi : i ∈ S <;> simp [hi]

@[simp] theorem truncProj_apply_truncProj (S : Set ι) (u : WeightedLpOne w E) :
    truncProj (𝕜 := 𝕜) S (truncProj (𝕜 := 𝕜) S u) = truncProj (𝕜 := 𝕜) S u :=
  congr_fun (congr_arg DFunLike.coe (truncProj_idem (𝕜 := 𝕜) (w := w) (E := E) S)) u

@[simp] theorem add_truncProj_compl (S : Set ι) (u : WeightedLpOne w E) :
    truncProj (𝕜 := 𝕜) S u + truncProj (𝕜 := 𝕜) Sᶜ u = u := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem norm_eq_norm_truncProj_add_compl (S : Set ι) (u : WeightedLpOne w E) :
    ‖u‖ = ‖truncProj (𝕜 := 𝕜) S u‖ + ‖truncProj (𝕜 := 𝕜) Sᶜ u‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, norm_eq_tsum,
    ← (truncProj (𝕜 := 𝕜) S u).summable'.tsum_add (truncProj (𝕜 := 𝕜) Sᶜ u).summable']
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- Linear isometry equivalence `WeightedLpOne w E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ E) 1` via
`u ↦ (i ↦ w i • u i)`. -/
def equivLp [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] :
    WeightedLpOne w E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ E) 1 where
  toFun u := ⟨fun i ↦ w i • u i, memℓp_gen <| by
    simpa [ENNReal.toReal_one, Real.rpow_one, norm_smul,
      abs_of_pos (PositiveWeight.pos_apply _), mul_comm] using u.summable'⟩
  invFun v := ⟨fun i ↦ (w i)⁻¹ • v i, by
    have hv : Summable (fun i : ι ↦ ‖(v : ∀ i : ι, E) i‖) := by
      simpa [ENNReal.toReal_one, Real.rpow_one] using v.2.summable one_pos
    refine hv.congr fun i ↦ ?_
    change ‖(v : ∀ i : ι, E) i‖ = ‖(w i)⁻¹ • (v : ∀ i : ι, E) i‖ * w i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (PositiveWeight.pos_apply i)),
      inv_mul_eq_div, div_mul_cancel₀ _ (PositiveWeight.ne_zero_apply i)]⟩
  map_add' u v := by ext i; exact smul_add (w i) (u i) (v i)
  map_smul' c u := by ext i; exact smul_comm (w i) c (u i)
  left_inv u := ext fun i ↦ by simp [smul_smul, inv_mul_cancel₀ (PositiveWeight.ne_zero_apply i)]
  right_inv v := by ext i; simp [smul_smul, mul_inv_cancel₀ (PositiveWeight.ne_zero_apply i)]
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, norm_eq_tsum]
    refine tsum_congr fun i ↦ ?_
    change ‖w i • u i‖ = ‖u i‖ * w i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (PositiveWeight.pos_apply i), mul_comm]

@[simp, grind =] theorem equivLp_apply [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
    (u : WeightedLpOne w E) (i : ι) : equivLp (𝕜 := 𝕜) u i = w i • u i := by rfl

@[simp, grind =] theorem equivLp_symm_apply [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
    (v : lp (fun _ : ι ↦ E) 1) (i : ι) :
    (equivLp (𝕜 := 𝕜) (w := w)).symm v i = (w i)⁻¹ • v i := by rfl

end LinearAPI

section Currying

variable {𝕜 : Type*} [NormedField 𝕜] {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
  [PositiveWeight w₁] [PositiveWeight w₂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma curry_inner_summable (u : WeightedLpOne (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) E)
    (i : ι₁) : Summable (fun j : ι₂ ↦ ‖u (i, j)‖ * w₂ j) := by
  have hprod := (summable_prod_of_nonneg fun p : ι₁ × ι₂ ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (PositiveWeight.nonneg_apply p.1) (PositiveWeight.nonneg_apply p.2))).mp
    u.summable'
  refine ((hprod.1 i).mul_right (w₁ i)⁻¹).congr fun j ↦ ?_
  dsimp only
  rw [show ‖u (i, j)‖ * (w₁ i * w₂ j) * (w₁ i)⁻¹ =
    (‖u (i, j)‖ * w₂ j) * (w₁ i * (w₁ i)⁻¹) by ring,
    mul_inv_cancel₀ (PositiveWeight.ne_zero_apply i), mul_one]

private lemma curry_outer_summable (u : WeightedLpOne (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) E) :
    Summable (fun i : ι₁ ↦ (∑' j : ι₂, ‖u (i, j)‖ * w₂ j) * w₁ i) := by
  have hprod := (summable_prod_of_nonneg fun p : ι₁ × ι₂ ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (PositiveWeight.nonneg_apply p.1) (PositiveWeight.nonneg_apply p.2))).mp
    u.summable'
  exact hprod.2.congr fun i ↦ by rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring

private lemma uncurry_summable (v : WeightedLpOne w₁ (WeightedLpOne w₂ E)) :
    Summable (fun p : ι₁ × ι₂ ↦ ‖v p.1 p.2‖ * (w₁ p.1 * w₂ p.2)) := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (PositiveWeight.nonneg_apply p.1) (PositiveWeight.nonneg_apply p.2))).mpr
    ⟨fun i ↦ ((v i).summable'.mul_right (w₁ i)).congr fun _ ↦ by dsimp only; ring, ?_⟩
  exact v.summable'.congr fun i ↦ by
    rw [norm_eq_tsum, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring

/-- Fubini currying linear isometry equivalence
`WeightedLpOne (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) E ≃ₗᵢ[𝕜] WeightedLpOne w₁ (WeightedLpOne w₂ E)`.
-/
def curryLinearIsometryEquiv :
    WeightedLpOne (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) E ≃ₗᵢ[𝕜]
      WeightedLpOne w₁ (WeightedLpOne w₂ E) where
  toFun u := ⟨fun i ↦ ⟨fun j ↦ u (i, j), curry_inner_summable u i⟩, curry_outer_summable u⟩
  invFun v := ⟨fun p ↦ v p.1 p.2, uncurry_summable v⟩
  map_add' _ _ := ext fun _ ↦ ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ ext fun _ ↦ rfl
  left_inv _ := ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := ext fun _ ↦ ext fun _ ↦ rfl
  norm_map' u := by
    rw [norm_eq_tsum, norm_eq_tsum]
    have hprod := (summable_prod_of_nonneg fun p : ι₁ × ι₂ ↦ mul_nonneg (norm_nonneg _)
      (mul_nonneg (PositiveWeight.nonneg_apply p.1) (PositiveWeight.nonneg_apply p.2))).mp
      u.summable'
    rw [u.summable'.tsum_prod' hprod.1]
    refine tsum_congr fun i ↦ ?_
    change (∑' j : ι₂, ‖u (i, j)‖ * w₂ j) * w₁ i = ∑' j : ι₂, ‖u (i, j)‖ * (w₁ i * w₂ j)
    rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring

@[simp, grind =] theorem curryLinearIsometryEquiv_apply
    (u : WeightedLpOne (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) E) (i : ι₁) (j : ι₂) :
    curryLinearIsometryEquiv (𝕜 := 𝕜) u i j = u (i, j) := by rfl

@[simp, grind =] theorem curryLinearIsometryEquiv_symm_apply
    (v : WeightedLpOne w₁ (WeightedLpOne w₂ E)) (p : ι₁ × ι₂) :
    (curryLinearIsometryEquiv (𝕜 := 𝕜)).symm v p = v p.1 p.2 := by rfl

end Currying

/-! ### 2B. Truncation Partition Norms and Infinite Matrix Operators on `WeightedLpOne` -/

section MatrixOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

theorem norm_truncProj_le {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set ι) :
    ‖(truncProj S : WeightedLpOne w E →L[𝕜] WeightedLpOne w E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Partition operator-norm identity `‖B‖ = max ‖B.comp (truncProj S)‖ ‖B.comp (truncProj Sᶜ)‖`. -/
theorem opNorm_eq_max_comp_truncProj {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S : Set ι) (B : WeightedLpOne w E →L[𝕜] Y) :
    ‖B‖ = max ‖B.comp (truncProj (𝕜 := 𝕜) S)‖ ‖B.comp (truncProj (𝕜 := 𝕜) Sᶜ)‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound B ((norm_nonneg _).trans (le_max_left _ _)) fun u ↦
      ?_
    have hu : B u = (B.comp (truncProj (𝕜 := 𝕜) S)) (truncProj (𝕜 := 𝕜) S u) +
        (B.comp (truncProj (𝕜 := 𝕜) Sᶜ)) (truncProj (𝕜 := 𝕜) Sᶜ u) := by simp [← map_add]
    rw [hu, norm_eq_norm_truncProj_add_compl (𝕜 := 𝕜) S u, mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
  · exact max_le
      ((ContinuousLinearMap.opNorm_comp_le B _).trans
        (mul_le_of_le_one_right (norm_nonneg B) (norm_truncProj_le S)))
      ((ContinuousLinearMap.opNorm_comp_le B _).trans
        (mul_le_of_le_one_right (norm_nonneg B) (norm_truncProj_le Sᶜ)))

/-- Composing `B` with `truncProj S` has the same operator norm as restricting `B` to the range
submodule of `truncProj S`. -/
theorem opNorm_comp_truncProj_eq_range {ι : Type*} {w : ι → ℝ} [PositiveWeight w]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S : Set ι) (B : WeightedLpOne w E →L[𝕜] Y) :
    ‖B.comp (truncProj (𝕜 := 𝕜) S)‖ =
      ‖B.comp (LinearMap.range
        ((truncProj (𝕜 := 𝕜) (w := w) (E := E) S).toLinearMap)).subtypeL‖ := by
  set P := (truncProj (𝕜 := 𝕜) S : WeightedLpOne w E →L[𝕜] WeightedLpOne w E)
  set R := LinearMap.range P.toLinearMap
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    exact (ContinuousLinearMap.le_opNorm (B.comp R.subtypeL) ⟨P u, ⟨u, rfl⟩⟩).trans
      (mul_le_mul_of_nonneg_left (norm_truncProj_apply_le (𝕜 := 𝕜) S u) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    obtain ⟨u, hu⟩ := y.2
    have hPy : P y.1 = y.1 := by rw [← hu]; exact truncProj_apply_truncProj (𝕜 := 𝕜) S u
    have hBy : (B.comp R.subtypeL) y = (B.comp P) y.1 := by change B y.1 = B (P y.1); rw [hPy]
    rw [hBy]; exact ContinuousLinearMap.le_opNorm (B.comp P) y.1

section InfiniteMatrix

variable {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} [PositiveWeight w₁] [PositiveWeight w₂]
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

omit [PositiveWeight w₁] in
private lemma matrix_row_norm_summable (B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)) {C : ℝ}
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖B k l‖ * w₂ k))
    (hcol : ∀ l : ι₁, (∑' k : ι₂, ‖B k l‖ * w₂ k) ≤ C * w₁ l)
    (u : WeightedLpOne w₁ E₁) (k : ι₂) : Summable (fun l : ι₁ ↦ ‖B k l (u l)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (u.summable'.mul_left (C / w₂ k))
  have hBkl := ((hsum l).le_tsum k fun k' _ ↦
    mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w₂) k')).trans (hcol l)
  rw [div_mul_eq_mul_div, le_div_iff₀ (PositiveWeight.pos_apply (w := w₂) k)]
  calc ‖B k l (u l)‖ * w₂ k ≤ (‖B k l‖ * w₂ k) * ‖u l‖ := by
        simpa [mul_right_comm] using mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
          (PositiveWeight.nonneg_apply (w := w₂) k)
    _ ≤ (C * w₁ l) * ‖u l‖ := mul_le_mul_of_nonneg_right hBkl (norm_nonneg _)
    _ = C * (‖u l‖ * w₁ l) := by ring

private lemma matrix_finset_sum_le (B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)) {C : ℝ}
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖B k l‖ * w₂ k))
    (hcol : ∀ l : ι₁, (∑' k : ι₂, ‖B k l‖ * w₂ k) ≤ C * w₁ l)
    (u : WeightedLpOne w₁ E₁) (s : Finset ι₂) :
    ∑ k ∈ s, ‖∑' l : ι₁, B k l (u l)‖ * w₂ k ≤ C * ‖u‖ := by
  have hrow : ∀ k : ι₂, Summable (fun l : ι₁ ↦ (‖B k l‖ * w₂ k) * ‖u l‖) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
      (PositiveWeight.nonneg_apply (w := w₂) k)) (norm_nonneg _))
      (fun l ↦ (mul_le_mul_of_nonneg_right (((hsum l).le_tsum k fun k' _ ↦
        mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w₂) k')).trans (hcol l))
        (norm_nonneg _)).trans_eq (by ring)) (u.summable'.mul_left C)
  have hterm : ∀ k ∈ s, ‖∑' l : ι₁, B k l (u l)‖ * w₂ k ≤
      ∑' l : ι₁, (‖B k l‖ * w₂ k) * ‖u l‖ := fun k _ ↦ by
    have h1 := mul_le_mul_of_nonneg_right
      (norm_tsum_le_tsum_norm (matrix_row_norm_summable (w₁ := w₁) (w₂ := w₂) B hsum hcol u k))
      (PositiveWeight.nonneg_apply (w := w₂) k)
    rw [← tsum_mul_right] at h1
    exact h1.trans (((matrix_row_norm_summable (w₁ := w₁) (w₂ := w₂) B hsum hcol u k).mul_right
      (w₂ k)).tsum_le_tsum (fun l ↦ by
        simpa [mul_right_comm] using mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
          (PositiveWeight.nonneg_apply (w := w₂) k)) (hrow k))
  calc ∑ k ∈ s, ‖∑' l : ι₁, B k l (u l)‖ * w₂ k
      ≤ ∑ k ∈ s, ∑' l : ι₁, (‖B k l‖ * w₂ k) * ‖u l‖ := Finset.sum_le_sum hterm
    _ = ∑' l : ι₁, ∑ k ∈ s, (‖B k l‖ * w₂ k) * ‖u l‖ :=
        (Summable.tsum_finsetSum fun k _ ↦ hrow k).symm
    _ ≤ ∑' l : ι₁, C * (‖u l‖ * w₁ l) := by
        refine (summable_sum fun k _ ↦ hrow k).tsum_le_tsum (fun l ↦ ?_) (u.summable'.mul_left C)
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (((hsum l).sum_le_tsum s fun k _ ↦
          mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w₂) k)).trans (hcol l))
          (norm_nonneg _)).trans_eq (by ring)
    _ = C * ‖u‖ := by rw [tsum_mul_left, norm_eq_tsum]

/-- Continuous linear operator `matrixCLM` induced by an operator-valued infinite matrix
`B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)` with weighted $\ell^1$ column bound `C`. -/
def matrixCLM [CompleteSpace E₂] (B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)) (C : ℝ)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖B k l‖ * w₂ k))
    (hcol : ∀ l : ι₁, (∑' k : ι₂, ‖B k l‖ * w₂ k) ≤ C * w₁ l) :
    WeightedLpOne w₁ E₁ →L[𝕜] WeightedLpOne w₂ E₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ ∑' l : ι₁, B k l (u l), summable_of_sum_le
        (fun k ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w₂) k))
        (matrix_finset_sum_le B hsum hcol u)⟩
      map_add' := fun u v ↦ ext fun k ↦ by
        simp only [coe_add, Pi.add_apply, map_add]
        exact (matrix_row_norm_summable (w₁ := w₁) (w₂ := w₂) B hsum hcol u k).of_norm.tsum_add
          (matrix_row_norm_summable (w₁ := w₁) (w₂ := w₂) B hsum hcol v k).of_norm
      map_smul' := fun c u ↦ ext fun k ↦ by
        simp only [coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]
        exact
          (matrix_row_norm_summable (w₁ := w₁) (w₂ := w₂) B hsum hcol u k).of_norm.tsum_const_smul
            c }
    C fun u ↦ (summable_of_sum_le (fun k ↦ mul_nonneg (norm_nonneg _)
      (PositiveWeight.nonneg_apply (w := w₂) k)) (matrix_finset_sum_le B hsum hcol u)
      ).tsum_le_of_sum_le (matrix_finset_sum_le B hsum hcol u)

@[simp, grind =] theorem matrixCLM_apply [CompleteSpace E₂] (B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)) (C : ℝ)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖B k l‖ * w₂ k))
    (hcol : ∀ l : ι₁, (∑' k : ι₂, ‖B k l‖ * w₂ k) ≤ C * w₁ l)
    (u : WeightedLpOne w₁ E₁) (k : ι₂) :
    matrixCLM B C hsum hcol u k = ∑' l : ι₁, B k l (u l) := by simp [matrixCLM]

theorem norm_matrixCLM_le [CompleteSpace E₂] (B : ι₂ → ι₁ → (E₁ →L[𝕜] E₂)) {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖B k l‖ * w₂ k))
    (hcol : ∀ l : ι₁, (∑' k : ι₂, ‖B k l‖ * w₂ k) ≤ C * w₁ l) :
    ‖matrixCLM B C hsum hcol‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end InfiniteMatrix

section MulMatrix

variable {ι₁ ι₂ : Type*} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} [PositiveWeight w₁] [PositiveWeight w₂]
  {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

private def leftMulEntryCLM (a : A) : A →L[𝕜] A :=
  LinearMap.mkContinuous (LinearMap.mulLeft 𝕜 a) ‖a‖ fun x ↦ norm_mul_le a x

private lemma norm_leftMulEntryCLM_le (a : A) : ‖leftMulEntryCLM (𝕜 := 𝕜) a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

private lemma mulMatrix_col_summable (b : ι₂ → ι₁ → A)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖b k l‖ * w₂ k)) (l : ι₁) :
    Summable (fun k : ι₂ ↦ ‖leftMulEntryCLM (𝕜 := 𝕜) (b k l)‖ * w₂ k) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (PositiveWeight.nonneg_apply (w := w₂) k))
    (fun k ↦ mul_le_mul_of_nonneg_right (norm_leftMulEntryCLM_le (b k l))
      (PositiveWeight.nonneg_apply (w := w₂) k)) (hsum l)

private lemma mulMatrix_col_le (b : ι₂ → ι₁ → A)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖b k l‖ * w₂ k))
    (hbdd : BddAbove (Set.range fun l : ι₁ ↦ (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l)) (l : ι₁) :
    (∑' k : ι₂, ‖leftMulEntryCLM (𝕜 := 𝕜) (b k l)‖ * w₂ k) ≤
      max (0 : ℝ) (⨆ j : ι₁, (∑' k : ι₂, ‖b k j‖ * w₂ k) / w₁ j) * w₁ l :=
  ((mulMatrix_col_summable (𝕜 := 𝕜) b hsum l).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (norm_leftMulEntryCLM_le (b k l))
      (PositiveWeight.nonneg_apply (w := w₂) k)) (hsum l)).trans
    ((div_le_iff₀ (PositiveWeight.pos_apply (w := w₁) l)).mp
      ((le_ciSup hbdd l).trans (le_max_right _ _)))

/-- Continuous linear operator `mulMatrixCLM` given by infinite matrix multiplication
`(mulMatrixCLM b hsum hbdd u) k = ∑' l, b k l * u l` over a Banach `𝕜`-algebra `A`. -/
def mulMatrixCLM [CompleteSpace A] (b : ι₂ → ι₁ → A)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖b k l‖ * w₂ k))
    (hbdd : BddAbove (Set.range fun l : ι₁ ↦ (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l)) :
    WeightedLpOne w₁ A →L[𝕜] WeightedLpOne w₂ A :=
  matrixCLM (fun k l ↦ leftMulEntryCLM (𝕜 := 𝕜) (b k l))
    (max (0 : ℝ) (⨆ j : ι₁, (∑' k : ι₂, ‖b k j‖ * w₂ k) / w₁ j))
    (mulMatrix_col_summable (𝕜 := 𝕜) b hsum) (mulMatrix_col_le (𝕜 := 𝕜) b hsum hbdd)

@[simp, grind =] theorem mulMatrixCLM_apply [CompleteSpace A] (b : ι₂ → ι₁ → A)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖b k l‖ * w₂ k))
    (hbdd : BddAbove (Set.range fun l : ι₁ ↦ (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l))
    (u : WeightedLpOne w₁ A) (k : ι₂) :
    mulMatrixCLM (𝕜 := 𝕜) b hsum hbdd u k = ∑' l : ι₁, b k l * u l := by
  rw [mulMatrixCLM, matrixCLM_apply]
  exact tsum_congr fun _ ↦ rfl

/-- Exact weighted $\ell^1$ column-norm formula for `mulMatrixCLM`:
`‖mulMatrixCLM b hsum hbdd‖ = ⨆ l : ι₁, (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l`. -/
theorem norm_mulMatrixCLM_eq [CompleteSpace A] [NormOneClass A] [Nonempty ι₁] (b : ι₂ → ι₁ → A)
    (hsum : ∀ l : ι₁, Summable (fun k : ι₂ ↦ ‖b k l‖ * w₂ k))
    (hbdd : BddAbove (Set.range fun l : ι₁ ↦ (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l)) :
    ‖mulMatrixCLM (𝕜 := 𝕜) b hsum hbdd‖ =
      ⨆ l : ι₁, (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l := by
  set M := mulMatrixCLM (𝕜 := 𝕜) b hsum hbdd
  have hsup_nonneg : 0 ≤ ⨆ l : ι₁, (∑' k : ι₂, ‖b k l‖ * w₂ k) / w₁ l := by
    obtain ⟨l₀⟩ := ‹Nonempty ι₁›
    exact (div_nonneg (tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _)
      (PositiveWeight.nonneg_apply (w := w₂) k))
      (PositiveWeight.nonneg_apply (w := w₁) l₀)).trans (le_ciSup hbdd l₀)
  apply le_antisymm
  · have hle := norm_matrixCLM_le (fun k l ↦ leftMulEntryCLM (𝕜 := 𝕜) (b k l)) (le_max_left 0 _)
      (mulMatrix_col_summable (𝕜 := 𝕜) b hsum) (mulMatrix_col_le (𝕜 := 𝕜) b hsum hbdd)
    simpa [M, mulMatrixCLM, max_eq_right hsup_nonneg] using hle
  · refine ciSup_le fun l ↦ ?_
    let e := single w₁ l (1 : A)
    have hMe : ∀ k : ι₂, M e k = b k l := fun k ↦ by
      rw [mulMatrixCLM_apply, tsum_eq_single l]
      · simp [e]
      · intro j hj; simp [e, hj]
    have hMe_norm : ‖M e‖ = ∑' k : ι₂, ‖b k l‖ * w₂ k := by
      rw [norm_eq_tsum]; exact tsum_congr fun k ↦ by rw [hMe k]
    have he_norm : ‖e‖ = w₁ l := by simp [e]
    rw [div_le_iff₀ (PositiveWeight.pos_apply (w := w₁) l), ← he_norm, ← hMe_norm]
    exact ContinuousLinearMap.le_opNorm M e

end MulMatrix

end MatrixOperators

end WeightedLpOne

end BanachAlgebra

/-! ### 2A. Weighted Schauder-Basis Operator-Norm Identities -/

namespace SchauderBasis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If a `SchauderBasis` `b` of `X` satisfies a weighted $\ell^1$ norm identity
`∀ x, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j`, then `‖b j‖ = w j` for every `j : ℕ`. -/
theorem norm_basis_eq_weight (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j) (j : ℕ) :
    ‖b j‖ = w j := by
  rw [hnorm (b j), tsum_eq_single j]
  · simp [b.ortho]
  · intro i hij; simp [b.ortho, hij]

/-- Under a weighted $\ell^1$ norm identity `∀ x, ‖x‖ = ∑' j, ‖b.coord j x‖ * w j`, the weighted
coordinate norms `j ↦ ‖b.coord j x‖ * w j` are summable for every `x : X`. -/
theorem summable_norm_coord_mul_weight (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j) (x : X) :
    Summable (fun j : ℕ ↦ ‖b.coord j x‖ * w j) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_contra hns
    exact norm_ne_zero_iff.mpr hx ((hnorm x).trans (tsum_eq_zero_of_not_summable hns))

/-- Under a weighted $\ell^1$ norm identity `∀ x, ‖x‖ = ∑' j, ‖b.coord j x‖ * w j`, the basis
series `∑' j, b.coord j x • b j` converges unconditionally to `x` for every `x : X`. -/
theorem hasSum_coord_smul (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j) (x : X) :
    HasSum (fun j : ℕ ↦ b.coord j x • b j) x := by
  have hsum_norm : Summable (fun j : ℕ ↦ ‖b.coord j x • b j‖) :=
    (b.summable_norm_coord_mul_weight hnorm x).congr fun j ↦ by
      rw [norm_smul, b.norm_basis_eq_weight hnorm j]
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr
    (by simpa only [SchauderBasis.proj_apply] using b.tendsto_proj x)

/-- For any bounded linear operator `B : X →L[𝕜] Y` on a space with weighted $\ell^1$ Schauder
basis `(b, w)` (`w > 0`), the weighted basis quotients `j ↦ ‖B (b j)‖ / w j` are bounded above
by `‖B‖`. -/
theorem bddAbove_range_norm_apply_basis_div (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y) :
    BddAbove (Set.range fun j : ℕ ↦ ‖B (b j)‖ / w j) := by
  refine ⟨‖B‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [div_le_iff₀ (hw_pos j), ← b.norm_basis_eq_weight hnorm j]
  exact ContinuousLinearMap.le_opNorm B (b j)

/-- Exact weighted $\ell^1$ Schauder-basis operator-norm formula:
`‖B‖ = ⨆ j : ℕ, ‖B (b j)‖ / w j`. -/
theorem opNorm_eq_ciSup_of_tsum_norm (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y) :
    ‖B‖ = ⨆ j : ℕ, ‖B (b j)‖ / w j := by
  have hbdd := b.bddAbove_range_norm_apply_basis_div hw_pos hnorm B
  set M := ⨆ j : ℕ, ‖B (b j)‖ / w j
  have hM_nonneg : 0 ≤ M :=
    (div_nonneg (norm_nonneg _) (hw_pos 0).le).trans (le_ciSup hbdd 0)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound B hM_nonneg fun x ↦ ?_
    have hfun : (⇑B ∘ fun j : ℕ ↦ b.coord j x • b j) = fun j : ℕ ↦ b.coord j x • B (b j) :=
      funext fun j ↦ map_smul B (b.coord j x) (b j)
    have hBx : HasSum (fun j : ℕ ↦ b.coord j x • B (b j)) (B x) :=
      hfun ▸ (b.hasSum_coord_smul hnorm x).map B B.continuous
    have hMx : HasSum (fun j : ℕ ↦ M * (‖b.coord j x‖ * w j)) (M * ‖x‖) := by
      rw [hnorm x]
      exact (b.summable_norm_coord_mul_weight hnorm x).hasSum.mul_left M
    refine hBx.norm_le_of_bounded hMx fun j ↦ ?_
    have hj : ‖B (b j)‖ ≤ M * w j := (div_le_iff₀ (hw_pos j)).mp (le_ciSup hbdd j)
    calc ‖b.coord j x • B (b j)‖ = ‖b.coord j x‖ * ‖B (b j)‖ := norm_smul _ _
      _ ≤ ‖b.coord j x‖ * (M * w j) := mul_le_mul_of_nonneg_left hj (norm_nonneg _)
      _ = M * (‖b.coord j x‖ * w j) := by ring
  · refine ciSup_le fun j ↦ ?_
    rw [div_le_iff₀ (hw_pos j), ← b.norm_basis_eq_weight hnorm j]
    exact ContinuousLinearMap.le_opNorm B (b j)

/-- Closed linear subspace `(Submodule.span 𝕜 (b '' I)).topologicalClosure` generated by the
basis vectors indexed by `I : Set ℕ`. -/
abbrev subspaceOf (b : SchauderBasis 𝕜 X) (I : Set ℕ) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (b '' I)).topologicalClosure

theorem basis_mem_subspaceOf (b : SchauderBasis 𝕜 X) {I : Set ℕ} {j : ℕ} (hj : j ∈ I) :
    b j ∈ b.subspaceOf I :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Every coordinate functional `b.coord k` with `k ∉ I` vanishes on `b.subspaceOf I`. -/
theorem coord_eq_zero_of_mem_subspaceOf (b : SchauderBasis 𝕜 X) {I : Set ℕ} {x : X}
    (hx : x ∈ b.subspaceOf I) {k : ℕ} (hk : k ∉ I) :
    b.coord k x = 0 := by
  have hspan : (Submodule.span 𝕜 (b '' I) : Set X) ⊆ (b.coord k) ⁻¹' {0} := by
    change Submodule.span 𝕜 (b '' I) ≤ LinearMap.ker (b.coord k).toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    simp [LinearMap.mem_ker, b.ortho, hkj]
  have hclosed : IsClosed ((b.coord k) ⁻¹' ({0} : Set 𝕜)) :=
    isClosed_singleton.preimage (b.coord k).continuous
  have hx_cl : x ∈ closure (Submodule.span 𝕜 (b '' I) : Set X) := by
    rwa [← Submodule.topologicalClosure_coe]
  exact Set.mem_singleton_iff.mp (closure_minimal hspan hclosed hx_cl)

/-- Boundedness above of the restricted basis quotients `j : I ↦ ‖B (b j.1)‖ / w j.1`. -/
theorem bddAbove_range_subtype_norm_apply_basis_div (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y) (I : Set ℕ) :
    BddAbove (Set.range fun j : I ↦ ‖B (b j.1)‖ / w j.1) := by
  refine ⟨‖B.comp (b.subspaceOf I).subtypeL‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  let u : b.subspaceOf I := ⟨b j.1, b.basis_mem_subspaceOf j.2⟩
  have hu_norm : ‖u‖ = w j.1 := b.norm_basis_eq_weight hnorm j.1
  rw [div_le_iff₀ (hw_pos j.1), ← hu_norm]
  exact ContinuousLinearMap.le_opNorm (B.comp (b.subspaceOf I).subtypeL) u

/-- Operator norm of `B` restricted to `b.subspaceOf I` for any nonempty `I : Set ℕ`:
`‖B.comp (b.subspaceOf I).subtypeL‖ = ⨆ j : I, ‖B (b j.1)‖ / w j.1`. -/
theorem opNorm_comp_subspaceOf_eq_ciSup (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y)
    {I : Set ℕ} (hI : I.Nonempty) :
    ‖B.comp (b.subspaceOf I).subtypeL‖ = ⨆ j : I, ‖B (b j.1)‖ / w j.1 := by
  have : Nonempty I := hI.to_subtype
  have hbdd := b.bddAbove_range_subtype_norm_apply_basis_div hw_pos hnorm B I
  set M := ⨆ j : I, ‖B (b j.1)‖ / w j.1
  obtain ⟨j₀, hj₀⟩ := hI
  have hM_nonneg : 0 ≤ M :=
    (div_nonneg (norm_nonneg _) (hw_pos j₀).le).trans (le_ciSup hbdd ⟨j₀, hj₀⟩)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x ↦ ?_
    have hfun : (⇑B ∘ fun j : ℕ ↦ b.coord j x.1 • b j) = fun j : ℕ ↦ b.coord j x.1 • B (b j) :=
      funext fun j ↦ map_smul B (b.coord j x.1) (b j)
    have hBx : HasSum (fun j : ℕ ↦ b.coord j x.1 • B (b j)) (B x.1) :=
      hfun ▸ (b.hasSum_coord_smul hnorm x.1).map B B.continuous
    have hMx : HasSum (fun j : ℕ ↦ M * (‖b.coord j x.1‖ * w j)) (M * ‖x‖) := by
      change HasSum (fun j : ℕ ↦ M * (‖b.coord j x.1‖ * w j)) (M * ‖x.1‖)
      rw [hnorm x.1]
      exact (b.summable_norm_coord_mul_weight hnorm x.1).hasSum.mul_left M
    refine hBx.norm_le_of_bounded hMx fun j ↦ ?_
    by_cases hj : j ∈ I
    · have hBj : ‖B (b j)‖ ≤ M * w j := (div_le_iff₀ (hw_pos j)).mp (le_ciSup hbdd ⟨j, hj⟩)
      calc ‖b.coord j x.1 • B (b j)‖ = ‖b.coord j x.1‖ * ‖B (b j)‖ := norm_smul _ _
        _ ≤ ‖b.coord j x.1‖ * (M * w j) := mul_le_mul_of_nonneg_left hBj (norm_nonneg _)
        _ = M * (‖b.coord j x.1‖ * w j) := by ring
    · rw [b.coord_eq_zero_of_mem_subspaceOf x.2 hj]; simp
  · refine ciSup_le fun j ↦ ?_
    let u : b.subspaceOf I := ⟨b j.1, b.basis_mem_subspaceOf j.2⟩
    have hu_norm : ‖u‖ = w j.1 := b.norm_basis_eq_weight hnorm j.1
    rw [div_le_iff₀ (hw_pos j.1), ← hu_norm]
    exact ContinuousLinearMap.le_opNorm (B.comp (b.subspaceOf I).subtypeL) u

/-- Subspace-cover operator-norm identity: for any subsets `I, J : Set ℕ` with `I ∪ J = Set.univ`,
`‖B‖ = max ‖B.comp (b.subspaceOf I).subtypeL‖ ‖B.comp (b.subspaceOf J).subtypeL‖`. -/
theorem opNorm_eq_max_comp_subspaceOf_of_union_eq_univ (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y)
    {I J : Set ℕ} (hcov : I ∪ J = Set.univ) :
    ‖B‖ = max ‖B.comp (b.subspaceOf I).subtypeL‖ ‖B.comp (b.subspaceOf J).subtypeL‖ := by
  apply le_antisymm
  · rw [b.opNorm_eq_ciSup_of_tsum_norm hw_pos hnorm B]
    refine ciSup_le fun j ↦ ?_
    have hj : j ∈ I ∪ J := hcov.symm ▸ Set.mem_univ j
    rcases hj with hjI | hjJ
    · let u : b.subspaceOf I := ⟨b j, b.basis_mem_subspaceOf hjI⟩
      have hle : ‖B (b j)‖ / w j ≤ ‖B.comp (b.subspaceOf I).subtypeL‖ := by
        rw [div_le_iff₀ (hw_pos j), ← b.norm_basis_eq_weight hnorm j]
        exact ContinuousLinearMap.le_opNorm (B.comp (b.subspaceOf I).subtypeL) u
      exact hle.trans (le_max_left _ _)
    · let u : b.subspaceOf J := ⟨b j, b.basis_mem_subspaceOf hjJ⟩
      have hle : ‖B (b j)‖ / w j ≤ ‖B.comp (b.subspaceOf J).subtypeL‖ := by
        rw [div_le_iff₀ (hw_pos j), ← b.norm_basis_eq_weight hnorm j]
        exact ContinuousLinearMap.le_opNorm (B.comp (b.subspaceOf J).subtypeL) u
      exact hle.trans (le_max_right _ _)
  · exact max_le
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦
        ContinuousLinearMap.le_opNorm B x.1)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦
        ContinuousLinearMap.le_opNorm B x.1)

/-- Complementary-partition operator-norm identity: for every subset `I : Set ℕ`,
`‖B‖ = max ‖B.comp (b.subspaceOf I).subtypeL‖ ‖B.comp (b.subspaceOf Iᶜ).subtypeL‖`. -/
theorem opNorm_eq_max_comp_subspaceOf_compl (b : SchauderBasis 𝕜 X) {w : ℕ → ℝ}
    (hw_pos : ∀ j : ℕ, 0 < w j) (hnorm : ∀ x : X, ‖x‖ = ∑' j : ℕ, ‖b.coord j x‖ * w j)
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (B : X →L[𝕜] Y) (I : Set ℕ) :
    ‖B‖ = max ‖B.comp (b.subspaceOf I).subtypeL‖ ‖B.comp (b.subspaceOf Iᶜ).subtypeL‖ :=
  b.opNorm_eq_max_comp_subspaceOf_of_union_eq_univ hw_pos hnorm B (Set.union_compl_self I)

end SchauderBasis

end
