module

public import PaperLib.Analysis.UniformRoeAlgebra.Basic

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Complex

/-!
# Closed Kernel-Propagation Subspaces and Lorentz--Willett Off-Diagonal Averaging

For arbitrary sets `X, Y` and any real-valued kernel cost `δ : X → Y → ℝ`, the bounded operators
`a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)` of finite `δ`-propagation form a `ℂ`-linear subspace
`ContinuousLinearMap.kernelPropagationSubmodule δ`, whose operator-norm closure
`ContinuousLinearMap.closedKernelPropagationSubmodule δ` is stable under left `ℓ^∞(X, ℂ)`-diagonal
and right `ℓ^∞(Y, ℂ)`-diagonal multiplication and contains all compact operators
`compactOperator (RingHom.id ℂ) ℓ^2(Y, ℂ) ℓ^2(X, ℂ)`.

When `X = Y`, we prove the **Lorentz--Willett off-diagonal averaging theorem** (Lorentz--Willett
2020): if an off-diagonal operator `b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)` (`∀ x, b₁_{x,x} = 0`) satisfies
`[M_d, b₁] ∈ closedKernelPropagationSubmodule δ` for every `d ∈ ℓ^∞(X, ℂ)`, then
`b₁ ∈ closedKernelPropagationSubmodule δ`. The proof combines:
1. a Baire-category uniform propagation bound on the compact Hausdorff product ball
   `X → Metric.closedBall (0 : ℂ) 1` using weak-operator compactness of closed operator balls; and
2. Fréchet--Riesz operator averaging against a left-invariant complex mean on the discrete abelian
   unitary group `unitary (ℓ^∞(X, ℂ))`.

## Main declarations

- `ContinuousLinearMap.kernelPropagationSubmodule`,
  `ContinuousLinearMap.closedKernelPropagationSubmodule`,
  `ContinuousLinearMap.isClosed_closedKernelPropagationSubmodule`,
  `ContinuousLinearMap.diagonalCLM_comp_mem_closedKernelPropagationSubmodule`,
  `ContinuousLinearMap.comp_diagonalCLM_mem_closedKernelPropagationSubmodule`,
  `ContinuousLinearMap.compactOperator_le_closedKernelPropagationSubmodule`,
  `Metric.coe_closedKernelPropagationSubmodule_dist_eq_uniformRoeAlgebra`: finite and closed
  kernel-propagation submodules, diagonal bimodule stability, compact containment, and equality
  with `Metric.uniformRoeAlgebra` for `δ = dist`.
- `lp.exists_nat_hasKernelPropagationLE_commutator_norm_sub_lt`: Baire-category uniform propagation
  approximation across the closed unit ball of `ℓ^∞(X, ℂ)`.
- `lp.mem_closedKernelPropagationSubmodule_of_offDiag_commutator`,
  `lp.mem_closedKernelPropagationSubmodule_of_offDiag_toEll2Diagonal_commutator`,
  `Metric.mem_uniformRoeAlgebra_of_offDiag_commutator`,
  `Metric.mem_uniformRoeAlgebra_of_offDiag_toEll2Diagonal_commutator`: Lorentz--Willett
  off-diagonal commutator theorems for `closedKernelPropagationSubmodule δ` and `C_u^*(X)`.
- `lp.one_notMem_closedKernelPropagationSubmodule_int_norm_add`,
  `Metric.offDiagPart_intReflectCLM_notMem_uniformRoeAlgebra`: sharpness witnesses showing neither
  off-diagonality nor the commutator hypothesis can be omitted.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal lp

/-! ### Section 1: Finite and Closed Kernel-Propagation Submodules -/

namespace ContinuousLinearMap

section KernelPropagationSubmodule

variable {X Y : Type*}

/-- Complex linear subspace of bounded operators `ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)` having finite kernel
propagation with respect to `δ : X → Y → ℝ`. -/
def kernelPropagationSubmodule (δ : X → Y → ℝ) :
    Submodule ℂ (ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) where
  carrier := {a | HasFiniteKernelPropagation δ a}
  zero_mem' := HasFiniteKernelPropagation.zero δ
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

theorem coe_kernelPropagationSubmodule (δ : X → Y → ℝ) :
    (kernelPropagationSubmodule δ : Set (ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ))) =
      {a | HasFiniteKernelPropagation δ a} := (rfl)

@[simp, grind =]
theorem mem_kernelPropagationSubmodule {δ : X → Y → ℝ} {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} :
    a ∈ kernelPropagationSubmodule δ ↔ HasFiniteKernelPropagation δ a := Iff.rfl

/-- Any operator of `δ`-propagation at most `r` (for arbitrary `r : ℝ`) belongs to
`kernelPropagationSubmodule δ`. -/
theorem HasKernelPropagationLE.mem_kernelPropagationSubmodule {δ : X → Y → ℝ} {r : ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : HasKernelPropagationLE δ r a) :
    a ∈ kernelPropagationSubmodule δ :=
  hasFiniteKernelPropagation_iff.mpr ⟨max r 0, le_max_right r 0, ha.mono (le_max_left r 0)⟩

/-- Left `ℓ^∞(X, ℂ)`-diagonal stability of `kernelPropagationSubmodule δ`. -/
theorem diagonalCLM_comp_mem_kernelPropagationSubmodule {δ : X → Y → ℝ} (d : ℓ^∞(X, ℂ))
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ kernelPropagationSubmodule δ) :
    (lp.diagonalCLM (p := 2) d).comp a ∈ kernelPropagationSubmodule δ :=
  ha.diagonalCLM_comp d

/-- Right `ℓ^∞(Y, ℂ)`-diagonal stability of `kernelPropagationSubmodule δ`. -/
theorem comp_diagonalCLM_mem_kernelPropagationSubmodule {δ : X → Y → ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ kernelPropagationSubmodule δ) (d : ℓ^∞(Y, ℂ)) :
    a.comp (lp.diagonalCLM (p := 2) d) ∈ kernelPropagationSubmodule δ :=
  ha.comp_diagonalCLM d

/-- Operator-norm closure of `ContinuousLinearMap.kernelPropagationSubmodule δ` inside
`ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)`. -/
noncomputable def closedKernelPropagationSubmodule (δ : X → Y → ℝ) :
    Submodule ℂ (ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  (kernelPropagationSubmodule δ).topologicalClosure

theorem closedKernelPropagationSubmodule_def (δ : X → Y → ℝ) :
    closedKernelPropagationSubmodule δ = (kernelPropagationSubmodule δ).topologicalClosure := (rfl)

theorem coe_closedKernelPropagationSubmodule (δ : X → Y → ℝ) :
    (closedKernelPropagationSubmodule δ : Set (ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ))) =
      closure {a | HasFiniteKernelPropagation δ a} :=
  (kernelPropagationSubmodule δ).topologicalClosure_coe

/-- `ContinuousLinearMap.closedKernelPropagationSubmodule δ` is norm-closed. -/
instance isClosed_closedKernelPropagationSubmodule (δ : X → Y → ℝ) :
    IsClosed (closedKernelPropagationSubmodule δ : Set (ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ))) :=
  (kernelPropagationSubmodule δ).isClosed_topologicalClosure

theorem le_closedKernelPropagationSubmodule (δ : X → Y → ℝ) :
    kernelPropagationSubmodule δ ≤ closedKernelPropagationSubmodule δ :=
  (kernelPropagationSubmodule δ).le_topologicalClosure

theorem HasFiniteKernelPropagation.mem_closedKernelPropagationSubmodule {δ : X → Y → ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : HasFiniteKernelPropagation δ a) :
    a ∈ closedKernelPropagationSubmodule δ :=
  le_closedKernelPropagationSubmodule δ ha

theorem HasKernelPropagationLE.mem_closedKernelPropagationSubmodule {δ : X → Y → ℝ} {r : ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : HasKernelPropagationLE δ r a) :
    a ∈ closedKernelPropagationSubmodule δ :=
  le_closedKernelPropagationSubmodule δ ha.mem_kernelPropagationSubmodule

/-- Approximation characterization of `closedKernelPropagationSubmodule δ` with natural-number
propagation radii. -/
theorem mem_closedKernelPropagationSubmodule_iff {δ : X → Y → ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} :
    a ∈ closedKernelPropagationSubmodule δ ↔
      ∀ ε > 0, ∃ k : ℕ, ∃ m : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ),
        HasKernelPropagationLE δ k m ∧ ‖a - m‖ < ε := by
  rw [← SetLike.mem_coe, coe_closedKernelPropagationSubmodule, Metric.mem_closure_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨m, hm_fin, hdist⟩ := h ε hε
    obtain ⟨r, _, hm⟩ := hasFiniteKernelPropagation_iff.mp hm_fin
    obtain ⟨k, hrk⟩ := exists_nat_gt r
    exact ⟨k, m, hm.mono hrk.le, by rwa [dist_eq_norm] at hdist⟩
  · obtain ⟨k, m, hm, hnorm⟩ := h ε hε
    exact ⟨m, hm.mem_kernelPropagationSubmodule, by rwa [dist_eq_norm]⟩

/-- Left `ℓ^∞(X, ℂ)`-diagonal stability of `closedKernelPropagationSubmodule δ`. -/
theorem diagonalCLM_comp_mem_closedKernelPropagationSubmodule {δ : X → Y → ℝ} (d : ℓ^∞(X, ℂ))
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ closedKernelPropagationSubmodule δ) :
    (lp.diagonalCLM (p := 2) d).comp a ∈ closedKernelPropagationSubmodule δ := by
  let L := compL ℂ ℓ^2(Y, ℂ) ℓ^2(X, ℂ) ℓ^2(X, ℂ) (lp.diagonalCLM (p := 2) d)
  have hcl : (closedKernelPropagationSubmodule δ : Set _) ⊆
      L ⁻¹' (closedKernelPropagationSubmodule δ : Set _) := by
    rw [coe_closedKernelPropagationSubmodule]
    exact closure_minimal
      (fun b hb ↦ le_closedKernelPropagationSubmodule δ
        (diagonalCLM_comp_mem_kernelPropagationSubmodule d hb))
      ((isClosed_closedKernelPropagationSubmodule δ).preimage L.continuous)
  exact hcl ha

/-- Right `ℓ^∞(Y, ℂ)`-diagonal stability of `closedKernelPropagationSubmodule δ`. -/
theorem comp_diagonalCLM_mem_closedKernelPropagationSubmodule {δ : X → Y → ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ closedKernelPropagationSubmodule δ)
    (d : ℓ^∞(Y, ℂ)) :
    a.comp (lp.diagonalCLM (p := 2) d) ∈ closedKernelPropagationSubmodule δ := by
  let R := (compL ℂ ℓ^2(Y, ℂ) ℓ^2(Y, ℂ) ℓ^2(X, ℂ)).flip (lp.diagonalCLM (p := 2) d)
  have hcl : (closedKernelPropagationSubmodule δ : Set _) ⊆
      R ⁻¹' (closedKernelPropagationSubmodule δ : Set _) := by
    rw [coe_closedKernelPropagationSubmodule]
    exact closure_minimal
      (fun b hb ↦ le_closedKernelPropagationSubmodule δ
        (comp_diagonalCLM_mem_kernelPropagationSubmodule hb d))
      ((isClosed_closedKernelPropagationSubmodule δ).preimage R.continuous)
  exact hcl ha

/-- Left `ℓ^∞(X, ℂ)`-diagonal multiplication stability on `ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)`. -/
theorem diagonalCLM_mul_mem_closedKernelPropagationSubmodule {δ : X → X → ℝ} (d : ℓ^∞(X, ℂ))
    {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ closedKernelPropagationSubmodule δ) :
    lp.diagonalCLM (p := 2) d * a ∈ closedKernelPropagationSubmodule δ :=
  diagonalCLM_comp_mem_closedKernelPropagationSubmodule d ha

/-- Right `ℓ^∞(X, ℂ)`-diagonal multiplication stability on `ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)`. -/
theorem mul_diagonalCLM_mem_closedKernelPropagationSubmodule {δ : X → X → ℝ}
    {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : a ∈ closedKernelPropagationSubmodule δ)
    (d : ℓ^∞(X, ℂ)) :
    a * lp.diagonalCLM (p := 2) d ∈ closedKernelPropagationSubmodule δ :=
  comp_diagonalCLM_mem_closedKernelPropagationSubmodule ha d

private lemma hasFiniteKernelPropagation_of_supported_finset {δ : X → Y → ℝ}
    (s : Finset X) (t : Finset Y) {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hst : ∀ x y, (x ∉ s ∨ y ∉ t) → lp.matrixElem a x y = 0) :
    HasFiniteKernelPropagation δ a := by
  let R : ℝ≥0 := (s ×ˢ t).sup fun p ↦ Real.toNNReal (δ p.1 p.2)
  refine hasFiniteKernelPropagation_iff.mpr ⟨(R : ℝ), NNReal.coe_nonneg R,
    hasKernelPropagationLE_iff.mpr fun x y hlt ↦ hst x y ?_⟩
  by_contra hmem; push Not at hmem
  have hle : Real.toNNReal (δ x y) ≤ R :=
    Finset.le_sup (f := fun p : X × Y ↦ Real.toNNReal (δ p.1 p.2)) (b := (x, y))
      (Finset.mem_product.mpr hmem)
  exact hlt.not_ge ((Real.le_coe_toNNReal (δ x y)).trans (NNReal.coe_le_coe.mpr hle))

/-- Every rank-one operator `InnerProductSpace.rankOne ℂ u v` belongs to
`closedKernelPropagationSubmodule δ` for any `δ : X → Y → ℝ`. -/
theorem rankOne_mem_closedKernelPropagationSubmodule (δ : X → Y → ℝ)
    (u : ℓ^2(X, ℂ)) (v : ℓ^2(Y, ℂ)) :
    InnerProductSpace.rankOne ℂ u v ∈ closedKernelPropagationSubmodule δ := by
  classical
  let PX : Finset X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) := lp.diagonalTruncation (p := 2) (1 : ℓ^∞(X, ℂ))
  let PY : Finset Y → ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(Y, ℂ) := lp.diagonalTruncation (p := 2) (1 : ℓ^∞(Y, ℂ))
  have hPX_u : Tendsto (fun p : Finset X × Finset Y ↦ PX p.1 u) atTop (𝓝 u) := by
    have h1 : Tendsto (fun s ↦ PX s u) atTop (𝓝 u) := by
      simpa [PX, lp.diagonalCLM_one] using
        lp.tendsto_diagonalTruncation_apply (p := 2) (by norm_num) (1 : ℓ^∞(X, ℂ)) u
    rw [← Filter.prod_atTop_atTop_eq]
    exact h1.comp tendsto_fst
  have hPY_v : Tendsto (fun p : Finset X × Finset Y ↦ PY p.2 v) atTop (𝓝 v) := by
    have h1 : Tendsto (fun s ↦ PY s v) atTop (𝓝 v) := by
      simpa [PY, lp.diagonalCLM_one] using
        lp.tendsto_diagonalTruncation_apply (p := 2) (by norm_num) (1 : ℓ^∞(Y, ℂ)) v
    rw [← Filter.prod_atTop_atTop_eq]
    exact h1.comp tendsto_snd
  have hPY_norm (t : Finset Y) : ‖PY t v‖ ≤ ‖v‖ := by
    refine lp.norm_mono (by norm_num) fun y ↦ ?_
    dsimp only [PY]; rw [lp.diagonalTruncation_apply]; split_ifs <;> simp
  have hlim : Tendsto (fun p : Finset X × Finset Y ↦
      ‖PX p.1 u - u‖ * ‖v‖ + ‖u‖ * ‖PY p.2 v - v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hPX_u).mul_const ‖v‖).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hPY_v).const_mul ‖u‖)
  have htend : Tendsto (fun p : Finset X × Finset Y ↦
      InnerProductSpace.rankOne ℂ (PX p.1 u) (PY p.2 v)) atTop
      (𝓝 (InnerProductSpace.rankOne ℂ u v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
    have hdecomp : InnerProductSpace.rankOne ℂ (PX p.1 u) (PY p.2 v) -
        InnerProductSpace.rankOne ℂ u v =
      InnerProductSpace.rankOne ℂ (PX p.1 u - u) (PY p.2 v) +
        InnerProductSpace.rankOne ℂ u (PY p.2 v - v) := by
      ext f x
      simp only [sub_apply, add_apply, InnerProductSpace.rankOne_apply, inner_sub_left,
        lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hdecomp]; refine (norm_add_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]; gcongr; exact hPY_norm p.2
  have hmem (p : Finset X × Finset Y) :
      InnerProductSpace.rankOne ℂ (PX p.1 u) (PY p.2 v) ∈ kernelPropagationSubmodule δ := by
    refine hasFiniteKernelPropagation_of_supported_finset p.1 p.2 fun x y hxy ↦ ?_
    rw [lp.matrixElem_rankOne]; rcases hxy with hx | hy <;> simp [PX, PY, *]
  rw [← SetLike.mem_coe, coe_closedKernelPropagationSubmodule]
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma mem_closedKernelPropagationSubmodule_of_hasFiniteRange {δ : X → Y → ℝ}
    {R : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hR : (R : ℓ^2(Y, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ)).HasFiniteRange) :
    R ∈ closedKernelPropagationSubmodule δ := by
  let W : Submodule ℂ ℓ^2(X, ℂ) := LinearMap.range (R : ℓ^2(Y, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ))
  have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
  let b := stdOrthonormalBasis ℂ W
  have hsum : R = ∑ i, InnerProductSpace.rankOne ℂ (b i : ℓ^2(X, ℂ))
      (ContinuousLinearMap.adjoint R (b i : ℓ^2(X, ℂ))) := by
    ext f x
    let w : W := ⟨R f, LinearMap.mem_range_self _ f⟩
    have hval : (∑ i, ⟪b i, w⟫_ℂ • (b i : ℓ^2(X, ℂ))) = R f := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg W.subtype (b.sum_repr' w)
    rw [← hval, sum_apply]; simp only [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪b i, w⟫_ℂ = ⟪ContinuousLinearMap.adjoint R (b i : ℓ^2(X, ℂ)), f⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [InnerProductSpace.rankOne_apply, ← hinner]
  rw [hsum]
  exact (closedKernelPropagationSubmodule δ).sum_mem fun _ _ ↦
    rankOne_mem_closedKernelPropagationSubmodule δ _ _

/-- Every compact operator `K : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)` belongs to
`closedKernelPropagationSubmodule δ` for every cost function `δ : X → Y → ℝ`. -/
theorem _root_.IsCompactOperator.mem_closedKernelPropagationSubmodule {δ : X → Y → ℝ}
    {K : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (hK : IsCompactOperator K) :
    K ∈ closedKernelPropagationSubmodule δ := by
  have hcl : K ∈ closure (closedKernelPropagationSubmodule δ : Set _) := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨W, _, hnorm⟩ := K.exists_finiteDimensional_quotient_norm_le hK (half_pos hε)
    let R : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ) := W.starProjection.comp K
    have hR_fin : (R : ℓ^2(Y, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ)).HasFiniteRange := by
      have hrange : LinearMap.range (R : ℓ^2(Y, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ)) ≤ W :=
        (LinearMap.range_comp_le_range _ _).trans (by simp)
      have : FiniteDimensional ℂ (LinearMap.range (R : ℓ^2(Y, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ))) :=
        Submodule.finiteDimensional_of_le hrange
      exact (Submodule.fg_iff_finiteDimensional _).mpr this
    have hKR : ‖K - R‖ ≤ ε / 2 := by
      refine (opNorm_le_bound _ (norm_nonneg (W.mkQL.comp K)) fun y ↦ ?_).trans hnorm
      have hdist : ‖(K - R) y‖ = ‖(W.mkQL.comp K) y‖ := by
        calc ‖(K - R) y‖ = dist (K y) (W.starProjection (K y)) := by simp [R, dist_eq_norm]
          _ = Metric.infDist (K y) W := Submodule.dist_starProjection_eq_infDist W (K y)
          _ = ‖(Submodule.Quotient.mk (K y) : ℓ^2(X, ℂ) ⧸ W)‖ :=
            (QuotientAddGroup.norm_mk (S := W.toAddSubgroup) (K y)).symm
          _ = ‖(W.mkQL.comp K) y‖ := rfl
      rw [hdist]; exact (W.mkQL.comp K).le_opNorm y
    exact ⟨R, mem_closedKernelPropagationSubmodule_of_hasFiniteRange hR_fin,
      by rw [dist_eq_norm]; exact hKR.trans_lt (half_lt_self hε)⟩
  rwa [(isClosed_closedKernelPropagationSubmodule δ).closure_eq] at hcl

/-- For any `δ : X → Y → ℝ`, `compactOperator (RingHom.id ℂ) ℓ^2(Y, ℂ) ℓ^2(X, ℂ)` is contained in
`closedKernelPropagationSubmodule δ`. -/
theorem compactOperator_le_closedKernelPropagationSubmodule (δ : X → Y → ℝ) :
    compactOperator (RingHom.id ℂ) ℓ^2(Y, ℂ) ℓ^2(X, ℂ) ≤ closedKernelPropagationSubmodule δ :=
  fun _ hK ↦ hK.mem_closedKernelPropagationSubmodule

/-- For any `δ : X → X → ℝ`, `compactTwoSidedIdeal ℂ ℓ^2(X, ℂ)` is contained in
`closedKernelPropagationSubmodule δ`. -/
theorem coe_compactTwoSidedIdeal_subset_closedKernelPropagationSubmodule (δ : X → X → ℝ) :
    (compactTwoSidedIdeal ℂ ℓ^2(X, ℂ) : Set (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))) ⊆
      closedKernelPropagationSubmodule δ :=
  fun _ hK ↦ (mem_compactTwoSidedIdeal_iff.mp hK).mem_closedKernelPropagationSubmodule

end KernelPropagationSubmodule

end ContinuousLinearMap

namespace Metric

/-- On any pseudometric space `X`, `closedKernelPropagationSubmodule dist` has the same underlying
set as `Metric.uniformRoeAlgebra X`. -/
theorem coe_closedKernelPropagationSubmodule_dist_eq_uniformRoeAlgebra
    (X : Type*) [PseudoMetricSpace X] :
    (ContinuousLinearMap.closedKernelPropagationSubmodule (dist : X → X → ℝ) :
      Set (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))) = uniformRoeAlgebra X := by
  rw [ContinuousLinearMap.coe_closedKernelPropagationSubmodule, coe_uniformRoeAlgebra]
  simp only [hasFinitePropagation_def]

@[simp, grind =]
theorem mem_closedKernelPropagationSubmodule_dist_iff {X : Type*} [PseudoMetricSpace X]
    {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} :
    a ∈ ContinuousLinearMap.closedKernelPropagationSubmodule (dist : X → X → ℝ) ↔
      a ∈ uniformRoeAlgebra X := by
  rw [← SetLike.mem_coe, coe_closedKernelPropagationSubmodule_dist_eq_uniformRoeAlgebra,
    SetLike.mem_coe]

end Metric

/-! ### Section 2: Baire-Category Uniform Propagation Bound on the Unit Ball of $\ell^\infty$ -/

namespace lp

section BaireUniformPropagation

variable {X : Type*}

private noncomputable def discToLpInfty (w : X → Metric.closedBall (0 : ℂ) 1) : ℓ^∞(X, ℂ) :=
  ⟨fun x ↦ (w x : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    have hwx : ‖(w x : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (w x).2
    exact hwx⟩⟩

private lemma discToLpInfty_apply (w : X → Metric.closedBall (0 : ℂ) 1) (x : X) :
    discToLpInfty w x = (w x : ℂ) := (rfl)

private lemma norm_discToLpInfty_le (w : X → Metric.closedBall (0 : ℂ) 1) :
    ‖discToLpInfty w‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun x ↦ by
    have hwx : ‖(w x : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (w x).2
    exact hwx

private lemma continuous_diagonalCLM_discToLpInfty_apply (ξ : ℓ^2(X, ℂ)) :
    Continuous (fun w : X → Metric.closedBall (0 : ℂ) 1 ↦
      diagonalCLM (p := 2) (discToLpInfty w) ξ) := by
  classical
  let P : Finset X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) := diagonalTruncation (p := 2) (1 : ℓ^∞(X, ℂ))
  let g : Finset X → (X → Metric.closedBall (0 : ℂ) 1) → ℓ^2(X, ℂ) :=
    fun F w ↦ diagonalCLM (p := 2) (discToLpInfty w) (P F ξ)
  have hg_cont (F : Finset X) : Continuous (g F) := by
    have hsum_cont : Continuous (fun w : X → Metric.closedBall (0 : ℂ) 1 ↦
        ∑ x ∈ F, ((w x : ℂ) * ξ x) • lp.single 2 x (1 : ℂ)) := by
      induction F using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcoord : Continuous (fun w : X → Metric.closedBall (0 : ℂ) 1 ↦ (w a : ℂ)) :=
          continuous_subtype_val.comp (continuous_apply a)
        exact ((hcoord.mul continuous_const).smul continuous_const).add ih
    have hg_eq : g F = fun w ↦ ∑ x ∈ F, ((w x : ℂ) * ξ x) • lp.single 2 x (1 : ℂ) := by
      funext w; dsimp only [g, P]
      rw [diagonalTruncation_apply_eq_sum_single, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1x : (1 : ℓ^∞(X, ℂ)) x = 1 := rfl
      rw [h1x, one_mul]
      ext z
      rw [lp.coeFn_smul, Pi.smul_apply, diagonalCLM_apply, discToLpInfty_apply,
        lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
      by_cases hz : x = z <;> simp [hz, mul_left_comm, mul_comm]
    rwa [hg_eq]
  have hunif : TendstoUniformly g
      (fun w ↦ diagonalCLM (p := 2) (discToLpInfty w) ξ) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hP : Tendsto (fun F ↦ P F ξ) atTop (𝓝 ξ) := by
      simpa [P, lp.diagonalCLM_one] using
        tendsto_diagonalTruncation_apply (p := 2) (by norm_num) (1 : ℓ^∞(X, ℂ)) ξ
    filter_upwards [tendsto_iff_norm_sub_tendsto_zero.mp hP (Iio_mem_nhds hε)] with F hF w
    rw [dist_eq_norm]
    calc ‖diagonalCLM (p := 2) (discToLpInfty w) ξ - g F w‖
        = ‖diagonalCLM (p := 2) (discToLpInfty w) (ξ - P F ξ)‖ := by rw [← map_sub]
      _ ≤ ‖diagonalCLM (p := 2) (discToLpInfty w)‖ * ‖ξ - P F ξ‖ :=
          (diagonalCLM (p := 2) (discToLpInfty w)).le_opNorm _
      _ ≤ 1 * ‖ξ - P F ξ‖ := by gcongr; rw [norm_diagonalCLM]; exact norm_discToLpInfty_le w
      _ = ‖P F ξ - ξ‖ := by rw [one_mul, norm_sub_rev]
      _ < ε := hF
  exact hunif.continuous (Eventually.of_forall hg_cont).frequently

private lemma opNorm_le_iff_forall_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ ξ η : H, ‖⟪η, A ξ⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖ := by
  refine ⟨fun hA ξ η ↦ ?_, fun h ↦ A.opNorm_le_bound hC fun ξ ↦ ?_⟩
  · calc ‖⟪η, A ξ⟫_ℂ‖ ≤ ‖η‖ * ‖A ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (C * ‖ξ‖) := by gcongr; exact A.le_of_opNorm_le hA ξ
      _ = C * ‖ξ‖ * ‖η‖ := by ring
  · by_cases h0 : ‖A ξ‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖A ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := h ξ (A ξ)
      have hsq : ‖A ξ‖ ^ 2 = ‖⟪A ξ, A ξ⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      nlinarith

private lemma isClosed_commutator_approx_set (δ : X → X → ℝ)
    (b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (k : ℕ) :
    IsClosed {w : X → Metric.closedBall (0 : ℂ) 1 |
      ∃ m : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ),
        ContinuousLinearMap.HasKernelPropagationLE δ k m ∧
          ‖(diagonalCLM (p := 2) (discToLpInfty w) * b₁ -
              b₁ * diagonalCLM (p := 2) (discToLpInfty w)) - m‖ ≤ η₀} := by
  let Ω := X → Metric.closedBall (0 : ℂ) 1
  let W := ℓ^2(X, ℂ) →WOT[ℂ] ℓ^2(X, ℂ)
  let R : ℝ := 2 * ‖b₁‖ + η₀
  let K : Set W := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall 0 R
  have hK : IsCompact K := ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 R
  let comm : Ω → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    fun w ↦ diagonalCLM (p := 2) (discToLpInfty w) * b₁ -
      b₁ * diagonalCLM (p := 2) (discToLpInfty w)
  have hcomm_cont (ξ : ℓ^2(X, ℂ)) : Continuous (fun w : Ω ↦ comm w ξ) :=
    (continuous_diagonalCLM_discToLpInfty_apply (b₁ ξ)).sub
      (b₁.continuous.comp (continuous_diagonalCLM_discToLpInfty_apply ξ))
  let S₁ : Set (Ω × W) :=
    ⋂ (x : X) (y : X) (_ : (k : ℝ) < δ x y),
      {p : Ω × W | ⟪ell2Basis X x, p.2 (ell2Basis X y)⟫_ℂ = 0}
  let S₂ : Set (Ω × W) :=
    ⋂ (ξ : ℓ^2(X, ℂ)) (η : ℓ^2(X, ℂ)),
      {p : Ω × W | ‖⟪η, comm p.1 ξ⟫_ℂ - ⟪η, p.2 ξ⟫_ℂ‖ ≤ η₀ * ‖ξ‖ * ‖η‖}
  have hS₁ : IsClosed S₁ :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_eq (ContinuousLinearMapWOT.continuous_inner_apply continuous_snd
        (ell2Basis X y) (ell2Basis X x)) continuous_const
  have hS₂ : IsClosed S₂ :=
    isClosed_iInter fun ξ ↦ isClosed_iInter fun η ↦ isClosed_le
      (continuous_norm.comp (((innerSL ℂ η).continuous.comp
        ((hcomm_cont ξ).comp continuous_fst)).sub
        (ContinuousLinearMapWOT.continuous_inner_apply continuous_snd ξ η)))
      continuous_const
  have hC_compact : IsCompact ((Set.univ ×ˢ K) ∩ (S₁ ∩ S₂)) :=
    (isCompact_univ.prod hK).inter_right (hS₁.inter hS₂)
  have himg_eq : Prod.fst '' ((Set.univ ×ˢ K) ∩ (S₁ ∩ S₂)) =
      {w : Ω | ∃ m : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ),
        ContinuousLinearMap.HasKernelPropagationLE δ k m ∧ ‖comm w - m‖ ≤ η₀} := by
    ext w
    dsimp only [S₁, S₂]
    simp only [Set.mem_image, Prod.exists, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨⟨m, hmR, rfl⟩, hprop, hbd⟩, rfl⟩
      refine ⟨m, ContinuousLinearMap.hasKernelPropagationLE_iff.mpr fun x y hxy ↦ ?_,
        (opNorm_le_iff_forall_inner hη₀).mpr fun ξ η ↦ ?_⟩
      · rw [matrixElem_def]; exact hprop x y hxy
      · rw [sub_apply, inner_sub_right]; exact hbd ξ η
    · rintro ⟨m, hprop, hnorm⟩
      have hcomm_le : ‖comm w‖ ≤ 2 * ‖b₁‖ := by
        have hMw : ‖diagonalCLM (p := 2) (discToLpInfty w)‖ ≤ 1 := by
          rw [norm_diagonalCLM]; exact norm_discToLpInfty_le w
        calc ‖comm w‖
            ≤ ‖diagonalCLM (p := 2) (discToLpInfty w) * b₁‖ +
                ‖b₁ * diagonalCLM (p := 2) (discToLpInfty w)‖ := norm_sub_le _ _
          _ ≤ ‖diagonalCLM (p := 2) (discToLpInfty w)‖ * ‖b₁‖ +
                ‖b₁‖ * ‖diagonalCLM (p := 2) (discToLpInfty w)‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ 1 * ‖b₁‖ + ‖b₁‖ * 1 := by gcongr
          _ = 2 * ‖b₁‖ := by ring
      have hmR : m ∈ Metric.closedBall (0 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖m‖ = ‖comm w - (comm w - m)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖comm w‖ + ‖comm w - m‖ := norm_sub_le _ _
          _ ≤ 2 * ‖b₁‖ + η₀ := add_le_add hcomm_le hnorm
      exact ⟨w, ContinuousLinearMapWOT.ofCLM m,
        ⟨⟨m, hmR, rfl⟩,
          fun x y hxy ↦ by
            change ⟪ell2Basis X x, m (ell2Basis X y)⟫_ℂ = 0
            rw [← matrixElem_def]
            exact ContinuousLinearMap.hasKernelPropagationLE_iff.mp hprop x y hxy,
          fun ξ η ↦ by
            have h1 := (opNorm_le_iff_forall_inner hη₀).mp hnorm ξ η
            rwa [sub_apply, inner_sub_right] at h1⟩, rfl⟩
  rw [← himg_eq]
  exact (hC_compact.image continuous_fst).isClosed

/-- **Baire-Category Uniform Propagation Bound**: if `[M_d, b₁]` belongs to
`closedKernelPropagationSubmodule δ` for every `d ∈ ℓ^∞(X, ℂ)`, then for every `ε > 0` there is a
single `r : ℕ` that approximates `[M_d, b₁]` within `ε` by operators of `δ`-propagation `≤ r`
uniformly across all `d ∈ ℓ^∞(X, ℂ)` with `‖d‖ ≤ 1`. -/
theorem exists_nat_hasKernelPropagationLE_commutator_norm_sub_lt
    {δ : X → X → ℝ} {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hcomm : ∀ d : ℓ^∞(X, ℂ),
      diagonalCLM (p := 2) d * b₁ - b₁ * diagonalCLM (p := 2) d ∈
        ContinuousLinearMap.closedKernelPropagationSubmodule δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ d : ℓ^∞(X, ℂ), ‖d‖ ≤ 1 →
      ∃ m : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ),
        ContinuousLinearMap.HasKernelPropagationLE δ r m ∧
          ‖(diagonalCLM (p := 2) d * b₁ - b₁ * diagonalCLM (p := 2) d) - m‖ < ε := by
  classical
  let Ω := X → Metric.closedBall (0 : ℂ) 1
  have : Nonempty Ω := ⟨fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let F : ℕ → Set Ω := fun k ↦
    {w : Ω | ∃ m : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ),
      ContinuousLinearMap.HasKernelPropagationLE δ k m ∧
        ‖(diagonalCLM (p := 2) (discToLpInfty w) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w)) - m‖ ≤ ε / 4}
  have hF_closed (k : ℕ) : IsClosed (F k) :=
    isClosed_commutator_approx_set δ b₁ (by positivity) k
  have hF_cover : ⋃ k : ℕ, F k = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, m, hm, hnorm⟩ :=
      ContinuousLinearMap.mem_closedKernelPropagationSubmodule_iff.mp
        (hcomm (discToLpInfty w)) (ε / 4) (by positivity)
    exact ⟨k, m, hm, hnorm.le⟩
  obtain ⟨k₀, w₀, hw₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  have hnhds : F k₀ ∈ 𝓝 w₀ := mem_interior_iff_mem_nhds.mp hw₀
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hI_fin, t, ht_nhds, hpi_sub⟩ := hnhds
  let S : Finset X := hI_fin.toFinset
  have hw_mem_Fk₀ (w : Ω) (hw : ∀ x ∈ S, w x = w₀ x) : w ∈ F k₀ :=
    hpi_sub fun x hxI ↦ hw x (hI_fin.mem_toFinset.mpr hxI) ▸ mem_of_mem_nhds (ht_nhds x)
  let e : X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    fun x ↦ diagonalCLM (p := 2) (lp.single ∞ x (1 : ℂ))
  choose nFn qFn hq_prop hq_norm using fun x : X ↦
    ContinuousLinearMap.mem_closedKernelPropagationSubmodule_iff.mp
      (hcomm (lp.single ∞ x 1)) (ε / (2 * ((S.card : ℝ) + 1))) (by positivity)
  let r : ℕ := max k₀ (S.sup nFn)
  refine ⟨r, fun d hd ↦ ?_⟩
  have hd_coord (x : X) : d x ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero d x).trans hd
  let w₁ : Ω := fun x ↦ if x ∈ S then w₀ x else ⟨d x, hd_coord x⟩
  let w₂ : Ω := fun x ↦ if x ∈ S then w₀ x else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨m₁, hm₁_prop, hm₁_norm⟩ :=
    hw_mem_Fk₀ w₁ (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
  obtain ⟨m₂, hm₂_prop, hm₂_norm⟩ :=
    hw_mem_Fk₀ w₂ (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
  let m : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) := (m₁ - m₂) + ∑ x ∈ S, d x • qFn x
  have hm_prop : ContinuousLinearMap.HasKernelPropagationLE δ r m := by
    refine ((hm₁_prop.mono (Nat.cast_le.mpr (le_max_left _ _))).sub
      (hm₂_prop.mono (Nat.cast_le.mpr (le_max_left _ _)))).add ?_
    refine Finset.sum_induction (fun x ↦ d x • qFn x)
      (ContinuousLinearMap.HasKernelPropagationLE δ r)
      (fun _ _ ha hb ↦ ha.add hb) (ContinuousLinearMap.HasKernelPropagationLE.zero δ r)
      fun x hxS ↦ ?_
    exact ((hq_prop x).mono (Nat.cast_le.mpr
      ((Finset.le_sup (f := nFn) hxS).trans (le_max_right _ _)))).smul (d x)
  have hd_decomp : diagonalCLM (p := 2) d =
      (diagonalCLM (p := 2) (discToLpInfty w₁) - diagonalCLM (p := 2) (discToLpInfty w₂)) +
        ∑ x ∈ S, d x • e x := by
    ext f z
    simp only [add_apply, sub_apply, sum_apply,
      smul_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonalCLM_apply,
      discToLpInfty_apply, e, lp.single_apply]
    by_cases hz : z ∈ S
    · rw [Finset.sum_eq_single z
        (fun x _ hxz ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxz)])
        (fun hzS ↦ absurd hz hzS)]
      simp [w₁, w₂, hz]
    · rw [Finset.sum_eq_zero fun x hxS ↦ by
        have hxz : z ≠ x := fun h ↦ hz (h ▸ hxS)
        simp [Pi.single_eq_of_ne hxz]]
      simp [w₁, w₂, hz]
  have hcomm_decomp :
      (diagonalCLM (p := 2) d * b₁ - b₁ * diagonalCLM (p := 2) d) - m =
        ((diagonalCLM (p := 2) (discToLpInfty w₁) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₁)) - m₁) -
          ((diagonalCLM (p := 2) (discToLpInfty w₂) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₂)) - m₂) +
          ∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x) := by
    rw [hd_decomp]
    simp only [m, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    abel
  refine ⟨m, hm_prop, ?_⟩
  rw [hcomm_decomp]
  have hsum_lt : ‖∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x)‖ < ε / 2 := by
    calc ‖∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x)‖
        ≤ ∑ x ∈ S, ‖d x • ((e x * b₁ - b₁ * e x) - qFn x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ S, ε / (2 * ((S.card : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [norm_smul]
          have hdx : ‖d x‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero d x).trans hd
          exact (mul_le_mul hdx (hq_norm x).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (S.card : ℝ) * (ε / (2 * ((S.card : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((S.card : ℝ) + 1) * (ε / (2 * ((S.card : ℝ) + 1))) := by gcongr; linarith
      _ = ε / 2 := by
          have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
          field_simp
  calc ‖(((diagonalCLM (p := 2) (discToLpInfty w₁) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₁)) - m₁) -
          ((diagonalCLM (p := 2) (discToLpInfty w₂) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₂)) - m₂)) +
          ∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x)‖
      ≤ (‖(diagonalCLM (p := 2) (discToLpInfty w₁) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₁)) - m₁‖ +
          ‖(diagonalCLM (p := 2) (discToLpInfty w₂) * b₁ -
            b₁ * diagonalCLM (p := 2) (discToLpInfty w₂)) - m₂‖) +
          ‖∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (ε / 4 + ε / 4) + ‖∑ x ∈ S, d x • ((e x * b₁ - b₁ * e x) - qFn x)‖ :=
        add_le_add_left (add_le_add hm₁_norm hm₂_norm) _
    _ < (ε / 4 + ε / 4) + ε / 2 := add_lt_add_of_le_of_lt le_rfl hsum_lt
    _ = ε := by ring

end BaireUniformPropagation

/-! ### Section 3: Discrete Unitary Averaging and the Lorentz--Willett Theorem -/

section LorentzWillettAveraging

variable {X : Type*}

private def DiscreteDiagUnitary (X : Type*) : Type _ := unitary (ℓ^∞(X, ℂ))

private noncomputable instance instCommGroupDiscreteDiagUnitary :
    CommGroup (DiscreteDiagUnitary X) :=
  inferInstanceAs (CommGroup (unitary (ℓ^∞(X, ℂ))))

private instance instTopologicalSpaceDiscreteDiagUnitary :
    TopologicalSpace (DiscreteDiagUnitary X) := ⊥

private instance instDiscreteTopologyDiscreteDiagUnitary :
    DiscreteTopology (DiscreteDiagUnitary X) := ⟨rfl⟩

private instance instIsTopologicalGroupDiscreteDiagUnitary :
    IsTopologicalGroup (DiscreteDiagUnitary X) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private def uVal (u : DiscreteDiagUnitary X) : ℓ^∞(X, ℂ) := (u : unitary (ℓ^∞(X, ℂ))).1

private lemma star_uVal_mul_self (u : DiscreteDiagUnitary X) : star (uVal u) * uVal u = 1 :=
  (Unitary.mem_iff.mp (u : unitary (ℓ^∞(X, ℂ))).2).1

private lemma uVal_mul_eq (u v : DiscreteDiagUnitary X) : uVal (u * v) = uVal u * uVal v := rfl

private lemma norm_uVal_le_one (u : DiscreteDiagUnitary X) : ‖uVal u‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
  have hx := congrArg (fun f : ℓ^∞(X, ℂ) ↦ f x) (star_uVal_mul_self u)
  change star (uVal u x) * uVal u x = 1 at hx
  have hnorm := congrArg norm hx
  rw [norm_mul, norm_star, norm_one] at hnorm
  nlinarith [norm_nonneg (uVal u x)]

private lemma norm_star_uVal_le_one (u : DiscreteDiagUnitary X) : ‖star (uVal u)‖ ≤ 1 := by
  rw [norm_star]; exact norm_uVal_le_one u

private noncomputable def discreteComplexUCB (f : DiscreteDiagUnitary X → ℂ)
    {C : ℝ} (hf : ∀ u, ‖f u‖ ≤ C) : TauCeti.ComplexUCB (DiscreteDiagUnitary X) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hf,
    TauCeti.mem_complexUCB_iff.mpr fun ε hε ↦ by
      filter_upwards [mem_nhds_discrete.mpr (mem_singleton 1)] with u hu x
      subst hu; simpa using hε⟩

private lemma discreteComplexUCB_ext {f₁ f₂ : DiscreteDiagUnitary X → ℂ} {C₁ C₂ : ℝ}
    {hf₁ : ∀ u, ‖f₁ u‖ ≤ C₁} {hf₂ : ∀ u, ‖f₂ u‖ ≤ C₂} (h : ∀ u, f₁ u = f₂ u) :
    discreteComplexUCB f₁ hf₁ = discreteComplexUCB f₂ hf₂ :=
  TauCeti.ComplexUCB.ext h

private lemma norm_discreteComplexUCB_le (f : DiscreteDiagUnitary X → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ u, ‖f u‖ ≤ C) : ‖discreteComplexUCB f hf‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr hf

private noncomputable def meanOperator (μ : TauCeti.ComplexMean (DiscreteDiagUnitary X))
    (Φ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C) : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  let hbd (ξ η : ℓ^2(X, ℂ)) (u : DiscreteDiagUnitary X) : ‖⟪η, Φ u ξ⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖ :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((Φ u).le_of_opNorm_le (hΦ u) ξ) (norm_nonneg η)).trans_eq
        (by ring)
  let g (ξ η : ℓ^2(X, ℂ)) : ℂ := μ (discreteComplexUCB (fun u ↦ ⟪η, Φ u ξ⟫_ℂ) (hbd ξ η))
  have hadd₁ (ξ₁ ξ₂ η : ℓ^2(X, ℂ)) : g (ξ₁ + ξ₂) η = g ξ₁ η + g ξ₂ η := by
    dsimp only [g]; rw [← map_add]
    refine congrArg μ (TauCeti.ComplexUCB.ext fun u ↦ ?_)
    change ⟪η, Φ u (ξ₁ + ξ₂)⟫_ℂ = ⟪η, Φ u ξ₁⟫_ℂ + ⟪η, Φ u ξ₂⟫_ℂ
    rw [map_add, inner_add_right]
  have hsmul₁ (c : ℂ) (ξ η : ℓ^2(X, ℂ)) : g (c • ξ) η = c * g ξ η := by
    have h1 : discreteComplexUCB (fun u ↦ ⟪η, Φ u (c • ξ)⟫_ℂ) (hbd (c • ξ) η) =
        c • discreteComplexUCB (fun u ↦ ⟪η, Φ u ξ⟫_ℂ) (hbd ξ η) :=
      TauCeti.ComplexUCB.ext fun u ↦ by
        change ⟪η, Φ u (c • ξ)⟫_ℂ = c * ⟪η, Φ u ξ⟫_ℂ
        rw [map_smul, inner_smul_right]
    dsimp only [g]
    rw [h1, map_smul, smul_eq_mul]
  have hadd₂ (ξ η₁ η₂ : ℓ^2(X, ℂ)) : g ξ (η₁ + η₂) = g ξ η₁ + g ξ η₂ := by
    dsimp only [g]; rw [← map_add]
    refine congrArg μ (TauCeti.ComplexUCB.ext fun u ↦ ?_)
    change ⟪η₁ + η₂, Φ u ξ⟫_ℂ = ⟪η₁, Φ u ξ⟫_ℂ + ⟪η₂, Φ u ξ⟫_ℂ
    rw [inner_add_left]
  have hsmul₂ (c : ℂ) (ξ η : ℓ^2(X, ℂ)) : g ξ (c • η) = conj c * g ξ η := by
    have h1 : discreteComplexUCB (fun u ↦ ⟪c • η, Φ u ξ⟫_ℂ) (hbd ξ (c • η)) =
        conj c • discreteComplexUCB (fun u ↦ ⟪η, Φ u ξ⟫_ℂ) (hbd ξ η) :=
      TauCeti.ComplexUCB.ext fun u ↦ by
        change ⟪c • η, Φ u ξ⟫_ℂ = conj c * ⟪η, Φ u ξ⟫_ℂ
        exact inner_smul_left _ _ _
    dsimp only [g]
    rw [h1, map_smul, smul_eq_mul]
  have hg_norm (ξ η : ℓ^2(X, ℂ)) : ‖g ξ η‖ ≤ C * ‖ξ‖ * ‖η‖ :=
    (μ.norm_apply_le _).trans (norm_discreteComplexUCB_le _ (by positivity) (hbd ξ η))
  let B : ℓ^2(X, ℂ) →L⋆[ℂ] ℓ^2(X, ℂ) →L[ℂ] ℂ :=
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun ξ η ↦ conj (g ξ η))
      (fun ξ₁ ξ₂ η ↦ by simp only [hadd₁, map_add])
      (fun c ξ η ↦ by simp only [hsmul₁, map_mul, smul_eq_mul])
      (fun ξ η₁ η₂ ↦ by simp only [hadd₂, map_add])
      (fun c ξ η ↦ by
        simp only [hsmul₂, map_mul, starRingEnd_self_apply,
          smul_eq_mul, RingHom.id_apply])).mkContinuous₂ C
      (fun ξ η ↦ by
        simp only [LinearMap.mk₂'ₛₗ_apply]
        exact (RCLike.norm_conj (g ξ η)).trans_le (hg_norm ξ η))
  ((InnerProductSpace.toDual ℂ ℓ^2(X, ℂ)).symm :
    StrongDual ℂ ℓ^2(X, ℂ) →L⋆[ℂ] ℓ^2(X, ℂ)).comp B

private lemma inner_meanOperator (μ : TauCeti.ComplexMean (DiscreteDiagUnitary X))
    (Φ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C) (ξ η : ℓ^2(X, ℂ)) {D : ℝ} (hD : ∀ u, ‖⟪η, Φ u ξ⟫_ℂ‖ ≤ D) :
    ⟪η, meanOperator μ Φ hC hΦ ξ⟫_ℂ = μ (discreteComplexUCB (fun u ↦ ⟪η, Φ u ξ⟫_ℂ) hD) := by
  rw [← inner_conj_symm]
  dsimp only [meanOperator]
  change (starRingEnd ℂ) ⟪(InnerProductSpace.toDual ℂ ℓ^2(X, ℂ)).symm _, η⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change (starRingEnd ℂ) ((starRingEnd ℂ) _) = _
  rw [starRingEnd_self_apply]
  exact congrArg μ (discreteComplexUCB_ext fun _ ↦ rfl)

private lemma norm_meanOperator_le (μ : TauCeti.ComplexMean (DiscreteDiagUnitary X))
    (Φ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C) : ‖meanOperator μ Φ hC hΦ‖ ≤ C := by
  refine (opNorm_le_iff_forall_inner hC).mpr fun ξ η ↦ ?_
  have hbd (u : DiscreteDiagUnitary X) : ‖⟪η, Φ u ξ⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖ := by
    calc ‖⟪η, Φ u ξ⟫_ℂ‖ ≤ ‖η‖ * ‖Φ u ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (C * ‖ξ‖) := by gcongr; exact (Φ u).le_of_opNorm_le (hΦ u) ξ
      _ = C * ‖ξ‖ * ‖η‖ := by ring
  rw [inner_meanOperator μ Φ hC hΦ ξ η hbd]
  exact (μ.norm_apply_le _).trans (norm_discreteComplexUCB_le _ (by positivity) hbd)

private lemma matrixElem_meanOperator (μ : TauCeti.ComplexMean (DiscreteDiagUnitary X))
    (Φ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C) (x y : X) :
    matrixElem (meanOperator μ Φ hC hΦ) x y =
      μ (discreteComplexUCB (fun u ↦ matrixElem (Φ u) x y)
        (fun u ↦ (norm_matrixElem_le (Φ u) x y).trans (hΦ u))) := by
  rw [matrixElem_def]
  exact (inner_meanOperator μ Φ hC hΦ (ell2Basis X y) (ell2Basis X x)
    (fun u ↦ by rw [← matrixElem_def]; exact (norm_matrixElem_le (Φ u) x y).trans (hΦ u))).trans
    (congrArg μ (discreteComplexUCB_ext fun u ↦ (matrixElem_def (Φ u) x y).symm))

private lemma hasKernelPropagationLE_meanOperator {δ : X → X → ℝ} {r : ℝ}
    (μ : TauCeti.ComplexMean (DiscreteDiagUnitary X))
    (Φ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C) (hprop : ∀ u, ContinuousLinearMap.HasKernelPropagationLE δ r (Φ u)) :
    ContinuousLinearMap.HasKernelPropagationLE δ r (meanOperator μ Φ hC hΦ) := by
  rw [ContinuousLinearMap.hasKernelPropagationLE_iff]
  intro x y hxy
  rw [matrixElem_meanOperator μ Φ hC hΦ x y]
  have hzero : discreteComplexUCB (fun u ↦ matrixElem (Φ u) x y)
      (fun u ↦ (norm_matrixElem_le (Φ u) x y).trans (hΦ u)) = 0 :=
    TauCeti.ComplexUCB.ext fun u ↦
      (ContinuousLinearMap.hasKernelPropagationLE_iff.mp (hprop u)) x y hxy
  rw [hzero, map_zero]

private lemma meanOperator_conj_eq_zero
    {μ : TauCeti.ComplexMean (DiscreteDiagUnitary X)} (hμ : μ.IsLeftInvariant)
    {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (hoff : ∀ x : X, matrixElem b₁ x x = 0)
    (hΦ₁ : ∀ u : DiscreteDiagUnitary X,
      ‖diagonalCLM (p := 2) (star (uVal u)) * b₁ * diagonalCLM (p := 2) (uVal u)‖ ≤ ‖b₁‖) :
    meanOperator μ
      (fun u ↦ diagonalCLM (p := 2) (star (uVal u)) * b₁ * diagonalCLM (p := 2) (uVal u))
      (norm_nonneg b₁) hΦ₁ = 0 := by
  classical
  let Φ₁ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    fun u ↦ diagonalCLM (p := 2) (star (uVal u)) * b₁ * diagonalCLM (p := 2) (uVal u)
  refine ext_matrixElem fun x y ↦ ?_
  rw [matrixElem_zero, matrixElem_meanOperator μ Φ₁ (norm_nonneg b₁) hΦ₁ x y]
  by_cases hxy : x = y
  · subst hxy
    have h0 : discreteComplexUCB (fun u ↦ matrixElem (Φ₁ u) x x)
        (fun u ↦ (norm_matrixElem_le (Φ₁ u) x x).trans (hΦ₁ u)) = 0 :=
      TauCeti.ComplexUCB.ext fun u ↦ by
        change matrixElem (diagonalCLM (p := 2) (star (uVal u)) * b₁ *
          diagonalCLM (p := 2) (uVal u)) x x = 0
        rw [mul_assoc, matrixElem_diagonalCLM_mul, matrixElem_mul_diagonalCLM, hoff x,
          zero_mul, mul_zero]
    rw [h0, map_zero]
  · let vSeq : ℓ^∞(X, ℂ) :=
      ⟨fun z ↦ if z = y then -1 else 1, memℓp_infty ⟨1, by
        rintro _ ⟨z, rfl⟩; by_cases hz : z = y <;> simp [hz]⟩⟩
    have hv_unit : vSeq ∈ unitary (ℓ^∞(X, ℂ)) := by
      rw [Unitary.mem_iff]; refine ⟨?_, ?_⟩ <;> (ext z; by_cases hz : z = y <;> simp [vSeq, hz])
    let v : DiscreteDiagUnitary X := ⟨vSeq, hv_unit⟩
    let F := discreteComplexUCB (fun u ↦ matrixElem (Φ₁ u) x y)
      (fun u ↦ (norm_matrixElem_le (Φ₁ u) x y).trans (hΦ₁ u))
    have htrans : TauCeti.ComplexUCB.leftTranslation v⁻¹ F = -F := by
      ext u
      rw [TauCeti.ComplexUCB.leftTranslation_apply, inv_inv, mul_comm v u]
      change matrixElem (diagonalCLM (p := 2) (star (uVal (u * v))) * b₁ *
        diagonalCLM (p := 2) (uVal (u * v))) x y =
        -matrixElem (diagonalCLM (p := 2) (star (uVal u)) * b₁ *
          diagonalCLM (p := 2) (uVal u)) x y
      have hconj : diagonalCLM (p := 2) (star (uVal (u * v))) * b₁ *
          diagonalCLM (p := 2) (uVal (u * v)) =
          diagonalCLM (p := 2) (star (uVal v)) *
            (diagonalCLM (p := 2) (star (uVal u)) * b₁ * diagonalCLM (p := 2) (uVal u)) *
            diagonalCLM (p := 2) (uVal v) := by
        rw [uVal_mul_eq, star_mul, diagonalCLM_mul, diagonalCLM_mul]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      have hvx : uVal v x = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hxy
      have hvy : uVal v y = -1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hconj, mul_assoc, matrixElem_diagonalCLM_mul, matrixElem_mul_diagonalCLM,
        lp.star_apply, hvx, hvy, star_one, one_mul, mul_neg, mul_one]
    have hμ_eq : μ F = -μ F := by
      calc μ F = μ (TauCeti.ComplexUCB.leftTranslation v⁻¹ F) :=
            (hμ.apply_leftTranslation v⁻¹ F).symm
        _ = μ (-F) := congrArg μ htrans
        _ = -μ F := map_neg μ F
    exact CharZero.eq_neg_self_iff.mp hμ_eq

/-- **Lorentz--Willett Off-Diagonal Commutator Theorem**: for any set `X`, any real-valued kernel
cost `δ : X → X → ℝ`, and any off-diagonal bounded operator `b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)`
(`∀ x, b₁_{x,x} = 0`), if `[M_d, b₁] ∈ closedKernelPropagationSubmodule δ` for every
`d ∈ ℓ^∞(X, ℂ)`, then `b₁ ∈ closedKernelPropagationSubmodule δ`. -/
theorem mem_closedKernelPropagationSubmodule_of_offDiag_commutator
    {δ : X → X → ℝ} {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hoff : ∀ x : X, matrixElem b₁ x x = 0)
    (hcomm : ∀ d : ℓ^∞(X, ℂ),
      diagonalCLM (p := 2) d * b₁ - b₁ * diagonalCLM (p := 2) d ∈
        ContinuousLinearMap.closedKernelPropagationSubmodule δ) :
    b₁ ∈ ContinuousLinearMap.closedKernelPropagationSubmodule δ := by
  rw [ContinuousLinearMap.mem_closedKernelPropagationSubmodule_iff]
  intro ε hε
  obtain ⟨μ, hμ⟩ :=
    (TauCeti.amenable_iff_exists_complexMean (G := DiscreteDiagUnitary X)).mp inferInstance
  obtain ⟨r, hr⟩ := exists_nat_hasKernelPropagationLE_commutator_norm_sub_lt hcomm (half_pos hε)
  choose m₀ hm₀_prop hm₀_norm using
    fun u : DiscreteDiagUnitary X ↦ hr (uVal u) (norm_uVal_le_one u)
  let Φ₁ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    fun u ↦ diagonalCLM (p := 2) (star (uVal u)) * b₁ * diagonalCLM (p := 2) (uVal u)
  let Φ₂ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    fun u ↦ diagonalCLM (p := 2) (star (uVal u)) * m₀ u
  let Ψ : DiscreteDiagUnitary X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) := fun u ↦ b₁ - Φ₁ u - Φ₂ u
  have hΦ₁_bd (u : DiscreteDiagUnitary X) : ‖Φ₁ u‖ ≤ ‖b₁‖ := by
    calc ‖Φ₁ u‖
        ≤ ‖diagonalCLM (p := 2) (star (uVal u)) * b₁‖ * ‖diagonalCLM (p := 2) (uVal u)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖diagonalCLM (p := 2) (star (uVal u))‖ * ‖b₁‖) * ‖diagonalCLM (p := 2) (uVal u)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖b₁‖) * 1 := by
          rw [norm_diagonalCLM, norm_diagonalCLM]; gcongr
          · exact norm_star_uVal_le_one u
          · exact norm_uVal_le_one u
      _ = ‖b₁‖ := by ring
  have hΨ_eq (u : DiscreteDiagUnitary X) :
      Ψ u = diagonalCLM (p := 2) (star (uVal u)) *
        ((diagonalCLM (p := 2) (uVal u) * b₁ - b₁ * diagonalCLM (p := 2) (uVal u)) - m₀ u) := by
    have hmul1 : diagonalCLM (p := 2) (star (uVal u)) * diagonalCLM (p := 2) (uVal u) = 1 := by
      change (diagonalCLM (p := 2) (star (uVal u))).comp (diagonalCLM (p := 2) (uVal u)) =
        ContinuousLinearMap.id ℂ ℓ^2(X, ℂ)
      rw [← diagonalCLM_mul, star_uVal_mul_self, diagonalCLM_one]
    dsimp only [Ψ, Φ₁, Φ₂]
    rw [mul_sub, mul_sub, ← mul_assoc, hmul1, one_mul, ← mul_assoc]
  have hΨ_bd (u : DiscreteDiagUnitary X) : ‖Ψ u‖ ≤ ε / 2 := by
    rw [hΨ_eq u]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_diagonalCLM]
    exact (mul_le_mul (norm_star_uVal_le_one u) (hm₀_norm u).le (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hΦ₂_bd (u : DiscreteDiagUnitary X) : ‖Φ₂ u‖ ≤ 2 * ‖b₁‖ + ε / 2 := by
    have hrewrite : Φ₂ u = b₁ - Φ₁ u - Ψ u := by dsimp only [Ψ]; abel
    rw [hrewrite]
    calc ‖b₁ - Φ₁ u - Ψ u‖ ≤ ‖b₁ - Φ₁ u‖ + ‖Ψ u‖ := norm_sub_le _ _
      _ ≤ (‖b₁‖ + ‖Φ₁ u‖) + ‖Ψ u‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ (‖b₁‖ + ‖b₁‖) + ε / 2 := add_le_add (add_le_add_right (hΦ₁_bd u) _) (hΨ_bd u)
      _ = 2 * ‖b₁‖ + ε / 2 := by ring
  let m := meanOperator μ Φ₂ (by positivity) hΦ₂_bd
  have hm_prop : ContinuousLinearMap.HasKernelPropagationLE δ r m :=
    hasKernelPropagationLE_meanOperator μ Φ₂ (by positivity) hΦ₂_bd
      (fun u ↦ (hm₀_prop u).diagonalCLM_comp (star (uVal u)))
  have hmean₁_zero : meanOperator μ Φ₁ (norm_nonneg b₁) hΦ₁_bd = 0 :=
    meanOperator_conj_eq_zero hμ hoff hΦ₁_bd
  have hb₁_sub_m : b₁ - m = meanOperator μ Ψ (half_pos hε).le hΨ_bd := by
    refine ext_matrixElem fun x y ↦ ?_
    rw [matrixElem_sub, matrixElem_meanOperator, matrixElem_meanOperator]
    have hm1 := congrArg (fun T ↦ matrixElem T x y) hmean₁_zero
    rw [matrixElem_zero, matrixElem_meanOperator] at hm1
    have hconst : matrixElem b₁ x y =
        μ (discreteComplexUCB (X := X) (fun _ ↦ matrixElem b₁ x y)
          (fun _ ↦ norm_matrixElem_le b₁ x y)) := by
      have heq : discreteComplexUCB (X := X) (fun _ ↦ matrixElem b₁ x y)
          (fun _ ↦ norm_matrixElem_le b₁ x y) = matrixElem b₁ x y • 1 :=
        TauCeti.ComplexUCB.ext fun _ ↦ (mul_one (matrixElem b₁ x y)).symm
      rw [heq, map_smul, μ.map_one, smul_eq_mul, mul_one]
    rw [hconst, ← sub_zero (μ _ - μ _), ← hm1, ← map_sub, ← map_sub]
    refine congrArg μ (TauCeti.ComplexUCB.ext fun u ↦ ?_)
    change (matrixElem b₁ x y - matrixElem (Φ₂ u) x y) - matrixElem (Φ₁ u) x y =
      matrixElem (Ψ u) x y
    dsimp only [Ψ]; rw [matrixElem_sub, matrixElem_sub]; ring
  refine ⟨r, m, hm_prop, ?_⟩
  rw [hb₁_sub_m]
  exact (norm_meanOperator_le μ Ψ (half_pos hε).le hΨ_bd).trans_lt (half_lt_self hε)

/-- **Lorentz--Willett Off-Diagonal Commutator Theorem (`C_b(X)` form on discrete `X`)**: when `X`
carries the discrete topology, if `b₁` is off-diagonal and `[M_f, b₁]` lies in
`closedKernelPropagationSubmodule δ` for every `f : X →ᵇ ℂ`, then
`b₁ ∈ closedKernelPropagationSubmodule δ`. -/
theorem mem_closedKernelPropagationSubmodule_of_offDiag_toEll2Diagonal_commutator
    [TopologicalSpace X] [DiscreteTopology X] {δ : X → X → ℝ}
    {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (hoff : ∀ x : X, matrixElem b₁ x x = 0)
    (hcomm : ∀ f : X →ᵇ ℂ,
      BoundedContinuousFunction.toEll2Diagonal X f * b₁ -
          b₁ * BoundedContinuousFunction.toEll2Diagonal X f ∈
        ContinuousLinearMap.closedKernelPropagationSubmodule δ) :
    b₁ ∈ ContinuousLinearMap.closedKernelPropagationSubmodule δ := by
  refine mem_closedKernelPropagationSubmodule_of_offDiag_commutator hoff fun d ↦ ?_
  let f : X →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x ↦ d x) ‖d‖
    (fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero d x)
  have hdf : BoundedContinuousFunction.toEll2Diagonal X f = diagonalCLM (p := 2) d := by
    ext g x
    rw [BoundedContinuousFunction.toEll2Diagonal_apply, diagonalCLM_apply]
    rfl
  simpa only [hdf] using hcomm f

/-- **Off-diagonality sharpness**: for `δ(x, y) = |x| + |y|` on `ℤ`, the identity operator `1`
commutes with every diagonal multiplier (`[M_d, 1] = 0 ∈ closedKernelPropagationSubmodule δ`), yet
`1 ∉ closedKernelPropagationSubmodule δ`, showing `∀ x, matrixElem b₁ x x = 0` cannot be omitted. -/
theorem one_notMem_closedKernelPropagationSubmodule_int_norm_add :
    (∀ d : ℓ^∞(ℤ, ℂ),
      diagonalCLM (p := 2) d * (1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) -
          (1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) * diagonalCLM (p := 2) d ∈
        ContinuousLinearMap.closedKernelPropagationSubmodule
          (fun x y : ℤ ↦ |(x : ℝ)| + |(y : ℝ)|)) ∧
    (1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) ∉
      ContinuousLinearMap.closedKernelPropagationSubmodule
        (fun x y : ℤ ↦ |(x : ℝ)| + |(y : ℝ)|) := by
  refine ⟨fun d ↦ by rw [mul_one, one_mul, sub_self]; exact Submodule.zero_mem _, fun h1 ↦ ?_⟩
  obtain ⟨k, m, hm, hnorm⟩ :=
    ContinuousLinearMap.mem_closedKernelPropagationSubmodule_iff.mp h1 (1 / 2) (by norm_num)
  rw [ContinuousLinearMap.hasKernelPropagationLE_iff] at hm
  let n : ℤ := (k : ℤ) + 1
  have hlt : (k : ℝ) < |(n : ℝ)| + |(n : ℝ)| := by
    have hn : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; push_cast; positivity
    rw [abs_of_pos hn]; dsimp only [n]; push_cast; linarith
  have h1_le : (1 : ℝ) ≤ ‖(1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) - m‖ := by
    calc (1 : ℝ) = ‖matrixElem ((1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) - m) n n‖ := by
          rw [matrixElem_sub, matrixElem_one_self, hm n n hlt, sub_zero, norm_one]
      _ ≤ ‖(1 : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) - m‖ := norm_matrixElem_le _ n n
  linarith

end LorentzWillettAveraging

end lp

namespace Metric

section UniformRoeSpecialization

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lorentz--Willett Off-Diagonal Theorem for $C_u^*(X)$**: on any pseudometric space `X`, an
off-diagonal operator `b₁` lies in `Metric.uniformRoeAlgebra X` whenever `[M_d, b₁] ∈ C_u^*(X)` for
all `d ∈ ℓ^∞(X, ℂ)`. -/
theorem mem_uniformRoeAlgebra_of_offDiag_commutator {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hoff : ∀ x : X, lp.matrixElem b₁ x x = 0)
    (hcomm : ∀ d : ℓ^∞(X, ℂ),
      lp.diagonalCLM (p := 2) d * b₁ - b₁ * lp.diagonalCLM (p := 2) d ∈ uniformRoeAlgebra X) :
    b₁ ∈ uniformRoeAlgebra X := by
  rw [← mem_closedKernelPropagationSubmodule_dist_iff]
  exact lp.mem_closedKernelPropagationSubmodule_of_offDiag_commutator hoff fun d ↦
    mem_closedKernelPropagationSubmodule_dist_iff.mpr (hcomm d)

/-- **Lorentz--Willett Off-Diagonal Theorem for $C_u^*(X)$ (`C_b(X)` form on discrete `X`)**. -/
theorem mem_uniformRoeAlgebra_of_offDiag_toEll2Diagonal_commutator [DiscreteTopology X]
    {b₁ : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (hoff : ∀ x : X, lp.matrixElem b₁ x x = 0)
    (hcomm : ∀ f : X →ᵇ ℂ,
      BoundedContinuousFunction.toEll2Diagonal X f * b₁ -
          b₁ * BoundedContinuousFunction.toEll2Diagonal X f ∈ uniformRoeAlgebra X) :
    b₁ ∈ uniformRoeAlgebra X := by
  rw [← mem_closedKernelPropagationSubmodule_dist_iff]
  exact lp.mem_closedKernelPropagationSubmodule_of_offDiag_toEll2Diagonal_commutator hoff fun f ↦
    mem_closedKernelPropagationSubmodule_dist_iff.mpr (hcomm f)

/-- **Commutator-hypothesis sharpness**: `lp.offDiagPart lp.intReflectCLM` is off-diagonal on `ℤ`
yet does not belong to `Metric.uniformRoeAlgebra ℤ`, hence admits a bounded sequence
`d : ℓ^∞(ℤ, ℂ)` with `[M_d, offDiagPart intReflectCLM] ∉ C_u^*(ℤ)`. -/
theorem offDiagPart_intReflectCLM_notMem_uniformRoeAlgebra :
    (∀ n : ℤ, lp.matrixElem (lp.offDiagPart lp.intReflectCLM) n n = 0) ∧
      lp.offDiagPart lp.intReflectCLM ∉ uniformRoeAlgebra ℤ ∧
      ∃ d : ℓ^∞(ℤ, ℂ),
        lp.diagonalCLM (p := 2) d * lp.offDiagPart lp.intReflectCLM -
            lp.offDiagPart lp.intReflectCLM * lp.diagonalCLM (p := 2) d ∉
          uniformRoeAlgebra ℤ := by
  have hoff (n : ℤ) : lp.matrixElem (lp.offDiagPart lp.intReflectCLM) n n = 0 :=
    lp.matrixElem_offDiagPart_self lp.intReflectCLM n
  have hnot : lp.offDiagPart lp.intReflectCLM ∉ uniformRoeAlgebra ℤ := fun hmem ↦ by
    have hdiag : lp.diagPart lp.intReflectCLM ∈ uniformRoeAlgebra ℤ := by
      rw [lp.diagPart_def]
      exact (hasFinitePropagation_diagonalCLM _).mem_uniformRoeAlgebra
    have hsum := (uniformRoeAlgebra ℤ).add_mem hdiag hmem
    rw [lp.diagPart_add_offDiagPart] at hsum
    exact intReflectCLM_notMem_uniformRoeAlgebra hsum
  refine ⟨hoff, hnot, ?_⟩
  by_contra hcomm
  push Not at hcomm
  exact hnot (mem_uniformRoeAlgebra_of_offDiag_commutator hoff hcomm)

end UniformRoeSpecialization

end Metric

end
