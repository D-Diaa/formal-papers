module

public import PaperLib.Analysis.SequenceSpace.Symmetric.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.OrderIsoNat

/-!
# Coordinate Tensor Stability, Plücker Summability, and Feldman's Converse Conjecture

This module develops isometric coordinate tensor stability for symmetric sequence spaces over `𝕜`
(`[RCLike 𝕜]`), proves bijection independence across all pairings `ℕ ≃ ℕ × ℕ`, establishes tensor
stability of the canonical models $\ell^p(\mathbb{N}, \mathbb{K})$ ($0 < p < \infty$),
$\ell^\infty(\mathbb{N}, \mathbb{K})$, and $c_0(\mathbb{N}, \mathbb{K})$, deduces complete
multiplicativity and the Ostrowski–Erdős power-law dichotomy for the fundamental function of any
tensor-stable space, constructs a symmetric Banach counterexample on $\ell^2(\mathbb{N},
\mathbb{K})$ failing tensor stability, proves $n$-fold tensor stability and the $n!$ Plücker
coordinate norm bound for frames in any tensor-stable symmetric Banach sequence space, and states
Feldman's Tensor-Stability Converse Conjecture together with conditional invariant-classification
corollaries.

## Main definitions

* `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable`: isometric coordinate tensor
  stability along bijections `ψ : ℕ ≃ ℕ × ℕ`.
* `PaperLib.SequenceSpace.l2InfAvgSymmetricSpace`: symmetric Banach sequence space on
  $\ell^2(\mathbb{N}, \mathbb{K})$ with norm $(\|x\|_2 + \|x\|_\infty)/2$.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsIsometricToModel`: model isometry between
  symmetric sequence spaces.
* `PaperLib.SequenceSpace.TensorStabilityConjectureFor`,
  `PaperLib.SequenceSpace.TensorStabilityConjecture`: Feldman's Tensor-Stability Converse
  Conjecture.

## Main results

* `PaperLib.SequenceSpace.SymmetricSequenceSpace.isTensorStable_iff_of_equiv`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.isTensorStable_iff_pairEquiv`: equivalence
  between tensor stability at a single pairing bijection and tensor stability at all bijections
  `ℕ ≃ ℕ × ℕ`.
* `PaperLib.SequenceSpace.isTensorStable_lpSymmetricSpace`,
  `PaperLib.SequenceSpace.isTensorStable_lInftySymmetricSpace`,
  `PaperLib.SequenceSpace.isTensorStable_c0SymmetricSpace`: tensor stability of $\ell^p$
  ($0 < p < \infty$), $\ell^\infty$, and $c_0$.
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.fundamentalFn_mul`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.fundamentalFn_eq_one_or_rpow`:
  multiplicativity $\varphi_X(mn) = \varphi_X(m)\varphi_X(n)$ and the power-law dichotomy for
  tensor-stable symmetric sequence spaces.
* `PaperLib.SequenceSpace.isBanach_l2InfAvgSymmetricSpace`,
  `PaperLib.SequenceSpace.not_isTensorStable_l2InfAvgSymmetricSpace`: refutation of automatic
  tensor stability ($\varphi(4) = 3/2 \neq (\sqrt{2} + 1)^2 / 4 = \varphi(2)^2$).
* `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.prod_mem`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.qnorm_prod`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.plucker_mem`,
  `PaperLib.SequenceSpace.SymmetricSequenceSpace.IsTensorStable.qnorm_plucker_le`: $n$-fold
  coordinate tensor stability for $n \ge 1$ and the $n!$ Plücker coordinate bound along any
  bijection `ℕ ≃ Set.powersetCard ℕ n`.

## References

* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977.
  DOI: 10.1007/978-3-642-66557-8.
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002.
  DOI: 10.1007/978-1-4471-3903-4.
* A. Defant and K. Floret, *Tensor Norms and Operator Ideals*, North-Holland, 1993.
  DOI: 10.1016/s0304-0208(08)x7019-7.
* B. R. Gelbaum and J. Gil de Lamadrid, *Bases of tensor products of Banach spaces*, Pacific J.
  Math. 11 (1961), 1281–1286. DOI: 10.2140/pjm.1961.11.1281.
* D. H. Fremlin, *Tensor products of Banach lattices*, Math. Ann. 211 (1974), 87–101.
  DOI: 10.1007/bf01344164.
* D. J. H. Garling, *On Symmetric Sequence Spaces*, Proc. London Math. Soc. (3) 16 (1966),
  85–106. DOI: 10.1112/plms/s3-16.1.85.
* M. Zippin, *On perfectly homogeneous bases in Banach spaces*, Israel J. Math. 4 (1966),
  265–272. DOI: 10.1007/bf02771642.
* P. Erdős, *On the Distribution Function of Additive Functions*, Ann. of Math. (2) 47 (1946),
  1–20. DOI: 10.2307/1969031.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.SequenceSpace

universe u

/-! ### Section 1: Isometric coordinate tensor stability and bijection independence -/

namespace SymmetricSequenceSpace

section TensorStableDefs

variable {𝕜 : Type u} [RCLike 𝕜]

/-- A symmetric sequence space `X` is **isometrically tensor-stable** if for every bijection
`ψ : ℕ ≃ ℕ × ℕ` and all `x, y ∈ X.submodule`, the coordinate tensor product
`k ↦ x (ψ k).1 * y (ψ k).2` belongs to `X.submodule` with `X.qnorm` equal to
`X.qnorm x * X.qnorm y`. -/
def IsTensorStable (X : SymmetricSequenceSpace 𝕜) : Prop :=
  ∀ (ψ : ℕ ≃ ℕ × ℕ) (x y : X.submodule),
    ∃ hmem : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ X.submodule,
      X.qnorm ⟨_, hmem⟩ = X.qnorm x * X.qnorm y

theorem isTensorStable_def (X : SymmetricSequenceSpace 𝕜) :
    X.IsTensorStable ↔
      ∀ (ψ : ℕ ≃ ℕ × ℕ) (x y : X.submodule),
        ∃ hmem : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ X.submodule,
          X.qnorm ⟨_, hmem⟩ = X.qnorm x * X.qnorm y :=
  Iff.rfl

theorem isTensorStable_iff (X : SymmetricSequenceSpace 𝕜) :
    X.IsTensorStable ↔
      ∀ (ψ : ℕ ≃ ℕ × ℕ) (x y : X.submodule),
        ∃ hmem : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ X.submodule,
          X.qnorm ⟨_, hmem⟩ = X.qnorm x * X.qnorm y :=
  Iff.rfl

/-- Membership component of `SymmetricSequenceSpace.IsTensorStable`. -/
theorem IsTensorStable.mul_mem {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    (ψ : ℕ ≃ ℕ × ℕ) (x y : X.submodule) :
    (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ X.submodule :=
  (hX ψ x y).choose

/-- Isometric crossnorm identity of `SymmetricSequenceSpace.IsTensorStable`. -/
@[simp]
theorem IsTensorStable.qnorm_mul {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    (ψ : ℕ ≃ ℕ × ℕ) (x y : X.submodule) :
    X.qnorm ⟨fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2, hX.mul_mem ψ x y⟩ =
      X.qnorm x * X.qnorm y :=
  (hX ψ x y).choose_spec

/-- By permutation invariance of `X`, checking the tensor-stability condition at a single bijection
`ψ : ℕ ≃ ℕ × ℕ` is equivalent to `X.IsTensorStable` across all bijections `ℕ ≃ ℕ × ℕ`. -/
theorem isTensorStable_iff_of_equiv (X : SymmetricSequenceSpace 𝕜) (ψ : ℕ ≃ ℕ × ℕ) :
    X.IsTensorStable ↔
      ∀ x y : X.submodule,
        ∃ hmem : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ X.submodule,
          X.qnorm ⟨_, hmem⟩ = X.qnorm x * X.qnorm y := by
  refine ⟨fun hX x y ↦ hX ψ x y, fun hψ ψ' x y ↦ ?_⟩
  obtain ⟨hmem₀, hq₀⟩ := hψ x y
  let σ : Equiv.Perm ℕ := ψ'.trans ψ.symm
  let z₀ : X.submodule := ⟨fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2, hmem₀⟩
  have h_eq : (fun k ↦ (x : ℕ → 𝕜) (ψ' k).1 * (y : ℕ → 𝕜) (ψ' k).2) =
      fun k ↦ (z₀ : ℕ → 𝕜) (σ k) := by
    ext k
    simp [z₀, σ]
  refine ⟨h_eq ▸ X.perm_mem z₀ σ, ?_⟩
  have hsub : (⟨fun k ↦ (x : ℕ → 𝕜) (ψ' k).1 * (y : ℕ → 𝕜) (ψ' k).2,
      h_eq ▸ X.perm_mem z₀ σ⟩ : X.submodule) =
      ⟨fun k ↦ (z₀ : ℕ → 𝕜) (σ k), X.perm_mem z₀ σ⟩ :=
    Subtype.ext h_eq
  rw [hsub, X.qnorm_perm, hq₀]

/-- Specialization of `isTensorStable_iff_of_equiv` to Cantor's pairing bijection
`Nat.pairEquiv.symm : ℕ ≃ ℕ × ℕ`. -/
theorem isTensorStable_iff_pairEquiv (X : SymmetricSequenceSpace 𝕜) :
    X.IsTensorStable ↔
      ∀ x y : X.submodule,
        ∃ hmem : (fun k ↦ (x : ℕ → 𝕜) (Nat.pairEquiv.symm k).1 *
            (y : ℕ → 𝕜) (Nat.pairEquiv.symm k).2) ∈ X.submodule,
          X.qnorm ⟨_, hmem⟩ = X.qnorm x * X.qnorm y :=
  X.isTensorStable_iff_of_equiv Nat.pairEquiv.symm

end TensorStableDefs

end SymmetricSequenceSpace

/-! ### Section 2: Tensor stability of the classical models (`ℓ^p`, `ℓ^∞`, `c_0`) -/

section ClassicalTensorStable

/-- For every $0 < p < \infty$, the classical sequence space `lpSymmetricSpace 𝕜 p hp` is
isometrically tensor-stable. -/
theorem isTensorStable_lpSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] (p : ℝ) (hp : 0 < p) :
    (lpSymmetricSpace 𝕜 p hp).IsTensorStable := by
  intro ψ x y
  have hpto : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  have hx_mem : Memℓp (x : ℕ → 𝕜) (ENNReal.ofReal p) := (mem_lpSymmetricSpace_iff hp).1 x.2
  have hy_mem : Memℓp (y : ℕ → 𝕜) (ENNReal.ofReal p) := (mem_lpSymmetricSpace_iff hp).1 y.2
  have hx_sum : Summable (fun i : ℕ ↦ ‖(x : ℕ → 𝕜) i‖ ^ p) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hx_mem.summable hpto
  have hy_sum : Summable (fun j : ℕ ↦ ‖(y : ℕ → 𝕜) j‖ ^ p) := by
    simpa [ENNReal.toReal_ofReal hp.le] using hy_mem.summable hpto
  have hprod_sum : Summable (fun ij : ℕ × ℕ ↦ ‖(x : ℕ → 𝕜) ij.1‖ ^ p * ‖(y : ℕ → 𝕜) ij.2‖ ^ p) :=
    hx_sum.mul_of_nonneg hy_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hterm : ∀ k : ℕ,
      ‖(x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2‖ ^ p =
        ‖(x : ℕ → 𝕜) (ψ k).1‖ ^ p * ‖(y : ℕ → 𝕜) (ψ k).2‖ ^ p := fun k ↦ by
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hcomp_sum : Summable (fun k : ℕ ↦ ‖(x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2‖ ^ p) := by
    simp_rw [hterm]
    exact ψ.summable_iff.2 hprod_sum
  have hmem : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈
      (lpSymmetricSpace 𝕜 p hp).submodule := by
    rw [mem_lpSymmetricSpace_iff, memℓp_gen_iff hpto]
    simpa [ENNReal.toReal_ofReal hp.le] using hcomp_sum
  refine ⟨hmem, ?_⟩
  simp only [lpSymmetricSpace_qnorm_apply]
  have htsum : (∑' k : ℕ, ‖(x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2‖ ^ p) =
      (∑' i : ℕ, ‖(x : ℕ → 𝕜) i‖ ^ p) * (∑' j : ℕ, ‖(y : ℕ → 𝕜) j‖ ^ p) := by
    simp_rw [hterm]
    rw [ψ.tsum_eq (fun ij : ℕ × ℕ ↦ ‖(x : ℕ → 𝕜) ij.1‖ ^ p * ‖(y : ℕ → 𝕜) ij.2‖ ^ p)]
    exact (hx_sum.tsum_mul_tsum hy_sum hprod_sum).symm
  rw [htsum, Real.mul_rpow (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)]

/-- Exact supremum crossnorm helper for `ℓ^∞` and `c_0`: under any bijection `ψ : ℕ ≃ ℕ × ℕ`,
the `ℓ^∞` norm of `k ↦ x (ψ k).1 * y (ψ k).2` equals `‖x‖_∞ * ‖y‖_∞`. -/
private theorem lp_infty_tensor_norm {𝕜 : Type u} [RCLike 𝕜] (ψ : ℕ ≃ ℕ × ℕ)
    (x y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Memℓp (fun k : ℕ ↦ x (ψ k).1 * y (ψ k).2) ∞ ∧
      (⨆ k : ℕ, ‖x (ψ k).1 * y (ψ k).2‖) = (⨆ k : ℕ, ‖x k‖) * (⨆ k : ℕ, ‖y k‖) := by
  have hle_pt : ∀ k : ℕ, ‖x (ψ k).1 * y (ψ k).2‖ ≤ ‖x‖ * ‖y‖ := fun k ↦ by
    rw [norm_mul]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero x (ψ k).1)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y (ψ k).2) (norm_nonneg _) (norm_nonneg _)
  have hmem : Memℓp (fun k : ℕ ↦ x (ψ k).1 * y (ψ k).2) ∞ :=
    memℓp_infty ⟨‖x‖ * ‖y‖, by rintro _ ⟨k, rfl⟩; exact hle_pt k⟩
  let z : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨_, hmem⟩
  refine ⟨hmem, ?_⟩
  change ‖z‖ = ‖x‖ * ‖y‖
  refine le_antisymm (lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg x) (norm_nonneg y)) hle_pt)
    ?_
  have hij : ∀ i j : ℕ, ‖x i‖ * ‖y j‖ ≤ ‖z‖ := by
    intro i j
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero z (ψ.symm (i, j))
    simpa [z, norm_mul] using h
  have hj_bound : ∀ j : ℕ, ‖x‖ * ‖y j‖ ≤ ‖z‖ := by
    intro j
    rcases eq_or_lt_of_le (norm_nonneg (y j)) with hy0 | hypos
    · simp [← hy0]
    · rw [← le_div_iff₀ hypos]
      exact lp.norm_le_of_forall_le (div_nonneg (norm_nonneg z) hypos.le) fun i ↦
        (le_div_iff₀ hypos).2 (hij i j)
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · rw [mul_comm, ← le_div_iff₀ hxpos]
    exact lp.norm_le_of_forall_le (div_nonneg (norm_nonneg z) hxpos.le) fun j ↦
      (le_div_iff₀ hxpos).2 (by simpa [mul_comm] using hj_bound j)

/-- `lInftySymmetricSpace 𝕜` ($\ell^\infty(\mathbb{N}, \mathbb{K})$) is isometrically
tensor-stable. -/
theorem isTensorStable_lInftySymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    (lInftySymmetricSpace 𝕜).IsTensorStable := by
  intro ψ x y
  have hx : Memℓp (x : ℕ → 𝕜) ∞ := mem_lInftySymmetricSpace_iff.1 x.2
  have hy : Memℓp (y : ℕ → 𝕜) ∞ := mem_lInftySymmetricSpace_iff.1 y.2
  obtain ⟨hmem, hnorm⟩ := lp_infty_tensor_norm ψ ⟨x.1, hx⟩ ⟨y.1, hy⟩
  refine ⟨mem_lInftySymmetricSpace_iff.2 hmem, ?_⟩
  simpa only [lInftySymmetricSpace_qnorm_apply] using hnorm

/-- `c0SymmetricSpace 𝕜` ($c_0(\mathbb{N}, \mathbb{K})$) is isometrically tensor-stable. -/
theorem isTensorStable_c0SymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    (c0SymmetricSpace 𝕜).IsTensorStable := by
  intro ψ x y
  have hx_c0 : Tendsto (x : ℕ → 𝕜) cofinite (𝓝 0) := mem_c0SymmetricSpace_iff.1 x.2
  have hy_c0 : Tendsto (y : ℕ → 𝕜) cofinite (𝓝 0) := mem_c0SymmetricSpace_iff.1 y.2
  let xlp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨x.1, memℓp_infty hx_c0.norm.bddAbove_range_of_cofinite⟩
  let ylp : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨y.1, memℓp_infty hy_c0.norm.bddAbove_range_of_cofinite⟩
  obtain ⟨_, hnorm⟩ := lp_infty_tensor_norm ψ xlp ylp
  have hmem : Tendsto (fun k : ℕ ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set Mx : ℝ := max 1 ‖xlp‖
    set My : ℝ := max 1 ‖ylp‖
    have hMx : 0 < Mx := zero_lt_one.trans_le (le_max_left _ _)
    have hMy : 0 < My := zero_lt_one.trans_le (le_max_left _ _)
    have hx_fin : { i : ℕ | ε / My ≤ ‖(x : ℕ → 𝕜) i‖ }.Finite := by
      have hev := (Metric.tendsto_nhds.1 hx_c0) (ε / My) (div_pos hε hMy)
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun i hi ↦ ?_
      simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt]
      exact hi
    have hy_fin : { j : ℕ | ε / Mx ≤ ‖(y : ℕ → 𝕜) j‖ }.Finite := by
      have hev := (Metric.tendsto_nhds.1 hy_c0) (ε / Mx) (div_pos hε hMx)
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun j hj ↦ ?_
      simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt]
      exact hj
    rw [Filter.eventually_cofinite]
    refine ((hx_fin.prod hy_fin).preimage ψ.injective.injOn).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hk
    have hxi_le : ‖(x : ℕ → 𝕜) (ψ k).1‖ ≤ Mx :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero xlp (ψ k).1).trans (le_max_right _ _)
    have hyj_le : ‖(y : ℕ → 𝕜) (ψ k).2‖ ≤ My :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero ylp (ψ k).2).trans (le_max_right _ _)
    refine ⟨(div_le_iff₀ hMy).2 ?_, (div_le_iff₀ hMx).2 ?_⟩
    · exact hk.trans (mul_le_mul_of_nonneg_left hyj_le (norm_nonneg _))
    · exact hk.trans ((mul_le_mul_of_nonneg_right hxi_le (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine ⟨mem_c0SymmetricSpace_iff.2 hmem, ?_⟩
  simpa only [c0SymmetricSpace_qnorm_apply] using hnorm

end ClassicalTensorStable

/-! ### Section 3: Fundamental-function multiplicativity and Banach counterexample -/

namespace SymmetricSequenceSpace

section FundamentalMultiplicativity

variable {𝕜 : Type u} [RCLike 𝕜] {X : SymmetricSequenceSpace 𝕜}

/-- If `X` is isometrically tensor-stable, then its fundamental function is completely
multiplicative on `ℕ`: `X.fundamentalFn (m * n) = X.fundamentalFn m * X.fundamentalFn n`. -/
theorem IsTensorStable.fundamentalFn_mul (hX : X.IsTensorStable) (m n : ℕ) :
    X.fundamentalFn (m * n) = X.fundamentalFn m * X.fundamentalFn n := by
  let ψ : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let xm : X.submodule :=
    ⟨(Finset.range m : Set ℕ).indicator 1, X.indicator_finset_mem (Finset.range m) 1⟩
  let yn : X.submodule :=
    ⟨(Finset.range n : Set ℕ).indicator 1, X.indicator_finset_mem (Finset.range n) 1⟩
  let s : Finset ℕ := (Finset.range m ×ˢ Finset.range n).map ψ.symm.toEmbedding
  have hs_card : s.card = m * n := by
    simp [s]
  have h_eq : (fun k ↦ (xm : ℕ → 𝕜) (ψ k).1 * (yn : ℕ → 𝕜) (ψ k).2) =
      (s : Set ℕ).indicator (1 : ℕ → 𝕜) := by
    ext k
    have hmem_s : k ∈ (s : Set ℕ) ↔ (ψ k).1 ∈ Finset.range m ∧ (ψ k).2 ∈ Finset.range n := by
      simp only [Finset.mem_coe, s, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding]
      refine ⟨?_, fun h ↦ ⟨ψ k, h, ψ.symm_apply_apply k⟩⟩
      rintro ⟨p, hp, rfl⟩
      simpa using hp
    by_cases hk : k ∈ (s : Set ℕ)
    · obtain ⟨h1, h2⟩ := hmem_s.1 hk
      have h1' : (ψ k).1 < m := Finset.mem_range.1 h1
      have h2' : (ψ k).2 < n := Finset.mem_range.1 h2
      simp [xm, yn, hk, h1', h2']
    · simp only [Set.indicator_of_notMem hk]
      rw [hmem_s, not_and_or] at hk
      rcases hk with h1 | h2
      · have h1' : ¬ (ψ k).1 < m := by simpa [Finset.mem_range] using h1
        simp [xm, h1']
      · have h2' : ¬ (ψ k).2 < n := by simpa [Finset.mem_range] using h2
        simp [yn, h2']
  have hq := hX.qnorm_mul ψ xm yn
  have hsub : (⟨fun k ↦ (xm : ℕ → 𝕜) (ψ k).1 * (yn : ℕ → 𝕜) (ψ k).2,
      hX.mul_mem ψ xm yn⟩ : X.submodule) =
      ⟨(s : Set ℕ).indicator 1, X.indicator_finset_mem s 1⟩ :=
    Subtype.ext h_eq
  rw [hsub, X.qnorm_indicator_finset_eq_fundamentalFn, hs_card,
    ← X.fundamentalFn_def m, ← X.fundamentalFn_def n] at hq
  exact hq

/-- **Fundamental-function dichotomy for tensor-stable symmetric sequence spaces**: if `X` is
isometrically tensor-stable, then either `X.fundamentalFn m = 1` for all `m ≥ 1`, or there exists
`p > 0` such that `X.fundamentalFn m = m ^ (1 / p)` for all `m ≥ 1`. -/
theorem IsTensorStable.fundamentalFn_eq_one_or_rpow (hX : X.IsTensorStable) :
    (∀ m : ℕ, 1 ≤ m → X.fundamentalFn m = 1) ∨
      ∃ p : ℝ, 0 < p ∧ ∀ m : ℕ, 1 ≤ m → X.fundamentalFn m = (m : ℝ) ^ (1 / p) :=
  erdos_monotone_multiplicative X.fundamentalFn_one
    (fun _ hmn ↦ X.fundamentalFn_mono hmn)
    (fun m n _ _ ↦ hX.fundamentalFn_mul m n)

end FundamentalMultiplicativity

end SymmetricSequenceSpace

section NegativeBenchmark

/-- Embedding `(lpSymmetricSpace 𝕜 2 zero_lt_two).submodule` into
`(lInftySymmetricSpace 𝕜).submodule`. -/
private theorem mem_lInfty_of_mem_l2Sub {𝕜 : Type u} [RCLike 𝕜]
    (x : (lpSymmetricSpace 𝕜 2 zero_lt_two).submodule) :
    (x : ℕ → 𝕜) ∈ (lInftySymmetricSpace 𝕜).submodule :=
  mem_lInftySymmetricSpace_iff.2
    (((mem_lpSymmetricSpace_iff zero_lt_two).1 x.2).of_exponent_ge le_top)

/-- Symmetric Banach sequence space on $\ell^2(\mathbb{N}, \mathbb{K})$ equipped with the averaged
norm $(\|x\|_2 + \|x\|_\infty) / 2$. This serves as a Banach counterexample showing that symmetric
Banach sequence spaces need not be tensor-stable. -/
noncomputable def l2InfAvgSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    SymmetricSequenceSpace 𝕜 where
  submodule := (lpSymmetricSpace 𝕜 2 zero_lt_two).submodule
  qnorm x :=
    ((lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm x +
      (lInftySymmetricSpace 𝕜).qnorm ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩) / 2
  quasiConst := 1
  one_le_quasiConst := le_rfl
  qnorm_nonneg x :=
    div_nonneg (add_nonneg ((lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_nonneg x)
      ((lInftySymmetricSpace 𝕜).qnorm_nonneg _)) zero_le_two
  qnorm_eq_zero_iff x := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    have h1 := (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_nonneg x
    have h2 := (lInftySymmetricSpace 𝕜).qnorm_nonneg ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩
    exact ((lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_eq_zero_iff x).1 (by linarith)
  qnorm_smul c x := by
    have h1 := (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_smul c x
    have h2 := (lInftySymmetricSpace 𝕜).qnorm_smul c ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩
    have hsub : (⟨(c • x).1, mem_lInfty_of_mem_l2Sub (c • x)⟩ :
        (lInftySymmetricSpace 𝕜).submodule) = c • ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ := rfl
    rw [h1, hsub, h2]; ring
  qnorm_add_le x y := by
    have h1 := ((lpSymmetricSpace 𝕜 2 zero_lt_two).isBanach_iff.1
      (isBanach_lpSymmetricSpace 𝕜 zero_lt_two one_le_two)) x y
    have h2 := ((lInftySymmetricSpace 𝕜).isBanach_iff.1 (isBanach_lInftySymmetricSpace 𝕜))
      ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ ⟨y.1, mem_lInfty_of_mem_l2Sub y⟩
    have hsub : (⟨(x + y).1, mem_lInfty_of_mem_l2Sub (x + y)⟩ :
        (lInftySymmetricSpace 𝕜).submodule) =
        ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ + ⟨y.1, mem_lInfty_of_mem_l2Sub y⟩ := rfl
    rw [hsub, one_mul]; linarith
  solid_mem {x y} hy := (lpSymmetricSpace 𝕜 2 zero_lt_two).solid_mem hy
  qnorm_mono {x y} hxy := by
    have h1 := (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_mono hxy
    have h2 := (lInftySymmetricSpace 𝕜).qnorm_mono
      (x := ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩) (y := ⟨y.1, mem_lInfty_of_mem_l2Sub y⟩) hxy
    linarith
  perm_mem x σ := (lpSymmetricSpace 𝕜 2 zero_lt_two).perm_mem x σ
  qnorm_perm x σ := by
    have h1 := (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_perm x σ
    have h2 := (lInftySymmetricSpace 𝕜).qnorm_perm ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ σ
    dsimp only; rw [h1]; congr 2
  single_mem k := (lpSymmetricSpace 𝕜 2 zero_lt_two).single_mem k
  qnorm_single_zero := by
    have h1 := (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm_single_zero
    have h2 := (lInftySymmetricSpace 𝕜).qnorm_single_zero
    have hsub : (⟨Pi.single 0 1,
        mem_lInfty_of_mem_l2Sub ⟨Pi.single 0 1, (lpSymmetricSpace 𝕜 2 zero_lt_two).single_mem 0⟩⟩ :
        (lInftySymmetricSpace 𝕜).submodule) =
        ⟨Pi.single 0 1, (lInftySymmetricSpace 𝕜).single_mem 0⟩ := rfl
    dsimp only; rw [h1, hsub, h2]; norm_num
  complete u hu := by
    let X2 := lpSymmetricSpace 𝕜 2 zero_lt_two
    let Xinf := lInftySymmetricSpace 𝕜
    have h_dom : ∀ z : X2.submodule,
        Xinf.qnorm ⟨z.1, mem_lInfty_of_mem_l2Sub z⟩ ≤ X2.qnorm z := fun z ↦ by
      rw [lInftySymmetricSpace_qnorm_apply]
      exact lp.norm_le_of_forall_le (E := fun _ : ℕ ↦ 𝕜)
        (f := ⟨z.1, mem_lInftySymmetricSpace_iff.1 (mem_lInfty_of_mem_l2Sub z)⟩)
        (X2.qnorm_nonneg z) fun k ↦ X2.norm_apply_le_qnorm z k
    have hu2 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, X2.qnorm (u m - u n) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt := hN m hm n hn
      have hnonneg := Xinf.qnorm_nonneg ⟨(u m - u n).1, mem_lInfty_of_mem_l2Sub (u m - u n)⟩
      linarith
    obtain ⟨x, hx⟩ := X2.complete u hu2
    refine ⟨x, squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hx⟩
    · exact div_nonneg (add_nonneg (X2.qnorm_nonneg _) (Xinf.qnorm_nonneg _)) zero_le_two
    · have hle := h_dom (u n - x)
      linarith

@[simp, grind =]
theorem mem_l2InfAvgSymmetricSpace_iff {𝕜 : Type u} [RCLike 𝕜] {x : ℕ → 𝕜} :
    x ∈ (l2InfAvgSymmetricSpace 𝕜).submodule ↔ Memℓp x (ENNReal.ofReal 2) := by
  change x ∈ (lpSymmetricSpace 𝕜 2 zero_lt_two).submodule ↔ _
  exact mem_lpSymmetricSpace_iff zero_lt_two

@[simp, grind =]
theorem l2InfAvgSymmetricSpace_qnorm_apply {𝕜 : Type u} [RCLike 𝕜]
    (x : (l2InfAvgSymmetricSpace 𝕜).submodule) :
    (l2InfAvgSymmetricSpace 𝕜).qnorm x =
      ((∑' k : ℕ, ‖(x : ℕ → 𝕜) k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) + ⨆ k : ℕ, ‖(x : ℕ → 𝕜) k‖) / 2 := by
  let x₂ : (lpSymmetricSpace 𝕜 2 zero_lt_two).submodule := ⟨x.1, x.2⟩
  change ((lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm x₂ +
      (lInftySymmetricSpace 𝕜).qnorm ⟨x₂.1, mem_lInfty_of_mem_l2Sub x₂⟩) / 2 = _
  rw [lpSymmetricSpace_qnorm_apply, lInftySymmetricSpace_qnorm_apply]

/-- `l2InfAvgSymmetricSpace 𝕜` is a symmetric Banach sequence space (`IsBanach`). -/
theorem isBanach_l2InfAvgSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    (l2InfAvgSymmetricSpace 𝕜).IsBanach :=
  SymmetricSequenceSpace.isBanach_of_quasiConst_eq_one _ rfl

/-- Explicit formula for the fundamental function of `l2InfAvgSymmetricSpace 𝕜`:
`0` at `0` and `(√m + 1) / 2` for `m ≥ 1`. -/
@[simp, grind =]
theorem fundamentalFn_l2InfAvgSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :
    (l2InfAvgSymmetricSpace 𝕜).fundamentalFn m =
      if m = 0 then 0 else (Real.sqrt m + 1) / 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm, SymmetricSequenceSpace.fundamentalFn_def]
    let x : (lpSymmetricSpace 𝕜 2 zero_lt_two).submodule :=
      ⟨(Finset.range m : Set ℕ).indicator 1,
        (lpSymmetricSpace 𝕜 2 zero_lt_two).indicator_finset_mem (Finset.range m) 1⟩
    change ((lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm x +
        (lInftySymmetricSpace 𝕜).qnorm ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩) / 2 = _
    have h2 : (lpSymmetricSpace 𝕜 2 zero_lt_two).qnorm x = Real.sqrt m := by
      rw [← (lpSymmetricSpace 𝕜 2 zero_lt_two).fundamentalFn_def m,
        fundamentalFn_lpSymmetricSpace, ite_eq_right hm, ← Real.sqrt_eq_rpow]
    have hinf : (lInftySymmetricSpace 𝕜).qnorm ⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ = 1 := by
      have hsub : (⟨x.1, mem_lInfty_of_mem_l2Sub x⟩ : (lInftySymmetricSpace 𝕜).submodule) =
          ⟨(Finset.range m : Set ℕ).indicator 1,
            (lInftySymmetricSpace 𝕜).indicator_finset_mem (Finset.range m) 1⟩ := rfl
      rw [hsub, ← (lInftySymmetricSpace 𝕜).fundamentalFn_def m,
        fundamentalFn_lInftySymmetricSpace, ite_eq_right hm]
    rw [h2, hinf]

/-- `l2InfAvgSymmetricSpace 𝕜` is **not** tensor-stable: its fundamental function satisfies
$\varphi(4) = 3/2 \neq (\sqrt{2} + 1)^2 / 4 = \varphi(2)^2$. -/
theorem not_isTensorStable_l2InfAvgSymmetricSpace (𝕜 : Type u) [RCLike 𝕜] :
    ¬ (l2InfAvgSymmetricSpace 𝕜).IsTensorStable := by
  intro hX
  have hmul := hX.fundamentalFn_mul 2 2
  have h2 : (l2InfAvgSymmetricSpace 𝕜).fundamentalFn 2 = (Real.sqrt 2 + 1) / 2 := by
    rw [fundamentalFn_l2InfAvgSymmetricSpace]
    norm_num
  have h4 : (l2InfAvgSymmetricSpace 𝕜).fundamentalFn (2 * 2) = 3 / 2 := by
    rw [show 2 * 2 = 4 from rfl, fundamentalFn_l2InfAvgSymmetricSpace, ite_eq_right (by decide)]
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [Nat.cast_ofNat, hsqrt4]
    norm_num
  rw [h4, h2] at hmul
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqrt_eq : 2 * Real.sqrt 2 = 3 := by linarith
  have h8_eq_9 : (8 : ℝ) = 9 := by
    calc
      (8 : ℝ) = 4 * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq2]; norm_num
      _ = (2 * Real.sqrt 2) * (2 * Real.sqrt 2) := by ring
      _ = 3 * 3 := by rw [hsqrt_eq]
      _ = 9 := by norm_num
  norm_num at h8_eq_9

end NegativeBenchmark

/-! ### Section 4: Iterated tensor powers and Plücker coordinate summability -/

section IteratedTensorAndPlucker

/-- Canonical recursive bijection `ℕ ≃ (Fin n → ℕ)` for any `1 ≤ n`. -/
noncomputable def natEquivPiFin : ∀ {n : ℕ}, 1 ≤ n → (ℕ ≃ (Fin n → ℕ))
  | 0, hn => absurd hn (by omega)
  | 1, _ => (Equiv.funUnique (Fin 1) ℕ).symm
  | m + 2, _ =>
    Nat.pairEquiv.symm.trans <|
      (Equiv.prodCongr (Equiv.refl ℕ) (natEquivPiFin (Nat.succ_pos m))).trans
        (Fin.consEquiv fun _ : Fin (m + 2) ↦ ℕ)

/-- Explicit bijection `ℕ ≃ Set.powersetCard ℕ n` for every `1 ≤ n`, used to reindex Plücker
coordinate sequences over `ℕ`. -/
noncomputable def equivPowersetCardNat {n : ℕ} (hn : 1 ≤ n) :
    ℕ ≃ Set.powersetCard ℕ n := by
  classical
  let embToNat : Set.powersetCard ℕ n → ℕ := fun I ↦
    (natEquivPiFin hn).symm (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm I r)
  have hemb_inj : Function.Injective embToNat := by
    intro I J hIJ
    have hfun : (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm I r) =
        (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm J r) :=
      (natEquivPiFin hn).symm.injective hIJ
    have hord : Set.powersetCard.ofFinEmbEquiv.symm I =
        Set.powersetCard.ofFinEmbEquiv.symm J := by
      ext r
      exact congrFun hfun r
    exact Set.powersetCard.ofFinEmbEquiv.symm.injective hord
  let S : Set ℕ := Set.range embToNat
  have hS_inf : Infinite ↥S := by
    let f : ℕ → Set.powersetCard ℕ n := fun k ↦
      Set.powersetCard.ofFinEmbEquiv
        (OrderEmbedding.ofStrictMono (fun r : Fin n ↦ k + r.1)
          (fun _ _ hab ↦ Nat.add_lt_add_left hab k))
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hsymm := congrArg (fun I ↦ Set.powersetCard.ofFinEmbEquiv.symm I ⟨0, hn⟩) hab
      simp only [f, Equiv.symm_apply_apply] at hsymm
      change a + 0 = b + 0 at hsymm
      omega
    exact Infinite.of_injective (fun k ↦ (⟨embToNat (f k), ⟨f k, rfl⟩⟩ : ↥S)) fun a b hab ↦
      hf_inj (hemb_inj (congrArg Subtype.val hab))
  exact (Nat.Subtype.orderIsoOfNat S).toEquiv.trans (Equiv.ofInjective embToNat hemb_inj).symm

namespace SymmetricSequenceSpace

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **$n$-fold coordinate tensor stability**: for any tensor-stable symmetric sequence space `X`,
any `1 ≤ n`, any bijection `ψ : ℕ ≃ (Fin n → ℕ)`, and any `v : Fin n → X.submodule`, the $n$-fold
coordinate product `k ↦ ∏ r, v r (ψ k r)` belongs to `X.submodule` with `X.qnorm` equal to
`∏ r, X.qnorm (v r)`. -/
theorem IsTensorStable.pi_prod {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ ≃ (Fin n → ℕ)) (v : Fin n → X.submodule) :
    ∃ hmem : (fun k : ℕ ↦ ∏ r : Fin n, (v r : ℕ → 𝕜) (ψ k r)) ∈ X.submodule,
      X.qnorm ⟨_, hmem⟩ = ∏ r : Fin n, X.qnorm (v r) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let σ : Equiv.Perm ℕ := ψ.trans (Equiv.funUnique (Fin 1) ℕ)
    have h_eq : (fun k : ℕ ↦ ∏ r : Fin 1, (v r : ℕ → 𝕜) (ψ k r)) =
        fun k : ℕ ↦ (v 0 : ℕ → 𝕜) (σ k) := by
      ext k
      simp [σ]
    refine ⟨h_eq ▸ X.perm_mem (v 0) σ, ?_⟩
    have hsub : (⟨fun k : ℕ ↦ ∏ r : Fin 1, (v r : ℕ → 𝕜) (ψ k r),
        h_eq ▸ X.perm_mem (v 0) σ⟩ : X.submodule) =
        ⟨fun k : ℕ ↦ (v 0 : ℕ → 𝕜) (σ k), X.perm_mem (v 0) σ⟩ :=
      Subtype.ext h_eq
    rw [hsub, X.qnorm_perm]
    simp
  | succ m hm ih =>
    let ψm : ℕ ≃ (Fin m → ℕ) := natEquivPiFin hm
    obtain ⟨hmem_tail, hq_tail⟩ := ih ψm (Fin.tail v)
    let yTail : X.submodule :=
      ⟨fun j : ℕ ↦ ∏ r : Fin m, (Fin.tail v r : ℕ → 𝕜) (ψm j r), hmem_tail⟩
    let Φ : ℕ ≃ ℕ × ℕ :=
      ψ.trans <|
        (Fin.consEquiv fun _ : Fin (m + 1) ↦ ℕ).symm.trans
          (Equiv.prodCongr (Equiv.refl ℕ) ψm.symm)
    obtain ⟨hmem_all, hq_all⟩ := hX Φ (v 0) yTail
    have h_eq : (fun k : ℕ ↦ ∏ r : Fin (m + 1), (v r : ℕ → 𝕜) (ψ k r)) =
        fun k : ℕ ↦ (v 0 : ℕ → 𝕜) (Φ k).1 * (yTail : ℕ → 𝕜) (Φ k).2 := by
      ext k
      rw [Fin.prod_univ_succ]
      have h1 : (Φ k).1 = ψ k 0 := rfl
      have h2 : ψm (Φ k).2 = Fin.tail (ψ k) := ψm.apply_symm_apply (Fin.tail (ψ k))
      rw [h1]
      congr 1
      dsimp only [yTail]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [h2]
      rfl
    refine ⟨h_eq ▸ hmem_all, ?_⟩
    have hsub : (⟨fun k : ℕ ↦ ∏ r : Fin (m + 1), (v r : ℕ → 𝕜) (ψ k r),
        h_eq ▸ hmem_all⟩ : X.submodule) =
        ⟨fun k : ℕ ↦ (v 0 : ℕ → 𝕜) (Φ k).1 * (yTail : ℕ → 𝕜) (Φ k).2, hmem_all⟩ :=
      Subtype.ext h_eq
    rw [hsub, hq_all]
    dsimp only [yTail]
    rw [hq_tail, Fin.prod_univ_succ]
    rfl

/-- Membership projection for $n$-fold coordinate tensor products (`1 ≤ n`). -/
theorem IsTensorStable.prod_mem {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ ≃ (Fin n → ℕ)) (v : Fin n → X.submodule) :
    (fun k : ℕ ↦ ∏ r : Fin n, (v r : ℕ → 𝕜) (ψ k r)) ∈ X.submodule :=
  (hX.pi_prod hn ψ v).choose

/-- Exact crossnorm identity for $n$-fold coordinate tensor products (`1 ≤ n`). -/
@[simp]
theorem IsTensorStable.qnorm_prod {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ ≃ (Fin n → ℕ)) (v : Fin n → X.submodule) :
    X.qnorm ⟨fun k : ℕ ↦ ∏ r : Fin n, (v r : ℕ → 𝕜) (ψ k r), hX.prod_mem hn ψ v⟩ =
      ∏ r : Fin n, X.qnorm (v r) :=
  (hX.pi_prod hn ψ v).choose_spec

/-- Injectivity of the tuple-encoding map `k ↦ ψ.symm (ofFinEmbEquiv.symm (e k))` for any
bijections `ψ : ℕ ≃ (Fin n → ℕ)` and `e : ℕ ≃ Set.powersetCard ℕ n`. -/
private theorem pluckerReindex_injective {n : ℕ} (ψ : ℕ ≃ (Fin n → ℕ))
    (e : ℕ ≃ Set.powersetCard ℕ n) :
    Function.Injective (fun k ↦ ψ.symm (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm (e k) r)) := by
  intro a b hab
  have hfun := ψ.symm.injective hab
  have hord : Set.powersetCard.ofFinEmbEquiv.symm (e a) =
      Set.powersetCard.ofFinEmbEquiv.symm (e b) := by
    ext r; exact congrFun hfun r
  exact e.injective (Set.powersetCard.ofFinEmbEquiv.symm.injective hord)

/-- **Plücker coordinate membership in tensor-stable symmetric sequence spaces**: for any
tensor-stable `X : SymmetricSequenceSpace 𝕜` (including the quasi-Banach regime), any `1 ≤ n`,
any frame `v : Fin n → X.submodule`, and any bijection `e : ℕ ≃ Set.powersetCard ℕ n`, the
pulled-back Plücker coordinate sequence `k ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k)` belongs
to `X.submodule`. -/
theorem IsTensorStable.plucker_mem {X : SymmetricSequenceSpace 𝕜} (hX : X.IsTensorStable)
    {n : ℕ} (hn : 1 ≤ n) (v : Fin n → X.submodule) (e : ℕ ≃ Set.powersetCard ℕ n) :
    (fun k : ℕ ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k)) ∈ X.submodule := by
  let ψ : ℕ ≃ (Fin n → ℕ) := natEquivPiFin hn
  let ι : ℕ → ℕ := fun k ↦ ψ.symm (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm (e k) r)
  have hι : Function.Injective ι := pluckerReindex_injective ψ e
  have hterm_mem : ∀ σ : Equiv.Perm (Fin n),
      (fun k : ℕ ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        ∏ r : Fin n, (v (σ r) : ℕ → 𝕜) (Set.powersetCard.ofFinEmbEquiv.symm (e k) r)) ∈
        X.submodule := fun σ ↦ by
    let zσ : X.submodule :=
      ⟨fun m : ℕ ↦ ∏ r : Fin n, (v (σ r) : ℕ → 𝕜) (ψ m r), hX.prod_mem hn ψ (fun r ↦ v (σ r))⟩
    have h_eq : (fun k : ℕ ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          ∏ r : Fin n, (v (σ r) : ℕ → 𝕜) (Set.powersetCard.ofFinEmbEquiv.symm (e k) r)) =
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) • (fun k : ℕ ↦ (zσ : ℕ → 𝕜) (ι k)) := by
      ext k; simp [zσ, ι, ψ.apply_symm_apply]
    exact h_eq ▸ X.submodule.smul_mem _ (X.comp_injective_mem zσ hι)
  have hdet_eq : (fun k : ℕ ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k)) =
      ∑ σ : Equiv.Perm (Fin n),
        fun k : ℕ ↦ ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          ∏ r : Fin n, (v (σ r) : ℕ → 𝕜) (Set.powersetCard.ofFinEmbEquiv.symm (e k) r) := by
    ext k
    rw [TauCeti.plucker_apply, Matrix.det_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  exact hdet_eq ▸ X.submodule.sum_mem fun σ _ ↦ hterm_mem σ

/-- **Plücker coordinate norm bound in tensor-stable symmetric Banach sequence spaces**: if `X` is
isometrically tensor-stable and Banach (`X.IsBanach`), then for any `1 ≤ n`, any frame
`v : Fin n → X.submodule`, and any bijection `e : ℕ ≃ Set.powersetCard ℕ n`, the Plücker
coordinate sequence satisfies `X.qnorm (plucker v ∘ e) ≤ n! * ∏ r, X.qnorm (v r)`. -/
theorem IsTensorStable.qnorm_plucker_le {X : SymmetricSequenceSpace 𝕜}
    (hX : X.IsTensorStable) (hB : X.IsBanach) {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → X.submodule) (e : ℕ ≃ Set.powersetCard ℕ n) :
    X.qnorm ⟨fun k : ℕ ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k),
      hX.plucker_mem hn v e⟩ ≤
      (n.factorial : ℝ) * ∏ r : Fin n, X.qnorm (v r) := by
  let ψ : ℕ ≃ (Fin n → ℕ) := natEquivPiFin hn
  let ι : ℕ → ℕ := fun k ↦ ψ.symm (fun r ↦ Set.powersetCard.ofFinEmbEquiv.symm (e k) r)
  have hι : Function.Injective ι := pluckerReindex_injective ψ e
  let zTerm : Equiv.Perm (Fin n) → X.submodule := fun σ ↦
    ⟨fun m : ℕ ↦ ∏ r : Fin n, (v (σ r) : ℕ → 𝕜) (ψ m r), hX.prod_mem hn ψ (fun r ↦ v (σ r))⟩
  let gTerm : Equiv.Perm (Fin n) → X.submodule := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) : 𝕜) •
      ⟨fun k : ℕ ↦ (zTerm σ : ℕ → 𝕜) (ι k), X.comp_injective_mem (zTerm σ) hι⟩
  have hsub_eq : (⟨fun k : ℕ ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k),
        hX.plucker_mem hn v e⟩ : X.submodule) =
      ∑ σ : Equiv.Perm (Fin n), gTerm σ := by
    ext k
    change TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k) =
      (↑(∑ σ : Equiv.Perm (Fin n), gTerm σ) : ℕ → 𝕜) k
    rw [Submodule.coe_sum, Finset.sum_apply, TauCeti.plucker_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    simp [gTerm, zTerm, ι, ψ.apply_symm_apply]
  have hsign_norm : ∀ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    X.qnorm ⟨fun k : ℕ ↦ TauCeti.plucker (fun r ↦ (v r : ℕ → 𝕜)) (e k), hX.plucker_mem hn v e⟩
      = X.qnorm (∑ σ : Equiv.Perm (Fin n), gTerm σ) := by rw [hsub_eq]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), X.qnorm (gTerm σ) := hB.qnorm_sum_le Finset.univ gTerm
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ r : Fin n, X.qnorm (v r) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        dsimp only [gTerm]
        rw [X.qnorm_smul, hsign_norm σ, one_mul]
        calc
          X.qnorm ⟨fun k : ℕ ↦ (zTerm σ : ℕ → 𝕜) (ι k), X.comp_injective_mem (zTerm σ) hι⟩
            ≤ X.qnorm (zTerm σ) := hB.qnorm_comp_injective_le (zTerm σ) hι
          _ = ∏ r : Fin n, X.qnorm (v (σ r)) := hX.qnorm_prod hn ψ (fun r ↦ v (σ r))
          _ = ∏ r : Fin n, X.qnorm (v r) := Equiv.prod_comp σ (fun r ↦ X.qnorm (v r))
    _ = (n.factorial : ℝ) * ∏ r : Fin n, X.qnorm (v r) := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end SymmetricSequenceSpace

end IteratedTensorAndPlucker

/-! ### Section 5: Model isometry and Feldman's Tensor-Stability Converse Conjecture -/

namespace SymmetricSequenceSpace

section ModelIsometry

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Two symmetric sequence spaces `X` and `Y` are **isometric as sequence-space models** if they
have the exact same underlying sequence submodule and identical quasi-norms on all elements. -/
def IsIsometricToModel (X Y : SymmetricSequenceSpace 𝕜) : Prop :=
  X.submodule = Y.submodule ∧
    ∀ (x : X.submodule) (hx : (x : ℕ → 𝕜) ∈ Y.submodule), X.qnorm x = Y.qnorm ⟨x, hx⟩

theorem isIsometricToModel_def (X Y : SymmetricSequenceSpace 𝕜) :
    X.IsIsometricToModel Y ↔
      X.submodule = Y.submodule ∧
        ∀ (x : X.submodule) (hx : (x : ℕ → 𝕜) ∈ Y.submodule), X.qnorm x = Y.qnorm ⟨x, hx⟩ :=
  Iff.rfl

theorem isIsometricToModel_iff (X Y : SymmetricSequenceSpace 𝕜) :
    X.IsIsometricToModel Y ↔
      X.submodule = Y.submodule ∧
        ∀ (x : X.submodule) (hx : (x : ℕ → 𝕜) ∈ Y.submodule), X.qnorm x = Y.qnorm ⟨x, hx⟩ :=
  Iff.rfl

/-- Membership equivalence across `IsIsometricToModel`. -/
theorem IsIsometricToModel.mem_iff {X Y : SymmetricSequenceSpace 𝕜}
    (h : X.IsIsometricToModel Y) {z : ℕ → 𝕜} :
    z ∈ X.submodule ↔ z ∈ Y.submodule := by
  rw [h.1]

/-- Reflexivity of `IsIsometricToModel`. -/
@[refl]
theorem IsIsometricToModel.refl (X : SymmetricSequenceSpace 𝕜) : X.IsIsometricToModel X :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `IsIsometricToModel`. -/
@[symm]
theorem IsIsometricToModel.symm {X Y : SymmetricSequenceSpace 𝕜}
    (h : X.IsIsometricToModel Y) : Y.IsIsometricToModel X :=
  ⟨h.1.symm, fun y hy ↦ (h.2 ⟨y, hy⟩ y.2).symm⟩

/-- Transitivity of `IsIsometricToModel`. -/
theorem IsIsometricToModel.trans {X Y Z : SymmetricSequenceSpace 𝕜}
    (hXY : X.IsIsometricToModel Y) (hYZ : Y.IsIsometricToModel Z) :
    X.IsIsometricToModel Z := by
  refine ⟨hXY.1.trans hYZ.1, fun x hxZ ↦ ?_⟩
  have hxY : (x : ℕ → 𝕜) ∈ Y.submodule := hXY.mem_iff.1 x.2
  exact (hXY.2 x hxY).trans (hYZ.2 ⟨x, hxY⟩ hxZ)

/-- Model-isometric symmetric sequence spaces have identical fundamental functions. -/
theorem IsIsometricToModel.fundamentalFn_eq {X Y : SymmetricSequenceSpace 𝕜}
    (h : X.IsIsometricToModel Y) (m : ℕ) :
    X.fundamentalFn m = Y.fundamentalFn m := by
  rw [fundamentalFn_def, fundamentalFn_def]
  exact h.2 _ _

/-- Model-isometric symmetric sequence spaces share the `IsBanach` property. -/
theorem IsIsometricToModel.isBanach_iff {X Y : SymmetricSequenceSpace 𝕜}
    (h : X.IsIsometricToModel Y) :
    X.IsBanach ↔ Y.IsBanach := by
  have aux : ∀ {A B : SymmetricSequenceSpace 𝕜},
      A.IsIsometricToModel B → A.IsBanach → B.IsBanach := by
    intro A B hAB hA
    rw [SymmetricSequenceSpace.isBanach_iff]
    intro b₁ b₂
    have hb₁ : (b₁ : ℕ → 𝕜) ∈ A.submodule := hAB.mem_iff.2 b₁.2
    have hb₂ : (b₂ : ℕ → 𝕜) ∈ A.submodule := hAB.mem_iff.2 b₂.2
    have hsum : ((b₁ + b₂ : B.submodule) : ℕ → 𝕜) ∈ A.submodule := hAB.mem_iff.2 (b₁ + b₂).2
    rw [← hAB.2 ⟨_, hsum⟩ (b₁ + b₂).2, ← hAB.2 ⟨b₁, hb₁⟩ b₁.2, ← hAB.2 ⟨b₂, hb₂⟩ b₂.2]
    exact (A.isBanach_iff.1 hA) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  exact ⟨aux h, aux h.symm⟩

/-- Model-isometric symmetric sequence spaces share `IsTensorStable`. -/
theorem IsIsometricToModel.isTensorStable_iff {X Y : SymmetricSequenceSpace 𝕜}
    (h : X.IsIsometricToModel Y) :
    X.IsTensorStable ↔ Y.IsTensorStable := by
  have aux : ∀ {A B : SymmetricSequenceSpace 𝕜}, A.IsIsometricToModel B →
      A.IsTensorStable → B.IsTensorStable := by
    intro A B hAB hA ψ x y
    have hxA : (x : ℕ → 𝕜) ∈ A.submodule := hAB.mem_iff.2 x.2
    have hyA : (y : ℕ → 𝕜) ∈ A.submodule := hAB.mem_iff.2 y.2
    obtain ⟨hmemA, hqA⟩ := hA ψ ⟨x, hxA⟩ ⟨y, hyA⟩
    have hmemB : (fun k ↦ (x : ℕ → 𝕜) (ψ k).1 * (y : ℕ → 𝕜) (ψ k).2) ∈ B.submodule :=
      hAB.mem_iff.1 hmemA
    refine ⟨hmemB, ?_⟩
    rw [← hAB.2 ⟨_, hmemA⟩ hmemB, hqA, hAB.2 ⟨x, hxA⟩ x.2, hAB.2 ⟨y, hyA⟩ y.2]
  exact ⟨aux h, aux h.symm⟩

end ModelIsometry

end SymmetricSequenceSpace

section ConjectureAndConsequences

/-- Unconditional converse direction of Feldman's Tensor-Stability Conjecture: every symmetric
sequence space model-isometric to $\ell^p$ ($0 < p < \infty$), $\ell^\infty$, or $c_0$ is
isometrically tensor-stable. -/
theorem isTensorStable_of_isIsometricToModel_canonical {𝕜 : Type u} [RCLike 𝕜]
    (X : SymmetricSequenceSpace 𝕜)
    (h : (∃ (p : ℝ) (hp : 0 < p), X.IsIsometricToModel (lpSymmetricSpace 𝕜 p hp)) ∨
      X.IsIsometricToModel (lInftySymmetricSpace 𝕜) ∨
      X.IsIsometricToModel (c0SymmetricSpace 𝕜)) :
    X.IsTensorStable := by
  rcases h with ⟨p, hp, hpX⟩ | hInf | hc0
  · exact hpX.isTensorStable_iff.2 (isTensorStable_lpSymmetricSpace 𝕜 p hp)
  · exact hInf.isTensorStable_iff.2 (isTensorStable_lInftySymmetricSpace 𝕜)
  · exact hc0.isTensorStable_iff.2 (isTensorStable_c0SymmetricSpace 𝕜)

/-- Pairwise non-isometry between $c_0(\mathbb{N}, \mathbb{K})$ and
$\ell^\infty(\mathbb{N}, \mathbb{K})$. -/
theorem not_isIsometricToModel_c0_lInfty (𝕜 : Type u) [RCLike 𝕜] :
    ¬ (c0SymmetricSpace 𝕜).IsIsometricToModel (lInftySymmetricSpace 𝕜) := by
  intro h
  obtain ⟨hmem_inf, hnot_c0⟩ := constOne_mem_lInfty_and_notMem_c0 𝕜
  exact hnot_c0 (h.mem_iff.2 hmem_inf)

/-- Two $\ell^p$ symmetric sequence spaces ($0 < p, q < \infty$) are model-isometric if and only if
$p = q$. -/
theorem isIsometricToModel_lpSymmetricSpace_iff (𝕜 : Type u) [RCLike 𝕜]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (lpSymmetricSpace 𝕜 p hp).IsIsometricToModel (lpSymmetricSpace 𝕜 q hq) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hf := h.fundamentalFn_eq 2
  simp only [fundamentalFn_lpSymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat] at hf
  have hlog := congrArg Real.log hf
  rw [Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two] at hlog
  have hinv : p⁻¹ = q⁻¹ := by
    simpa [one_div] using mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hlog
  exact inv_inj.1 hinv

/-- **Feldman's Tensor-Stability Converse Conjecture** for a scalar field `𝕜` (`[RCLike 𝕜]`):
a symmetric sequence space `X` over `𝕜` is isometrically tensor-stable if and only if `X` is
model-isometric to `lpSymmetricSpace 𝕜 p hp` for some `0 < p < ∞`, to `lInftySymmetricSpace 𝕜`,
or to `c0SymmetricSpace 𝕜`. -/
def TensorStabilityConjectureFor (𝕜 : Type u) [RCLike 𝕜] : Prop :=
  ∀ X : SymmetricSequenceSpace 𝕜,
    X.IsTensorStable ↔
      (∃ (p : ℝ) (hp : 0 < p), X.IsIsometricToModel (lpSymmetricSpace 𝕜 p hp)) ∨
        X.IsIsometricToModel (lInftySymmetricSpace 𝕜) ∨
        X.IsIsometricToModel (c0SymmetricSpace 𝕜)

theorem tensorStabilityConjectureFor_def (𝕜 : Type u) [RCLike 𝕜] :
    TensorStabilityConjectureFor 𝕜 ↔
      ∀ X : SymmetricSequenceSpace 𝕜,
        X.IsTensorStable ↔
          (∃ (p : ℝ) (hp : 0 < p), X.IsIsometricToModel (lpSymmetricSpace 𝕜 p hp)) ∨
            X.IsIsometricToModel (lInftySymmetricSpace 𝕜) ∨
            X.IsIsometricToModel (c0SymmetricSpace 𝕜) :=
  Iff.rfl

theorem tensorStabilityConjectureFor_iff (𝕜 : Type u) [RCLike 𝕜] :
    TensorStabilityConjectureFor 𝕜 ↔
      ∀ X : SymmetricSequenceSpace 𝕜,
        X.IsTensorStable ↔
          (∃ (p : ℝ) (hp : 0 < p), X.IsIsometricToModel (lpSymmetricSpace 𝕜 p hp)) ∨
            X.IsIsometricToModel (lInftySymmetricSpace 𝕜) ∨
            X.IsIsometricToModel (c0SymmetricSpace 𝕜) :=
  Iff.rfl

/-- **Feldman's Tensor-Stability Converse Conjecture** quantified universally over all scalar
fields `𝕜 : Type u` satisfying `[RCLike 𝕜]`. -/
def TensorStabilityConjecture : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜], TensorStabilityConjectureFor 𝕜

theorem tensorStabilityConjecture_def :
    TensorStabilityConjecture.{u} ↔
      ∀ (𝕜 : Type u) [RCLike 𝕜], TensorStabilityConjectureFor 𝕜 :=
  Iff.rfl

theorem tensorStabilityConjecture_iff :
    TensorStabilityConjecture.{u} ↔
      ∀ (𝕜 : Type u) [RCLike 𝕜], TensorStabilityConjectureFor 𝕜 :=
  Iff.rfl

/-- Specialization of `TensorStabilityConjecture` to a given `[RCLike 𝕜]` scalar field. -/
theorem TensorStabilityConjecture.forField {𝕜 : Type u} [RCLike 𝕜]
    (h : TensorStabilityConjecture.{u}) : TensorStabilityConjectureFor 𝕜 :=
  h 𝕜

/-- Conditional classification under `TensorStabilityConjectureFor 𝕜`: if `X` is tensor-stable and
`1 < X.fundamentalFn 2`, then `X` is model-isometric to $\ell^p(\mathbb{N}, \mathbb{K})$ for the
unique exponent `p = log 2 / log (X.fundamentalFn 2) > 0`. -/
theorem isIsometricToModel_lp_of_tensorStabilityConjectureFor {𝕜 : Type u} [RCLike 𝕜]
    (hConj : TensorStabilityConjectureFor 𝕜) (X : SymmetricSequenceSpace 𝕜)
    (hX : X.IsTensorStable) (hφ2 : 1 < X.fundamentalFn 2) :
    X.IsIsometricToModel
      (lpSymmetricSpace 𝕜 (Real.log 2 / Real.log (X.fundamentalFn 2))
        (div_pos (Real.log_pos one_lt_two) (Real.log_pos hφ2))) := by
  rcases (hConj X).1 hX with ⟨p, hp, hpX⟩ | hInf | hc0
  · have hf := hpX.fundamentalFn_eq 2
    simp only [fundamentalFn_lpSymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_ofNat] at hf
    have hp_eq : p = Real.log 2 / Real.log (X.fundamentalFn 2) := by
      have hlog := congrArg Real.log hf
      rw [Real.log_rpow zero_lt_two] at hlog
      have hlog_pos : 0 < Real.log (X.fundamentalFn 2) := Real.log_pos hφ2
      rw [eq_div_iff hlog_pos.ne', hlog, ← mul_assoc, mul_one_div_cancel hp.ne', one_mul]
    subst hp_eq
    exact hpX
  · have hf := hInf.fundamentalFn_eq 2
    simp only [fundamentalFn_lInftySymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte] at hf
    linarith
  · have hf := hc0.fundamentalFn_eq 2
    simp only [fundamentalFn_c0SymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte] at hf
    linarith

/-- Conditional classification under `TensorStabilityConjectureFor 𝕜`: if `X` is tensor-stable,
`X.fundamentalFn 2 = 1`, and the constant-one sequence belongs to `X.submodule`, then `X` is
model-isometric to `lInftySymmetricSpace 𝕜`. -/
theorem isIsometricToModel_lInfty_of_tensorStabilityConjectureFor {𝕜 : Type u} [RCLike 𝕜]
    (hConj : TensorStabilityConjectureFor 𝕜) (X : SymmetricSequenceSpace 𝕜)
    (hX : X.IsTensorStable) (hφ2 : X.fundamentalFn 2 = 1)
    (h1 : (fun _ : ℕ ↦ (1 : 𝕜)) ∈ X.submodule) :
    X.IsIsometricToModel (lInftySymmetricSpace 𝕜) := by
  rcases (hConj X).1 hX with ⟨p, hp, hpX⟩ | hInf | hc0
  · exfalso
    have hf := hpX.fundamentalFn_eq 2
    simp only [fundamentalFn_lpSymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_ofNat, hφ2] at hf
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.one_lt_rpow one_lt_two (one_div_pos.2 hp)
    linarith
  · exact hInf
  · exfalso
    exact (constOne_mem_lInfty_and_notMem_c0 𝕜).2 (hc0.mem_iff.1 h1)

/-- Conditional classification under `TensorStabilityConjectureFor 𝕜`: if `X` is tensor-stable,
`X.fundamentalFn 2 = 1`, and the constant-one sequence does not belong to `X.submodule`, then `X`
is model-isometric to `c0SymmetricSpace 𝕜`. -/
theorem isIsometricToModel_c0_of_tensorStabilityConjectureFor {𝕜 : Type u} [RCLike 𝕜]
    (hConj : TensorStabilityConjectureFor 𝕜) (X : SymmetricSequenceSpace 𝕜)
    (hX : X.IsTensorStable) (hφ2 : X.fundamentalFn 2 = 1)
    (h1 : (fun _ : ℕ ↦ (1 : 𝕜)) ∉ X.submodule) :
    X.IsIsometricToModel (c0SymmetricSpace 𝕜) := by
  rcases (hConj X).1 hX with ⟨p, hp, hpX⟩ | hInf | hc0
  · exfalso
    have hf := hpX.fundamentalFn_eq 2
    simp only [fundamentalFn_lpSymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_ofNat, hφ2] at hf
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.one_lt_rpow one_lt_two (one_div_pos.2 hp)
    linarith
  · exfalso
    exact h1 (hInf.mem_iff.2 (constOne_mem_lInfty_and_notMem_c0 𝕜).1)
  · exact hc0

/-- Conditional automatic subadditivity under `TensorStabilityConjectureFor 𝕜`: any tensor-stable
symmetric sequence space `X` satisfying `X.fundamentalFn 2 ≤ 2` is automatically Banach
(`X.IsBanach`), regardless of its declared `quasiConst`. -/
theorem isBanach_of_tensorStabilityConjectureFor {𝕜 : Type u} [RCLike 𝕜]
    (hConj : TensorStabilityConjectureFor 𝕜) (X : SymmetricSequenceSpace 𝕜)
    (hX : X.IsTensorStable) (hφ2 : X.fundamentalFn 2 ≤ 2) :
    X.IsBanach := by
  rcases (hConj X).1 hX with ⟨p, hp, hpX⟩ | hInf | hc0
  · have hf := hpX.fundamentalFn_eq 2
    simp only [fundamentalFn_lpSymmetricSpace, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_ofNat] at hf
    have hp1 : 1 ≤ p := by
      have hle : (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one, ← hf]
        exact hφ2
      have hdiv : 1 / p ≤ 1 := (Real.rpow_le_rpow_left_iff one_lt_two).1 hle
      exact (div_le_one hp).1 hdiv
    exact hpX.isBanach_iff.2 (isBanach_lpSymmetricSpace 𝕜 hp hp1)
  · exact hInf.isBanach_iff.2 (isBanach_lInftySymmetricSpace 𝕜)
  · exact hc0.isBanach_iff.2 (isBanach_c0SymmetricSpace 𝕜)

end ConjectureAndConsequences

end PaperLib.SequenceSpace
