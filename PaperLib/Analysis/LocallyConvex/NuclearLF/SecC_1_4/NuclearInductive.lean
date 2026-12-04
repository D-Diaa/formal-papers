/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Algebra.DirectSum.Module

import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Countable Locally Convex Direct Sums, Nuclear Inductive Limits, and Non-Strict LF-Spaces

This module develops countable locally convex direct sums, their strict partial-sum presentation
and universal quotient representation of countable locally convex inductive limits, permanence of
nuclearity under countable locally convex direct sums and countable inductive limits, and an
intrinsic concrete non-strict compact inductive limit of Hilbert spaces witnessing that a
Hausdorff quotient of a strict LF-space need not be a strict LF-space.

## Main declarations

- `DirectSum.locallyConvexDirectSumTopology`, `DirectSum.locallyConvexDirectSumTopology_def`:
  the finest locally convex vector topology on `DirectSum ℕ E` making all canonical summand
  inclusions continuous.
- `DirectSum.l1Seminorm`, `DirectSum.l1Seminorm_apply`, `DirectSum.l1Seminorm_lof`,
  `DirectSum.l1Seminorm_comp_lof`, `DirectSum.l1Seminorm_apply_le`,
  `DirectSum.continuous_l1Seminorm`, `DirectSum.le_l1Seminorm_of_comp_le`: the $\ell^1$ direct-sum
  seminorm on `DirectSum ℕ E` and its continuity and domination properties.
- `DirectSum.finPiIncl`, `DirectSum.finPiStep`, `DirectSum.finPiIncl_comp_finPiStep`,
  `DirectSum.finPiIncl_injective`, `DirectSum.finPiIncl_cover`, `DirectSum.finPiStep_isInducing`,
  `DirectSum.finPiStep_isClosed_range`, `DirectSum.locallyConvexDirectSumTopology_eq_finPi`,
  `DirectSum.isFrechetSpace_finPi`: strict finite partial-sum inductive presentation of
  `DirectSum ℕ E`.
- `DirectSum.surjective_toModule_of_cover`, `DirectSum.quotientKerInductiveEquiv`,
  `DirectSum.quotientKerInductiveEquivOfCover`: universal topological quotient presentation of any
  countable locally convex inductive limit by `DirectSum ℕ E`.
- `DirectSum.isNuclearSpace_nat`, `TauCeti.FinalLocallyConvexTopology.isNuclearSpace_nat`,
  `TauCeti.FinalLocallyConvexTopology.isNuclearSpace_nat_of_cover`,
  `DirectSum.nontrivial_infiniteDim_isNuclearSpace`: permanence of `IsNuclearSpace` under
  countable locally convex direct sums and countable inductive limits, with an
  infinite-dimensional witness.
- `weightedDiagShift`, `weightedDiagShift_apply`, `weightedDiagShift_injective`,
  `weightedDiagShift_isCompactOperator`, `not_isInducing_weightedDiagShift`: injective compact
  non-inducing diagonal operator on $\ell^2(\mathbb{N}; \mathbb{K})$.
- `WeightedLp2Inductive`, `WeightedLp2Inductive.incl`, `WeightedLp2Inductive.inductiveTopology`,
  `WeightedLp2Inductive.incl_comp_weightedDiagShift`, `WeightedLp2Inductive.incl_injective`,
  `WeightedLp2Inductive.incl_cover`, `WeightedLp2Inductive.separatingDual`,
  `WeightedLp2Inductive.t2Space`, `WeightedLp2Inductive.isCompact_closure_of_isVonNBounded`,
  `WeightedLp2Inductive.isClosed_ker`, `WeightedLp2Inductive.t2Space_quotient`,
  `WeightedLp2Inductive.quotientEquiv`,
  `WeightedLp2Inductive.not_cover_of_isFrechetSpace_isEmbedding`,
  `WeightedLp2Inductive.not_exists_strictFrechetExhaustion`: concrete Hausdorff compact inductive
  limit of $\ell^2(\mathbb{N}; \mathbb{K})$ realized as a Hausdorff quotient of a strict LF-space
  that admits no countable exhaustion by topologically embedded Fréchet spaces.

## Source correspondence

- Classical locally convex inductive-limit and nuclearity theory (Schaefer, *Topological Vector
  Spaces*, Ch. II, §6–7 & Ch. III, 7.4; Trèves, *Topological Vector Spaces, Distributions and
  Kernels*, Prop. 50.2, Cor. 3):
  - Countable locally convex direct sum, $\ell^1$ direct-sum seminorms, and strict finite
    partial-sum presentation: `DirectSum.locallyConvexDirectSumTopology`,
    `DirectSum.l1Seminorm`, `DirectSum.continuous_l1Seminorm`,
    `DirectSum.le_l1Seminorm_of_comp_le`, `DirectSum.finPiIncl`, `DirectSum.finPiStep`,
    `DirectSum.finPiStep_isInducing`, `DirectSum.finPiStep_isClosed_range`,
    `DirectSum.locallyConvexDirectSumTopology_eq_finPi`, `DirectSum.isFrechetSpace_finPi`.
  - Universal quotient presentation of countable locally convex inductive limits:
    `DirectSum.quotientKerInductiveEquiv`, `DirectSum.quotientKerInductiveEquivOfCover`.
  - Nuclearity of countable locally convex direct sums and countable locally convex inductive
    limits: `DirectSum.isNuclearSpace_nat`,
    `TauCeti.FinalLocallyConvexTopology.isNuclearSpace_nat`,
    `TauCeti.FinalLocallyConvexTopology.isNuclearSpace_nat_of_cover`,
    `DirectSum.nontrivial_infiniteDim_isNuclearSpace`.
  - Concrete non-strict Hausdorff compact inductive limit of Hilbert spaces realized as a
    Hausdorff quotient of a strict LF-space: `weightedDiagShift`,
    `weightedDiagShift_isCompactOperator`, `not_isInducing_weightedDiagShift`,
    `WeightedLp2Inductive`, `WeightedLp2Inductive.inductiveTopology`,
    `WeightedLp2Inductive.separatingDual`, `WeightedLp2Inductive.t2Space`,
    `WeightedLp2Inductive.isCompact_closure_of_isVonNBounded`,
    `WeightedLp2Inductive.quotientEquiv`, `WeightedLp2Inductive.not_exists_strictFrechetExhaustion`.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Countable locally convex direct sum and strict partial-sum presentation -/

namespace DirectSum

section DirectSumTopology

variable (E : ℕ → Type*) [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, TopologicalSpace (E n)]

/-- The **locally convex direct sum topology** on `DirectSum ℕ E`, defined as the finest locally
convex real vector topology making every canonical summand inclusion `DirectSum.lof ℝ ℕ E n`
continuous. -/
@[instance_reducible]
noncomputable def locallyConvexDirectSumTopology : TopologicalSpace (DirectSum ℕ E) :=
  TauCeti.finalLocallyConvexTopology (fun n ↦ DirectSum.lof ℝ ℕ E n)

/-- Definitional unfolding of `DirectSum.locallyConvexDirectSumTopology`. -/
theorem locallyConvexDirectSumTopology_def :
    locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology (fun n ↦ DirectSum.lof ℝ ℕ E n) := rfl

end DirectSumTopology

section L1Seminorm

variable {𝕜 : Type*} [NormedField 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)]

/-- The $\ell^1$ direct-sum seminorm on `DirectSum ℕ E` associated to a family of seminorms
`q : ∀ n : ℕ, Seminorm 𝕜 (E n)`, sending $x$ to $\sum_{n \in \mathrm{supp}(x)} q_n(x_n)$. -/
def l1Seminorm (q : ∀ n : ℕ, Seminorm 𝕜 (E n)) : Seminorm 𝕜 (DirectSum ℕ E) where
  toFun x := DFinsupp.sumZeroHom (fun n ↦ ⟨q n, map_zero (q n)⟩) x
  map_zero' := map_zero _
  add_le' x y := by
    classical
    simp only [DFinsupp.sumZeroHom_apply, DFinsupp.sum, ZeroHom.coe_mk]
    have hsub (z : DirectSum ℕ E) (s : Finset ℕ) (hs : z.support ⊆ s) :
        ∑ n ∈ z.support, q n (z n) = ∑ n ∈ s, q n (z n) :=
      Finset.sum_subset hs fun n _ hn ↦ by
        rw [DFinsupp.notMem_support_iff.mp hn, map_zero]
    rw [hsub (x + y) (x.support ∪ y.support) DFinsupp.support_add,
      hsub x (x.support ∪ y.support) Finset.subset_union_left,
      hsub y (x.support ∪ y.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ ↦ map_add_le_add (q n) (x n) (y n)
  neg' x := by
    classical
    simp only [DFinsupp.sumZeroHom_apply, DFinsupp.sum, ZeroHom.coe_mk]
    have hsupp : (-x).support = x.support := by
      ext n
      rw [DFinsupp.mem_support_iff, DFinsupp.mem_support_iff]
      change (-x n ≠ 0) ↔ (x n ≠ 0)
      exact neg_ne_zero
    exact Finset.sum_congr hsupp fun n _ ↦ by
      change q n (-x n) = q n (x n)
      exact map_neg_eq_map (q n) (x n)
  smul' c x := by
    classical
    simp only [DFinsupp.sumZeroHom_apply, DFinsupp.sum, ZeroHom.coe_mk]
    have hcx : ∑ n ∈ (c • x).support, q n ((c • x) n) =
        ∑ n ∈ x.support, q n ((c • x) n) :=
      Finset.sum_subset (DirectSum.support_smul c x) fun n _ hn ↦ by
        rw [DFinsupp.notMem_support_iff.mp hn, map_zero]
    rw [hcx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [DirectSum.smul_apply, map_smul_eq_mul]

/-- Evaluation formula for `DirectSum.l1Seminorm` as a `DFinsupp.sum`. -/
theorem l1Seminorm_apply [∀ (n : ℕ) (v : E n), Decidable (v ≠ 0)]
    (q : ∀ n : ℕ, Seminorm 𝕜 (E n)) (x : DirectSum ℕ E) :
    l1Seminorm q x = DFinsupp.sum x (fun n v ↦ q n v) := by
  exact DFinsupp.sumZeroHom_apply (fun n ↦ ⟨q n, map_zero (q n)⟩) x

/-- Evaluation of `DirectSum.l1Seminorm` on a single summand inclusion `DirectSum.lof`. -/
@[simp, grind =]
theorem l1Seminorm_lof (q : ∀ n : ℕ, Seminorm 𝕜 (E n)) (n : ℕ) (v : E n) :
    l1Seminorm q (DirectSum.lof 𝕜 ℕ E n v) = q n v :=
  DFinsupp.sumZeroHom_single (fun m ↦ ⟨q m, map_zero (q m)⟩) n v

/-- Pulling back `DirectSum.l1Seminorm q` along the `n`-th summand inclusion recovers `q n`. -/
@[simp, grind =]
theorem l1Seminorm_comp_lof (q : ∀ n : ℕ, Seminorm 𝕜 (E n)) (n : ℕ) :
    (l1Seminorm q).comp (DirectSum.lof 𝕜 ℕ E n) = q n := by
  ext v; exact l1Seminorm_lof q n v

/-- Each component seminorm `q n (x n)` is bounded above by `DirectSum.l1Seminorm q x`. -/
theorem l1Seminorm_apply_le (q : ∀ n : ℕ, Seminorm 𝕜 (E n)) (x : DirectSum ℕ E) (n : ℕ) :
    q n (x n) ≤ l1Seminorm q x := by
  classical
  rw [l1Seminorm_apply, DFinsupp.sum]
  by_cases hx : x n = 0
  · rw [hx, map_zero]; exact Finset.sum_nonneg fun m _ ↦ apply_nonneg (q m) (x m)
  · exact Finset.single_le_sum (fun m _ ↦ apply_nonneg (q m) (x m))
      (DFinsupp.mem_support_iff.mpr hx)

/-- If a seminorm `p` on `DirectSum ℕ E` is dominated on each summand by `q n`, then `p` is
dominated globally by `DirectSum.l1Seminorm q`. -/
theorem le_l1Seminorm_of_comp_le {p : Seminorm 𝕜 (DirectSum ℕ E)}
    {q : ∀ n : ℕ, Seminorm 𝕜 (E n)}
    (h : ∀ n, p.comp (DirectSum.lof 𝕜 ℕ E n) ≤ q n) : p ≤ l1Seminorm q := by
  classical
  intro x
  rw [l1Seminorm_apply, DFinsupp.sum]
  have hx : x = ∑ n ∈ x.support, DirectSum.lof 𝕜 ℕ E n (x n) :=
    (DFinsupp.sum_single (f := x)).symm
  conv_lhs => rw [hx]
  calc
    p (∑ n ∈ x.support, DirectSum.lof 𝕜 ℕ E n (x n))
      ≤ ∑ n ∈ x.support, p (DirectSum.lof 𝕜 ℕ E n (x n)) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ ≤ ∑ n ∈ x.support, q n (x n) := Finset.sum_le_sum fun n _ ↦ h n (x n)

end L1Seminorm

section L1SeminormContinuous

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)] [∀ n, IsTopologicalAddGroup (E n)]

/-- If every component seminorm `q n` is continuous on `E n`, then `DirectSum.l1Seminorm q` is
continuous for `DirectSum.locallyConvexDirectSumTopology E`. -/
theorem continuous_l1Seminorm {q : ∀ n : ℕ, Seminorm 𝕜 (E n)} (hq : ∀ n, Continuous (q n)) :
    @Continuous (DirectSum ℕ E) ℝ (locallyConvexDirectSumTopology E) _ (l1Seminorm q) := by
  have htop : locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology (fun n ↦ (DirectSum.lof 𝕜 ℕ E n).restrictScalars ℝ) :=
    rfl
  rw [htop, TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff]
  intro n; simpa only [l1Seminorm_comp_lof] using hq n

end L1SeminormContinuous

section FinitePartialSums

variable (𝕜 : Type*) [Semiring 𝕜] (E : ℕ → Type*) [∀ n, AddCommMonoid (E n)]
  [∀ n, Module 𝕜 (E n)]

/-- Canonical linear inclusion of the `N`-th finite partial product `∀ i : Fin N, E i` into
`DirectSum ℕ E`, sending `v ↦ ∑ i : Fin N, DirectSum.lof 𝕜 ℕ E i (v i)`. -/
def finPiIncl (N : ℕ) : (∀ i : Fin N, E i) →ₗ[𝕜] DirectSum ℕ E :=
  ∑ i : Fin N, (DirectSum.lof 𝕜 ℕ E i).comp (LinearMap.proj i)

/-- Evaluation formula for `DirectSum.finPiIncl`. -/
@[simp, grind =]
theorem finPiIncl_apply (N : ℕ) (v : ∀ i : Fin N, E i) :
    finPiIncl 𝕜 E N v = ∑ i : Fin N, DirectSum.lof 𝕜 ℕ E i (v i) := by
  simp [finPiIncl]

private theorem finPiIncl_apply_of_lt {N : ℕ} (v : ∀ i : Fin N, E i) {n : ℕ} (hn : n < N) :
    (finPiIncl 𝕜 E N v) n = v ⟨n, hn⟩ := by
  rw [finPiIncl_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single ⟨n, hn⟩]
  · simp [← DirectSum.single_eq_lof]
  · intro i _ hi
    have hne : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
    simp [← DirectSum.single_eq_lof, DFinsupp.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem finPiIncl_apply_of_ge {N : ℕ} (v : ∀ i : Fin N, E i) {n : ℕ} (hn : N ≤ n) :
    (finPiIncl 𝕜 E N v) n = 0 := by
  rw [finPiIncl_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : n ≠ (i : ℕ) := (lt_of_lt_of_le i.isLt hn).ne'
  simp [← DirectSum.single_eq_lof, DFinsupp.single_eq_of_ne hne]

/-- Canonical step inclusion `(∀ i : Fin N, E i) →ₗ[𝕜] (∀ i : Fin (N + 1), E i)` extending by `0`
at the final index `Fin.last N`. -/
def finPiStep (N : ℕ) : (∀ i : Fin N, E i) →ₗ[𝕜] (∀ i : Fin (N + 1), E i) where
  toFun v := Fin.lastCases (motive := fun i : Fin (N + 1) ↦ E i) (0 : E N) v
  map_add' v w := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- `DirectSum.finPiStep` vanishes at `Fin.last N`. -/
@[simp, grind =]
theorem finPiStep_apply_last (N : ℕ) (v : ∀ i : Fin N, E i) :
    finPiStep 𝕜 E N v (Fin.last N) = 0 := by
  simp [finPiStep]

/-- On earlier coordinates `j.castSucc`, `DirectSum.finPiStep` returns `v j`. -/
@[simp, grind =]
theorem finPiStep_apply_castSucc (N : ℕ) (v : ∀ i : Fin N, E i) (j : Fin N) :
    finPiStep 𝕜 E N v j.castSucc = v j := by
  simp [finPiStep]

/-- Compatibility of `DirectSum.finPiIncl` with the transition maps `DirectSum.finPiStep`. -/
theorem finPiIncl_comp_finPiStep (N : ℕ) :
    (finPiIncl 𝕜 E (N + 1)).comp (finPiStep 𝕜 E N) = finPiIncl 𝕜 E N := by
  ext v n
  simp only [LinearMap.comp_apply, finPiIncl_apply, Fin.sum_univ_castSucc, finPiStep_apply_last,
    map_zero, add_zero, Fin.val_castSucc, finPiStep_apply_castSucc]

/-- Each partial-sum inclusion `DirectSum.finPiIncl 𝕜 E N` is injective. -/
theorem finPiIncl_injective (N : ℕ) : Function.Injective (finPiIncl 𝕜 E N) := by
  intro v w hvw; ext i
  have hi := congr_arg (fun z : DirectSum ℕ E ↦ z i.val) hvw
  rwa [finPiIncl_apply_of_lt 𝕜 E v i.isLt, finPiIncl_apply_of_lt 𝕜 E w i.isLt] at hi

/-- The ranges of the finite partial-sum inclusions `DirectSum.finPiIncl 𝕜 E N` cover
`DirectSum ℕ E`. -/
theorem finPiIncl_cover (x : DirectSum ℕ E) :
    ∃ N : ℕ, ∃ v : ∀ i : Fin N, E i, finPiIncl 𝕜 E N v = x := by
  classical
  let N : ℕ := x.support.sup Nat.succ
  refine ⟨N, fun i ↦ x i.val, ?_⟩
  ext n
  by_cases hn : n < N
  · exact finPiIncl_apply_of_lt 𝕜 E (fun i ↦ x i.val) hn
  · rw [finPiIncl_apply_of_ge 𝕜 E (fun i ↦ x i.val) (Nat.le_of_not_lt hn)]
    by_contra hx
    exact hn (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ)
      (DFinsupp.mem_support_iff.mpr (Ne.symm hx))))

/-- Each step map `DirectSum.finPiStep` is continuous and induces the product topology on
`∀ i : Fin N, E i` from `∀ i : Fin (N + 1), E i`. -/
theorem finPiStep_isInducing [∀ n, TopologicalSpace (E n)] (N : ℕ) :
    Topology.IsInducing (finPiStep 𝕜 E N) := by
  let proj : (∀ i : Fin (N + 1), E i) → (∀ i : Fin N, E i) := fun w j ↦ w j.castSucc
  have hstep : Continuous (finPiStep 𝕜 E N) :=
    continuous_pi fun i ↦ Fin.lastCases (motive := fun i : Fin (N + 1) ↦
        Continuous fun v : ∀ j : Fin N, E j ↦ finPiStep 𝕜 E N v i)
      (by simpa only [finPiStep_apply_last] using continuous_const)
      (fun j ↦ by simpa only [finPiStep_apply_castSucc] using continuous_apply j) i
  have hproj : Continuous proj := continuous_pi fun j ↦ continuous_apply j.castSucc
  have hcomp : proj ∘ finPiStep 𝕜 E N = id := by
    ext v j; exact finPiStep_apply_castSucc 𝕜 E N v j
  exact Topology.IsInducing.of_comp hstep hproj (by simpa only [hcomp] using Topology.IsInducing.id)

/-- Under `T1Space (E N)`, the range of `DirectSum.finPiStep 𝕜 E N` is closed in
`∀ i : Fin (N + 1), E i`. -/
theorem finPiStep_isClosed_range [∀ n, TopologicalSpace (E n)] (N : ℕ) [T1Space (E N)] :
    IsClosed (Set.range (finPiStep 𝕜 E N)) := by
  have hrange : Set.range (finPiStep 𝕜 E N) =
      (fun w : ∀ i : Fin (N + 1), E i ↦ w (Fin.last N)) ⁻¹' {0} := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩; exact finPiStep_apply_last 𝕜 E N v
    · intro hw
      refine ⟨fun j ↦ w j.castSucc, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact (finPiStep_apply_last 𝕜 E N _).trans (Set.mem_singleton_iff.mp hw).symm
      · exact finPiStep_apply_castSucc 𝕜 E N _ j
  rw [hrange]
  have _ : T1Space (E ↑(Fin.last N)) := ‹T1Space (E N)›
  exact isClosed_singleton.preimage (continuous_apply (Fin.last N))

end FinitePartialSums

section StrictPresentation

/-- The locally convex direct sum topology on `DirectSum ℕ E` coincides with the final locally
convex topology induced by the strict finite partial-sum system `finPiIncl ℝ E N`. -/
theorem locallyConvexDirectSumTopology_eq_finPi (E : ℕ → Type*)
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)] [∀ n, TopologicalSpace (E n)] :
    locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology (fun N ↦ finPiIncl ℝ E N) := by
  rw [locallyConvexDirectSumTopology_def]
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ ?_ ?_
  · intro n
    let emb : E n →ₗ[ℝ] (∀ i : Fin (n + 1), E i) :=
      { toFun v := Fin.lastCases (motive := fun i : Fin (n + 1) ↦ E i) v 0
        map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        map_smul' c x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
    have hemb_cont : Continuous emb := continuous_pi fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have h : (fun a : E n ↦ emb a (Fin.last n)) = id := funext fun a ↦ by simp [emb]
        rw [h]
        exact continuous_id
      · have h : (fun a : E n ↦ emb a j.castSucc) = fun _ ↦ 0 := funext fun a ↦ by simp [emb]
        rw [h]
        exact continuous_const
    refine ⟨{n + 1}, fun N ↦ if h : N = n + 1 then h ▸ emb else 0, ?_, ?_⟩
    · intro N hN; obtain rfl : N = n + 1 := Finset.mem_singleton.mp hN; simpa using hemb_cont
    · ext v k
      simp only [Finset.sum_singleton, ↓reduceDIte, LinearMap.comp_apply, finPiIncl_apply,
        Fin.sum_univ_castSucc, emb, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_last,
        Fin.lastCases_castSucc, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add,
        Fin.val_last]
  · intro N
    let proj : ∀ k : ℕ, (∀ i : Fin N, E i) →ₗ[ℝ] E k :=
      fun k ↦ if h : k < N then LinearMap.proj (⟨k, h⟩ : Fin N) else 0
    refine ⟨Finset.range N, proj, ?_, ?_⟩
    · intro k hk
      have hk' : k < N := Finset.mem_range.mp hk
      simp only [proj, hk', ↓reduceDIte]; exact continuous_apply (⟨k, hk'⟩ : Fin N)
    · apply LinearMap.ext; intro v
      rw [LinearMap.sum_apply, finPiIncl_apply]
      exact (Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
        (fun i _ ↦ Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp [proj, i.isLt])).symm

/-- Every finite partial product `∀ i : Fin N, E i` of Fréchet spaces is a Fréchet space. -/
theorem isFrechetSpace_finPi {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, UniformSpace (E n)]
    [∀ n, IsFrechetSpace 𝕜 (E n)] (N : ℕ) :
    IsFrechetSpace 𝕜 (∀ i : Fin N, E i) :=
  IsFrechetSpace.pi

end StrictPresentation

/-! ### 2. Universal quotient presentation of countable locally convex inductive limits -/

section SurjectiveCover

variable {𝕜 : Type*} [Semiring 𝕜] {E : ℕ → Type*} [∀ n, AddCommMonoid (E n)]
  [∀ n, Module 𝕜 (E n)] {F : Type*} [AddCommMonoid F] [Module 𝕜 F]

/-- If the images of `f n : E n →ₗ[𝕜] F` cover `F`, then `DirectSum.toModule 𝕜 ℕ F f` is
surjective. -/
theorem surjective_toModule_of_cover (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) :
    Function.Surjective (DirectSum.toModule 𝕜 ℕ F f) := by
  intro x
  obtain ⟨n, y, rfl⟩ := hcover x
  exact ⟨DirectSum.lof 𝕜 ℕ E n y, DirectSum.toModule_lof 𝕜 n y⟩

end SurjectiveCover

section QuotientPresentation

variable {𝕜 : Type*} [Ring 𝕜] [Algebra ℝ 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **Universal quotient presentation of a countable locally convex inductive limit**: given
`f : ∀ n : ℕ, E n →ₗ[𝕜] F` with `DirectSum.toModule 𝕜 ℕ F f` surjective, the final locally convex
topology on `F` is continuously linearly equivalent to the topological quotient of
`DirectSum ℕ E` (with `DirectSum.locallyConvexDirectSumTopology E`) by
`LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)`. -/
noncomputable def quotientKerInductiveEquiv (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hsurj : Function.Surjective (DirectSum.toModule 𝕜 ℕ F f)) :
    let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)
    ((DirectSum ℕ E) ⧸ LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)) ≃L[𝕜] F := by
  let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)
  let K : Submodule 𝕜 (DirectSum ℕ E) := LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)
  let eAlg : ((DirectSum ℕ E) ⧸ K) ≃ₗ[𝕜] F :=
    LinearMap.quotKerEquivOfSurjective (DirectSum.toModule 𝕜 ℕ F f) hsurj
  have htoMod_cont : Continuous (DirectSum.toModule 𝕜 ℕ F f) := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun n ↦ DirectSum.lof ℝ ℕ E n) (DirectSum.toModule 𝕜 ℕ F f)).mpr fun n ↦ ?_
    have hcomp : (DirectSum.toModule 𝕜 ℕ F f) ∘ DirectSum.lof ℝ ℕ E n =
        (f n).restrictScalars ℝ := by
      ext v; exact DirectSum.toModule_lof 𝕜 n v
    rw [hcomp]
    exact TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ (f m).restrictScalars ℝ) n
  have hfwd_cont : Continuous eAlg := by
    rw [K.isQuotientMap_mkQ.continuous_iff]
    exact htoMod_cont
  have hlcQ : LocallyConvexSpace ℝ ((DirectSum ℕ E) ⧸ K) := by
    let qR : DirectSum ℕ E →ₗ[ℝ] (DirectSum ℕ E) ⧸ K := K.mkQ.restrictScalars ℝ
    refine LocallyConvexSpace.ofBasisZero ℝ ((DirectSum ℕ E) ⧸ K) (qR '' ·)
      (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
      ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
        mem_of_superset (by simpa [qR] using K.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
      fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
    have hpre : K.mkQ ⁻¹' V ∈ 𝓝 (0 : DirectSum ℕ E) :=
      K.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ (DirectSum ℕ E)).mem_iff.mp hpre
    exact ⟨U, hU, image_subset_iff.mpr hUV⟩
  have _ : ContinuousSMul ℝ ((DirectSum ℕ E) ⧸ K) := ⟨by
    rw [← (IsOpenQuotientMap.id.prodMap K.isOpenQuotientMap_mkQ).continuous_comp_iff]
    exact K.continuous_mkQ.comp continuous_smul⟩
  have hinv_cont : Continuous eAlg.symm := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun n ↦ (f n).restrictScalars ℝ) eAlg.symm.toLinearMap).mpr fun n ↦ ?_
    have hcomp : eAlg.symm.toLinearMap ∘ (f n).restrictScalars ℝ =
        K.mkQ ∘ DirectSum.lof ℝ ℕ E n := by
      ext v
      apply eAlg.injective
      change eAlg (eAlg.symm (f n v)) = eAlg (K.mkQ (DirectSum.lof 𝕜 ℕ E n v))
      rw [eAlg.apply_symm_apply]
      exact (DirectSum.toModule_lof 𝕜 n v).symm
    rw [hcomp]
    exact K.continuous_mkQ.comp
      (TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ DirectSum.lof ℝ ℕ E m) n)
  exact { toLinearEquiv := eAlg, continuous_toFun := hfwd_cont, continuous_invFun := hinv_cont }

/-- Evaluation of `DirectSum.quotientKerInductiveEquiv` on a quotient class
`Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientKerInductiveEquiv_apply (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hsurj : Function.Surjective (DirectSum.toModule 𝕜 ℕ F f)) (x : DirectSum ℕ E) :
    quotientKerInductiveEquiv f hsurj
        (Submodule.Quotient.mk (p := LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)) x) =
      DirectSum.toModule 𝕜 ℕ F f x := rfl

/-- Evaluation of `(DirectSum.quotientKerInductiveEquiv f hsurj).symm` on `f n v`. -/
@[simp]
theorem quotientKerInductiveEquiv_symm_apply_f (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hsurj : Function.Surjective (DirectSum.toModule 𝕜 ℕ F f)) (n : ℕ) (v : E n) :
    let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology (fun m ↦ (f m).restrictScalars ℝ)
    (quotientKerInductiveEquiv f hsurj).symm (f n v) =
      (LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)).mkQ (DirectSum.lof 𝕜 ℕ E n v) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology (fun m ↦ (f m).restrictScalars ℝ)
  apply (quotientKerInductiveEquiv f hsurj).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, Submodule.mkQ_apply,
    quotientKerInductiveEquiv_apply, DirectSum.toModule_lof]

/-- Universal quotient presentation specialized to a covering family `f : ∀ n : ℕ, E n →ₗ[𝕜] F`. -/
noncomputable def quotientKerInductiveEquivOfCover (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) :
    let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)
    ((DirectSum ℕ E) ⧸ LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)) ≃L[𝕜] F :=
  quotientKerInductiveEquiv f (surjective_toModule_of_cover f hcover)

/-- Evaluation of `DirectSum.quotientKerInductiveEquivOfCover` on a quotient class
`Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientKerInductiveEquivOfCover_apply (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) (x : DirectSum ℕ E) :
    quotientKerInductiveEquivOfCover f hcover
        (Submodule.Quotient.mk (p := LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)) x) =
      DirectSum.toModule 𝕜 ℕ F f x := rfl

/-- Evaluation of `(DirectSum.quotientKerInductiveEquivOfCover f hcover).symm` on `f n v`. -/
@[simp]
theorem quotientKerInductiveEquivOfCover_symm_apply_f (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) (n : ℕ) (v : E n) :
    let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology (fun m ↦ (f m).restrictScalars ℝ)
    (quotientKerInductiveEquivOfCover f hcover).symm (f n v) =
      (LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)).mkQ (DirectSum.lof 𝕜 ℕ E n v) :=
  quotientKerInductiveEquiv_symm_apply_f f (surjective_toModule_of_cover f hcover) n v

end QuotientPresentation

/-! ### 3. Nuclearity of countable direct sums and countable inductive limits -/

section NuclearDirectSum

private lemma hasSum_of_single_row {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    {n : ℕ} {g : ℕ × ℕ → F} {s : F}
    (hzero : ∀ p : ℕ × ℕ, p.1 ≠ n → g p = 0)
    (hrow : HasSum (fun k : ℕ ↦ g (n, k)) s) :
    HasSum (fun m : ℕ ↦ g (Nat.pairEquiv.symm m)) s := by
  change HasSum (g ∘ Nat.pairEquiv.symm) s
  rw [Nat.pairEquiv.symm.hasSum_iff]
  have hinj : Function.Injective (fun k : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  refine (hinj.hasSum_iff ?_).mp hrow
  intro p hp; exact hzero p fun h1 ↦ hp ⟨p.2, Prod.ext h1.symm rfl⟩

private lemma summable_scaled_prod {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℕ → 𝕜}
    (ha : ∀ n, Summable (fun k ↦ ‖a n k‖)) :
    let cR : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) * ((∑' k, ‖a n k‖) + 1)
    Summable (fun nk : ℕ × ℕ ↦ ‖(((cR nk.1)⁻¹ : ℝ) : 𝕜) * a nk.1 nk.2‖) := by
  intro cR
  have hcR_pos : ∀ n, 0 < cR n := fun n ↦ by
    have hS : 0 ≤ ∑' k, ‖a n k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hrow : ∀ n, (fun k ↦ ‖(((cR n)⁻¹ : ℝ) : 𝕜) * a n k‖) = fun k ↦ (cR n)⁻¹ * ‖a n k‖ :=
    fun n ↦ funext fun k ↦ by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hcR_pos n))]
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  refine ⟨fun n ↦ by rw [hrow n]; exact (ha n).mul_left (cR n)⁻¹, ?_⟩
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)
  refine hgeom.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [hrow n, tsum_mul_left]
  set S := ∑' k, ‖a n k‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hden_pos : 0 < S + 1 := by linarith
  calc
    (cR n)⁻¹ * S = ((2 : ℝ) ^ (n + 1))⁻¹ * ((S + 1)⁻¹ * S) := by
      simp only [cR, S, mul_inv_rev]; ring
    _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * ((S + 1)⁻¹ * (S + 1)) := by gcongr; linarith
    _ = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [inv_mul_cancel₀ hden_pos.ne', mul_one, one_div, inv_pow]

/-- **Countable locally convex direct sum of nuclear spaces is nuclear**
(Trèves, Corollary 3 to Proposition 50.2; Schaefer, Ch. III, 7.4): for any sequence of nuclear
spaces `(E n)` over `𝕜` (`[RCLike 𝕜]`), `DirectSum ℕ E` equipped with
`DirectSum.locallyConvexDirectSumTopology E` is nuclear. -/
theorem isNuclearSpace_nat {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, IsTopologicalAddGroup (E n)] [hE : ∀ n, IsNuclearSpace 𝕜 (E n)] :
    @IsNuclearSpace 𝕜 (DirectSum ℕ E) _ _ _ (locallyConvexDirectSumTopology E) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := locallyConvexDirectSumTopology E
  refine ⟨fun p hp ↦ ?_⟩
  let pₙ : ∀ n, Seminorm 𝕜 (E n) := fun n ↦ p.comp (DirectSum.lof 𝕜 ℕ E n)
  have hpₙ_cont : ∀ n, Continuous (pₙ n) := fun n ↦
    hp.comp (TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ DirectSum.lof ℝ ℕ E m) n)
  choose qₙ hqₙ_cont hpqₙ hnucₙ using fun n ↦
    (hE n).exists_le_mem_nuclearOperators (pₙ n) (hpₙ_cont n)
  choose a u y ha hu hy hsum using fun n ↦
    TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.mp (hnucₙ n)
  let cR : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) * ((∑' k : ℕ, ‖a n k‖) + 1)
  have hcR_ge_one : ∀ n, 1 ≤ cR n := fun n ↦ by
    have hS : 0 ≤ ∑' k, ‖a n k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by linarith : (1 : ℝ) ≤ (∑' k, ‖a n k‖) + 1) zero_le_one (by positivity)
  have hcR_pos : ∀ n, 0 < cR n := fun n ↦ lt_of_lt_of_le one_pos (hcR_ge_one n)
  let c : ℕ → ℝ≥0 := fun n ↦ (cR n).toNNReal
  have hc_coe : ∀ n, (c n : ℝ) = cR n := fun n ↦ Real.coe_toNNReal _ (hcR_pos n).le
  let q : Seminorm 𝕜 (DirectSum ℕ E) := l1Seminorm (fun n ↦ c n • qₙ n)
  have hpq : p ≤ q := le_l1Seminorm_of_comp_le fun n v ↦ by
    change pₙ n v ≤ (c n : ℝ) * qₙ n v
    rw [hc_coe n]
    exact (hpqₙ n v).trans (le_mul_of_one_le_left (apply_nonneg (qₙ n) v) (hcR_ge_one n))
  refine ⟨q, continuous_l1Seminorm fun n ↦ (hqₙ_cont n).const_smul (c n : ℝ), hpq, ?_⟩
  let ιₙ : ∀ n, (pₙ n).LocalCompletion →L[𝕜] p.LocalCompletion := fun n ↦
    (pₙ n).localCompletionLift (p.toLocalCompletion.comp (DirectSum.lof 𝕜 ℕ E n)) 1 fun v ↦ by
      simp [pₙ]
  let Qₙ : ∀ n, q.LocalCompletion →L[𝕜] (qₙ n).LocalCompletion := fun n ↦
    q.localCompletionLift
      ((cR n : 𝕜) • ((qₙ n).toLocalCompletion.comp (DirectSum.component 𝕜 ℕ E n))) 1 fun x ↦ by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (hcR_pos n), Seminorm.norm_toLocalCompletion, one_mul]
      change cR n * qₙ n (x n) ≤ l1Seminorm (fun m ↦ c m • qₙ m) x
      simpa only [_root_.smul_apply, NNReal.smul_def, smul_eq_mul, hc_coe n] using
        l1Seminorm_apply_le (fun m ↦ c m • qₙ m) x n
  let A : ℕ × ℕ → 𝕜 := fun nk ↦ (((cR nk.1)⁻¹ : ℝ) : 𝕜) * a nk.1 nk.2
  let U : ℕ × ℕ → StrongDual 𝕜 q.LocalCompletion := fun nk ↦ (u nk.1 nk.2).comp (Qₙ nk.1)
  let Y : ℕ × ℕ → p.LocalCompletion := fun nk ↦ ιₙ nk.1 (y nk.1 nk.2)
  let A' : ℕ → 𝕜 := fun m ↦ A (Nat.pairEquiv.symm m)
  let U' : ℕ → StrongDual 𝕜 q.LocalCompletion := fun m ↦ U (Nat.pairEquiv.symm m)
  let Y' : ℕ → p.LocalCompletion := fun m ↦ Y (Nat.pairEquiv.symm m)
  have hA'_sum : Summable (fun m ↦ ‖A' m‖) :=
    Nat.pairEquiv.symm.summable_iff.mpr (summable_scaled_prod ha)
  have hU'_le : ∀ m, ‖U' m‖ ≤ 1 := fun m ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa only [one_mul] using mul_le_mul (hu _ _)
        (q.norm_localCompletionLift_le _ 1 zero_le_one _) (norm_nonneg _) zero_le_one
  have hY'_le : ∀ m, ‖Y' m‖ ≤ 1 := fun m ↦
    ((ιₙ _).le_opNorm _).trans <| by
      simpa only [one_mul] using mul_le_mul ((pₙ _).norm_localCompletionLift_le _ 1 zero_le_one _)
        (hy _ _) (norm_nonneg _) zero_le_one
  have hterm_norm : ∀ (z : q.LocalCompletion) (m : ℕ), ‖A' m • U' m z • Y' m‖ ≤ ‖A' m‖ * ‖z‖ :=
    fun z m ↦ by
      rw [norm_smul, norm_smul]
      calc ‖A' m‖ * (‖U' m z‖ * ‖Y' m‖) ≤ ‖A' m‖ * ((‖U' m‖ * ‖z‖) * 1) := by
            gcongr
            · exact (U' m).le_opNorm z
            · exact hY'_le m
        _ ≤ ‖A' m‖ * ((1 * ‖z‖) * 1) := by gcongr; exact hU'_le m
        _ = ‖A' m‖ * ‖z‖ := by ring
  have hterm_summable : ∀ z : q.LocalCompletion, Summable (fun m ↦ A' m • U' m z • Y' m) :=
    fun z ↦ Summable.of_norm ((hA'_sum.mul_right ‖z‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hterm_norm z))
  let Tlin : q.LocalCompletion →ₗ[𝕜] p.LocalCompletion :=
    { toFun z := ∑' m, A' m • U' m z • Y' m
      map_add' z₁ z₂ := by
        have heq : (fun m ↦ A' m • U' m (z₁ + z₂) • Y' m) =
            fun m ↦ A' m • U' m z₁ • Y' m + A' m • U' m z₂ • Y' m := by
          ext m; rw [map_add, add_smul, smul_add]
        rw [heq]; exact (hterm_summable z₁).tsum_add (hterm_summable z₂)
      map_smul' r z := by
        have heq : (fun m ↦ A' m • U' m (r • z) • Y' m) =
            fun m ↦ r • (A' m • U' m z • Y' m) := by
          ext m
          rw [map_smul, smul_eq_mul, smul_smul, smul_smul, smul_smul]
          congr 1; ring
        rw [heq, RingHom.id_apply]; exact (hterm_summable z).tsum_const_smul r }
  let Tsum : q.LocalCompletion →L[𝕜] p.LocalCompletion :=
    Tlin.mkContinuous (∑' m, ‖A' m‖) fun z ↦
      (norm_tsum_le_tsum_norm ((hA'_sum.mul_right ‖z‖).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hterm_norm z))).trans <|
        (Summable.tsum_le_tsum (hterm_norm z)
          ((hA'_sum.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_norm z))
          (hA'_sum.mul_right ‖z‖)).trans_eq tsum_mul_right
  have hT_eq : Tsum = Seminorm.localLinkingOfLe hpq := by
    ext z
    induction z using q.localCompletionInduction with
    | hclosed => exact isClosed_eq Tsum.continuous (Seminorm.localLinkingOfLe hpq).continuous
    | ih x =>
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | of n v =>
        refine HasSum.tsum_eq (hasSum_of_single_row (n := n)
          (g := fun nk ↦ A nk • U nk (q.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v)) • Y nk)
          ?_ ?_)
        · intro nk hnk
          have hQ0 : Qₙ nk.1 (q.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v)) = 0 := by
            simp only [Qₙ, Seminorm.localCompletionLift_apply_toLocalCompletion,
              LinearMap.smul_apply, LinearMap.comp_apply, ← DirectSum.apply_eq_component,
              ← DirectSum.single_eq_lof, DFinsupp.single_eq_of_ne hnk, map_zero, smul_zero]
          simp [U, hQ0]
        · have hrow_eq : (fun k ↦ A (n, k) •
              U (n, k) (q.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v)) • Y (n, k)) =
              fun k ↦ ιₙ n (a n k • u n k ((qₙ n).toLocalCompletion v) • y n k) := by
            ext k
            have hQn : Qₙ n (q.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v)) =
                (cR n : 𝕜) • (qₙ n).toLocalCompletion v := by
              simp only [Qₙ, Seminorm.localCompletionLift_apply_toLocalCompletion,
                LinearMap.smul_apply, LinearMap.comp_apply, ← DirectSum.apply_eq_component,
                ← DirectSum.single_eq_lof, DFinsupp.single_eq_same]
            simp only [A, U, Y, ContinuousLinearMap.comp_apply, hQn, map_smul, smul_eq_mul]
            rw [← mul_smul, ← mul_smul]; congr 1
            calc
              (((cR n)⁻¹ : ℝ) : 𝕜) * a n k * ((cR n : 𝕜) * u n k ((qₙ n).toLocalCompletion v))
                = ((((cR n)⁻¹ : ℝ) : 𝕜) * (cR n : 𝕜)) *
                    (a n k * u n k ((qₙ n).toLocalCompletion v)) := by ring
              _ = a n k * u n k ((qₙ n).toLocalCompletion v) := by
                  rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (hcR_pos n).ne', RCLike.ofReal_one,
                    one_mul]
          rw [hrow_eq]
          have hι_img : ιₙ n (Seminorm.localLinkingOfLe (hpqₙ n) ((qₙ n).toLocalCompletion v)) =
              p.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v) := by simp [ιₙ]
          change HasSum _ (p.toLocalCompletion (DirectSum.lof 𝕜 ℕ E n v))
          rw [← hι_img]
          exact (hsum n ((qₙ n).toLocalCompletion v)).map (ιₙ n).toLinearMap (ιₙ n).continuous
  exact TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.mpr
    ⟨A', U', Y', hA'_sum, hU'_le, hY'_le, fun z ↦
      (DFunLike.congr_fun hT_eq z) ▸ (hterm_summable z).hasSum⟩

/-- Positive infinite-dimensional witness: `DirectSum ℕ (fun _ : ℕ ↦ 𝕜)` with its locally convex
direct sum topology is nontrivial, infinite-dimensional, and nuclear. -/
theorem nontrivial_infiniteDim_isNuclearSpace (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (DirectSum ℕ (fun _ : ℕ ↦ 𝕜)) ∧
      ¬ FiniteDimensional 𝕜 (DirectSum ℕ (fun _ : ℕ ↦ 𝕜)) ∧
      @IsNuclearSpace 𝕜 (DirectSum ℕ (fun _ : ℕ ↦ 𝕜)) _ _ _
        (locallyConvexDirectSumTopology (fun _ : ℕ ↦ 𝕜)) := by
  have hnt : Nontrivial (DirectSum ℕ (fun _ : ℕ ↦ 𝕜)) := by
    refine ⟨⟨0, DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ 𝕜) 0 1, fun h ↦ ?_⟩⟩
    have h0 := congr_arg (fun z : DirectSum ℕ (fun _ : ℕ ↦ 𝕜) ↦ z 0) h
    simp [← DirectSum.single_eq_lof] at h0
  have hinf : ¬ FiniteDimensional 𝕜 (DirectSum ℕ (fun _ : ℕ ↦ 𝕜)) := by
    intro hfin
    have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ 𝕜) n 1) := by
      apply LinearIndependent.of_comp (DirectSum.coeFnLinearMap 𝕜)
      have hcomp : (DirectSum.coeFnLinearMap 𝕜) ∘
          (fun n : ℕ ↦ DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ 𝕜) n 1) = fun n ↦ Pi.single n (1 : 𝕜) := by
        ext n k
        by_cases hk : k = n
        · subst hk; simp [← DirectSum.single_eq_lof]
        · simp [← DirectSum.single_eq_lof, DFinsupp.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
      rw [hcomp]; exact Pi.linearIndependent_single_one ℕ 𝕜
    have : Finite ℕ := hli.finite
    exact _root_.not_finite ℕ
  exact ⟨hnt, hinf, @isNuclearSpace_nat 𝕜 _ (fun _ : ℕ ↦ 𝕜) _ _ _ _ _ _
    (fun _ ↦ IsNuclearSpace.of_finiteDimensional)⟩

end NuclearDirectSum

end DirectSum

namespace TauCeti.FinalLocallyConvexTopology

section NuclearInductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, IsNuclearSpace 𝕜 (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **Countable locally convex inductive limit of nuclear spaces is nuclear**: if
`f : ∀ n : ℕ, E n →ₗ[𝕜] F` has surjective sum map `DirectSum.toModule 𝕜 ℕ F f` and every `E n` is
nuclear, then `F` equipped with the final locally convex topology is nuclear. -/
theorem isNuclearSpace_nat (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hsurj : Function.Surjective (DirectSum.toModule 𝕜 ℕ F f)) :
    @IsNuclearSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)) := by
  let _ : TopologicalSpace (DirectSum ℕ E) := DirectSum.locallyConvexDirectSumTopology E
  let _ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)
  have _ : IsNuclearSpace 𝕜 (DirectSum ℕ E) := DirectSum.isNuclearSpace_nat
  have _ : IsNuclearSpace 𝕜 ((DirectSum ℕ E) ⧸ LinearMap.ker (DirectSum.toModule 𝕜 ℕ F f)) :=
    IsNuclearSpace.quotient _
  exact IsNuclearSpace.of_continuousLinearEquiv (DirectSum.quotientKerInductiveEquiv f hsurj).symm

/-- Corollary of `isNuclearSpace_nat` for a covering sequence of linear maps
`f : ∀ n : ℕ, E n →ₗ[𝕜] F`. -/
theorem isNuclearSpace_nat_of_cover (f : ∀ n : ℕ, E n →ₗ[𝕜] F)
    (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) :
    @IsNuclearSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology (fun n ↦ (f n).restrictScalars ℝ)) :=
  isNuclearSpace_nat f (DirectSum.surjective_toModule_of_cover f hcover)

end NuclearInductiveLimit

end TauCeti.FinalLocallyConvexTopology

/-! ### 4. Intrinsic non-strict compact LF-space and Hausdorff quotient of a strict LF-space -/

section WeightedLp2InductiveSpace

private lemma natAddOne_cast_ne_zero (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    (((k + 1 : ℝ) : 𝕜)) ≠ 0 := by
  rw [Ne, RCLike.ofReal_eq_zero]; positivity

private lemma norm_inv_natAddOne_le_one (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    ‖(((k + 1 : ℝ) : 𝕜)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Weighted diagonal shift operator $x \mapsto ((k + 1)^{-1} x_k)_{k \in \mathbb{N}}$ on
$\ell^2(\mathbb{N}; \mathbb{K})$. -/
noncomputable def weightedDiagShift (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  let toLin : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    { toFun := fun x ↦
        ⟨fun k ↦ (((k + 1 : ℝ) : 𝕜)⁻¹) * x k, (lp.memℓp x).mono' fun k ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_inv_natAddOne_le_one 𝕜 k)⟩
      map_add' := fun x y ↦ by
        ext k
        change (((k + 1 : ℝ) : 𝕜)⁻¹) * (x k + y k) =
          (((k + 1 : ℝ) : 𝕜)⁻¹) * x k + (((k + 1 : ℝ) : 𝕜)⁻¹) * y k
        ring
      map_smul' := fun c x ↦ by
        ext k
        change (((k + 1 : ℝ) : 𝕜)⁻¹) * (c * x k) = c * ((((k + 1 : ℝ) : 𝕜)⁻¹) * x k)
        ring }
  toLin.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have h0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h0, lp.norm_eq_tsum_rpow h0]
    have hterm : ∀ k : ℕ, ‖toLin x k‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := fun k ↦ by
      gcongr
      change ‖(((k + 1 : ℝ) : 𝕜)⁻¹) * x k‖ ≤ ‖x k‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_inv_natAddOne_le_one 𝕜 k)
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
      (Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm ((lp.memℓp x).summable h0))
        ((lp.memℓp x).summable h0)) (by positivity)

/-- Coordinate evaluation formula for `weightedDiagShift`. -/
@[simp, grind =]
theorem weightedDiagShift_apply (𝕜 : Type*) [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) (k : ℕ) :
    weightedDiagShift 𝕜 x k = (((k + 1 : ℝ) : 𝕜)⁻¹) * x k := rfl

/-- `weightedDiagShift 𝕜` is injective. -/
theorem weightedDiagShift_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (weightedDiagShift 𝕜) := fun x y hxy ↦ by
  ext k
  have hk : (((k + 1 : ℝ) : 𝕜)⁻¹) * x k = (((k + 1 : ℝ) : 𝕜)⁻¹) * y k :=
    congr_arg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z k) hxy
  exact mul_left_cancel₀ (inv_ne_zero (natAddOne_cast_ne_zero 𝕜 k)) hk

private lemma hasFiniteRange_finsetSum_smulRight {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Finset ℕ)
    (f : ℕ → StrongDual 𝕜 E) (v : ℕ → E) :
    (((∑ k ∈ s, (f k).smulRight (v k) : E →L[𝕜] E) : E →ₗ[𝕜] E)).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (v '' (s : Set ℕ))
  have hle : LinearMap.range (((∑ k ∈ s, (f k).smulRight (v k) : E →L[𝕜] E) : E →ₗ[𝕜] E)) ≤ S := by
    rintro _ ⟨x, rfl⟩
    change (∑ k ∈ s, (f k).smulRight (v k)) x ∈ S
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  have _ : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image v)
  have hfg : Submodule.FG ((LinearMap.range (((∑ k ∈ s, (f k).smulRight (v k) :
      E →L[𝕜] E) : E →ₗ[𝕜] E))).comap S.subtype) := IsNoetherian.noetherian _
  have hmap : ((LinearMap.range (((∑ k ∈ s, (f k).smulRight (v k) :
      E →L[𝕜] E) : E →ₗ[𝕜] E))).comap S.subtype).map S.subtype =
      LinearMap.range (((∑ k ∈ s, (f k).smulRight (v k) : E →L[𝕜] E) : E →ₗ[𝕜] E)) :=
    Submodule.map_comap_eq_self (by simpa using hle)
  rw [← hmap]
  exact hfg.map _

/-- `weightedDiagShift 𝕜` is a compact operator on $\ell^2(\mathbb{N}; \mathbb{K})$ as the
operator-norm limit of its finite-rank coordinate truncations. -/
theorem weightedDiagShift_isCompactOperator (𝕜 : Type*) [RCLike 𝕜] :
    IsCompactOperator (weightedDiagShift 𝕜) := by
  let rankOne (k : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k).smulRight
      ((((k + 1 : ℝ) : 𝕜)⁻¹) • lp.single (E := fun _ : ℕ ↦ 𝕜) 2 k (1 : 𝕜))
  let trunc (N : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    ∑ k ∈ Finset.range N, rankOne k
  have htrunc_apply : ∀ (N : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (k : ℕ),
      trunc N x k = if k < N then (((k + 1 : ℝ) : 𝕜)⁻¹) * x k else 0 := fun N x k ↦ by
    change (∑ j ∈ Finset.range N, rankOne j) x k = _
    rw [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp only [rankOne, ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_same, mul_comm, one_mul]
      · intro j _ hjk
        simp only [rankOne, ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
      simp only [rankOne, ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_of_ne hne, mul_zero]
  have hnorm_sub : ∀ N : ℕ, ‖weightedDiagShift 𝕜 - trunc N‖ ≤ ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have h0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h0, lp.norm_eq_tsum_rpow h0]
    have hterm : ∀ k : ℕ,
        ‖(weightedDiagShift 𝕜 - trunc N) x k‖ ^ (2 : ℝ≥0∞).toReal ≤
          (((N : ℝ) + 1)⁻¹) ^ (2 : ℝ≥0∞).toReal * ‖x k‖ ^ (2 : ℝ≥0∞).toReal := fun k ↦ by
      change ‖weightedDiagShift 𝕜 x k - trunc N x k‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      rw [weightedDiagShift_apply, htrunc_apply N x k]
      split_ifs with hk
      · simp only [sub_self, norm_zero, Real.zero_rpow h0.ne']; positivity
      · rw [sub_zero, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        gcongr
        rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
        exact inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_lt hk) : (N : ℝ) + 1 ≤ (k : ℝ) + 1)
    have hsum_rhs : Summable (fun k : ℕ ↦
        (((N : ℝ) + 1)⁻¹) ^ (2 : ℝ≥0∞).toReal * ‖x k‖ ^ (2 : ℝ≥0∞).toReal) :=
      ((lp.memℓp x).summable h0).mul_left _
    have hsum_lhs : Summable (fun k : ℕ ↦
        ‖(weightedDiagShift 𝕜 - trunc N) x k‖ ^ (2 : ℝ≥0∞).toReal) :=
      hsum_rhs.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    calc
      (∑' k : ℕ, ‖(weightedDiagShift 𝕜 - trunc N) x k‖ ^ (2 : ℝ≥0∞).toReal) ^
          (1 / (2 : ℝ≥0∞).toReal)
        ≤ ((((N : ℝ) + 1)⁻¹) ^ (2 : ℝ≥0∞).toReal *
            ∑' k : ℕ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
            (by rw [← tsum_mul_left]; exact hsum_lhs.tsum_le_tsum hterm hsum_rhs) (by positivity)
      _ = ((N : ℝ) + 1)⁻¹ *
            (∑' k : ℕ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel h0.ne', Real.rpow_one]
  have htend : Tendsto trunc atTop (𝓝 (weightedDiagShift 𝕜)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by rw [norm_sub_rev]; exact hnorm_sub N)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun N ↦
    (hasFiniteRange_finsetSum_smulRight (Finset.range N) _ _).isCompactOperator)

/-- `weightedDiagShift 𝕜` is not a topological inducing map (in particular, it does not induce the
$\ell^2$ topology on its domain). -/
theorem not_isInducing_weightedDiagShift (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Topology.IsInducing (weightedDiagShift 𝕜) := by
  intro hind
  have hnhds : Metric.ball (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1 ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ 𝕜) 2) :=
    Metric.ball_mem_nhds 0 one_pos
  rw [hind.nhds_eq_comap, map_zero] at hnhds
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hnhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  let e : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 n (1 : 𝕜)
  have hTe : weightedDiagShift 𝕜 e = (((n + 1 : ℝ) : 𝕜)⁻¹) • e := by
    ext k
    by_cases hk : k = n
    · subst hk; simp [e, lp.single_apply]
    · simp [e, lp.single_apply, Pi.single_eq_of_ne hk]
  have hnorm_e : ‖e‖ = 1 := by simp [e, lp.norm_single]
  have hnorm_Te : ‖weightedDiagShift 𝕜 e‖ < ε := by
    rw [hTe, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1), hnorm_e, mul_one]
    exact (inv_lt_comm₀ (by positivity) hε_pos).mpr (hn.trans (lt_add_one _))
  have he_ball : e ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ 𝕜) 2) 1 :=
    hsub (hε_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_Te))
  rw [Metric.mem_ball, dist_zero_right, hnorm_e] at he_ball
  exact lt_irrefl 1 he_ball

private lemma memℓp_weighted_mono {𝕜 : Type*} [RCLike 𝕜] {x : ℕ → 𝕜} {m n : ℕ} (hmn : m ≤ n)
    (hx : Memℓp (fun k : ℕ ↦ ((((k + 1 : ℝ) : 𝕜) ^ m)⁻¹) * x k) 2) :
    Memℓp (fun k : ℕ ↦ ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * x k) 2 := by
  refine hx.mono' fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  gcongr

/-- The weighted $\ell^2$ inductive sequence space: sequences $x : \mathbb{N} \to \mathbb{K}$ for
which $((k + 1)^{-n} x_k)_{k \in \mathbb{N}} \in \ell^2(\mathbb{N}; \mathbb{K})$ for some
$n \in \mathbb{N}$. -/
def WeightedLp2Inductive (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (ℕ → 𝕜) where
  carrier := {x : ℕ → 𝕜 | ∃ n : ℕ, Memℓp (fun k : ℕ ↦ ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * x k) 2}
  zero_mem' := ⟨0, by
    convert lp.memℓp (0 : lp (fun _ : ℕ ↦ 𝕜) 2) using 1
    ext k; simp⟩
  add_mem' := by
    rintro x y ⟨n₁, hx⟩ ⟨n₂, hy⟩
    refine ⟨max n₁ n₂, ?_⟩
    convert (memℓp_weighted_mono (le_max_left n₁ n₂) hx).add
      (memℓp_weighted_mono (le_max_right n₁ n₂) hy) using 1
    ext k
    change ((((k + 1 : ℝ) : 𝕜) ^ max n₁ n₂)⁻¹) * (x k + y k) =
      ((((k + 1 : ℝ) : 𝕜) ^ max n₁ n₂)⁻¹) * x k + ((((k + 1 : ℝ) : 𝕜) ^ max n₁ n₂)⁻¹) * y k
    ring
  smul_mem' := by
    rintro c x ⟨n, hx⟩
    refine ⟨n, ?_⟩
    convert hx.const_smul c using 1
    ext k
    change ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * (c * x k) =
      c * (((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * x k)
    ring

/-- Membership characterization for `WeightedLp2Inductive 𝕜`. -/
@[simp, grind =]
theorem mem_weightedLp2Inductive_iff {𝕜 : Type*} [RCLike 𝕜] {x : ℕ → 𝕜} :
    x ∈ WeightedLp2Inductive 𝕜 ↔
      ∃ n : ℕ, Memℓp (fun k : ℕ ↦ ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * x k) 2 := Iff.rfl

namespace WeightedLp2Inductive

/-- Canonical `n`-th step inclusion from $\ell^2(\mathbb{N}; \mathbb{K})$ into
`WeightedLp2Inductive 𝕜`, multiplying the `k`-th coordinate by $(k + 1)^n$. -/
noncomputable def incl (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] WeightedLp2Inductive 𝕜 where
  toFun x :=
    ⟨fun k ↦ (((k + 1 : ℝ) : 𝕜) ^ n) * x k, ⟨n, by
      have heq : (fun k : ℕ ↦ ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * ((((k + 1 : ℝ) : 𝕜) ^ n) * x k)) =
          fun k ↦ x k := by
        ext k
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (natAddOne_cast_ne_zero 𝕜 k)), one_mul]
      rw [heq]; exact lp.memℓp x⟩⟩
  map_add' x y := by
    ext k
    change (((k + 1 : ℝ) : 𝕜) ^ n) * (x k + y k) =
      (((k + 1 : ℝ) : 𝕜) ^ n) * x k + (((k + 1 : ℝ) : 𝕜) ^ n) * y k
    ring
  map_smul' c x := by
    ext k
    change (((k + 1 : ℝ) : 𝕜) ^ n) * (c * x k) = c * ((((k + 1 : ℝ) : 𝕜) ^ n) * x k)
    ring

/-- Coordinate formula for `WeightedLp2Inductive.incl`. -/
@[simp, grind =]
theorem incl_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (k : ℕ) :
    (incl 𝕜 n x : ℕ → 𝕜) k = (((k + 1 : ℝ) : 𝕜) ^ n) * x k := rfl

/-- The locally convex inductive-limit topology on `WeightedLp2Inductive 𝕜` generated by the step
inclusions `WeightedLp2Inductive.incl 𝕜 n`. -/
@[instance_reducible]
noncomputable def inductiveTopology (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace (WeightedLp2Inductive 𝕜) :=
  TauCeti.finalLocallyConvexTopology (fun n ↦ (incl 𝕜 n).restrictScalars ℝ)

/-- Definitional unfolding of `WeightedLp2Inductive.inductiveTopology`. -/
theorem inductiveTopology_def (𝕜 : Type*) [RCLike 𝕜] :
    inductiveTopology 𝕜 =
      TauCeti.finalLocallyConvexTopology (fun n ↦ (incl 𝕜 n).restrictScalars ℝ) := rfl

/-- Step-transition compatibility `incl 𝕜 (n + 1) ∘ weightedDiagShift 𝕜 = incl 𝕜 n`. -/
theorem incl_comp_weightedDiagShift (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (incl 𝕜 (n + 1)).comp (weightedDiagShift 𝕜).toLinearMap = incl 𝕜 n := by
  ext x k
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, incl_apply,
    weightedDiagShift_apply]
  rw [pow_succ, mul_assoc, ← mul_assoc ((k + 1 : ℝ) : 𝕜),
    mul_inv_cancel₀ (natAddOne_cast_ne_zero 𝕜 k), one_mul]

/-- Each step inclusion `WeightedLp2Inductive.incl 𝕜 n` is injective. -/
theorem incl_injective (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Function.Injective (incl 𝕜 n) := by
  intro x y hxy; ext k
  have hk : (((k + 1 : ℝ) : 𝕜) ^ n) * x k = (((k + 1 : ℝ) : 𝕜) ^ n) * y k :=
    congr_arg (fun z : WeightedLp2Inductive 𝕜 ↦ (z : ℕ → 𝕜) k) hxy
  exact mul_left_cancel₀ (pow_ne_zero n (natAddOne_cast_ne_zero 𝕜 k)) hk

/-- The step inclusions `WeightedLp2Inductive.incl 𝕜 n` cover `WeightedLp2Inductive 𝕜`. -/
theorem incl_cover (𝕜 : Type*) [RCLike 𝕜] (x : WeightedLp2Inductive 𝕜) :
    ∃ n : ℕ, ∃ y : lp (fun _ : ℕ ↦ 𝕜) 2, incl 𝕜 n y = x := by
  obtain ⟨n, hx⟩ := x.2
  refine ⟨n, ⟨fun k ↦ ((((k + 1 : ℝ) : 𝕜) ^ n)⁻¹) * (x : ℕ → 𝕜) k, hx⟩, ?_⟩
  ext k
  simp only [incl_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (natAddOne_cast_ne_zero 𝕜 k)), one_mul]

/-- The continuous dual of `WeightedLp2Inductive 𝕜` (under `inductiveTopology 𝕜`) separates
points, witnessed by the continuous coordinate functionals. -/
theorem separatingDual (𝕜 : Type*) [RCLike 𝕜] :
    @SeparatingDual 𝕜 (WeightedLp2Inductive 𝕜) _ _ (inductiveTopology 𝕜) _ _ := by
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  have hne : ∃ k : ℕ, (x : ℕ → 𝕜) k ≠ 0 := by
    by_contra! hall; exact hx (Subtype.ext (funext hall))
  obtain ⟨k, hk⟩ := hne
  let ev : WeightedLp2Inductive 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun z := (z : ℕ → 𝕜) k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hev_cont : Continuous ev := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun m ↦ (incl 𝕜 m).restrictScalars ℝ) ev).mpr fun n ↦ ?_
    have hcomp : ev ∘ (incl 𝕜 n).restrictScalars ℝ = fun y : lp (fun _ : ℕ ↦ 𝕜) 2 ↦
        (((k + 1 : ℝ) : 𝕜) ^ n) * lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k y := rfl
    rw [hcomp]
    exact continuous_const.mul (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k).continuous
  exact ⟨⟨ev, hev_cont⟩, hk⟩

/-- `WeightedLp2Inductive 𝕜` equipped with `inductiveTopology 𝕜` is Hausdorff (`T2Space`). -/
theorem t2Space (𝕜 : Type*) [RCLike 𝕜] :
    @T2Space (WeightedLp2Inductive 𝕜) (inductiveTopology 𝕜) := by
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  have _ : SeparatingDual 𝕜 (WeightedLp2Inductive 𝕜) := separatingDual 𝕜
  exact SeparatingDual.t2Space (R := 𝕜)

/-- **Semi-Montel compactness**: in `WeightedLp2Inductive 𝕜` with `inductiveTopology 𝕜`, the
closure of every von Neumann bounded subset is compact. -/
theorem isCompact_closure_of_isVonNBounded (𝕜 : Type*) [RCLike 𝕜]
    {S : Set (WeightedLp2Inductive 𝕜)}
    (hS : @Bornology.IsVonNBounded 𝕜 (WeightedLp2Inductive 𝕜) _ _ _ (inductiveTopology 𝕜) S) :
    @IsCompact (WeightedLp2Inductive 𝕜) (inductiveTopology 𝕜)
      (@closure (WeightedLp2Inductive 𝕜) (inductiveTopology 𝕜) S) := by
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  have _ : SeparatingDual 𝕜 (WeightedLp2Inductive 𝕜) := separatingDual 𝕜
  let ι : ∀ n : ℕ, lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] WeightedLp2Inductive 𝕜 := fun n ↦
    ⟨incl 𝕜 n, TauCeti.FinalLocallyConvexTopology.continuous
      (fun m ↦ (incl 𝕜 m).restrictScalars ℝ) n⟩
  refine TauCeti.isCompact_closure_of_isVonNBounded_of_compact
    (T := fun _ : ℕ ↦ weightedDiagShift 𝕜) (ι := ι)
    (fun _ ↦ weightedDiagShift_isCompactOperator 𝕜)
    (fun n ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun (incl_comp_weightedDiagShift 𝕜 n) x)
    (incl_injective 𝕜) (incl_cover 𝕜)
    (fun ψ hψ ↦ (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun m ↦ (incl 𝕜 m).restrictScalars ℝ) ψ).mpr hψ)
    hS

/-- The kernel of `DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)` is closed in the
strict LF-space `DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)`. -/
theorem isClosed_ker (𝕜 : Type*) [RCLike 𝕜] :
    @IsClosed (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2))
      (DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2))
      (LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)) : Set _) := by
  let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  have _ : T2Space (WeightedLp2Inductive 𝕜) := t2Space 𝕜
  have hcont : Continuous (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)) := by
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun n ↦ DirectSum.lof ℝ ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2) n)
      (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))).mpr fun n ↦ ?_
    have hcomp : (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)) ∘
        DirectSum.lof ℝ ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2) n =
        (incl 𝕜 n).restrictScalars ℝ := by
      funext v
      change DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)
        (DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2) n v) = incl 𝕜 n v
      exact DirectSum.toModule_lof (R := 𝕜) (M := fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2) n v
    rw [hcomp]
    exact TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ (incl 𝕜 m).restrictScalars ℝ) n
  exact isClosed_singleton.preimage hcont

/-- **Quotient presentation of `WeightedLp2Inductive 𝕜`**: `WeightedLp2Inductive 𝕜` (with
`inductiveTopology 𝕜`) is continuously linearly equivalent to the Hausdorff quotient of the
strict LF-space `DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)` by the closed kernel of
`DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)`. -/
noncomputable def quotientEquiv (𝕜 : Type*) [RCLike 𝕜] :
    let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)
    let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
    ((DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) ⧸
      LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))) ≃L[𝕜]
        WeightedLp2Inductive 𝕜 :=
  DirectSum.quotientKerInductiveEquivOfCover (incl 𝕜) (incl_cover 𝕜)

/-- Evaluation of `WeightedLp2Inductive.quotientEquiv` on a quotient class
`Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientEquiv_apply (𝕜 : Type*) [RCLike 𝕜]
    (x : DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :
    quotientEquiv 𝕜
        (Submodule.Quotient.mk
          (p := LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))) x) =
      DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜) x := rfl

/-- Evaluation of `(WeightedLp2Inductive.quotientEquiv 𝕜).symm` on `incl 𝕜 n v`. -/
@[simp]
theorem quotientEquiv_symm_apply_incl (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) :
    let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)
    let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
    (quotientEquiv 𝕜).symm (incl 𝕜 n v) =
      (LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))).mkQ
        (DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2) n v) :=
  DirectSum.quotientKerInductiveEquiv_symm_apply_f (incl 𝕜) _ n v

/-- The quotient presentation of `WeightedLp2Inductive 𝕜` is Hausdorff (`T2Space`). -/
theorem t2Space_quotient (𝕜 : Type*) [RCLike 𝕜] :
    let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)
    T2Space ((DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) ⧸
      LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))) := by
  let _ : TopologicalSpace (DirectSum ℕ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ 𝕜) 2)
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  have _ : T2Space (WeightedLp2Inductive 𝕜) := t2Space 𝕜
  exact (quotientEquiv 𝕜).toHomeomorph.isEmbedding.t2Space

private lemma not_finiteDimensional_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) :=
    lp.linearIndependent_single_one
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

/-- No countable family of Fréchet spaces embedded linearly and topologically into
`WeightedLp2Inductive 𝕜` (under `inductiveTopology 𝕜`) can cover `WeightedLp2Inductive 𝕜`. -/
theorem not_cover_of_isFrechetSpace_isEmbedding (𝕜 : Type*) [RCLike 𝕜]
    (G : ℕ → Type*) [∀ m, AddCommGroup (G m)] [∀ m, Module 𝕜 (G m)]
    [∀ m, UniformSpace (G m)] [hG : ∀ m, IsFrechetSpace 𝕜 (G m)]
    (j : ∀ m, G m →ₗ[𝕜] WeightedLp2Inductive 𝕜)
    (hj_emb : ∀ m, @Topology.IsEmbedding (G m) (WeightedLp2Inductive 𝕜) _
      (inductiveTopology 𝕜) (j m)) :
    ¬ ∀ x : WeightedLp2Inductive 𝕜, ∃ m : ℕ, ∃ y : G m, j m y = x := by
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  have _ : T2Space (WeightedLp2Inductive 𝕜) := t2Space 𝕜
  intro hcover
  let K : ℕ × ℕ → Set (WeightedLp2Inductive 𝕜) :=
    fun nr ↦ closure (incl 𝕜 nr.1 '' Metric.closedBall 0 (nr.2 : ℝ))
  have hK_compact : ∀ nr : ℕ × ℕ, IsCompact (K nr) := fun nr ↦
    isCompact_closure_of_isVonNBounded 𝕜
      (TauCeti.FinalLocallyConvexTopology.isVonNBounded_image_closedBall (incl 𝕜) nr.1 (nr.2 : ℝ))
  have hK_cover : ⋃ nr : ℕ × ℕ, K nr = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, y, rfl⟩ := incl_cover 𝕜 x
    obtain ⟨r, hr⟩ := exists_nat_ge ‖y‖
    refine Set.mem_iUnion.mpr ⟨(n, r), subset_closure ⟨y, ?_, rfl⟩⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hG_fin : ∀ m : ℕ, FiniteDimensional 𝕜 (G m) := fun m ↦ by
    have _ : IsUniformAddGroup (G m) := (hG m).isUniformAddGroup
    have _ : T2Space (G m) := (hG m).t2Space
    have _ : CompleteSpace (G m) := (hG m).completeSpace
    have _ : BaireSpace (G m) := (hG m).baireSpace
    have _ : ContinuousSMul 𝕜 (G m) := (PolynormableSpace.withSeminorms 𝕜 (G m)).continuousSMul
    have hjm_hom : (j m).IsInjectiveTopologicalHomomorphism :=
      LinearMap.isInjectiveTopologicalHomomorphism_iff.mpr ⟨(hj_emb m).continuous, hj_emb m⟩
    have hjm_closed : IsClosed (Set.range (j m)) := hjm_hom.isClosed_range_of_completeSpace
    have hpre_compact : ∀ nr : ℕ × ℕ, IsCompact (j m ⁻¹' K nr) := fun nr ↦
      (hj_emb m).isInducing.isCompact_preimage hjm_closed (hK_compact nr)
    have hpre_closed : ∀ nr : ℕ × ℕ, IsClosed (j m ⁻¹' K nr) := fun nr ↦
      (hK_compact nr).isClosed.preimage (hj_emb m).continuous
    have hpre_cover : ⋃ nr : ℕ × ℕ, (j m ⁻¹' K nr) = Set.univ := by
      rw [← Set.preimage_iUnion, hK_cover, Set.preimage_univ]
    have _ : Nonempty (G m) := ⟨0⟩
    obtain ⟨nr, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hpre_closed hpre_cover
    exact FiniteDimensional.of_totallyBounded_nhds (𝕜 := 𝕜)
      (mem_interior_iff_mem_nhds.mp hx₀) (hpre_compact nr).totallyBounded
  let S : ℕ → Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun m ↦ (LinearMap.range (j m)).comap (incl 𝕜 0)
  have hS_fin : ∀ m : ℕ, FiniteDimensional 𝕜 (S m) := fun m ↦ by
    have _ : FiniteDimensional 𝕜 (G m) := hG_fin m
    have _ : FiniteDimensional 𝕜 (LinearMap.range (j m)) := Module.Finite.range (j m)
    let f : S m →ₗ[𝕜] LinearMap.range (j m) :=
      { toFun v := ⟨incl 𝕜 0 v.1, v.2⟩
        map_add' _ _ := Subtype.ext (map_add _ _ _)
        map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
    exact FiniteDimensional.of_injective f fun v₁ v₂ h ↦
      Subtype.ext (incl_injective 𝕜 0 (congr_arg Subtype.val h))
  have hS_closed : ∀ m : ℕ, IsClosed (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := fun m ↦ by
    have _ : FiniteDimensional 𝕜 (S m) := hS_fin m
    exact Submodule.isClosed_of_finiteDimensional (S m)
  have hS_cover : ⋃ m : ℕ, (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      let ⟨m, z, hz⟩ := hcover (incl 𝕜 0 y); Set.mem_iUnion.mpr ⟨m, z, hz⟩
  obtain ⟨m, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hS_closed hS_cover
  have hmem_nhds : (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hy₀
  have hzero_nhds : (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ 𝕜) 2) := by
    have hy₀_mem : y₀ ∈ S m := interior_subset hy₀
    have hpre : (fun z ↦ z + y₀) ⁻¹' (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) =
        (S m : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
      ext z
      simp only [Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun hz ↦ by simpa using (S m).sub_mem hz hy₀_mem, fun hz ↦ (S m).add_mem hz hy₀_mem⟩
    rw [← hpre]
    exact (continuous_add_const y₀).continuousAt.preimage_mem_nhds (by simpa using hmem_nhds)
  have htop : S m = ⊤ := (absorbent_nhds_zero (𝕜 := 𝕜) hzero_nhds).submodule_eq_top
  have _ : FiniteDimensional 𝕜 (S m) := hS_fin m
  exact not_finiteDimensional_lp_two 𝕜
    (FiniteDimensional.of_surjective (S m).subtype fun z ↦ ⟨⟨z, htop.symm ▸ trivial⟩, rfl⟩)

/-- **Intrinsic non-strictness of `WeightedLp2Inductive 𝕜`**: there exists no sequence of Fréchet
spaces `(G m)` with linear topological embeddings `j m : G m →ₗ[𝕜] WeightedLp2Inductive 𝕜` whose
ranges cover `WeightedLp2Inductive 𝕜`. Together with `WeightedLp2Inductive.quotientEquiv` and
`WeightedLp2Inductive.t2Space_quotient`, this shows that a Hausdorff quotient of a strict LF-space
need not be a strict LF-space. -/
theorem not_exists_strictFrechetExhaustion.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ¬ ∃ (G : ℕ → Type u)
      (_ : ∀ m, AddCommGroup (G m)) (_ : ∀ m, Module 𝕜 (G m))
      (_ : ∀ m, UniformSpace (G m)) (_ : ∀ m, IsFrechetSpace 𝕜 (G m))
      (j : ∀ m, G m →ₗ[𝕜] WeightedLp2Inductive 𝕜),
      (∀ m, @Topology.IsEmbedding (G m) (WeightedLp2Inductive 𝕜) _
        (inductiveTopology 𝕜) (j m)) ∧
      (∀ x : WeightedLp2Inductive 𝕜, ∃ m : ℕ, ∃ y : G m, j m y = x) := by
  rintro ⟨G, _, _, _, _, j, hj_emb, hcover⟩
  exact not_cover_of_isFrechetSpace_isEmbedding 𝕜 G j hj_emb hcover

end WeightedLp2Inductive

end WeightedLp2InductiveSpace
