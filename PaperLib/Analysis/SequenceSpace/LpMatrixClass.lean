module

public import PaperLib.Analysis.SequenceSpace.BKSpace

import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Operators out of $\ell^1$ and the $(\ell_1, \ell_p)$ Matrix Classes

This module develops the $\beta$-dual of $\ell_1$, the universal property and exact operator norm
of bounded linear operators out of $\ell^1(\mathbb{N}, \mathbb{K})$ into arbitrary normed and
Banach spaces, and the Hahn–Knopp–Lorentz–Maddox characterizations and operator norm formulas for
the infinite matrix classes $(\ell_1, \ell_p)$ ($1 \le p < \infty$) and $(\ell_1, \ell_\infty)$,
together with canonical positive and sharpness witnesses.

## Main declarations

* **$p$-summable sequence predicate**: `SequenceSpace.MemLpSeq`, `SequenceSpace.memLpSeq_def`,
  `SequenceSpace.memLpSeq_one_iff_memL1Seq`, and `SequenceSpace.range_lpToSeqLM_eq_memLpSeq`.
* **$\beta$-dual of $\ell_1$**: `SequenceSpace.mem_betaDual_l1_iff` and
  `SequenceSpace.betaDualNorm_lp_one_eq_supSeqNorm`.
* **Universal property and operator norm out of $\ell^1$**:
  `SequenceSpace.bddAbove_range_norm_lp_one_single`, `SequenceSpace.hasSum_lp_one_single_smul`,
  `SequenceSpace.opNorm_lp_one_eq_ciSup`, `SequenceSpace.ext_lp_one`,
  `SequenceSpace.clmOfLpOne`, `SequenceSpace.hasSum_clmOfLpOne`,
  `SequenceSpace.clmOfLpOne_single`, `SequenceSpace.clmOfLpOne_single_one`,
  `SequenceSpace.clmOfLpOne_apply`, `SequenceSpace.norm_clmOfLpOne`, and
  `SequenceSpace.eq_clmOfLpOne_iff`.
* **Hahn–Knopp–Lorentz–Maddox $(\ell_1, \ell_p)$ and $(\ell_1, \ell_\infty)$ matrix classes**:
  `SequenceSpace.memMatrixClass_lp_one_lp_iff`, `SequenceSpace.memMatrixClass_l1_lp_iff`,
  `SequenceSpace.memMatrixClass_l1_memLpSeq_iff`,
  `SequenceSpace.memMatrixClass_l1_memLpSeq_iff_exists_bound`,
  `SequenceSpace.norm_matrixTransformCLM_lp_one_lp`,
  `SequenceSpace.memMatrixClass_l1_lInfty_iff`,
  `SequenceSpace.memMatrixClass_l1_lInfty_iff_bddAbove`,
  `SequenceSpace.memMatrixClass_lp_one_lp_infty_iff`, and
  `SequenceSpace.norm_matrixTransformCLM_lp_one_lp_infty`.
* **Positive and sharpness witnesses**: `SequenceSpace.memMatrixClass_idMatrix_lp_one_lp`,
  `SequenceSpace.memMatrixClass_idMatrix_l1_lp`,
  `SequenceSpace.memMatrixClass_idMatrix_l1_memLpSeq`,
  `SequenceSpace.norm_matrixTransformCLM_idMatrix_lp_one_lp`,
  `SequenceSpace.memMatrixClass_constUnitRowMatrix_l1_lInfty`,
  `SequenceSpace.not_memMatrixClass_constUnitRowMatrix_l1_lp`, and
  `SequenceSpace.not_memMatrixClass_constUnitRowMatrix_l1_memLpSeq`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace SequenceSpace

/-! ### Section 1: $p$-summable sequence predicate `MemLpSeq` -/

section MemLpSeq

/-- Membership in $\ell_p$: scalar sequences whose coordinate norms are $p$-power summable
(`∑' n, ‖x n‖ ^ p < ∞`). -/
def MemLpSeq {𝕜 : Type*} [Norm 𝕜] (p : ℝ) (x : ℕ → 𝕜) : Prop :=
  Summable fun n ↦ ‖x n‖ ^ p

/-- Definitional unfolding of `MemLpSeq`. -/
@[grind =]
theorem memLpSeq_def {𝕜 : Type*} [Norm 𝕜] (p : ℝ) (x : ℕ → 𝕜) :
    MemLpSeq p x ↔ Summable fun n ↦ ‖x n‖ ^ p :=
  Iff.rfl

/-- At exponent `p = 1`, `MemLpSeq 1 x` coincides with `MemL1Seq x`. -/
@[simp, grind =]
theorem memLpSeq_one_iff_memL1Seq {𝕜 : Type*} [Norm 𝕜] (x : ℕ → 𝕜) :
    MemLpSeq 1 x ↔ MemL1Seq x := by
  simp [memLpSeq_def, memL1Seq_def]

/-- For `1 ≤ p < ∞`, the range of `lpToSeqLM 𝕜 p` is precisely `{x | MemLpSeq p.toReal x}`. -/
theorem range_lpToSeqLM_eq_memLpSeq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    Set.range (lpToSeqLM 𝕜 p) = {x | MemLpSeq p.toReal x} := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    have hfn : lpToSeqLM 𝕜 p f = ⇑f := funext (lpToSeqLM_apply 𝕜 p f)
    rw [Set.mem_ofPred_eq, hfn, memLpSeq_def]
    exact (memℓp_gen_iff hp₀).1 f.2
  · intro hx
    exact ⟨⟨x, memℓp_gen ((memLpSeq_def _ _).1 hx)⟩,
      funext fun n ↦ lpToSeqLM_apply 𝕜 p _ n⟩

end MemLpSeq

/-! ### Section 2: $\beta$-dual and $\beta$-dual norm of $\ell_1$ -/

section BetaDualL1

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma lpToSeqLM_single_one (p : ℝ≥0∞) (k : ℕ) :
    lpToSeqLM 𝕜 p (lp.single (E := fun _ : ℕ ↦ 𝕜) p k (1 : 𝕜)) = unitSeq k := by
  ext j
  simp [lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply]

private lemma betaDualCLM_lp_one_single {a : ℕ → 𝕜}
    (ha : a ∈ betaDual (Set.range (lpToSeqLM 𝕜 1))) (k : ℕ) :
    betaDualCLM (isBKSpace_lp_one 𝕜) ha (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜)) = a k := by
  rw [betaDualCLM_apply, lpToSeqLM_single_one]
  exact seriesLim_mul_unitSeq a k

/-- **$\beta$-dual of $\ell_1$**: over $\mathbb{R}$ or $\mathbb{C}$, `a ∈ ℓ₁^β` if and only if
`a ∈ ℓ_∞` (`MemLInftySeq a`). -/
theorem mem_betaDual_l1_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemL1Seq x} ↔ MemLInftySeq a := by
  constructor
  · intro ha
    rw [← range_lpToSeqLM_one 𝕜] at ha
    let f := betaDualCLM (isBKSpace_lp_one 𝕜) ha
    refine (memLInftySeq_def a).2 ⟨‖f‖, Set.forall_mem_range.2 fun k ↦ ?_⟩
    rw [← betaDualCLM_lp_one_single ha k]
    exact f.norm_apply_lp_single_le k
  · intro ha
    obtain ⟨M, hM⟩ := (memLInftySeq_def a).1 ha
    refine mem_betaDual_iff.2 fun x hx ↦ ?_
    have hsum : Summable fun k ↦ ‖a k * x k‖ :=
      (((memL1Seq_def x).1 hx).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (norm_nonneg _)
    exact ((memL1Seq_def _).2 hsum).memCSSeq

/-- **$\beta$-dual norm on $\ell_1$**: for every `a ∈ ℓ_∞`, its $\beta$-dual norm relative to
`lp (fun _ : ℕ ↦ 𝕜) 1` equals `supSeqNorm a` (`⨆ k, ‖a k‖`). -/
theorem betaDualNorm_lp_one_eq_supSeqNorm {a : ℕ → 𝕜} (ha : MemLInftySeq a) :
    betaDualNorm (lpToSeqLM 𝕜 1) a = supSeqNorm a := by
  have ha' : a ∈ betaDual (Set.range (lpToSeqLM 𝕜 1)) := by
    rw [range_lpToSeqLM_one 𝕜]
    exact (mem_betaDual_l1_iff a).2 ha
  rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_lp_one 𝕜) ha',
    ContinuousLinearMap.norm_eq_ciSup_norm_lp_single, supSeqNorm_def, iSup]
  simp_rw [betaDualCLM_lp_one_single ha']

end BetaDualL1

/-! ### Section 3: Universal property and operator norm out of $\ell^1$ -/

section LpOneOpNorm

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For any bounded linear operator `T : ℓ¹(ℕ, 𝕜) →L[𝕜] F`, the norms `‖T e⁽ᵛ⁾‖` are bounded above
by `‖T‖`. -/
theorem bddAbove_range_norm_lp_one_single (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F) :
    BddAbove (Set.range fun v : ℕ ↦ ‖T (lp.single 1 v 1)‖) :=
  ⟨‖T‖, Set.forall_mem_range.2 fun v ↦ by
    simpa [lp.norm_single (E := fun _ : ℕ ↦ 𝕜) zero_lt_one] using
      T.le_opNorm (lp.single 1 v (1 : 𝕜))⟩

/-- Every continuous linear operator `T : ℓ¹(ℕ, 𝕜) →L[𝕜] F` expands `T x` unconditionally as
`∑ x_v • T e⁽ᵛ⁾`. -/
theorem hasSum_lp_one_single_smul (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F)
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    HasSum (fun v : ℕ ↦ x v • T (lp.single 1 v 1)) (T x) := by
  have hfn : (fun v : ℕ ↦ x v • T (lp.single 1 v 1)) =
      (T ∘ fun v : ℕ ↦ lp.single 1 v (x v)) := by
    ext v
    rw [Function.comp_apply, ← T.map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hfn]
  exact (lp.hasSum_single ENNReal.one_ne_top x).map T T.continuous

/-- **Exact operator norm out of $\ell^1$**: for any normed space `F` over `𝕜` and any bounded
linear operator `T : ℓ¹(ℕ, 𝕜) →L[𝕜] F`, `‖T‖ = ⨆ v, ‖T e⁽ᵛ⁾‖`. -/
theorem opNorm_lp_one_eq_ciSup (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F) :
    ‖T‖ = ⨆ v : ℕ, ‖T (lp.single 1 v 1)‖ := by
  have hbdd := bddAbove_range_norm_lp_one_single T
  apply le_antisymm
  · set M : ℝ := ⨆ v : ℕ, ‖T (lp.single 1 v 1)‖
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_ciSup hbdd 0)
    refine ContinuousLinearMap.opNorm_le_bound T hM0 fun x ↦ ?_
    have hx_sum : Summable fun v : ℕ ↦ ‖x v‖ := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
    have hx_norm : ‖x‖ = ∑' v : ℕ, ‖x v‖ := by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp
    have hlim := (hasSum_lp_one_single_smul T x).tendsto_sum_nat.norm
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    calc ‖∑ v ∈ Finset.range N, x v • T (lp.single 1 v 1)‖
        ≤ ∑ v ∈ Finset.range N, ‖x v • T (lp.single 1 v 1)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.range N, M * ‖x v‖ := Finset.sum_le_sum fun v _ ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_ciSup hbdd v) (norm_nonneg _)
      _ = M * ∑ v ∈ Finset.range N, ‖x v‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ∑' v : ℕ, ‖x v‖ :=
          mul_le_mul_of_nonneg_left (hx_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hM0
      _ = M * ‖x‖ := by rw [hx_norm]
  · refine ciSup_le fun v ↦ ?_
    simpa [lp.norm_single (E := fun _ : ℕ ↦ 𝕜) zero_lt_one] using
      T.le_opNorm (lp.single 1 v (1 : 𝕜))

/-- Two continuous linear operators out of `ℓ¹(ℕ, 𝕜)` into `F` are equal iff they agree on every
standard unit coordinate vector `e⁽ᵛ⁾`. -/
theorem ext_lp_one {S T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F}
    (h : ∀ v : ℕ, S (lp.single 1 v 1) = T (lp.single 1 v 1)) :
    S = T := by
  ext x
  have h1 := hasSum_lp_one_single_smul S x
  simp_rw [h] at h1
  exact h1.unique (hasSum_lp_one_single_smul T x)

end LpOneOpNorm

section ClmOfLpOne

variable (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma summable_norm_smul_of_bddAbove {u : ℕ → F}
    (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖)) (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Summable fun v : ℕ ↦ ‖x v • u v‖ := by
  obtain ⟨C, hC⟩ := hu
  have hx : Summable fun v : ℕ ↦ ‖x v‖ := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
  refine (hx.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC ⟨v, rfl⟩) (norm_nonneg _)

variable [CompleteSpace F]

/-- **Universal bounded operator constructor out of $\ell^1$**: any norm-bounded sequence
`u : ℕ → F` in a Banach space `F` induces the continuous linear operator
`x ↦ ∑' v, x v • u v` from `lp (fun _ : ℕ ↦ 𝕜) 1` to `F`. -/
noncomputable def clmOfLpOne (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖)) :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F := by
  set C : ℝ := ⨆ v : ℕ, ‖u v‖
  have hC0 : 0 ≤ C := (norm_nonneg (u 0)).trans (le_ciSup hu 0)
  let L : lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] F :=
    { toFun x := ∑' v : ℕ, x v • u v
      map_add' x y := by
        simp_rw [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (summable_norm_smul_of_bddAbove 𝕜 hu x).of_norm.tsum_add
          (summable_norm_smul_of_bddAbove 𝕜 hu y).of_norm
      map_smul' c x := by
        simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_norm_smul_of_bddAbove 𝕜 hu x).of_norm.tsum_const_smul c }
  refine LinearMap.mkContinuous L C fun x ↦ ?_
  have hx : Summable fun v : ℕ ↦ ‖x v‖ := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
  have hx_norm : ‖x‖ = ∑' v : ℕ, ‖x v‖ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp
  have hns := summable_norm_smul_of_bddAbove 𝕜 hu x
  calc ‖∑' v : ℕ, x v • u v‖
      ≤ ∑' v : ℕ, ‖x v • u v‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' v : ℕ, C * ‖x v‖ := hns.tsum_le_tsum (fun v ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_ciSup hu v) (norm_nonneg _)) (hx.mul_left C)
    _ = C * ∑' v : ℕ, ‖x v‖ := tsum_mul_left
    _ = C * ‖x‖ := by rw [hx_norm]

variable {𝕜}

/-- Series expansion formula `clmOfLpOne 𝕜 u hu x = ∑' v, x v • u v`. -/
@[grind =]
theorem clmOfLpOne_apply (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖))
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    clmOfLpOne 𝕜 u hu x = ∑' v : ℕ, x v • u v :=
  (rfl)

/-- For every `x ∈ ℓ¹(ℕ, 𝕜)`, the series `∑ x_v • u_v` converges unconditionally to
`clmOfLpOne 𝕜 u hu x`. -/
theorem hasSum_clmOfLpOne (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖))
    (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    HasSum (fun v : ℕ ↦ x v • u v) (clmOfLpOne 𝕜 u hu x) :=
  (summable_norm_smul_of_bddAbove 𝕜 hu x).of_norm.hasSum

/-- Evaluating `clmOfLpOne 𝕜 u hu` on a single-coordinate vector `lp.single 1 v c` gives
`c • u v`. -/
@[simp, grind =]
theorem clmOfLpOne_single (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖))
    (v : ℕ) (c : 𝕜) :
    clmOfLpOne 𝕜 u hu (lp.single 1 v c) = c • u v := by
  rw [clmOfLpOne_apply]
  have hfn : (fun j : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 v c j • u j) =
      fun j : ℕ ↦ if j = v then c • u v else 0 := by
    ext j
    by_cases hj : j = v <;> simp [lp.single_apply, hj]
  rw [hfn, tsum_ite_eq]

/-- Evaluating `clmOfLpOne 𝕜 u hu` at the `v`-th unit coordinate vector recovers `u v`. -/
theorem clmOfLpOne_single_one (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖))
    (v : ℕ) :
    clmOfLpOne 𝕜 u hu (lp.single 1 v 1) = u v := by
  simp

/-- The operator norm of `clmOfLpOne 𝕜 u hu` is `⨆ v, ‖u v‖`. -/
@[simp, grind =]
theorem norm_clmOfLpOne (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖)) :
    ‖clmOfLpOne 𝕜 u hu‖ = ⨆ v : ℕ, ‖u v‖ := by
  rw [opNorm_lp_one_eq_ciSup]
  simp

/-- Uniqueness characterization of `clmOfLpOne`: a continuous linear operator `T` out of
`ℓ¹(ℕ, 𝕜)` equals `clmOfLpOne 𝕜 u hu` iff `T e⁽ᵛ⁾ = u v` for all `v : ℕ`. -/
theorem eq_clmOfLpOne_iff (u : ℕ → F) (hu : BddAbove (Set.range fun v : ℕ ↦ ‖u v‖))
    (T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] F) :
    T = clmOfLpOne 𝕜 u hu ↔ ∀ v : ℕ, T (lp.single 1 v 1) = u v :=
  ⟨fun h v ↦ by rw [h, clmOfLpOne_single_one],
    fun h ↦ ext_lp_one fun v ↦ by rw [h v, clmOfLpOne_single_one]⟩

end ClmOfLpOne

/-! ### Section 4: Hahn–Knopp–Lorentz–Maddox characterizations of $(\ell_1, \ell_p)$ and
$(\ell_1, \ell_\infty)$ -/

section MaddoxL1Lp

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma matrixTransformCLM_lp_one_single {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 p)))
    (v n : ℕ) :
    (matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p) hA
      (lp.single 1 v 1) : ℕ → 𝕜) n = A n v := by
  have h := congrFun (matrixTransformCLM_apply (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p) hA
    (lp.single 1 v 1)) n
  rwa [lpToSeqLM_apply, lpToSeqLM_single_one, matrixTransform_unitSeq] at h

/-- **Hahn–Knopp–Lorentz–Maddox theorem for $(\ell_1, \ell_p)$** (BK-space carrier form,
$1 \le p < \infty$): an infinite matrix `A` maps `lp (fun _ : ℕ ↦ 𝕜) 1` into
`lp (fun _ : ℕ ↦ 𝕜) p` if and only if every column of `A` is $p$-summable and the column
$\ell_p^p$-sums `∑' n, ‖A n v‖ ^ p.toReal` are bounded above. -/
theorem memMatrixClass_lp_one_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 p)) ↔
      (∀ v, Summable fun n ↦ ‖A n v‖ ^ p.toReal) ∧
        BddAbove (Set.range fun v ↦ ∑' n, ‖A n v‖ ^ p.toReal) := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  constructor
  · intro hA
    let L := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p) hA
    have hcol (v : ℕ) : Summable fun n ↦ ‖A n v‖ ^ p.toReal := by
      have hmem := (memℓp_gen_iff hp₀).1 (L (lp.single 1 v 1)).2
      have hfn : (fun n : ℕ ↦ ‖A n v‖ ^ p.toReal) =
          fun n : ℕ ↦ ‖(L (lp.single 1 v 1) : ℕ → 𝕜) n‖ ^ p.toReal :=
        funext fun n ↦ by dsimp only [L]; rw [matrixTransformCLM_lp_one_single hA v n]
      rwa [hfn]
    refine ⟨hcol, ⟨‖L‖ ^ p.toReal, Set.forall_mem_range.2 fun v ↦ ?_⟩⟩
    have htsum : ∑' n, ‖A n v‖ ^ p.toReal = ‖L (lp.single 1 v 1)‖ ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp₀]
      exact tsum_congr fun n ↦ by dsimp only [L]; rw [matrixTransformCLM_lp_one_single hA v n]
    rw [htsum]
    have hle : ‖L (lp.single 1 v 1)‖ ≤ ‖L‖ := by
      simpa [lp.norm_single (E := fun _ : ℕ ↦ 𝕜) zero_lt_one] using
        L.le_opNorm (lp.single 1 v (1 : 𝕜))
    exact Real.rpow_le_rpow (norm_nonneg _) hle hp₀.le
  · rintro ⟨hcol, M, hM⟩
    let M' : ℝ := max M 0
    have hM'0 : 0 ≤ M' := le_max_right M 0
    let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun v ↦ ⟨fun n ↦ A n v, memℓp_gen (hcol v)⟩
    have hu_le (v : ℕ) : ‖u v‖ ≤ M' ^ (1 / p.toReal) := by
      rw [lp.norm_eq_tsum_rpow hp₀]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        ((hM ⟨v, rfl⟩).trans (le_max_left M 0)) (by positivity)
    have hu : BddAbove (Set.range fun v ↦ ‖u v‖) := ⟨M' ^ (1 / p.toReal),
      Set.forall_mem_range.2 hu_le⟩
    have hrow (n : ℕ) : A n ∈ betaDual (Set.range (lpToSeqLM 𝕜 1)) := by
      rw [range_lpToSeqLM_one 𝕜, mem_betaDual_l1_iff, memLInftySeq_def]
      refine ⟨M' ^ (1 / p.toReal), Set.forall_mem_range.2 fun v ↦ ?_⟩
      exact (lp.norm_apply_le_norm hp_ne_zero (u v) n).trans (hu_le v)
    refine memMatrixClass_iff.2 ⟨hrow, ?_⟩
    rintro _ ⟨x, rfl⟩
    let T := clmOfLpOne 𝕜 u hu
    refine ⟨T x, funext fun n ↦ ?_⟩
    have hev := (hasSum_clmOfLpOne u hu x).map (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n)
      (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).continuous
    have hfn : ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) ∘ fun v : ℕ ↦ x v • u v) =
        fun v : ℕ ↦ A n v * x v := by
      ext v
      simp [u, mul_comm]
    rw [hfn] at hev
    rw [lpToSeqLM_apply, matrixTransform_apply]
    simp_rw [lpToSeqLM_apply]
    rw [seriesLim_eq_tsum_of_summable hev.summable]
    exact hev.tsum_eq.symm

/-- **Hahn–Knopp–Lorentz–Maddox theorem for $(\ell_1, \ell_p)$** ($1 \le p < \infty$):
`A ∈ ({x | MemL1Seq x}, range (lpToSeqLM 𝕜 p))` iff every column is $p$-summable and
`⨆ v, ∑' n, ‖A n v‖ ^ p.toReal < ∞`. -/
theorem memMatrixClass_l1_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} (Set.range (lpToSeqLM 𝕜 p)) ↔
      (∀ v, Summable fun n ↦ ‖A n v‖ ^ p.toReal) ∧
        BddAbove (Set.range fun v ↦ ∑' n, ‖A n v‖ ^ p.toReal) := by
  rw [← range_lpToSeqLM_one 𝕜, memMatrixClass_lp_one_lp_iff hp]

/-- Explicit upper-bound form of `memMatrixClass_l1_lp_iff` ($1 \le p < \infty$). -/
theorem memMatrixClass_l1_lp_iff_exists_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} (Set.range (lpToSeqLM 𝕜 p)) ↔
      (∀ v, Summable fun n ↦ ‖A n v‖ ^ p.toReal) ∧
        ∃ M : ℝ, ∀ v, ∑' n, ‖A n v‖ ^ p.toReal ≤ M := by
  rw [memMatrixClass_l1_lp_iff hp]
  exact ⟨fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, fun v ↦ hM ⟨v, rfl⟩⟩,
    fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, Set.forall_mem_range.2 hM⟩⟩

/-- **Hahn–Knopp–Lorentz–Maddox theorem for $(\ell_1, \ell_k)$** (sequence-predicate `BddAbove`
form for real exponent `1 ≤ k`): `A ∈ (ℓ₁, ℓ_k)` iff every column is $k$-summable and the column
sums `∑' n, ‖A n v‖ ^ k` are bounded above. -/
theorem memMatrixClass_l1_memLpSeq_iff {k : ℝ} (hk : 1 ≤ k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemLpSeq k x} ↔
      (∀ v, Summable fun n ↦ ‖A n v‖ ^ k) ∧
        BddAbove (Set.range fun v ↦ ∑' n, ‖A n v‖ ^ k) := by
  let p : ℝ≥0∞ := ENNReal.ofReal k
  have hp1 : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hk⟩
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = k := ENNReal.toReal_ofReal (zero_le_one.trans hk)
  rw [← htoReal, ← range_lpToSeqLM_eq_memLpSeq 𝕜 p hp_top, memMatrixClass_l1_lp_iff hp_top]

/-- **Hahn–Knopp–Lorentz–Maddox theorem for $(\ell_1, \ell_k)$** (explicit `∃ M` bound form for
real exponent `1 ≤ k`, with explicit column summability). -/
theorem memMatrixClass_l1_memLpSeq_iff_exists_bound {k : ℝ} (hk : 1 ≤ k) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemLpSeq k x} ↔
      (∀ v, Summable fun n ↦ ‖A n v‖ ^ k) ∧
        ∃ M : ℝ, ∀ v, ∑' n, ‖A n v‖ ^ k ≤ M := by
  rw [memMatrixClass_l1_memLpSeq_iff hk]
  exact ⟨fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, fun v ↦ hM ⟨v, rfl⟩⟩,
    fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, Set.forall_mem_range.2 hM⟩⟩

/-- **Exact operator norm of $A \in (\ell_1, \ell_p)$** ($1 \le p < \infty$):
`‖L_A‖_{ℓ¹ → ℓᵖ} = ⨆ v, (∑' n, ‖A n v‖ ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem norm_matrixTransformCLM_lp_one_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 p))) :
    ‖matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p) hA‖ =
      ⨆ v : ℕ, (∑' n : ℕ, ‖A n v‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [opNorm_lp_one_eq_ciSup]
  refine congrArg iSup (funext fun v ↦ ?_)
  rw [lp.norm_eq_tsum_rpow hp₀]
  exact congrArg (· ^ (1 / p.toReal))
    (tsum_congr fun n ↦ by rw [matrixTransformCLM_lp_one_single hA v n])

/-- **Characterization of $(\ell_1, \ell_\infty)$** (BK-space carrier form): `A` maps
`lp (fun _ : ℕ ↦ 𝕜) 1` into `lp (fun _ : ℕ ↦ 𝕜) ∞` iff `A` has uniformly bounded entries. -/
theorem memMatrixClass_lp_one_lp_infty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 ∞)) ↔
      ∃ M : ℝ, ∀ n v, ‖A n v‖ ≤ M := by
  rw [memMatrixClass_lp_infty_iff (isBKSpace_lp_one 𝕜) A]
  constructor
  · rintro ⟨hrow, M, hM⟩
    refine ⟨M, fun n v ↦ ?_⟩
    have hn : MemLInftySeq (A n) := by
      have h := hrow n
      rwa [range_lpToSeqLM_one 𝕜, mem_betaDual_l1_iff] at h
    have hle : betaDualNorm (lpToSeqLM 𝕜 1) (A n) ≤ M := hM ⟨n, rfl⟩
    rw [betaDualNorm_lp_one_eq_supSeqNorm hn] at hle
    exact (norm_apply_le_supSeqNorm hn v).trans hle
  · rintro ⟨M, hM⟩
    have hn (n : ℕ) : MemLInftySeq (A n) :=
      (memLInftySeq_def _).2 ⟨M, Set.forall_mem_range.2 (hM n)⟩
    refine ⟨fun n ↦ ?_, ⟨M, Set.forall_mem_range.2 fun n ↦ ?_⟩⟩
    · rw [range_lpToSeqLM_one 𝕜, mem_betaDual_l1_iff]
      exact hn n
    · rw [betaDualNorm_lp_one_eq_supSeqNorm (hn n)]
      exact supSeqNorm_le (hM n)

/-- **Characterization of $(\ell_1, \ell_\infty)$**: `A ∈ (ℓ₁, ℓ_∞)` iff `A` has uniformly
bounded entries (`∃ M, ∀ n v, ‖A n v‖ ≤ M`). -/
theorem memMatrixClass_l1_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemLInftySeq x} ↔
      ∃ M : ℝ, ∀ n v, ‖A n v‖ ≤ M := by
  rw [← range_lpToSeqLM_one 𝕜, ← range_lpToSeqLM_infty 𝕜, memMatrixClass_lp_one_lp_infty_iff]

/-- `BddAbove` form of `memMatrixClass_l1_lInfty_iff`: `A ∈ (ℓ₁, ℓ_∞)` iff the set of all entry
norms `‖A n v‖` is bounded above. -/
theorem memMatrixClass_l1_lInfty_iff_bddAbove (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemL1Seq x} {x | MemLInftySeq x} ↔
      BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖) := by
  rw [memMatrixClass_l1_lInfty_iff]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, Set.forall_mem_range.2 fun p ↦ hM p.1 p.2⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun n v ↦ hM ⟨(n, v), rfl⟩⟩⟩

/-- **Exact operator norm of $A \in (\ell_1, \ell_\infty)$**:
`‖L_A‖_{ℓ¹ → ℓ^∞} = ⨆ n, ⨆ v, ‖A n v‖`. -/
theorem norm_matrixTransformCLM_lp_one_lp_infty {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 ∞))) :
    ‖matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp_infty 𝕜) hA‖ =
      ⨆ n : ℕ, ⨆ v : ℕ, ‖A n v‖ := by
  rw [norm_matrixTransformCLM_lp_infty (isBKSpace_lp_one 𝕜) hA]
  refine congrArg iSup (funext fun n ↦ ?_)
  have hn : MemLInftySeq (A n) := by
    have h := (memMatrixClass_iff.1 hA).1 n
    rwa [range_lpToSeqLM_one 𝕜, mem_betaDual_l1_iff] at h
  rw [betaDualNorm_lp_one_eq_supSeqNorm hn, supSeqNorm_def, iSup]

end MaddoxL1Lp

/-! ### Section 5: Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness (BK-space carrier form): the infinite identity matrix `idMatrix` belongs to
$(\ell_1, \ell_p)$ for every $1 \le p \le \infty$. -/
theorem memMatrixClass_idMatrix_lp_one_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemMatrixClass (idMatrix : ℕ → ℕ → 𝕜)
      (Set.range (lpToSeqLM 𝕜 1)) (Set.range (lpToSeqLM 𝕜 p)) := by
  have hI : IsLowerTriangularMatrix (idMatrix : ℕ → ℕ → 𝕜) :=
    isLowerTriangularMatrix_def _ |>.2 fun _ _ h ↦ by simp [h.ne]
  refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x _ ↦ hI.memCSSeq_mul x n, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [matrixTransform_idMatrix]
  exact ⟨⟨x, x.2.of_exponent_ge Fact.out⟩,
    funext fun n ↦ by simp [lpToSeqLM_apply]⟩

/-- Positive witness: `idMatrix` belongs to `({x | MemL1Seq x}, range (lpToSeqLM 𝕜 p))` for every
$1 \le p \le \infty$. -/
theorem memMatrixClass_idMatrix_l1_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemMatrixClass (idMatrix : ℕ → ℕ → 𝕜) {x | MemL1Seq x} (Set.range (lpToSeqLM 𝕜 p)) := by
  rw [← range_lpToSeqLM_one 𝕜]
  exact memMatrixClass_idMatrix_lp_one_lp 𝕜 p

/-- Positive witness (sequence-predicate form): `idMatrix ∈ (ℓ₁, ℓ_k)` for every real `1 ≤ k`. -/
theorem memMatrixClass_idMatrix_l1_memLpSeq (𝕜 : Type*) [RCLike 𝕜] {k : ℝ} (hk : 1 ≤ k) :
    MemMatrixClass (idMatrix : ℕ → ℕ → 𝕜) {x | MemL1Seq x} {x | MemLpSeq k x} := by
  let p : ℝ≥0∞ := ENNReal.ofReal k
  have hp1 : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hk⟩
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = k := ENNReal.toReal_ofReal (zero_le_one.trans hk)
  rw [← htoReal, ← range_lpToSeqLM_eq_memLpSeq 𝕜 p hp_top]
  exact memMatrixClass_idMatrix_l1_lp 𝕜 p

/-- Positive norm witness: the canonical inclusion operator `ℓ¹(ℕ, 𝕜) →L[𝕜] ℓᵖ(ℕ, 𝕜)` induced by
`idMatrix` has exact operator norm `1` for every $1 \le p \le \infty$. -/
theorem norm_matrixTransformCLM_idMatrix_lp_one_lp (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p)
      (memMatrixClass_idMatrix_lp_one_lp 𝕜 p)‖ = 1 := by
  let L := matrixTransformCLM (isBKSpace_lp_one 𝕜) (isBKSpace_lp 𝕜 p)
    (memMatrixClass_idMatrix_lp_one_lp 𝕜 p)
  change ‖L‖ = 1
  rw [opNorm_lp_one_eq_ciSup]
  have hsingle (v : ℕ) : L (lp.single 1 v 1) = lp.single p v 1 := by
    apply lpToSeqLM_injective 𝕜 p
    rw [matrixTransformCLM_apply, matrixTransform_idMatrix, lpToSeqLM_single_one,
      lpToSeqLM_single_one]
  simp_rw [hsingle, lp.norm_single (E := fun _ : ℕ ↦ 𝕜) (zero_lt_one.trans_le Fact.out), norm_one]
  exact ciSup_const

/-- Entrywise-boundedness witness: the rank-1 constant-column matrix `fun _ ↦ unitSeq k₀`
(`C^{(k₀)}_{n,k} = δ_{k,k₀}`) belongs to $(\ell_1, \ell_\infty)$. -/
theorem memMatrixClass_constUnitRowMatrix_l1_lInfty {𝕜 : Type*} [RCLike 𝕜] (k₀ : ℕ) :
    MemMatrixClass (fun _ : ℕ ↦ unitSeq (𝕜 := 𝕜) k₀) {x | MemL1Seq x} {x | MemLInftySeq x} := by
  rw [memMatrixClass_l1_lInfty_iff]
  refine ⟨1, fun _ k ↦ ?_⟩
  rw [unitSeq_apply]
  split_ifs <;> simp

/-- **Sharpness / negative witness**: although `fun _ ↦ unitSeq k₀` (`C^{(k₀)}_{n,k} = δ_{k,k₀}`)
has bounded entries and lies in $(\ell_1, \ell_\infty)$, it does not belong to $(\ell_1, \ell_p)$
for any finite exponent `p ≠ ∞`. -/
theorem not_memMatrixClass_constUnitRowMatrix_l1_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (hp : p ≠ ∞) (k₀ : ℕ) :
    ¬ MemMatrixClass (fun _ : ℕ ↦ unitSeq (𝕜 := 𝕜) k₀)
        {x | MemL1Seq x} (Set.range (lpToSeqLM 𝕜 p)) := by
  intro hA
  have hk₀ : unitSeq (𝕜 := 𝕜) k₀ ∈ {x | MemL1Seq x} := (memFinSeq_unitSeq k₀).memL1Seq
  obtain ⟨y, hy⟩ := (memMatrixClass_iff.1 hA).2 (unitSeq k₀) hk₀
  have hy_const : (y : ℕ → 𝕜) = constOneSeq := by
    ext n
    have h := congrFun hy n
    rw [lpToSeqLM_apply, matrixTransform_unitSeq, unitSeq_self] at h
    rw [h, constOneSeq_apply]
  have hmem : Memℓp (constOneSeq : ℕ → 𝕜) p := hy_const ▸ y.2
  rcases eq_or_ne p 0 with rfl | hp0
  · exact not_memFinSeq_constOneSeq ((memFinSeq_def _).2 (memℓp_zero_iff.1 hmem))
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hsum := (memℓp_gen_iff hp₀).1 hmem
    simp only [constOneSeq_apply, norm_one, Real.one_rpow] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- **Sharpness / negative witness** (sequence-predicate form): `fun _ ↦ unitSeq k₀` does not
belong to $(\ell_1, \ell_k)$ for any real exponent `k : ℝ`. -/
theorem not_memMatrixClass_constUnitRowMatrix_l1_memLpSeq {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ) (k₀ : ℕ) :
    ¬ MemMatrixClass (fun _ : ℕ ↦ unitSeq (𝕜 := 𝕜) k₀)
        {x | MemL1Seq x} {x | MemLpSeq k x} := by
  intro hA
  have hk₀ : unitSeq (𝕜 := 𝕜) k₀ ∈ {x | MemL1Seq x} := (memFinSeq_unitSeq k₀).memL1Seq
  have hmem := (memLpSeq_def _ _).1 ((memMatrixClass_iff.1 hA).2 (unitSeq k₀) hk₀)
  simp only [matrixTransform_unitSeq, unitSeq_self, norm_one, Real.one_rpow] at hmem
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hmem.tendsto_atTop_zero)

end Witnesses

end SequenceSpace
