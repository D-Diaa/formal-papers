module

public import PaperLib.InformationTheory.Coding.RankMetricAnticode.Basic

import PaperLib.InformationTheory.Coding.RankMetricAnticode.Meshulam

/-!
# Delsarte Optimal Rank-Metric Anticodes and Generalized Rank Weights

This module develops Delsarte optimal rank-metric anticodes and Ravagnani's Delsarte generalized
rank weights over an arbitrary field $F$:

1. **Delsarte optimal anticodes (`RankMetric.IsDelsarteOptimalAnticode`)**:
   - Subspaces $A \le M_{m \times n}(F)$ attaining equality in Meshulam's bound:
     $\dim_F A = \max(m, n)\,\mathrm{maxRank}(A)$.
   - Closure of Delsarte optimal anticodes under trace duality (`traceDual`) and classification
     when $m \le n$ via `RankMetric.isDelsarteOptimalAnticode_iff_colOrRow`.
2. **Delsarte generalized rank weights (`RankMetric.delsarteGenRankWeight`)**:
   - $d_j(C) = \min\{\mathrm{maxRank}(A) : A \text{ Delsarte optimal},\; \dim_F(C \cap A) \ge j\}$.
   - Proof that $d_1(C) = d_{\mathrm{rk}}(C)$ (`RankMetric.delsarteGenRankWeight_one`),
     monotonicity (`RankMetric.delsarteGenRankWeight_mono`), and the dimension-infimum
     characterization (`RankMetric.mul_delsarteGenRankWeight_eq_sInf_finrank`).

## Main declarations

* `RankMetric.IsDelsarteOptimalAnticode`, `RankMetric.isDelsarteOptimalAnticode_def`,
  `RankMetric.isDelsarteOptimalAnticode_iff`, `RankMetric.isDelsarteOptimalAnticode_bot`,
  `RankMetric.isDelsarteOptimalAnticode_top`,
  `RankMetric.isDelsarteOptimalAnticode_colSpaceSubmodule`,
  `RankMetric.isDelsarteOptimalAnticode_rowSpaceSubmodule`,
  `RankMetric.isDelsarteOptimalAnticode_iff_colOrRow`,
  `RankMetric.IsDelsarteOptimalAnticode.traceDual`.
* `RankMetric.delsarteGenRankWeight`, `RankMetric.delsarteGenRankWeight_def`,
  `RankMetric.exists_isDelsarteOptimalAnticode_eq_delsarteGenRankWeight`,
  `RankMetric.delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode`,
  `RankMetric.delsarteGenRankWeight_zero`, `RankMetric.delsarteGenRankWeight_mono`,
  `RankMetric.delsarteGenRankWeight_le_min`, `RankMetric.delsarteGenRankWeight_one`,
  `RankMetric.mul_delsarteGenRankWeight_eq_sInf_finrank`.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

section DelsarteAnticodes

variable {F : Type*} [Field F] {m n : ℕ}

/-- A linear subspace `A ≤ M_{m × n}(F)` is a *Delsarte optimal anticode* if it attains equality in
Meshulam's bound: `dim_F A = max m n * maxRank A`. -/
def IsDelsarteOptimalAnticode (A : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  Module.finrank F A = max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F))

/-- Definitional unfolding of `RankMetric.IsDelsarteOptimalAnticode`. -/
lemma isDelsarteOptimalAnticode_def (A : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsDelsarteOptimalAnticode A ↔
      Module.finrank F A = max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) := Iff.rfl

/-- Unfolding characterization of `RankMetric.IsDelsarteOptimalAnticode`. -/
@[simp, grind =] lemma isDelsarteOptimalAnticode_iff
    {A : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsDelsarteOptimalAnticode A ↔
      Module.finrank F A = max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) := Iff.rfl

/-- The zero submodule is a Delsarte optimal anticode. -/
lemma isDelsarteOptimalAnticode_bot :
    IsDelsarteOptimalAnticode (⊥ : Submodule F (Matrix (Fin m) (Fin n) F)) := by
  rw [isDelsarteOptimalAnticode_iff, finrank_bot, maxRank_bot, mul_zero]

/-- The full space `⊤` is a Delsarte optimal anticode. -/
lemma isDelsarteOptimalAnticode_top :
    IsDelsarteOptimalAnticode (⊤ : Submodule F (Matrix (Fin m) (Fin n) F)) := by
  rw [isDelsarteOptimalAnticode_iff, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one, Submodule.top_coe, maxRank_top]
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn, min_eq_left hmn, mul_comm]
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    rw [max_eq_left hnm, min_eq_right hnm]

/-- When `m ≤ n`, every column-space anticode `colSpaceSubmodule U` is Delsarte optimal. -/
lemma isDelsarteOptimalAnticode_colSpaceSubmodule (hmn : m ≤ n) (U : Submodule F (Fin m → F)) :
    IsDelsarteOptimalAnticode (colSpaceSubmodule (n := n) U) := by
  rw [isDelsarteOptimalAnticode_iff, max_eq_right hmn, finrank_colSpaceSubmodule,
    maxRank_colSpaceSubmodule_of_le hmn]

/-- When `n ≤ m`, every row-space anticode `rowSpaceSubmodule V` is Delsarte optimal. -/
lemma isDelsarteOptimalAnticode_rowSpaceSubmodule (hnm : n ≤ m) (V : Submodule F (Fin n → F)) :
    IsDelsarteOptimalAnticode (rowSpaceSubmodule (m := m) V) := by
  rw [isDelsarteOptimalAnticode_iff, max_eq_left hnm, finrank_rowSpaceSubmodule,
    maxRank_rowSpaceSubmodule_of_le hnm]

/-- Classification of Delsarte optimal anticodes when `m ≤ n`: they are precisely column-space
anticodes (or row-space anticodes when `m = n`). -/
theorem isDelsarteOptimalAnticode_iff_colOrRow (hmn : m ≤ n)
    (A : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsDelsarteOptimalAnticode A ↔
      (∃ U : Submodule F (Fin m → F),
        Module.finrank F U = maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∧
          A = colSpaceSubmodule U) ∨
      (m = n ∧ ∃ V : Submodule F (Fin n → F),
        Module.finrank F V = maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∧
          A = rowSpaceSubmodule V) := by
  rw [isDelsarteOptimalAnticode_iff, max_eq_right hmn]
  exact finrank_eq_mul_maxRank_iff A hmn

/-- Trace duality preserves Delsarte optimal anticodes. -/
theorem IsDelsarteOptimalAnticode.traceDual
    {A : Submodule F (Matrix (Fin m) (Fin n) F)} (hA : IsDelsarteOptimalAnticode A) :
    IsDelsarteOptimalAnticode (RankMetric.traceDual A) := by
  by_cases hmn : m ≤ n
  · rcases (isDelsarteOptimalAnticode_iff_colOrRow hmn A).mp hA with
        ⟨U, _, rfl⟩ | ⟨rfl, V, _, rfl⟩
    · obtain ⟨U', _, htr⟩ := traceDual_colSpaceSubmodule (n := n) U
      rw [htr]; exact isDelsarteOptimalAnticode_colSpaceSubmodule hmn U'
    · obtain ⟨V', _, htr⟩ := traceDual_rowSpaceSubmodule (m := m) V
      rw [htr]; exact isDelsarteOptimalAnticode_rowSpaceSubmodule le_rfl V'
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    let τ : Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
      { toFun := Matrix.transpose, invFun := Matrix.transpose,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let A' := A.map τ.toLinearMap
    have hA' : IsDelsarteOptimalAnticode A' := by
      rw [isDelsarteOptimalAnticode_iff] at hA ⊢
      have hfin : Module.finrank F A' = Module.finrank F A :=
        (Submodule.equivMapOfInjective _ τ.injective A).symm.finrank_eq
      have himg : (A' : Set (Matrix (Fin n) (Fin m) F)) =
          Matrix.transpose '' (A : Set (Matrix (Fin m) (Fin n) F)) := by
        ext B; simp only [SetLike.mem_coe, A', Submodule.mem_map, LinearEquiv.coe_toLinearMap,
          Set.mem_image]; rfl
      rw [hfin, himg, maxRank_transpose, max_comm n m, hA]
    rcases (isDelsarteOptimalAnticode_iff_colOrRow hnm A').mp hA' with
        ⟨U, _, hA'U⟩ | ⟨heq, _⟩
    · obtain ⟨U', _, htr⟩ := traceDual_colSpaceSubmodule (n := m) U
      have hdual_tr : RankMetric.traceDual A = rowSpaceSubmodule (m := m) U' := by
        have h1 : RankMetric.traceDual A' = colSpaceSubmodule (n := m) U' := hA'U ▸ htr
        ext B
        have hB : B ∈ RankMetric.traceDual A ↔ Bᵀ ∈ RankMetric.traceDual A' := by
          simp only [mem_traceDual_iff, A', Submodule.mem_map]
          constructor
          · rintro h _ ⟨M, hM, rfl⟩
            change ∑ i : Fin n, ∑ j : Fin m, M j i * B j i = 0
            rw [Finset.sum_comm]
            exact h M hM
          · intro h M hM
            have h0 := h Mᵀ ⟨M, hM, rfl⟩
            change ∑ i : Fin n, ∑ j : Fin m, M j i * B j i = 0 at h0
            rw [Finset.sum_comm]; exact h0
        rw [hB, h1, mem_colSpaceSubmodule, mem_rowSpaceSubmodule]
        exact forall_congr' fun i ↦ by
          have : Bᵀ.col i = B.row i := rfl
          rw [this]
      rw [hdual_tr]
      exact isDelsarteOptimalAnticode_rowSpaceSubmodule hnm U'
    · omega

/-- The `j`-th Delsarte generalized rank weight of a linear matrix code `C ≤ M_{m × n}(F)`:
the minimum `maxRank A` over all Delsarte optimal anticodes `A` intersecting `C` in dimension at
least `j` (returning `0` when `j > dim_F C`). -/
noncomputable def delsarteGenRankWeight (C : Submodule F (Matrix (Fin m) (Fin n) F)) (j : ℕ) :
    ℕ :=
  sInf {u : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
    IsDelsarteOptimalAnticode A ∧ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = u ∧
      j ≤ Module.finrank F ↥(C ⊓ A)}

/-- Definitional unfolding of `RankMetric.delsarteGenRankWeight`. -/
lemma delsarteGenRankWeight_def (C : Submodule F (Matrix (Fin m) (Fin n) F)) (j : ℕ) :
    delsarteGenRankWeight C j = sInf {u : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
      IsDelsarteOptimalAnticode A ∧ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = u ∧
        j ≤ Module.finrank F ↥(C ⊓ A)} := rfl

/-- When `j ≤ dim_F C`, there exists a Delsarte optimal anticode `A` attaining
`delsarteGenRankWeight C j` with `j ≤ dim_F (C ⊓ A)`. -/
lemma exists_isDelsarteOptimalAnticode_eq_delsarteGenRankWeight
    {C : Submodule F (Matrix (Fin m) (Fin n) F)} {j : ℕ} (hj : j ≤ Module.finrank F C) :
    ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
      IsDelsarteOptimalAnticode A ∧
        maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = delsarteGenRankWeight C j ∧
        j ≤ Module.finrank F ↥(C ⊓ A) := by
  have hne : {u : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
      IsDelsarteOptimalAnticode A ∧ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = u ∧
        j ≤ Module.finrank F ↥(C ⊓ A)}.Nonempty :=
    ⟨min m n, ⊤, isDelsarteOptimalAnticode_top, by rw [Submodule.top_coe, maxRank_top],
      by rw [inf_top_eq]; exact hj⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `delsarteGenRankWeight C j` from any admissible Delsarte optimal anticode. -/
lemma delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode
    {C A : Submodule F (Matrix (Fin m) (Fin n) F)} {j : ℕ}
    (hA : IsDelsarteOptimalAnticode A) (hj : j ≤ Module.finrank F ↥(C ⊓ A)) :
    delsarteGenRankWeight C j ≤ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) :=
  Nat.sInf_le ⟨A, hA, rfl, hj⟩

/-- The `0`-th Delsarte generalized rank weight is `0`. -/
@[simp] lemma delsarteGenRankWeight_zero (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    delsarteGenRankWeight C 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc delsarteGenRankWeight C 0 ≤ maxRank ((⊥ : Submodule F (Matrix (Fin m) (Fin n) F)) :
        Set (Matrix (Fin m) (Fin n) F)) :=
      delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode isDelsarteOptimalAnticode_bot
        (Nat.zero_le _)
    _ = 0 := maxRank_bot

/-- Monotonicity of Delsarte generalized rank weights for `j₁ ≤ j₂ ≤ dim_F C`. -/
lemma delsarteGenRankWeight_mono {C : Submodule F (Matrix (Fin m) (Fin n) F)} {j₁ j₂ : ℕ}
    (h12 : j₁ ≤ j₂) (hj2 : j₂ ≤ Module.finrank F C) :
    delsarteGenRankWeight C j₁ ≤ delsarteGenRankWeight C j₂ := by
  obtain ⟨A, hA, hmax, hdim⟩ := exists_isDelsarteOptimalAnticode_eq_delsarteGenRankWeight hj2
  rw [← hmax]
  exact delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode hA (h12.trans hdim)

/-- For `j ≤ dim_F C`, `delsarteGenRankWeight C j ≤ min m n`. -/
lemma delsarteGenRankWeight_le_min {C : Submodule F (Matrix (Fin m) (Fin n) F)} {j : ℕ}
    (hj : j ≤ Module.finrank F C) : delsarteGenRankWeight C j ≤ min m n := by
  have hj' : j ≤ Module.finrank F ↥(C ⊓ ⊤) := by rw [inf_top_eq]; exact hj
  have hle := delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode (C := C)
    isDelsarteOptimalAnticode_top hj'
  rwa [Submodule.top_coe, maxRank_top] at hle

/-- The first Delsarte generalized rank weight of a nonzero code equals its minimum rank distance:
`d_1(C) = matrixMinRankDist C`. -/
theorem delsarteGenRankWeight_one {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) :
    delsarteGenRankWeight C 1 = matrixMinRankDist C := by
  have h1 : 1 ≤ Module.finrank F C := by
    rw [Nat.one_le_iff_ne_zero]
    exact fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
  apply le_antisymm
  · obtain ⟨M, hMC, hMne, hMr⟩ := exists_rank_eq_matrixMinRankDist hC
    by_cases hmn : m ≤ n
    · let U := Submodule.span F (Set.range M.col)
      let A := colSpaceSubmodule (n := n) U
      have hA : IsDelsarteOptimalAnticode A := isDelsarteOptimalAnticode_colSpaceSubmodule hmn U
      have hmax : maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = matrixMinRankDist C := by
        rw [maxRank_colSpaceSubmodule_of_le hmn, ← Matrix.rank_eq_finrank_span_cols, hMr]
      have hMA : M ∈ A := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
      have hinf_ne : C ⊓ A ≠ ⊥ := fun h0 ↦
        hMne ((Submodule.mem_bot F).mp (h0 ▸ Submodule.mem_inf.mpr ⟨hMC, hMA⟩))
      have hdim1 : 1 ≤ Module.finrank F ↥(C ⊓ A) := by
        rw [Nat.one_le_iff_ne_zero]; exact fun h0 ↦ hinf_ne (Submodule.finrank_eq_zero.mp h0)
      exact hmax ▸ delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode hA hdim1
    · have hnm : n ≤ m := Nat.le_of_not_ge hmn
      let V := Submodule.span F (Set.range M.row)
      let A := rowSpaceSubmodule (m := m) V
      have hA : IsDelsarteOptimalAnticode A := isDelsarteOptimalAnticode_rowSpaceSubmodule hnm V
      have hmax : maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = matrixMinRankDist C := by
        rw [maxRank_rowSpaceSubmodule_of_le hnm, ← Matrix.rank_eq_finrank_span_row, hMr]
      have hMA : M ∈ A := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
      have hinf_ne : C ⊓ A ≠ ⊥ := fun h0 ↦
        hMne ((Submodule.mem_bot F).mp (h0 ▸ Submodule.mem_inf.mpr ⟨hMC, hMA⟩))
      have hdim1 : 1 ≤ Module.finrank F ↥(C ⊓ A) := by
        rw [Nat.one_le_iff_ne_zero]; exact fun h0 ↦ hinf_ne (Submodule.finrank_eq_zero.mp h0)
      exact hmax ▸ delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode hA hdim1
  · obtain ⟨A, _, hmax, hdim⟩ := exists_isDelsarteOptimalAnticode_eq_delsarteGenRankWeight h1
    have hinf_ne : C ⊓ A ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
    obtain ⟨M, hM, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    rw [Submodule.mem_inf] at hM
    exact (matrixMinRankDist_le_of_ne_zero hM.1 hMne).trans ((le_maxRank_of_mem hM.2).trans_eq hmax)

/-- Dimension-infimum characterization of Delsarte generalized rank weights:
`max m n * delsarteGenRankWeight C j` equals the minimum dimension of a Delsarte optimal anticode
intersecting `C` in dimension at least `j`. -/
theorem mul_delsarteGenRankWeight_eq_sInf_finrank
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) (j : ℕ) :
    max m n * delsarteGenRankWeight C j =
      sInf {dim : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
        IsDelsarteOptimalAnticode A ∧ Module.finrank F A = dim ∧
          j ≤ Module.finrank F ↥(C ⊓ A)} := by
  set S_u := {u : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
    IsDelsarteOptimalAnticode A ∧ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) = u ∧
      j ≤ Module.finrank F ↥(C ⊓ A)}
  set S_d := {dim : ℕ | ∃ A : Submodule F (Matrix (Fin m) (Fin n) F),
    IsDelsarteOptimalAnticode A ∧ Module.finrank F A = dim ∧
      j ≤ Module.finrank F ↥(C ⊓ A)}
  change max m n * sInf S_u = sInf S_d
  rcases S_u.eq_empty_or_nonempty with hSu | hSu
  · have hSd : S_d = ∅ := by
      ext dim; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and, S_d]
      intro A hA _ hj
      have : maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∈ S_u := ⟨A, hA, rfl, hj⟩
      rw [hSu] at this; exact this
    rw [hSu, hSd, Nat.sInf_empty, mul_zero]
  · have hu_mem : delsarteGenRankWeight C j ∈ S_u := Nat.sInf_mem hSu
    obtain ⟨A₀, hA₀, hmax₀, hj₀⟩ := hu_mem
    have hd_mem : max m n * delsarteGenRankWeight C j ∈ S_d :=
      ⟨A₀, hA₀, (isDelsarteOptimalAnticode_iff.mp hA₀).trans (congrArg _ hmax₀), hj₀⟩
    have hSd : S_d.Nonempty := ⟨_, hd_mem⟩
    apply le_antisymm
    · obtain ⟨A, hA, hdim, hj⟩ := Nat.sInf_mem hSd
      have hle : delsarteGenRankWeight C j ≤ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) :=
        delsarteGenRankWeight_le_of_isDelsarteOptimalAnticode hA hj
      change max m n * sInf S_u ≤ sInf S_d
      rw [← delsarteGenRankWeight_def]
      calc max m n * delsarteGenRankWeight C j
          ≤ max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) := Nat.mul_le_mul_left _ hle
        _ = Module.finrank F A := (isDelsarteOptimalAnticode_iff.mp hA).symm
        _ = sInf S_d := hdim
    · change sInf S_d ≤ max m n * sInf S_u
      rw [← delsarteGenRankWeight_def]
      exact Nat.sInf_le hd_mem

end DelsarteAnticodes

end RankMetric
