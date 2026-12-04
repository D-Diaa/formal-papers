/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Borsuk Partitions, Strict Ball Coverings, and Grünbaum's Number

Foundational metric and combinatorial infrastructure for Borsuk's partition problem and Grünbaum's
strict ball-covering problem on `EuclideanSpace ℝ (Fin n)`:

1. **Borsuk coverings, partitions, and `borsukNumber` ($b_n$)**:
   `IsBorsukCover`, `IsBorsukPartition`, `isBorsukPartition_iff_isBorsukCover`, monotonicity,
   closure, translation, nonzero scaling, and `LinearIsometryEquiv` invariance,
   `borsukAdmissibleSet`, `borsukAdmissibleSet_nonempty`, `borsukNumber`, and the compact
   unit-diameter reduction `borsukNumber_le_of_forall_isCompact_diam_eq_one`.
2. **Strict ball-covering number $N(A)$ and Grünbaum's number $g_n$**:
   `IsStrictUnitBallCover`, compactness shrinking
   `exists_closedBall_cover_lt_of_compact_openBall_cover`, bounded-to-compact uniform closed-ball
   reduction `exists_common_closedBall_cover_of_compact_openBall_cover`, `strictBallCoverNumber`
   ($N(A)$) with `strictBallCoverNumber_le_uniformBound`, `grunbaumSet` with `grunbaumSet_bddAbove`
   and `grunbaumSet_nonempty`, `grunbaumNumber` ($g_n$), and `borsukNumber_le_grunbaumNumber`.
3. **Regular simplex lower bound and exact dimensions $0$ and $1$**:
   Explicit $(n + 1)$-vertex regular simplex `regularSimplexVertex` with pairwise distances
   $\sqrt{2}$, pigeonhole bounds `add_one_le_borsukNumber` and `add_one_le_grunbaumNumber`, exact
   values `borsukNumber_zero`, `grunbaumNumber_zero`, `borsukNumber_one`, `grunbaumNumber_one`,
   and nontrivial positive and negative witnesses.

## Main declarations

* `PaperLib.EuclideanSpace.IsBorsukCover`, `PaperLib.EuclideanSpace.IsBorsukPartition`,
  `PaperLib.EuclideanSpace.isBorsukPartition_iff_isBorsukCover`.
* `PaperLib.EuclideanSpace.borsukAdmissibleSet`, `PaperLib.EuclideanSpace.borsukNumber`,
  `PaperLib.EuclideanSpace.borsukAdmissibleSet_nonempty`,
  `PaperLib.EuclideanSpace.borsukNumber_mem_borsukAdmissibleSet`,
  `PaperLib.EuclideanSpace.borsukNumber_le_iff`,
  `PaperLib.EuclideanSpace.le_borsukNumber_iff`,
  `PaperLib.EuclideanSpace.borsukNumber_le_of_forall_isCompact_diam_eq_one`.
* `PaperLib.EuclideanSpace.IsStrictUnitBallCover`,
  `PaperLib.EuclideanSpace.exists_closedBall_cover_lt_of_compact_openBall_cover`,
  `PaperLib.EuclideanSpace.exists_common_closedBall_cover_of_compact_openBall_cover`.
* `PaperLib.EuclideanSpace.strictBallCoverNumber`,
  `PaperLib.EuclideanSpace.strictBallCoverSet_nonempty`,
  `PaperLib.EuclideanSpace.strictBallCoverNumber_le_uniformBound`.
* `PaperLib.EuclideanSpace.grunbaumSet`, `PaperLib.EuclideanSpace.grunbaumNumber`,
  `PaperLib.EuclideanSpace.grunbaumSet_bddAbove`, `PaperLib.EuclideanSpace.grunbaumSet_nonempty`,
  `PaperLib.EuclideanSpace.grunbaumNumber_le_iff`,
  `PaperLib.EuclideanSpace.borsukNumber_le_grunbaumNumber`.
* `PaperLib.EuclideanSpace.regularSimplexVertex`,
  `PaperLib.EuclideanSpace.add_one_le_borsukNumber`,
  `PaperLib.EuclideanSpace.add_one_le_grunbaumNumber`,
  `PaperLib.EuclideanSpace.borsukNumber_zero`, `PaperLib.EuclideanSpace.grunbaumNumber_zero`,
  `PaperLib.EuclideanSpace.borsukNumber_one`, `PaperLib.EuclideanSpace.grunbaumNumber_one`.
-/

public section

open Set Metric
open scoped Function Pointwise

namespace PaperLib.EuclideanSpace

/-! ### Section 1: Borsuk Coverings, Borsuk Partitions, and `borsukNumber` -/

section BorsukCoverings

/-- A subset `A` of `EuclideanSpace ℝ (Fin n)` admits a **Borsuk cover** of size `k` if `A` is
covered by `k` bounded subsets each of metric diameter strictly less than `Metric.diam A`. -/
def IsBorsukCover {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
    A ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ Metric.diam (C i) < Metric.diam A

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsBorsukCover`. -/
theorem isBorsukCover_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukCover A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        A ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

@[grind =]
theorem isBorsukCover_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukCover A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        A ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

/-- A subset `A` of `EuclideanSpace ℝ (Fin n)` admits a **Borsuk partition** of size `k` if `A`
is the union of `k` pairwise disjoint subsets each of metric diameter strictly less than
`Metric.diam A`. -/
def IsBorsukPartition {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
    Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, Metric.diam (C i) < Metric.diam A

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsBorsukPartition`. -/
theorem isBorsukPartition_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukPartition A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

@[grind =]
theorem isBorsukPartition_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsBorsukPartition A k ↔
      ∃ C : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = A ∧ ∀ i, Metric.diam (C i) < Metric.diam A :=
  Iff.rfl

/-- Every Borsuk partition of a bounded set `A` is in particular a Borsuk cover of `A`. -/
theorem IsBorsukPartition.isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hpart : IsBorsukPartition A k) : IsBorsukCover A k := by
  rcases hpart with ⟨C, -, hUnion, hdiam⟩
  exact ⟨C, hUnion.symm.subset, fun i ↦ ⟨hA.subset (hUnion ▸ subset_iUnion C i), hdiam i⟩⟩

/-- A bounded set `A` in `EuclideanSpace ℝ (Fin n)` admits a Borsuk partition of size `k` if and
only if it admits a Borsuk cover of size `k`. -/
theorem isBorsukPartition_iff_isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) :
    IsBorsukPartition A k ↔ IsBorsukCover A k := by
  classical
  refine ⟨fun h ↦ h.isBorsukCover hA, ?_⟩
  rintro ⟨C, hcov, hpiece⟩
  refine ⟨fun i ↦ (A ∩ C i) \ ⋃ j : {j : Fin k // j < i}, C j.1, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hxi.1.2⟩)
    · exact hij rfl
    · exact hxi.2 (mem_iUnion.mpr ⟨⟨j, hgt⟩, hxj.1.2⟩)
  · refine Subset.antisymm (iUnion_subset fun _ ↦ Set.sdiff_subset.trans inter_subset_left) ?_
    intro x hxA
    have hex : ∃ n' : ℕ, ∃ h : n' < k, x ∈ C ⟨n', h⟩ :=
      let ⟨i, hi⟩ := mem_iUnion.mp (hcov hxA); ⟨i.1, i.2, hi⟩
    rcases Nat.find_spec hex with ⟨hn₀_lt, hx₀⟩
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, hn₀_lt⟩, ⟨hxA, hx₀⟩, ?_⟩
    simp only [mem_iUnion, Subtype.exists, not_exists]
    exact fun j hj hxj ↦ Nat.find_min hex hj ⟨j.2, hxj⟩
  · intro i
    exact (Metric.diam_mono (Set.sdiff_subset.trans inter_subset_right) (hpiece i).1).trans_lt
      (hpiece i).2

/-- Monotonicity of `IsBorsukCover` in the number of pieces when `0 < Metric.diam A`. -/
theorem IsBorsukCover.mono {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hkm : k ≤ m) (hdiam_pos : 0 < Metric.diam A) (hcov : IsBorsukCover A k) :
    IsBorsukCover A m := by
  rcases hcov with ⟨C, hcov, hpiece⟩
  refine ⟨fun i : Fin m ↦ if h : i.1 < k then C ⟨i.1, h⟩ else ∅, fun x hxA ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov hxA) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hkm⟩, by dsimp only; rwa [dite_eq_left i.2]⟩
  · dsimp only
    split_ifs with h
    · exact hpiece ⟨i.1, h⟩
    · rw [Metric.diam_empty]
      exact ⟨Bornology.isBounded_empty, hdiam_pos⟩

/-- Monotonicity of `IsBorsukCover` in the number of pieces when `1 ≤ k` (even if `diam A = 0`). -/
theorem IsBorsukCover.mono_of_pos {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hcov : IsBorsukCover A k) :
    IsBorsukCover A m := by
  rcases hcov with ⟨C, hcov, hpiece⟩
  refine ⟨fun i : Fin m ↦ if h : i.1 < k then C ⟨i.1, h⟩ else C ⟨0, hk⟩,
    fun x hxA ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov hxA) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hkm⟩, by dsimp only; rwa [dite_eq_left i.2]⟩
  · dsimp only
    split_ifs with h
    · exact hpiece ⟨i.1, h⟩
    · exact hpiece ⟨0, hk⟩

/-- A set `A` admits a Borsuk cover of size `k` if and only if `closure A` does. -/
theorem isBorsukCover_closure_iff {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsBorsukCover (closure A) k ↔ IsBorsukCover A k := by
  constructor
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨C, subset_closure.trans hcov, fun i ↦ ⟨(hpiece i).1, ?_⟩⟩
    simpa [Metric.diam_closure] using (hpiece i).2
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ closure (C i),
      (closure_mono hcov).trans (closure_iUnion_of_finite (f := C)).subset,
      fun i ↦ ⟨(hpiece i).1.closure, ?_⟩⟩
    simpa [Metric.diam_closure] using (hpiece i).2

/-- Translation invariance of `IsBorsukCover`. -/
theorem isBorsukCover_vadd_iff {n k : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (v +ᵥ A) k ↔ IsBorsukCover A k := by
  have hfwd : ∀ (w : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n))),
      IsBorsukCover S k → IsBorsukCover (w +ᵥ S) k := by
    intro w S ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ w +ᵥ C i, fun x hx ↦ ?_, fun i ↦ ⟨(hpiece i).1.vadd w, ?_⟩⟩
    · rcases mem_vadd_set.mp hx with ⟨y, hyS, rfl⟩
      rcases mem_iUnion.mp (hcov hyS) with ⟨i, hyi⟩
      exact mem_iUnion.mpr ⟨i, vadd_mem_vadd_set hyi⟩
    · simpa [diam_vadd] using (hpiece i).2
  exact ⟨fun h ↦ by simpa [neg_vadd_vadd] using hfwd (-v) (v +ᵥ A) h, hfwd v A⟩

/-- Nonzero scaling invariance of `IsBorsukCover`. -/
theorem isBorsukCover_smul_iff {n k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (c • A) k ↔ IsBorsukCover A k := by
  have hfwd : ∀ {r : ℝ} (_ : r ≠ 0) (S : Set (EuclideanSpace ℝ (Fin n))),
      IsBorsukCover S k → IsBorsukCover (r • S) k := by
    intro r hr S ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ r • C i, fun x hx ↦ ?_, fun i ↦ ⟨(hpiece i).1.smul₀ r, ?_⟩⟩
    · rcases mem_smul_set.mp hx with ⟨y, hyS, rfl⟩
      rcases mem_iUnion.mp (hcov hyS) with ⟨i, hyi⟩
      exact mem_iUnion.mpr ⟨i, smul_mem_smul_set hyi⟩
    · dsimp only
      rw [diam_smul₀, diam_smul₀, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_left (hpiece i).2 (abs_pos.mpr hr)
  refine ⟨fun h ↦ ?_, hfwd hc A⟩
  simpa [smul_smul, inv_mul_cancel₀ hc, one_smul] using hfwd (inv_ne_zero hc) (c • A) h

/-- Linear-isometry equivalence invariance of `IsBorsukCover`. -/
theorem isBorsukCover_image_linearIsometryEquiv {n m k : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsBorsukCover (e '' A) k ↔ IsBorsukCover A k := by
  constructor
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ e.symm '' C i, fun x hxA ↦ ?_,
      fun i ↦ ⟨e.symm.isometry.lipschitzWith.isBounded_image (hpiece i).1, ?_⟩⟩
    · rcases mem_iUnion.mp (hcov (mem_image_of_mem e hxA)) with ⟨i, hxi⟩
      exact mem_iUnion.mpr ⟨i, ⟨e x, hxi, e.symm_apply_apply x⟩⟩
    · dsimp only
      rw [e.symm.isometry.diam_image]
      have hdiam := (hpiece i).2
      rwa [e.isometry.diam_image] at hdiam
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ e '' C i, (image_mono hcov).trans (image_iUnion (f := e) (s := C)).subset,
      fun i ↦ ⟨e.isometry.lipschitzWith.isBounded_image (hpiece i).1, ?_⟩⟩
    dsimp only
    rw [e.isometry.diam_image, e.isometry.diam_image]
    exact (hpiece i).2

/-- The set of integers `k` such that every bounded subset `A` of `EuclideanSpace ℝ (Fin n)` with
positive diameter admits a Borsuk partition of size `k`. -/
def borsukAdmissibleSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∀ A : Set (EuclideanSpace ℝ (Fin n)),
    Bornology.IsBounded A → 0 < Metric.diam A → IsBorsukPartition A k}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.borsukAdmissibleSet`. -/
theorem borsukAdmissibleSet_def (n : ℕ) :
    borsukAdmissibleSet n =
      {k : ℕ | ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded A → 0 < Metric.diam A → IsBorsukPartition A k} := by
  rfl

@[grind =]
theorem mem_borsukAdmissibleSet_iff (n k : ℕ) :
    k ∈ borsukAdmissibleSet n ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded A → 0 < Metric.diam A → IsBorsukPartition A k :=
  Iff.rfl

/-- The **Borsuk number** `borsukNumber n` ($b_n$) of `EuclideanSpace ℝ (Fin n)`, defined as the
smallest natural number `k` such that every bounded subset of `EuclideanSpace ℝ (Fin n)` of
positive diameter admits a Borsuk partition into `k` pieces. -/
noncomputable def borsukNumber (n : ℕ) : ℕ :=
  sInf (borsukAdmissibleSet n)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.borsukNumber`. -/
theorem borsukNumber_def (n : ℕ) :
    borsukNumber n = sInf (borsukAdmissibleSet n) := by
  rfl

/-- Helper: every bounded set `A` with `Metric.diam A ≤ 1` is covered by a fixed finite number
`M` (depending only on `n`) of closed balls of radius `1 / 3`. -/
private lemma exists_uniform_one_third_ball_cover (n : ℕ) :
    ∃ M : ℕ, ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded A → Metric.diam A ≤ 1 →
        ∃ c : Fin M → EuclideanSpace ℝ (Fin n),
          A ⊆ ⋃ i, Metric.closedBall (c i) (1 / 3) := by
  classical
  obtain ⟨F, hF_cov⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).elim_finite_subcover
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Metric.ball y (1 / 3))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (by norm_num)⟩)
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun A hA hdiam ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ 0, empty_subset _⟩
  · refine ⟨fun i ↦ x₀ + (e i).1, fun x hxA ↦ ?_⟩
    have hx_dist : dist (x - x₀) 0 ≤ 1 := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hA hxA hx₀).trans hdiam
    rcases mem_iUnion₂.mp (hF_cov hx_dist) with ⟨y, hyF, hxy⟩
    refine mem_iUnion.mpr ⟨F.equivFin ⟨y, hyF⟩, ?_⟩
    dsimp only
    have he_eq : (e (F.equivFin ⟨y, hyF⟩)).1 = y := by simp [e]
    rw [he_eq, Metric.mem_closedBall, dist_eq_norm,
      show x - (x₀ + y) = (x - x₀) - y by abel, ← dist_eq_norm]
    exact hxy.le

/-- In every dimension `n`, `borsukAdmissibleSet n` is nonempty, guaranteeing that `borsukNumber n`
is never the vacuous `Nat.sInf ∅ = 0` default. -/
theorem borsukAdmissibleSet_nonempty (n : ℕ) : (borsukAdmissibleSet n).Nonempty := by
  obtain ⟨M, hM⟩ := exists_uniform_one_third_ball_cover n
  refine ⟨M, (mem_borsukAdmissibleSet_iff n M).mpr fun A hA hdiam ↦ ?_⟩
  rw [isBorsukPartition_iff_isBorsukCover hA]
  set d : ℝ := Metric.diam A
  have hd_ne : d ≠ 0 := hdiam.ne'
  have hscaled_diam : Metric.diam (d⁻¹ • A) = 1 := by
    rw [diam_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hdiam, inv_mul_cancel₀ hd_ne]
  obtain ⟨c, hcov⟩ := hM (d⁻¹ • A) (hA.smul₀ d⁻¹) hscaled_diam.le
  have hcov_scaled : IsBorsukCover (d⁻¹ • A) M := by
    refine ⟨fun i ↦ Metric.closedBall (c i) (1 / 3), hcov,
      fun _ ↦ ⟨Metric.isBounded_closedBall, ?_⟩⟩
    rw [hscaled_diam]
    exact (Metric.diam_closedBall (by norm_num)).trans_lt (by norm_num)
  simpa [smul_smul, mul_inv_cancel₀ hd_ne, one_smul] using
    (isBorsukCover_smul_iff hd_ne (d⁻¹ • A)).mpr hcov_scaled

/-- `borsukNumber n` belongs to `borsukAdmissibleSet n`. -/
theorem borsukNumber_mem_borsukAdmissibleSet (n : ℕ) :
    borsukNumber n ∈ borsukAdmissibleSet n :=
  Nat.sInf_mem (borsukAdmissibleSet_nonempty n)

/-- Upper bound characterization for `borsukNumber n`: `borsukNumber n ≤ k` if and only if
`k ∈ borsukAdmissibleSet n`. -/
theorem borsukNumber_le_iff {n k : ℕ} :
    borsukNumber n ≤ k ↔ k ∈ borsukAdmissibleSet n := by
  refine ⟨fun hbk A hA hdiam ↦ (isBorsukPartition_iff_isBorsukCover hA).mpr ?_, Nat.sInf_le⟩
  exact ((borsukNumber_mem_borsukAdmissibleSet n A hA hdiam).isBorsukCover hA).mono hbk hdiam

/-- Lower bound characterization for `borsukNumber n`: `k ≤ borsukNumber n` if and only if every
`m ∈ borsukAdmissibleSet n` satisfies `k ≤ m`. -/
theorem le_borsukNumber_iff {n k : ℕ} :
    k ≤ borsukNumber n ↔ ∀ m ∈ borsukAdmissibleSet n, k ≤ m :=
  le_csInf_iff' (borsukAdmissibleSet_nonempty n)

/-- **Compact unit-diameter reduction for `borsukNumber`**: if every compact set `K` in
`EuclideanSpace ℝ (Fin n)` with `Metric.diam K = 1` admits a Borsuk cover of size `k`, then
`borsukNumber n ≤ k`. -/
theorem borsukNumber_le_of_forall_isCompact_diam_eq_one {n k : ℕ}
    (hk : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → Metric.diam K = 1 → IsBorsukCover K k) :
    borsukNumber n ≤ k := by
  rw [borsukNumber_le_iff]
  intro A hA hdiam
  rw [isBorsukPartition_iff_isBorsukCover hA]
  set d : ℝ := Metric.diam A
  have hd_ne : d ≠ 0 := hdiam.ne'
  set K : Set (EuclideanSpace ℝ (Fin n)) := d⁻¹ • closure A
  have hK_diam : Metric.diam K = 1 := by
    rw [diam_smul₀, Metric.diam_closure, Real.norm_eq_abs, abs_inv, abs_of_pos hdiam,
      inv_mul_cancel₀ hd_ne]
  have hcov_cl : IsBorsukCover (d • K) k :=
    (isBorsukCover_smul_iff hd_ne K).mpr (hk K (hA.isCompact_closure.smul d⁻¹) hK_diam)
  have hcl_eq : d • K = closure A := by simp [K, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  rwa [hcl_eq, isBorsukCover_closure_iff] at hcov_cl

end BorsukCoverings

/-! ### Section 2: Strict Unit-Ball Coverings, $N(A)$, and Grünbaum's Number $g_n$ -/

section GrunbaumNumber

/-- A subset `A` of `EuclideanSpace ℝ (Fin n)` admits a **strict unit-ball cover** of size `k` if
there exist centers `c : Fin k → EuclideanSpace ℝ (Fin n)` and nonnegative radii `r : Fin k → ℝ`
with `2 * r i < 1` for all `i` such that `A ⊆ ⋃ i, Metric.closedBall (c i) (r i)`. -/
def IsStrictUnitBallCover {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
    (∀ i, 0 ≤ r i ∧ 2 * r i < 1) ∧ A ⊆ ⋃ i, Metric.closedBall (c i) (r i)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.IsStrictUnitBallCover`. -/
theorem isStrictUnitBallCover_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsStrictUnitBallCover A k ↔
      ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
        (∀ i, 0 ≤ r i ∧ 2 * r i < 1) ∧ A ⊆ ⋃ i, Metric.closedBall (c i) (r i) :=
  Iff.rfl

@[grind =]
theorem isStrictUnitBallCover_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsStrictUnitBallCover A k ↔
      ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
        (∀ i, 0 ≤ r i ∧ 2 * r i < 1) ∧ A ⊆ ⋃ i, Metric.closedBall (c i) (r i) :=
  Iff.rfl

/-- In any nontrivial Euclidean space (`[NeZero n]`), `IsStrictUnitBallCover A k` is equivalent to
covering `A` by `k` closed balls of nonnegative radii whose metric diameters are strictly less
than `1`. -/
theorem isStrictUnitBallCover_iff_diam_lt_one {n : ℕ} [NeZero n]
    (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsStrictUnitBallCover A k ↔
      ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : Fin k → ℝ),
        (∀ i, 0 ≤ r i ∧ Metric.diam (Metric.closedBall (c i) (r i)) < 1) ∧
          A ⊆ ⋃ i, Metric.closedBall (c i) (r i) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_neZero n⟩) h⟩⟩
  constructor
  · rintro ⟨c, r, hr, hcov⟩
    exact ⟨c, r, fun i ↦ ⟨(hr i).1,
      (Metric.diam_closedBall_eq (c i) (hr i).1).trans_lt (hr i).2⟩, hcov⟩
  · rintro ⟨c, r, hr, hcov⟩
    exact ⟨c, r, fun i ↦ ⟨(hr i).1,
      (Metric.diam_closedBall_eq (c i) (hr i).1) ▸ (hr i).2⟩, hcov⟩

/-- Every strict unit-ball cover of `A` induces a Borsuk cover of `A` whenever
`1 ≤ Metric.diam A`. -/
theorem IsStrictUnitBallCover.isBorsukCover {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hdiam : 1 ≤ Metric.diam A) (hcov : IsStrictUnitBallCover A k) :
    IsBorsukCover A k := by
  rcases hcov with ⟨c, r, hr, hsub⟩
  exact ⟨fun i ↦ Metric.closedBall (c i) (r i), hsub, fun i ↦ ⟨Metric.isBounded_closedBall,
    ((Metric.diam_closedBall (hr i).1).trans_lt (hr i).2).trans_le hdiam⟩⟩

/-- Monotonicity of `IsStrictUnitBallCover` in the number of balls `k`. -/
theorem IsStrictUnitBallCover.mono {n k m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hkm : k ≤ m) (hcov : IsStrictUnitBallCover A k) :
    IsStrictUnitBallCover A m := by
  rcases hcov with ⟨c, r, hr, hsub⟩
  refine ⟨fun i : Fin m ↦ if h : i.1 < k then c ⟨i.1, h⟩ else 0,
    fun i : Fin m ↦ if h : i.1 < k then r ⟨i.1, h⟩ else 0, fun i ↦ ?_, fun x hxA ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hr ⟨i.1, h⟩
    · norm_num
  · rcases mem_iUnion.mp (hsub hxA) with ⟨i, hxi⟩
    refine mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hkm⟩, ?_⟩
    dsimp only
    rwa [dite_eq_left i.2, dite_eq_left i.2]

/-- **Compactness shrinking lemma**: if a compact set `K` in `EuclideanSpace ℝ (Fin n)` is
covered by finitely many open balls `Metric.ball (c i) ρ` with `0 < ρ`, then there exists a single
radius `r` with `0 ≤ r` and `r < ρ` (hence common diameter `≤ 2 * r < 2 * ρ`) such that `K` is
covered by the closed balls `Metric.closedBall (c i) r`. -/
theorem exists_closedBall_cover_lt_of_compact_openBall_cover {n k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    {c : Fin k → EuclideanSpace ℝ (Fin n)} (hcov : K ⊆ ⋃ i, Metric.ball (c i) ρ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < ρ ∧ K ⊆ ⋃ i, Metric.closedBall (c i) r := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨ρ / 2, by positivity, half_lt_self hρ, empty_subset _⟩
  · rcases mem_iUnion.mp (hcov hx₀) with ⟨i₀, -⟩
    have : Nonempty (Fin k) := ⟨i₀⟩
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (c i)
    have hf_cont : Continuous f :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ ↦
        continuous_id.dist continuous_const
    obtain ⟨x_max, hx_max_mem, hx_max⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hf_cont.continuousOn
    refine ⟨f x_max, ?_, ?_, ?_⟩
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i ↦ dist x_max (c i)) with ⟨i, -, hi_eq⟩
      dsimp only [f]
      exact hi_eq ▸ dist_nonneg
    · rcases mem_iUnion.mp (hcov hx_max_mem) with ⟨j, hj⟩
      exact (Finset.inf'_le (fun i ↦ dist x_max (c i)) (Finset.mem_univ j)).trans_lt
        (Metric.mem_ball.mp hj)
    · intro x hxK
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i ↦ dist x (c i)) with ⟨i, -, hi_eq⟩
      exact mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (hi_eq ▸ hx_max hxK)⟩

/-- **Bounded-to-compact uniform closed-ball covering reduction**: if `0 < ρ` and every compact
set `K` in `EuclideanSpace ℝ (Fin n)` with `Metric.diam K = 1` can be covered by `k` open balls of
radius `ρ`, then every bounded set `A` with `Metric.diam A = 1` can be covered by `k` closed balls
of a common nonnegative radius `r` satisfying `2 * r < 2 * ρ` (and hence
`Metric.diam (Metric.closedBall (c i) r) < 2 * ρ`). -/
theorem exists_common_closedBall_cover_of_compact_openBall_cover {n k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hk : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → Metric.diam K = 1 →
        ∃ c : Fin k → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i, Metric.ball (c i) ρ) :
    ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded A → Metric.diam A = 1 →
        ∃ (c : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ),
          0 ≤ r ∧ 2 * r < 2 * ρ ∧
            (∀ i, Metric.diam (Metric.closedBall (c i) r) < 2 * ρ) ∧
            A ⊆ ⋃ i, Metric.closedBall (c i) r := by
  intro A hA hdiam
  have hcl_comp : IsCompact (closure A) := hA.isCompact_closure
  obtain ⟨c, hcov⟩ := hk (closure A) hcl_comp (by rw [Metric.diam_closure, hdiam])
  obtain ⟨r, hr_nonneg, hr_lt, hcov_closed⟩ :=
    exists_closedBall_cover_lt_of_compact_openBall_cover hcl_comp hρ hcov
  refine ⟨c, r, hr_nonneg, by linarith, fun i ↦ ?_, subset_closure.trans hcov_closed⟩
  exact (Metric.diam_closedBall hr_nonneg).trans_lt (by linarith)

/-- The **strict ball-covering number** `strictBallCoverNumber A` ($N(A)$) of a subset `A` of
`EuclideanSpace ℝ (Fin n)`, defined as the smallest natural number `k` such that `A` admits a
strict unit-ball cover of size `k`. -/
noncomputable def strictBallCoverNumber {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  sInf {k : ℕ | IsStrictUnitBallCover A k}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.strictBallCoverNumber`. -/
theorem strictBallCoverNumber_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    strictBallCoverNumber A = sInf {k : ℕ | IsStrictUnitBallCover A k} := by
  rfl

/-- Every bounded set `A` with `Metric.diam A ≤ 1` admits a strict unit-ball cover of size
bounded by a constant `M` depending only on `n`. -/
theorem strictBallCoverNumber_le_uniformBound (n : ℕ) :
    ∃ M : ℕ, ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded A → Metric.diam A ≤ 1 →
        IsStrictUnitBallCover A M ∧ strictBallCoverNumber A ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_one_third_ball_cover n
  refine ⟨M, fun A hA hdiam ↦ ?_⟩
  obtain ⟨c, hcov⟩ := hM A hA hdiam
  have hstrict : IsStrictUnitBallCover A M :=
    ⟨c, fun _ ↦ 1 / 3, fun _ ↦ ⟨by norm_num, by norm_num⟩, hcov⟩
  exact ⟨hstrict, Nat.sInf_le hstrict⟩

/-- For every bounded set `A` with `Metric.diam A ≤ 1`, the set of admissible strict unit-ball
cover sizes `{k | IsStrictUnitBallCover A k}` is nonempty. -/
theorem strictBallCoverSet_nonempty {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hdiam : Metric.diam A ≤ 1) :
    {k : ℕ | IsStrictUnitBallCover A k}.Nonempty :=
  let ⟨M, hM⟩ := strictBallCoverNumber_le_uniformBound n; ⟨M, (hM A hA hdiam).1⟩

/-- For every bounded set `A` with `Metric.diam A ≤ 1`, `A` admits a strict unit-ball cover of size
`strictBallCoverNumber A`. -/
theorem isStrictUnitBallCover_strictBallCoverNumber {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hdiam : Metric.diam A ≤ 1) :
    IsStrictUnitBallCover A (strictBallCoverNumber A) :=
  Nat.sInf_mem (strictBallCoverSet_nonempty hA hdiam)

/-- Upper bound characterization for `strictBallCoverNumber A` when `A` is bounded with
`Metric.diam A ≤ 1`. -/
theorem strictBallCoverNumber_le_iff {n k : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hdiam : Metric.diam A ≤ 1) :
    strictBallCoverNumber A ≤ k ↔ IsStrictUnitBallCover A k :=
  ⟨fun h ↦ (isStrictUnitBallCover_strictBallCoverNumber hA hdiam).mono h,
    fun h ↦ Nat.sInf_le (s := {m : ℕ | IsStrictUnitBallCover A m}) h⟩

/-- The **Grünbaum value set** `grunbaumSet n` ($\mathcal{G}_n$), consisting of all strict
ball-covering numbers `strictBallCoverNumber A` as `A` ranges over bounded subsets of
`EuclideanSpace ℝ (Fin n)` of metric diameter `1`. -/
def grunbaumSet (n : ℕ) : Set ℕ :=
  {strictBallCoverNumber A |
    (A : Set (EuclideanSpace ℝ (Fin n))) (_ : Bornology.IsBounded A ∧ Metric.diam A = 1)}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.grunbaumSet`. -/
theorem grunbaumSet_def (n : ℕ) :
    grunbaumSet n =
      {strictBallCoverNumber A |
        (A : Set (EuclideanSpace ℝ (Fin n))) (_ : Bornology.IsBounded A ∧ Metric.diam A = 1)} := by
  rfl

@[grind =]
theorem mem_grunbaumSet_iff (n m : ℕ) :
    m ∈ grunbaumSet n ↔
      ∃ A : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded A ∧ Metric.diam A = 1 ∧ strictBallCoverNumber A = m := by
  simp only [grunbaumSet, Set.mem_ofPred_eq, exists_prop, and_assoc]

/-- **Grünbaum's strict ball-covering number** `grunbaumNumber n` ($g_n$) in dimension `n`,
defined as `sSup (grunbaumSet n)`. -/
noncomputable def grunbaumNumber (n : ℕ) : ℕ :=
  sSup (grunbaumSet n)

/-- Definitional unfolding of `PaperLib.EuclideanSpace.grunbaumNumber`. -/
theorem grunbaumNumber_def (n : ℕ) :
    grunbaumNumber n = sSup (grunbaumSet n) := by
  rfl

/-- Unconditional upper-boundedness of `grunbaumSet n` in `ℕ`, ensuring `sSup (grunbaumSet n)` is
never degenerately unbounded. -/
theorem grunbaumSet_bddAbove (n : ℕ) : BddAbove (grunbaumSet n) := by
  obtain ⟨M, hM⟩ := strictBallCoverNumber_le_uniformBound n
  exact ⟨M, by rintro m ⟨A, ⟨hA, hdiam⟩, rfl⟩; exact (hM A hA hdiam.le).2⟩

/-- In every positive dimension `[NeZero n]`, `grunbaumSet n` is nonempty, witnessed by a
unit-diameter two-point set `{0, e₀}`. -/
theorem grunbaumSet_nonempty {n : ℕ} [NeZero n] : (grunbaumSet n).Nonempty := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {0, EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ 1}
  have hA_diam : Metric.diam A = 1 := by
    rw [Metric.diam_pair, dist_zero_left, PiLp.norm_single, norm_one]
  exact ⟨strictBallCoverNumber A,
    (mem_grunbaumSet_iff n _).mpr ⟨A, (Set.toFinite A).isBounded, hA_diam, rfl⟩⟩

/-- Every bounded set `A` in `EuclideanSpace ℝ (Fin n)` with `Metric.diam A = 1` satisfies
`strictBallCoverNumber A ≤ grunbaumNumber n`. -/
theorem strictBallCoverNumber_le_grunbaumNumber {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hdiam : Metric.diam A = 1) :
    strictBallCoverNumber A ≤ grunbaumNumber n :=
  le_csSup (grunbaumSet_bddAbove n)
    ((mem_grunbaumSet_iff n (strictBallCoverNumber A)).mpr ⟨A, hA, hdiam, rfl⟩)

/-- Upper bound characterization of `grunbaumNumber n` for positive dimensions `[NeZero n]`:
`grunbaumNumber n ≤ k` if and only if every bounded set `A` with `Metric.diam A = 1` admits a
strict unit-ball cover of size `k`. -/
theorem grunbaumNumber_le_iff {n k : ℕ} [NeZero n] :
    grunbaumNumber n ≤ k ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded A → Metric.diam A = 1 → IsStrictUnitBallCover A k := by
  constructor
  · intro hgk A hA hdiam
    exact (strictBallCoverNumber_le_iff hA hdiam.le).mp
      ((strictBallCoverNumber_le_grunbaumNumber hA hdiam).trans hgk)
  · intro hcov
    refine csSup_le (grunbaumSet_nonempty (n := n)) ?_
    rintro m ⟨A, ⟨hA, hdiam⟩, rfl⟩
    exact (strictBallCoverNumber_le_iff hA hdiam.le).mpr (hcov A hA hdiam)

/-- **Fundamental inequality $b_n \le g_n$**: in every dimension `n`, the Borsuk number is at most
Grünbaum's strict ball-covering number. -/
theorem borsukNumber_le_grunbaumNumber (n : ℕ) :
    borsukNumber n ≤ grunbaumNumber n := by
  by_cases hn : n = 0
  · subst hn
    have h0 : 0 ∈ borsukAdmissibleSet 0 := fun A _ hdiam ↦
      absurd hdiam (by simp [Metric.diam_subsingleton (fun x _ y _ ↦ Subsingleton.elim x y)])
    rw [borsukNumber_def, Nat.eq_zero_of_le_zero (Nat.sInf_le h0)]
    exact Nat.zero_le _
  · have : NeZero n := ⟨hn⟩
    refine borsukNumber_le_of_forall_isCompact_diam_eq_one fun K hK hdiam ↦ ?_
    exact ((grunbaumNumber_le_iff (n := n) (k := grunbaumNumber n)).mp le_rfl
      K hK.isBounded hdiam).isBorsukCover hdiam.ge

end GrunbaumNumber

/-! ### Section 3: Regular Simplex Lower Bound and Exact Dimensions `0` and `1` -/

section LowerBoundAndExactDimensions

/-- Vertices `regularSimplexVertex n : Fin (n + 1) → EuclideanSpace ℝ (Fin n)` of an explicit
regular `n`-simplex in `EuclideanSpace ℝ (Fin n)` (for `1 ≤ n`): the `n` standard orthonormal
basis vectors `EuclideanSpace.single i 1` (`i < n`) together with the apex
`((1 + √(n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1`. -/
noncomputable def regularSimplexVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  if h : i.1 < n then
    EuclideanSpace.single ⟨i.1, h⟩ 1
  else
    ((1 + Real.sqrt (n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1

/-- Definitional unfolding of `PaperLib.EuclideanSpace.regularSimplexVertex`. -/
theorem regularSimplexVertex_def (n : ℕ) (i : Fin (n + 1)) :
    regularSimplexVertex n i =
      if h : i.1 < n then
        EuclideanSpace.single ⟨i.1, h⟩ 1
      else
        ((1 + Real.sqrt (n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1 := by
  rfl

@[simp, grind =]
theorem regularSimplexVertex_castSucc {n : ℕ} (i : Fin n) :
    regularSimplexVertex n i.castSucc = EuclideanSpace.single i 1 := by
  simp [regularSimplexVertex, i.isLt]

@[simp, grind =]
theorem regularSimplexVertex_last (n : ℕ) :
    regularSimplexVertex n (Fin.last n) =
      ((1 + Real.sqrt (n + 1)) / n) • ∑ k : Fin n, EuclideanSpace.single k 1 := by
  simp [regularSimplexVertex]

/-- Auxiliary algebraic identity for the regular simplex apex coordinate `α = (1 + √(n + 1)) / n`:
`(α - 1)^2 + (n - 1) * α^2 = 2` for `1 ≤ n`. -/
private lemma regularSimplex_coord_identity {n : ℕ} (hn : 1 ≤ n) :
    let α : ℝ := (1 + Real.sqrt (n + 1)) / n
    (α - 1) ^ 2 + ((n : ℝ) - 1) * α ^ 2 = 2 := by
  intro α
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hnum : (1 + Real.sqrt ((n : ℝ) + 1)) ^ 2 - 2 * (1 + Real.sqrt ((n : ℝ) + 1)) + (n : ℝ) =
      2 * (n : ℝ) := by linear_combination hsq
  calc
    (α - 1) ^ 2 + ((n : ℝ) - 1) * α ^ 2 = (n : ℝ) * α ^ 2 - 2 * α + 1 := by ring
    _ = ((1 + Real.sqrt ((n : ℝ) + 1)) ^ 2 - 2 * (1 + Real.sqrt ((n : ℝ) + 1)) + (n : ℝ)) /
          (n : ℝ) := by dsimp only [α]; field_simp
    _ = (2 * (n : ℝ)) / (n : ℝ) := by rw [hnum]
    _ = 2 := mul_div_cancel_right₀ 2 hn_ne

/-- Squared norm between two distinct standard basis vectors in `EuclideanSpace ℝ (Fin n)`. -/
private lemma norm_sq_single_sub_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) -
      EuclideanSpace.single j 1‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left]
  simp [hij.symm]
  norm_num

/-- Squared norm between a standard basis vector and the regular simplex apex for `1 ≤ n`. -/
private lemma norm_sq_last_sub_single {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ‖regularSimplexVertex n (Fin.last n) - EuclideanSpace.single i 1‖ ^ 2 = 2 := by
  set α : ℝ := (1 + Real.sqrt (n + 1)) / n
  let ones : EuclideanSpace ℝ (Fin n) := ∑ m : Fin n, EuclideanSpace.single m 1
  have hones_sq : ‖ones‖ ^ 2 = n := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ k : Fin n, ones.ofLp k = 1 := fun k ↦ by simp [ones]
    simp [h1]
  have hinner : inner ℝ (α • ones) (EuclideanSpace.single i 1) = α := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp [ones]
  have hnorm_smul : ‖α • ones‖ ^ 2 = (n : ℝ) * α ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hones_sq, mul_comm]
  rw [regularSimplexVertex_last, show ((1 + Real.sqrt (n + 1)) / n) •
      ∑ k : Fin n, (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin n)) = α • ones from rfl,
    norm_sub_sq_real, hnorm_smul, hinner, PiLp.norm_single, norm_one, one_pow]
  have hid := regularSimplex_coord_identity hn
  dsimp only at hid
  linarith

/-- Every pair of distinct vertices of `regularSimplexVertex n` (for `1 ≤ n`) is at distance
`Real.sqrt 2`. -/
theorem dist_regularSimplexVertex_eq_sqrt_two {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    dist (regularSimplexVertex n i) (regularSimplexVertex n j) = Real.sqrt 2 := by
  have hsq : dist (regularSimplexVertex n i) (regularSimplexVertex n j) ^ 2 = 2 := by
    rw [dist_eq_norm]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' => rw [regularSimplexVertex_castSucc]; exact norm_sq_last_sub_single hn j'
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        rw [regularSimplexVertex_castSucc, norm_sub_rev]
        exact norm_sq_last_sub_single hn i'
      | cast j' =>
        rw [regularSimplexVertex_castSucc, regularSimplexVertex_castSucc]
        exact norm_sq_single_sub_single fun h ↦ hij (congrArg Fin.castSucc h)
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- For `1 ≤ n`, `Set.range (regularSimplexVertex n)` has metric diameter `Real.sqrt 2`. -/
theorem diam_range_regularSimplexVertex {n : ℕ} (hn : 1 ≤ n) :
    Metric.diam (Set.range (regularSimplexVertex n)) = Real.sqrt 2 := by
  let i₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij; simp
    · rw [dist_regularSimplexVertex_eq_sqrt_two hn hij]
  · rw [← dist_regularSimplexVertex_eq_sqrt_two hn h01]
    exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded ⟨i₀, rfl⟩ ⟨i₁, rfl⟩

/-- For `1 ≤ n`, `Set.range (regularSimplexVertex n)` admits no Borsuk cover of size `k ≤ n`. -/
theorem not_isBorsukCover_range_regularSimplexVertex {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ¬ IsBorsukCover (Set.range (regularSimplexVertex n)) k := by
  rintro ⟨C, hcov, hpiece⟩
  have hmem : ∀ i : Fin (n + 1), ∃ m : Fin k, regularSimplexVertex n i ∈ C m :=
    fun i ↦ mem_iUnion.mp (hcov ⟨i, rfl⟩)
  choose φ hφ using hmem
  obtain ⟨i, j, hij, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
    (by simp only [Fintype.card_fin]; omega)
  have hle : Real.sqrt 2 ≤ Metric.diam (C (φ i)) := by
    rw [← dist_regularSimplexVertex_eq_sqrt_two hn hij]
    exact Metric.dist_le_diam_of_mem (hpiece (φ i)).1 (hφ i) (hij_eq ▸ hφ j)
  have hlt := (hpiece (φ i)).2
  rw [diam_range_regularSimplexVertex hn] at hlt
  exact hlt.not_ge hle

/-- **Regular simplex lower bound on $b_n$**: for every `1 ≤ n`, `n + 1 ≤ borsukNumber n`. -/
theorem add_one_le_borsukNumber {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ borsukNumber n := by
  by_contra! hlt
  set S : Set (EuclideanSpace ℝ (Fin n)) := Set.range (regularSimplexVertex n)
  have hS_bdd : Bornology.IsBounded S := (Set.finite_range _).isBounded
  have hS_diam : 0 < Metric.diam S := by
    rw [diam_range_regularSimplexVertex hn]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact not_isBorsukCover_range_regularSimplexVertex hn (Nat.lt_succ_iff.mp hlt)
    ((borsukNumber_mem_borsukAdmissibleSet n S hS_bdd hS_diam).isBorsukCover hS_bdd)

/-- **Regular simplex lower bound on $g_n$**: for every `1 ≤ n`, `n + 1 ≤ grunbaumNumber n`. -/
theorem add_one_le_grunbaumNumber {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ grunbaumNumber n :=
  (add_one_le_borsukNumber hn).trans (borsukNumber_le_grunbaumNumber n)

/-- In dimension `0`, `borsukNumber 0 = 0`. -/
theorem borsukNumber_zero : borsukNumber 0 = 0 := by
  have h0 : 0 ∈ borsukAdmissibleSet 0 := fun A _ hdiam ↦
    absurd hdiam (by simp [Metric.diam_subsingleton (fun x _ y _ ↦ Subsingleton.elim x y)])
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- In dimension `0`, `grunbaumNumber 0 = 0`. -/
theorem grunbaumNumber_zero : grunbaumNumber 0 = 0 := by
  have hemp : grunbaumSet 0 = ∅ := by
    ext m
    simp only [mem_grunbaumSet_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A _ hdiam _
    rw [Metric.diam_subsingleton (fun x _ y _ ↦ Subsingleton.elim x y)] at hdiam
    norm_num at hdiam
  rw [grunbaumNumber, hemp, csSup_empty, Nat.bot_eq_zero]

/-- In dimension `1`, `grunbaumNumber 1 = 2`. -/
theorem grunbaumNumber_one : grunbaumNumber 1 = 2 := by
  refine le_antisymm (grunbaumNumber_le_iff.mpr fun A hA hdiam ↦ ?_)
    (add_one_le_grunbaumNumber le_rfl)
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at hdiam
    norm_num at hdiam
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hf_dist : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |f x - f y| := fun x y ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [f, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  have hf_le : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ 1 := fun x hx y hy ↦ by
    rw [← hf_dist x y, ← hdiam]
    exact Metric.dist_le_diam_of_mem hA hx hy
  have hf_bdd_above : BddAbove (f '' A) := by
    rcases hA_ne with ⟨x₀, hx₀⟩
    refine ⟨f x₀ + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_abs_self (f x - f x₀), hf_le x hx x₀ hx₀]
  have hf_bdd_below : BddBelow (f '' A) := by
    rcases hA_ne with ⟨x₀, hx₀⟩
    refine ⟨f x₀ - 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_abs_self (f x₀ - f x), hf_le x₀ hx₀ x hx]
  set a : ℝ := sInf (f '' A)
  set b : ℝ := sSup (f '' A)
  have hba : b ≤ a + 1 := by
    refine csSup_le (hA_ne.image f) ?_
    rintro _ ⟨x, hxA, rfl⟩
    have hle : f x - 1 ≤ a := by
      refine le_csInf (hA_ne.image f) ?_
      rintro _ ⟨y, hyA, rfl⟩
      linarith [le_abs_self (f x - f y), hf_le x hxA y hyA]
    linarith
  let c : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![EuclideanSpace.single 0 (a + 1 / 4), EuclideanSpace.single 0 (a + 3 / 4)]
  refine ⟨c, fun _ ↦ 1 / 3, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x hxA ↦ ?_⟩
  have hax : a ≤ f x := csInf_le hf_bdd_below ⟨x, hxA, rfl⟩
  have hxb : f x ≤ b := le_csSup hf_bdd_above ⟨x, hxA, rfl⟩
  by_cases hmid : f x ≤ a + 1 / 2
  · refine mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr ?_⟩
    rw [hf_dist, show f (c 0) = a + 1 / 4 by simp [c, f], abs_sub_le_iff]
    constructor <;> linarith
  · refine mem_iUnion.mpr ⟨1, Metric.mem_closedBall.mpr ?_⟩
    rw [hf_dist, show f (c 1) = a + 3 / 4 by simp [c, f], abs_sub_le_iff]
    constructor <;> linarith

/-- In dimension `1`, `borsukNumber 1 = 2`. -/
theorem borsukNumber_one : borsukNumber 1 = 2 :=
  le_antisymm ((borsukNumber_le_grunbaumNumber 1).trans grunbaumNumber_one.le)
    (add_one_le_borsukNumber le_rfl)

/-- Nontrivial positive witness: in `EuclideanSpace ℝ (Fin 1)`, the two-point unit-diameter set
`{0, EuclideanSpace.single 0 1}` admits a strict unit-ball cover, a Borsuk cover, and a Borsuk
partition of size `2`. -/
private theorem witness_pos_twoPoint_dim_one :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}
    IsStrictUnitBallCover A 2 ∧ IsBorsukCover A 2 ∧ IsBorsukPartition A 2 := by
  intro A
  have hA_bdd : Bornology.IsBounded A := (Set.toFinite A).isBounded
  have hA_diam : Metric.diam A = 1 := by
    rw [Metric.diam_pair, dist_zero_left, PiLp.norm_single, norm_one]
  have hstrict : IsStrictUnitBallCover A 2 := by
    refine ⟨![0, EuclideanSpace.single 0 1], fun _ ↦ 1 / 4,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    · exact mem_iUnion.mpr ⟨1, Metric.mem_closedBall_self (by norm_num)⟩
  have hcov : IsBorsukCover A 2 := hstrict.isBorsukCover hA_diam.ge
  exact ⟨hstrict, hcov, (isBorsukPartition_iff_isBorsukCover hA_bdd).mpr hcov⟩

/-- Nontrivial negative witness: in `EuclideanSpace ℝ (Fin 1)`, the two-point unit-diameter set
`{0, EuclideanSpace.single 0 1}` admits neither a Borsuk cover, nor a Borsuk partition, nor a
strict unit-ball cover of size `1`. -/
private theorem witness_neg_twoPoint_dim_one :
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}
    ¬ IsBorsukCover A 1 ∧ ¬ IsBorsukPartition A 1 ∧ ¬ IsStrictUnitBallCover A 1 := by
  intro A
  have hA_bdd : Bornology.IsBounded A := (Set.toFinite A).isBounded
  have hA_diam : Metric.diam A = 1 := by
    rw [Metric.diam_pair, dist_zero_left, PiLp.norm_single, norm_one]
  have hnot_cov : ¬ IsBorsukCover A 1 := by
    rintro ⟨C, hcov, hpiece⟩
    rcases mem_iUnion.mp (hcov (mem_insert 0 _)) with ⟨i, hi⟩
    rcases mem_iUnion.mp (hcov (mem_insert_of_mem _ (mem_singleton _))) with ⟨j, hj⟩
    cases Subsingleton.elim i j
    have hdist : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) = 1 := by
      rw [dist_zero_left, PiLp.norm_single, norm_one]
    have hle : (1 : ℝ) ≤ Metric.diam (C i) :=
      hdist ▸ Metric.dist_le_diam_of_mem (hpiece i).1 hi hj
    exact ((hA_diam ▸ (hpiece i).2 : Metric.diam (C i) < 1)).not_ge hle
  exact ⟨hnot_cov, (isBorsukPartition_iff_isBorsukCover hA_bdd).not.mpr hnot_cov,
    fun h ↦ hnot_cov (h.isBorsukCover hA_diam.ge)⟩

end LowerBoundAndExactDimensions

end PaperLib.EuclideanSpace
