/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.BorsukCovering.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Borsuk Set-Covering Number on Euclidean Space

Defines the Borsuk set-covering number `PaperLib.EuclideanSpace.borsukCoveringNumber`
($b(A) \in \mathbb{N} \cup \{\infty\}$) of a subset `A` of `EuclideanSpace ℝ (Fin n)` as the
extended-natural-number infimum of cover sizes `m` admitting a
`PaperLib.EuclideanSpace.IsBorsukCover A m` (from `PaperLib.Geometry.Convex.BorsukCovering.Basic`),
and establishes its API:

1. **Definition and degenerate / boundary behavior**: `borsukCoveringNumber_def`,
   `borsukCoveringNumber_empty` (`b(∅) = 0`), `borsukCoveringNumber_eq_zero_iff`,
   `borsukCoveringNumber_eq_top_of_diam_eq_zero` (handling nonempty zero-diameter sets such as
   singletons and unbounded sets without `Nat.sInf ∅ = 0` artifacts),
   `borsukCoveringNumber_eq_top_of_not_isBounded`, and `borsukCoveringNumber_singleton`.
2. **Order, finiteness, and exact characterization**: `borsukCoveringNumber_le_of_isBorsukCover`,
   `borsukCoveringNumber_le_iff_isBorsukCover` (for `0 < Metric.diam A`),
   `borsukCoveringNumber_ne_top_of_isBounded_of_diam_pos`,
   `isBorsukCover_toNat_borsukCoveringNumber`, `borsukCoveringNumber_le_borsukNumber`,
   `borsukCoveringNumber_le_strictBallCoverNumber`, `two_le_borsukCoveringNumber_of_nonempty`,
   `not_isBorsukCover_iff_lt_borsukCoveringNumber`, and `borsukCoveringNumber_eq_iff`.
3. **Invariances and partition bridge**: invariance under `closure`, translation (`vadd`), nonzero
   scaling (`smul`), and `LinearIsometryEquiv` images, together with
   `borsukCoveringNumber_le_iff_isBorsukPartition`.
4. **Exact evaluations**: `borsukCoveringNumber_pair` (`b({x, y}) = 2` for `x ≠ y`),
   `borsukCoveringNumber_twoPoint_dim_one` (`b({0, e₀}) = 2` in `EuclideanSpace ℝ (Fin 1)`),
   and `borsukCoveringNumber_range_regularSimplexVertex`
   (`b(range (regularSimplexVertex n)) = n + 1` for `1 ≤ n`).

## Main declarations

* `PaperLib.EuclideanSpace.borsukCoveringNumber`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_def`.
* `PaperLib.EuclideanSpace.isBorsukCover_empty_iff`,
  `PaperLib.EuclideanSpace.not_isBorsukCover_one`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_empty`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_eq_zero_iff`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_eq_top_of_diam_eq_zero`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_eq_top_of_not_isBounded`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_singleton`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_eq_top_iff`.
* `PaperLib.EuclideanSpace.borsukCoveringNumber_le_of_isBorsukCover`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_le_iff_isBorsukCover`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_ne_top_of_isBounded_of_diam_pos`,
  `PaperLib.EuclideanSpace.isBorsukCover_toNat_borsukCoveringNumber`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_le_borsukNumber`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_le_strictBallCoverNumber`,
  `PaperLib.EuclideanSpace.two_le_borsukCoveringNumber_of_nonempty`,
  `PaperLib.EuclideanSpace.not_isBorsukCover_iff_lt_borsukCoveringNumber`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_eq_iff`.
* `PaperLib.EuclideanSpace.borsukCoveringNumber_closure`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_vadd`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_smul`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_image_linearIsometryEquiv`.
* `PaperLib.EuclideanSpace.borsukCoveringNumber_le_of_isBorsukPartition`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_le_iff_isBorsukPartition`,
  `PaperLib.EuclideanSpace.isBorsukPartition_toNat_borsukCoveringNumber`.
* `PaperLib.EuclideanSpace.borsukCoveringNumber_pair`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_twoPoint_dim_one`,
  `PaperLib.EuclideanSpace.borsukCoveringNumber_range_regularSimplexVertex`.
-/

public section

open Set Metric
open scoped Function Pointwise

namespace PaperLib.EuclideanSpace

/-! ### Section 1: Definition and Degenerate Cases -/

section DefinitionAndDegenerate

/-- The **Borsuk set-covering number** `borsukCoveringNumber A` ($b(A) \in \mathbb{N}_\infty$) of
a subset `A` of `EuclideanSpace ℝ (Fin n)`, defined in `ℕ∞` as the infimum of all `m : ℕ`
for which `IsBorsukCover A m` holds. Using `ℕ∞` evaluates to `⊤` whenever no Borsuk cover exists
(in particular, for nonempty zero-diameter sets such as singletons and unbounded sets), avoiding
the `Nat.sInf ∅ = 0` artifact. -/
noncomputable def borsukCoveringNumber {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | IsBorsukCover A m})

/-- Definitional unfolding of `PaperLib.EuclideanSpace.borsukCoveringNumber`. -/
theorem borsukCoveringNumber_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber A = sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | IsBorsukCover A m}) :=
  (rfl)

/-- The empty set admits a Borsuk cover of size `k` if and only if `k = 0`. -/
theorem isBorsukCover_empty_iff {n k : ℕ} :
    IsBorsukCover (∅ : Set (EuclideanSpace ℝ (Fin n))) k ↔ k = 0 := by
  rw [isBorsukCover_iff]
  constructor
  · rintro ⟨C, -, hpiece⟩
    by_contra hk
    have hlt := (hpiece ⟨0, Nat.pos_of_ne_zero hk⟩).2
    rw [Metric.diam_empty] at hlt
    exact hlt.not_ge Metric.diam_nonneg
  · rintro rfl
    exact ⟨Fin.elim0, empty_subset _, fun i ↦ Fin.elim0 i⟩

/-- No subset `A` of `EuclideanSpace ℝ (Fin n)` admits a Borsuk cover of size `1`. -/
theorem not_isBorsukCover_one {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ IsBorsukCover A 1 := by
  rw [isBorsukCover_iff]
  rintro ⟨C, hcov, hpiece⟩
  have h0 := hpiece 0
  have hsub : (⋃ i : Fin 1, C i) ⊆ C 0 :=
    iUnion_subset fun i ↦ by rw [Subsingleton.elim i 0]
  have hle : Metric.diam A ≤ Metric.diam (C 0) :=
    Metric.diam_mono (hcov.trans hsub) h0.1
  exact h0.2.not_ge hle

/-- The Borsuk set-covering number of the empty set is `0`, since `IsBorsukCover ∅ 0` holds
vacuously for `Fin 0`. -/
@[simp, grind =]
theorem borsukCoveringNumber_empty {n : ℕ} :
    borsukCoveringNumber (∅ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [borsukCoveringNumber_def, ENat.sInf_eq_zero]
  exact ⟨0, isBorsukCover_empty_iff.mpr rfl, rfl⟩

/-- Any nonempty subset `A` of `EuclideanSpace ℝ (Fin n)` with `Metric.diam A = 0` (including
singletons and unbounded sets) has `borsukCoveringNumber A = ⊤`. -/
theorem borsukCoveringNumber_eq_top_of_diam_eq_zero {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) (hdiam : Metric.diam A = 0) :
    borsukCoveringNumber A = ⊤ := by
  have hemp : {m : ℕ | IsBorsukCover A m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, isBorsukCover_iff]
    rintro ⟨C, hcov, hpiece⟩
    rcases eq_or_ne m 0 with rfl | hm
    · rcases hA with ⟨x, hx⟩
      have hx' := hcov hx
      simp at hx'
    · have hlt := (hpiece ⟨0, Nat.pos_of_ne_zero hm⟩).2
      rw [hdiam] at hlt
      exact hlt.not_ge Metric.diam_nonneg
  rw [borsukCoveringNumber_def, hemp, image_empty, sInf_empty]

/-- Every unbounded subset `A` of `EuclideanSpace ℝ (Fin n)` has `borsukCoveringNumber A = ⊤`. -/
theorem borsukCoveringNumber_eq_top_of_not_isBounded {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : ¬ Bornology.IsBounded A) :
    borsukCoveringNumber A = ⊤ := by
  have hne : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hA Bornology.isBounded_empty
  exact borsukCoveringNumber_eq_top_of_diam_eq_zero hne (Metric.diam_eq_zero_of_unbounded hA)

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin n)` has `borsukCoveringNumber {x} = ⊤`. -/
@[simp, grind =]
theorem borsukCoveringNumber_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    borsukCoveringNumber ({x} : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
  borsukCoveringNumber_eq_top_of_diam_eq_zero (singleton_nonempty x) Metric.diam_singleton

/-- Every nonempty subset `A` of `EuclideanSpace ℝ (Fin n)` satisfies
`2 ≤ borsukCoveringNumber A`. -/
theorem two_le_borsukCoveringNumber_of_nonempty {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) :
    2 ≤ borsukCoveringNumber A := by
  rw [borsukCoveringNumber_def]
  refine le_sInf ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rcases (isBorsukCover_iff A 0).mp hm with ⟨C, hcov, -⟩
    rcases hA with ⟨x, hx⟩
    have hx' := hcov hx
    simp at hx'
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact not_isBorsukCover_one A hm
  exact_mod_cast (by omega : 2 ≤ m)

/-- The Borsuk set-covering number of `A` equals `0` if and only if `A = ∅`. -/
@[simp, grind =]
theorem borsukCoveringNumber_eq_zero_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber A = 0 ↔ A = ∅ := by
  constructor
  · intro h0
    by_contra hne
    have h2 := two_le_borsukCoveringNumber_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne)
    rw [h0] at h2
    exact absurd h2 (by decide)
  · rintro rfl
    exact borsukCoveringNumber_empty

end DefinitionAndDegenerate

/-! ### Section 2: Order, Finiteness, and Exact Characterization -/

section OrderAndCharacterization

/-- Any Borsuk cover of `A` of size `m` gives `borsukCoveringNumber A ≤ m`. -/
theorem borsukCoveringNumber_le_of_isBorsukCover {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcov : IsBorsukCover A m) :
    borsukCoveringNumber A ≤ m :=
  sInf_le ⟨m, hcov, rfl⟩

/-- When `0 < Metric.diam A`, `borsukCoveringNumber A ≤ m` if and only if `A` admits a Borsuk
cover of size `m`. -/
theorem borsukCoveringNumber_le_iff_isBorsukCover {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hdiam : 0 < Metric.diam A) :
    borsukCoveringNumber A ≤ m ↔ IsBorsukCover A m := by
  refine ⟨fun hle ↦ ?_, borsukCoveringNumber_le_of_isBorsukCover⟩
  have hlt : borsukCoveringNumber A < ((m + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self m))
  rw [borsukCoveringNumber_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨_, ⟨k, hk, rfl⟩, hkm⟩
  exact hk.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkm)) hdiam

/-- For every bounded set `A` with `0 < Metric.diam A`,
`borsukCoveringNumber A ≤ borsukNumber n`. -/
theorem borsukCoveringNumber_le_borsukNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : 0 < Metric.diam A) :
    borsukCoveringNumber A ≤ borsukNumber n :=
  borsukCoveringNumber_le_of_isBorsukCover
    (((mem_borsukAdmissibleSet_iff n _).mp
      (borsukNumber_mem_borsukAdmissibleSet n) A hA hdiam).isBorsukCover hA)

/-- For every bounded set `A` with `0 < Metric.diam A`, `borsukCoveringNumber A ≠ ⊤`. -/
theorem borsukCoveringNumber_ne_top_of_isBounded_of_diam_pos {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : 0 < Metric.diam A) :
    borsukCoveringNumber A ≠ ⊤ :=
  ((borsukCoveringNumber_le_borsukNumber hA hdiam).trans_lt (ENat.natCast_lt_top _)).ne

/-- Exact characterization of `borsukCoveringNumber A = ⊤`: `A` is nonempty and
`Metric.diam A = 0` (which holds precisely for nonempty subsingletons and unbounded sets). -/
theorem borsukCoveringNumber_eq_top_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber A = ⊤ ↔ A.Nonempty ∧ Metric.diam A = 0 := by
  constructor
  · intro htop
    have hne : A.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [borsukCoveringNumber_empty] at htop
      exact ENat.zero_ne_top htop
    refine ⟨hne, ?_⟩
    by_contra hnz
    have hdiam : 0 < Metric.diam A := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hnz)
    have hbdd : Bornology.IsBounded A := by
      by_contra hnb
      rw [Metric.diam_eq_zero_of_unbounded hnb] at hdiam
      exact hdiam.false
    exact borsukCoveringNumber_ne_top_of_isBounded_of_diam_pos hbdd hdiam htop
  · rintro ⟨hne, hdiam⟩
    exact borsukCoveringNumber_eq_top_of_diam_eq_zero hne hdiam

/-- For every bounded set `A` with `0 < Metric.diam A`, `A` admits a Borsuk cover of size
`(borsukCoveringNumber A).toNat`. -/
theorem isBorsukCover_toNat_borsukCoveringNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : 0 < Metric.diam A) :
    IsBorsukCover A (borsukCoveringNumber A).toNat := by
  have hne : borsukCoveringNumber A ≠ ⊤ :=
    borsukCoveringNumber_ne_top_of_isBounded_of_diam_pos hA hdiam
  exact (borsukCoveringNumber_le_iff_isBorsukCover hdiam).mp
    (le_of_eq (ENat.natCast_toNat hne).symm)

/-- For every bounded set `A` with `Metric.diam A = 1`,
`borsukCoveringNumber A ≤ strictBallCoverNumber A`. -/
theorem borsukCoveringNumber_le_strictBallCoverNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : Metric.diam A = 1) :
    borsukCoveringNumber A ≤ strictBallCoverNumber A :=
  borsukCoveringNumber_le_of_isBorsukCover
    ((isStrictUnitBallCover_strictBallCoverNumber hA hdiam.le).isBorsukCover hdiam.ge)

/-- When `0 < Metric.diam A`, `A` admits no Borsuk cover of size `m` if and only if
`(m : ℕ∞) < borsukCoveringNumber A`. -/
theorem not_isBorsukCover_iff_lt_borsukCoveringNumber {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hdiam : 0 < Metric.diam A) :
    ¬ IsBorsukCover A m ↔ (m : ℕ∞) < borsukCoveringNumber A := by
  rw [← borsukCoveringNumber_le_iff_isBorsukCover hdiam, not_le]

/-- Exact characterization of `borsukCoveringNumber A = k` (for `k : ℕ`) when `0 < Metric.diam A`:
`A` admits a Borsuk cover of size `k` and admits no Borsuk cover of any strictly smaller size
`m < k`. -/
theorem borsukCoveringNumber_eq_iff {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hdiam : 0 < Metric.diam A) :
    borsukCoveringNumber A = k ↔ IsBorsukCover A k ∧ ∀ m < k, ¬ IsBorsukCover A m := by
  constructor
  · intro heq
    refine ⟨(borsukCoveringNumber_le_iff_isBorsukCover hdiam).mp heq.le, fun m hmk ↦ ?_⟩
    rw [not_isBorsukCover_iff_lt_borsukCoveringNumber hdiam, heq]
    exact Nat.cast_lt.mpr hmk
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (borsukCoveringNumber_le_of_isBorsukCover hk) ?_
    rw [borsukCoveringNumber_def]
    refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    by_contra! hlt
    exact hmin m (Nat.cast_lt.mp hlt) hm

end OrderAndCharacterization

/-! ### Section 3: Invariances and Bridge to Borsuk Partitions -/

section InvarianceAndPartition

/-- Closure invariance of `borsukCoveringNumber`. -/
@[simp, grind =]
theorem borsukCoveringNumber_closure {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber (closure A) = borsukCoveringNumber A := by
  simp only [borsukCoveringNumber_def, isBorsukCover_closure_iff]

/-- Translation invariance of `borsukCoveringNumber`. -/
@[simp, grind =]
theorem borsukCoveringNumber_vadd {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber (v +ᵥ A) = borsukCoveringNumber A := by
  simp only [borsukCoveringNumber_def, isBorsukCover_vadd_iff]

/-- Nonzero scaling invariance of `borsukCoveringNumber`. -/
@[simp, grind =]
theorem borsukCoveringNumber_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber (c • A) = borsukCoveringNumber A := by
  simp only [borsukCoveringNumber_def, isBorsukCover_smul_iff hc]

/-- Linear-isometry equivalence invariance of `borsukCoveringNumber`. -/
@[simp, grind =]
theorem borsukCoveringNumber_image_linearIsometryEquiv {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    borsukCoveringNumber (e '' A) = borsukCoveringNumber A := by
  simp only [borsukCoveringNumber_def, isBorsukCover_image_linearIsometryEquiv]

/-- Any Borsuk partition of a bounded set `A` of size `m` gives `borsukCoveringNumber A ≤ m`. -/
theorem borsukCoveringNumber_le_of_isBorsukPartition {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hpart : IsBorsukPartition A m) :
    borsukCoveringNumber A ≤ m :=
  borsukCoveringNumber_le_of_isBorsukCover (hpart.isBorsukCover hA)

/-- For every bounded set `A` with `0 < Metric.diam A`, `borsukCoveringNumber A ≤ m` if and only
if `A` admits a Borsuk partition of size `m`. -/
theorem borsukCoveringNumber_le_iff_isBorsukPartition {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : 0 < Metric.diam A) :
    borsukCoveringNumber A ≤ m ↔ IsBorsukPartition A m := by
  rw [borsukCoveringNumber_le_iff_isBorsukCover hdiam, isBorsukPartition_iff_isBorsukCover hA]

/-- For every bounded set `A` with `0 < Metric.diam A`, `A` admits a Borsuk partition of size
`(borsukCoveringNumber A).toNat`. -/
theorem isBorsukPartition_toNat_borsukCoveringNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hdiam : 0 < Metric.diam A) :
    IsBorsukPartition A (borsukCoveringNumber A).toNat :=
  (isBorsukPartition_iff_isBorsukCover hA).mpr
    (isBorsukCover_toNat_borsukCoveringNumber hA hdiam)

end InvarianceAndPartition

/-! ### Section 4: Exact Evaluations and Witnesses -/

section ExactEvaluations

/-- Exact evaluation on any two-point set `{x, y}` with `x ≠ y` in `EuclideanSpace ℝ (Fin n)`:
`borsukCoveringNumber {x, y} = 2`. -/
theorem borsukCoveringNumber_pair {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    borsukCoveringNumber ({x, y} : Set (EuclideanSpace ℝ (Fin n))) = 2 := by
  have hdiam_pos : 0 < Metric.diam ({x, y} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Metric.diam_pair]
    exact dist_pos.mpr hxy
  have hcov2 : IsBorsukCover ({x, y} : Set (EuclideanSpace ℝ (Fin n))) 2 := by
    rw [isBorsukCover_iff]
    refine ⟨fun i : Fin 2 ↦ {if i = 0 then x else y},
      fun z hz ↦ ?_, fun _ ↦ ⟨Bornology.isBounded_singleton, ?_⟩⟩
    · rcases hz with rfl | rfl
      · exact mem_iUnion.mpr ⟨0, by simp⟩
      · exact mem_iUnion.mpr ⟨1, by simp⟩
    · rw [Metric.diam_singleton]
      exact hdiam_pos
  exact le_antisymm (borsukCoveringNumber_le_of_isBorsukCover hcov2)
    (two_le_borsukCoveringNumber_of_nonempty (insert_nonempty x {y}))

/-- Exact evaluation on the two-point unit-diameter set in `EuclideanSpace ℝ (Fin 1)`:
`borsukCoveringNumber {0, EuclideanSpace.single 0 1} = 2`. -/
theorem borsukCoveringNumber_twoPoint_dim_one :
    borsukCoveringNumber
      ({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  refine borsukCoveringNumber_pair ?_
  intro h
  have h1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [← h, norm_zero] at h1
  exact zero_ne_one h1

/-- Exact evaluation on the regular `n`-simplex vertex set for `1 ≤ n`:
`borsukCoveringNumber (Set.range (regularSimplexVertex n)) = n + 1`. -/
theorem borsukCoveringNumber_range_regularSimplexVertex {n : ℕ} (hn : 1 ≤ n) :
    borsukCoveringNumber (Set.range (regularSimplexVertex n)) = n + 1 := by
  have hdiam_pos : 0 < Metric.diam (Set.range (regularSimplexVertex n)) := by
    rw [diam_range_regularSimplexVertex hn]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hcov : IsBorsukCover (Set.range (regularSimplexVertex n)) (n + 1) := by
    rw [isBorsukCover_iff]
    refine ⟨fun i ↦ {regularSimplexVertex n i}, ?_, fun _ ↦ ?_⟩
    · rintro x ⟨i, rfl⟩
      exact mem_iUnion.mpr ⟨i, mem_singleton _⟩
    · rw [Metric.diam_singleton]
      exact ⟨Bornology.isBounded_singleton, hdiam_pos⟩
  have heq : borsukCoveringNumber (Set.range (regularSimplexVertex n)) = ((n + 1 : ℕ) : ℕ∞) :=
    (borsukCoveringNumber_eq_iff hdiam_pos).mpr
      ⟨hcov, fun m hm ↦ not_isBorsukCover_range_regularSimplexVertex hn (Nat.lt_succ_iff.mp hm)⟩
  simpa using heq

end ExactEvaluations

end PaperLib.EuclideanSpace
