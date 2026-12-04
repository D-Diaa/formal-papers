module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Data.Finset.Fold
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List

/-!
# Katětov's Rational Construction of the Urysohn Space

This module constructs Katětov's countable rational Urysohn space `Metric.UrysohnSpaceQ` via
countable iteration of finitely supported rational Katětov extensions starting from `PEmpty`:

1. **Rational metric spaces (`Metric.RatMetricSpace`)**:
   a universe-polymorphic structure recording a `ℚ`-valued metric (`dist_self`, `dist_comm`,
   `dist_triangle`, `eq_of_dist_eq_zero`), with induced real `MetricSpace` via coercion `(· : ℝ)`
   (`Metric.RatMetricSpace.toMetricSpace`) and initial empty space `Metric.ratMetricSpacePEmpty`.
2. **Rational Katětov functions (`Metric.IsRatKatetov`, `Metric.IsFinRatKatetov`,
   `Metric.FinRatKatetov`)**:
   one-point metric extensions `f : A → ℚ` satisfying `|f x - f y| ≤ M.dist x y` and
   `M.dist x y ≤ f x + f y`, together with finite support
   `∃ S : Finset A, ∀ x : A, ∃ s ∈ S, f x = f s + M.dist x s`.
   We construct `Metric.FinRatKatetov.extend`, the support-independent supremum metric
   `Metric.FinRatKatetov.ratMetricSpace`, the isometric embedding `Metric.FinRatKatetov.emb`,
   the exact distance identity `dist f (emb M a) = f.1 a`, countability, and nonemptiness.
3. **Countable rational Urysohn space (`Metric.UrysohnSpaceQ`)**:
   iterated extension tower `Metric.USeq : ℕ → Type` from `USeq 0 = PEmpty` with isometric
   transition maps `Metric.USeqEmb` and direct-limit quotient `Metric.UrysohnSpaceQ`, equipped with
   `Metric.ratMetricSpaceUrysohnSpaceQ`, `MetricSpace`, `Countable`, and `Nonempty` instances,
   and satisfying `Metric.exists_rat_katetov_extension_urysohnSpaceQ`,
   `Metric.exists_rat_katetov_extension_urysohnSpaceQ_rat`, finite rational isometric universality,
   two-point rational realization, infiniteness, and triangle-violation obstructions.

## Main declarations

- `Metric.RatMetricSpace`, `Metric.RatMetricSpace.dist_nonneg`,
  `Metric.RatMetricSpace.toMetricSpace`, `Metric.ratMetricSpacePEmpty`,
  `Metric.ratMetricSpaceRat`.
- `Metric.IsRatKatetov`, `Metric.isRatKatetov_def`, `Metric.isRatKatetov_iff`,
  `Metric.IsRatKatetov.nonneg`.
- `Metric.IsFinRatKatetov`, `Metric.isFinRatKatetov_def`, `Metric.isFinRatKatetov_iff`,
  `Metric.FinRatKatetov`.
- `Metric.FinRatKatetov.extend`, `Metric.FinRatKatetov.extend_apply`,
  `Metric.FinRatKatetov.ratMetricSpace`, `Metric.FinRatKatetov.dist_eq_fold`,
  `Metric.FinRatKatetov.emb`, `Metric.FinRatKatetov.dist_emb_right`,
  `Metric.FinRatKatetov.dist_emb_emb`, `Metric.FinRatKatetov.countable`,
  `Metric.FinRatKatetov.nonempty`.
- `Metric.USeq`, `Metric.USeqRatMetric`, `Metric.USeqEmb`, `Metric.USeqSetoid`,
  `Metric.UrysohnSpaceQ`, `Metric.ratMetricSpaceUrysohnSpaceQ`,
  `Metric.instMetricSpaceUrysohnSpaceQ`, `Metric.instCountableUrysohnSpaceQ`,
  `Metric.instNonemptyUrysohnSpaceQ`.
- `Metric.exists_rat_katetov_extension_urysohnSpaceQ_rat`,
  `Metric.exists_rat_katetov_extension_urysohnSpaceQ`,
  `Metric.exists_rat_isometry_on_finset_urysohnSpaceQ`,
  `Metric.exists_two_points_dist_urysohnSpaceQ`, `Metric.infinite_urysohnSpaceQ`,
  `Metric.not_exists_rat_katetov_extension_of_triangle_gt`.
-/

public section

universe u

namespace Metric

/-! ### Rational Metric Spaces -/

section RatMetric

/-- A metric space structure with rational-valued distances `dist : A → A → ℚ`. -/
@[ext]
structure RatMetricSpace (A : Type u) where
  /-- Rational distance between two points of `A`. -/
  dist : A → A → ℚ
  /-- Distance from a point to itself is zero. -/
  dist_self : ∀ x : A, dist x x = 0
  /-- Symmetry of the rational distance. -/
  dist_comm : ∀ x y : A, dist x y = dist y x
  /-- Triangle inequality for the rational distance. -/
  dist_triangle : ∀ x y z : A, dist x z ≤ dist x y + dist y z
  /-- Vanishing rational distance implies equality of points. -/
  eq_of_dist_eq_zero : ∀ {x y : A}, dist x y = 0 → x = y

namespace RatMetricSpace

variable {A : Type u} (M : RatMetricSpace A)

/-- Rational distances are nonnegative. -/
theorem dist_nonneg (x y : A) : 0 ≤ M.dist x y := by
  have h : (0 : ℚ) ≤ M.dist x y + M.dist x y := by
    calc (0 : ℚ) = M.dist x x := (M.dist_self x).symm
    _ ≤ M.dist x y + M.dist y x := M.dist_triangle x y x
    _ = M.dist x y + M.dist x y := by rw [M.dist_comm y x]
  linarith

/-- Rational distance between two points is zero if and only if they coincide. -/
@[simp]
theorem dist_eq_zero {x y : A} : M.dist x y = 0 ↔ x = y :=
  ⟨M.eq_of_dist_eq_zero, fun h ↦ h ▸ M.dist_self x⟩

/-- Variant of the triangle inequality from a common basepoint on the left. -/
theorem dist_triangle_left (x y z : A) : M.dist x y ≤ M.dist z x + M.dist z y := by
  rw [M.dist_comm z x]
  exact M.dist_triangle x z y

/-- Variant of the triangle inequality through a common endpoint on the right. -/
theorem dist_triangle_right (x y z : A) : M.dist x y ≤ M.dist x z + M.dist y z := by
  rw [M.dist_comm y z]
  exact M.dist_triangle x z y

/-- Reverse triangle inequality in rational metric spaces. -/
theorem abs_dist_sub_le (x y z : A) : |M.dist x z - M.dist y z| ≤ M.dist x y :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (M.dist_triangle x y z),
     sub_le_iff_le_add.mpr (M.dist_triangle_left y z x)⟩

/-- Real `MetricSpace` structure induced by casting rational distances `ℚ → ℝ`. -/
@[expose, instance_reducible]
def toMetricSpace : MetricSpace A where
  dist x y := (M.dist x y : ℝ)
  dist_self x := by simp [M.dist_self]
  dist_comm x y := by simp [M.dist_comm]
  dist_triangle x y z := by exact_mod_cast M.dist_triangle x y z
  eq_of_dist_eq_zero h := by
    apply M.eq_of_dist_eq_zero
    exact_mod_cast h

/-- Distance in `M.toMetricSpace` agrees with the cast `(M.dist x y : ℝ)`. -/
@[simp]
theorem dist_toMetricSpace (x y : A) :
    @Dist.dist A M.toMetricSpace.toDist x y = (M.dist x y : ℝ) :=
  rfl

end RatMetricSpace

/-- Canonical rational metric space structure on the empty type `PEmpty`. -/
@[expose]
def ratMetricSpacePEmpty : RatMetricSpace PEmpty.{u + 1} where
  dist x := PEmpty.elim x
  dist_self x := PEmpty.elim x
  dist_comm x := PEmpty.elim x
  dist_triangle x := PEmpty.elim x
  eq_of_dist_eq_zero {x} := PEmpty.elim x

/-- Standard rational metric space structure `(x, y) ↦ |x - y|` on `ℚ`. -/
@[expose]
def ratMetricSpaceRat : RatMetricSpace ℚ where
  dist x y := |x - y|
  dist_self x := by simp
  dist_comm x y := abs_sub_comm x y
  dist_triangle x y z := abs_sub_le x y z
  eq_of_dist_eq_zero h := sub_eq_zero.mp (abs_eq_zero.mp h)

/-- Distance in `ratMetricSpaceRat` is `|x - y|`. -/
@[simp]
theorem ratMetricSpaceRat_dist (x y : ℚ) : ratMetricSpaceRat.dist x y = |x - y| :=
  rfl

end RatMetric

/-! ### Rational Katětov Functions and Finitely Supported Extensions -/

section RatKatetov

variable {A : Type u}

/-- A function `f : A → ℚ` is a *rational Katětov function* on `(A, M)` if it satisfies
`|f x - f y| ≤ M.dist x y` and `M.dist x y ≤ f x + f y` for all `x, y : A`. -/
@[expose]
def IsRatKatetov (M : RatMetricSpace A) (f : A → ℚ) : Prop :=
  (∀ x y : A, |f x - f y| ≤ M.dist x y) ∧ (∀ x y : A, M.dist x y ≤ f x + f y)

/-- Equational unfolding of `Metric.IsRatKatetov`. -/
theorem isRatKatetov_def (M : RatMetricSpace A) (f : A → ℚ) :
    IsRatKatetov M f ↔
      (∀ x y : A, |f x - f y| ≤ M.dist x y) ∧ (∀ x y : A, M.dist x y ≤ f x + f y) :=
  Iff.rfl

/-- Characterization of `Metric.IsRatKatetov`. -/
@[simp, grind =]
theorem isRatKatetov_iff {M : RatMetricSpace A} {f : A → ℚ} :
    IsRatKatetov M f ↔
      (∀ x y : A, |f x - f y| ≤ M.dist x y) ∧ (∀ x y : A, M.dist x y ≤ f x + f y) :=
  Iff.rfl

namespace IsRatKatetov

variable {M : RatMetricSpace A} {f : A → ℚ}

/-- Every rational Katětov function takes nonnegative values. -/
theorem nonneg (hf : IsRatKatetov M f) (x : A) : 0 ≤ f x := by
  have h := hf.2 x x
  rw [M.dist_self] at h
  linarith

/-- Non-expansiveness bound `|f x - f y| ≤ M.dist x y` for a rational Katětov function. -/
theorem abs_sub_le (hf : IsRatKatetov M f) (x y : A) : |f x - f y| ≤ M.dist x y :=
  hf.1 x y

/-- Triangle lower bound `M.dist x y ≤ f x + f y` for a rational Katětov function. -/
theorem dist_le_add (hf : IsRatKatetov M f) (x y : A) : M.dist x y ≤ f x + f y :=
  hf.2 x y

/-- Upper difference bound `f x ≤ f y + M.dist x y` for a rational Katětov function. -/
theorem le_add_dist (hf : IsRatKatetov M f) (x y : A) : f x ≤ f y + M.dist x y := by
  linarith [(abs_sub_le_iff.mp (hf.1 x y)).1]

end IsRatKatetov

/-- A rational Katětov function `f : A → ℚ` is *finitely supported* if there exists a finite set
`S : Finset A` such that every `x : A` attains `f x = f s + M.dist x s` for some `s ∈ S`.
Taking `S = ∅` accommodates empty spaces cleanly. -/
@[expose]
def IsFinRatKatetov (M : RatMetricSpace A) (f : A → ℚ) : Prop :=
  IsRatKatetov M f ∧ ∃ S : Finset A, ∀ x : A, ∃ s ∈ S, f x = f s + M.dist x s

/-- Equational unfolding of `Metric.IsFinRatKatetov`. -/
theorem isFinRatKatetov_def (M : RatMetricSpace A) (f : A → ℚ) :
    IsFinRatKatetov M f ↔
      IsRatKatetov M f ∧ ∃ S : Finset A, ∀ x : A, ∃ s ∈ S, f x = f s + M.dist x s :=
  Iff.rfl

/-- Characterization of `Metric.IsFinRatKatetov`. -/
@[simp, grind =]
theorem isFinRatKatetov_iff {M : RatMetricSpace A} {f : A → ℚ} :
    IsFinRatKatetov M f ↔
      IsRatKatetov M f ∧ ∃ S : Finset A, ∀ x : A, ∃ s ∈ S, f x = f s + M.dist x s :=
  Iff.rfl

/-- Every finitely supported rational Katětov function is a rational Katětov function. -/
theorem IsFinRatKatetov.isRatKatetov {M : RatMetricSpace A} {f : A → ℚ}
    (hf : IsFinRatKatetov M f) : IsRatKatetov M f :=
  hf.1

/-- Every finitely supported rational Katětov function is nonnegative. -/
theorem IsFinRatKatetov.nonneg {M : RatMetricSpace A} {f : A → ℚ}
    (hf : IsFinRatKatetov M f) (x : A) : 0 ≤ f x :=
  hf.1.nonneg x

/-- The type of finitely supported rational Katětov functions on `(A, M)`. -/
@[expose]
def FinRatKatetov (M : RatMetricSpace A) : Type u :=
  {f : A → ℚ // IsFinRatKatetov M f}

namespace FinRatKatetov

variable {M : RatMetricSpace A}

/-- Extensionality for `Metric.FinRatKatetov`: equality of underlying functions. -/
@[ext]
theorem ext {f₁ f₂ : FinRatKatetov M} (h : ∀ x : A, f₁.1 x = f₂.1 x) : f₁ = f₂ :=
  Subtype.ext (funext h)

/-- Every element of `FinRatKatetov M` admits a finite support `S : Finset A`. -/
theorem exists_supp (f : FinRatKatetov M) :
    ∃ S : Finset A, ∀ x : A, ∃ s ∈ S, f.1 x = f.1 s + M.dist x s :=
  f.2.2

private noncomputable def supp (f : FinRatKatetov M) : Finset A :=
  Classical.choose f.2.2

private theorem supp_spec (f : FinRatKatetov M) (x : A) :
    ∃ s ∈ supp f, f.1 x = f.1 s + M.dist x s :=
  Classical.choose_spec f.2.2 x

private noncomputable def extendFun (M : RatMetricSpace A) (S : Finset A) (g : A → ℚ) :
    A → ℚ := by
  classical exact fun x ↦ if h : S.Nonempty then S.inf' h (fun s ↦ g s + M.dist x s) else 0

private theorem extendFun_of_nonempty (M : RatMetricSpace A) {S : Finset A} (hS : S.Nonempty)
    (g : A → ℚ) (x : A) :
    extendFun M S g x = S.inf' hS (fun s ↦ g s + M.dist x s) := by
  classical
  change (if h : S.Nonempty then S.inf' h (fun s ↦ g s + M.dist x s) else 0) = _
  split_ifs
  rfl

private theorem extendFun_agree (M : RatMetricSpace A) {S : Finset A} (hS : S.Nonempty)
    (g : A → ℚ) (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M.dist x y) {s : A} (hs : s ∈ S) :
    extendFun M S g s = g s := by
  rw [extendFun_of_nonempty M hS]
  refine le_antisymm ?_ ?_
  · calc S.inf' hS (fun t ↦ g t + M.dist s t)
      _ ≤ g s + M.dist s s := Finset.inf'_le (fun t ↦ g t + M.dist s t) hs
      _ = g s := by rw [M.dist_self, add_zero]
  · refine Finset.le_inf' hS _ fun t ht ↦ ?_
    linarith [(abs_sub_le_iff.mp (hg s hs t ht)).1]

/-- Construct a finitely supported rational Katětov function extending a Katětov function `g` on a
finite subset `S` (provided `S.Nonempty` or `IsEmpty A`). -/
noncomputable def extend (M : RatMetricSpace A) (S : Finset A) (g : A → ℚ)
    (hS : S.Nonempty ∨ IsEmpty A)
    (hg : (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M.dist x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, M.dist x y ≤ g x + g y)) :
    FinRatKatetov M := by
  refine ⟨extendFun M S g, ?_⟩
  rcases hS with hne | hEmpty
  · have h_agree {s : A} (hs : s ∈ S) : extendFun M S g s = g s :=
      extendFun_agree M hne g hg.1 hs
    have h_supp : ∀ x : A, ∃ s ∈ S, extendFun M S g x = extendFun M S g s + M.dist x s := by
      intro x
      rw [extendFun_of_nonempty M hne]
      obtain ⟨s, hs, hEq⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ g t + M.dist x t)
      exact ⟨s, hs, hEq.trans (by rw [h_agree hs])⟩
    refine ⟨⟨?_, ?_⟩, S, h_supp⟩
    · intro x y
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · obtain ⟨s, hs, hy⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ g t + M.dist y t)
        have hfx : extendFun M S g x ≤ g s + M.dist x s := by
          rw [extendFun_of_nonempty M hne]
          exact Finset.inf'_le (fun t ↦ g t + M.dist x t) hs
        have hfy : extendFun M S g y = g s + M.dist y s :=
          (extendFun_of_nonempty M hne g y).trans hy
        linarith [M.dist_triangle x y s]
      · obtain ⟨s, hs, hx⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ g t + M.dist x t)
        have hfy : extendFun M S g y ≤ g s + M.dist y s := by
          rw [extendFun_of_nonempty M hne]
          exact Finset.inf'_le (fun t ↦ g t + M.dist y t) hs
        have hfx : extendFun M S g x = g s + M.dist x s :=
          (extendFun_of_nonempty M hne g x).trans hx
        linarith [M.dist_triangle y x s, M.dist_comm x y]
    · intro x y
      obtain ⟨s₁, hs₁, hx⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ g t + M.dist x t)
      obtain ⟨s₂, hs₂, hy⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ g t + M.dist y t)
      have hfx : extendFun M S g x = g s₁ + M.dist x s₁ :=
        (extendFun_of_nonempty M hne g x).trans hx
      have hfy : extendFun M S g y = g s₂ + M.dist y s₂ :=
        (extendFun_of_nonempty M hne g y).trans hy
      have htri : M.dist x y ≤ M.dist x s₁ + M.dist s₁ s₂ + M.dist s₂ y := by
        linarith [M.dist_triangle x s₁ y, M.dist_triangle s₁ s₂ y]
      linarith [hg.2 s₁ hs₁ s₂ hs₂, M.dist_comm s₂ y]
  · exact ⟨⟨fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x⟩, ∅, fun x ↦ hEmpty.elim x⟩

/-- Evaluation of `FinRatKatetov.extend` when `S` is nonempty. -/
theorem extend_eq_inf' (M : RatMetricSpace A) (S : Finset A) (g : A → ℚ)
    (hS : S.Nonempty ∨ IsEmpty A)
    (hg : (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M.dist x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, M.dist x y ≤ g x + g y))
    (hne : S.Nonempty) (x : A) :
    (extend M S g hS hg).1 x = S.inf' hne (fun s ↦ g s + M.dist x s) :=
  extendFun_of_nonempty M hne g x

/-- `FinRatKatetov.extend` agrees with `g` on the prescribed finite subset `S`. -/
@[simp]
theorem extend_apply (M : RatMetricSpace A) (S : Finset A) (g : A → ℚ)
    (hS : S.Nonempty ∨ IsEmpty A)
    (hg : (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M.dist x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, M.dist x y ≤ g x + g y))
    {s : A} (hs : s ∈ S) :
    (extend M S g hS hg).1 s = g s :=
  extendFun_agree M ⟨s, hs⟩ g hg.1 hs

private theorem abs_sub_le_fold_of_supp (f₁ f₂ : FinRatKatetov M) (S : Finset A)
    (hS₁ : ∀ x : A, ∃ s ∈ S, f₁.1 x = f₁.1 s + M.dist x s)
    (hS₂ : ∀ x : A, ∃ s ∈ S, f₂.1 x = f₂.1 s + M.dist x s) (x : A) :
    |f₁.1 x - f₂.1 x| ≤ S.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|) := by
  set D := S.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨s, hs, h2⟩ := hS₂ x
    have h1 : f₁.1 x ≤ f₁.1 s + M.dist x s := f₁.2.1.le_add_dist x s
    have hsD : |f₁.1 s - f₂.1 s| ≤ D :=
      (Finset.le_fold_max (|f₁.1 s - f₂.1 s|)).mpr (Or.inr ⟨s, hs, le_rfl⟩)
    linarith [(abs_le.mp hsD).2]
  · obtain ⟨s, hs, h1⟩ := hS₁ x
    have h2 : f₂.1 x ≤ f₂.1 s + M.dist x s := f₂.2.1.le_add_dist x s
    have hsD : |f₁.1 s - f₂.1 s| ≤ D :=
      (Finset.le_fold_max (|f₁.1 s - f₂.1 s|)).mpr (Or.inr ⟨s, hs, le_rfl⟩)
    linarith [(abs_le.mp hsD).1]

private theorem fold_eq_fold_of_supp (f₁ f₂ : FinRatKatetov M) (S₁ S₂ : Finset A)
    (h1a : ∀ x : A, ∃ s ∈ S₁, f₁.1 x = f₁.1 s + M.dist x s)
    (h1b : ∀ x : A, ∃ s ∈ S₁, f₂.1 x = f₂.1 s + M.dist x s)
    (h2a : ∀ x : A, ∃ s ∈ S₂, f₁.1 x = f₁.1 s + M.dist x s)
    (h2b : ∀ x : A, ∃ s ∈ S₂, f₂.1 x = f₂.1 s + M.dist x s) :
    S₁.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|) =
      S₂.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|) := by
  refine le_antisymm ?_ ?_
  · refine (Finset.fold_max_le _).mpr ⟨(Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl),
      fun s _ ↦ abs_sub_le_fold_of_supp f₁ f₂ S₂ h2a h2b s⟩
  · refine (Finset.fold_max_le _).mpr ⟨(Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl),
      fun s _ ↦ abs_sub_le_fold_of_supp f₁ f₂ S₁ h1a h1b s⟩

private noncomputable def pairDist (f₁ f₂ : FinRatKatetov M) : ℚ := by
  classical exact (supp f₁ ∪ supp f₂).fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|)

private theorem pairDist_eq_fold (f₁ f₂ : FinRatKatetov M) (S : Finset A)
    (hS₁ : ∀ x : A, ∃ s ∈ S, f₁.1 x = f₁.1 s + M.dist x s)
    (hS₂ : ∀ x : A, ∃ s ∈ S, f₂.1 x = f₂.1 s + M.dist x s) :
    pairDist f₁ f₂ = S.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|) := by
  classical
  refine fold_eq_fold_of_supp f₁ f₂ (supp f₁ ∪ supp f₂) S ?_ ?_ hS₁ hS₂
  · exact fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₁ x; ⟨s, Finset.mem_union_left _ hs, hx⟩
  · exact fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₂ x; ⟨s, Finset.mem_union_right _ hs, hx⟩

private theorem abs_sub_le_pairDist (f₁ f₂ : FinRatKatetov M) (x : A) :
    |f₁.1 x - f₂.1 x| ≤ pairDist f₁ f₂ := by
  classical
  change |f₁.1 x - f₂.1 x| ≤ (supp f₁ ∪ supp f₂).fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|)
  refine abs_sub_le_fold_of_supp f₁ f₂ (supp f₁ ∪ supp f₂) ?_ ?_ x
  · exact fun y ↦ let ⟨s, hs, hy⟩ := supp_spec f₁ y; ⟨s, Finset.mem_union_left _ hs, hy⟩
  · exact fun y ↦ let ⟨s, hs, hy⟩ := supp_spec f₂ y; ⟨s, Finset.mem_union_right _ hs, hy⟩

private theorem pairDist_nonneg (f₁ f₂ : FinRatKatetov M) : 0 ≤ pairDist f₁ f₂ := by
  classical
  exact (Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl)

/-- Rational supremum metric on `FinRatKatetov M`, realized as the maximum pointwise difference over
any joint finite support of the two functions. -/
noncomputable def ratMetricSpace (M : RatMetricSpace A) : RatMetricSpace (FinRatKatetov M) where
  dist := pairDist
  dist_self f := by
    rw [pairDist_eq_fold f f (supp f) (supp_spec f) (supp_spec f)]
    refine le_antisymm ?_ ((Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl))
    exact (Finset.fold_max_le _).mpr ⟨le_rfl, fun s _ ↦ by simp⟩
  dist_comm f₁ f₂ := by
    classical
    rw [pairDist_eq_fold f₂ f₁ (supp f₁ ∪ supp f₂)
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₂ x; ⟨s, Finset.mem_union_right _ hs, hx⟩)
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₁ x; ⟨s, Finset.mem_union_left _ hs, hx⟩)]
    exact Finset.fold_congr fun s _ ↦ abs_sub_comm (f₁.1 s) (f₂.1 s)
  dist_triangle f₁ f₂ f₃ := by
    classical
    set S := supp f₁ ∪ supp f₂ ∪ supp f₃
    rw [pairDist_eq_fold f₁ f₃ S
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₁ x
        ⟨s, Finset.mem_union_left _ (Finset.mem_union_left _ hs), hx⟩)
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₃ x; ⟨s, Finset.mem_union_right _ hs, hx⟩)]
    refine (Finset.fold_max_le _).mpr
      ⟨add_nonneg (pairDist_nonneg f₁ f₂) (pairDist_nonneg f₂ f₃), fun s _ ↦ ?_⟩
    calc |f₁.1 s - f₃.1 s|
      _ ≤ |f₁.1 s - f₂.1 s| + |f₂.1 s - f₃.1 s| := abs_sub_le (f₁.1 s) (f₂.1 s) (f₃.1 s)
      _ ≤ pairDist f₁ f₂ + pairDist f₂ f₃ :=
          add_le_add (abs_sub_le_pairDist f₁ f₂ s) (abs_sub_le_pairDist f₂ f₃ s)
  eq_of_dist_eq_zero {f₁ f₂} h := by
    apply ext
    intro x
    have hle : |f₁.1 x - f₂.1 x| ≤ 0 := h ▸ abs_sub_le_pairDist f₁ f₂ x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- For any finite subset `S` supporting both `f₁` and `f₂`, the distance in
`FinRatKatetov.ratMetricSpace M` equals `S.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|)`. -/
theorem dist_eq_fold (f₁ f₂ : FinRatKatetov M) {S : Finset A}
    (hS₁ : ∀ x : A, ∃ s ∈ S, f₁.1 x = f₁.1 s + M.dist x s)
    (hS₂ : ∀ x : A, ∃ s ∈ S, f₂.1 x = f₂.1 s + M.dist x s) :
    (ratMetricSpace M).dist f₁ f₂ = S.fold max 0 (fun s ↦ |f₁.1 s - f₂.1 s|) :=
  pairDist_eq_fold f₁ f₂ S hS₁ hS₂

/-- Pointwise bound `|f₁ x - f₂ x| ≤ dist f₁ f₂` in `FinRatKatetov.ratMetricSpace M`. -/
theorem abs_sub_le_dist (f₁ f₂ : FinRatKatetov M) (x : A) :
    |f₁.1 x - f₂.1 x| ≤ (ratMetricSpace M).dist f₁ f₂ :=
  abs_sub_le_pairDist f₁ f₂ x

/-- Distance upper bound characterization in `FinRatKatetov.ratMetricSpace M`. -/
theorem dist_le_iff (f₁ f₂ : FinRatKatetov M) (c : ℚ) :
    (ratMetricSpace M).dist f₁ f₂ ≤ c ↔ 0 ≤ c ∧ ∀ x : A, |f₁.1 x - f₂.1 x| ≤ c := by
  constructor
  · intro h
    exact ⟨le_trans ((ratMetricSpace M).dist_nonneg f₁ f₂) h,
      fun x ↦ le_trans (abs_sub_le_dist f₁ f₂ x) h⟩
  · rintro ⟨hc, hfx⟩
    classical
    rw [dist_eq_fold f₁ f₂ (S := supp f₁ ∪ supp f₂)
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₁ x; ⟨s, Finset.mem_union_left _ hs, hx⟩)
      (fun x ↦ let ⟨s, hs, hx⟩ := supp_spec f₂ x; ⟨s, Finset.mem_union_right _ hs, hx⟩)]
    exact (Finset.fold_max_le _).mpr ⟨hc, fun s _ ↦ hfx s⟩

/-- Canonical Kuratowski-type isometric embedding `a ↦ M.dist · a` into `FinRatKatetov M`. -/
@[expose]
def emb (M : RatMetricSpace A) (a : A) : FinRatKatetov M where
  val x := M.dist x a
  property := ⟨⟨fun x y ↦ M.abs_dist_sub_le x y a, fun x y ↦ M.dist_triangle_right x y a⟩,
    {a}, fun x ↦ ⟨a, Finset.mem_singleton_self a, by simp [M.dist_self]⟩⟩

/-- Pointwise evaluation of `FinRatKatetov.emb`. -/
@[simp, grind =]
theorem emb_apply (M : RatMetricSpace A) (a x : A) : (emb M a).1 x = M.dist x a :=
  rfl

/-- Exact distance from any `f : FinRatKatetov M` to an embedded point `emb M a` equals `f.1 a`. -/
@[simp]
theorem dist_emb_right (f : FinRatKatetov M) (a : A) :
    (ratMetricSpace M).dist f (emb M a) = f.1 a := by
  refine le_antisymm ?_ ?_
  · refine (dist_le_iff f (emb M a) (f.1 a)).mpr ⟨f.2.nonneg a, fun x ↦ ?_⟩
    rw [emb_apply]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [f.2.1.le_add_dist x a], by linarith [f.2.1.dist_le_add x a]⟩
  · have h := abs_sub_le_dist f (emb M a) a
    rw [emb_apply, M.dist_self, sub_zero, abs_of_nonneg (f.2.nonneg a)] at h
    exact h

/-- Exact distance from `emb M a` to any `f : FinRatKatetov M` equals `f.1 a`. -/
theorem dist_emb_left (a : A) (f : FinRatKatetov M) :
    (ratMetricSpace M).dist (emb M a) f = f.1 a := by
  rw [(ratMetricSpace M).dist_comm, dist_emb_right]

/-- `FinRatKatetov.emb` preserves rational distances. -/
theorem dist_emb_emb (M : RatMetricSpace A) (a b : A) :
    (ratMetricSpace M).dist (emb M a) (emb M b) = M.dist a b := by
  rw [dist_emb_right, emb_apply, M.dist_comm]

/-- `FinRatKatetov.emb` is injective. -/
theorem emb_injective (M : RatMetricSpace A) : Function.Injective (emb M) := by
  intro a b h
  apply M.eq_of_dist_eq_zero
  rw [← dist_emb_emb M a b, h, (ratMetricSpace M).dist_self]

private noncomputable def encodeSupportList (f : FinRatKatetov M) : List (A × ℚ) :=
  (supp f).toList.map (fun s ↦ (s, f.1 s))

private theorem encodeSupportList_injective :
    Function.Injective (encodeSupportList (M := M)) := by
  intro f₁ f₂ h
  apply (ratMetricSpace M).eq_of_dist_eq_zero
  have hsub : ∀ s ∈ supp f₁, s ∈ supp f₂ ∧ f₂.1 s = f₁.1 s := by
    intro s hs
    have hmem : (s, f₁.1 s) ∈ encodeSupportList f₁ :=
      List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩
    rw [h] at hmem
    obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, hval⟩ := Prod.mk.inj hEq
    exact ⟨Finset.mem_toList.mp ht, hval⟩
  have hsub2 : ∀ s ∈ supp f₂, s ∈ supp f₁ := by
    intro s hs
    have hmem : (s, f₂.1 s) ∈ encodeSupportList f₂ :=
      List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩
    rw [← h] at hmem
    obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hmem
    obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
    exact Finset.mem_toList.mp ht
  have hS₂ : ∀ x : A, ∃ s ∈ supp f₁, f₂.1 x = f₂.1 s + M.dist x s := by
    intro x
    obtain ⟨s, hs, hx⟩ := supp_spec f₂ x
    exact ⟨s, hsub2 s hs, hx⟩
  rw [dist_eq_fold f₁ f₂ (supp_spec f₁) hS₂]
  refine le_antisymm ?_ ((Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl))
  refine (Finset.fold_max_le (0 : ℚ)).mpr ⟨le_rfl, fun s hs ↦ ?_⟩
  rw [(hsub s hs).2, sub_self, abs_zero]

/-- If `A` is countable, then `FinRatKatetov M` is countable. -/
theorem countable (M : RatMetricSpace A) [Countable A] : Countable (FinRatKatetov M) :=
  (encodeSupportList_injective (M := M)).countable

/-- `FinRatKatetov M` is always nonempty. -/
theorem nonempty (M : RatMetricSpace A) : Nonempty (FinRatKatetov M) := by
  by_cases hA : Nonempty A
  · exact ⟨emb M hA.some⟩
  · have hEmpty : IsEmpty A := not_nonempty_iff.mp hA
    exact ⟨extend M ∅ (fun _ ↦ 0) (Or.inr hEmpty) ⟨fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x⟩⟩

end FinRatKatetov

end RatKatetov

/-! ### Katětov's Countable Rational Urysohn Space -/

section UrysohnQ

/-- Auxiliary dependent pair bundling the `n`-th stage `USeq n` and its rational metric. -/
@[expose]
noncomputable def uSeqPair : ℕ → Σ A : Type, RatMetricSpace A
  | 0 => ⟨PEmpty, ratMetricSpacePEmpty⟩
  | n + 1 => ⟨FinRatKatetov (uSeqPair n).2, FinRatKatetov.ratMetricSpace (uSeqPair n).2⟩

/-- The `n`-th stage in Katětov's iterated construction starting from `USeq 0 = PEmpty`. -/
@[expose]
noncomputable def USeq (n : ℕ) : Type :=
  (uSeqPair n).1

/-- Rational metric space structure on the `n`-th stage `USeq n`. -/
@[expose]
noncomputable def USeqRatMetric (n : ℕ) : RatMetricSpace (USeq n) :=
  (uSeqPair n).2

/-- Stage `0` is definitionally `PEmpty`. -/
theorem USeq_zero : USeq 0 = PEmpty :=
  rfl

/-- Stage `n + 1` is definitionally `FinRatKatetov (USeqRatMetric n)`. -/
theorem USeq_succ (n : ℕ) : USeq (n + 1) = FinRatKatetov (USeqRatMetric n) :=
  rfl

/-- Rational metric at stage `0` is `ratMetricSpacePEmpty`. -/
theorem USeqRatMetric_zero : USeqRatMetric 0 = ratMetricSpacePEmpty :=
  rfl

/-- Rational metric at stage `n + 1` is `FinRatKatetov.ratMetricSpace (USeqRatMetric n)`. -/
theorem USeqRatMetric_succ (n : ℕ) :
    USeqRatMetric (n + 1) = FinRatKatetov.ratMetricSpace (USeqRatMetric n) :=
  rfl

/-- Canonical isometric transition map `USeq m → USeq n` for `m ≤ n`. -/
noncomputable def USeqEmb : ∀ (m n : ℕ), m ≤ n → USeq m → USeq n
  | _m, 0, h, x => (Nat.le_zero.mp h).symm ▸ x
  | m, n + 1, h, x =>
      if hlt : m ≤ n then
        FinRatKatetov.emb (USeqRatMetric n) (USeqEmb m n hlt x)
      else
        (Nat.le_antisymm h (Nat.not_le.mp hlt)).symm ▸ x

/-- Reflexivity of `USeqEmb`: `USeqEmb m m h = id`. -/
@[simp]
theorem USeqEmb_self (m : ℕ) (h : m ≤ m) (x : USeq m) : USeqEmb m m h x = x := by
  cases m with
  | zero => rfl
  | succ k => simp [USeqEmb]

/-- One-step transition `USeqEmb n (n + 1)` equals `FinRatKatetov.emb (USeqRatMetric n)`. -/
theorem USeqEmb_succ (n : ℕ) (x : USeq n) :
    USeqEmb n (n + 1) (Nat.le_succ n) x = FinRatKatetov.emb (USeqRatMetric n) x := by
  simp only [USeqEmb, le_rfl, ↓reduceDIte, USeqEmb_self]
  rfl

/-- Functorial composition of transition maps `USeqEmb`. -/
theorem USeqEmb_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : USeq k) :
    USeqEmb m n hmn (USeqEmb k m hkm x) = USeqEmb k n (hkm.trans hmn) x := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    rfl
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · have hk' : k ≤ n := hkm.trans hmn'
      simp only [USeqEmb, hmn', hk', ↓reduceDIte]
      rw [ih hmn']
    · obtain rfl : m = n + 1 := Nat.le_antisymm hmn (Nat.not_le.mp hmn')
      rw [USeqEmb_self]

/-- Transition maps `USeqEmb` preserve rational distances. -/
theorem dist_USeqEmb {m n : ℕ} (h : m ≤ n) (x y : USeq m) :
    (USeqRatMetric n).dist (USeqEmb m n h x) (USeqEmb m n h y) = (USeqRatMetric m).dist x y := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · simp only [USeqEmb, hmn, ↓reduceDIte]
      change (FinRatKatetov.ratMetricSpace (USeqRatMetric n)).dist
        (FinRatKatetov.emb (USeqRatMetric n) _) (FinRatKatetov.emb (USeqRatMetric n) _) = _
      rw [FinRatKatetov.dist_emb_emb, ih hmn]
    · obtain rfl : m = n + 1 := Nat.le_antisymm h (Nat.not_le.mp hmn)
      rw [USeqEmb_self, USeqEmb_self]

/-- Direct-limit equivalence relation on `Σ n : ℕ, USeq n`. -/
def USeqRel (a b : Σ n : ℕ, USeq n) : Prop :=
  ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), USeqEmb a.1 k ha a.2 = USeqEmb b.1 k hb b.2

/-- Equational unfolding of `Metric.USeqRel`. -/
theorem uSeqRel_def (a b : Σ n : ℕ, USeq n) :
    USeqRel a b ↔
      ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), USeqEmb a.1 k ha a.2 = USeqEmb b.1 k hb b.2 :=
  Iff.rfl

private theorem uSeqRel_refl (a : Σ n : ℕ, USeq n) : USeqRel a a :=
  ⟨a.1, le_rfl, le_rfl, rfl⟩

private theorem uSeqRel_symm {a b : Σ n : ℕ, USeq n} (h : USeqRel a b) : USeqRel b a :=
  let ⟨k, ha, hb, heq⟩ := h
  ⟨k, hb, ha, heq.symm⟩

private theorem uSeqRel_trans {a b c : Σ n : ℕ, USeq n}
    (hab : USeqRel a b) (hbc : USeqRel b c) : USeqRel a c := by
  obtain ⟨k₁, ha₁, hb₁, h1⟩ := hab
  obtain ⟨k₂, hb₂, hc₂, h2⟩ := hbc
  refine ⟨max k₁ k₂, ha₁.trans (le_max_left _ _), hc₂.trans (le_max_right _ _), ?_⟩
  rw [← USeqEmb_trans ha₁ (le_max_left k₁ k₂), h1, USeqEmb_trans hb₁ (le_max_left k₁ k₂),
    ← USeqEmb_trans hb₂ (le_max_right k₁ k₂), h2, USeqEmb_trans hc₂ (le_max_right k₁ k₂)]

/-- Setoid on `Σ n : ℕ, USeq n` whose quotient is Katětov's rational Urysohn space. -/
def USeqSetoid : Setoid (Σ n : ℕ, USeq n) where
  r := USeqRel
  iseqv := ⟨uSeqRel_refl, uSeqRel_symm, uSeqRel_trans⟩

/-- Katětov's countable rational Urysohn metric space, constructed as the direct limit of iterated
finitely supported rational Katětov extensions starting from `PEmpty`. -/
def UrysohnSpaceQ : Type :=
  Quotient USeqSetoid

/-- Canonical inclusion of stage `n` into `UrysohnSpaceQ`. -/
noncomputable def uSeqToUrysohn (n : ℕ) (x : USeq n) : UrysohnSpaceQ :=
  Quotient.mk USeqSetoid ⟨n, x⟩

/-- `uSeqToUrysohn` is compatible with transition embeddings `USeqEmb`. -/
theorem uSeqToUrysohn_emb {m n : ℕ} (h : m ≤ n) (x : USeq m) :
    uSeqToUrysohn n (USeqEmb m n h x) = uSeqToUrysohn m x :=
  Quotient.sound ⟨n, le_rfl, h, by rw [USeqEmb_self]⟩

private noncomputable def uSeqSumDist (a b : Σ n : ℕ, USeq n) : ℚ :=
  (USeqRatMetric (max a.1 b.1)).dist
    (USeqEmb a.1 (max a.1 b.1) (le_max_left _ _) a.2)
    (USeqEmb b.1 (max a.1 b.1) (le_max_right _ _) b.2)

private theorem uSeqSumDist_eq_at (a b : Σ n : ℕ, USeq n) {k : ℕ} (ha : a.1 ≤ k) (hb : b.1 ≤ k) :
    uSeqSumDist a b = (USeqRatMetric k).dist (USeqEmb a.1 k ha a.2) (USeqEmb b.1 k hb b.2) := by
  have hk : max a.1 b.1 ≤ k := max_le ha hb
  rw [uSeqSumDist, ← dist_USeqEmb hk, USeqEmb_trans, USeqEmb_trans]

private theorem uSeqSumDist_congr {a a' b b' : Σ n : ℕ, USeq n}
    (ha : USeqRel a a') (hb : USeqRel b b') : uSeqSumDist a b = uSeqSumDist a' b' := by
  obtain ⟨k₁, ha1, ha'1, hEq1⟩ := ha
  obtain ⟨k₂, hb2, hb'2, hEq2⟩ := hb
  rw [uSeqSumDist_eq_at a b (ha1.trans (le_max_left _ _)) (hb2.trans (le_max_right _ _)),
    uSeqSumDist_eq_at a' b' (ha'1.trans (le_max_left _ _)) (hb'2.trans (le_max_right _ _)),
    ← USeqEmb_trans ha1 (le_max_left k₁ k₂), hEq1, USeqEmb_trans,
    ← USeqEmb_trans hb2 (le_max_right k₁ k₂), hEq2, USeqEmb_trans]

/-- Rational metric space structure on `UrysohnSpaceQ`. -/
noncomputable def ratMetricSpaceUrysohnSpaceQ : RatMetricSpace UrysohnSpaceQ where
  dist := Quotient.lift₂ uSeqSumDist fun _ _ _ _ ha hb ↦ uSeqSumDist_congr ha hb
  dist_self := Quotient.ind fun a ↦ by
    change uSeqSumDist a a = 0
    rw [uSeqSumDist_eq_at a a le_rfl le_rfl, (USeqRatMetric a.1).dist_self]
  dist_comm := Quotient.ind₂ fun a b ↦ by
    change uSeqSumDist a b = uSeqSumDist b a
    rw [uSeqSumDist_eq_at a b (le_max_left a.1 b.1) (le_max_right a.1 b.1),
      uSeqSumDist_eq_at b a (le_max_right a.1 b.1) (le_max_left a.1 b.1),
      (USeqRatMetric (max a.1 b.1)).dist_comm]
  dist_triangle := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change uSeqSumDist a c ≤ uSeqSumDist a b + uSeqSumDist b c
    let k := max (max a.1 b.1) c.1
    rw [uSeqSumDist_eq_at a c ((le_max_left a.1 b.1).trans (le_max_left _ _)) (le_max_right _ _),
      uSeqSumDist_eq_at a b ((le_max_left a.1 b.1).trans (le_max_left _ _))
        ((le_max_right a.1 b.1).trans (le_max_left _ _)),
      uSeqSumDist_eq_at b c ((le_max_right a.1 b.1).trans (le_max_left _ _)) (le_max_right _ _)]
    exact (USeqRatMetric k).dist_triangle _ _ _
  eq_of_dist_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ h
    change uSeqSumDist a b = 0 at h
    rw [uSeqSumDist] at h
    exact Quotient.sound ⟨max a.1 b.1, le_max_left _ _, le_max_right _ _,
      (USeqRatMetric (max a.1 b.1)).eq_of_dist_eq_zero h⟩

/-- Rational distance between images of `uSeqToUrysohn n` agrees with `(USeqRatMetric n).dist`. -/
@[simp]
theorem ratDist_uSeqToUrysohn (n : ℕ) (x y : USeq n) :
    ratMetricSpaceUrysohnSpaceQ.dist (uSeqToUrysohn n x) (uSeqToUrysohn n y) =
      (USeqRatMetric n).dist x y := by
  change uSeqSumDist ⟨n, x⟩ ⟨n, y⟩ = (USeqRatMetric n).dist x y
  rw [uSeqSumDist_eq_at ⟨n, x⟩ ⟨n, y⟩ le_rfl le_rfl, USeqEmb_self, USeqEmb_self]

/-- Canonical `MetricSpace` instance on `UrysohnSpaceQ`. -/
noncomputable instance instMetricSpaceUrysohnSpaceQ : MetricSpace UrysohnSpaceQ :=
  ratMetricSpaceUrysohnSpaceQ.toMetricSpace

/-- Real distance on `UrysohnSpaceQ` equals the cast of `ratMetricSpaceUrysohnSpaceQ.dist`. -/
@[simp]
theorem dist_urysohnSpaceQ_eq (x y : UrysohnSpaceQ) :
    dist x y = (ratMetricSpaceUrysohnSpaceQ.dist x y : ℝ) :=
  rfl

/-- Real distance between images of `uSeqToUrysohn n` equals `((USeqRatMetric n).dist x y : ℝ)`. -/
theorem dist_uSeqToUrysohn (n : ℕ) (x y : USeq n) :
    dist (uSeqToUrysohn n x) (uSeqToUrysohn n y) = ((USeqRatMetric n).dist x y : ℝ) := by
  rw [dist_urysohnSpaceQ_eq, ratDist_uSeqToUrysohn]

private theorem countable_uSeq (n : ℕ) : Countable (USeq n) := by
  induction n with
  | zero =>
    change Countable PEmpty
    infer_instance
  | succ n ih =>
    change Countable (FinRatKatetov (USeqRatMetric n))
    exact FinRatKatetov.countable (USeqRatMetric n)

/-- `UrysohnSpaceQ` is countable. -/
instance instCountableUrysohnSpaceQ : Countable UrysohnSpaceQ := by
  have : Countable (Σ n : ℕ, USeq n) := @instCountableSigma ℕ USeq _ countable_uSeq
  exact Quotient.countable

/-- `UrysohnSpaceQ` is nonempty. -/
instance instNonemptyUrysohnSpaceQ : Nonempty UrysohnSpaceQ :=
  ⟨uSeqToUrysohn 1 (show USeq 1 from (FinRatKatetov.nonempty (USeqRatMetric 0)).some)⟩

/-- Every finite subset of `UrysohnSpaceQ` lies in the range of a single finite stage `USeq n`. -/
theorem exists_stage_finset_urysohnSpaceQ (S : Finset UrysohnSpaceQ) :
    ∃ n : ℕ, (S : Set UrysohnSpaceQ) ⊆ Set.range (uSeqToUrysohn n) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨n, hS⟩ := ih
    obtain ⟨⟨m, x⟩, ha⟩ := Quotient.exists_rep a
    let N := max m n
    refine ⟨N, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨⟨USeqEmb m N (le_max_left _ _) x,
      (uSeqToUrysohn_emb (le_max_left _ _) x).trans ha⟩, ?_⟩
    intro y hy
    obtain ⟨z, rfl⟩ := hS hy
    exact ⟨USeqEmb n N (le_max_right _ _) z, uSeqToUrysohn_emb (le_max_right _ _) z⟩

/-- Rational one-point Katětov extension property for `UrysohnSpaceQ`: every rational Katětov
function on a finite subset `S ⊆ UrysohnSpaceQ` is realized by a point `u : UrysohnSpaceQ`. -/
theorem exists_rat_katetov_extension_urysohnSpaceQ_rat
    (S : Finset UrysohnSpaceQ) (g : UrysohnSpaceQ → ℚ)
    (hg : ∀ x ∈ S, ∀ y ∈ S,
      |g x - g y| ≤ ratMetricSpaceUrysohnSpaceQ.dist x y ∧
        ratMetricSpaceUrysohnSpaceQ.dist x y ≤ g x + g y) :
    ∃ u : UrysohnSpaceQ, ∀ s ∈ S, ratMetricSpaceUrysohnSpaceQ.dist u s = g s := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨n, hS_range⟩ := exists_stage_finset_urysohnSpaceQ S
    have hex_pre : ∀ s ∈ S, ∃ x : USeq n, uSeqToUrysohn n x = s :=
      fun s hs ↦ hS_range hs
    choose pre hpre using hex_pre
    let S₀ : Finset (USeq n) := S.attach.image fun s ↦ pre s.1 s.2
    have hS₀_ne : S₀.Nonempty := by
      rcases hS with ⟨s, hs⟩
      exact ⟨pre s hs, Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩⟩
    let g₀ : USeq n → ℚ := fun x ↦ g (uSeqToUrysohn n x)
    have hg₀ : (∀ x ∈ S₀, ∀ y ∈ S₀, |g₀ x - g₀ y| ≤ (USeqRatMetric n).dist x y) ∧
        (∀ x ∈ S₀, ∀ y ∈ S₀, (USeqRatMetric n).dist x y ≤ g₀ x + g₀ y) := by
      refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
      · obtain ⟨⟨sx, hsx⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨sy, hsy⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hxy := (hg sx hsx sy hsy).1
        rw [← hpre sx hsx, ← hpre sy hsy, ratDist_uSeqToUrysohn] at hxy
        exact hxy
      · obtain ⟨⟨sx, hsx⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨sy, hsy⟩, _, rfl⟩ := Finset.mem_image.mp hy
        have hxy := (hg sx hsx sy hsy).2
        rw [← hpre sx hsx, ← hpre sy hsy, ratDist_uSeqToUrysohn] at hxy
        exact hxy
    let f : FinRatKatetov (USeqRatMetric n) :=
      FinRatKatetov.extend (USeqRatMetric n) S₀ g₀ (Or.inl hS₀_ne) hg₀
    refine ⟨uSeqToUrysohn (n + 1) f, fun s hs ↦ ?_⟩
    have hs₀ : pre s hs ∈ S₀ :=
      Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩
    rw [← hpre s hs, ← uSeqToUrysohn_emb (Nat.le_succ n) (pre s hs), USeqEmb_succ]
    refine (ratDist_uSeqToUrysohn (n + 1) f
      (FinRatKatetov.emb (USeqRatMetric n) (pre s hs))).trans ?_
    rw [USeqRatMetric_succ, FinRatKatetov.dist_emb_right, ← USeqEmb_succ, uSeqToUrysohn_emb]
    exact FinRatKatetov.extend_apply (USeqRatMetric n) S₀ g₀ (Or.inl hS₀_ne) hg₀ hs₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨Classical.arbitrary UrysohnSpaceQ, fun _ hs ↦ (Finset.notMem_empty _ hs).elim⟩

/-- Exact one-point rational Katětov extension property for `UrysohnSpaceQ`: every rational
function on a finite subset `S ⊆ UrysohnSpaceQ` satisfying the Katětov inequalities is realized as
exact real distances to a point `u : UrysohnSpaceQ`. -/
theorem exists_rat_katetov_extension_urysohnSpaceQ
    (S : Finset UrysohnSpaceQ) (g : UrysohnSpaceQ → ℚ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ dist x y ∧ dist x y ≤ g x + g y) :
    ∃ u : UrysohnSpaceQ, ∀ s ∈ S, dist u s = (g s : ℝ) := by
  have hg_rat : ∀ x ∈ S, ∀ y ∈ S,
      |g x - g y| ≤ ratMetricSpaceUrysohnSpaceQ.dist x y ∧
        ratMetricSpaceUrysohnSpaceQ.dist x y ≤ g x + g y := by
    intro x hx y hy
    obtain ⟨h1, h2⟩ := hg x hx y hy
    rw [dist_urysohnSpaceQ_eq] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨u, hu⟩ := exists_rat_katetov_extension_urysohnSpaceQ_rat S g hg_rat
  exact ⟨u, fun s hs ↦ by rw [dist_urysohnSpaceQ_eq, hu s hs]⟩

end UrysohnQ

/-! ### Finite Rational Universality and Sharpness Witnesses -/

section Witnesses

/-- Every finite subset of a rational metric space `(A, M)` embeds isometrically into
`UrysohnSpaceQ`. -/
theorem exists_rat_isometry_on_finset_urysohnSpaceQ {A : Type u} (M : RatMetricSpace A)
    (S : Finset A) :
    ∃ φ : A → UrysohnSpaceQ,
      ∀ x ∈ S, ∀ y ∈ S, ratMetricSpaceUrysohnSpaceQ.dist (φ x) (φ y) = M.dist x y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ Classical.arbitrary UrysohnSpaceQ, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a S ha ih =>
    obtain ⟨φ, hφ⟩ := ih
    let g : UrysohnSpaceQ → ℚ := fun u ↦
      if h : ∃ x ∈ S, φ x = u then M.dist a h.choose else 0
    have hg_at : ∀ x ∈ S, g (φ x) = M.dist a x := by
      intro x hx
      have hex : ∃ y ∈ S, φ y = φ x := ⟨x, hx, rfl⟩
      have hspec := hex.choose_spec
      have hge : g (φ x) = M.dist a hex.choose := by
        dsimp only [g]
        split_ifs
        rfl
      rw [hge]
      have hdist0 : M.dist hex.choose x = 0 := by
        rw [← hφ hex.choose hspec.1 x hx, hspec.2, ratMetricSpaceUrysohnSpaceQ.dist_self]
      rw [M.eq_of_dist_eq_zero hdist0]
    have hg : ∀ u ∈ S.image φ, ∀ v ∈ S.image φ,
        |g u - g v| ≤ ratMetricSpaceUrysohnSpaceQ.dist u v ∧
          ratMetricSpaceUrysohnSpaceQ.dist u v ≤ g u + g v := by
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [hg_at x hx, hg_at y hy, hφ x hx y hy]
      refine ⟨?_, M.dist_triangle_left x y a⟩
      simpa [M.dist_comm a, abs_sub_comm] using M.abs_dist_sub_le x y a
    obtain ⟨u, hu⟩ := exists_rat_katetov_extension_urysohnSpaceQ_rat (S.image φ) g hg
    refine ⟨Function.update φ a u, fun x hx y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with hxa | hxS <;> rcases Finset.mem_insert.mp hy with hya | hyS
    · rw [hxa, hya, ratMetricSpaceUrysohnSpaceQ.dist_self, M.dist_self]
    · have hyn : y ≠ a := fun h ↦ ha (h ▸ hyS)
      rw [hxa, Function.update_self, Function.update_of_ne hyn,
        hu (φ y) (Finset.mem_image_of_mem _ hyS), hg_at y hyS]
    · have hxn : x ≠ a := fun h ↦ ha (h ▸ hxS)
      rw [hya, Function.update_self, Function.update_of_ne hxn,
        ratMetricSpaceUrysohnSpaceQ.dist_comm, hu (φ x) (Finset.mem_image_of_mem _ hxS),
        hg_at x hxS, M.dist_comm]
    · have hxn : x ≠ a := fun h ↦ ha (h ▸ hxS)
      have hyn : y ≠ a := fun h ↦ ha (h ▸ hyS)
      rw [Function.update_of_ne hxn, Function.update_of_ne hyn]
      exact hφ x hxS y hyS

/-- Every nonnegative rational number is realized as the rational distance between two points of
`UrysohnSpaceQ`. -/
theorem exists_two_points_dist_urysohnSpaceQ_rat {q : ℚ} (hq : 0 ≤ q) :
    ∃ x y : UrysohnSpaceQ, ratMetricSpaceUrysohnSpaceQ.dist x y = q := by
  let x : UrysohnSpaceQ := Classical.arbitrary UrysohnSpaceQ
  have hg : ∀ u ∈ ({x} : Finset UrysohnSpaceQ), ∀ v ∈ ({x} : Finset UrysohnSpaceQ),
      |(fun _ ↦ q) u - (fun _ ↦ q) v| ≤ ratMetricSpaceUrysohnSpaceQ.dist u v ∧
        ratMetricSpaceUrysohnSpaceQ.dist u v ≤ (fun _ ↦ q) u + (fun _ ↦ q) v := by
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst hu hv
    rw [sub_self, abs_zero, ratMetricSpaceUrysohnSpaceQ.dist_self]
    exact ⟨le_rfl, add_nonneg hq hq⟩
  obtain ⟨y, hy⟩ := exists_rat_katetov_extension_urysohnSpaceQ_rat {x} (fun _ ↦ q) hg
  exact ⟨x, y, by rw [ratMetricSpaceUrysohnSpaceQ.dist_comm, hy x (Finset.mem_singleton_self x)]⟩

/-- Every nonnegative rational number is realized as the real distance between two points of
`UrysohnSpaceQ`. -/
theorem exists_two_points_dist_urysohnSpaceQ {q : ℚ} (hq : 0 ≤ q) :
    ∃ x y : UrysohnSpaceQ, dist x y = (q : ℝ) :=
  let ⟨x, y, hxy⟩ := exists_two_points_dist_urysohnSpaceQ_rat hq
  ⟨x, y, by rw [dist_urysohnSpaceQ_eq, hxy]⟩

/-- Given any finite subset `S` of `UrysohnSpaceQ`, there exists a point of `UrysohnSpaceQ` not
belonging to `S`. -/
theorem exists_notMem_finset_urysohnSpaceQ (S : Finset UrysohnSpaceQ) :
    ∃ u : UrysohnSpaceQ, u ∉ S := by
  let M_diam := S.fold max 0 (fun x ↦ S.fold max 0 (fun y ↦ ratMetricSpaceUrysohnSpaceQ.dist x y))
  let d : ℚ := 1 + M_diam
  have hd_ge_one : 1 ≤ d := by
    have h0 : (0 : ℚ) ≤ M_diam := (Finset.le_fold_max (0 : ℚ)).mpr (Or.inl le_rfl)
    linarith
  have hd_bound : ∀ x ∈ S, ∀ y ∈ S, ratMetricSpaceUrysohnSpaceQ.dist x y ≤ d := by
    intro x hx y hy
    have h1 : ratMetricSpaceUrysohnSpaceQ.dist x y ≤
        S.fold max 0 (fun y ↦ ratMetricSpaceUrysohnSpaceQ.dist x y) :=
      (Finset.le_fold_max (ratMetricSpaceUrysohnSpaceQ.dist x y)).mpr (Or.inr ⟨y, hy, le_rfl⟩)
    have h2 : S.fold max 0 (fun y ↦ ratMetricSpaceUrysohnSpaceQ.dist x y) ≤ M_diam :=
      (Finset.le_fold_max
        (S.fold max 0 (fun y ↦ ratMetricSpaceUrysohnSpaceQ.dist x y))).mpr (Or.inr ⟨x, hx, le_rfl⟩)
    linarith
  obtain ⟨u, hu⟩ := exists_rat_katetov_extension_urysohnSpaceQ_rat S (fun _ ↦ d)
    fun x hx y hy ↦ ⟨by rw [sub_self, abs_zero]; exact ratMetricSpaceUrysohnSpaceQ.dist_nonneg x y,
      by linarith [hd_bound x hx y hy]⟩
  refine ⟨u, fun huS ↦ ?_⟩
  have h0 := hu u huS
  rw [ratMetricSpaceUrysohnSpaceQ.dist_self] at h0
  linarith

/-- `UrysohnSpaceQ` is infinite. -/
instance instInfiniteUrysohnSpaceQ : Infinite UrysohnSpaceQ :=
  Infinite.of_not_fintype fun _ ↦
    let ⟨u, hu⟩ := exists_notMem_finset_urysohnSpaceQ Finset.univ
    hu (Finset.mem_univ u)

/-- Negative sharpness witness: if `dist x y > (a + b : ℝ)`, no point `u : UrysohnSpaceQ` can
simultaneously satisfy `dist u x = (a : ℝ)` and `dist u y = (b : ℝ)`. -/
theorem not_exists_rat_katetov_extension_of_triangle_gt {x y : UrysohnSpaceQ} {a b : ℚ}
    (h : (a + b : ℝ) < dist x y) :
    ¬ ∃ u : UrysohnSpaceQ, dist u x = (a : ℝ) ∧ dist u y = (b : ℝ) := by
  rintro ⟨u, hux, huy⟩
  have htri : dist x y ≤ dist x u + dist u y := dist_triangle x u y
  rw [dist_comm x u, hux, huy] at htri
  linarith

/-- Concrete obstruction witness: `UrysohnSpaceQ` contains points at distance `3`, and no point lies
at distance `1` from both. -/
theorem exists_triangle_obstruction_urysohnSpaceQ :
    ∃ x y : UrysohnSpaceQ, dist x y = (3 : ℝ) ∧
      ¬ ∃ u : UrysohnSpaceQ, dist u x = (1 : ℝ) ∧ dist u y = (1 : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_two_points_dist_urysohnSpaceQ (q := 3) (by norm_num)
  have hobs := not_exists_rat_katetov_extension_of_triangle_gt (x := x) (y := y) (a := 1) (b := 1)
    (by rw [hxy]; norm_num)
  refine ⟨x, y, by simpa using hxy, ?_⟩
  simpa using hobs

/-- Concrete positive and negative `IsFinRatKatetov` witnesses on `(ℚ, |· - ·|)`: `x ↦ |x|` is a
finitely supported rational Katětov function (supported on `{0}`), whereas `x ↦ 2 * |x|` fails
non-expansiveness and `x ↦ 0` fails the triangle lower bound. -/
theorem rat_katetov_witnesses_on_rat :
    IsFinRatKatetov ratMetricSpaceRat (fun x : ℚ ↦ |x|) ∧
      ¬ IsRatKatetov ratMetricSpaceRat (fun x : ℚ ↦ 2 * |x|) ∧
      ¬ IsRatKatetov ratMetricSpaceRat (fun _ : ℚ ↦ 0) := by
  refine ⟨⟨⟨fun x y ↦ by simpa [ratMetricSpaceRat_dist] using abs_abs_sub_abs_le x y,
      fun x y ↦ by
        rw [ratMetricSpaceRat_dist]
        calc |x - y| = |x + -y| := by ring_nf
        _ ≤ |x| + |-y| := abs_add_le x (-y)
        _ = |x| + |y| := by rw [abs_neg]⟩,
      {0}, fun x ↦ ⟨0, Finset.mem_singleton_self 0, by simp [ratMetricSpaceRat_dist]⟩⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.1 1 0
    simp [ratMetricSpaceRat_dist] at h1
  · have h2 := h.2 1 0
    simp [ratMetricSpaceRat_dist] at h2
    norm_num at h2

end Witnesses

end Metric
