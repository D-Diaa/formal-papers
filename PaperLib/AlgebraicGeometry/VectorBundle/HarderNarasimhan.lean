module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle

import PaperLib.AlgebraicGeometry.VectorBundle.SlopeTrichotomy

/-!
# Scheme Harder–Narasimhan Filtrations, Extremal Slopes, and Slope Majorization

Harder–Narasimhan step filtrations
(`PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration`), extremal slopes
(`maxSlope`, `minSlope`), partial rank and degree sums (`hnPartialRank`, `hnPartialDeg`),
prefix/total rank and degree additivity, extremal slope bounds, first-step destabilization, the
three-way characterization of Mumford semistability on curves, explicit filtrations on curves and
`projectiveLine k`, and breakpoint uniqueness and slope majorization with sharp equality criteria,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.hnPartialRank`, `PaperLib.AlgebraicGeometry.hnPartialDeg`:
  partial rank and degree prefix sums for tuples `Fin s → ℕ` and `Fin s → ℤ`.
- `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration`:
  length-`s` ascending filtration of a constant-rank finite locally free sheaf `E : FixedRank X r`.
- `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.stepToTop`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.IsHarderNarasimhan`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.maxSlope`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.minSlope`:
  canonical step-to-ambient morphisms, Harder–Narasimhan filtration predicate, and extremal slopes.
- `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.ofSemistable`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration.ofBiprodLine`,
  `PaperLib.AlgebraicGeometry.projectiveLine.twistingBiprodStepFiltration`:
  canonical length-`1` and length-`2` split Harder–Narasimhan filtrations.

## Main results

- Under `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.StepFiltration`:
  `mono_stepToTop`, `stepRank_eq_hnPartialRank`, `vectorBundleDegree_step_eq_hnPartialDeg`,
  `minSlope_le_mumfordSlope`, `mumfordSlope_le_maxSlope`, `not_isMumfordSemistable_of_one_lt`,
  `tfae_isMumfordSemistable`, `isHarderNarasimhan_ofSemistable`, and
  `isHarderNarasimhan_ofBiprodLine`.
- Under `PaperLib.AlgebraicGeometry.projectiveLine`:
  `isHarderNarasimhan_twistingBiprodStepFiltration`,
  `not_isHarderNarasimhan_twistingBiprodStepFiltration_of_le`:
  explicit Harder–Narasimhan characterizations on `projectiveLine k`.
- `PaperLib.AlgebraicGeometry.existsUnique_hnBreakpoint_interval`,
  `PaperLib.AlgebraicGeometry.hnSlopeMajorization_discrepancy`,
  `PaperLib.AlgebraicGeometry.sum_mul_slope_le_hnPartialDeg_add`,
  `PaperLib.AlgebraicGeometry.sum_mul_slope_eq_hnPartialDeg_add_iff`,
  `PaperLib.AlgebraicGeometry.deg_le_hnPartialDeg_succ_of_intersections`,
  `PaperLib.AlgebraicGeometry.intersections_eq_of_deg_eq_hnPartialDeg_succ`:
  breakpoint uniqueness, rational discrepancy identity, slope majorization, and sharp equality.

## References

- G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Mathematische Annalen (1975), doi:10.1007/bf01357141.
- D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, Cambridge University
  Press (2010), doi:10.1017/cbo9780511711985.
- C. Okonek, M. Schneider, and H. Spindler, *Vector Bundles on Complex Projective Spaces*,
  Progress in Mathematics 3, Springer (1980), doi:10.1007/978-1-4757-1460-9.
- R. Friedman, *Algebraic Surfaces and Holomorphic Vector Bundles*, Universitext, Springer (1998),
  doi:10.1007/978-1-4612-1688-9.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order Scheme.Modules
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

private lemma shortExact_zero_left_hn {X : Scheme.{u}} {Z M N : X.Modules} (hz : Limits.IsZero Z)
    (e : M ≅ N) : (ShortComplex.mk (0 : Z ⟶ M) e.hom Limits.zero_comp).ShortExact := by
  have : Mono (0 : Z ⟶ M) := ⟨fun g₁ g₂ _ ↦ hz.eq_of_tgt g₁ g₂⟩
  have hcok : IsColimit (CokernelCofork.ofπ e.hom (Limits.zero_comp : (0 : Z ⟶ M) ≫ e.hom = 0)) :=
    CokernelCofork.IsColimit.ofπ _ _ (fun k _ ↦ e.inv ≫ k)
      (fun k _ ↦ Iso.hom_inv_id_assoc e k) (fun k _ m hm ↦ by rw [← hm, Iso.inv_hom_id_assoc])
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.mk (0 : Z ⟶ M) e.hom Limits.zero_comp).exact_of_g_is_cokernel hcok)
    inferInstance inferInstance

private lemma finset_lt_succ_hn {s : ℕ} (h : Fin s) :
    Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1 + 1) =
      insert h (Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-! ### Section 1: Partial Ranks, Partial Degrees, and Scheme Step Filtrations -/

/-- Partial rank sum `ρ_m = ∑_{i < m} q_i ∈ ℕ` of a rank tuple `q : Fin s → ℕ`. -/
@[expose] def hnPartialRank {s : ℕ} (q : Fin s → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < m), q i

/-- Definitional unfolding of `hnPartialRank`. -/
lemma hnPartialRank_def {s : ℕ} (q : Fin s → ℕ) (m : ℕ) :
    hnPartialRank q m = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < m), q i := rfl

/-- The empty prefix rank sum (`m = 0`) vanishes. -/
@[simp, grind =] lemma hnPartialRank_zero {s : ℕ} (q : Fin s → ℕ) : hnPartialRank q 0 = 0 := by
  simp [hnPartialRank_def]

/-- The full prefix rank sum (`m = s`) equals `∑ i : Fin s, q i`. -/
@[simp, grind =] lemma hnPartialRank_self {s : ℕ} (q : Fin s → ℕ) :
    hnPartialRank q s = ∑ i : Fin s, q i :=
  congrArg (fun S ↦ ∑ i ∈ S, q i) (Finset.ext fun _ ↦ by simp)

/-- Step recursion for `hnPartialRank` at index `h.1 + 1`. -/
@[simp, grind =] lemma hnPartialRank_succ {s : ℕ} (q : Fin s → ℕ) (h : Fin s) :
    hnPartialRank q (h.1 + 1) = hnPartialRank q h.1 + q h := by
  rw [hnPartialRank_def, finset_lt_succ_hn h, Finset.sum_insert (by simp), add_comm,
    ← hnPartialRank_def]

/-- Monotonicity of `hnPartialRank` in the prefix index `m`. -/
@[gcongr] lemma hnPartialRank_mono {s : ℕ} (q : Fin s → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    hnPartialRank q m₁ ≤ hnPartialRank q m₂ := by
  rw [hnPartialRank_def, hnPartialRank_def]
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Partial degree sum `D_m = ∑_{i < m} d_i ∈ ℤ` of a degree tuple `d : Fin s → ℤ`. -/
@[expose] def hnPartialDeg {s : ℕ} (d : Fin s → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < m), d i

/-- Definitional unfolding of `hnPartialDeg`. -/
lemma hnPartialDeg_def {s : ℕ} (d : Fin s → ℤ) (m : ℕ) :
    hnPartialDeg d m = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < m), d i := rfl

/-- The empty prefix degree sum (`m = 0`) vanishes. -/
@[simp, grind =] lemma hnPartialDeg_zero {s : ℕ} (d : Fin s → ℤ) : hnPartialDeg d 0 = 0 := by
  simp [hnPartialDeg_def]

/-- The full prefix degree sum (`m = s`) equals `∑ i : Fin s, d i`. -/
@[simp, grind =] lemma hnPartialDeg_self {s : ℕ} (d : Fin s → ℤ) :
    hnPartialDeg d s = ∑ i : Fin s, d i :=
  congrArg (fun S ↦ ∑ i ∈ S, d i) (Finset.ext fun _ ↦ by simp)

/-- Step recursion for `hnPartialDeg` at index `h.1 + 1`. -/
@[simp, grind =] lemma hnPartialDeg_succ {s : ℕ} (d : Fin s → ℤ) (h : Fin s) :
    hnPartialDeg d (h.1 + 1) = hnPartialDeg d h.1 + d h := by
  rw [hnPartialDeg_def, finset_lt_succ_hn h, Finset.sum_insert (by simp), add_comm,
    ← hnPartialDeg_def]

namespace FiniteLocallyFreeSheaf.FixedRank

private def castRank {X : Scheme.{u}} {r₁ r₂ : ℕ} (E : FixedRank X r₁) (h : r₁ = r₂) :
    FixedRank X r₂ := ⟨E.obj, (isConstantRank_iff _ r₂).mpr fun x ↦ (E.rank_apply x).trans h⟩

private lemma vectorBundleDegree_castRank (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r₁ r₂ : ℕ} (E : FixedRank X r₁) (h : r₁ = r₂) :
    vectorBundleDegree k (castRank E h) = vectorBundleDegree k E := by
  rw [vectorBundleDegree_def, vectorBundleDegree_def]
  exact congrArg (fun n : ℕ ↦
    eulerCharBelow k X E.obj.obj 2 - (n : ℤ) * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2)
    h.symm

private lemma isMumfordSemistable_castRank (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r₁ r₂ : ℕ} {E : FixedRank X r₁} (h : r₁ = r₂)
    (hE : IsMumfordSemistable k E) : IsMumfordSemistable k (castRank E h) := by
  subst h
  exact (isMumfordSemistable_congr k (Iso.refl E.obj.obj)).mp hE

/-- A length-`s` ascending step filtration of `E : FixedRank X r` on a scheme `X`. -/
structure StepFiltration {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) (s : ℕ) where
  /-- Rank `r_j` of the `j`-th filtration step (`0 ≤ j ≤ s`). -/
  stepRank : Fin (s + 1) → ℕ
  /-- The `j`-th constant-rank locally free step sheaf `ℰ_j` of rank `stepRank j`. -/
  step : ∀ j : Fin (s + 1), FixedRank X (stepRank j)
  /-- Rank `q_i` of the `i`-th successive quotient (`0 ≤ i < s`). -/
  quotRank : Fin s → ℕ
  /-- The `i`-th constant-rank locally free quotient sheaf `𝒬_i` of rank `quotRank i`. -/
  quot : ∀ i : Fin s, FixedRank X (quotRank i)
  /-- Inclusion morphism `ι_i : ℰ_i ⟶ ℰ_{i+1}` in `X.Modules`. -/
  incl : ∀ i : Fin s, (step i.castSucc).obj.obj ⟶ (step i.succ).obj.obj
  /-- Projection morphism `π_i : ℰ_{i+1} ⟶ 𝒬_i` in `X.Modules`. -/
  proj : ∀ i : Fin s, (step i.succ).obj.obj ⟶ (quot i).obj.obj
  /-- Top isomorphism `ℰ_s ≅ E` in `X.Modules`. -/
  topIso : (step (Fin.last s)).obj.obj ≅ E.obj.obj

namespace StepFiltration

section Defs

variable {X : Scheme.{u}} {r s : ℕ} {E : FixedRank X r}

/-- Composite morphism `ℰ_j ⟶ E` composing `incl i` (`j ≤ i < s`) with `topIso.hom`. -/
@[expose] def stepToTop (F : StepFiltration E s) (j : Fin (s + 1)) :
    (F.step j).obj.obj ⟶ E.obj.obj :=
  Fin.reverseInduction (motive := fun j ↦ (F.step j).obj.obj ⟶ E.obj.obj)
    F.topIso.hom (fun i f ↦ F.incl i ≫ f) j

/-- Definitional unfolding of `StepFiltration.stepToTop`. -/
lemma stepToTop_def (F : StepFiltration E s) (j : Fin (s + 1)) :
    F.stepToTop j = Fin.reverseInduction (motive := fun j ↦ (F.step j).obj.obj ⟶ E.obj.obj)
      F.topIso.hom (fun i f ↦ F.incl i ≫ f) j := rfl

/-- Evaluating `stepToTop` at the top index `Fin.last s` gives `F.topIso.hom`. -/
@[simp, grind =] lemma stepToTop_last (F : StepFiltration E s) :
    F.stepToTop (Fin.last s) = F.topIso.hom := Fin.reverseInduction_last

/-- Step compatibility `F.stepToTop i.castSucc = F.incl i ≫ F.stepToTop i.succ`. -/
@[simp, grind =] lemma stepToTop_castSucc (F : StepFiltration E s) (i : Fin s) :
    F.stepToTop i.castSucc = F.incl i ≫ F.stepToTop i.succ := Fin.reverseInduction_castSucc i

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- `F : StepFiltration E s` is a *Harder–Narasimhan filtration* over `k` if `0 < r`, `1 ≤ s`,
`r_0 = 0`, `r_s = r`, each `𝒬_i` has rank `> 0`, is Mumford semistable over `k`, and fits into a
short exact sequence `0 → ℰ_i → ℰ_{i+1} → 𝒬_i → 0`, and `i ↦ μ_k(𝒬_i)` is strictly decreasing. -/
@[expose] def IsHarderNarasimhan (F : StepFiltration E s) : Prop :=
  0 < r ∧ 1 ≤ s ∧ F.stepRank 0 = 0 ∧ F.stepRank (Fin.last s) = r ∧
    (∀ i : Fin s, 0 < F.quotRank i ∧ IsMumfordSemistable k (F.quot i) ∧
      ∃ hzero : F.incl i ≫ F.proj i = 0, (ShortComplex.mk (F.incl i) (F.proj i) hzero).ShortExact) ∧
    StrictAnti (fun i : Fin s ↦ mumfordSlope k (F.quot i))

/-- Definitional unfolding of `StepFiltration.IsHarderNarasimhan`. -/
lemma isHarderNarasimhan_def (F : StepFiltration E s) :
    F.IsHarderNarasimhan k = (0 < r ∧ 1 ≤ s ∧ F.stepRank 0 = 0 ∧ F.stepRank (Fin.last s) = r ∧
      (∀ i : Fin s, 0 < F.quotRank i ∧ IsMumfordSemistable k (F.quot i) ∧
        ∃ hzero : F.incl i ≫ F.proj i = 0,
          (ShortComplex.mk (F.incl i) (F.proj i) hzero).ShortExact) ∧
      StrictAnti (fun i : Fin s ↦ mumfordSlope k (F.quot i))) := rfl

/-- Logical equivalence unfolding `StepFiltration.IsHarderNarasimhan`. -/
@[grind =] lemma isHarderNarasimhan_iff {F : StepFiltration E s} :
    F.IsHarderNarasimhan k ↔ 0 < r ∧ 1 ≤ s ∧ F.stepRank 0 = 0 ∧ F.stepRank (Fin.last s) = r ∧
      (∀ i : Fin s, 0 < F.quotRank i ∧ IsMumfordSemistable k (F.quot i) ∧
        ∃ hzero : F.incl i ≫ F.proj i = 0,
          (ShortComplex.mk (F.incl i) (F.proj i) hzero).ShortExact) ∧
      StrictAnti (fun i : Fin s ↦ mumfordSlope k (F.quot i)) := Iff.rfl

/-- Maximal slope `μ_max(F) = μ_k(𝒬_0) ∈ ℚ` of a nonempty step filtration (`[NeZero s]`). -/
@[expose] def maxSlope (F : StepFiltration E s) [NeZero s] : ℚ :=
  mumfordSlope k (F.quot ⟨0, NeZero.pos s⟩)

/-- Definitional unfolding of `StepFiltration.maxSlope`. -/
lemma maxSlope_def (F : StepFiltration E s) [NeZero s] :
    F.maxSlope k = mumfordSlope k (F.quot ⟨0, NeZero.pos s⟩) := rfl

/-- Minimal slope `μ_min(F) = μ_k(𝒬_{s-1}) ∈ ℚ` of a nonempty step filtration (`[NeZero s]`). -/
@[expose] def minSlope (F : StepFiltration E s) [NeZero s] : ℚ :=
  mumfordSlope k (F.quot ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩)

/-- Definitional unfolding of `StepFiltration.minSlope`. -/
lemma minSlope_def (F : StepFiltration E s) [NeZero s] :
    F.minSlope k = mumfordSlope k (F.quot ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩) :=
  rfl

section Projections

variable {k} {F : StepFiltration E s}

/-- The ambient bundle rank `r` of a Harder–Narasimhan filtration is strictly positive. -/
lemma IsHarderNarasimhan.rank_pos (hF : F.IsHarderNarasimhan k) : 0 < r := hF.1

/-- Every Harder–Narasimhan filtration has length `1 ≤ s`. -/
lemma IsHarderNarasimhan.one_le_length (hF : F.IsHarderNarasimhan k) : 1 ≤ s := hF.2.1

/-- The initial step rank `stepRank 0` of a Harder–Narasimhan filtration equals `0`. -/
lemma IsHarderNarasimhan.stepRank_zero (hF : F.IsHarderNarasimhan k) : F.stepRank 0 = 0 := hF.2.2.1

/-- The final step rank `stepRank (Fin.last s)` of a Harder–Narasimhan filtration equals `r`. -/
lemma IsHarderNarasimhan.stepRank_last (hF : F.IsHarderNarasimhan k) :
    F.stepRank (Fin.last s) = r := hF.2.2.2.1

/-- Every successive quotient of a Harder–Narasimhan filtration has strictly positive rank. -/
lemma IsHarderNarasimhan.quotRank_pos (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    0 < F.quotRank i := (hF.2.2.2.2.1 i).1

/-- Every successive quotient of a Harder–Narasimhan filtration is Mumford semistable over `k`. -/
lemma IsHarderNarasimhan.isMumfordSemistable_quot (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    IsMumfordSemistable k (F.quot i) := (hF.2.2.2.2.1 i).2.1

/-- Each filtration step `i` yields a short exact sequence `0 → ℰ_i → ℰ_{i+1} → 𝒬_i → 0`. -/
lemma IsHarderNarasimhan.exists_shortExact (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    ∃ hzero : F.incl i ≫ F.proj i = 0,
      (ShortComplex.mk (F.incl i) (F.proj i) hzero).ShortExact := (hF.2.2.2.2.1 i).2.2

/-- Successive quotient Mumford slopes are strictly decreasing along a Harder–Narasimhan
filtration. -/
lemma IsHarderNarasimhan.strictAnti_quot_slope (hF : F.IsHarderNarasimhan k) :
    StrictAnti (fun i : Fin s ↦ mumfordSlope k (F.quot i)) := hF.2.2.2.2.2

/-- Every step inclusion `F.incl i` in a Harder–Narasimhan filtration is a monomorphism. -/
lemma IsHarderNarasimhan.mono_incl (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    Mono (F.incl i) := (hF.exists_shortExact i).choose_spec.mono_f

/-- Every composite morphism `F.stepToTop j : ℰ_j ⟶ E` is a monomorphism in `X.Modules`. -/
theorem mono_stepToTop (hF : F.IsHarderNarasimhan k) (j : Fin (s + 1)) : Mono (F.stepToTop j) := by
  refine Fin.reverseInduction (motive := fun j ↦ Mono (F.stepToTop j)) ?_ ?_ j
  · rw [stepToTop_last]; infer_instance
  · intro i _; rw [stepToTop_castSucc]; have := hF.mono_incl i; exact mono_comp _ _

/-- Every quotient slope is at least `F.minSlope k` (valid on any scheme over `Spec k`). -/
theorem minSlope_le_quot_mumfordSlope [NeZero s] (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    F.minSlope k ≤ mumfordSlope k (F.quot i) := by
  rw [minSlope_def]
  exact hF.strictAnti_quot_slope.antitone (Fin.le_def.mpr (by have := i.2; dsimp; omega))

/-- Every quotient slope is at most `F.maxSlope k` (valid on any scheme over `Spec k`). -/
theorem quot_mumfordSlope_le_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    mumfordSlope k (F.quot i) ≤ F.maxSlope k := by
  rw [maxSlope_def]; exact hF.strictAnti_quot_slope.antitone (Fin.le_def.mpr (Nat.zero_le _))

/-- In any Harder–Narasimhan filtration with `[NeZero s]`, `F.minSlope k ≤ F.maxSlope k`. -/
theorem minSlope_le_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    F.minSlope k ≤ F.maxSlope k := minSlope_le_quot_mumfordSlope hF ⟨0, NeZero.pos s⟩

/-- In any Harder–Narasimhan filtration with `[NeZero s]`, `s = 1 ↔ F.minSlope k = F.maxSlope k`. -/
theorem length_eq_one_iff_minSlope_eq_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    s = 1 ↔ F.minSlope k = F.maxSlope k := by
  rw [minSlope_def, maxSlope_def]
  refine ⟨fun hs1 ↦ congrArg (fun i ↦ mumfordSlope k (F.quot i)) (Fin.ext (by dsimp; omega)),
    fun heq ↦ ?_⟩
  have := NeZero.pos s
  have : s - 1 = 0 := congrArg Fin.val (hF.strictAnti_quot_slope.injective heq)
  omega

private lemma isZero_step_zero (hF : F.IsHarderNarasimhan k) : Limits.IsZero (F.step 0).obj.obj :=
  isZero_obj_of_rank_eq_zero (F.step 0) hF.stepRank_zero

private lemma vectorBundleDegree_step_zero (hF : F.IsHarderNarasimhan k) :
    vectorBundleDegree k (F.step 0) = 0 := by
  have heq : vectorBundleDegree k (castRank (F.step 0) hF.stepRank_zero) =
      vectorBundleDegree k (FixedRank.free X 0) :=
    vectorBundleDegree_congr k
      ((isZero_step_zero hF).iso (isZero_obj_of_rank_eq_zero (FixedRank.free X 0) rfl))
  rwa [vectorBundleDegree_castRank, vectorBundleDegree_free] at heq

private lemma quot_deg_cast_eq_mul_slope (hF : F.IsHarderNarasimhan k) (i : Fin s) :
    (vectorBundleDegree k (F.quot i) : ℚ) = (F.quotRank i : ℚ) * mumfordSlope k (F.quot i) := by
  rw [mumfordSlope_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hF.quotRank_pos i).ne')]

end Projections

end Defs

/-! ### Section 2: Prefix Additivity, Extremal Bounds, and Semistability Equivalence on Curves -/

section NonemptyRankAdditivity

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [Nonempty X]
  {r s : ℕ} {E : FixedRank X r} {F : StepFiltration E s}

/-- Prefix rank additivity on any nonempty scheme: `F.stepRank j = ∑_{i < j} F.quotRank i`. -/
theorem stepRank_eq_hnPartialRank (hF : F.IsHarderNarasimhan k) (j : Fin (s + 1)) :
    F.stepRank j = hnPartialRank F.quotRank j.1 := by
  refine Fin.induction (motive := fun j ↦ F.stepRank j = hnPartialRank F.quotRank j.1) ?_ ?_ j
  · rw [hF.stepRank_zero, Fin.val_zero, hnPartialRank_zero]
  · intro i ih; obtain ⟨_, hS⟩ := hF.exists_shortExact i
    rw [shortExact_rank_eq hS, ih, Fin.val_succ, Fin.val_castSucc, hnPartialRank_succ]

/-- Total rank additivity on any nonempty scheme: `r = ∑_{i = 0}^{s - 1} F.quotRank i`. -/
theorem rank_eq_sum_quotRank (hF : F.IsHarderNarasimhan k) : r = ∑ i : Fin s, F.quotRank i := by
  have h := stepRank_eq_hnPartialRank hF (Fin.last s)
  rwa [hF.stepRank_last, Fin.val_last, hnPartialRank_self] at h

private lemma rank_cast_eq_sum_quotRank (hF : F.IsHarderNarasimhan k) :
    (r : ℚ) = ∑ i : Fin s, (F.quotRank i : ℚ) := by
  simpa only [Nat.cast_sum] using congrArg (Nat.cast (R := ℚ)) (rank_eq_sum_quotRank hF)

/-- The first nonzero filtration step `ℰ_1` has rank `r_1 = q_0`. -/
theorem stepRank_one_eq_quotRank_zero (hF : F.IsHarderNarasimhan k) :
    F.stepRank ⟨1, Nat.succ_lt_succ hF.one_le_length⟩ = F.quotRank ⟨0, hF.one_le_length⟩ := by
  have h := stepRank_eq_hnPartialRank hF ⟨1, Nat.succ_lt_succ hF.one_le_length⟩
  simpa using h.trans (hnPartialRank_succ F.quotRank ⟨0, hF.one_le_length⟩)

/-- When `1 < s`, the first step rank strictly separates `0` and `r`: `0 < r_1 < r`. -/
theorem stepRank_one_pos_and_lt_of_one_lt (hF : F.IsHarderNarasimhan k) (hs : 1 < s) :
    0 < F.stepRank ⟨1, Nat.succ_lt_succ hF.one_le_length⟩ ∧
      F.stepRank ⟨1, Nat.succ_lt_succ hF.one_le_length⟩ < r := by
  have hr1 := stepRank_one_eq_quotRank_zero hF
  refine ⟨hr1 ▸ hF.quotRank_pos ⟨0, hF.one_le_length⟩, ?_⟩
  have hle : hnPartialRank F.quotRank 2 ≤ hnPartialRank F.quotRank s :=
    hnPartialRank_mono F.quotRank hs
  have hsucc2 := hnPartialRank_succ F.quotRank ⟨1, hs⟩
  have hsucc1 := hnPartialRank_succ F.quotRank ⟨0, hF.one_le_length⟩
  have h0 := hnPartialRank_zero F.quotRank
  have hq1 := hF.quotRank_pos ⟨1, hs⟩
  rw [hnPartialRank_self, ← rank_eq_sum_quotRank hF] at hle
  dsimp at hsucc2 hsucc1
  omega

end NonemptyRankAdditivity

section CurveExtremalBounds

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r s : ℕ} {E : FixedRank X r} {F : StepFiltration E s}

/-- Prefix degree additivity on curves: `deg_k(ℰ_j) = ∑_{i < j} deg_k(𝒬_i)`. -/
theorem vectorBundleDegree_step_eq_hnPartialDeg (hF : F.IsHarderNarasimhan k) (j : Fin (s + 1)) :
    vectorBundleDegree k (F.step j) =
      hnPartialDeg (fun i ↦ vectorBundleDegree k (F.quot i)) j.1 := by
  refine Fin.induction (motive := fun j ↦ vectorBundleDegree k (F.step j) =
      hnPartialDeg (fun i ↦ vectorBundleDegree k (F.quot i)) j.1) ?_ ?_ j
  · rw [vectorBundleDegree_step_zero hF, Fin.val_zero, hnPartialDeg_zero]
  · intro i ih; obtain ⟨_, hS⟩ := hF.exists_shortExact i
    rw [vectorBundleDegree_add_of_shortExact_of_isCurveOver k hS
      (shortExact_rank_eq hS), ih, Fin.val_succ, Fin.val_castSucc, hnPartialDeg_succ]

/-- Total degree additivity on a curve: `deg_k(E) = ∑_{i = 0}^{s - 1} deg_k(𝒬_i)`. -/
theorem vectorBundleDegree_eq_sum_quot (hF : F.IsHarderNarasimhan k) :
    vectorBundleDegree k E = ∑ i : Fin s, vectorBundleDegree k (F.quot i) := by
  have hcongr : vectorBundleDegree k (castRank (F.step (Fin.last s)) hF.stepRank_last) =
      vectorBundleDegree k E := vectorBundleDegree_congr k F.topIso
  rw [vectorBundleDegree_castRank] at hcongr
  have hstep := vectorBundleDegree_step_eq_hnPartialDeg hF (Fin.last s)
  rwa [Fin.val_last, hnPartialDeg_self, hcongr] at hstep

/-- Lower Harder–Narasimhan extremal slope bound on a curve: `μ_min(F) ≤ μ_k(E)`. -/
theorem minSlope_le_mumfordSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    F.minSlope k ≤ mumfordSlope k E := by
  rw [mumfordSlope_def, le_div_iff₀ (Nat.cast_pos.mpr hF.rank_pos),
    vectorBundleDegree_eq_sum_quot hF, Int.cast_sum, rank_cast_eq_sum_quotRank hF, mul_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [quot_deg_cast_eq_mul_slope hF i]
  exact mul_le_mul_of_nonneg_left (minSlope_le_quot_mumfordSlope hF i) (Nat.cast_nonneg _)

/-- Upper Harder–Narasimhan extremal slope bound on a curve: `μ_k(E) ≤ μ_max(F)`. -/
theorem mumfordSlope_le_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    mumfordSlope k E ≤ F.maxSlope k := by
  rw [mumfordSlope_def, div_le_iff₀ (Nat.cast_pos.mpr hF.rank_pos),
    vectorBundleDegree_eq_sum_quot hF, Int.cast_sum, rank_cast_eq_sum_quotRank hF, mul_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [quot_deg_cast_eq_mul_slope hF i]
  exact mul_le_mul_of_nonneg_left (quot_mumfordSlope_le_maxSlope hF i) (Nat.cast_nonneg _)

/-- Combined Harder–Narasimhan extremal slope bounds: `μ_min(F) ≤ μ_k(E) ≤ μ_max(F)`. -/
theorem minSlope_le_and_mumfordSlope_le_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    F.minSlope k ≤ mumfordSlope k E ∧ mumfordSlope k E ≤ F.maxSlope k :=
  ⟨minSlope_le_mumfordSlope hF, mumfordSlope_le_maxSlope hF⟩

/-- The first nonzero filtration step `ℰ_1` has Mumford slope equal to `F.maxSlope k`. -/
theorem mumfordSlope_step_one_eq_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    mumfordSlope k (F.step ⟨1, Nat.succ_lt_succ hF.one_le_length⟩) = F.maxSlope k := by
  have hd1 := vectorBundleDegree_step_eq_hnPartialDeg hF ⟨1, Nat.succ_lt_succ hF.one_le_length⟩
  have hd_succ := hnPartialDeg_succ (fun i ↦ vectorBundleDegree k (F.quot i)) ⟨0, hF.one_le_length⟩
  have hd_eq : vectorBundleDegree k (F.step ⟨1, Nat.succ_lt_succ hF.one_le_length⟩) =
      vectorBundleDegree k (F.quot ⟨0, NeZero.pos s⟩) := by simpa using hd1.trans hd_succ
  rw [mumfordSlope_def, maxSlope_def, mumfordSlope_def, hd_eq, stepRank_one_eq_quotRank_zero hF]

/-- When `1 < s`, the ambient slope strictly exceeds the minimal slope: `μ_min(F) < μ_k(E)`. -/
theorem minSlope_lt_mumfordSlope_of_one_lt [NeZero s] (hF : F.IsHarderNarasimhan k)
    (hs : 1 < s) : F.minSlope k < mumfordSlope k E := by
  rw [mumfordSlope_def, lt_div_iff₀ (Nat.cast_pos.mpr hF.rank_pos),
    vectorBundleDegree_eq_sum_quot hF, Int.cast_sum, rank_cast_eq_sum_quotRank hF, mul_comm,
    Finset.sum_mul]
  let i₀ : Fin s := ⟨0, NeZero.pos s⟩
  let i_last : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [quot_deg_cast_eq_mul_slope hF i]
    exact mul_le_mul_of_nonneg_left (minSlope_le_quot_mumfordSlope hF i) (Nat.cast_nonneg _)
  · rw [quot_deg_cast_eq_mul_slope hF i₀, minSlope_def]
    exact mul_lt_mul_of_pos_left
      (hF.strictAnti_quot_slope (Fin.lt_def.mpr (by dsimp [i₀, i_last]; omega)))
      (Nat.cast_pos.mpr (hF.quotRank_pos i₀))

/-- When `1 < s`, the ambient slope is strictly below the maximal slope: `μ_k(E) < μ_max(F)`. -/
theorem mumfordSlope_lt_maxSlope_of_one_lt [NeZero s] (hF : F.IsHarderNarasimhan k)
    (hs : 1 < s) : mumfordSlope k E < F.maxSlope k := by
  rw [mumfordSlope_def, div_lt_iff₀ (Nat.cast_pos.mpr hF.rank_pos),
    vectorBundleDegree_eq_sum_quot hF, Int.cast_sum, rank_cast_eq_sum_quotRank hF, mul_comm,
    Finset.sum_mul]
  let i₁ : Fin s := ⟨1, hs⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
  · rw [quot_deg_cast_eq_mul_slope hF i]
    exact mul_le_mul_of_nonneg_left (quot_mumfordSlope_le_maxSlope hF i) (Nat.cast_nonneg _)
  · rw [quot_deg_cast_eq_mul_slope hF i₁, maxSlope_def]
    exact mul_lt_mul_of_pos_left (hF.strictAnti_quot_slope (Fin.lt_def.mpr Nat.zero_lt_one))
      (Nat.cast_pos.mpr (hF.quotRank_pos i₁))

/-- First-step destabilization: if `1 < s`, then `0 < r` and `¬ IsMumfordSemistable k E`. -/
theorem not_isMumfordSemistable_of_one_lt (hF : F.IsHarderNarasimhan k) (hs : 1 < s) :
    0 < r ∧ ¬ IsMumfordSemistable k E := by
  have : NeZero s := ⟨by omega⟩
  refine ⟨hF.rank_pos, fun hss ↦ ?_⟩
  let j₁ : Fin (s + 1) := ⟨1, Nat.succ_lt_succ hF.one_le_length⟩
  have := mono_stepToTop hF j₁
  obtain ⟨hr1_pos, _⟩ := stepRank_one_pos_and_lt_of_one_lt hF hs
  have hle := hss.mumfordSlope_le_of_mono hr1_pos (F.stepToTop j₁)
  rw [mumfordSlope_step_one_eq_maxSlope hF] at hle
  exact (mumfordSlope_lt_maxSlope_of_one_lt hF hs).not_ge hle

/-- Semistability length criterion: on a curve, `E` is Mumford semistable over `k` iff `s = 1`. -/
theorem isMumfordSemistable_iff_length_eq_one (hF : F.IsHarderNarasimhan k) :
    IsMumfordSemistable k E ↔ s = 1 := by
  refine ⟨fun hss ↦ ?_, fun hs1 ↦ ?_⟩
  · by_contra hne
    exact (not_isMumfordSemistable_of_one_lt hF (lt_of_le_of_ne hF.one_le_length (Ne.symm hne))).2
      hss
  · subst hs1
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    obtain ⟨_, hS⟩ := hF.exists_shortExact i₀
    have : IsIso (F.proj i₀) := hS.isIso_g_iff.mpr (isZero_step_zero hF)
    let e_quot_E : (F.quot i₀).obj.obj ≅ E.obj.obj := (asIso (F.proj i₀)).symm ≪≫ F.topIso
    have hr_eq : F.quotRank i₀ = r := by simpa [i₀] using (rank_eq_sum_quotRank hF).symm
    exact (isMumfordSemistable_congr k (e := e_quot_E)).mp
      (isMumfordSemistable_castRank k hr_eq (hF.isMumfordSemistable_quot i₀))

/-- Semistability slope criterion: `IsMumfordSemistable k E ↔ F.minSlope k = F.maxSlope k`. -/
theorem isMumfordSemistable_iff_minSlope_eq_maxSlope [NeZero s] (hF : F.IsHarderNarasimhan k) :
    IsMumfordSemistable k E ↔ F.minSlope k = F.maxSlope k :=
  (isMumfordSemistable_iff_length_eq_one hF).trans (length_eq_one_iff_minSlope_eq_maxSlope hF)

/-- Three-way `List.TFAE` characterization of Mumford semistability on a curve. -/
theorem tfae_isMumfordSemistable [NeZero s] (hF : F.IsHarderNarasimhan k) :
    List.TFAE [IsMumfordSemistable k E, s = 1, F.minSlope k = F.maxSlope k] := by
  tfae_have 1 ↔ 2 := isMumfordSemistable_iff_length_eq_one hF
  tfae_have 2 ↔ 3 := length_eq_one_iff_minSlope_eq_maxSlope hF
  tfae_finish

end CurveExtremalBounds

/-! ### Section 3: Explicit Filtrations on Curves and on `projectiveLine k` -/

section ExplicitFiltrations

/-- Canonical length-`1` step filtration `0 → 0 → E → E → 0` of any fixed-rank bundle `E`. -/
@[expose] def ofSemistable {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r) : StepFiltration E 1 where
  stepRank | ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩ => r
  step | ⟨0, _⟩ => FixedRank.free X 0 | ⟨_ + 1, _⟩ => E
  quotRank := fun _ ↦ r
  quot := fun _ ↦ E
  incl | ⟨0, _⟩ => 0
  proj | ⟨0, _⟩ => 𝟙 E.obj.obj
  topIso := Iso.refl E.obj.obj

/-- Every quotient rank of `ofSemistable E` equals `r`. -/
@[simp, grind =] lemma ofSemistable_quotRank {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r)
    (i : Fin 1) : (ofSemistable E).quotRank i = r := rfl

/-- The unique successive quotient of `ofSemistable E` is `E`. -/
@[simp, grind =] lemma ofSemistable_quot {X : Scheme.{u}} {r : ℕ} (E : FixedRank X r)
    (i : Fin 1) : (ofSemistable E).quot i = E := rfl

/-- For any Mumford-semistable bundle `E`, `ofSemistable E` is a Harder–Narasimhan filtration. -/
theorem isHarderNarasimhan_ofSemistable {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r : ℕ} {E : FixedRank X r} (hE : IsMumfordSemistable k E) :
    (ofSemistable E).IsHarderNarasimhan k := by
  refine ⟨hE.rank_pos, le_rfl, rfl, rfl, fun i ↦ ?_,
    fun i j hij ↦ (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim⟩
  fin_cases i
  exact ⟨hE.rank_pos, hE, Limits.zero_comp,
    shortExact_zero_left_hn (isZero_obj_of_rank_eq_zero (FixedRank.free X 0) rfl)
      (Iso.refl E.obj.obj)⟩

/-- Maximal slope of `ofSemistable E` equals `mumfordSlope k E`. -/
@[simp, grind =] theorem maxSlope_ofSemistable (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r : ℕ} (E : FixedRank X r) :
    (ofSemistable E).maxSlope k = mumfordSlope k E := rfl

/-- Minimal slope of `ofSemistable E` equals `mumfordSlope k E`. -/
@[simp, grind =] theorem minSlope_ofSemistable (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r : ℕ} (E : FixedRank X r) :
    (ofSemistable E).minSlope k = mumfordSlope k E := rfl

/-- Canonical length-`2` step filtration `0 → L₁ → L₁ ⊞ L₂ → L₂ → 0` of `biprodLine L₁ L₂`. -/
@[expose] def ofBiprodLine {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    StepFiltration (biprodLine L₁ L₂) 2 where
  stepRank | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨_ + 2, _⟩ => 2
  step
    | ⟨0, _⟩ => FixedRank.free X 0
    | ⟨1, _⟩ => (InvertibleSheaf.toFixedRankOne X).obj L₁
    | ⟨_ + 2, _⟩ => biprodLine L₁ L₂
  quotRank := fun _ ↦ 1
  quot
    | ⟨0, _⟩ => (InvertibleSheaf.toFixedRankOne X).obj L₁
    | ⟨_ + 1, _⟩ => (InvertibleSheaf.toFixedRankOne X).obj L₂
  incl
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
        (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans (ObjectProperty.ιOfLE_obj_obj _ L₁)) ≫
        Limits.biprod.inl ≫ (biprodLineObjIso L₁ L₂).inv
  proj
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => (biprodLineObjIso L₁ L₂).hom ≫ Limits.biprod.snd ≫
        eqToHom ((congrArg ObjectProperty.FullSubcategory.obj
          (InvertibleSheaf.toFixedRankOne_obj_obj X L₂)).trans
          (ObjectProperty.ιOfLE_obj_obj _ L₂)).symm
  topIso := Iso.refl _

/-- Every successive quotient rank of `ofBiprodLine L₁ L₂` equals `1`. -/
@[simp, grind =] lemma ofBiprodLine_quotRank {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X)
    (i : Fin 2) : (ofBiprodLine L₁ L₂).quotRank i = 1 := rfl

/-- The first successive quotient of `ofBiprodLine L₁ L₂` is `L₁`. -/
@[simp, grind =] lemma ofBiprodLine_quot_zero {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    (ofBiprodLine L₁ L₂).quot 0 = (InvertibleSheaf.toFixedRankOne X).obj L₁ :=
  rfl

/-- The second successive quotient of `ofBiprodLine L₁ L₂` is `L₂`. -/
@[simp, grind =] lemma ofBiprodLine_quot_one {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    (ofBiprodLine L₁ L₂).quot 1 = (InvertibleSheaf.toFixedRankOne X).obj L₂ := rfl

/-- Maximal slope of `ofBiprodLine L₁ L₂` equals `L₁.eulerDegree k`. -/
@[simp, grind =] theorem maxSlope_ofBiprodLine (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L₁ L₂ : InvertibleSheaf X) :
    (ofBiprodLine L₁ L₂).maxSlope k = L₁.eulerDegree k := by
  change mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₁) = _
  rw [mumfordSlope_def, vectorBundleDegree_toFixedRankOne_obj, Nat.cast_one, div_one]

/-- Minimal slope of `ofBiprodLine L₁ L₂` equals `L₂.eulerDegree k`. -/
@[simp, grind =] theorem minSlope_ofBiprodLine (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L₁ L₂ : InvertibleSheaf X) :
    (ofBiprodLine L₁ L₂).minSlope k = L₂.eulerDegree k := by
  change mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₂) = _
  rw [mumfordSlope_def, vectorBundleDegree_toFixedRankOne_obj, Nat.cast_one, div_one]

private lemma shortExact_ofBiprodLine_zero {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    ∃ hzero : (ofBiprodLine L₁ L₂).incl ⟨0, Nat.zero_lt_two⟩ ≫
        (ofBiprodLine L₁ L₂).proj ⟨0, Nat.zero_lt_two⟩ = 0,
      (ShortComplex.mk ((ofBiprodLine L₁ L₂).incl ⟨0, Nat.zero_lt_two⟩)
        ((ofBiprodLine L₁ L₂).proj ⟨0, Nat.zero_lt_two⟩) hzero).ShortExact :=
  ⟨Limits.zero_comp,
    shortExact_zero_left_hn (isZero_obj_of_rank_eq_zero (FixedRank.free X 0) rfl) (Iso.refl _)⟩

private lemma shortExact_ofBiprodLine_one {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    ∃ hzero : (ofBiprodLine L₁ L₂).incl ⟨1, Nat.one_lt_two⟩ ≫
        (ofBiprodLine L₁ L₂).proj ⟨1, Nat.one_lt_two⟩ = 0,
      (ShortComplex.mk ((ofBiprodLine L₁ L₂).incl ⟨1, Nat.one_lt_two⟩)
        ((ofBiprodLine L₁ L₂).proj ⟨1, Nat.one_lt_two⟩) hzero).ShortExact := by
  have heq₁ : ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj = L₁.obj :=
    (congrArg ObjectProperty.FullSubcategory.obj
      (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans (ObjectProperty.ιOfLE_obj_obj _ L₁)
  have heq₂ : ((InvertibleSheaf.toFixedRankOne X).obj L₂).obj.obj = L₂.obj :=
    (congrArg ObjectProperty.FullSubcategory.obj
      (InvertibleSheaf.toFixedRankOne_obj_obj X L₂)).trans (ObjectProperty.ιOfLE_obj_obj _ L₂)
  let f₁ : ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
    eqToHom heq₁ ≫ Limits.biprod.inl ≫ (biprodLineObjIso L₁ L₂).inv
  let g₁ : (biprodLine L₁ L₂).obj.obj ⟶ ((InvertibleSheaf.toFixedRankOne X).obj L₂).obj.obj :=
    (biprodLineObjIso L₁ L₂).hom ≫ Limits.biprod.snd ≫ eqToHom heq₂.symm
  have hzero : f₁ ≫ g₁ = 0 := by
    simp only [f₁, g₁, Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_snd_assoc,
      Limits.zero_comp, Limits.comp_zero]
  let S₀ : ShortComplex X.Modules :=
    ShortComplex.mk (Limits.biprod.inl : L₁.obj ⟶ L₁.obj ⊞ L₂.obj)
      (Limits.biprod.snd : L₁.obj ⊞ L₂.obj ⟶ L₂.obj) Limits.biprod.inl_snd
  let e : S₀ ≅ ShortComplex.mk f₁ g₁ hzero :=
    ShortComplex.isoMk (eqToIso heq₁.symm) (biprodLineObjIso L₁ L₂).symm (eqToIso heq₂.symm)
      (by simp [S₀, f₁]) (by simp [S₀, g₁])
  exact ⟨hzero, ShortComplex.shortExact_of_iso e
    (ShortComplex.Splitting.ofHasBinaryBiproduct L₁.obj L₂.obj).shortExact⟩

private lemma ofBiprodLine_step_ok (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L₁ L₂ : InvertibleSheaf X) (i : Fin 2) :
    0 < (ofBiprodLine L₁ L₂).quotRank i ∧
      IsMumfordSemistable k ((ofBiprodLine L₁ L₂).quot i) ∧
      ∃ hzero : (ofBiprodLine L₁ L₂).incl i ≫ (ofBiprodLine L₁ L₂).proj i = 0,
        (ShortComplex.mk ((ofBiprodLine L₁ L₂).incl i)
          ((ofBiprodLine L₁ L₂).proj i) hzero).ShortExact := by
  refine ⟨Nat.zero_lt_one, isMumfordSemistable_one k ((ofBiprodLine L₁ L₂).quot i), ?_⟩
  rcases i with ⟨_ | _ | n, hn⟩
  · exact shortExact_ofBiprodLine_zero L₁ L₂
  · exact shortExact_ofBiprodLine_one L₁ L₂
  · omega

private lemma ofBiprodLine_strictAnti (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L₁ L₂ : InvertibleSheaf X)
    (h : mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₂) <
      mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₁)) :
    StrictAnti (fun i : Fin 2 ↦ mumfordSlope k ((ofBiprodLine L₁ L₂).quot i)) := by
  rintro ⟨_ | i, hi⟩ ⟨_ | _ | j, hj⟩ hij
  · exact (lt_irrefl _ hij).elim
  · change mumfordSlope k ((ofBiprodLine L₁ L₂).quot 1) <
      mumfordSlope k ((ofBiprodLine L₁ L₂).quot 0)
    rwa [ofBiprodLine_quot_one, ofBiprodLine_quot_zero]
  · omega
  · exact (Nat.not_lt_zero _ (Fin.lt_def.mp hij)).elim
  · have := Fin.lt_def.mp hij; dsimp at this; omega
  · omega

/-- On a curve over `k` with DVR codimension-one stalks, `ofBiprodLine L₁ L₂` is Harder–Narasimhan
over `k` iff `deg_k(L₂) < deg_k(L₁)`. -/
theorem isHarderNarasimhan_ofBiprodLine (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    {L₁ L₂ : InvertibleSheaf X} :
    (ofBiprodLine L₁ L₂).IsHarderNarasimhan k ↔ L₂.eulerDegree k < L₁.eulerDegree k := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  have hslope : mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₂) <
      mumfordSlope k ((InvertibleSheaf.toFixedRankOne X).obj L₁) ↔
      L₂.eulerDegree k < L₁.eulerDegree k := by
    rw [mumfordSlope_def, mumfordSlope_def, vectorBundleDegree_toFixedRankOne_obj,
      vectorBundleDegree_toFixedRankOne_obj, Nat.cast_one, div_one, div_one, Int.cast_lt]
  refine ⟨fun hF ↦ ?_, fun hlt ↦ ⟨Nat.zero_lt_two, by omega, rfl, rfl,
    ofBiprodLine_step_ok k L₁ L₂, ofBiprodLine_strictAnti k L₁ L₂ (hslope.mpr hlt)⟩⟩
  have h01 : mumfordSlope k ((ofBiprodLine L₁ L₂).quot 1) <
      mumfordSlope k ((ofBiprodLine L₁ L₂).quot 0) :=
    hF.strictAnti_quot_slope (Fin.lt_def.mpr Nat.zero_lt_one)
  rw [ofBiprodLine_quot_one, ofBiprodLine_quot_zero] at h01
  exact hslope.mp h01

end ExplicitFiltrations
end StepFiltration
end FiniteLocallyFreeSheaf.FixedRank

namespace projectiveLine

open FiniteLocallyFreeSheaf.FixedRank
open TauCeti.AlgebraicGeometry (projectiveLine)
open TauCeti.AlgebraicGeometry.projectiveLine

/-- Length-`2` step filtration `0 → 𝒪(a) → 𝒪(a) ⊞ 𝒪(b) → 𝒪(b) → 0` on `projectiveLine k`. -/
@[expose] def twistingBiprodStepFiltration (k : Type u) [Field k] (a b : ℤ) :
    StepFiltration (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) 2 :=
  StepFiltration.ofBiprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)

/-- Definitional unfolding of `twistingBiprodStepFiltration`. -/
lemma twistingBiprodStepFiltration_def (k : Type u) [Field k] (a b : ℤ) :
    twistingBiprodStepFiltration k a b =
      StepFiltration.ofBiprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b) :=
  rfl

/-- Maximal slope of `twistingBiprodStepFiltration k a b` equals `(a : ℚ)`. -/
@[simp, grind =] theorem maxSlope_twistingBiprodStepFiltration (k : Type u) [Field k] (a b : ℤ) :
    (twistingBiprodStepFiltration k a b).maxSlope k = (a : ℚ) := by
  rw [twistingBiprodStepFiltration_def, StepFiltration.maxSlope_ofBiprodLine,
    eulerDegree_twistingInvertibleSheaf]

/-- Minimal slope of `twistingBiprodStepFiltration k a b` equals `(b : ℚ)`. -/
@[simp, grind =] theorem minSlope_twistingBiprodStepFiltration (k : Type u) [Field k] (a b : ℤ) :
    (twistingBiprodStepFiltration k a b).minSlope k = (b : ℚ) := by
  rw [twistingBiprodStepFiltration_def, StepFiltration.minSlope_ofBiprodLine,
    eulerDegree_twistingInvertibleSheaf]

/-- Ambient Mumford slope of `𝒪(a) ⊞ 𝒪(b)` on `projectiveLine k` is `((a : ℚ) + (b : ℚ)) / 2`. -/
@[simp, grind =] theorem mumfordSlope_twistingBiprod (k : Type u) [Field k] (a b : ℤ) :
    mumfordSlope k (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) =
      ((a : ℚ) + (b : ℚ)) / 2 := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := projectiveLine k)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := projectiveLine k) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := projectiveLine k) 1
  rw [mumfordSlope_def, vectorBundleDegree_biprodLine, eulerDegree_twistingInvertibleSheaf,
    eulerDegree_twistingInvertibleSheaf]
  push_cast
  rfl

/-- `twistingBiprodStepFiltration k a b` is Harder–Narasimhan on `projectiveLine k` if `b < a`. -/
theorem isHarderNarasimhan_twistingBiprodStepFiltration (k : Type u) [Field k] {a b : ℤ}
    (hba : b < a) : (twistingBiprodStepFiltration k a b).IsHarderNarasimhan k := by
  rw [twistingBiprodStepFiltration_def, StepFiltration.isHarderNarasimhan_ofBiprodLine]
  simpa using hba

/-- On `projectiveLine k` (`[Nontrivial]`), whenever `a ≤ b`, `twistingBiprodStepFiltration k a b`
is *not* a Harder–Narasimhan filtration. -/
theorem not_isHarderNarasimhan_twistingBiprodStepFiltration_of_le (k : Type u) [Field k]
    {a b : ℤ} (hab : a ≤ b) :
    Nontrivial (projectiveLine k) ∧
      ¬ (twistingBiprodStepFiltration k a b).IsHarderNarasimhan k := by
  have hnt : Nontrivial (projectiveLine k) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k
    have hle : topologicalKrullDim (projectiveLine k) ≤ 0 := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      refine iSup_le fun x ↦ ?_
      rw [Order.coheight_eq_zero.mpr fun y _ ↦ (hsub.elim y x).le]
      rfl
    rw [hdim] at hle
    exact absurd hle (by decide)
  refine ⟨hnt, ?_⟩
  rw [twistingBiprodStepFiltration_def, StepFiltration.isHarderNarasimhan_ofBiprodLine]
  simp only [eulerDegree_twistingInvertibleSheaf]
  omega

-- Non-vacuity and sharpness witnesses on `projectiveLine k` (private to PaperLib).
private theorem exists_isHarderNarasimhan_witnesses (k : Type u) [Field k] :
    Nontrivial (projectiveLine k) ∧
      (∃ (E : FixedRank (projectiveLine k) 2) (F : StepFiltration E 2),
        F.IsHarderNarasimhan k) ∧
      (∃ (E : FixedRank (projectiveLine k) 2) (F : StepFiltration E 2),
        ¬ F.IsHarderNarasimhan k) :=
  let h := not_isHarderNarasimhan_twistingBiprodStepFiltration_of_le k (a := 0) (b := 0) le_rfl
  ⟨h.1,
    ⟨_, twistingBiprodStepFiltration k 1 0,
      isHarderNarasimhan_twistingBiprodStepFiltration k Int.zero_lt_one⟩,
    ⟨_, twistingBiprodStepFiltration k 0 0, h.2⟩⟩

end projectiveLine

/-! ### Section 4: Harder–Narasimhan Breakpoint Uniqueness and Slope Majorization -/

section SlopeMajorization

private lemma sum_fin_trichotomy_hn {s : ℕ} (h : Fin s) (f : Fin s → ℚ) :
    (∑ i : Fin s, f i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1), f i) + f h +
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1), f i) := by
  set P := Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1)
  set S := Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1)
  have hdisj : Disjoint P S := by
    simp only [P, S, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro _ _ _; omega
  have huniv : (Finset.univ : Finset (Fin s)) = insert h (P ∪ S) := by
    ext i
    refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ i⟩
    simp only [P, S, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  calc (∑ i : Fin s, f i) = ∑ i ∈ insert h (P ∪ S), f i := congrArg (fun T ↦ ∑ i ∈ T, f i) huniv
    _ = f h + ((∑ i ∈ P, f i) + (∑ i ∈ S, f i)) := by
        rw [Finset.sum_insert (by simp [P, S]), Finset.sum_union hdisj]
    _ = (∑ i ∈ P, f i) + f h + (∑ i ∈ S, f i) := by ring

/-- **Unique Harder–Narasimhan breakpoint interval**: for `q i > 0` and `1 ≤ k ≤ hnPartialRank q s`,
there exists a unique `h : Fin s` with `hnPartialRank q h.1 < k ≤ hnPartialRank q (h.1 + 1)`. -/
theorem existsUnique_hnBreakpoint_interval {s : ℕ} {q : Fin s → ℕ} (hq : ∀ i : Fin s, 0 < q i)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ hnPartialRank q s) :
    ∃! h : Fin s, hnPartialRank q h.1 < k ∧ k ≤ hnPartialRank q (h.1 + 1) := by
  classical
  have hex : ∃ m : ℕ, m ≤ s ∧ k ≤ hnPartialRank q m := ⟨s, le_rfl, hk₂⟩
  let m := Nat.find hex
  have hm_spec : m ≤ s ∧ k ≤ hnPartialRank q m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hk0 : k ≤ 0 := by simpa [hm_eq] using hm_spec.2
    omega
  let h₀ : Fin s := ⟨m - 1, by omega⟩
  have hh₀_succ : h₀.1 + 1 = m := by dsimp [h₀]; omega
  have hh₀_lt : hnPartialRank q h₀.1 < k := by
    by_contra hge
    exact Nat.find_min hex (m := m - 1) (by omega) ⟨by omega, by dsimp [h₀] at hge; omega⟩
  refine ⟨h₀, ⟨hh₀_lt, by simpa [hh₀_succ] using hm_spec.2⟩, fun h hh ↦ ?_⟩
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := hnPartialRank_mono q (m₁ := h.1 + 1) (m₂ := h₀.1) hlt
    have := hq h
    have := hnPartialRank_succ q h
    have := hh.2
    omega
  · have hmono := hnPartialRank_mono q (m₁ := h₀.1 + 1) (m₂ := h.1) hgt
    rw [hh₀_succ] at hmono
    have := hm_spec.2
    have := hh.1
    omega

/-- **Exact rational discrepancy identity** for Harder–Narasimhan slope majorization: for `q i > 0`,
`d i : ℤ`, `μ_i = d_i / q_i`, and `∑ i, a i = k`, `(D_h + (k - ρ_h) μ_h) - ∑_i a_i μ_i` equals
`∑_{i < h} (q_i - a_i)(μ_i - μ_h) + ∑_{i > h} a_i(μ_h - μ_i)`. -/
theorem hnSlopeMajorization_discrepancy {s : ℕ} {q : Fin s → ℕ} (hq : ∀ i : Fin s, 0 < q i)
    (d : Fin s → ℤ) (h : Fin s) {a : Fin s → ℕ} {k : ℕ} (hsum : ∑ i : Fin s, a i = k) :
    let μ : Fin s → ℚ := fun i ↦ (d i : ℚ) / (q i : ℚ)
    ((hnPartialDeg d h.1 : ℚ) + ((k : ℚ) - (hnPartialRank q h.1 : ℚ)) * μ h) -
      (∑ i : Fin s, (a i : ℚ) * μ i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1),
        ((q i : ℚ) - (a i : ℚ)) * (μ i - μ h)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1),
        (a i : ℚ) * (μ h - μ i)) := by
  intro μ
  have hd_cast : (hnPartialDeg d h.1 : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1), (q i : ℚ) * μ i := by
    rw [hnPartialDeg_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [μ]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hq i).ne')]
  have hk_cast : (k : ℚ) = ∑ i : Fin s, (a i : ℚ) := by rw [← hsum, Nat.cast_sum]
  have hr_cast : (hnPartialRank q h.1 : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1), (q i : ℚ) := by
    rw [hnPartialRank_def, Nat.cast_sum]
  rw [hd_cast, hk_cast, hr_cast, sum_fin_trichotomy_hn h (fun i ↦ (a i : ℚ)),
    sum_fin_trichotomy_hn h (fun i ↦ (a i : ℚ) * μ i)]
  let P := Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1)
  let S := Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1)
  have hp : (∑ i ∈ P, ((q i : ℚ) - (a i : ℚ)) * (μ i - μ h)) =
      (∑ i ∈ P, (q i : ℚ) * μ i) - (∑ i ∈ P, (q i : ℚ)) * μ h +
        (∑ i ∈ P, (a i : ℚ)) * μ h - (∑ i ∈ P, (a i : ℚ) * μ i) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs : (∑ i ∈ S, (a i : ℚ) * (μ h - μ i)) =
      (∑ i ∈ S, (a i : ℚ)) * μ h - (∑ i ∈ S, (a i : ℚ) * μ i) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ((∑ i ∈ P, (q i : ℚ) * μ i) +
      (((∑ i ∈ P, (a i : ℚ)) + (a h : ℚ) + (∑ i ∈ S, (a i : ℚ))) - (∑ i ∈ P, (q i : ℚ))) * μ h) -
      ((∑ i ∈ P, (a i : ℚ) * μ i) + (a h : ℚ) * μ h + (∑ i ∈ S, (a i : ℚ) * μ i)) =
    (∑ i ∈ P, ((q i : ℚ) - (a i : ℚ)) * (μ i - μ h)) + (∑ i ∈ S, (a i : ℚ) * (μ h - μ i))
  rw [hp, hs]
  ring

private lemma hn_prefix_term_nonneg {s : ℕ} {q : Fin s → ℕ} {μ : Fin s → ℚ} (hμ : StrictAnti μ)
    (h : Fin s) {a : Fin s → ℕ} (ha : ∀ i : Fin s, a i ≤ q i) :
    ∀ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1),
      0 ≤ ((q i : ℚ) - (a i : ℚ)) * (μ i - μ h) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (ha i)))
    (sub_nonneg.mpr (hμ (Fin.lt_def.mpr hi)).le)

private lemma hn_suffix_term_nonneg {s : ℕ} {μ : Fin s → ℚ} (hμ : StrictAnti μ)
    (h : Fin s) (a : Fin s → ℕ) :
    ∀ i ∈ Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1), 0 ≤ (a i : ℚ) * (μ h - μ i) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mul_nonneg (Nat.cast_nonneg (a i)) (sub_nonneg.mpr (hμ (Fin.lt_def.mpr hi)).le)

/-- **Harder–Narasimhan slope majorization inequality**: for `q i > 0`, `μ_i = d_i / q_i` strictly
decreasing, `a_i ≤ q_i` summing to `k`, and `ρ_h ≤ k`, `∑ i, a_i μ_i ≤ D_h + (k - ρ_h) μ_h`. -/
theorem sum_mul_slope_le_hnPartialDeg_add {s : ℕ} {q : Fin s → ℕ} (hq : ∀ i : Fin s, 0 < q i)
    {d : Fin s → ℤ} (hμ : StrictAnti (fun i : Fin s ↦ (d i : ℚ) / (q i : ℚ)))
    (h : Fin s) {a : Fin s → ℕ} {k : ℕ} (ha : ∀ i : Fin s, a i ≤ q i)
    (hsum : ∑ i : Fin s, a i = k) (hlow : hnPartialRank q h.1 ≤ k) :
    (∑ i : Fin s, (a i : ℚ) * ((d i : ℚ) / (q i : ℚ))) ≤
      (hnPartialDeg d h.1 : ℚ) +
        ((k - hnPartialRank q h.1 : ℕ) : ℚ) * ((d h : ℚ) / (q h : ℚ)) := by
  rw [Nat.cast_sub hlow]
  have hid := hnSlopeMajorization_discrepancy hq d h hsum
  have hp0 := Finset.sum_nonneg (hn_prefix_term_nonneg hμ h ha)
  have hs0 := Finset.sum_nonneg (hn_suffix_term_nonneg hμ h a)
  dsimp at hid
  linarith

/-- **Sharp equality criterion in Harder–Narasimhan slope majorization**: under `q i > 0`,
`StrictAnti (fun i ↦ d_i / q_i)`, `a_i ≤ q_i`, `∑ i, a_i = k`, and `ρ_h ≤ k`, equality holds iff
`a_i = q_i` (`i < h`), `a_h = k - ρ_h`, and `a_i = 0` (`i > h`). -/
theorem sum_mul_slope_eq_hnPartialDeg_add_iff {s : ℕ} {q : Fin s → ℕ} (hq : ∀ i : Fin s, 0 < q i)
    {d : Fin s → ℤ} (hμ : StrictAnti (fun i : Fin s ↦ (d i : ℚ) / (q i : ℚ)))
    (h : Fin s) {a : Fin s → ℕ} {k : ℕ} (ha : ∀ i : Fin s, a i ≤ q i)
    (hsum : ∑ i : Fin s, a i = k) (hlow : hnPartialRank q h.1 ≤ k) :
    (∑ i : Fin s, (a i : ℚ) * ((d i : ℚ) / (q i : ℚ))) =
      (hnPartialDeg d h.1 : ℚ) +
        ((k - hnPartialRank q h.1 : ℕ) : ℚ) * ((d h : ℚ) / (q h : ℚ)) ↔
      (∀ i : Fin s, i < h → a i = q i) ∧
        a h = k - hnPartialRank q h.1 ∧ (∀ i : Fin s, h < i → a i = 0) := by
  rw [Nat.cast_sub hlow]
  let μ : Fin s → ℚ := fun i ↦ (d i : ℚ) / (q i : ℚ)
  have hid := hnSlopeMajorization_discrepancy hq d h hsum
  dsimp [μ] at hid
  have hpref_nn := hn_prefix_term_nonneg hμ h ha
  have hsuff_nn := hn_suffix_term_nonneg hμ h a
  refine ⟨fun heq ↦ ?_, fun ⟨hpre, _, hsuf⟩ ↦ ?_⟩
  · -- Step 1: Vanishing of nonnegative prefix and suffix discrepancy sums forces saturation.
    have hp0 := Finset.sum_nonneg hpref_nn
    have hs0 := Finset.sum_nonneg hsuff_nn
    have hp_all := (Finset.sum_eq_zero_iff_of_nonneg hpref_nn).mp (by linarith)
    have hs_all := (Finset.sum_eq_zero_iff_of_nonneg hsuff_nn).mp (by linarith)
    have hpre : ∀ i : Fin s, i < h → a i = q i := fun i hi ↦ by
      have hmul := hp_all i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.lt_def.mp hi⟩)
      have hsub0 : (q i : ℚ) - (a i : ℚ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hμ hi).ne')
      exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp hsub0).symm
    have hsuf : ∀ i : Fin s, h < i → a i = 0 := fun i hi ↦ by
      have hmul := hs_all i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.lt_def.mp hi⟩)
      exact_mod_cast (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hμ hi).ne')
    refine ⟨hpre, ?_, hsuf⟩
    have htri := sum_fin_trichotomy_hn h (fun i ↦ (a i : ℚ))
    have hp_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1), (a i : ℚ) =
        (hnPartialRank q h.1 : ℚ) := by
      rw [hnPartialRank_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact_mod_cast hpre i (Fin.lt_def.mpr hi)
    have hs_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1), (a i : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact_mod_cast hsuf i (Fin.lt_def.mpr hi)
    have hk_sum : (k : ℚ) = ∑ i : Fin s, (a i : ℚ) := by rw [← hsum, Nat.cast_sum]
    have hk_nat : hnPartialRank q h.1 + a h = k := by
      exact_mod_cast (by linarith : (hnPartialRank q h.1 : ℚ) + (a h : ℚ) = (k : ℚ))
    omega
  · -- Step 2: Saturated prefixes and zero suffixes annihilate every discrepancy summand.
    have hp_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < h.1),
        ((q i : ℚ) - (a i : ℚ)) * ((d i : ℚ) / (q i : ℚ) - (d h : ℚ) / (q h : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hpre i (Fin.lt_def.mpr hi), sub_self, zero_mul]
    have hs_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ h.1 < i.1),
        (a i : ℚ) * ((d h : ℚ) / (q h : ℚ) - (d i : ℚ) / (q i : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hsuf i (Fin.lt_def.mpr hi), Nat.cast_zero, zero_mul]
    linarith

private lemma hnPartialDeg_add_sub_mul_slope_succ {s : ℕ} {q : Fin s → ℕ}
    (hq : ∀ i : Fin s, 0 < q i) (d : Fin s → ℤ) (h : Fin s) :
    (hnPartialDeg d h.1 : ℚ) +
      ((hnPartialRank q (h.1 + 1) - hnPartialRank q h.1 : ℕ) : ℚ) * ((d h : ℚ) / (q h : ℚ)) =
      (hnPartialDeg d (h.1 + 1) : ℚ) := by
  rw [hnPartialRank_succ q h, Nat.add_sub_cancel_left,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hq h).ne'), hnPartialDeg_succ d h, Int.cast_add]

/-- **Breakpoint degree bound**: if `q i > 0`, `μ_i = d_i / q_i` is strictly decreasing,
`a_i ≤ q_i`, `∑ i, a_i = ρ_{h+1}`, `g_i ≤ a_i μ_i`, and `d_sub ≤ ∑ i, g_i`,
then `d_sub ≤ D_{h+1}`. -/
theorem deg_le_hnPartialDeg_succ_of_intersections {s : ℕ} {q : Fin s → ℕ}
    (hq : ∀ i : Fin s, 0 < q i) {d : Fin s → ℤ}
    (hμ : StrictAnti (fun i : Fin s ↦ (d i : ℚ) / (q i : ℚ))) (h : Fin s)
    {a : Fin s → ℕ} {g : Fin s → ℤ} {d_sub : ℤ} (ha : ∀ i : Fin s, a i ≤ q i)
    (hsum : ∑ i : Fin s, a i = hnPartialRank q (h.1 + 1))
    (hg : ∀ i : Fin s, (g i : ℚ) ≤ (a i : ℚ) * ((d i : ℚ) / (q i : ℚ)))
    (hd_sub : d_sub ≤ ∑ i : Fin s, g i) : d_sub ≤ hnPartialDeg d (h.1 + 1) := by
  have hlow : hnPartialRank q h.1 ≤ hnPartialRank q (h.1 + 1) := by
    rw [hnPartialRank_succ q h]
    omega
  exact_mod_cast
    calc (d_sub : ℚ) ≤ ∑ i : Fin s, (g i : ℚ) := by exact_mod_cast hd_sub
      _ ≤ ∑ i : Fin s, (a i : ℚ) * ((d i : ℚ) / (q i : ℚ)) := Finset.sum_le_sum fun i _ ↦ hg i
      _ ≤ _ := sum_mul_slope_le_hnPartialDeg_add hq hμ h ha hsum hlow
      _ = (hnPartialDeg d (h.1 + 1) : ℚ) := hnPartialDeg_add_sub_mul_slope_succ hq d h

/-- **Breakpoint equality consequence**: under `deg_le_hnPartialDeg_succ_of_intersections`
hypotheses, `d_sub = D_{h+1}` forces `a_i = q_i` (`i ≤ h`) and `a_i = 0` (`i > h`). -/
theorem intersections_eq_of_deg_eq_hnPartialDeg_succ {s : ℕ} {q : Fin s → ℕ}
    (hq : ∀ i : Fin s, 0 < q i) {d : Fin s → ℤ}
    (hμ : StrictAnti (fun i : Fin s ↦ (d i : ℚ) / (q i : ℚ))) (h : Fin s)
    {a : Fin s → ℕ} {g : Fin s → ℤ} {d_sub : ℤ} (ha : ∀ i : Fin s, a i ≤ q i)
    (hsum : ∑ i : Fin s, a i = hnPartialRank q (h.1 + 1))
    (hg : ∀ i : Fin s, (g i : ℚ) ≤ (a i : ℚ) * ((d i : ℚ) / (q i : ℚ)))
    (hd_sub : d_sub ≤ ∑ i : Fin s, g i) (heq : d_sub = hnPartialDeg d (h.1 + 1)) :
    (∀ i : Fin s, i ≤ h → a i = q i) ∧ (∀ i : Fin s, h < i → a i = 0) := by
  have hlow : hnPartialRank q h.1 ≤ hnPartialRank q (h.1 + 1) := by
    rw [hnPartialRank_succ q h]
    omega
  have hmaj := sum_mul_slope_le_hnPartialDeg_add hq hμ h ha hsum hlow
  have hrhs := hnPartialDeg_add_sub_mul_slope_succ hq d h
  have hsum_ge : (hnPartialDeg d (h.1 + 1) : ℚ) ≤
      ∑ i : Fin s, (a i : ℚ) * ((d i : ℚ) / (q i : ℚ)) := by
    have h1 : (hnPartialDeg d (h.1 + 1) : ℚ) ≤ ∑ i : Fin s, (g i : ℚ) := by
      rw [← heq]
      exact_mod_cast hd_sub
    exact h1.trans (Finset.sum_le_sum fun i _ ↦ hg i)
  obtain ⟨hpre, hmid, hsuf⟩ :=
    (sum_mul_slope_eq_hnPartialDeg_add_iff hq hμ h ha hsum hlow).mp (by linarith)
  refine ⟨fun i hi ↦ ?_, hsuf⟩
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact hpre i hlt
  · rw [hmid, hnPartialRank_succ q i, Nat.add_sub_cancel_left]

end SlopeMajorization

end
end PaperLib.AlgebraicGeometry
