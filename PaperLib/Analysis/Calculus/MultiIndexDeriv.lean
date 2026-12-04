module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Data.Finset.MultiIndex

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multi-Index Partial Derivatives on Euclidean Space

This module defines the iterated multi-index coordinate partial derivative operator
`MultiIndex.partialDerivAlpha` on `EuclideanSpace ℝ (Fin d)` using
`PaperLib.Analysis.PDE.partialDeriv`, together with its `ContDiffAt`/`ContDiffOn`/`ContDiff`
regularity calculus, algebraic linearity, neighborhood congruence, and coordinate-increment
commutativity laws.

## Main declarations

- `MultiIndex.partialDerivAlpha`, `MultiIndex.partialDerivAlpha_def`,
  `MultiIndex.partialDerivAlpha_zero`, `MultiIndex.partialDerivAlpha_single`,
  `MultiIndex.partialDerivAlpha_single_one`: multi-index partial differentiation
  $\partial^\alpha f := \partial_0^{\alpha_0} \cdots \partial_{d-1}^{\alpha_{d-1}} f$.
- `MultiIndex.ContDiffAt.partialDerivAlpha`, `MultiIndex.ContDiffOn.partialDerivAlpha`,
  `MultiIndex.ContDiff.partialDerivAlpha`: regularity reduction by $|\alpha|$.
- `MultiIndex.partialDerivAlpha_congr_nhds`, `MultiIndex.partialDerivAlpha_zero_fun`,
  `MultiIndex.partialDerivAlpha_neg`, `MultiIndex.partialDerivAlpha_const_smul`,
  `MultiIndex.partialDerivAlpha_add`, `MultiIndex.partialDerivAlpha_sub`: local congruence and
  linearity.
- `MultiIndex.partialDerivAlpha_add_single`, `MultiIndex.partialDeriv_partialDerivAlpha_comm`,
  `MultiIndex.partialDerivAlpha_add_single_inner`: Schwarz-type commutativity for incremented
  multi-indices.
-/

public section

namespace MultiIndex

open Finset PaperLib.Analysis.PDE
open scoped ContDiff

section MultiIndexPartialDeriv

private noncomputable def foldrPartialDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    EuclideanSpace ℝ (Fin d) → F :=
  l.foldr (fun i g ↦ (partialDeriv i)^[α i] g) f

private lemma foldrPartialDeriv_nil {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrPartialDeriv [] α f = f := rfl

private lemma foldrPartialDeriv_cons {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) (ls : List (Fin d)) (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrPartialDeriv (j :: ls) α f =
      (partialDeriv j)^[α j] (foldrPartialDeriv ls α f) := rfl

private lemma foldrPartialDeriv_congr_of_notMem {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : List (Fin d)} {α β : MultiIndex d} (h : ∀ i ∈ l, α i = β i)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrPartialDeriv l α f = foldrPartialDeriv l β f := by
  induction l with
  | nil => rfl
  | cons j ls ih =>
    rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons, h j (by simp),
      ih fun i hi ↦ h i (by simp [hi])]

private lemma contDiffAt_iterate_partialDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x)
    (hm : m + (k : ℕ) ≤ n) (i : Fin d) :
    ContDiffAt ℝ m ((partialDeriv i)^[k] f) x := by
  induction k generalizing m with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero] using hf.of_le hm
  | succ k ih =>
    rw [Function.iterate_succ']
    have hm1 : (m + 1) + (k : ℕ) ≤ n := by
      have hk1 : ((k + 1 : ℕ) : WithTop ℕ∞) = 1 + (k : ℕ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm]
      rwa [hk1, ← add_assoc] at hm
    exact ContDiffAt.partialDeriv (ih hm1) le_rfl i

private lemma contDiffAt_foldrPartialDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (α : MultiIndex d) {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ n f x) (hm : m + ((l.map α).sum : ℕ) ≤ n) :
    ContDiffAt ℝ m (foldrPartialDeriv l α f) x := by
  induction l generalizing m with
  | nil =>
    simpa [foldrPartialDeriv_nil] using hf.of_le hm
  | cons j ls ih =>
    rw [foldrPartialDeriv_cons]
    have hm' : (m + (α j : ℕ)) + ((ls.map α).sum : ℕ) ≤ n := by
      refine le_trans ?_ hm
      rw [add_assoc, List.map_cons, List.sum_cons, Nat.cast_add]
    exact contDiffAt_iterate_partialDeriv (α j) (ih hm') le_rfl j

private lemma iterate_partialDeriv_congr_nhds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[nhds x] g) :
    (PaperLib.Analysis.PDE.partialDeriv i)^[k] f =ᶠ[nhds x]
      (PaperLib.Analysis.PDE.partialDeriv i)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    filter_upwards [ih.eventually_nhds] with y hy
    exact PaperLib.Analysis.PDE.partialDeriv_congr_nhds i hy

private lemma iterate_partialDeriv_neg {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) :
    (PaperLib.Analysis.PDE.partialDeriv i)^[k] (fun y ↦ -f y) =
      fun y ↦ -(PaperLib.Analysis.PDE.partialDeriv i)^[k] f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    simp only [Function.iterate_succ', Function.comp_apply, ih]
    exact PaperLib.Analysis.PDE.partialDeriv_neg i _ y

private lemma iterate_partialDeriv_const_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (k : ℕ) f x) :
    (PaperLib.Analysis.PDE.partialDeriv i)^[k] (fun y ↦ c • f y) =ᶠ[nhds x]
      fun y ↦ c • (PaperLib.Analysis.PDE.partialDeriv i)^[k] f y := by
  induction k generalizing f x with
  | zero => exact Filter.EventuallyEq.of_eq rfl
  | succ k ih =>
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    have hprev : (PaperLib.Analysis.PDE.partialDeriv i)^[k] (fun y ↦ c • f y) =ᶠ[nhds x]
        fun y ↦ c • (PaperLib.Analysis.PDE.partialDeriv i)^[k] f y := by
      filter_upwards [hev] with y hy
      have hyk : ContDiffAt ℝ (k : ℕ) f y :=
        hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ k))
      exact (ih hyk).self_of_nhds
    have hstep :
        partialDeriv i ((partialDeriv i)^[k] (fun y ↦ c • f y)) =ᶠ[nhds x]
          partialDeriv i (fun y ↦ c • (partialDeriv i)^[k] f y) :=
      iterate_partialDeriv_congr_nhds i 1 hprev
    simp only [Function.iterate_succ', Function.comp_apply]
    refine hstep.trans ?_
    filter_upwards [hev] with y hy
    have hdiff : DifferentiableAt ℝ ((partialDeriv i)^[k] f) y :=
      (contDiffAt_iterate_partialDeriv k hy
        (by rw [Nat.cast_add, Nat.cast_one, add_comm]) i).differentiableAt (by norm_num)
    exact partialDeriv_const_smul i c hdiff

private lemma iterate_partialDeriv_add {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (k : ℕ) f x) (hg : ContDiffAt ℝ (k : ℕ) g x) :
    (partialDeriv i)^[k] (fun y ↦ f y + g y) =ᶠ[nhds x]
      fun y ↦ (partialDeriv i)^[k] f y +
        (partialDeriv i)^[k] g y := by
  induction k generalizing f g x with
  | zero => exact Filter.EventuallyEq.of_eq rfl
  | succ k ih =>
    have hevf : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    have hevg : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g y :=
      hg.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    have hprev : (partialDeriv i)^[k] (fun y ↦ f y + g y) =ᶠ[nhds x]
        fun y ↦ (partialDeriv i)^[k] f y +
          (partialDeriv i)^[k] g y := by
      filter_upwards [hevf, hevg] with y hyf hyg
      exact (ih
        (hyf.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ k)))
        (hyg.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ k)))).self_of_nhds
    have hstep :
        partialDeriv i
          ((partialDeriv i)^[k] (fun y ↦ f y + g y)) =ᶠ[nhds x]
            partialDeriv i (fun y ↦ (partialDeriv i)^[k] f y +
              (partialDeriv i)^[k] g y) :=
      iterate_partialDeriv_congr_nhds i 1 hprev
    simp only [Function.iterate_succ', Function.comp_apply]
    refine hstep.trans ?_
    filter_upwards [hevf, hevg] with y hyf hyg
    have hd1 : DifferentiableAt ℝ ((partialDeriv i)^[k] f) y :=
      (contDiffAt_iterate_partialDeriv k hyf
        (by rw [Nat.cast_add, Nat.cast_one, add_comm]) i).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ ((partialDeriv i)^[k] g) y :=
      (contDiffAt_iterate_partialDeriv k hyg
        (by rw [Nat.cast_add, Nat.cast_one, add_comm]) i).differentiableAt (by norm_num)
    exact partialDeriv_add i hd1 hd2

private lemma partialDeriv_comm_iterate {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : Fin d) (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f x) :
    partialDeriv i ((partialDeriv j)^[k] f) x =
      (partialDeriv j)^[k] (partialDeriv i f) x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    have hcomm_inner : partialDeriv i ((partialDeriv j)^[k] f) =ᶠ[nhds x]
        (partialDeriv j)^[k] (partialDeriv i f) := by
      filter_upwards [hev] with y hy
      exact ih (hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ (k + 1))))
    rw [Function.iterate_succ', Function.comp_apply]
    have h2 : ContDiffAt ℝ 2 ((PaperLib.Analysis.PDE.partialDeriv j)^[k] f) x := by
      refine contDiffAt_iterate_partialDeriv k hf ?_ j
      have hle : ((2 + k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      simpa [Nat.cast_add] using hle
    rw [PaperLib.Analysis.PDE.partialDeriv_comm h2 i j,
      PaperLib.Analysis.PDE.partialDeriv_congr_nhds j hcomm_inner]
    rfl

private lemma partialDeriv_foldrPartialDeriv_comm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (α : MultiIndex d) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (((l.map α).sum + 1 : ℕ) : WithTop ℕ∞) f x) :
    PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv l α f) x =
      foldrPartialDeriv l α (PaperLib.Analysis.PDE.partialDeriv i f) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j ls ih =>
    have hev : ∀ᶠ y in nhds x,
        ContDiffAt ℝ (((List.map α (j :: ls)).sum + 1 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons]
    have hg : ContDiffAt ℝ ((α j + 1 : ℕ) : WithTop ℕ∞) (foldrPartialDeriv ls α f) x := by
      refine contDiffAt_foldrPartialDeriv ls α hf ?_
      have hle : (((α j + 1) + (ls.map α).sum : ℕ) : WithTop ℕ∞) ≤
          ((List.map α (j :: ls)).sum + 1 : ℕ) :=
        Nat.cast_le.mpr (by simp [List.map_cons, List.sum_cons]; omega)
      simpa [Nat.cast_add] using hle
    rw [partialDeriv_comm_iterate i j (α j) hg]
    have hcongr : PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv ls α f) =ᶠ[nhds x]
        foldrPartialDeriv ls α (PaperLib.Analysis.PDE.partialDeriv i f) := by
      filter_upwards [hev] with y hy
      exact ih (hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
        (by simp [List.map_cons, List.sum_cons])))
    exact (iterate_partialDeriv_congr_nhds j (α j) hcongr).self_of_nhds

private lemma foldrPartialDeriv_add_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (hl : l.Nodup) (α : MultiIndex d) {i : Fin d} (hi : i ∈ l)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (((l.map α).sum + 1 : ℕ) : WithTop ℕ∞) f x) :
    foldrPartialDeriv l (α + Pi.single i 1) f x =
      PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv l α f) x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j ls ih =>
    rw [List.nodup_cons] at hl
    rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons]
    by_cases hji : j = i
    · subst hji
      have hcongr : foldrPartialDeriv ls (α + Pi.single j 1) f = foldrPartialDeriv ls α f := by
        refine foldrPartialDeriv_congr_of_notMem (fun r hr ↦ ?_) f
        have hne : r ≠ j := fun h ↦ hl.1 (h ▸ hr)
        simp [hne]
      rw [hcongr, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hils : i ∈ ls := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      have hj_eq : (α + (Pi.single i 1 : MultiIndex d)) j = α j := by
        rw [Pi.add_apply, Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), add_zero]
      rw [hj_eq]
      have hev : ∀ᶠ y in nhds x,
          ContDiffAt ℝ (((List.map α (j :: ls)).sum + 1 : ℕ) : WithTop ℕ∞) f y :=
        hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
      have hcongr : foldrPartialDeriv ls (α + Pi.single i 1) f =ᶠ[nhds x]
          PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv ls α f) := by
        filter_upwards [hev] with y hy
        exact ih hl.2 hils (hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
          (by simp [List.map_cons, List.sum_cons])))
      rw [(iterate_partialDeriv_congr_nhds j (α j) hcongr).self_of_nhds]
      have hg : ContDiffAt ℝ ((α j + 1 : ℕ) : WithTop ℕ∞) (foldrPartialDeriv ls α f) x := by
        refine contDiffAt_foldrPartialDeriv ls α hf ?_
        have hle : (((α j + 1) + (ls.map α).sum : ℕ) : WithTop ℕ∞) ≤
            ((List.map α (j :: ls)).sum + 1 : ℕ) :=
          Nat.cast_le.mpr (by simp [List.map_cons, List.sum_cons]; omega)
        simpa [Nat.cast_add] using hle
      exact (partialDeriv_comm_iterate i j (α j) hg).symm

/-- Iterated multi-index coordinate partial derivative operator $\partial^\alpha f :=
\partial_0^{\alpha_0} \cdots \partial_{d-1}^{\alpha_{d-1}} f$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDerivAlpha {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    EuclideanSpace ℝ (Fin d) → F :=
  (List.finRange d).foldr (fun i g ↦ (PaperLib.Analysis.PDE.partialDeriv i)^[α i] g) f

/-- Defining iterated `foldr` formula for `MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_def {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    partialDerivAlpha α f =
      (List.finRange d).foldr (fun i g ↦ (PaperLib.Analysis.PDE.partialDeriv i)^[α i] g) f := by
  rfl

/-- Evaluating `MultiIndex.partialDerivAlpha` at the zero multi-index returns `f x`. -/
@[simp, grind =]
theorem partialDerivAlpha_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivAlpha 0 f x = f x := by
  have aux : ∀ l : List (Fin d), foldrPartialDeriv l (0 : MultiIndex d) f = f := by
    intro l
    induction l with
    | nil => rfl
    | cons j ls ih => simp [foldrPartialDeriv_cons, ih]
  exact congrFun (aux (List.finRange d)) x

/-- Evaluating `MultiIndex.partialDerivAlpha` at `Pi.single i k` equals iterating
`PaperLib.Analysis.PDE.partialDeriv i` $k$ times. -/
theorem partialDerivAlpha_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivAlpha (Pi.single i k) f x = (PaperLib.Analysis.PDE.partialDeriv i)^[k] f x := by
  have aux : ∀ l : List (Fin d), l.Nodup →
      foldrPartialDeriv l (Pi.single i k) f =
        if i ∈ l then (PaperLib.Analysis.PDE.partialDeriv i)^[k] f else f := by
    intro l hl
    induction l with
    | nil => simp [foldrPartialDeriv_nil]
    | cons j ls ih =>
      rw [List.nodup_cons] at hl
      rw [foldrPartialDeriv_cons, ih hl.2]
      by_cases hj : j = i
      · subst hj
        simp [hl.1]
      · have hij : i ≠ j := Ne.symm hj
        simp [hij, hj]
  have hfin := aux (List.finRange d) (List.nodup_finRange d)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  exact congrFun hfin x

/-- Evaluating `MultiIndex.partialDerivAlpha` at `Pi.single i 1` equals
`PaperLib.Analysis.PDE.partialDeriv i f x`. -/
@[simp, grind =]
theorem partialDerivAlpha_single_one {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivAlpha (Pi.single i 1) f x = PaperLib.Analysis.PDE.partialDeriv i f x := by
  simpa using partialDerivAlpha_single i 1 f x

private lemma sum_map_finRange {d : ℕ} (α : MultiIndex d) :
    ((List.finRange d).map α).sum = α.degree := by
  rw [degree_def, ← Fin.sum_ofFn]
  simp [List.ofFn_eq_map]

/-- Multi-index partial differentiation reduces `ContDiffAt` regularity by $|\alpha|$. -/
theorem ContDiffAt.partialDerivAlpha {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x)
    (α : MultiIndex d) (hm : m + (α.degree : ℕ) ≤ n) :
    ContDiffAt ℝ m (partialDerivAlpha α f) x := by
  change ContDiffAt ℝ m (foldrPartialDeriv (List.finRange d) α f) x
  exact contDiffAt_foldrPartialDeriv (List.finRange d) α hf (by simpa [sum_map_finRange] using hm)

/-- Multi-index partial differentiation reduces `ContDiffOn` regularity by $|\alpha|$ on an
open set. -/
theorem ContDiffOn.partialDerivAlpha {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (α : MultiIndex d) (hm : m + (α.degree : ℕ) ≤ n) :
    ContDiffOn ℝ m (partialDerivAlpha α f) s :=
  fun _ hx ↦ (ContDiffAt.partialDerivAlpha (hf.contDiffAt (hs.mem_nhds hx)) α hm).contDiffWithinAt

/-- Multi-index partial differentiation reduces global `ContDiff` regularity by $|\alpha|$. -/
theorem ContDiff.partialDerivAlpha {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ n f) (α : MultiIndex d) (hm : m + (α.degree : ℕ) ≤ n) :
    ContDiff ℝ m (partialDerivAlpha α f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ ContDiffAt.partialDerivAlpha hf.contDiffAt α hm

/-- Neighborhood congruence for `MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_congr_nhds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[nhds x] g) :
    partialDerivAlpha α f x = partialDerivAlpha α g x := by
  have aux : ∀ l : List (Fin d),
      foldrPartialDeriv l α f =ᶠ[nhds x] foldrPartialDeriv l α g := by
    intro l
    induction l with
    | nil => exact h
    | cons j ls ih =>
      rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons]
      exact iterate_partialDeriv_congr_nhds j (α j) ih
  exact (aux (List.finRange d)).self_of_nhds

/-- Zero function is annihilated by `MultiIndex.partialDerivAlpha`. -/
@[simp, grind =]
theorem partialDerivAlpha_zero_fun {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivAlpha α (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  have aux : ∀ l : List (Fin d),
      foldrPartialDeriv l α (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons j ls ih =>
      rw [foldrPartialDeriv_cons, ih]
      have h0 : ∀ k : ℕ,
          (PaperLib.Analysis.PDE.partialDeriv j)^[k] (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ', Function.comp_apply, ihk]
          ext y
          exact PaperLib.Analysis.PDE.partialDeriv_zero j y
      exact h0 (α j)
  exact congrFun (aux (List.finRange d)) x

/-- Negation commutes unconditionally with `MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_neg {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivAlpha α (fun y ↦ -f y) x = -partialDerivAlpha α f x := by
  have aux : ∀ l : List (Fin d),
      foldrPartialDeriv l α (fun y ↦ -f y) = fun y ↦ -foldrPartialDeriv l α f y := by
    intro l
    induction l with
    | nil => rfl
    | cons j ls ih =>
      rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons, ih]
      exact iterate_partialDeriv_neg j (α j) _
  exact congrFun (aux (List.finRange d)) x

/-- Scalar multiplication commutes with `MultiIndex.partialDerivAlpha` for $C^{|\alpha|}$ maps. -/
theorem partialDerivAlpha_const_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (α.degree : ℕ) f x) :
    partialDerivAlpha α (fun y ↦ c • f y) x = c • partialDerivAlpha α f x := by
  have aux : ∀ l : List (Fin d), ∀ {y : EuclideanSpace ℝ (Fin d)},
      ContDiffAt ℝ ((l.map α).sum : ℕ) f y →
      foldrPartialDeriv l α (fun z ↦ c • f z) =ᶠ[nhds y]
        fun z ↦ c • foldrPartialDeriv l α f z := by
    intro l y hy
    induction l generalizing y with
    | nil => exact Filter.EventuallyEq.of_eq rfl
    | cons j ls ih =>
      have hev : ∀ᶠ z in nhds y, ContDiffAt ℝ ((List.map α (j :: ls)).sum : ℕ) f z :=
        hy.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
      have hls : foldrPartialDeriv ls α (fun z ↦ c • f z) =ᶠ[nhds y]
          fun z ↦ c • foldrPartialDeriv ls α f z := by
        filter_upwards [hev] with z hz
        exact (ih (hz.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
          (by simp [List.map_cons, List.sum_cons])))).self_of_nhds
      rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons]
      refine (iterate_partialDeriv_congr_nhds j (α j) hls).trans ?_
      refine iterate_partialDeriv_const_smul j (α j) c ?_
      exact contDiffAt_foldrPartialDeriv ls α hy
        ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by simp [List.map_cons, List.sum_cons]))
  have hfin := aux (List.finRange d) (by simpa [sum_map_finRange] using hf)
  exact hfin.self_of_nhds

/-- Addition commutes with `MultiIndex.partialDerivAlpha` for $C^{|\alpha|}$ maps. -/
theorem partialDerivAlpha_add {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (α.degree : ℕ) f x) (hg : ContDiffAt ℝ (α.degree : ℕ) g x) :
    partialDerivAlpha α (fun y ↦ f y + g y) x =
      partialDerivAlpha α f x + partialDerivAlpha α g x := by
  have aux : ∀ l : List (Fin d), ∀ {y : EuclideanSpace ℝ (Fin d)},
      ContDiffAt ℝ ((l.map α).sum : ℕ) f y → ContDiffAt ℝ ((l.map α).sum : ℕ) g y →
      foldrPartialDeriv l α (fun z ↦ f z + g z) =ᶠ[nhds y]
        fun z ↦ foldrPartialDeriv l α f z + foldrPartialDeriv l α g z := by
    intro l y hyf hyg
    induction l generalizing y with
    | nil => exact Filter.EventuallyEq.of_eq rfl
    | cons j ls ih =>
      have hevf : ∀ᶠ z in nhds y, ContDiffAt ℝ ((List.map α (j :: ls)).sum : ℕ) f z :=
        hyf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
      have hevg : ∀ᶠ z in nhds y, ContDiffAt ℝ ((List.map α (j :: ls)).sum : ℕ) g z :=
        hyg.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
      have hls : foldrPartialDeriv ls α (fun z ↦ f z + g z) =ᶠ[nhds y]
          fun z ↦ foldrPartialDeriv ls α f z + foldrPartialDeriv ls α g z := by
        filter_upwards [hevf, hevg] with z hzf hzg
        exact (ih
          (hzf.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
            (by simp [List.map_cons, List.sum_cons])))
          (hzg.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
            (by simp [List.map_cons, List.sum_cons])))).self_of_nhds
      rw [foldrPartialDeriv_cons, foldrPartialDeriv_cons]
      refine (iterate_partialDeriv_congr_nhds j (α j) hls).trans ?_
      refine iterate_partialDeriv_add j (α j) ?_ ?_
      · exact contDiffAt_foldrPartialDeriv ls α hyf
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by simp [List.map_cons, List.sum_cons]))
      · exact contDiffAt_foldrPartialDeriv ls α hyg
          ((Nat.cast_le (α := WithTop ℕ∞)).mpr (by simp [List.map_cons, List.sum_cons]))
  have hfin := aux (List.finRange d) (by simpa [sum_map_finRange] using hf)
    (by simpa [sum_map_finRange] using hg)
  exact hfin.self_of_nhds

/-- Subtraction commutes with `MultiIndex.partialDerivAlpha` for $C^{|\alpha|}$ maps. -/
theorem partialDerivAlpha_sub {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (α.degree : ℕ) f x) (hg : ContDiffAt ℝ (α.degree : ℕ) g x) :
    partialDerivAlpha α (fun y ↦ f y - g y) x =
      partialDerivAlpha α f x - partialDerivAlpha α g x := by
  simp_rw [sub_eq_add_neg]
  rw [partialDerivAlpha_add α hf hg.neg, partialDerivAlpha_neg]

/-- Pulling an incremented coordinate partial derivative out on the left of
`MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_add_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (i : Fin d)
    (hf : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) f x) :
    partialDerivAlpha (α + Pi.single i 1) f x =
      PaperLib.Analysis.PDE.partialDeriv i (partialDerivAlpha α f) x := by
  change foldrPartialDeriv (List.finRange d) (α + Pi.single i 1) f x =
    PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv (List.finRange d) α f) x
  exact foldrPartialDeriv_add_single (List.finRange d) (List.nodup_finRange d) α
    (List.mem_finRange i) (by simpa [sum_map_finRange] using hf)

/-- Commutativity of `PaperLib.Analysis.PDE.partialDeriv i` and `MultiIndex.partialDerivAlpha α`. -/
theorem partialDeriv_partialDerivAlpha_comm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (i : Fin d)
    (hf : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) f x) :
    PaperLib.Analysis.PDE.partialDeriv i (partialDerivAlpha α f) x =
      partialDerivAlpha α (PaperLib.Analysis.PDE.partialDeriv i f) x := by
  change PaperLib.Analysis.PDE.partialDeriv i (foldrPartialDeriv (List.finRange d) α f) x =
    foldrPartialDeriv (List.finRange d) α (PaperLib.Analysis.PDE.partialDeriv i f) x
  exact partialDeriv_foldrPartialDeriv_comm (List.finRange d) α i
    (by simpa [sum_map_finRange] using hf)

/-- Pushing an incremented coordinate partial derivative inside `MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_add_single_inner {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (i : Fin d)
    (hf : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) f x) :
    partialDerivAlpha (α + Pi.single i 1) f x =
      partialDerivAlpha α (PaperLib.Analysis.PDE.partialDeriv i f) x :=
  (partialDerivAlpha_add_single α i hf).trans (partialDeriv_partialDerivAlpha_comm α i hf)

end MultiIndexPartialDeriv

end MultiIndex
