module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ABCD Ray Transfer Matrix Factorization Theory

This file develops the algebraic factorization theory of paraxial ray transfer (`ABCD`) matrices
in `SL(2, K)` over a field `K`, focusing on decompositions into alternating free-space propagation
matrices and thin-lens matrices.

## Main definitions

* `PaperLib.ABCDRayTransfer.spaceMatrix`: free-space propagation matrix `!![1, d; 0, 1]`.
* `PaperLib.ABCDRayTransfer.thinLensMatrix`: thin-lens matrix `!![1, 0; -f⁻¹, 1]`.
* `PaperLib.ABCDRayTransfer.lensMakerPower`: thin-lens optical power `(n - 1) * (R₁⁻¹ - R₂⁻¹)`.
* `PaperLib.ABCDRayTransfer.LensTrain`: a sequence of alternating free spaces and thin lenses,
  together with `LensTrain.eval`, `LensTrain.totalLength`, `LensTrain.lensCount`,
  `LensTrain.comp`, `LensTrain.IsSeparated`, `LensTrain.IsStrictlyPositive`, and
  `LensTrain.HasUniformFocalLength`.
* `PaperLib.ABCDRayTransfer.quadSwitch`: the symmetric `f-f` Fourier switch `S_f T_f S_f`.
* `PaperLib.ABCDRayTransfer.varQuarterTurn`: variable-length two-lens quarter-turn block over `ℝ`.
* `PaperLib.ABCDRayTransfer.multMatrix`, `PaperLib.ABCDRayTransfer.switchMatrix`,
  `PaperLib.ABCDRayTransfer.wireMatrix`: standard unit-focal-length three-lens optical gadgets.

## Main results

* `PaperLib.ABCDRayTransfer.principalPlanes_eq_thinLens`: principal-plane reduction of any
  `M ∈ SL(2, K)` with `M 1 0 ≠ 0` to a single thin lens.
* `PaperLib.ABCDRayTransfer.exists_oneLens_iff`: exact characterization of one-lens realizable
  ray transfer matrices over a strictly ordered field.
* `PaperLib.ABCDRayTransfer.exists_twoLens_separated_iff`: exact characterization of separated
  two-lens realizable ray transfer matrices over a strictly ordered field.
* `PaperLib.ABCDRayTransfer.exists_threeLens`: three-lens universality over any strictly ordered
  field, with strictly positive spacings.
* `PaperLib.ABCDRayTransfer.not_realizable_neg_focal`: impossibility of realizing positive-power
  optics using only diverging (`f < 0`) lenses.
* `PaperLib.ABCDRayTransfer.exists_uniformFocal_train`: universality using at most 18 identical
  thin lenses of any given positive focal length `f > 0`.
* `PaperLib.ABCDRayTransfer.exists_uniformFocal_exactLength`: exact-length synthesis over `ℝ`
  using at most 26 identical thin lenses for all sufficiently large total lengths.

## References

* H. Kogelnik, *On the Propagation of Gaussian Beams of Light Through Lenslike Media Including
  those with a Loss or Gain Variation*, Appl. Opt. **4** (1965), 1562–1569.
* J. Peatross and M. Ware, *Physics of Light and Optics*, 2015 edition, Brigham Young University,
  ISBN 978-1-312-92927-2.
-/

public section

namespace PaperLib.ABCDRayTransfer

open Matrix

section Elementary

variable {K : Type*} [Field K]

/-- Free-space propagation ray transfer matrix `!![1, d; 0, 1]` of distance `d`. -/
def spaceMatrix (d : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, d; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Thin-lens ray transfer matrix `!![1, 0; -f⁻¹, 1]` of focal length `f`. -/
def thinLensMatrix (f : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 0; -f⁻¹, 1], by simp [Matrix.det_fin_two]⟩

@[simp]
theorem spaceMatrix_apply_00 (d : K) : (spaceMatrix d).1 0 0 = 1 := by rfl

@[simp]
theorem spaceMatrix_apply_01 (d : K) : (spaceMatrix d).1 0 1 = d := by rfl

@[simp]
theorem spaceMatrix_apply_10 (d : K) : (spaceMatrix d).1 1 0 = 0 := by rfl

@[simp]
theorem spaceMatrix_apply_11 (d : K) : (spaceMatrix d).1 1 1 = 1 := by rfl

@[simp]
theorem thinLensMatrix_apply_00 (f : K) : (thinLensMatrix f).1 0 0 = 1 := by rfl

@[simp]
theorem thinLensMatrix_apply_01 (f : K) : (thinLensMatrix f).1 0 1 = 0 := by rfl

@[simp]
theorem thinLensMatrix_apply_10 (f : K) : (thinLensMatrix f).1 1 0 = -f⁻¹ := by rfl

@[simp]
theorem thinLensMatrix_apply_11 (f : K) : (thinLensMatrix f).1 1 1 = 1 := by rfl

private theorem sl2_ext {M N : Matrix.SpecialLinearGroup (Fin 2) K}
    (h00 : M.1 0 0 = N.1 0 0) (h01 : M.1 0 1 = N.1 0 1)
    (h10 : M.1 1 0 = N.1 1 0) (h11 : M.1 1 1 = N.1 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem sl2_det_eq_one (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  have h := M.2
  rwa [Matrix.det_fin_two] at h

@[simp]
theorem spaceMatrix_zero : spaceMatrix (0 : K) = 1 := by
  apply sl2_ext <;> simp

theorem spaceMatrix_add (a b : K) : spaceMatrix a * spaceMatrix b = spaceMatrix (a + b) := by
  apply sl2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp]
theorem spaceMatrix_inv (d : K) : (spaceMatrix d)⁻¹ = spaceMatrix (-d) := by
  apply inv_eq_of_mul_eq_one_right
  rw [spaceMatrix_add, add_neg_cancel, spaceMatrix_zero]

@[simp]
theorem thinLensMatrix_inv (f : K) : (thinLensMatrix f)⁻¹ = thinLensMatrix (-f) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem thinLensMatrix_mul (f₁ f₂ : K) :
    thinLensMatrix f₁ * thinLensMatrix f₂ = thinLensMatrix (f₁⁻¹ + f₂⁻¹)⁻¹ := by
  apply sl2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Thin-lens optical power given by the lensmaker's equation `(n - 1) * (R₁⁻¹ - R₂⁻¹)`. -/
@[expose]
def lensMakerPower (n R₁ R₂ : K) : K :=
  (n - 1) * (R₁⁻¹ - R₂⁻¹)

/-- Over a field of characteristic not `2`, any nonzero focal length `f` and refractive index
`n ≠ 1` can be realized by nonzero surface radii `R₁, R₂` in the lensmaker's equation. -/
theorem exists_radii_lensMakerPower [NeZero (2 : K)] {n f : K} (hn : n ≠ 1) (hf : f ≠ 0) :
    ∃ R₁ R₂ : K, R₁ ≠ 0 ∧ R₂ ≠ 0 ∧ lensMakerPower n R₁ R₂ = f⁻¹ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hn' : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  refine ⟨(n - 1) * f / 2, (n - 1) * f, div_ne_zero (mul_ne_zero hn' hf) h2,
    mul_ne_zero hn' hf, ?_⟩
  unfold lensMakerPower
  field_simp
  ring

/-- Principal-plane reduction: any ray transfer matrix `M ∈ SL(2, K)` with `M 1 0 ≠ 0` reduces,
after shifting by free spaces `(1 - A) / C` and `(1 - D) / C`, to a single thin lens of focal
length `-C⁻¹`. -/
theorem principalPlanes_eq_thinLens (M : Matrix.SpecialLinearGroup (Fin 2) K)
    (hC : M.1 1 0 ≠ 0) :
    spaceMatrix ((1 - M.1 0 0) / M.1 1 0) * M * spaceMatrix ((1 - M.1 1 1) / M.1 1 0) =
      thinLensMatrix (-(M.1 1 0)⁻¹) := by
  have hdet := sl2_det_eq_one M
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11, neg_inv, inv_inv, neg_neg]
  · field_simp; ring
  · field_simp; linear_combination -hdet
  · ring
  · field_simp; ring

end Elementary

section LensTrain

/-- A paraxial optical system consisting of an initial free-space propagation `initialSpace`
followed by a finite sequence `stages` of `(focalLength, trailingSpace)` pairs. -/
@[ext]
structure LensTrain (K : Type*) where
  /-- Initial free-space propagation distance before the first thin lens. -/
  initialSpace : K
  /-- Ordered list of `(f, d)` stages: a thin lens of focal length `f` followed by space `d`. -/
  stages : List (K × K)

private def addLastSpace {K : Type*} [Add K] (d : K) : List (K × K) → List (K × K)
  | [] => []
  | [(f, s)] => [(f, d + s)]
  | p :: ps => p :: addLastSpace d ps

private theorem addLastSpace_length {K : Type*} [Add K] (d : K) (l : List (K × K)) :
    (addLastSpace d l).length = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: q :: qs =>
    simp only [addLastSpace, List.length_cons]
    exact congrArg Nat.succ (addLastSpace_length d (q :: qs))

private theorem addLastSpace_sum_snd {K : Type*} [AddCommMonoid K] (d : K)
    {l : List (K × K)} (hl : l ≠ []) :
    ((addLastSpace d l).map Prod.snd).sum = d + (l.map Prod.snd).sum := by
  match l with
  | [] => exact (hl rfl).elim
  | [(f, s)] => simp [addLastSpace]
  | p :: q :: qs =>
    simp only [addLastSpace, List.map_cons, List.sum_cons]
    rw [addLastSpace_sum_snd d (List.cons_ne_nil q qs)]
    ac_rfl

private theorem addLastSpace_fst_mem {K : Type*} [Add K] (d : K) {l : List (K × K)}
    {p : K × K} (hp : p ∈ addLastSpace d l) : ∃ s, (p.1, s) ∈ l := by
  match l with
  | [] => simp [addLastSpace] at hp
  | [(f, s)] =>
    simp only [addLastSpace, List.mem_singleton] at hp
    subst hp
    exact ⟨s, by simp⟩
  | q :: r :: rs =>
    simp only [addLastSpace, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨q.2, by simp⟩
    · obtain ⟨s, hs⟩ := addLastSpace_fst_mem d hp'
      exact ⟨s, List.mem_cons_of_mem q hs⟩

private theorem addLastSpace_snd_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : K} (hd : 0 < d) {l : List (K × K)}
    (hl : ∀ p ∈ l, 0 < p.2) {p : K × K} (hp : p ∈ addLastSpace d l) : 0 < p.2 := by
  match l with
  | [] => simp [addLastSpace] at hp
  | [(f, s)] =>
    simp only [addLastSpace, List.mem_singleton] at hp
    subst hp
    exact add_pos hd (hl (f, s) (by simp))
  | q :: r :: rs =>
    simp only [addLastSpace, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hl q (by simp)
    · exact addLastSpace_snd_pos hd (fun x hx => hl x (List.mem_cons_of_mem q hx)) hp'

/-- Evaluates a `LensTrain` to its composite ray transfer matrix in `SL(2, K)`. -/
def LensTrain.eval {K : Type*} [Field K] (L : LensTrain K) :
    Matrix.SpecialLinearGroup (Fin 2) K :=
  L.stages.foldl (fun acc p => spaceMatrix p.2 * thinLensMatrix p.1 * acc)
    (spaceMatrix L.initialSpace)

/-- Total geometric length of a `LensTrain`. -/
def LensTrain.totalLength {K : Type*} [AddCommMonoid K] (L : LensTrain K) : K :=
  L.initialSpace + (L.stages.map Prod.snd).sum

/-- Number of thin lenses in a `LensTrain`. -/
def LensTrain.lensCount {K : Type*} (L : LensTrain K) : ℕ :=
  L.stages.length

/-- Composes `L₁` followed by `L₂` (corresponding to matrix multiplication `L₂.eval * L₁.eval`),
merging `L₁`'s trailing free space with `L₂.initialSpace`. -/
def LensTrain.comp {K : Type*} [Add K] (L₂ L₁ : LensTrain K) : LensTrain K :=
  match L₁.stages with
  | [] => ⟨L₂.initialSpace + L₁.initialSpace, L₂.stages⟩
  | _ :: _ => ⟨L₁.initialSpace, addLastSpace L₂.initialSpace L₁.stages ++ L₂.stages⟩

private theorem foldl_step_mul_right {K : Type*} [Field K] (l : List (K × K))
    (A B : Matrix.SpecialLinearGroup (Fin 2) K) :
    l.foldl (fun acc p => spaceMatrix p.2 * thinLensMatrix p.1 * acc) (A * B) =
      l.foldl (fun acc p => spaceMatrix p.2 * thinLensMatrix p.1 * acc) A * B := by
  induction l generalizing A with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, ← mul_assoc]
    exact ih (spaceMatrix p.2 * thinLensMatrix p.1 * A)

private theorem foldl_addLastSpace {K : Type*} [Field K] (d : K)
    {l : List (K × K)} (hl : l ≠ []) (init : Matrix.SpecialLinearGroup (Fin 2) K) :
    (addLastSpace d l).foldl (fun acc p => spaceMatrix p.2 * thinLensMatrix p.1 * acc) init =
      spaceMatrix d *
        l.foldl (fun acc p => spaceMatrix p.2 * thinLensMatrix p.1 * acc) init := by
  match l with
  | [] => exact (hl rfl).elim
  | [(f, s)] =>
    simp only [addLastSpace, List.foldl_cons, List.foldl_nil]
    rw [← spaceMatrix_add]
    simp only [mul_assoc]
  | p :: q :: qs =>
    simp only [addLastSpace, List.foldl_cons]
    exact foldl_addLastSpace d (List.cons_ne_nil q qs)
      (spaceMatrix p.2 * thinLensMatrix p.1 * init)

@[simp]
theorem LensTrain.eval_nil {K : Type*} [Field K] (d : K) :
    (⟨d, []⟩ : LensTrain K).eval = spaceMatrix d := by rfl

@[simp]
theorem LensTrain.eval_cons {K : Type*} [Field K] (d f d' : K) (rest : List (K × K)) :
    (⟨d, (f, d') :: rest⟩ : LensTrain K).eval =
      (⟨d', rest⟩ : LensTrain K).eval * thinLensMatrix f * spaceMatrix d := by
  unfold LensTrain.eval
  simp only [List.foldl_cons]
  rw [mul_assoc, foldl_step_mul_right, ← mul_assoc]

@[simp]
theorem LensTrain.totalLength_mk {K : Type*} [AddCommMonoid K] (d : K) (s : List (K × K)) :
    (⟨d, s⟩ : LensTrain K).totalLength = d + (s.map Prod.snd).sum := by rfl

@[simp]
theorem LensTrain.lensCount_mk {K : Type*} (d : K) (s : List (K × K)) :
    (⟨d, s⟩ : LensTrain K).lensCount = s.length := by rfl

theorem LensTrain.eval_comp {K : Type*} [Field K] (L₂ L₁ : LensTrain K) :
    (L₂.comp L₁).eval = L₂.eval * L₁.eval := by
  rcases L₁ with ⟨d₁, s₁⟩
  cases s₁ with
  | nil =>
    unfold LensTrain.comp LensTrain.eval
    simp only [List.foldl_nil, ← spaceMatrix_add]
    exact foldl_step_mul_right L₂.stages (spaceMatrix L₂.initialSpace) (spaceMatrix d₁)
  | cons p ps =>
    unfold LensTrain.comp LensTrain.eval
    simp only [List.foldl_append]
    rw [foldl_addLastSpace L₂.initialSpace (List.cons_ne_nil p ps)]
    exact foldl_step_mul_right L₂.stages (spaceMatrix L₂.initialSpace) _

theorem LensTrain.totalLength_comp {K : Type*} [AddCommMonoid K] (L₂ L₁ : LensTrain K) :
    (L₂.comp L₁).totalLength = L₂.totalLength + L₁.totalLength := by
  rcases L₁ with ⟨d₁, s₁⟩
  cases s₁ with
  | nil => simp [LensTrain.comp, LensTrain.totalLength]; ac_rfl
  | cons p ps =>
    simp only [LensTrain.comp, LensTrain.totalLength, List.map_append, List.sum_append]
    rw [addLastSpace_sum_snd L₂.initialSpace (List.cons_ne_nil p ps)]
    ac_rfl

theorem LensTrain.lensCount_comp {K : Type*} [Add K] (L₂ L₁ : LensTrain K) :
    (L₂.comp L₁).lensCount = L₂.lensCount + L₁.lensCount := by
  rcases L₁ with ⟨d₁, s₁⟩
  cases s₁ with
  | nil => simp [LensTrain.comp, LensTrain.lensCount]
  | cons p ps =>
    simp only [LensTrain.comp, LensTrain.lensCount, List.length_append]
    rw [addLastSpace_length, Nat.add_comm]

/-- A `LensTrain` is separated if its initial and trailing free spaces are nonnegative,
every focal length is nonzero, and every internal spacing between consecutive lenses is
strictly positive. -/
def LensTrain.IsSeparated {K : Type*} [Field K] [LinearOrder K]
    (L : LensTrain K) : Prop :=
  0 ≤ L.initialSpace ∧ (∀ p ∈ L.stages, p.1 ≠ 0) ∧
    (∀ p ∈ L.stages.dropLast, 0 < p.2) ∧ (∀ p ∈ L.stages, 0 ≤ p.2)

/-- A `LensTrain` is strictly positive if its initial free space is strictly positive and
every stage has a nonzero focal length and strictly positive trailing space. -/
def LensTrain.IsStrictlyPositive {K : Type*} [Field K] [LinearOrder K]
    (L : LensTrain K) : Prop :=
  0 < L.initialSpace ∧ ∀ p ∈ L.stages, p.1 ≠ 0 ∧ 0 < p.2

/-- A `LensTrain` has uniform focal length `f` if every thin lens in the train has focal
length `f`. -/
def LensTrain.HasUniformFocalLength {K : Type*} (f : K) (L : LensTrain K) : Prop :=
  ∀ p ∈ L.stages, p.1 = f

theorem LensTrain.isSeparated_mk {K : Type*} [Field K] [LinearOrder K]
    {d : K} {s : List (K × K)} (hd : 0 ≤ d) (hf : ∀ p ∈ s, p.1 ≠ 0)
    (hint : ∀ p ∈ s.dropLast, 0 < p.2) (hs : ∀ p ∈ s, 0 ≤ p.2) :
    (⟨d, s⟩ : LensTrain K).IsSeparated := by
  exact ⟨hd, hf, hint, hs⟩

theorem LensTrain.IsSeparated.initialSpace_nonneg {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsSeparated) : 0 ≤ L.initialSpace := by
  exact h.1

theorem LensTrain.IsSeparated.focal_ne_zero {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsSeparated) {p : K × K}
    (hp : p ∈ L.stages) : p.1 ≠ 0 := by
  exact h.2.1 p hp

theorem LensTrain.IsSeparated.internalSpace_pos {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsSeparated) {p : K × K}
    (hp : p ∈ L.stages.dropLast) : 0 < p.2 := by
  exact h.2.2.1 p hp

theorem LensTrain.IsSeparated.space_nonneg {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsSeparated) {p : K × K}
    (hp : p ∈ L.stages) : 0 ≤ p.2 := by
  exact h.2.2.2 p hp

theorem LensTrain.isStrictlyPositive_mk {K : Type*} [Field K] [LinearOrder K]
    {d : K} {s : List (K × K)} (hd : 0 < d)
    (hs : ∀ p ∈ s, p.1 ≠ 0 ∧ 0 < p.2) :
    (⟨d, s⟩ : LensTrain K).IsStrictlyPositive := by
  exact ⟨hd, hs⟩

theorem LensTrain.IsStrictlyPositive.initialSpace_pos {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsStrictlyPositive) : 0 < L.initialSpace := by
  exact h.1

theorem LensTrain.IsStrictlyPositive.focal_ne_zero {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsStrictlyPositive) {p : K × K}
    (hp : p ∈ L.stages) : p.1 ≠ 0 := by
  exact (h.2 p hp).1

theorem LensTrain.IsStrictlyPositive.space_pos {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsStrictlyPositive) {p : K × K}
    (hp : p ∈ L.stages) : 0 < p.2 := by
  exact (h.2 p hp).2

theorem LensTrain.IsStrictlyPositive.isSeparated {K : Type*} [Field K] [LinearOrder K]
    {L : LensTrain K} (h : L.IsStrictlyPositive) :
    L.IsSeparated := by
  exact ⟨h.1.le, fun p hp => (h.2 p hp).1,
    fun p hp => (h.2 p (List.dropLast_subset L.stages hp)).2, fun p hp => (h.2 p hp).2.le⟩

theorem LensTrain.IsStrictlyPositive.comp {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L₂ L₁ : LensTrain K}
    (h₂ : L₂.IsStrictlyPositive) (h₁ : L₁.IsStrictlyPositive) :
    (L₂.comp L₁).IsStrictlyPositive := by
  rcases L₁ with ⟨d₁, s₁⟩
  cases s₁ with
  | nil => exact ⟨add_pos h₂.1 h₁.1, h₂.2⟩
  | cons p ps =>
    refine ⟨h₁.1, fun q hq => ?_⟩
    simp only [LensTrain.comp, List.mem_append] at hq
    rcases hq with hq | hq
    · refine ⟨?_, addLastSpace_snd_pos h₂.1 (fun x hx => (h₁.2 x hx).2) hq⟩
      obtain ⟨s, hs⟩ := addLastSpace_fst_mem L₂.initialSpace hq
      exact (h₁.2 (q.1, s) hs).1
    · exact h₂.2 q hq

theorem LensTrain.hasUniformFocalLength_mk {K : Type*} {f d : K} {s : List (K × K)}
    (hs : ∀ p ∈ s, p.1 = f) : (⟨d, s⟩ : LensTrain K).HasUniformFocalLength f := by
  exact hs

theorem LensTrain.HasUniformFocalLength.apply {K : Type*} {f : K} {L : LensTrain K}
    (h : L.HasUniformFocalLength f) {p : K × K} (hp : p ∈ L.stages) : p.1 = f := by
  exact h p hp

theorem LensTrain.HasUniformFocalLength.comp {K : Type*} [Add K] {f : K}
    {L₂ L₁ : LensTrain K}
    (h₂ : L₂.HasUniformFocalLength f) (h₁ : L₁.HasUniformFocalLength f) :
    (L₂.comp L₁).HasUniformFocalLength f := by
  rcases L₁ with ⟨d₁, s₁⟩
  cases s₁ with
  | nil => exact h₂
  | cons p ps =>
    intro q hq
    simp only [LensTrain.comp, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨s, hs⟩ := addLastSpace_fst_mem L₂.initialSpace hq
      exact h₁ (q.1, s) hs
    · exact h₂ q hq

end LensTrain

section OrderedFactorizations

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- Characterization of matrices in `SL(2, K)` with `M 1 0 = 0` that are nonnegative
free-space propagations. -/
theorem zeroLens_of_entry_one_zero_eq_zero (M : Matrix.SpecialLinearGroup (Fin 2) K)
    (hC : M.1 1 0 = 0) :
    (∃ d : K, 0 ≤ d ∧ M = spaceMatrix d) ↔
      M.1 0 0 = 1 ∧ M.1 1 1 = 1 ∧ 0 ≤ M.1 0 1 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨spaceMatrix_apply_00 d, spaceMatrix_apply_11 d, hd⟩
  · rintro ⟨hA, hD, hB⟩
    exact ⟨M.1 0 1, hB, sl2_ext hA rfl hC hD⟩

private theorem oneLens_of_principalPlanes (M : Matrix.SpecialLinearGroup (Fin 2) K)
    (hC : M.1 1 0 ≠ 0) :
    M = spaceMatrix ((M.1 0 0 - 1) / M.1 1 0) * thinLensMatrix (-(M.1 1 0)⁻¹) *
      spaceMatrix ((M.1 1 1 - 1) / M.1 1 0) := by
  have hpp := principalPlanes_eq_thinLens M hC
  have h1 : -((1 - M.1 0 0) / M.1 1 0) = (M.1 0 0 - 1) / M.1 1 0 := by ring
  have h2 : -((1 - M.1 1 1) / M.1 1 0) = (M.1 1 1 - 1) / M.1 1 0 := by ring
  calc M = spaceMatrix (-((1 - M.1 0 0) / M.1 1 0)) *
        (spaceMatrix ((1 - M.1 0 0) / M.1 1 0) * M * spaceMatrix ((1 - M.1 1 1) / M.1 1 0)) *
        spaceMatrix (-((1 - M.1 1 1) / M.1 1 0)) := by
          rw [← mul_assoc, ← mul_assoc, spaceMatrix_add, neg_add_cancel, spaceMatrix_zero,
            one_mul, mul_assoc, spaceMatrix_add, add_neg_cancel, spaceMatrix_zero, mul_one]
    _ = spaceMatrix ((M.1 0 0 - 1) / M.1 1 0) * thinLensMatrix (-(M.1 1 0)⁻¹) *
        spaceMatrix ((M.1 1 1 - 1) / M.1 1 0) := by rw [hpp, h1, h2]

/-- Exact characterization of ray transfer matrices realizable by a single thin lens with
nonnegative flanking free spaces. -/
theorem exists_oneLens_iff (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    (∃ (d₁ d₂ f : K), 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ f ≠ 0 ∧
      M = spaceMatrix d₂ * thinLensMatrix f * spaceMatrix d₁) ↔
      (0 < M.1 1 0 ∧ 1 ≤ M.1 0 0 ∧ 1 ≤ M.1 1 1) ∨
        (M.1 1 0 < 0 ∧ M.1 0 0 ≤ 1 ∧ M.1 1 1 ≤ 1) := by
  constructor
  · rintro ⟨d₁, d₂, f, hd₁, hd₂, hf, rfl⟩
    have h00 : (spaceMatrix d₂ * thinLensMatrix f * spaceMatrix d₁).1 0 0 = 1 - d₂ * f⁻¹ := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h10 : (spaceMatrix d₂ * thinLensMatrix f * spaceMatrix d₁).1 1 0 = -f⁻¹ := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (spaceMatrix d₂ * thinLensMatrix f * spaceMatrix d₁).1 1 1 = 1 - d₁ * f⁻¹ := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [h00, h10, h11]
    rcases lt_or_gt_of_ne hf with hfneg | hfpos
    · left
      have hinv : 0 < -f⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hfneg)
      have h1 : 0 ≤ -(d₂ * f⁻¹) := by rw [← mul_neg]; exact mul_nonneg hd₂ hinv.le
      have h2 : 0 ≤ -(d₁ * f⁻¹) := by rw [← mul_neg]; exact mul_nonneg hd₁ hinv.le
      exact ⟨hinv, by linarith, by linarith⟩
    · right
      have hinv : 0 < f⁻¹ := inv_pos.mpr hfpos
      have h1 : 0 ≤ d₂ * f⁻¹ := mul_nonneg hd₂ hinv.le
      have h2 : 0 ≤ d₁ * f⁻¹ := mul_nonneg hd₁ hinv.le
      exact ⟨neg_lt_zero.mpr hinv, by linarith, by linarith⟩
  · rintro (⟨hC, hA, hD⟩ | ⟨hC, hA, hD⟩)
    · exact ⟨(M.1 1 1 - 1) / M.1 1 0, (M.1 0 0 - 1) / M.1 1 0, -(M.1 1 0)⁻¹,
        div_nonneg (sub_nonneg.mpr hD) hC.le, div_nonneg (sub_nonneg.mpr hA) hC.le,
        neg_ne_zero.mpr (inv_ne_zero hC.ne'), oneLens_of_principalPlanes M hC.ne'⟩
    · exact ⟨(M.1 1 1 - 1) / M.1 1 0, (M.1 0 0 - 1) / M.1 1 0, -(M.1 1 0)⁻¹,
        div_nonneg_of_nonpos (sub_nonpos.mpr hD) hC.le,
        div_nonneg_of_nonpos (sub_nonpos.mpr hA) hC.le,
        neg_ne_zero.mpr (inv_ne_zero hC.ne), oneLens_of_principalPlanes M hC.ne⟩

private theorem twoLens_conj_iff (M : Matrix.SpecialLinearGroup (Fin 2) K) (d₁ d₃ : K) :
    (∃ (d₂ f₁ f₂ : K), 0 < d₂ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
        thinLensMatrix f₁ * spaceMatrix d₁) ↔
      0 < M.1 0 1 - M.1 0 0 * d₁ - M.1 1 1 * d₃ + M.1 1 0 * d₁ * d₃ ∧
        M.1 0 0 - M.1 1 0 * d₃ ≠ 1 ∧ M.1 1 1 - M.1 1 0 * d₁ ≠ 1 := by
  set N := spaceMatrix (-d₃) * M * spaceMatrix (-d₁) with hN_def
  have hN00 : N.1 0 0 = M.1 0 0 - M.1 1 0 * d₃ := by
    simp [hN_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hN01 : N.1 0 1 = M.1 0 1 - M.1 0 0 * d₁ - M.1 1 1 * d₃ + M.1 1 0 * d₁ * d₃ := by
    simp [hN_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hN11 : N.1 1 1 = M.1 1 1 - M.1 1 0 * d₁ := by
    simp [hN_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hM_iff : ∀ d₂ f₁ f₂ : K,
      M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
        thinLensMatrix f₁ * spaceMatrix d₁ ↔
      N = thinLensMatrix f₂ * spaceMatrix d₂ * thinLensMatrix f₁ := by
    intro d₂ f₁ f₂
    constructor
    · intro h
      rw [hN_def, h]
      simp only [← mul_assoc]
      rw [spaceMatrix_add, neg_add_cancel, spaceMatrix_zero, one_mul]
      simp only [mul_assoc]
      rw [spaceMatrix_add, add_neg_cancel, spaceMatrix_zero, mul_one]
    · intro h
      calc M = spaceMatrix d₃ * N * spaceMatrix d₁ := by
            rw [hN_def]
            simp only [← mul_assoc]
            rw [spaceMatrix_add, add_neg_cancel, spaceMatrix_zero, one_mul]
            simp only [mul_assoc]
            rw [spaceMatrix_add, neg_add_cancel, spaceMatrix_zero, mul_one]
        _ = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
            thinLensMatrix f₁ * spaceMatrix d₁ := by rw [h]; simp only [mul_assoc]
  constructor
  · rintro ⟨d₂, f₁, f₂, hd₂, hf₁, hf₂, hM⟩
    have hN := (hM_iff d₂ f₁ f₂).mp hM
    have h00 : N.1 0 0 = 1 - d₂ * f₁⁻¹ := by
      rw [hN]; simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h01 : N.1 0 1 = d₂ := by
      rw [hN]; simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : N.1 1 1 = 1 - d₂ * f₂⁻¹ := by
      rw [hN]; simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [← hN01, ← hN00, ← hN11, h01, h00, h11]
    refine ⟨hd₂, ?_, ?_⟩
    · intro heq; exact mul_ne_zero hd₂.ne' (inv_ne_zero hf₁) (by linarith)
    · intro heq; exact mul_ne_zero hd₂.ne' (inv_ne_zero hf₂) (by linarith)
  · rintro ⟨hQ, hA, hD⟩
    rw [← hN01] at hQ
    rw [← hN00] at hA
    rw [← hN11] at hD
    set f₁ := N.1 0 1 / (1 - N.1 0 0)
    set f₂ := N.1 0 1 / (1 - N.1 1 1)
    have h1A : 1 - N.1 0 0 ≠ 0 := sub_ne_zero.mpr hA.symm
    have h1D : 1 - N.1 1 1 ≠ 0 := sub_ne_zero.mpr hD.symm
    have hd₂ne : N.1 0 1 ≠ 0 := hQ.ne'
    refine ⟨N.1 0 1, f₁, f₂, hQ, div_ne_zero hd₂ne h1A, div_ne_zero hd₂ne h1D,
      (hM_iff (N.1 0 1) f₁ f₂).mpr ?_⟩
    have hdetN := sl2_det_eq_one N
    apply sl2_ext <;>
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
        thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
        thinLensMatrix_apply_11]
    · simp only [f₁]; field_simp; ring
    · ring
    · simp only [f₁, f₂]; field_simp; linear_combination -hdetN
    · simp only [f₂]; field_simp; ring

private theorem exists_twoLens_strict_of_pos_C (M : Matrix.SpecialLinearGroup (Fin 2) K)
    (hC : 0 < M.1 1 0) :
    ∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
        thinLensMatrix f₁ * spaceMatrix d₁ := by
  set A := M.1 0 0
  set B := M.1 0 1
  set C := M.1 1 0
  set D := M.1 1 1
  set d₁ : K := (|D| + |D - 1| + 1) / C
  have hd₁ : 0 < d₁ := div_pos (by positivity) hC
  have hCd₁ : C * d₁ = |D| + |D - 1| + 1 := mul_div_cancel₀ _ hC.ne'
  have hs : 0 < C * d₁ - D := by
    have h1 : D ≤ |D| := le_abs_self D
    have h2 : 0 ≤ |D - 1| := abs_nonneg _
    linarith
  have hDne : D - C * d₁ ≠ 1 := by
    have h1 : D - 1 ≤ |D - 1| := le_abs_self _
    have h2 : 0 ≤ |D| := abs_nonneg _
    linarith [h1, h2, hCd₁]
  set s := C * d₁ - D
  set d₃ : K := max ((|A * d₁ - B| + 1) / s) ((|A - 1| + 1) / C)
  have hd₃_1 : (|A * d₁ - B| + 1) / s ≤ d₃ := le_max_left _ _
  have hd₃_2 : (|A - 1| + 1) / C ≤ d₃ := le_max_right _ _
  have hd₃ : 0 < d₃ := lt_of_lt_of_le (div_pos (by positivity) hs) hd₃_1
  have hQ : 0 < B - A * d₁ - D * d₃ + C * d₁ * d₃ := by
    have hmul : |A * d₁ - B| + 1 ≤ s * d₃ := by
      have := mul_le_mul_of_nonneg_left hd₃_1 hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    have habs : A * d₁ - B ≤ |A * d₁ - B| := le_abs_self _
    have heq : B - A * d₁ - D * d₃ + C * d₁ * d₃ = s * d₃ - (A * d₁ - B) := by
      simp only [s]; ring
    linarith [heq, hmul, habs]
  have hAne : A - C * d₃ ≠ 1 := by
    have hmul : |A - 1| + 1 ≤ C * d₃ := by
      have := mul_le_mul_of_nonneg_left hd₃_2 hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    have habs : A - 1 ≤ |A - 1| := le_abs_self _
    linarith
  obtain ⟨d₂, f₁, f₂, hd₂, hf₁, hf₂, hM⟩ := (twoLens_conj_iff M d₁ d₃).mpr ⟨hQ, hAne, hDne⟩
  exact ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩

/-- Exact characterization of ray transfer matrices realizable by two separated thin lenses
(`0 ≤ d₁`, `0 < d₂`, `0 ≤ d₃`). -/
theorem exists_twoLens_separated_iff (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    (∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
        thinLensMatrix f₁ * spaceMatrix d₁) ↔
      (M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 0 0 < 0) ∨
      (M.1 1 0 = 0 ∧ M.1 0 1 ≠ 0 ∧ M.1 0 0 ≠ 1 ∧ (M.1 0 0 < 0 ∨ 0 < M.1 0 1)) ∨
      (M.1 0 1 = 0 ∧ M.1 1 0 ≠ 0 ∧ (M.1 0 0 < 0 ∨ 0 < M.1 1 0)) ∨
      (M.1 0 1 ≠ 0 ∧ M.1 1 0 ≠ 0 ∧
        (M.1 0 0 < 0 ∨ 0 < M.1 0 1 ∨ 0 < M.1 1 0 ∨ M.1 1 1 < 0)) := by
  have hdet := sl2_det_eq_one M
  set A := M.1 0 0
  set B := M.1 0 1
  set C := M.1 1 0
  set D := M.1 1 1
  have mk : ∀ d₁ d₃ : K, 0 ≤ d₁ → 0 ≤ d₃ →
      0 < B - A * d₁ - D * d₃ + C * d₁ * d₃ → A - C * d₃ ≠ 1 → D - C * d₁ ≠ 1 →
      ∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
        M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
          thinLensMatrix f₁ * spaceMatrix d₁ := by
    intro d₁ d₃ hd₁ hd₃ hQ hAne hDne
    obtain ⟨d₂, f₁, f₂, hd₂, hf₁, hf₂, hM⟩ := (twoLens_conj_iff M d₁ d₃).mpr ⟨hQ, hAne, hDne⟩
    exact ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩
  constructor
  · rintro ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩
    obtain ⟨hQ, hAne, hDne⟩ := (twoLens_conj_iff M d₁ d₃).mp ⟨d₂, f₁, f₂, hd₂, hf₁, hf₂, hM⟩
    change 0 < B - A * d₁ - D * d₃ + C * d₁ * d₃ at hQ
    change A - C * d₃ ≠ 1 at hAne
    change D - C * d₁ ≠ 1 at hDne
    have hDpos_of : A * D = 1 → 0 ≤ A → 0 < D := fun hAD hApos => by
      have hAgt : 0 < A := lt_of_le_of_ne hApos (left_ne_zero_of_mul_eq_one hAD).symm
      rw [eq_inv_of_mul_eq_one_right hAD]
      exact inv_pos.mpr hAgt
    by_cases hC : C = 0
    · have hAD : A * D = 1 := by rw [hC, mul_zero, sub_zero] at hdet; exact hdet
      have hAne1 : A ≠ 1 := by simpa [hC] using hAne
      by_cases hB : B = 0
      · left; refine ⟨hB, hC, ?_⟩
        by_contra hApos; push Not at hApos
        have h1 : 0 ≤ A * d₁ := mul_nonneg hApos hd₁
        have h2 : 0 ≤ D * d₃ := mul_nonneg (hDpos_of hAD hApos).le hd₃
        rw [hB, hC] at hQ; linarith
      · right; left; refine ⟨hC, hB, hAne1, ?_⟩
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hApos, hBneg⟩
        have h1 : 0 ≤ A * d₁ := mul_nonneg hApos hd₁
        have h2 : 0 ≤ D * d₃ := mul_nonneg (hDpos_of hAD hApos).le hd₃
        rw [hC] at hQ; linarith
    · by_cases hB : B = 0
      · right; right; left; refine ⟨hB, hC, ?_⟩
        have hAD : A * D = 1 := by rw [hB, zero_mul, sub_zero] at hdet; exact hdet
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hApos, hCneg⟩
        have h1 : 0 ≤ A * d₁ := mul_nonneg hApos hd₁
        have h2 : 0 ≤ D * d₃ := mul_nonneg (hDpos_of hAD hApos).le hd₃
        have h3 : C * d₁ * d₃ ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hCneg (mul_nonneg hd₁ hd₃); linarith
        rw [hB] at hQ; linarith
      · right; right; right; refine ⟨hB, hC, ?_⟩
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hApos, hBneg, hCneg, hDpos⟩
        have h1 : 0 ≤ A * d₁ := mul_nonneg hApos hd₁
        have h2 : 0 ≤ D * d₃ := mul_nonneg hDpos hd₃
        have h3 : C * d₁ * d₃ ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hCneg (mul_nonneg hd₁ hd₃); linarith
        linarith
  · rintro (⟨hB, hC, hA⟩ | ⟨hC, hB, hAne1, hA | hBpos⟩ |
      ⟨hB, hC, hA | hCpos⟩ | ⟨hB, hC, hA | hBpos | hCpos | hD⟩)
    · have hAD : A * D = 1 := by rw [hC, mul_zero, sub_zero] at hdet; exact hdet
      have hDneg : D < 0 := by rw [eq_inv_of_mul_eq_one_right hAD]; exact inv_lt_zero.mpr hA
      exact mk 1 0 zero_le_one le_rfl (by rw [hB, hC]; linarith)
        (by rw [hC]; linarith) (by rw [hC]; linarith)
    · have hAD : A * D = 1 := by rw [hC, mul_zero, sub_zero] at hdet; exact hdet
      have hDneg : D < 0 := by rw [eq_inv_of_mul_eq_one_right hAD]; exact inv_lt_zero.mpr hA
      set d₁ : K := (|B| + 1) / (-A)
      have hd₁ : 0 < d₁ := div_pos (by positivity) (neg_pos.mpr hA)
      have hAd₁ : -A * d₁ = |B| + 1 := mul_div_cancel₀ _ (neg_pos.mpr hA).ne'
      have habs : -B ≤ |B| := neg_le_abs B
      exact mk d₁ 0 hd₁.le le_rfl (by rw [hC]; linarith)
        (by rw [hC]; linarith) (by rw [hC]; linarith)
    · have hAD : A * D = 1 := by rw [hC, mul_zero, sub_zero] at hdet; exact hdet
      have hDne1 : D ≠ 1 := fun hD1 => hAne1 (by simpa [hD1] using hAD)
      exact mk 0 0 le_rfl le_rfl (by linarith) (by simpa [hC]) (by simpa [hC])
    · have h12 : D - C * 1 ≠ 1 ∨ D - C * 2 ≠ 1 := by
        by_contra hboth; push Not at hboth; exact hC (by linarith)
      rcases h12 with hDne | hDne
      · exact mk 1 0 zero_le_one le_rfl (by rw [hB]; linarith) (by linarith) hDne
      · exact mk 2 0 (by norm_num) le_rfl (by rw [hB]; linarith) (by linarith) hDne
    · obtain ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩ :=
        exists_twoLens_strict_of_pos_C M hCpos
      exact ⟨d₁, d₂, d₃, f₁, f₂, hd₁.le, hd₂, hd₃.le, hf₁, hf₂, hM⟩
    · set x : K := (|B| + 1) / (-A)
      have hx : 0 < x := div_pos (by positivity) (neg_pos.mpr hA)
      have hAx : -A * x = |B| + 1 := mul_div_cancel₀ _ (neg_pos.mpr hA).ne'
      have habs : -B ≤ |B| := neg_le_abs B
      have h12 : D - C * x ≠ 1 ∨ D - C * (x + 1) ≠ 1 := by
        by_contra hboth; push Not at hboth; exact hC (by linarith)
      rcases h12 with hDne | hDne
      · exact mk x 0 hx.le le_rfl (by linarith) (by linarith) hDne
      · exact mk (x + 1) 0 (by linarith) le_rfl (by linarith) (by linarith) hDne
    · set denom : K := |A| + |D| + |C| + 1
      have hdenom : 0 < denom := by positivity
      set ε : K := min 1 (B / (2 * denom))
      have hεpos : 0 < ε := lt_min zero_lt_one (div_pos hBpos (by positivity))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ B / (2 * denom) := min_le_right _ _
      set d₁ : K := if D = 1 then ε else 0
      set d₃ : K := if A = 1 then ε else 0
      have hd₁_0 : 0 ≤ d₁ := by dsimp [d₁]; split_ifs <;> linarith
      have hd₁_ε : d₁ ≤ ε := by dsimp [d₁]; split_ifs <;> linarith
      have hd₃_0 : 0 ≤ d₃ := by dsimp [d₃]; split_ifs <;> linarith
      have hd₃_ε : d₃ ≤ ε := by dsimp [d₃]; split_ifs <;> linarith
      have hAne : A - C * d₃ ≠ 1 := by
        dsimp [d₃]; split_ifs with hA1
        · rw [hA1]; intro heq; exact mul_ne_zero hC hεpos.ne' (by linarith)
        · simpa using hA1
      have hDne : D - C * d₁ ≠ 1 := by
        dsimp [d₁]; split_ifs with hD1
        · rw [hD1]; intro heq; exact mul_ne_zero hC hεpos.ne' (by linarith)
        · simpa using hD1
      have hQ : 0 < B - A * d₁ - D * d₃ + C * d₁ * d₃ := by
        have h1 : A * d₁ ≤ |A| * ε :=
          (mul_le_mul_of_nonneg_right (le_abs_self A) hd₁_0).trans
            (mul_le_mul_of_nonneg_left hd₁_ε (abs_nonneg A))
        have h2 : D * d₃ ≤ |D| * ε :=
          (mul_le_mul_of_nonneg_right (le_abs_self D) hd₃_0).trans
            (mul_le_mul_of_nonneg_left hd₃_ε (abs_nonneg D))
        have h3 : -(C * d₁ * d₃) ≤ |C| * ε := by
          have hd13 : d₁ * d₃ ≤ ε := by
            calc d₁ * d₃ ≤ ε * 1 := mul_le_mul hd₁_ε (hd₃_ε.trans hε1) hd₃_0 hεpos.le
              _ = ε := mul_one ε
          calc -(C * d₁ * d₃) = (-C) * (d₁ * d₃) := by ring
            _ ≤ |C| * (d₁ * d₃) :=
              mul_le_mul_of_nonneg_right (neg_le_abs C) (mul_nonneg hd₁_0 hd₃_0)
            _ ≤ |C| * ε := mul_le_mul_of_nonneg_left hd13 (abs_nonneg C)
        have h4 : denom * ε ≤ B / 2 := by
          calc denom * ε ≤ denom * (B / (2 * denom)) :=
                mul_le_mul_of_nonneg_left hε2 hdenom.le
            _ = B / 2 := by field_simp
        have h5 : (|A| + |D| + |C|) * ε ≤ denom * ε :=
          mul_le_mul_of_nonneg_right (by simp only [denom]; linarith) hεpos.le
        linarith [h5]
      exact mk d₁ d₃ hd₁_0 hd₃_0 hQ hAne hDne
    · obtain ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩ :=
        exists_twoLens_strict_of_pos_C M hCpos
      exact ⟨d₁, d₂, d₃, f₁, f₂, hd₁.le, hd₂, hd₃.le, hf₁, hf₂, hM⟩
    · set y : K := (|B| + 1) / (-D)
      have hy : 0 < y := div_pos (by positivity) (neg_pos.mpr hD)
      have hDy : -D * y = |B| + 1 := mul_div_cancel₀ _ (neg_pos.mpr hD).ne'
      have habs : -B ≤ |B| := neg_le_abs B
      have h12 : A - C * y ≠ 1 ∨ A - C * (y + 1) ≠ 1 := by
        by_contra hboth; push Not at hboth; exact hC (by linarith)
      rcases h12 with hAne | hAne
      · exact mk 0 y le_rfl hy.le (by linarith) hAne (by linarith)
      · exact mk 0 (y + 1) le_rfl (by linarith) (by linarith) hAne (by linarith)

/-- The identity matrix has no separated two-lens realization. -/
theorem not_twoLens_separated_one :
    ¬ ∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      (1 : Matrix.SpecialLinearGroup (Fin 2) K) =
        spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
          thinLensMatrix f₁ * spaceMatrix d₁ := by
  rw [exists_twoLens_separated_iff]
  simp

/-- A positive free-space propagation matrix `spaceMatrix B` (`B > 0`) has no separated
two-lens realization. -/
theorem not_twoLens_separated_spaceMatrix {B : K} (hB : 0 < B) :
    ¬ ∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 ≤ d₁ ∧ 0 < d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      spaceMatrix B =
        spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
          thinLensMatrix f₁ * spaceMatrix d₁ := by
  rw [exists_twoLens_separated_iff]
  simp [hB.ne']

/-- A positive non-identity diagonal scaling matrix (`M 0 0 > 0`, `M 0 0 ≠ 1`, `M 0 1 = 0`,
`M 1 0 = 0`) has no two-lens realization, even allowing zero separation `d₂ ≥ 0`. -/
theorem not_twoLens_diag_pos (M : Matrix.SpecialLinearGroup (Fin 2) K)
    (hApos : 0 < M.1 0 0) (hAne1 : M.1 0 0 ≠ 1) (hB : M.1 0 1 = 0) (hC : M.1 1 0 = 0) :
    ¬ ∃ (d₁ d₂ d₃ f₁ f₂ : K), 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ d₃ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      M = spaceMatrix d₃ * thinLensMatrix f₂ * spaceMatrix d₂ *
        thinLensMatrix f₁ * spaceMatrix d₁ := by
  rintro ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hM⟩
  rcases eq_or_lt_of_le hd₂ with rfl | hd₂pos
  · rw [spaceMatrix_zero, mul_one, mul_assoc (spaceMatrix d₃), thinLensMatrix_mul] at hM
    have h10 : M.1 1 0 = -(f₂⁻¹ + f₁⁻¹) := by
      rw [hM]; simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hsum : f₂⁻¹ + f₁⁻¹ = 0 := by linarith
    have h00 : M.1 0 0 = 1 := by
      rw [hM]; simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hsum]
    exact hAne1 h00
  · have h := (exists_twoLens_separated_iff M).mp
      ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂pos, hd₃, hf₁, hf₂, hM⟩
    rcases h with ⟨_, _, hAneg⟩ | ⟨_, hBne, _, _⟩ | ⟨_, hCne, _⟩ | ⟨hBne, _, _⟩
    · linarith
    · exact hBne hB
    · exact hCne hC
    · exact hBne hB

/-- Three-lens universality: every ray transfer matrix `M ∈ SL(2, K)` over a strictly ordered
field admits a realization by three thin lenses with strictly positive free spaces throughout. -/
theorem exists_threeLens (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ (d₁ d₂ d₃ d₄ f₁ f₂ f₃ : K),
      0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < d₄ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₃ ≠ 0 ∧
      M = spaceMatrix d₄ * thinLensMatrix f₃ * spaceMatrix d₃ *
        thinLensMatrix f₂ * spaceMatrix d₂ * thinLensMatrix f₁ * spaceMatrix d₁ := by
  have hdet := sl2_det_eq_one M
  have hex_d4 : ∃ d₄ : K, 0 < d₄ ∧ M.1 0 0 - M.1 1 0 * d₄ ≠ 0 := by
    by_cases h1 : M.1 0 0 - M.1 1 0 * 1 ≠ 0
    · exact ⟨1, zero_lt_one, h1⟩
    · push Not at h1
      have hCne : M.1 1 0 ≠ 0 := by
        intro hC0
        have hA0 : M.1 0 0 = 0 := by linarith
        rw [hA0, hC0] at hdet; norm_num at hdet
      exact ⟨2, by norm_num, fun h2 => hCne (by linarith)⟩
  obtain ⟨d₄, hd₄, hA'ne⟩ := hex_d4
  set M' := spaceMatrix (-d₄) * M with hM'_def
  have hA' : M'.1 0 0 = M.1 0 0 - M.1 1 0 * d₄ := by
    simp [hM'_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
  set f₃ : K := M'.1 0 0 / (|M'.1 1 0| + 1)
  have hA'ne' : M'.1 0 0 ≠ 0 := hA'.symm ▸ hA'ne
  have hf₃ : f₃ ≠ 0 := div_ne_zero hA'ne' (by positivity)
  set N := thinLensMatrix (-f₃) * M' with hN_def
  have hNC : 0 < N.1 1 0 := by
    have hval : N.1 1 0 = f₃⁻¹ * M'.1 0 0 + M'.1 1 0 := by
      simp [hN_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hprod : f₃⁻¹ * M'.1 0 0 = |M'.1 1 0| + 1 := by simp only [f₃, inv_div]; field_simp
    have habs : -M'.1 1 0 ≤ |M'.1 1 0| := neg_le_abs _
    linarith
  obtain ⟨d₁, d₂, d₃, f₁, f₂, hd₁, hd₂, hd₃, hf₁, hf₂, hN⟩ :=
    exists_twoLens_strict_of_pos_C N hNC
  refine ⟨d₁, d₂, d₃, d₄, f₁, f₂, f₃, hd₁, hd₂, hd₃, hd₄, hf₁, hf₂, hf₃, ?_⟩
  calc M = spaceMatrix d₄ * thinLensMatrix f₃ * N := by
        rw [hN_def, hM'_def]; simp only [mul_assoc]
        rw [← mul_assoc (thinLensMatrix f₃), ← thinLensMatrix_inv, mul_inv_cancel, one_mul,
          ← mul_assoc, spaceMatrix_add, add_neg_cancel, spaceMatrix_zero, one_mul]
    _ = spaceMatrix d₄ * thinLensMatrix f₃ * spaceMatrix d₃ *
        thinLensMatrix f₂ * spaceMatrix d₂ * thinLensMatrix f₁ * spaceMatrix d₁ := by
        rw [hN]; simp only [mul_assoc]

/-- `LensTrain` formulation of three-lens universality: every `M ∈ SL(2, K)` is realized by a
strictly positive `LensTrain` with exactly 3 lenses. -/
theorem exists_threeLens_train (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ L : LensTrain K, L.IsStrictlyPositive ∧ L.lensCount = 3 ∧ L.eval = M := by
  obtain ⟨d₁, d₂, d₃, d₄, f₁, f₂, f₃, hd₁, hd₂, hd₃, hd₄, hf₁, hf₂, hf₃, hM⟩ :=
    exists_threeLens M
  refine ⟨⟨d₁, [(f₁, d₂), (f₂, d₃), (f₃, d₄)]⟩, ?_, rfl, ?_⟩
  · refine ⟨hd₁, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · simp [hM, mul_assoc]

end OrderedFactorizations

section ConcaveImpossibility

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem mul_entries_nonneg {A B : Matrix.SpecialLinearGroup (Fin 2) K}
    (hA : ∀ i j, 0 ≤ A.1 i j) (hB : ∀ i j, 0 ≤ B.1 i j) :
    ∀ i j, 0 ≤ (A * B).1 i j := by
  intro i j
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact add_nonneg (mul_nonneg (hA i 0) (hB 0 j)) (mul_nonneg (hA i 1) (hB 1 j))

private theorem spaceMatrix_entries_nonneg {d : K} (hd : 0 ≤ d) :
    ∀ i j, 0 ≤ (spaceMatrix d).1 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [hd]

private theorem thinLensMatrix_entries_nonneg {f : K} (hf : f < 0) :
    ∀ i j, 0 ≤ (thinLensMatrix f).1 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [hf.le]

/-- Any separated lens train consisting exclusively of diverging (`f < 0`) thin lenses has all
four entries of its ray transfer matrix nonnegative. -/
theorem eval_entries_nonneg_of_neg_focal {L : LensTrain K}
    (hsep : L.IsSeparated) (hneg : ∀ p ∈ L.stages, p.1 < 0) :
    ∀ i j : Fin 2, 0 ≤ L.eval.1 i j := by
  have hfold : ∀ (s : List (K × K)) (acc : Matrix.SpecialLinearGroup (Fin 2) K),
      (∀ i j, 0 ≤ acc.1 i j) → (∀ p ∈ s, p.1 < 0) → (∀ p ∈ s, 0 ≤ p.2) →
      ∀ i j, 0 ≤ (s.foldl (fun a p => spaceMatrix p.2 * thinLensMatrix p.1 * a) acc).1 i j := by
    intro s
    induction s with
    | nil => intro acc hacc _ _; exact hacc
    | cons p ps ih =>
      intro acc hacc hnegs hpos
      simp only [List.foldl_cons]
      exact ih _ (mul_entries_nonneg
        (mul_entries_nonneg (spaceMatrix_entries_nonneg (hpos p (by simp)))
          (thinLensMatrix_entries_nonneg (hnegs p (by simp)))) hacc)
        (fun q hq => hnegs q (List.mem_cons_of_mem p hq))
        (fun q hq => hpos q (List.mem_cons_of_mem p hq))
  exact hfold L.stages (spaceMatrix L.initialSpace)
    (spaceMatrix_entries_nonneg hsep.1) hneg hsep.2.2.2

/-- No separated lens train of exclusively diverging (`f < 0`) lenses can realize a converging
unit-focal-length thin lens. -/
theorem not_realizable_neg_focal :
    ¬ ∃ L : LensTrain K, L.IsSeparated ∧ (∀ p ∈ L.stages, p.1 < 0) ∧
      L.eval = thinLensMatrix (1 : K) := by
  rintro ⟨L, hsep, hneg, heval⟩
  have h0 : 0 ≤ L.eval.1 1 0 := eval_entries_nonneg_of_neg_focal hsep hneg 1 0
  rw [heval] at h0
  simp only [thinLensMatrix_apply_10, inv_one] at h0
  linarith

end ConcaveImpossibility

section UniformFocalLength

variable {K : Type*} [Field K]

/-- The symmetric `f-f` Fourier switch `spaceMatrix f * thinLensMatrix f * spaceMatrix f`,
which equals `!![0, f; -f⁻¹, 0]` for `f ≠ 0`. -/
def quadSwitch (f : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  spaceMatrix f * thinLensMatrix f * spaceMatrix f

theorem quadSwitch_apply_00 {f : K} (hf : f ≠ 0) : (quadSwitch f).1 0 0 = 0 := by
  simp only [quadSwitch, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10,
    thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
    thinLensMatrix_apply_11]
  field_simp; ring

theorem quadSwitch_apply_01 {f : K} (hf : f ≠ 0) : (quadSwitch f).1 0 1 = f := by
  simp only [quadSwitch, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_11,
    thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
    thinLensMatrix_apply_11]
  field_simp; ring

theorem quadSwitch_apply_10 (f : K) : (quadSwitch f).1 1 0 = -f⁻¹ := by
  simp [quadSwitch, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem quadSwitch_apply_11 {f : K} (hf : f ≠ 0) : (quadSwitch f).1 1 1 = 0 := by
  simp only [quadSwitch, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
    thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
    thinLensMatrix_apply_11]
  field_simp; ring

theorem quadSwitch_sq {f : K} (hf : f ≠ 0) :
    quadSwitch f * quadSwitch f = -1 := by
  apply sl2_ext <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      quadSwitch_apply_00 hf, quadSwitch_apply_01 hf, quadSwitch_apply_10,
      quadSwitch_apply_11 hf, hf]

private theorem quadSwitch_conj_spaceMatrix {f x : K} (hf : f ≠ 0) :
    quadSwitch f * spaceMatrix x * quadSwitch f = -thinLensMatrix (f ^ 2 / x) := by
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      quadSwitch_apply_00 hf, quadSwitch_apply_01 hf, quadSwitch_apply_10,
      quadSwitch_apply_11 hf, spaceMatrix_apply_00, spaceMatrix_apply_01,
      spaceMatrix_apply_10, spaceMatrix_apply_11, thinLensMatrix_apply_00,
      thinLensMatrix_apply_01, thinLensMatrix_apply_10, thinLensMatrix_apply_11]
  · field_simp; ring
  · ring
  · simp only [inv_div, neg_neg]; field_simp; ring
  · field_simp; ring

private theorem fiveStep_neg_thinLens {g : K} (hg : g ≠ 0) :
    spaceMatrix g * thinLensMatrix g * spaceMatrix g * thinLensMatrix g * spaceMatrix g =
      -thinLensMatrix (-g) := by
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11] <;>
    (field_simp; ring)

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem twoStage_isStrictlyPositive {f d₀ d₁ d₂ : K}
    (hf : f ≠ 0) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (⟨d₀, [(f, d₁), (f, d₂)]⟩ : LensTrain K).IsStrictlyPositive := by
  refine ⟨hd₀, fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨hf, hd₁⟩
  · exact ⟨hf, hd₂⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem twoStage_hasUniformFocalLength (f d₀ d₁ d₂ : K) :
    (⟨d₀, [(f, d₁), (f, d₂)]⟩ : LensTrain K).HasUniformFocalLength f := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

private theorem exists_uniformFocal_thinLens {f f' : K} (hf : 0 < f) (hf' : f' ≠ 0) :
    ∃ L : LensTrain K, L.IsStrictlyPositive ∧ L.HasUniformFocalLength f ∧
      L.lensCount ≤ 6 ∧ L.eval = thinLensMatrix f' := by
  have hfne : f ≠ 0 := hf.ne'
  let L_D2 : LensTrain K := ⟨f, [(f, 2 * f), (f, f)]⟩
  have hD2_pos : L_D2.IsStrictlyPositive :=
    twoStage_isStrictlyPositive hfne hf (by linarith) hf
  have hD2_unif : L_D2.HasUniformFocalLength f := twoStage_hasUniformFocalLength f f (2 * f) f
  have hD2_eval : L_D2.eval = -1 := by
    have h2 : spaceMatrix (2 * f) = spaceMatrix f * spaceMatrix f := by
      rw [spaceMatrix_add, two_mul]
    calc L_D2.eval
        = spaceMatrix f * thinLensMatrix f * spaceMatrix (2 * f) *
            thinLensMatrix f * spaceMatrix f := by simp [L_D2, mul_assoc]
      _ = quadSwitch f * quadSwitch f := by rw [h2]; simp only [quadSwitch, mul_assoc]
      _ = -1 := quadSwitch_sq hfne
  by_cases hcase : 0 < f * (f + 2 * f') / f'
  · set d : K := f * (f + 2 * f') / f'
    let L_neg : LensTrain K := ⟨f, [(f, d), (f, f)]⟩
    have hneg_eval : L_neg.eval = -thinLensMatrix f' := by
      have hd_eq : d = f + (f ^ 2 / f') + f := by simp only [d]; field_simp; ring
      have hff : f ^ 2 / (f ^ 2 / f') = f' := by field_simp
      calc L_neg.eval
          = spaceMatrix f * thinLensMatrix f * spaceMatrix d *
              thinLensMatrix f * spaceMatrix f := by simp [L_neg, mul_assoc]
        _ = quadSwitch f * spaceMatrix (f ^ 2 / f') * quadSwitch f := by
              rw [hd_eq, ← spaceMatrix_add, ← spaceMatrix_add]
              simp only [quadSwitch, mul_assoc]
        _ = -thinLensMatrix (f ^ 2 / (f ^ 2 / f')) := quadSwitch_conj_spaceMatrix hfne
        _ = -thinLensMatrix f' := by rw [hff]
    refine ⟨L_D2.comp L_neg,
      hD2_pos.comp (twoStage_isStrictlyPositive hfne hf hcase hf),
      hD2_unif.comp (twoStage_hasUniformFocalLength f f d f), ?_, ?_⟩
    · rw [LensTrain.lensCount_comp]; simp [L_D2, L_neg]
    · rw [LensTrain.eval_comp, hD2_eval, hneg_eval, neg_mul, one_mul, neg_neg]
  · have hf'neg : f' < 0 := by
      by_contra hge; push Not at hge
      exact hcase (div_pos (mul_pos hf (by linarith)) (lt_of_le_of_ne hge hf'.symm))
    set g : K := -f'
    have hg : 0 < g := neg_pos.mpr hf'neg
    have hdg : 0 < 2 * f + f ^ 2 / g := by positivity
    let L_step : LensTrain K := ⟨f, [(f, 2 * f + f ^ 2 / g), (f, g + f)]⟩
    have hstep_pos : L_step.IsStrictlyPositive :=
      twoStage_isStrictlyPositive hfne hf hdg (add_pos hg hf)
    have hstep_unif : L_step.HasUniformFocalLength f :=
      twoStage_hasUniformFocalLength f f (2 * f + f ^ 2 / g) (g + f)
    have hstep_eval : L_step.eval = spaceMatrix g * (-thinLensMatrix g) := by
      have hd_eq : 2 * f + f ^ 2 / g = f + (f ^ 2 / g) + f := by ring
      have hgg : f ^ 2 / (f ^ 2 / g) = g := by field_simp
      calc L_step.eval
          = spaceMatrix (g + f) * thinLensMatrix f * spaceMatrix (2 * f + f ^ 2 / g) *
              thinLensMatrix f * spaceMatrix f := by simp [L_step, mul_assoc]
        _ = spaceMatrix g * (quadSwitch f * spaceMatrix (f ^ 2 / g) * quadSwitch f) := by
              rw [hd_eq, ← spaceMatrix_add g f, ← spaceMatrix_add (f + f ^ 2 / g) f,
                ← spaceMatrix_add f (f ^ 2 / g)]
              simp only [quadSwitch, mul_assoc]
        _ = spaceMatrix g * (-thinLensMatrix g) := by
              rw [quadSwitch_conj_spaceMatrix hfne, hgg]
    let L_Sg : LensTrain K := ⟨g, []⟩
    have hSg_pos : L_Sg.IsStrictlyPositive := ⟨hg, by simp [L_Sg]⟩
    have hSg_unif : L_Sg.HasUniformFocalLength f := fun p hp => by simp [L_Sg] at hp
    let L := L_D2.comp (L_step.comp (L_step.comp L_Sg))
    refine ⟨L, hD2_pos.comp (hstep_pos.comp (hstep_pos.comp hSg_pos)),
      hD2_unif.comp (hstep_unif.comp (hstep_unif.comp hSg_unif)), ?_, ?_⟩
    · simp only [L, LensTrain.lensCount_comp, L_D2, L_step, L_Sg, LensTrain.lensCount_mk,
        List.length_cons, List.length_nil]
      omega
    · simp only [L, LensTrain.eval_comp, hD2_eval, hstep_eval, L_Sg, LensTrain.eval_nil]
      have hfive : spaceMatrix g * (-thinLensMatrix g) *
          (spaceMatrix g * (-thinLensMatrix g) * spaceMatrix g) = -thinLensMatrix (-g) := by
        simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
        exact fiveStep_neg_thinLens hg.ne'
      rw [hfive, neg_mul, one_mul, neg_neg]
      simp [g]

/-- Uniform positive focal length universality: for any `f > 0` and any `M ∈ SL(2, K)` over a
strictly ordered field, there exists a strictly positive `LensTrain` of at most 18 identical thin
lenses of focal length `f` realizing `M`. -/
theorem exists_uniformFocal_train {f : K} (hf : 0 < f)
    (M : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ L : LensTrain K, L.IsStrictlyPositive ∧ L.HasUniformFocalLength f ∧
      L.lensCount ≤ 18 ∧ L.eval = M := by
  obtain ⟨d₁, d₂, d₃, d₄, f₁, f₂, f₃, hd₁, hd₂, hd₃, hd₄, hf₁, hf₂, hf₃, hM⟩ :=
    exists_threeLens M
  obtain ⟨L₁, hL₁p, hL₁u, hL₁c, hL₁e⟩ := exists_uniformFocal_thinLens hf hf₁
  obtain ⟨L₂, hL₂p, hL₂u, hL₂c, hL₂e⟩ := exists_uniformFocal_thinLens hf hf₂
  obtain ⟨L₃, hL₃p, hL₃u, hL₃c, hL₃e⟩ := exists_uniformFocal_thinLens hf hf₃
  let S (d : K) : LensTrain K := ⟨d, []⟩
  have hSp : ∀ {d : K}, 0 < d → (S d).IsStrictlyPositive := fun hd => ⟨hd, by simp [S]⟩
  have hSu : ∀ d : K, (S d).HasUniformFocalLength f := fun d p hp => by simp [S] at hp
  let L := (S d₄).comp (L₃.comp ((S d₃).comp (L₂.comp ((S d₂).comp (L₁.comp (S d₁))))))
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · exact (hSp hd₄).comp (hL₃p.comp ((hSp hd₃).comp
      (hL₂p.comp ((hSp hd₂).comp (hL₁p.comp (hSp hd₁))))))
  · exact (hSu d₄).comp (hL₃u.comp ((hSu d₃).comp
      (hL₂u.comp ((hSu d₂).comp (hL₁u.comp (hSu d₁))))))
  · simp only [L, LensTrain.lensCount_comp, S, LensTrain.lensCount_mk, List.length_nil]
    omega
  · simp only [L, LensTrain.eval_comp, S, LensTrain.eval_nil, hL₁e, hL₂e, hL₃e]
    rw [hM]; simp only [mul_assoc]

end UniformFocalLength

section ArbitraryLengthReal

/-- Variable-length two-lens quarter-turn block over `ℝ`:
`S_{x⁻¹ + f} T_f S_{f(2 + fx)} T_f S_{x⁻¹ + f}`, which equals `!![0, -x⁻¹; x, 0]` for
`f ≠ 0, x ≠ 0`. -/
noncomputable def varQuarterTurn (f x : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  spaceMatrix (x⁻¹ + f) * thinLensMatrix f * spaceMatrix (f * (2 + f * x)) *
    thinLensMatrix f * spaceMatrix (x⁻¹ + f)

private theorem varQuarterTurn_eq {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    varQuarterTurn f x =
      ⟨!![0, -x⁻¹; x, 0], by simp [Matrix.det_fin_two, inv_mul_cancel₀ hx]⟩ := by
  apply sl2_ext <;>
    (simp only [varQuarterTurn, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one];
     field_simp; ring)

theorem varQuarterTurn_apply_00 {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    (varQuarterTurn f x).1 0 0 = 0 := by
  rw [varQuarterTurn_eq hf hx]; rfl

theorem varQuarterTurn_apply_01 {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    (varQuarterTurn f x).1 0 1 = -x⁻¹ := by
  rw [varQuarterTurn_eq hf hx]; rfl

theorem varQuarterTurn_apply_10 {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    (varQuarterTurn f x).1 1 0 = x := by
  rw [varQuarterTurn_eq hf hx]; rfl

theorem varQuarterTurn_apply_11 {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    (varQuarterTurn f x).1 1 1 = 0 := by
  rw [varQuarterTurn_eq hf hx]; rfl

theorem varQuarterTurn_pow_four {f x : ℝ} (hf : f ≠ 0) (hx : x ≠ 0) :
    varQuarterTurn f x ^ 4 = 1 := by
  have hsq : varQuarterTurn f x * varQuarterTurn f x = -1 := by
    apply sl2_ext <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        varQuarterTurn_apply_00 hf hx, varQuarterTurn_apply_01 hf hx,
        varQuarterTurn_apply_10 hf hx, varQuarterTurn_apply_11 hf hx, hx]
  calc varQuarterTurn f x ^ 4
      = (varQuarterTurn f x * varQuarterTurn f x) *
          (varQuarterTurn f x * varQuarterTurn f x) := by simp [pow_succ, mul_assoc]
    _ = (-1) * (-1) := by rw [hsq]
    _ = 1 := by simp

/-- Arbitrary-length synthesis over `ℝ`: for any `f > 0` and any `M ∈ SL(2, ℝ)`, there exists a
threshold `d₀` such that every total length `d ≥ d₀` is realized exactly by a strictly positive
uniform-`f` `LensTrain` of at most 26 lenses. -/
theorem exists_uniformFocal_exactLength {f : ℝ} (hf : 0 < f)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀, ∃ L : LensTrain ℝ,
      L.IsStrictlyPositive ∧ L.HasUniformFocalLength f ∧ L.lensCount ≤ 26 ∧
        L.eval = M ∧ L.totalLength = d := by
  obtain ⟨L₀, hL₀p, hL₀u, hL₀c, hL₀e⟩ := exists_uniformFocal_train hf M
  refine ⟨L₀.totalLength + (16 + 8 * Real.sqrt 2) * f, fun d hd => ?_⟩
  set Δ : ℝ := d - L₀.totalLength
  have hb_ge : 8 * Real.sqrt 2 * f ≤ Δ - 16 * f := by linarith
  have hb_pos : 0 < Δ - 16 * f := by
    have : 0 < 8 * Real.sqrt 2 * f := by positivity
    linarith
  have hdisc : 0 ≤ Δ ^ 2 - 32 * Δ * f + 128 * f ^ 2 := by
    have hsq : (8 * Real.sqrt 2 * f) ^ 2 ≤ (Δ - 16 * f) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb_ge 2
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq, hsqrt2]
  set s : ℝ := Real.sqrt (Δ ^ 2 - 32 * Δ * f + 128 * f ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = Δ ^ 2 - 32 * Δ * f + 128 * f ^ 2 := Real.sq_sqrt hdisc
  set x : ℝ := (Δ - 16 * f + s) / (8 * f ^ 2)
  have hx : 0 < x := div_pos (by linarith) (by positivity)
  have hlen_x : 8 * x⁻¹ + 4 * f * (4 + f * x) = Δ := by
    have hfne : f ≠ 0 := hf.ne'
    have hxne : x ≠ 0 := hx.ne'
    have hquad : 4 * f ^ 2 * x ^ 2 - (Δ - 16 * f) * x + 8 = 0 := by
      simp only [x]; field_simp; nlinarith [hs_sq]
    field_simp
    linear_combination hquad
  let L_q : LensTrain ℝ := ⟨x⁻¹ + f, [(f, f * (2 + f * x)), (f, x⁻¹ + f)]⟩
  have hqp : L_q.IsStrictlyPositive :=
    twoStage_isStrictlyPositive hf.ne' (by positivity) (by positivity) (by positivity)
  have hqu : L_q.HasUniformFocalLength f :=
    twoStage_hasUniformFocalLength f (x⁻¹ + f) (f * (2 + f * x)) (x⁻¹ + f)
  have hqe : L_q.eval = varQuarterTurn f x := by simp [L_q, varQuarterTurn, mul_assoc]
  have hqlen : L_q.totalLength = 2 * x⁻¹ + f * (4 + f * x) := by simp [L_q]; ring
  let L_id := L_q.comp (L_q.comp (L_q.comp L_q))
  let L := L_id.comp L₀
  refine ⟨L, (hqp.comp (hqp.comp (hqp.comp hqp))).comp hL₀p,
    (hqu.comp (hqu.comp (hqu.comp hqu))).comp hL₀u, ?_, ?_, ?_⟩
  · simp only [L, L_id, LensTrain.lensCount_comp, L_q, LensTrain.lensCount_mk,
      List.length_cons, List.length_nil]
    omega
  · simp only [L, L_id, LensTrain.eval_comp, hqe, hL₀e]
    have hpow : varQuarterTurn f x * (varQuarterTurn f x *
        (varQuarterTurn f x * varQuarterTurn f x)) = varQuarterTurn f x ^ 4 := by
      simp [pow_succ, mul_assoc]
    rw [hpow, varQuarterTurn_pow_four hf.ne' hx.ne', one_mul]
  · simp only [L, L_id, LensTrain.totalLength_comp, hqlen]
    linarith [hlen_x]

end ArbitraryLengthReal

section UnitFocalGadgets

variable {K : Type*} [Field K]

/-- Diagonal scaling matrix `!![2, 0; 0, 2⁻¹]` in `SL(2, K)` (for `2 ≠ 0`). -/
def multMatrix [NeZero (2 : K)] : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![2, 0; 0, (2 : K)⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ (NeZero.ne (2 : K))]⟩

/-- Quarter-turn switch matrix `!![0, 1; -1, 0]` in `SL(2, K)`. -/
def switchMatrix : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- Identity wire matrix `1` in `SL(2, K)`. -/
def wireMatrix : Matrix.SpecialLinearGroup (Fin 2) K := 1

@[simp]
theorem multMatrix_apply_00 [NeZero (2 : K)] : (multMatrix (K := K)).1 0 0 = 2 := by rfl

@[simp]
theorem multMatrix_apply_01 [NeZero (2 : K)] : (multMatrix (K := K)).1 0 1 = 0 := by rfl

@[simp]
theorem multMatrix_apply_10 [NeZero (2 : K)] : (multMatrix (K := K)).1 1 0 = 0 := by rfl

@[simp]
theorem multMatrix_apply_11 [NeZero (2 : K)] : (multMatrix (K := K)).1 1 1 = (2 : K)⁻¹ := by rfl

@[simp]
theorem switchMatrix_apply_00 : (switchMatrix (K := K)).1 0 0 = 0 := by rfl

@[simp]
theorem switchMatrix_apply_01 : (switchMatrix (K := K)).1 0 1 = 1 := by rfl

@[simp]
theorem switchMatrix_apply_10 : (switchMatrix (K := K)).1 1 0 = -1 := by rfl

@[simp]
theorem switchMatrix_apply_11 : (switchMatrix (K := K)).1 1 1 = 0 := by rfl

@[simp]
theorem wireMatrix_eq_one : (wireMatrix (K := K)) = 1 := by rfl

/-- Three-lens unit-focal-length realization of `multMatrix` of total length `9`. -/
theorem multMatrix_threeLens [NeZero (2 : K)] :
    multMatrix (K := K) =
      spaceMatrix 1 * thinLensMatrix 1 * spaceMatrix (5 / 2) * thinLensMatrix 1 *
        spaceMatrix 4 * thinLensMatrix 1 * spaceMatrix (3 / 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11, multMatrix_apply_00, multMatrix_apply_01, multMatrix_apply_10,
      multMatrix_apply_11, inv_one] <;>
    (field_simp; ring)

/-- Three-lens unit-focal-length realization of `switchMatrix` of total length `12`. -/
theorem switchMatrix_threeLens :
    switchMatrix (K := K) =
      spaceMatrix 3 * thinLensMatrix 1 * spaceMatrix 3 * thinLensMatrix 1 *
        spaceMatrix 4 * thinLensMatrix 1 * spaceMatrix 2 := by
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11, switchMatrix_apply_00, switchMatrix_apply_01,
      switchMatrix_apply_10, switchMatrix_apply_11, inv_one] <;>
    ring

/-- Three-lens unit-focal-length realization of `wireMatrix` of total length `9`. -/
theorem wireMatrix_threeLens :
    wireMatrix (K := K) =
      spaceMatrix 1 * thinLensMatrix 1 * spaceMatrix 3 * thinLensMatrix 1 *
        spaceMatrix 3 * thinLensMatrix 1 * spaceMatrix 2 := by
  apply sl2_ext <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      spaceMatrix_apply_00, spaceMatrix_apply_01, spaceMatrix_apply_10, spaceMatrix_apply_11,
      thinLensMatrix_apply_00, thinLensMatrix_apply_01, thinLensMatrix_apply_10,
      thinLensMatrix_apply_11, wireMatrix_eq_one, SpecialLinearGroup.coe_one, Matrix.one_apply,
      Fin.isValue, inv_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    ring

end UnitFocalGadgets

end PaperLib.ABCDRayTransfer
