module

public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.CantorSet

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Step Gauss Conformal Iterated Function System

This module constructs the finite two-step Gauss conformal iterated function system (CIFS)
associated with bounded partial quotient Cantor sets `boundedCFSetInf A` (`F_A^∞`) for integers
`A ≥ 2`, establishing explicit contraction and distortion constants together with exact limit-set
identification:

- Alphabet `TwoStepDigit A` (`{1, …, A}²`), inverse two-step branch `twoStepGaussBranch A`, and
  word flattening `flattenTwoStepWord`.
- Verification `isConformalIFS_twoStepGauss` on `X = [0, 1]` and `V = (-1/8, 9/8)` with
  contraction constant `1/2` and Bounded Distortion Property constant `6`.
- Two-sided derivative supremum norm bounds
  `q(W̄)^{-2} ≤ derivSupNorm ≤ (64 / 49) * q(W̄)^{-2}` (`derivSupNorm_twoStepGauss_bounds`).
- Limit set identification `(isConformalIFS_twoStepGauss hA).limitSet = boundedCFSetInf A`
  (`limitSet_twoStepGauss_eq`) and `dimH (boundedCFSetInf A) = ENNReal.ofReal (boundedCFDim A)`.

## Main declarations

- `PaperLib.GenContFract.TwoStepDigit`, `PaperLib.GenContFract.twoStepGaussBranch`,
  `PaperLib.GenContFract.flattenTwoStepWord`, `PaperLib.GenContFract.isConformalIFS_twoStepGauss`,
  `PaperLib.GenContFract.derivSupNorm_twoStepGauss_bounds`,
  `PaperLib.GenContFract.limitSet_twoStepGauss_eq`,
  `PaperLib.GenContFract.dimH_boundedCFSetInf_eq_ofReal`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Two-Step Gauss Conformal Iterated Function System -/

section TwoStepCIFS

/-- Alphabet `I_A = {1, …, A}²` of pairs of `A`-admissible partial quotients. -/
@[ext]
structure TwoStepDigit (A : ℕ) where
  /-- First partial quotient `a ∈ {1, …, A}`. -/
  fst : ℕ
  /-- Second partial quotient `b ∈ {1, …, A}`. -/
  snd : ℕ
  /-- Lower bound `1 ≤ fst`. -/
  one_le_fst : 1 ≤ fst
  /-- Upper bound `fst ≤ A`. -/
  fst_le : fst ≤ A
  /-- Lower bound `1 ≤ snd`. -/
  one_le_snd : 1 ≤ snd
  /-- Upper bound `snd ≤ A`. -/
  snd_le : snd ≤ A

/-- Two-step inverse Gauss branch `S_{(a, b)}(x) = φ_{[a, b]}(x)`. -/
noncomputable def twoStepGaussBranch (A : ℕ) (i : TwoStepDigit A) (x : ℝ) : ℝ :=
  cfBranch [i.fst, i.snd] x

/-- Definitional unfolding of `twoStepGaussBranch`. -/
theorem twoStepGaussBranch_def (A : ℕ) (i : TwoStepDigit A) (x : ℝ) :
    twoStepGaussBranch A i x = cfBranch [i.fst, i.snd] x := by rfl

/-- Flatten a word of two-step digits into a digit word of twice the length. -/
def flattenTwoStepWord {A : ℕ} (W : Dynamics.Word (TwoStepDigit A)) : List ℕ :=
  W.flatMap fun i ↦ [i.fst, i.snd]

/-- Definitional unfolding of `flattenTwoStepWord`. -/
theorem flattenTwoStepWord_def {A : ℕ} (W : Dynamics.Word (TwoStepDigit A)) :
    flattenTwoStepWord W = W.flatMap fun i ↦ [i.fst, i.snd] := by rfl

@[simp, grind =]
theorem flattenTwoStepWord_nil (A : ℕ) :
    flattenTwoStepWord ([] : Dynamics.Word (TwoStepDigit A)) = [] := by rfl

@[simp, grind =]
theorem flattenTwoStepWord_cons {A : ℕ} (i : TwoStepDigit A)
    (W : Dynamics.Word (TwoStepDigit A)) :
    flattenTwoStepWord (i :: W) = [i.fst, i.snd] ++ flattenTwoStepWord W := by rfl

@[simp, grind =]
theorem length_flattenTwoStepWord {A : ℕ} (W : Dynamics.Word (TwoStepDigit A)) :
    (flattenTwoStepWord W).length = 2 * W.length := by
  induction W with
  | nil => simp
  | cons i U ih =>
    simp [ih]
    omega

theorem isAdmissibleWord_flattenTwoStepWord {A : ℕ} (W : Dynamics.Word (TwoStepDigit A)) :
    IsAdmissibleWord A (flattenTwoStepWord W) := by
  induction W with
  | nil => exact isAdmissibleWord_nil A
  | cons i U ih =>
    rw [flattenTwoStepWord_cons, isAdmissibleWord_append]
    refine ⟨?_, ih⟩
    simp only [isAdmissibleWord_cons, isAdmissibleWord_nil, and_true]
    exact ⟨⟨i.one_le_fst, i.fst_le⟩, ⟨i.one_le_snd, i.snd_le⟩⟩

theorem flattenTwoStepWord_injective {A : ℕ} :
    Function.Injective (flattenTwoStepWord (A := A)) := by
  intro W₁ W₂ h
  induction W₁ generalizing W₂ with
  | nil =>
    cases W₂ with
    | nil => rfl
    | cons j U => simp at h
  | cons i U₁ ih =>
    cases W₂ with
    | nil => simp at h
    | cons j U₂ =>
      simp only [flattenTwoStepWord_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, htail⟩ := h
      have hij : i = j := TwoStepDigit.ext h1 h2
      subst hij
      exact congrArg (i :: ·) (ih htail)

private lemma twoStep_finite (A : ℕ) : Finite (TwoStepDigit A) := by
  let f : TwoStepDigit A → Fin (A + 1) × Fin (A + 1) :=
    fun i ↦ (⟨i.fst, Nat.lt_succ_of_le i.fst_le⟩, ⟨i.snd, Nat.lt_succ_of_le i.snd_le⟩)
  exact Finite.of_injective f fun i j h ↦ by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact TwoStepDigit.ext h.1 h.2

private lemma twoStep_den_gt {A : ℕ} (i : TwoStepDigit A) {x : ℝ}
    (hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    (15 / 8 : ℝ) < (wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x := by
  rw [wordDen_pair, wordDenPrev_pair]
  push_cast
  have ha : (1 : ℝ) ≤ i.fst := Nat.one_le_cast.mpr i.one_le_fst
  have hb : (1 : ℝ) ≤ i.snd := Nat.one_le_cast.mpr i.one_le_snd
  nlinarith [hx.1]

private lemma twoStepGaussBranch_mapsTo_Ioo {A : ℕ} (i : TwoStepDigit A) :
    MapsTo (twoStepGaussBranch A i) (Ioo (-1 / 8 : ℝ) (9 / 8)) (Ioo (0 : ℝ) 1) := by
  intro x hx
  rw [twoStepGaussBranch_def, cfBranch_def, wordNum_pair, wordNumPrev_pair, wordDen_pair,
    wordDenPrev_pair]
  push_cast
  have ha : (1 : ℝ) ≤ i.fst := Nat.one_le_cast.mpr i.one_le_fst
  have hb : (1 : ℝ) ≤ i.snd := Nat.one_le_cast.mpr i.one_le_snd
  have hnum : (0 : ℝ) < (i.snd : ℝ) + 1 * x := by linarith [hx.1]
  have hden : (0 : ℝ) < (i.fst : ℝ) * (i.snd : ℝ) + 1 + (i.fst : ℝ) * x := by nlinarith [hx.1]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩

private lemma twoStepGaussBranch_mapsTo_V {A : ℕ} (i : TwoStepDigit A) :
    MapsTo (twoStepGaussBranch A i) (Ioo (-1 / 8 : ℝ) (9 / 8)) (Ioo (-1 / 8 : ℝ) (9 / 8)) :=
  (twoStepGaussBranch_mapsTo_Ioo i).mono_right fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma wordMap_twoStepGauss_eq_cfBranch {A : ℕ} (W : Dynamics.Word (TwoStepDigit A))
    {x : ℝ} (hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    Dynamics.wordMap (twoStepGaussBranch A) W x = cfBranch (flattenTwoStepWord W) x := by
  induction W generalizing x with
  | nil => simp
  | cons i U ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, ih hx, flattenTwoStepWord_cons,
      twoStepGaussBranch_def,
      cfBranch_append (isAdmissibleWord_flattenTwoStepWord U).one_le (by linarith [hx.1])]

private lemma hasDerivAt_wordMap_twoStepGauss {A : ℕ} (W : Dynamics.Word (TwoStepDigit A))
    {x : ℝ} (hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    HasDerivAt (Dynamics.wordMap (twoStepGaussBranch A) W)
      (1 / ((wordDen (flattenTwoStepWord W) : ℝ) +
        (wordDenPrev (flattenTwoStepWord W) : ℝ) * x) ^ 2) x := by
  have heq : Dynamics.wordMap (twoStepGaussBranch A) W =ᶠ[𝓝 x]
      cfBranch (flattenTwoStepWord W) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (-1 / 8 : ℝ) (9 / 8), isOpen_Ioo.mem_nhds hx,
        fun y hy ↦ wordMap_twoStepGauss_eq_cfBranch W hy⟩
  have hcf := hasDerivAt_cfBranch (isAdmissibleWord_flattenTwoStepWord W).one_le
    (show (-1 / 2 : ℝ) < x by linarith [hx.1])
  rw [length_flattenTwoStepWord, Even.neg_one_pow (even_two_mul W.length)] at hcf
  exact hcf.congr_of_eventuallyEq heq

private lemma norm_fderiv_wordMap_twoStepGauss {A : ℕ} (W : Dynamics.Word (TwoStepDigit A))
    {x : ℝ} (hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    ‖fderiv ℝ (Dynamics.wordMap (twoStepGaussBranch A) W) x‖ =
      1 / ((wordDen (flattenTwoStepWord W) : ℝ) +
        (wordDenPrev (flattenTwoStepWord W) : ℝ) * x) ^ 2 := by
  have hd := hasDerivAt_wordMap_twoStepGauss W hx
  have hpos := cfBranch_den_pos (isAdmissibleWord_flattenTwoStepWord W).one_le
    (show (-1 / 2 : ℝ) < x by linarith [hx.1])
  have hf : HasFDerivAt (Dynamics.wordMap (twoStepGaussBranch A) W)
      ((1 / ((wordDen (flattenTwoStepWord W) : ℝ) +
        (wordDenPrev (flattenTwoStepWord W) : ℝ) * x) ^ 2) • ContinuousLinearMap.id ℝ ℝ) x := by
    convert hd.hasFDerivAt using 1
    ext
    simp
  rw [hf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

private lemma twoStep_den_bounds_V {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a)
    {x : ℝ} (hx : x ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) :
    (7 / 8 : ℝ) * wordDen w ≤ (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x ∧
      (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x ≤ (17 / 8 : ℝ) * wordDen w := by
  have hqp0 : (0 : ℝ) ≤ wordDenPrev w := Nat.cast_nonneg _
  have hqple : (wordDenPrev w : ℝ) ≤ wordDen w := Nat.cast_le.mpr (wordDenPrev_le_wordDen hw)
  exact ⟨by nlinarith [hx.1, hqp0], by nlinarith [hx.2, hqp0]⟩

private lemma twoStep_osc_pairwise {A : ℕ} :
    Pairwise fun i j : TwoStepDigit A ↦
      Disjoint (twoStepGaussBranch A i '' interior (Icc (0 : ℝ) 1))
        (twoStepGaussBranch A j '' interior (Icc (0 : ℝ) 1)) := by
  intro i j hij
  rw [interior_Icc, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  let ai : ℕ → ℕ := fun k ↦ if k = 1 then i.fst else if k = 2 then i.snd else 1
  let aj : ℕ → ℕ := fun k ↦ if k = 1 then j.fst else if k = 2 then j.snd else 1
  have hai : ∀ k, 1 ≤ k → k ≤ 2 → 1 ≤ ai k := fun k _ _ ↦ by
    dsimp [ai]
    split_ifs
    · exact i.one_le_fst
    · exact i.one_le_snd
    · exact le_rfl
  have haj : ∀ k, 1 ≤ k → k ≤ 2 → 1 ≤ aj k := fun k _ _ ↦ by
    dsimp [aj]
    split_ifs
    · exact j.one_le_fst
    · exact j.one_le_snd
    · exact le_rfl
  have hparam_i : ∀ t : ℝ, twoStepGaussBranch A i t = cylinderParamEval ai 2 t := fun t ↦ by
    rw [twoStepGaussBranch_def, cfBranch_def, cylinderParamEval_def, wordNum_pair,
      wordNumPrev_pair, wordDen_pair, wordDenPrev_pair]
    simp [ai, cfDenSeq_add_two]
    ring
  have hparam_j : ∀ t : ℝ, twoStepGaussBranch A j t = cylinderParamEval aj 2 t := fun t ↦ by
    rw [twoStepGaussBranch_def, cfBranch_def, cylinderParamEval_def, wordNum_pair,
      wordNumPrev_pair, wordDen_pair, wordDenPrev_pair]
    simp [aj, cfDenSeq_add_two]
    ring
  have hmem_i : twoStepGaussBranch A i x ∈ openCylinder ai 2 := by
    rw [openCylinder_eq_image hai]
    exact ⟨x, hx, (hparam_i x).symm⟩
  have hmem_j : twoStepGaussBranch A i x ∈ openCylinder aj 2 := by
    rw [openCylinder_eq_image haj, ← hxy]
    exact ⟨y, hy, (hparam_j y).symm⟩
  have hne : ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ ai k ≠ aj k := by
    by_cases h1 : i.fst = j.fst
    · refine ⟨2, by omega, le_rfl, fun h2 ↦ hij (TwoStepDigit.ext h1 ?_)⟩
      simpa [ai, aj] using h2
    · exact ⟨1, le_rfl, by omega, by simpa [ai, aj] using h1⟩
  exact disjoint_left.mp (disjoint_openCylinder_of_exists_ne hai haj hne) hmem_i hmem_j

/-- **Two-step Gauss Conformal IFS** (`\label{prop:bpq-two-step-cifs}`): for `2 ≤ A`, the two-step
inverse Gauss branches on `X = [0, 1]` with ambient open interval `V = (-1/8, 9/8)` form a finite
conformal iterated function system with contraction `< 1/2` and Bounded Distortion constant `6`. -/
theorem isConformalIFS_twoStepGauss {A : ℕ} (hA : 2 ≤ A) :
    Dynamics.IsConformalIFS (twoStepGaussBranch A) (Icc (0 : ℝ) 1) (Ioo (-1 / 8 : ℝ) (9 / 8)) := by
  have : Finite (TwoStepDigit A) := twoStep_finite A
  have h_deriv_i : ∀ (i : TwoStepDigit A) {x : ℝ}, x ∈ Ioo (-1 / 8 : ℝ) (9 / 8) →
      HasDerivAt (twoStepGaussBranch A i)
        (1 / ((wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x) ^ 2) x :=
    fun i {x} hx ↦ by
      simpa [Dynamics.wordMap_singleton, flattenTwoStepWord] using
        hasDerivAt_wordMap_twoStepGauss [i] hx
  have h_fderiv_i : ∀ (i : TwoStepDigit A) {x : ℝ}, x ∈ Ioo (-1 / 8 : ℝ) (9 / 8) →
      fderiv ℝ (twoStepGaussBranch A i) x =
        (1 / ((wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x) ^ 2) •
          ContinuousLinearMap.id ℝ ℝ := fun i {x} hx ↦ by
    rw [(h_deriv_i i hx).hasFDerivAt.fderiv]
    ext
    simp
  refine ⟨inferInstance, ⟨⟨1, 1, le_rfl, by omega, le_rfl, by omega⟩⟩,
    isCompact_Icc, isConnected_Icc zero_le_one, ⟨1 / 2, by
      rw [interior_Icc]
      norm_num⟩,
    fun i x hx ↦ Ioo_subset_Icc_self (twoStepGaussBranch_mapsTo_Ioo i
      ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    fun i x hx ↦ by
      rw [interior_Icc] at hx ⊢
      exact twoStepGaussBranch_mapsTo_Ioo i ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    twoStep_osc_pairwise,
    ⟨1 / 2, by norm_num, fun x hx r hr ↦ by
      rw [Module.finrank_self, pow_one, interior_Icc]
      have hvol : ∀ a b : ℝ, Ioo a b ⊆ ball x r ∩ Ioo (0 : ℝ) 1 → b - a = r / 2 →
          (1 / 2 : ℝ) * r ≤ (volume (ball x r ∩ Ioo (0 : ℝ) 1)).toReal := fun a b hs hba ↦ by
        have htr : (volume (Ioo a b)).toReal ≤ (volume (ball x r ∩ Ioo (0 : ℝ) 1)).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
            (measure_mono inter_subset_left)) (measure_mono hs)
        rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr
        linarith
      rcases le_or_gt x (1 / 2) with hx_le | hx_gt
      · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
          rw [mem_ball, Real.dist_eq, abs_lt]
          refine ⟨by linarith [hy.1, hy.2, hr.1], by linarith [hy.1, hy.2, hr.1]⟩,
          ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩⟩) (by ring)
      · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
          rw [mem_ball, Real.dist_eq, abs_lt]
          refine ⟨by linarith [hy.1, hy.2, hr.1], by linarith [hy.1, hy.2, hr.1]⟩,
          ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun i ↦ twoStepGaussBranch_mapsTo_V i,
    fun i ↦ ?_,
    fun i ↦ (cfBranch_injOn (show ∀ a ∈ [i.fst, i.snd], 1 ≤ a by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨i.one_le_fst, i.one_le_snd⟩)).mono fun _ hx ↦ by
        change (-1 / 2 : ℝ) < _
        linarith [hx.1],
    fun i ↦ ?_,
    ⟨1, zero_lt_one, fun i ↦ ?_⟩,
    fun i x hx ↦ ?_,
    ⟨1 / 2, by norm_num, fun i x hx ↦ ?_⟩,
    ⟨6, by norm_num, fun W x hx y hy ↦ ?_⟩⟩
  · have hw1 : ∀ a ∈ [i.fst, i.snd], 1 ≤ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨i.one_le_fst, i.one_le_snd⟩
    have hsm : StrictMonoOn (twoStepGaussBranch A i) (Icc (-1 / 8 : ℝ) (9 / 8)) := by
      intro x hx y hy hxy
      rw [twoStepGaussBranch_def, twoStepGaussBranch_def, ← sub_pos,
        cfBranch_sub hw1 (by linarith [hy.1]) (by linarith [hx.1])]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, even_two, Even.neg_one_pow,
        one_mul]
      exact div_pos (sub_pos.mpr hxy) (mul_pos (cfBranch_den_pos hw1 (by linarith [hy.1]))
        (cfBranch_den_pos hw1 (by linarith [hx.1])))
    have hcont : ContinuousOn (twoStepGaussBranch A i) (Icc (-1 / 8 : ℝ) (9 / 8)) :=
      (continuousOn_cfBranch hw1).mono fun _ hx ↦ by
        change (-1 / 2 : ℝ) < _
        linarith [hx.1]
    have himg : twoStepGaussBranch A i '' Ioo (-1 / 8 : ℝ) (9 / 8) =
        Ioo (twoStepGaussBranch A i (-1 / 8)) (twoStepGaussBranch A i (9 / 8)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hsm ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hx) hx.1,
          hsm (Ioo_subset_Icc_self hx) ⟨by norm_num, le_rfl⟩ hx.2⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 / 8 : ℝ) ≤ 9 / 8) hcont
          (Ioo_subset_Icc_self hz)
        refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h0 ↦ hz.1.ne (h0 ▸ rfl),
          lt_of_le_of_ne hx.2 fun h1 ↦ hz.2.ne (h1 ▸ rfl)⟩, rfl⟩
    rw [himg]
    exact isOpen_Ioo
  · refine (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨fun x hx ↦
      (h_deriv_i i hx).differentiableAt.differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (fun x : ℝ ↦
        1 / ((wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x) ^ 2)
        (Ioo (-1 / 8 : ℝ) (9 / 8)) :=
      continuousOn_const.div ((continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)).pow 2)
        fun x hx ↦ pow_ne_zero 2 (by linarith [twoStep_den_gt i hx])
    exact hcont.congr fun x hx ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo hx, (h_deriv_i i hx).deriv]
  · let c_nn : ℝ≥0 := ⟨2 * (i.fst : ℝ), by positivity⟩
    refine ⟨c_nn, fun x hx y hy ↦ ?_⟩
    rw [Real.coe_toNNReal 1 zero_le_one, ENNReal.rpow_one, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal ((2 * (i.fst : ℝ)) * dist x y)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm]
    dsimp only
    rw [h_fderiv_i i hx, h_fderiv_i i hy, ← sub_smul, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.dist_eq]
    set dx := (wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x
    set dy := (wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * y
    have hdx : (15 / 8 : ℝ) < dx := twoStep_den_gt i hx
    have hdy : (15 / 8 : ℝ) < dy := twoStep_den_gt i hy
    have hsub : 1 / dx ^ 2 - 1 / dy ^ 2 =
        (wordDenPrev [i.fst, i.snd] : ℝ) * (y - x) * (dy + dx) / (dx ^ 2 * dy ^ 2) := by
      have hdiff : dy - dx = (wordDenPrev [i.fst, i.snd] : ℝ) * (y - x) := by
        dsimp [dx, dy]
        ring
      field_simp [(by linarith : dx ≠ 0), (by linarith : dy ≠ 0)]
      nlinarith [hdiff]
    rw [hsub, wordDenPrev_pair, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i.fst),
      abs_sub_comm, abs_of_pos (by linarith : 0 < dy + dx),
      abs_of_pos (by positivity : 0 < dx ^ 2 * dy ^ 2),
      div_le_iff₀ (by positivity : 0 < dx ^ 2 * dy ^ 2)]
    have h1 : dy + dx ≤ 2 * (dx ^ 2 * dy ^ 2) := by
      have hdx2 : 1 ≤ dx ^ 2 := by nlinarith
      have hdy2 : 1 ≤ dy ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hdy2 (by nlinarith : 0 ≤ dx ^ 2),
        mul_le_mul_of_nonneg_left hdx2 (by nlinarith : 0 ≤ dy ^ 2)]
    have h2 : (0 : ℝ) ≤ (i.fst : ℝ) * |x - y| := by positivity
    nlinarith
  · have hd := h_deriv_i i hx
    have hpos : (0 : ℝ) <
        1 / ((wordDen [i.fst, i.snd] : ℝ) + (wordDenPrev [i.fst, i.snd] : ℝ) * x) ^ 2 := by
      have := twoStep_den_gt i hx
      positivity
    exact ⟨_, hd.hasFDerivAt, _, hpos.ne', LinearIsometry.id, by
      ext
      simp⟩
  · have hnorm := norm_fderiv_wordMap_twoStepGauss [i] hx
    simp only [Dynamics.wordMap_singleton, flattenTwoStepWord_cons, flattenTwoStepWord_nil,
      List.append_nil] at hnorm
    rw [hnorm]
    have hgt := twoStep_den_gt i hx
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [norm_fderiv_wordMap_twoStepGauss W hy, norm_fderiv_wordMap_twoStepGauss W hx]
    have hw1 := (isAdmissibleWord_flattenTwoStepWord W).one_le
    have hq : (0 : ℝ) < wordDen (flattenTwoStepWord W) := Nat.cast_pos.mpr (wordDen_pos hw1)
    have hbx := twoStep_den_bounds_V hw1 hx
    have hby := twoStep_den_bounds_V hw1 hy
    set dx := (wordDen (flattenTwoStepWord W) : ℝ) + (wordDenPrev (flattenTwoStepWord W) : ℝ) * x
    set dy := (wordDen (flattenTwoStepWord W) : ℝ) + (wordDenPrev (flattenTwoStepWord W) : ℝ) * y
    have hdx_pos : 0 < dx := by linarith [hbx.1]
    have hdy_pos : 0 < dy := by linarith [hby.1]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : dx ^ 2 ≤ ((17 / 8 : ℝ) * wordDen (flattenTwoStepWord W)) ^ 2 :=
      pow_le_pow_left₀ hdx_pos.le hbx.2 2
    have h2 : ((7 / 8 : ℝ) * wordDen (flattenTwoStepWord W)) ^ 2 ≤ dy ^ 2 :=
      pow_le_pow_left₀ (by positivity) hby.1 2
    nlinarith

/-- Two-sided derivative supremum norm bounds for finite words in the two-step Gauss CIFS:
`q(W̄)^{-2} ≤ derivSupNorm ≤ (64 / 49) * q(W̄)^{-2}`. -/
theorem derivSupNorm_twoStepGauss_bounds {A : ℕ} (hA : 2 ≤ A)
    (W : Dynamics.Word (TwoStepDigit A)) :
    (wordDen (flattenTwoStepWord W) : ℝ) ^ (-2 : ℝ) ≤
      Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W ∧
    Dynamics.derivSupNorm (twoStepGaussBranch A) (Ioo (-1 / 8 : ℝ) (9 / 8)) W ≤
      (64 / 49 : ℝ) * (wordDen (flattenTwoStepWord W) : ℝ) ^ (-2 : ℝ) := by
  have hcifs := isConformalIFS_twoStepGauss hA
  have hw1 := (isAdmissibleWord_flattenTwoStepWord W).one_le
  have hq : (0 : ℝ) < wordDen (flattenTwoStepWord W) := Nat.cast_pos.mpr (wordDen_pos hw1)
  have hrpow : (wordDen (flattenTwoStepWord W) : ℝ) ^ (-2 : ℝ) =
      1 / (wordDen (flattenTwoStepWord W) : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast,
      one_div]
  rw [hrpow]
  constructor
  · have h0 : (0 : ℝ) ∈ Ioo (-1 / 8 : ℝ) (9 / 8) := by norm_num
    have hle := hcifs.le_derivSupNorm W h0
    rw [norm_fderiv_wordMap_twoStepGauss W h0, mul_zero, add_zero] at hle
    exact hle
  · have : Nonempty (Ioo (-1 / 8 : ℝ) (9 / 8)) := ⟨⟨0, by norm_num⟩⟩
    rw [Dynamics.derivSupNorm_def]
    refine ciSup_le fun ⟨x, hx⟩ ↦ ?_
    rw [norm_fderiv_wordMap_twoStepGauss W hx]
    have hlo := (twoStep_den_bounds_V hw1 hx).1
    have hden_pos : 0 < (wordDen (flattenTwoStepWord W) : ℝ) +
        (wordDenPrev (flattenTwoStepWord W) : ℝ) * x := by linarith
    have hsq : (49 / 64 : ℝ) * (wordDen (flattenTwoStepWord W) : ℝ) ^ 2 ≤
        ((wordDen (flattenTwoStepWord W) : ℝ) +
          (wordDenPrev (flattenTwoStepWord W) : ℝ) * x) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity :
        (0 : ℝ) ≤ (7 / 8 : ℝ) * wordDen (flattenTwoStepWord W)) hlo 2
      linarith [show ((7 / 8 : ℝ) * wordDen (flattenTwoStepWord W)) ^ 2 =
        (49 / 64 : ℝ) * (wordDen (flattenTwoStepWord W) : ℝ) ^ 2 by ring]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma flatten_seqRestrict_twoStep {A : ℕ} (ω : ℕ → TwoStepDigit A) (m : ℕ) :
    flattenTwoStepWord (Dynamics.seqRestrict ω m) =
      (List.range (2 * m)).map fun k ↦ if k % 2 = 0 then (ω (k / 2)).fst else (ω (k / 2)).snd := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Dynamics.seqRestrict_succ_append, flattenTwoStepWord_def, List.flatMap_append,
      ← flattenTwoStepWord_def, ih, List.flatMap_singleton]
    have hrange : List.range (2 * (m + 1)) = List.range (2 * m) ++ [2 * m, 2 * m + 1] := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.range_succ,
        List.append_assoc]
      rfl
    rw [hrange, List.map_append]
    congr 1
    simp [show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
      show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]

private lemma cfBranch_eq_cylinderParamEval_of_range_map (c : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    cfBranch ((List.range n).map fun k ↦ c (k + 1)) t = cylinderParamEval c n t := by
  rw [cfBranch_def, cylinderParamEval_def]
  have hq : wordDen ((List.range n).map fun k ↦ c (k + 1)) = cfDenSeq c n := by
    rw [wordDen_def, cfDenSeq_eq_continuant]
  have hqp : wordDenPrev ((List.range n).map fun k ↦ c (k + 1)) = cfDenPrev c n := by
    cases n with
    | zero => simp
    | succ r =>
      rw [cfDenPrev_succ, cfDenSeq_eq_continuant, List.range_succ, List.map_append,
        List.map_singleton, wordDenPrev_append_singleton, wordDen_def]
  have hp : (wordNum ((List.range n).map fun k ↦ c (k + 1)) : ℤ) = cfNumSeqInt 0 c n := by
    cases n with
    | zero => simp
    | succ r =>
      rw [cfNumSeqInt_def, zero_mul, zero_add, cfNum_succ_eq_continuant,
        List.range_succ_eq_map, List.map_cons, List.map_map, wordNum_def]
      rfl
  have hpp : (wordNumPrev ((List.range n).map fun k ↦ c (k + 1)) : ℤ) = cfNumZeroPrev c n := by
    cases n with
    | zero => simp
    | succ r =>
      rw [cfNumZeroPrev_succ, List.range_succ, List.map_append, List.map_singleton,
        wordNumPrev_append_singleton]
      cases r with
      | zero => simp
      | succ r' =>
        rw [cfNumSeqInt_def, zero_mul, zero_add, cfNum_succ_eq_continuant,
          List.range_succ_eq_map, List.map_cons, List.map_map, wordNum_def]
        rfl
  rw [hq, hqp, show (wordNum ((List.range n).map fun k ↦ c (k + 1)) : ℝ) =
    (cfNumSeqInt 0 c n : ℝ) by exact_mod_cast hp,
    show (wordNumPrev ((List.range n).map fun k ↦ c (k + 1)) : ℝ) =
    (cfNumZeroPrev c n : ℝ) by exact_mod_cast hpp]
  ring

/-- The limit set of the two-step Gauss CIFS equals `boundedCFSetInf A`. -/
theorem limitSet_twoStepGauss_eq {A : ℕ} (hA : 2 ≤ A) :
    (isConformalIFS_twoStepGauss hA).limitSet = boundedCFSetInf A := by
  let h := isConformalIFS_twoStepGauss hA
  ext x
  constructor
  · rintro ⟨ω, rfl⟩
    rw [mem_boundedCFSetInf_iff]
    let c : ℕ → ℕ := fun j ↦
      if j = 0 then 0 else if (j - 1) % 2 = 0 then (ω ((j - 1) / 2)).fst
      else (ω ((j - 1) / 2)).snd
    have hc : ∀ j, 1 ≤ c (j + 1) ∧ c (j + 1) ≤ A := fun j ↦ by
      have h1 : c (j + 1) = if j % 2 = 0 then (ω (j / 2)).fst else (ω (j / 2)).snd := by
        simp [c]
      rw [h1]
      split_ifs
      · exact ⟨(ω (j / 2)).one_le_fst, (ω (j / 2)).fst_le⟩
      · exact ⟨(ω (j / 2)).one_le_snd, (ω (j / 2)).snd_le⟩
    refine ⟨c, hc, ?_⟩
    have hc1 : ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (hc j).1
    have hmem : ∀ m : ℕ, infEvalInt 0 c ∈
        Dynamics.wordMap (twoStepGaussBranch A) (Dynamics.seqRestrict ω m) '' Icc (0 : ℝ) 1 := by
      intro m
      have ha2m : ∀ j, 1 ≤ j → j ≤ 2 * m → 1 ≤ c j := fun j hj _ ↦ hc1 j hj
      have hmem0 := infEvalInt_zero_mem_closedCylinder hc1 (2 * m)
      rw [closedCylinder_eq_image ha2m] at hmem0
      obtain ⟨t, ht, hteq⟩ := hmem0
      refine ⟨t, ht, ?_⟩
      rw [wordMap_twoStepGauss_eq_cfBranch _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ← hteq]
      have hw : flattenTwoStepWord (Dynamics.seqRestrict ω m) =
          (List.range (2 * m)).map fun k ↦ c (k + 1) := by
        rw [flatten_seqRestrict_twoStep]
        refine List.map_congr_left fun k _ ↦ ?_
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [hw, cfBranch_eq_cylinderParamEval_of_range_map]
    exact ((h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose_spec.2
      (infEvalInt 0 c) (mem_iInter.mpr hmem)).symm
  · intro hx
    rw [mem_boundedCFSetInf_iff] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    let ω : ℕ → TwoStepDigit A :=
      fun k ↦ ⟨c (2 * k + 1), c (2 * k + 2), (hc (2 * k)).1, (hc (2 * k)).2,
        (hc (2 * k + 1)).1, (hc (2 * k + 1)).2⟩
    refine ⟨ω, ?_⟩
    have hc1 : ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (hc j).1
    have hmem : ∀ m : ℕ, infEvalInt 0 c ∈
        Dynamics.wordMap (twoStepGaussBranch A) (Dynamics.seqRestrict ω m) '' Icc (0 : ℝ) 1 := by
      intro m
      have ha2m : ∀ j, 1 ≤ j → j ≤ 2 * m → 1 ≤ c j := fun j hj _ ↦ hc1 j hj
      have hmem0 := infEvalInt_zero_mem_closedCylinder hc1 (2 * m)
      rw [closedCylinder_eq_image ha2m] at hmem0
      obtain ⟨t, ht, hteq⟩ := hmem0
      refine ⟨t, ht, ?_⟩
      rw [wordMap_twoStepGauss_eq_cfBranch _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ← hteq]
      have hw : flattenTwoStepWord (Dynamics.seqRestrict ω m) =
          (List.range (2 * m)).map fun k ↦ c (k + 1) := by
        rw [flatten_seqRestrict_twoStep]
        refine List.map_congr_left fun k _ ↦ ?_
        dsimp [ω]
        split_ifs with hev
        · congr 1
          omega
        · congr 1
          omega
      rw [hw, cfBranch_eq_cylinderParamEval_of_range_map]
    exact ((h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose_spec.2
      (infEvalInt 0 c) (mem_iInter.mpr hmem)).symm

/-- `dimH (boundedCFSetInf A) = ENNReal.ofReal (boundedCFDim A)` for all `A : ℕ`. -/
theorem dimH_boundedCFSetInf_eq_ofReal (A : ℕ) :
    dimH (boundedCFSetInf A) = ENNReal.ofReal (boundedCFDim A) := by
  rw [boundedCFDim_def, ENNReal.ofReal_toReal (Real.dimH_ne_top _)]

end TwoStepCIFS

end PaperLib.GenContFract
