module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Operator Norm of Symmetric Multilinear Forms via Diagonal Supremum

On any finite-dimensional (or proper) real inner product space `E`, a symmetric continuous
`k`-multilinear form `T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ` attains its
operator norm on the diagonal `x ↦ (x, …, x)` over the unit ball (and over the unit sphere
whenever `1 ≤ k` and `E` is nontrivial). This is Theorem 1 of Waterhouse (1990), proved via
coordinate-pair maximization of `‖∑ i, u i‖ ^ 2` on the compact set of norm-maximizing tuples.

## Main declarations

* `ContinuousMultilinearMap.opNorm_eq_iSup_closedBall_evalDiag`: `‖T‖` equals the supremum of
  `|T.toMultilinearMap.evalDiag x|` over `Metric.closedBall (0 : E) 1` for symmetric `T`.
* `ContinuousMultilinearMap.opNorm_eq_iSup_sphere_evalDiag`: `‖T‖` equals the supremum of
  `|T.toMultilinearMap.evalDiag x|` over `Metric.sphere (0 : E) 1` when `1 ≤ k` and
  `[Nontrivial E]`.
* `ContinuousMultilinearMap.abs_apply_le_iSup_closedBall_evalDiag`,
  `ContinuousMultilinearMap.abs_apply_le_iSup_sphere_evalDiag`: pointwise multilinear bounds by
  the diagonal unit-ball and unit-sphere suprema.
* `ContinuousMultilinearMap.symBilinearFinTwo`,
  `ContinuousMultilinearMap.isSymmetric_symBilinearFinTwo`,
  `ContinuousMultilinearMap.opNorm_symBilinearFinTwo_eq_one`,
  `ContinuousMultilinearMap.exists_nonSymmetric_opNorm_gt_iSup_evalDiag`: positive witness on
  `EuclideanSpace ℝ (Fin 2)` and asymmetric counterexample showing symmetry is necessary.
-/

public section

noncomputable section

open Metric Set Finset
open scoped RealInnerProductSpace

namespace ContinuousMultilinearMap

section Waterhouse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma norm_le_one_of_mem_closedBall {k : ℕ} {u : Fin k → E}
    (hu : u ∈ closedBall (0 : Fin k → E) 1) (i : Fin k) : ‖u i‖ ≤ 1 := by
  have h : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
  exact (norm_le_pi_norm u i).trans h

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma mem_closedBall_of_forall_norm_le_one {k : ℕ} {u : Fin k → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) : u ∈ closedBall (0 : Fin k → E) 1 := by
  rw [mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hu

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma prod_norm_le_one {k : ℕ} {u : Fin k → E} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∏ i : Fin k, ‖u i‖ ≤ 1 := by
  have h : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖u i‖ ≤ 1 := fun s ↦
    Finset.induction_on s (by simp) fun a s has ih ↦ by
      rw [Finset.prod_insert has]
      exact (mul_le_mul (hu a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
  exact h Finset.univ

private lemma eq_zero_of_two_mul_le_sq {a b d : ℝ} (ha : a ≠ 0)
    (hquad : ∀ t : ℝ, 2 * (a * b) * t ≤ d * t ^ 2) : b = 0 := by
  set A : ℝ := a * b
  have hA_le : ∀ t : ℝ, 0 < t → 2 * A ≤ d * t := fun t ht ↦ by
    have h := hquad t
    nlinarith
  have hA_ge : ∀ t : ℝ, 0 < t → -d * t ≤ 2 * A := fun t ht ↦ by
    have h := hquad (-t)
    nlinarith
  have hle0 : 2 * A ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let t : ℝ := A / (|d| + 1)
    have ht : 0 < t := div_pos (by linarith) (by positivity)
    have h1 := hA_le t ht
    have hD : d * t ≤ |d| * t := mul_le_mul_of_nonneg_right (le_abs_self d) ht.le
    have hlt1 : |d| / (|d| + 1) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < |d| + 1)).mpr (by linarith)
    have h2 : |d| * t < A := by
      rw [show |d| * t = A * (|d| / (|d| + 1)) by dsimp only [t]; ring]
      nlinarith
    linarith
  have hge0 : 0 ≤ 2 * A := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := (-A) / (|d| + 1)
    have ht : 0 < t := div_pos (by linarith) (by positivity)
    have h1 := hA_ge t ht
    have hD : -(|d| * t) ≤ -d * t := by
      have hle := mul_le_mul_of_nonneg_right (le_abs_self d) ht.le
      linarith
    have hlt1 : |d| / (|d| + 1) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < |d| + 1)).mpr (by linarith)
    have h2 : |d| * t < -A := by
      rw [show |d| * t = (-A) * (|d| / (|d| + 1)) by dsimp only [t]; ring]
      nlinarith
    linarith
  have hA0 : a * b = 0 := by linarith
  exact (mul_eq_zero.mp hA0).resolve_left ha

omit [ProperSpace E] in
private lemma bddAbove_abs_evalDiag_closedBall {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    BddAbove (Set.range fun x : E ↦
      ⨆ (_ : x ∈ closedBall (0 : E) 1), |T.toMultilinearMap.evalDiag x|) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ closedBall (0 : E) 1
  · dsimp only
    rw [ciSup_pos hx]
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    calc |T.toMultilinearMap.evalDiag x|
      _ = ‖T fun _ ↦ x‖ := rfl
      _ ≤ ‖T‖ * ∏ _i : Fin k, ‖x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (prod_norm_le_one fun _ ↦ hx1) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  · dsimp only
    rw [ciSup_neg hx, Real.sSup_empty]
    exact norm_nonneg T

omit [ProperSpace E] in
private lemma bddAbove_abs_evalDiag_sphere {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    BddAbove (Set.range fun x : E ↦
      ⨆ (_ : x ∈ sphere (0 : E) 1), |T.toMultilinearMap.evalDiag x|) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ sphere (0 : E) 1
  · dsimp only
    rw [ciSup_pos hx]
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    calc |T.toMultilinearMap.evalDiag x|
      _ = ‖T fun _ ↦ x‖ := rfl
      _ ≤ ‖T‖ * ∏ _i : Fin k, ‖x‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [hx1]
  · dsimp only
    rw [ciSup_neg hx, Real.sSup_empty]
    exact norm_nonneg T

omit [ProperSpace E] in
private lemma abs_evalDiag_le_iSup_closedBall {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    |T.toMultilinearMap.evalDiag x| ≤
      ⨆ y ∈ closedBall (0 : E) 1, |T.toMultilinearMap.evalDiag y| := by
  have h1 : |T.toMultilinearMap.evalDiag x| =
      ⨆ (_ : x ∈ closedBall (0 : E) 1), |T.toMultilinearMap.evalDiag x| :=
    (ciSup_pos (f := fun _ : x ∈ closedBall (0 : E) 1 ↦
      |T.toMultilinearMap.evalDiag x|) hx).symm
  rw [h1]
  exact le_ciSup (bddAbove_abs_evalDiag_closedBall T) x

omit [ProperSpace E] in
private lemma abs_evalDiag_le_iSup_sphere {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    {x : E} (hx : x ∈ sphere (0 : E) 1) :
    |T.toMultilinearMap.evalDiag x| ≤
      ⨆ y ∈ sphere (0 : E) 1, |T.toMultilinearMap.evalDiag y| := by
  have h1 : |T.toMultilinearMap.evalDiag x| =
      ⨆ (_ : x ∈ sphere (0 : E) 1), |T.toMultilinearMap.evalDiag x| :=
    (ciSup_pos (f := fun _ : x ∈ sphere (0 : E) 1 ↦
      |T.toMultilinearMap.evalDiag x|) hx).symm
  rw [h1]
  exact le_ciSup (bddAbove_abs_evalDiag_sphere T) x

private lemma opNorm_le_of_isSymmetric_waterhouse {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (hT : T.toMultilinearMap.IsSymmetric) :
    ‖T‖ ≤ ⨆ x ∈ closedBall (0 : E) 1, |T.toMultilinearMap.evalDiag x| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : ‖T‖ = |T 0| := by
      refine le_antisymm ?_ ?_
      · refine T.opNorm_le_bound (abs_nonneg (T 0)) fun v ↦ ?_
        rw [Subsingleton.elim v 0, Fin.prod_univ_zero, mul_one]; rfl
      · have hle := T.le_opNorm 0
        rw [Fin.prod_univ_zero, mul_one] at hle
        exact hle
    rw [hsub, show T 0 = T.toMultilinearMap.evalDiag (0 : E) from
      congrArg T (Subsingleton.elim _ _)]
    exact abs_evalDiag_le_iSup_closedBall T (mem_closedBall_self zero_le_one)
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  by_cases hT0 : ‖T‖ = 0
  · rw [hT0]
    exact le_trans (abs_nonneg _)
      (abs_evalDiag_le_iSup_closedBall T (mem_closedBall_self zero_le_one))
  have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  let K : Set (Fin k → E) := closedBall (0 : Fin k → E) 1
  have hK_compact : IsCompact K := isCompact_closedBall _ _
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hcont_abs : ContinuousOn (fun u : Fin k → E ↦ |T u|) K :=
    T.cont.abs.continuousOn
  obtain ⟨u₀, hu₀K, hu₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_abs
  have hu₀_eq : |T u₀| = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · calc |T u₀|
        _ = ‖T u₀‖ := rfl
        _ ≤ ‖T‖ * ∏ i : Fin k, ‖u₀ i‖ := T.le_opNorm u₀
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
            (prod_norm_le_one fun i ↦ norm_le_one_of_mem_closedBall hu₀K i) (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    · refine T.opNorm_le_bound (abs_nonneg (T u₀)) fun v ↦ ?_
      by_cases hv : ∀ i, v i ≠ 0
      · let w : Fin k → E := fun i ↦ ‖v i‖⁻¹ • v i
        have hwK : w ∈ K := mem_closedBall_of_forall_norm_le_one fun i ↦ by
          simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i))]
        have hv_eq : v = fun i ↦ ‖v i‖ • w i := funext fun i ↦ by
          simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv i))]
        calc ‖T v‖
          _ = |T (fun i ↦ ‖v i‖ • w i)| := by rw [← hv_eq]; rfl
          _ = |(∏ i : Fin k, ‖v i‖) * T w| := by rw [T.map_smul_univ]; rfl
          _ = (∏ i : Fin k, ‖v i‖) * |T w| := by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
          _ ≤ (∏ i : Fin k, ‖v i‖) * |T u₀| :=
              mul_le_mul_of_nonneg_left (hu₀_max hwK)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          _ = |T u₀| * ∏ i : Fin k, ‖v i‖ := mul_comm _ _
      · push Not at hv
        obtain ⟨i₀, hi₀⟩ := hv
        have hzero : T v = 0 := T.map_coord_zero i₀ hi₀
        simp only [hzero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  let M : Set (Fin k → E) := {u ∈ K | |T u| = ‖T‖}
  have hM_compact : IsCompact M :=
    hK_compact.inter_right (isClosed_eq T.cont.abs continuous_const)
  have hM_ne : M.Nonempty := ⟨u₀, hu₀K, hu₀_eq⟩
  let Φ : (Fin k → E) → ℝ := fun u ↦ ‖∑ i : Fin k, u i‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).norm.pow 2
  obtain ⟨u, ⟨huK, hu_norm⟩, hu_max⟩ := hM_compact.exists_isMaxOn hM_ne hΦ_cont.continuousOn
  have hu_diag : ∃ x : E, u = fun _ ↦ x := by
    by_contra hnot
    have hneq : ∃ i j : Fin k, i ≠ j ∧ u i ≠ u j := by
      by_contra hsame
      push Not at hsame
      obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
      exact hnot ⟨u i₀, funext fun i ↦ by
        by_cases hi : i = i₀
        · rw [hi]
        · exact hsame i i₀ hi⟩
    obtain ⟨i, j, hij, hu_ij⟩ := hneq
    let B : E → E → ℝ := fun x y ↦ T (Function.update (Function.update u i x) j y)
    have hB_symm : ∀ x y, B x y = B y x := fun x y ↦ by
      have hperm := hT.apply_comp (Equiv.swap i j) (Function.update (Function.update u i x) j y)
      have hvec : (Function.update (Function.update u i x) j y) ∘ ⇑(Equiv.swap i j) =
          Function.update (Function.update u i y) j x := by
        ext r
        simp only [Function.comp_apply]
        by_cases hrj : r = j
        · rw [hrj, Equiv.swap_apply_right, Function.update_of_ne hij, Function.update_self,
            Function.update_self]
        · by_cases hri : r = i
          · rw [hri, Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hij,
              Function.update_self]
          · rw [Equiv.swap_apply_of_ne_of_ne hri hrj, Function.update_of_ne hrj,
              Function.update_of_ne hri, Function.update_of_ne hrj, Function.update_of_ne hri]
      change T (Function.update (Function.update u i x) j y) =
        T (Function.update (Function.update u i y) j x)
      rw [← hvec]
      exact hperm.symm
    have hB_add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦ by
      have hupd : Function.update (Function.update (Function.update u i x₁) j y) i (x₁ + x₂) =
          Function.update (Function.update u i (x₁ + x₂)) j y := by
        rw [Function.update_comm hij.symm, Function.update_idem]
      have h1 : Function.update (Function.update u i x₁) j y =
          Function.update (Function.update (Function.update u i x₁) j y) i x₁ := by
        rw [Function.update_comm hij.symm, Function.update_idem, Function.update_comm hij]
      have h2 : Function.update (Function.update u i x₂) j y =
          Function.update (Function.update (Function.update u i x₁) j y) i x₂ := by
        rw [Function.update_comm hij.symm, Function.update_idem, Function.update_comm hij]
      have happ := T.map_update_add (Function.update (Function.update u i x₁) j y) i x₁ x₂
      rw [hupd, ← h1, ← h2] at happ
      exact happ
    have hB_smul_left : ∀ (c : ℝ) x y, B (c • x) y = c * B x y := fun c x y ↦ by
      have hupd : Function.update (Function.update (Function.update u i x) j y) i (c • x) =
          Function.update (Function.update u i (c • x)) j y := by
        rw [Function.update_comm hij.symm, Function.update_idem]
      have h1 : Function.update (Function.update u i x) j y =
          Function.update (Function.update (Function.update u i x) j y) i x := by
        rw [Function.update_comm hij.symm, Function.update_idem, Function.update_comm hij]
      have happ := T.map_update_smul (Function.update (Function.update u i x) j y) i c x
      rw [hupd, ← h1] at happ
      simpa using happ
    have hB_add_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
      rw [hB_symm x, hB_add_left, hB_symm y₁ x, hB_symm y₂ x]
    have hB_smul_right : ∀ (c : ℝ) x y, B x (c • y) = c * B x y := fun c x y ↦ by
      rw [hB_symm x, hB_smul_left, hB_symm y x]
    have hB_ball : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |B x y| ≤ ‖T‖ := fun x y hx hy ↦ by
      have hv : ∀ r, ‖Function.update (Function.update u i x) j y r‖ ≤ 1 := fun r ↦ by
        by_cases hrj : r = j
        · subst hrj; simpa using hy
        · by_cases hri : r = i
          · subst hri; simp [hrj, hx]
          · simp [hrj, hri, norm_le_one_of_mem_closedBall huK r]
      calc |B x y|
        _ = ‖T (Function.update (Function.update u i x) j y)‖ := rfl
        _ ≤ ‖T‖ * ∏ r : Fin k, ‖Function.update (Function.update u i x) j y r‖ := T.le_opNorm _
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (prod_norm_le_one hv) (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    have hB_norm : ∀ x y, |B x y| ≤ ‖T‖ * ‖x‖ * ‖y‖ := fun x y ↦ by
      by_cases hx : x = 0
      · subst hx
        have h0 : B 0 y = 0 := by simpa using hB_smul_left 0 0 y
        simp [h0]
      by_cases hy : y = 0
      · subst hy
        have h0 : B x 0 = 0 := by simpa using hB_smul_right 0 x 0
        simp [h0]
      have h1 := hB_ball (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
        (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
        (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
      rw [hB_smul_left, hB_smul_right, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy))] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg x) (norm_nonneg y))
      have hcancel : ‖x‖ * ‖y‖ * (‖x‖⁻¹ * (‖y‖⁻¹ * |B x y|)) = |B x y| := by
        field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
      linarith [hcancel]
    have hu_self : B (u i) (u j) = T u := by
      have heq : Function.update (Function.update u i (u i)) j (u j) = u := by simp
      dsimp only [B]; rw [heq]
    have hB_ne : B (u i) (u j) ≠ 0 := fun h0 ↦ by
      have h2 : |B (u i) (u j)| = ‖T‖ := by rw [hu_self, hu_norm]
      rw [h0, abs_zero] at h2
      exact hT_pos.ne h2
    have h_norm_ui_uj : ‖u i‖ = 1 ∧ ‖u j‖ = 1 := by
      have hle := hB_norm (u i) (u j)
      rw [hu_self, hu_norm] at hle
      have hprod1 : 1 ≤ ‖u i‖ * ‖u j‖ := by nlinarith
      have hi1 : ‖u i‖ ≤ 1 := norm_le_one_of_mem_closedBall huK i
      have hj1 : ‖u j‖ ≤ 1 := norm_le_one_of_mem_closedBall huK j
      have hi_nn : 0 ≤ ‖u i‖ := norm_nonneg _
      have hj_nn : 0 ≤ ‖u j‖ := norm_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hui_norm, huj_norm⟩ := h_norm_ui_uj
    have hB_left_eq : ∀ x : E, B x (u j) = B (u i) (u j) * ⟪u i, x⟫ := fun x ↦ by
      let c := ⟪u i, x⟫
      let xperp := x - c • u i
      have hperp_inner : ⟪u i, xperp⟫ = 0 := by
        simp [xperp, c, inner_sub_right, inner_smul_right, hui_norm]
      have hperp_norm : ∀ t : ℝ, ‖u i + t • xperp‖ ^ 2 = 1 + t ^ 2 * ‖xperp‖ ^ 2 := fun t ↦ by
        rw [norm_add_sq_real, hui_norm, real_inner_smul_right, hperp_inner, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hB_perp : B xperp (u j) = 0 := by
        refine eq_zero_of_two_mul_le_sq hB_ne (d := ‖T‖ ^ 2 * ‖xperp‖ ^ 2 - B xperp (u j) ^ 2)
          fun t ↦ ?_
        have h1 := hB_norm (u i + t • xperp) (u j)
        rw [huj_norm, mul_one] at h1
        have hsq : |B (u i + t • xperp) (u j)| ^ 2 ≤ (‖T‖ * ‖u i + t • xperp‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, hperp_norm, hB_add_left, hB_smul_left] at hsq
        have hTsq : B (u i) (u j) ^ 2 = ‖T‖ ^ 2 := by rw [← sq_abs, hu_self, hu_norm]
        linarith
      calc B x (u j)
        _ = B (c • u i + xperp) (u j) := by simp [xperp]
        _ = c * B (u i) (u j) + B xperp (u j) := by rw [hB_add_left, hB_smul_left]
        _ = B (u i) (u j) * ⟪u i, x⟫ := by rw [hB_perp, add_zero, mul_comm]
    have hB_right_eq : ∀ y : E, B (u i) y = B (u i) (u j) * ⟪u j, y⟫ := fun y ↦ by
      let c := ⟪u j, y⟫
      let yperp := y - c • u j
      have hperp_inner : ⟪u j, yperp⟫ = 0 := by
        simp [yperp, c, inner_sub_right, inner_smul_right, huj_norm]
      have hperp_norm : ∀ t : ℝ, ‖u j + t • yperp‖ ^ 2 = 1 + t ^ 2 * ‖yperp‖ ^ 2 := fun t ↦ by
        rw [norm_add_sq_real, huj_norm, real_inner_smul_right, hperp_inner, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hB_perp : B (u i) yperp = 0 := by
        refine eq_zero_of_two_mul_le_sq hB_ne (d := ‖T‖ ^ 2 * ‖yperp‖ ^ 2 - B (u i) yperp ^ 2)
          fun t ↦ ?_
        have h1 := hB_norm (u i) (u j + t • yperp)
        rw [hui_norm, mul_one] at h1
        have hsq : |B (u i) (u j + t • yperp)| ^ 2 ≤ (‖T‖ * ‖u j + t • yperp‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, hperp_norm, hB_add_right, hB_smul_right] at hsq
        have hTsq : B (u i) (u j) ^ 2 = ‖T‖ ^ 2 := by rw [← sq_abs, hu_self, hu_norm]
        linarith
      calc B (u i) y
        _ = B (u i) (c • u j + yperp) := by simp [yperp]
        _ = c * B (u i) (u j) + B (u i) yperp := by rw [hB_add_right, hB_smul_right]
        _ = B (u i) (u j) * ⟪u j, y⟫ := by rw [hB_perp, add_zero, mul_comm]
    have hB_diag_ij : B (u i) (u i) = T u * ⟪u i, u j⟫ ∧ B (u j) (u j) = T u * ⟪u i, u j⟫ := by
      refine ⟨?_, ?_⟩
      · rw [hB_right_eq (u i), hu_self, real_inner_comm]
      · rw [hB_left_eq (u j), hu_self]
    let R : E := ∑ r ∈ (Finset.univ.erase j).erase i, u r
    have hsum_u : ∑ r : Fin k, u r = R + (u i + u j) := by
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
      have hj_mem : j ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ u hj_mem,
        ← Finset.add_sum_erase (Finset.univ.erase j) u hi_mem]
      change u j + (u i + R) = R + (u i + u j)
      abel
    have hsum_repl : ∀ w : E,
        ∑ r : Fin k, Function.update (Function.update u i w) j w r = R + (2 : ℝ) • w := fun w ↦ by
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
      have hj_mem : j ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hj_mem,
        ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
      have hR : ∑ r ∈ (Finset.univ.erase j).erase i,
          Function.update (Function.update u i w) j w r = R := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Function.update_of_ne hrj, Function.update_of_ne hri]
      rw [hR]
      simp [Function.update_of_ne hij, two_smul]
      abel
    by_cases hsum0 : u i + u j = 0
    · have hinner_neg : ⟪u i, u j⟫ = -1 := by
        have hnorm0 : ‖u i + u j‖ ^ 2 = 0 := by rw [hsum0, norm_zero, sq, mul_zero]
        rw [norm_add_sq_real, hui_norm, huj_norm] at hnorm0
        linarith
      have hM_ui : Function.update (Function.update u i (u i)) j (u i) ∈ M := by
        refine ⟨mem_closedBall_of_forall_norm_le_one fun r ↦ ?_, ?_⟩
        · by_cases hrj : r = j
          · subst hrj; simp [hui_norm]
          · by_cases hri : r = i
            · subst hri; simp [hrj, hui_norm]
            · simp [hrj, norm_le_one_of_mem_closedBall huK r]
        · change |B (u i) (u i)| = ‖T‖
          rw [hB_diag_ij.1, hinner_neg, mul_neg_one, abs_neg, hu_norm]
      have hM_uj : Function.update (Function.update u i (u j)) j (u j) ∈ M := by
        refine ⟨mem_closedBall_of_forall_norm_le_one fun r ↦ ?_, ?_⟩
        · by_cases hrj : r = j
          · subst hrj; simp [huj_norm]
          · by_cases hri : r = i
            · subst hri; simp [hrj, huj_norm]
            · simp [hrj, hri, norm_le_one_of_mem_closedBall huK r]
        · change |B (u j) (u j)| = ‖T‖
          rw [hB_diag_ij.2, hinner_neg, mul_neg_one, abs_neg, hu_norm]
      have h1 : Φ (Function.update (Function.update u i (u i)) j (u i)) ≤ Φ u := hu_max hM_ui
      have h2 : Φ (Function.update (Function.update u i (u j)) j (u j)) ≤ Φ u := hu_max hM_uj
      have huj_neg : u j = -u i := eq_neg_of_add_eq_zero_right hsum0
      have hPhi_u : Φ u = ‖R‖ ^ 2 := by simp [Φ, hsum_u, hsum0]
      have hPhi_1 : Φ (Function.update (Function.update u i (u i)) j (u i)) =
          ‖R‖ ^ 2 + 4 * ⟪R, u i⟫ + 4 := by
        simp only [Φ, hsum_repl, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hui_norm, mul_one,
          real_inner_smul_right]
        ring
      have hPhi_2 : Φ (Function.update (Function.update u i (u j)) j (u j)) =
          ‖R‖ ^ 2 - 4 * ⟪R, u i⟫ + 4 := by
        simp only [Φ, hsum_repl, huj_neg, smul_neg, ← sub_eq_add_neg, norm_sub_sq_real,
          norm_smul, Real.norm_eq_abs, hui_norm, mul_one, real_inner_smul_right]
        ring
      linarith
    · let z : E := u i + u j
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hsum0
      have hz_lt : ‖z‖ < 2 := by
        have hpara : ‖u i + u j‖ ^ 2 + ‖u i - u j‖ ^ 2 = 2 * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) :=
          parallelogram_law_with_norm ℝ (u i) (u j)
        have hdiff_pos : 0 < ‖u i - u j‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ij))
        rw [hui_norm, huj_norm] at hpara
        have hsq_lt : ‖z‖ ^ 2 < 2 ^ 2 := by dsimp only [z]; linarith
        nlinarith [norm_nonneg z]
      let w : E := ‖z‖⁻¹ • z
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hz_pos.ne']
      have hB_ww : B w w = T u := by
        have hzz : ‖z‖ ^ 2 = 2 + 2 * ⟪u i, u j⟫ := by
          simp only [z, norm_add_sq_real, hui_norm, huj_norm]; ring
        have hBzz : B z z = T u * ‖z‖ ^ 2 := by
          dsimp only [z]
          rw [hB_add_left, hB_add_right, hB_add_right, hB_symm (u j) (u i), hu_self,
            hB_diag_ij.1, hB_diag_ij.2, hzz]
          ring
        dsimp only [w]
        rw [hB_smul_left, hB_smul_right, hBzz]
        field_simp [hz_pos.ne']
      have hM_plus : Function.update (Function.update u i w) j w ∈ M := by
        refine ⟨mem_closedBall_of_forall_norm_le_one fun r ↦ ?_, ?_⟩
        · by_cases hrj : r = j
          · subst hrj; simp [hw_norm]
          · by_cases hri : r = i
            · subst hri; simp [hrj, hw_norm]
            · simp [hrj, hri, norm_le_one_of_mem_closedBall huK r]
        · change |B w w| = ‖T‖
          rw [hB_ww, hu_norm]
      have hM_minus : Function.update (Function.update u i (-w)) j (-w) ∈ M := by
        refine ⟨mem_closedBall_of_forall_norm_le_one fun r ↦ ?_, ?_⟩
        · by_cases hrj : r = j
          · subst hrj; simp [hw_norm]
          · by_cases hri : r = i
            · subst hri; simp [hrj, hw_norm]
            · simp [hrj, hri, norm_le_one_of_mem_closedBall huK r]
        · change |B (-w) (-w)| = ‖T‖
          have hneg : B (-w) (-w) = B w w := by
            rw [show -w = (-1 : ℝ) • w by simp, hB_smul_left, hB_smul_right]; ring
          rw [hneg, hB_ww, hu_norm]
      have h1 : Φ (Function.update (Function.update u i w) j w) ≤ Φ u := hu_max hM_plus
      have h2 : Φ (Function.update (Function.update u i (-w)) j (-w)) ≤ Φ u := hu_max hM_minus
      let c : ℝ := 2 / ‖z‖
      have hc_gt : 1 < c := (one_lt_div hz_pos).mpr hz_lt
      have h2w : (2 : ℝ) • w = c • z := by
        simp only [w, c, smul_smul, div_eq_mul_inv]
      have hPhi_u : Φ u = ‖R‖ ^ 2 + 2 * ⟪R, z⟫ + ‖z‖ ^ 2 := by
        simp only [Φ, hsum_u, show u i + u j = z from rfl, norm_add_sq_real]
      have hPhi_p : Φ (Function.update (Function.update u i w) j w) =
          ‖R‖ ^ 2 + 2 * c * ⟪R, z⟫ + c ^ 2 * ‖z‖ ^ 2 := by
        simp only [Φ, hsum_repl, h2w, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (zero_lt_one.trans hc_gt).le]
        ring
      have hPhi_m : Φ (Function.update (Function.update u i (-w)) j (-w)) =
          ‖R‖ ^ 2 - 2 * c * ⟪R, z⟫ + c ^ 2 * ‖z‖ ^ 2 := by
        simp only [Φ, hsum_repl, smul_neg, ← sub_eq_add_neg, h2w, norm_sub_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hc_gt).le]
        ring
      have hc_sq_gt : 1 < c ^ 2 := by nlinarith
      have hc_sq : ‖z‖ ^ 2 < c ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_pos_of_pos hz_pos]
      rcases le_or_gt 0 ⟪R, z⟫ with hRz | hRz
      · have hlin : 2 * ⟪R, z⟫ ≤ 2 * c * ⟪R, z⟫ := by nlinarith
        linarith
      · have hlin : 2 * ⟪R, z⟫ < -2 * c * ⟪R, z⟫ := by nlinarith
        linarith
  obtain ⟨x, rfl⟩ := hu_diag
  obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
  have hx1 : x ∈ closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_closedBall huK i₀)
  rw [← hu_norm]
  exact abs_evalDiag_le_iSup_closedBall T hx1

/-- **Waterhouse (1990), Theorem 1 (unit-ball form)**: on any proper (in particular
finite-dimensional) real inner product space `E`, the operator norm of a symmetric continuous
`k`-multilinear form `T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ` equals the supremum
of `|T(x, …, x)|` over `Metric.closedBall (0 : E) 1`. -/
theorem opNorm_eq_iSup_closedBall_evalDiag {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (hT : T.toMultilinearMap.IsSymmetric) :
    ‖T‖ = ⨆ x ∈ closedBall (0 : E) 1, |T.toMultilinearMap.evalDiag x| := by
  refine le_antisymm (opNorm_le_of_isSymmetric_waterhouse T hT) ?_
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x ∈ closedBall (0 : E) 1
  · rw [ciSup_pos hx]
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    calc |T.toMultilinearMap.evalDiag x|
      _ = ‖T fun _ ↦ x‖ := rfl
      _ ≤ ‖T‖ * ∏ _i : Fin k, ‖x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (prod_norm_le_one fun _ ↦ hx1) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  · rw [ciSup_neg hx, Real.sSup_empty]
    exact norm_nonneg T

/-- **Waterhouse (1990), Theorem 1 (unit-sphere form)**: when `1 ≤ k` and `E` is nontrivial, the
operator norm of a symmetric continuous `k`-multilinear form equals the supremum of
`|T(x, …, x)|` over `Metric.sphere (0 : E) 1`. -/
theorem opNorm_eq_iSup_sphere_evalDiag [Nontrivial E] {k : ℕ} (hk : 1 ≤ k)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (hT : T.toMultilinearMap.IsSymmetric) :
    ‖T‖ = ⨆ x ∈ sphere (0 : E) 1, |T.toMultilinearMap.evalDiag x| := by
  refine le_antisymm ?_ ?_
  · rw [opNorm_eq_iSup_closedBall_evalDiag T hT]
    obtain ⟨x₀, hx₀⟩ :=
      (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
    refine ciSup_le fun x ↦ ?_
    by_cases hx : x ∈ closedBall (0 : E) 1
    · rw [ciSup_pos hx]
      by_cases hx0 : x = 0
      · subst hx0
        rw [T.toMultilinearMap.evalDiag_zero_of_pos hk, abs_zero]
        exact le_trans (abs_nonneg _) (abs_evalDiag_le_iSup_sphere T hx₀)
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
        let y : E := ‖x‖⁻¹ • x
        have hy : y ∈ sphere (0 : E) 1 := by
          simp [y, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        have hdiag : T.toMultilinearMap.evalDiag x = ‖x‖ ^ k * T.toMultilinearMap.evalDiag y := by
          have hx_eq : x = ‖x‖ • y := by simp [y, smul_smul, mul_inv_cancel₀ hx_pos.ne']
          conv_lhs => rw [hx_eq]
          simpa using T.toMultilinearMap.evalDiag_smul_arg_fin ‖x‖ y
        rw [hdiag, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le k)]
        calc ‖x‖ ^ k * |T.toMultilinearMap.evalDiag y|
          _ ≤ 1 * |T.toMultilinearMap.evalDiag y| :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hx_pos.le hx_le) (abs_nonneg _)
          _ = |T.toMultilinearMap.evalDiag y| := one_mul _
          _ ≤ ⨆ z ∈ sphere (0 : E) 1, |T.toMultilinearMap.evalDiag z| :=
              abs_evalDiag_le_iSup_sphere T hy
    · rw [ciSup_neg hx, Real.sSup_empty]
      exact le_trans (abs_nonneg _) (abs_evalDiag_le_iSup_sphere T hx₀)
  · refine ciSup_le fun x ↦ ?_
    by_cases hx : x ∈ sphere (0 : E) 1
    · rw [ciSup_pos hx]
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      calc |T.toMultilinearMap.evalDiag x|
        _ = ‖T fun _ ↦ x‖ := rfl
        _ ≤ ‖T‖ * ∏ _i : Fin k, ‖x‖ := T.le_opNorm _
        _ = ‖T‖ := by simp [hx1]
    · rw [ciSup_neg hx, Real.sSup_empty]
      exact norm_nonneg T

/-- Pointwise bound of a symmetric continuous `k`-multilinear form by the unit-ball diagonal
supremum. -/
theorem abs_apply_le_iSup_closedBall_evalDiag {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (hT : T.toMultilinearMap.IsSymmetric) (v : Fin k → E) :
    |T v| ≤ (⨆ x ∈ closedBall (0 : E) 1, |T.toMultilinearMap.evalDiag x|) *
      ∏ i : Fin k, ‖v i‖ := by
  rw [← opNorm_eq_iSup_closedBall_evalDiag T hT]
  exact T.le_opNorm v

/-- Pointwise bound of a symmetric continuous `k`-multilinear form (`1 ≤ k`, `[Nontrivial E]`) by
the unit-sphere diagonal supremum. -/
theorem abs_apply_le_iSup_sphere_evalDiag [Nontrivial E] {k : ℕ} (hk : 1 ≤ k)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (hT : T.toMultilinearMap.IsSymmetric) (v : Fin k → E) :
    |T v| ≤ (⨆ x ∈ sphere (0 : E) 1, |T.toMultilinearMap.evalDiag x|) *
      ∏ i : Fin k, ‖v i‖ := by
  rw [← opNorm_eq_iSup_sphere_evalDiag hk T hT]
  exact T.le_opNorm v

end Waterhouse

section Witnesses

private lemma norm_finTwo_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Symmetric continuous bilinear form `(u, v) ↦ u₀ v₁ + u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def symBilinearFinTwo :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
    ![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (1 : Fin 2)] +
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
    ![EuclideanSpace.proj (1 : Fin 2), EuclideanSpace.proj (0 : Fin 2)]

lemma symBilinearFinTwo_def :
    symBilinearFinTwo =
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
        ![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (1 : Fin 2)] +
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
        ![EuclideanSpace.proj (1 : Fin 2), EuclideanSpace.proj (0 : Fin 2)] := rfl

@[simp, grind =]
lemma symBilinearFinTwo_apply (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    symBilinearFinTwo u = u 0 0 * u 1 1 + u 0 1 * u 1 0 := by
  simp only [symBilinearFinTwo_def, add_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
  rfl

/-- `symBilinearFinTwo` is symmetric. -/
theorem isSymmetric_symBilinearFinTwo : symBilinearFinTwo.toMultilinearMap.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ u
  fin_cases σ
  · rfl
  · change symBilinearFinTwo (u ∘ Equiv.swap 0 1) = symBilinearFinTwo u
    simp only [symBilinearFinTwo_apply, Function.comp_apply]
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
    have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
    rw [h0, h1]
    ring

/-- The operator norm and diagonal unit-sphere supremum of `symBilinearFinTwo` both equal `1`. -/
theorem opNorm_symBilinearFinTwo_eq_one :
    ‖symBilinearFinTwo‖ = 1 ∧
      (⨆ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |symBilinearFinTwo.toMultilinearMap.evalDiag x|) = 1 := by
  have hnorm_le : ‖symBilinearFinTwo‖ ≤ 1 := by
    refine symBilinearFinTwo.opNorm_le_bound zero_le_one fun u ↦ ?_
    rw [one_mul, Fin.prod_univ_two]
    change |symBilinearFinTwo u| ≤ ‖u 0‖ * ‖u 1‖
    rw [symBilinearFinTwo_apply]
    have hcs : |u 0 0 * u 1 1 + u 0 1 * u 1 0| ^ 2 ≤
        (u 0 0 ^ 2 + u 0 1 ^ 2) * (u 1 0 ^ 2 + u 1 1 ^ 2) := by
      rw [sq_abs]
      nlinarith [sq_nonneg (u 0 0 * u 1 0 - u 0 1 * u 1 1)]
    have hrhs : ‖u 0‖ ^ 2 * ‖u 1‖ ^ 2 =
        (u 0 0 ^ 2 + u 0 1 ^ 2) * (u 1 0 ^ 2 + u 1 1 ^ 2) := by
      rw [norm_finTwo_eq_sqrt, norm_finTwo_eq_sqrt, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    have hsq : |u 0 0 * u 1 1 + u 0 1 * u 1 0| ^ 2 ≤ (‖u 0‖ * ‖u 1‖) ^ 2 := by
      rw [mul_pow, hrhs]; exact hcs
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  have hd_sphere : d ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_finTwo_eq_sqrt]
    simp [d, one_div, Real.sq_sqrt zero_le_two]
    norm_num
  have hd_val : |symBilinearFinTwo.toMultilinearMap.evalDiag d| = 1 := by
    rw [MultilinearMap.evalDiag_apply]
    change |symBilinearFinTwo fun _ ↦ d| = 1
    rw [symBilinearFinTwo_apply]
    change |(1 / √2) * (1 / √2) + (1 / √2) * (1 / √2)| = 1
    rw [show (1 / √2) * (1 / √2) + (1 / √2) * (1 / √2) = 2 / (√2 * √2) by ring,
      Real.mul_self_sqrt zero_le_two]
    norm_num
  have hnorm_ge : 1 ≤ ‖symBilinearFinTwo‖ := by
    have hle := symBilinearFinTwo.le_opNorm (fun _ : Fin 2 ↦ d)
    have hd_norm : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hd_sphere
    change |symBilinearFinTwo.toMultilinearMap.evalDiag d| ≤ ‖symBilinearFinTwo‖ * ∏ _i : Fin 2, ‖d‖
      at hle
    rw [hd_val, hd_norm, Finset.prod_const_one, mul_one] at hle
    exact hle
  have hnorm : ‖symBilinearFinTwo‖ = 1 := le_antisymm hnorm_le hnorm_ge
  refine ⟨hnorm, ?_⟩
  rw [← opNorm_eq_iSup_sphere_evalDiag (by omega) symBilinearFinTwo isSymmetric_symBilinearFinTwo]
  exact hnorm

/-- Counterexample showing symmetry is necessary: the asymmetric bilinear form `(u, v) ↦ u₀ v₁`
on `EuclideanSpace ℝ (Fin 2)` has operator norm `1`, strictly exceeding its diagonal unit-ball
supremum `1 / 2`. -/
theorem exists_nonSymmetric_opNorm_gt_iSup_evalDiag :
    ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ,
      ¬T.toMultilinearMap.IsSymmetric ∧
        ‖T‖ = 1 ∧
        (⨆ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |T.toMultilinearMap.evalDiag x|) ≤
          1 / 2 := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
      ![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (1 : Fin 2)]
  have hT_app : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 2), T u = u 0 0 * u 1 1 := fun u ↦ by
    simp only [T, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one]
    rfl
  have hnot : ¬T.toMultilinearMap.IsSymmetric := by
    intro hsym
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h01 : T (![e0, e1] ∘ Equiv.swap 0 1) = T ![e0, e1] :=
      hsym.apply_comp (Equiv.swap 0 1) ![e0, e1]
    have hlhs : T (![e0, e1] ∘ Equiv.swap 0 1) = 0 := by
      rw [hT_app]; simp [e0, e1]
    have hrhs : T ![e0, e1] = 1 := by
      rw [hT_app]; simp [e0, e1]
    linarith
  have hnorm_le : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun u ↦ ?_
    rw [one_mul, Fin.prod_univ_two]
    change |T u| ≤ ‖u 0‖ * ‖u 1‖
    rw [hT_app, abs_mul]
    have h0 : |u 0 0| ≤ ‖u 0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u 0) 0
    have h1 : |u 1 1| ≤ ‖u 1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u 1) 1
    exact mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
  have hnorm_ge : 1 ≤ ‖T‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he0 : ‖e0‖ = 1 := by rw [norm_finTwo_eq_sqrt]; simp [e0]
    have he1 : ‖e1‖ = 1 := by rw [norm_finTwo_eq_sqrt]; simp [e1]
    have hle := T.le_opNorm ![e0, e1]
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    have hv : T ![e0, e1] = 1 := by rw [hT_app]; simp [e0, e1]
    change |T ![e0, e1]| ≤ ‖T‖ * (‖e0‖ * ‖e1‖) at hle
    rw [hv, abs_one, he0, he1, mul_one, mul_one] at hle
    exact hle
  refine ⟨T, hnot, le_antisymm hnorm_le hnorm_ge, ?_⟩
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  · rw [ciSup_pos hx]
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      have hn : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rwa [norm_finTwo_eq_sqrt, Real.sq_sqrt (by positivity)] at hn
    rw [MultilinearMap.evalDiag_apply]
    change |T fun _ ↦ x| ≤ 1 / 2
    rw [hT_app]
    have h2 : 2 * |x 0 * x 1| ≤ x 0 ^ 2 + x 1 ^ 2 := by
      rw [abs_mul]
      have h' : 0 ≤ (|x 0| - |x 1|) ^ 2 := sq_nonneg _
      linarith [sq_abs (x 0), sq_abs (x 1)]
    linarith
  · rw [ciSup_neg hx, Real.sSup_empty]
    norm_num

end Witnesses

end ContinuousMultilinearMap
