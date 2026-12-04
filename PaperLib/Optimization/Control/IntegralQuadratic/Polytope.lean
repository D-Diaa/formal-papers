module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.RCLike.Basic

/-!
# Polytopic Matrix Intervals and Affine LMI Vertex Reduction

Entrywise matrix interval polytopes $\mathcal{G}_m^n(a, b) = \{M \in \mathbb{R}^{m \times n} \mid
a_{ij} \le M_{ij} \le b_{ij}\}$, their extreme-point vertex sets
$\mathcal{V}_{\mathcal{G}_m^n(a, b)}$, the multilinear convex-hull characterization
$\mathcal{G}_m^n(a, b) = \mathrm{conv}(\mathcal{V})$, and exact finite vertex reduction for
affine Linear Matrix Inequalities (LMIs).

## Main definitions

- `PaperLib.Matrix.MatrixBox`: entrywise matrix interval $\mathcal{G}_m^n$ with `Membership`
  instance.
- `PaperLib.Matrix.MatrixBox.vertices`: vertex set where each entry lies in
  `{box.lower i j, box.upper i j}`.

## Main results

- `PaperLib.Matrix.MatrixBox.convex`: convexity of `{M | M ∈ box}` in `Matrix m n ℝ`.
- `PaperLib.Matrix.MatrixBox.convexHull_vertices_eq`: exact identity
  `convexHull ℝ box.vertices = {M | M ∈ box}` whenever `∀ i j, box.lower i j ≤ box.upper i j`.
- `PaperLib.Matrix.MatrixBox.forall_mem_posSemidef_iff_vertices`,
  `PaperLib.Matrix.MatrixBox.forall_mem_posDef_iff_vertices`,
  `PaperLib.Matrix.MatrixBox.forall_mem_neg_posSemidef_iff_vertices`,
  `PaperLib.Matrix.MatrixBox.forall_mem_neg_posDef_iff_vertices`: necessary and sufficient finite
  vertex reduction for positive semidefinite and negative definite affine matrix inequalities over
  `box : MatrixBox m n`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, doi:10.1201/b15060.
- B. Mansouri, N. Manamanni, K. Guelton, and M. Djemai, *Robust pole placement controller design
  in LMI region for uncertain and disturbed switched systems*, Nonlinear Anal. Hybrid Syst. 2(4),
  1136–1143, 2008, doi:10.1016/j.nahs.2008.09.010.
- L. Lessard, B. Recht, and A. Packard, *Analysis and design of optimization algorithms via
  integral quadratic constraints*, SIAM J. Optim. 26(1), 57–95, 2016, doi:10.1137/15M1009597.
-/

public section

namespace PaperLib.Matrix

open Set _root_.Matrix
open scoped Matrix

section Polytope

variable {m n : Type*}

/-- Entrywise closed matrix interval $\mathcal{G}_m^n(a, b)$ consisting of all real `m × n`
matrices `M` satisfying `box.lower i j ≤ M i j ≤ box.upper i j` for every `(i, j)`. -/
@[ext]
structure MatrixBox (m n : Type*) : Type _ where
  /-- Lower entrywise matrix bound. -/
  lower : _root_.Matrix m n ℝ
  /-- Upper entrywise matrix bound. -/
  upper : _root_.Matrix m n ℝ

instance : Membership (_root_.Matrix m n ℝ) (MatrixBox m n) where
  mem box M := ∀ i j, box.lower i j ≤ M i j ∧ M i j ≤ box.upper i j

theorem mem_matrixBox_def (box : MatrixBox m n) (M : _root_.Matrix m n ℝ) :
    M ∈ box ↔ ∀ i j, box.lower i j ≤ M i j ∧ M i j ≤ box.upper i j := Iff.rfl

@[grind =]
theorem mem_matrixBox_iff (box : MatrixBox m n) (M : _root_.Matrix m n ℝ) :
    M ∈ box ↔ ∀ i j, box.lower i j ≤ M i j ∧ M i j ≤ box.upper i j := Iff.rfl

/-- Convexity of the entrywise matrix interval `{M | M ∈ box}`. -/
theorem MatrixBox.convex (box : MatrixBox m n) :
    Convex ℝ {M : _root_.Matrix m n ℝ | M ∈ box} := by
  intro M₁ hM₁ M₂ hM₂ u v hu hv huv
  rw [Set.mem_ofPred_eq, mem_matrixBox_iff] at hM₁ hM₂ ⊢
  intro i j
  have h1a : box.lower i j ≤ M₁ i j := (hM₁ i j).1
  have h1b : M₁ i j ≤ box.upper i j := (hM₁ i j).2
  have h2a : box.lower i j ≤ M₂ i j := (hM₂ i j).1
  have h2b : M₂ i j ≤ box.upper i j := (hM₂ i j).2
  have ha_eq : u * box.lower i j + v * box.lower i j = box.lower i j := by
    rw [← add_mul, huv, one_mul]
  have hb_eq : u * box.upper i j + v * box.upper i j = box.upper i j := by
    rw [← add_mul, huv, one_mul]
  have hlo : box.lower i j ≤ (u • M₁ + v • M₂) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h1a hu, mul_le_mul_of_nonneg_left h2a hv]
  have hhi : (u • M₁ + v • M₂) i j ≤ box.upper i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h1b hu, mul_le_mul_of_nonneg_left h2b hv]
  exact ⟨hlo, hhi⟩

/-- Extreme-point vertex set $\mathcal{V}_{\mathcal{G}_m^n(a, b)}$ consisting of all `m × n`
matrices whose `(i, j)`-th entry equals either `box.lower i j` or `box.upper i j`. -/
def MatrixBox.vertices (box : MatrixBox m n) : Set (_root_.Matrix m n ℝ) :=
  {V : _root_.Matrix m n ℝ | ∀ i j, V i j = box.lower i j ∨ V i j = box.upper i j}

theorem MatrixBox.vertices_def (box : MatrixBox m n) :
    box.vertices = {V : _root_.Matrix m n ℝ |
      ∀ i j, V i j = box.lower i j ∨ V i j = box.upper i j} := by
  rfl

@[grind =]
theorem MatrixBox.mem_vertices_iff (box : MatrixBox m n) (V : _root_.Matrix m n ℝ) :
    V ∈ box.vertices ↔ ∀ i j, V i j = box.lower i j ∨ V i j = box.upper i j := by
  rfl

/-- Every vertex of `box` lies in `box` whenever `∀ i j, box.lower i j ≤ box.upper i j`. -/
theorem MatrixBox.vertices_subset (box : MatrixBox m n)
    (hab : ∀ i j, box.lower i j ≤ box.upper i j) :
    box.vertices ⊆ {M : _root_.Matrix m n ℝ | M ∈ box} := by
  intro V hV
  rw [Set.mem_ofPred_eq, mem_matrixBox_iff]
  intro i j
  rcases hV i j with h | h
  · rw [h]; exact ⟨le_rfl, hab i j⟩
  · rw [h]; exact ⟨hab i j, le_rfl⟩

private lemma exists_interp_weights {lo hi val : ℝ} (h1 : lo ≤ val) (h2 : val ≤ hi) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * lo + t * hi = val := by
  by_cases h : hi = lo
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    subst h
    linarith
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (le_trans h1 h2) (Ne.symm h))
    refine ⟨(val - lo) / (hi - lo), div_nonneg (sub_nonneg.mpr h1) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp [hpos.ne']; ring

private lemma exists_finset_convex_decomp (box : MatrixBox m n) (M : Matrix m n ℝ)
    (s : Finset (m × n))
    (hs : ∀ e ∈ s, box.lower e.1 e.2 ≤ M e.1 e.2 ∧ M e.1 e.2 ≤ box.upper e.1 e.2) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (V : κ → Matrix m n ℝ),
      (∀ r, 0 ≤ w r) ∧
      (∑ r : κ, w r = 1) ∧
      (∀ r e,
        (e ∈ s → V r e.1 e.2 = box.lower e.1 e.2 ∨ V r e.1 e.2 = box.upper e.1 e.2) ∧
        (e ∉ s → V r e.1 e.2 = M e.1 e.2)) ∧
      (∑ r : κ, w r • V r = M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ M, fun _ ↦ zero_le_one,
        by simp, fun _ e ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty e), fun _ ↦ rfl⟩,
        by simp⟩
  | @insert e₀ s he₀ ih =>
      obtain ⟨κ, _, w, V, hw0, hw1, hV, hsum⟩ := ih fun e he ↦
        hs e (Finset.mem_insert_of_mem he)
      obtain ⟨t, ht0, ht1, ht_eq⟩ :=
        exists_interp_weights (hs e₀ (Finset.mem_insert_self e₀ s)).1
          (hs e₀ (Finset.mem_insert_self e₀ s)).2
      let w' : κ ⊕ κ → ℝ := Sum.elim (fun r ↦ (1 - t) * w r) (fun r ↦ t * w r)
      let setEntry : Matrix m n ℝ → (m × n) → ℝ → Matrix m n ℝ :=
        fun A e val ↦ Matrix.of fun i j ↦ if (i, j) = e then val else A i j
      let V' : κ ⊕ κ → Matrix m n ℝ := Sum.elim
        (fun r ↦ setEntry (V r) e₀ (box.lower e₀.1 e₀.2))
        (fun r ↦ setEntry (V r) e₀ (box.upper e₀.1 e₀.2))
      have hw'0 : ∀ r, 0 ≤ w' r := fun r ↦ by
        rcases r with r | r
        · exact mul_nonneg (sub_nonneg.mpr ht1) (hw0 r)
        · exact mul_nonneg ht0 (hw0 r)
      have hw'1 : ∑ r : κ ⊕ κ, w' r = 1 := by
        rw [Fintype.sum_sum_type]
        simp only [w', Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hw1, mul_one]
        ring
      have hV' : ∀ r e,
          (e ∈ insert e₀ s → V' r e.1 e.2 = box.lower e.1 e.2 ∨ V' r e.1 e.2 = box.upper e.1 e.2) ∧
          (e ∉ insert e₀ s → V' r e.1 e.2 = M e.1 e.2) := by
        intro r e
        rcases r with r | r <;> dsimp [V', setEntry]
        · by_cases he : e = e₀
          · subst he; simp
          · have he' : ¬ ((e.1, e.2) = e₀) := by simpa using he
            simp only [he', ↓reduceIte]
            exact ⟨fun h ↦ (hV r e).1 ((Finset.mem_insert.mp h).resolve_left he),
              fun h ↦ (hV r e).2 (not_or.mp (Finset.mem_insert.not.mp h)).2⟩
        · by_cases he : e = e₀
          · subst he; simp
          · have he' : ¬ ((e.1, e.2) = e₀) := by simpa using he
            simp only [he', ↓reduceIte]
            exact ⟨fun h ↦ (hV r e).1 ((Finset.mem_insert.mp h).resolve_left he),
              fun h ↦ (hV r e).2 (not_or.mp (Finset.mem_insert.not.mp h)).2⟩
      have hsum' : ∑ r : κ ⊕ κ, w' r • V' r = M := by
        ext i j
        rw [Matrix.sum_apply, Fintype.sum_sum_type]
        simp only [Matrix.smul_apply, smul_eq_mul, w', V', Sum.elim_inl, Sum.elim_inr, setEntry,
          Matrix.of_apply]
        by_cases he : (i, j) = e₀
        · have hij1 : i = e₀.1 := congrArg Prod.fst he
          have hij2 : j = e₀.2 := congrArg Prod.snd he
          rw [he]
          simp only [↓reduceIte, hij1, hij2]
          have h1 : (∑ r : κ, (1 - t) * w r * box.lower e₀.1 e₀.2) =
              (1 - t) * box.lower e₀.1 e₀.2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one]
          have h2 : (∑ r : κ, t * w r * box.upper e₀.1 e₀.2) =
              t * box.upper e₀.1 e₀.2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one]
          rw [h1, h2]
          exact ht_eq
        · have hMij : M i j = ∑ r : κ, w r * V r i j := by
            have h0 := congr_arg (fun A : Matrix m n ℝ ↦ A i j) hsum
            simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0.symm
          have hterms :
              (∑ r : κ, (1 - t) * w r * V r i j) + ∑ r : κ, t * w r * V r i j =
                ∑ r : κ, w r * V r i j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          simpa [he] using hterms.trans hMij.symm
      exact ⟨κ ⊕ κ, inferInstance, w', V', hw'0, hw'1, hV', hsum'⟩

private lemma exists_matrixBox_convex_decomp [Finite m] [Finite n]
    (box : MatrixBox m n) {M : Matrix m n ℝ} (hM : M ∈ box) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (V : κ → Matrix m n ℝ),
      (∀ r, 0 ≤ w r) ∧
      (∑ r : κ, w r = 1) ∧
      (∀ r, V r ∈ box.vertices) ∧
      (∑ r : κ, w r • V r = M) := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  obtain ⟨κ, _, w, V, hw0, hw1, hV, hsum⟩ :=
    exists_finset_convex_decomp box M (Finset.univ : Finset (m × n)) fun e _ ↦ hM e.1 e.2
  exact ⟨κ, inferInstance, w, V, hw0, hw1, fun r i j ↦ (hV r (i, j)).1 (Finset.mem_univ _), hsum⟩

private lemma convexHull_finset_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} (S : Set E) (s : Finset κ) (w : κ → ℝ) (V : κ → E)
    (hw0 : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1) (hV : ∀ r ∈ s, V r ∈ S) :
    (∑ r ∈ s, w r • V r) ∈ convexHull ℝ S := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha] at hw1 ⊢
      rcases eq_or_lt_of_le (hw0 a (Finset.mem_insert_self a t)) with ha0 | ha_pos
      · have hw1' : ∑ r ∈ t, w r = 1 := by linarith
        simpa [← ha0] using ih w (fun r hr ↦ hw0 r (Finset.mem_insert_of_mem hr)) hw1'
          (fun r hr ↦ hV r (Finset.mem_insert_of_mem hr))
      · by_cases h1 : w a = 1
        · have hrest0 : ∀ r ∈ t, w r = 0 := fun r hr ↦ by
            by_contra! hr0
            have hle : ∑ x ∈ t, w x ≤ 0 := by linarith
            have hr_nn := hw0 r (Finset.mem_insert_of_mem hr)
            have hrest_nn : 0 ≤ ∑ x ∈ t.erase r, w x :=
              Finset.sum_nonneg fun x hx ↦
                hw0 x (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx))
            rw [← Finset.add_sum_erase _ _ hr] at hle
            linarith [lt_of_le_of_ne hr_nn (Ne.symm hr0)]
          have hsum0 : ∑ r ∈ t, w r • V r = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by simp [hrest0 r hr]
          rw [h1, one_smul, hsum0, add_zero]
          exact subset_convexHull ℝ S (hV a (Finset.mem_insert_self a t))
        · have hlt1 : w a < 1 := lt_of_le_of_ne
            (by linarith [Finset.sum_nonneg fun r hr ↦ hw0 r (Finset.mem_insert_of_mem hr)]) h1
          have hrem_pos : 0 < 1 - w a := sub_pos.mpr hlt1
          let w' : κ → ℝ := fun r ↦ w r / (1 - w a)
          have hw'0 : ∀ r ∈ t, 0 ≤ w' r := fun r hr ↦
            div_nonneg (hw0 r (Finset.mem_insert_of_mem hr)) hrem_pos.le
          have hw'1 : ∑ r ∈ t, w' r = 1 := by
            simp only [w', div_eq_mul_inv, ← Finset.sum_mul]
            rw [← div_eq_mul_inv, div_eq_one_iff_eq hrem_pos.ne']
            linarith
          have ih_mem := ih w' hw'0 hw'1 (fun r hr ↦ hV r (Finset.mem_insert_of_mem hr))
          have hcomb : w a • V a + ∑ r ∈ t, w r • V r =
              w a • V a + (1 - w a) • ∑ r ∈ t, w' r • V r := by
            rw [Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_smul, mul_div_cancel₀ _ hrem_pos.ne']
          rw [hcomb]
          exact convex_convexHull ℝ S (subset_convexHull ℝ S (hV a (Finset.mem_insert_self a t)))
            ih_mem ha_pos.le hrem_pos.le (add_sub_cancel (w a) 1)

/-- **Multilinear convex-hull characterization of `MatrixBox`**: when
`∀ i j, box.lower i j ≤ box.upper i j`, the convex hull of `box.vertices` equals `{M | M ∈ box}`. -/
theorem MatrixBox.convexHull_vertices_eq [Finite m] [Finite n]
    (box : MatrixBox m n) (hab : ∀ i j, box.lower i j ≤ box.upper i j) :
    convexHull ℝ box.vertices = {M : Matrix m n ℝ | M ∈ box} := by
  refine le_antisymm (convexHull_min (box.vertices_subset hab) box.convex) ?_
  intro M hM
  obtain ⟨κ, _, w, V, hw0, hw1, hV, hsum⟩ := exists_matrixBox_convex_decomp box hM
  rw [← hsum]
  exact convexHull_finset_sum box.vertices Finset.univ w V
    (fun r _ ↦ hw0 r) hw1 (fun r _ ↦ hV r)

section AffineLMI

variable {k : Type*}

private lemma posSemidef_smul [Finite k] {A : Matrix k k ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  cases nonempty_fintype k
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    have hsym : A j i = A i j := by simpa using hA.1.apply i j
    rw [hsym]
  · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_nonneg hc (hA.2 x)

private lemma posSemidef_finset_sum {κ : Type*} (s : Finset κ) (g : κ → Matrix k k ℝ)
    (hg : ∀ r ∈ s, (g r).PosSemidef) : (∑ r ∈ s, g r).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a t)).add
        (ih fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))

private lemma affineMap_sum_smul {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {κ : Type*} [Fintype κ]
    (F : E₁ →ᵃ[ℝ] E₂) (w : κ → ℝ) (V : κ → E₁) (hw : ∑ r : κ, w r = 1) :
    F (∑ r : κ, w r • V r) = ∑ r : κ, w r • F (V r) := by
  have hdecomp : ∀ x : E₁, F x = F.linear x + F 0 := fun x ↦ by
    have hv := F.map_vadd (p := 0) x
    simp only [vadd_eq_add, add_zero] at hv
    exact hv
  rw [hdecomp (∑ r : κ, w r • V r), map_sum]
  simp_rw [map_smul]
  rw [← one_smul ℝ (F 0), ← hw, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_add, ← hdecomp (V r)]

/-- **Affine LMI Vertex Reduction (Positive Semidefinite)**: an affine map
`F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ` is positive semidefinite on all of `box` iff it is
positive semidefinite on the finite vertex set `box.vertices`. -/
theorem MatrixBox.forall_mem_posSemidef_iff_vertices [Finite k] [Finite m] [Finite n]
    (box : MatrixBox m n) (hab : ∀ i j, box.lower i j ≤ box.upper i j)
    (F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ) :
    (∀ M ∈ box, (F M).PosSemidef) ↔ (∀ V ∈ box.vertices, (F V).PosSemidef) := by
  cases nonempty_fintype k
  refine ⟨fun h V hV ↦ h V (box.vertices_subset hab hV), fun hV M hM ↦ ?_⟩
  obtain ⟨κ, _, w, V, hw0, hw1, hVmem, hsum⟩ := exists_matrixBox_convex_decomp box hM
  rw [← hsum, affineMap_sum_smul F w V hw1]
  exact posSemidef_finset_sum Finset.univ _ fun r _ ↦ posSemidef_smul (hV (V r) (hVmem r)) (hw0 r)

/-- **Affine LMI Vertex Reduction (Negative Definite)**: an affine map
`F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ` satisfies `(-F M).PosDef` for all `M ∈ box` iff it satisfies
`(-F V).PosDef` for all extreme-point vertices `V ∈ box.vertices`. -/
theorem MatrixBox.forall_mem_neg_posDef_iff_vertices [Finite k] [Finite m] [Finite n]
    (box : MatrixBox m n) (hab : ∀ i j, box.lower i j ≤ box.upper i j)
    (F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ) :
    (∀ M ∈ box, (-F M).PosDef) ↔ (∀ V ∈ box.vertices, (-F V).PosDef) := by
  cases nonempty_fintype k
  classical
  refine ⟨fun h V hV ↦ h V (box.vertices_subset hab hV), fun hV M hM ↦ ?_⟩
  obtain ⟨κ, _, w, V, hw0, hw1, hVmem, hsum⟩ := exists_matrixBox_convex_decomp box hM
  have hmap : -F M = ∑ r : κ, w r • (-F (V r)) := by
    rw [← hsum, affineMap_sum_smul F w V hw1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (smul_neg (w r) (F (V r))).symm
  have hex_pos : ∃ r₀ : κ, 0 < w r₀ := by
    by_contra! hle
    have hsum0 : ∑ r : κ, w r ≤ 0 := Finset.sum_nonpos fun r _ ↦ hle r
    linarith
  obtain ⟨r₀, hwt₀⟩ := hex_pos
  have hherm : (-F M).IsHermitian := by
    rw [hmap]
    exact Matrix.PosSemidef.isHermitian <| posSemidef_finset_sum Finset.univ _ fun r _ ↦
      posSemidef_smul (hV (V r) (hVmem r)).posSemidef (hw0 r)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  rw [hmap]
  have hsum_all : star x ⬝ᵥ (∑ r : κ, w r • (-F (V r))) *ᵥ x =
      ∑ r : κ, w r * (star x ⬝ᵥ (-F (V r)) *ᵥ x) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdecomp : (∑ r : κ, w r * (star x ⬝ᵥ (-F (V r)) *ᵥ x)) =
      w r₀ * (star x ⬝ᵥ (-F (V r₀)) *ᵥ x) +
        ∑ r ∈ (Finset.univ : Finset κ).erase r₀, w r * (star x ⬝ᵥ (-F (V r)) *ᵥ x) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
  rw [hsum_all, hdecomp]
  have hterm₀ : 0 < w r₀ * (star x ⬝ᵥ (-F (V r₀)) *ᵥ x) :=
    mul_pos hwt₀ ((hV (V r₀) (hVmem r₀)).dotProduct_mulVec_pos hx)
  have hrest : 0 ≤ ∑ r ∈ (Finset.univ : Finset κ).erase r₀,
      w r * (star x ⬝ᵥ (-F (V r)) *ᵥ x) :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hw0 r) ((hV (V r) (hVmem r)).posSemidef.dotProduct_mulVec_nonneg x)
  linarith

/-- **Affine LMI Vertex Reduction (Negative Semidefinite)**: `(-F M).PosSemidef` holds for all
`M ∈ box` iff it holds for all extreme-point vertices `V ∈ box.vertices`. -/
theorem MatrixBox.forall_mem_neg_posSemidef_iff_vertices [Finite k] [Finite m] [Finite n]
    (box : MatrixBox m n) (hab : ∀ i j, box.lower i j ≤ box.upper i j)
    (F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ) :
    (∀ M ∈ box, (-F M).PosSemidef) ↔ (∀ V ∈ box.vertices, (-F V).PosSemidef) :=
  box.forall_mem_posSemidef_iff_vertices hab (-F)

/-- **Affine LMI Vertex Reduction (Positive Definite)**: `(F M).PosDef` holds for all `M ∈ box`
iff it holds for all extreme-point vertices `V ∈ box.vertices`. -/
theorem MatrixBox.forall_mem_posDef_iff_vertices [Finite k] [Finite m] [Finite n]
    (box : MatrixBox m n) (hab : ∀ i j, box.lower i j ≤ box.upper i j)
    (F : Matrix m n ℝ →ᵃ[ℝ] Matrix k k ℝ) :
    (∀ M ∈ box, (F M).PosDef) ↔ (∀ V ∈ box.vertices, (F V).PosDef) := by
  simpa using box.forall_mem_neg_posDef_iff_vertices hab (-F)

end AffineLMI

end Polytope

end PaperLib.Matrix
