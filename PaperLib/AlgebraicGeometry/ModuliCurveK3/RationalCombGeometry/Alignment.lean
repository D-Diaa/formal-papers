module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.VeroneseQuadric

import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.MatrixRank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Embedded Nodal Rational Combs and Coordinate Alignment

Defines the derivative `veroneseDeriv` of the degree-`r` Veronese curve, the structure
`RationalComb k r s` of an aligned embedded nodal rational comb `C₀ = R₀ ∪ R₁ ∪ ⋯ ∪ R_s ⊂ ℙʳ_k`
with maximal quadric rank, its quadric kernel `RationalComb.quadricKer`, and the `GL_{r+1}(k)`
coordinate-alignment theorem `exists_aligned_rationalComb` aligning `X₀` and `Xᵣ` away from all
nodes, points at infinity, and common zeros on every component over any infinite field.

## Main declarations

* `AlgebraicGeometry.veroneseDeriv`, `AlgebraicGeometry.veroneseDeriv_apply`: derivative of
  `veroneseHom r 1 z` with respect to `z`.
* `AlgebraicGeometry.RationalComb`: aligned nodal rational comb in `ℙʳ_k` with transverse nodes,
  disjoint teeth, basepoint-free projection `[X₀ : Xᵣ]`, and maximal quadric rank.
* `AlgebraicGeometry.RationalComb.quadricKer`, `AlgebraicGeometry.RationalComb.mem_quadricKer_iff`:
  subspace of quadrics vanishing on every component of a `RationalComb`.
* `AlgebraicGeometry.exists_aligned_rationalComb`: over any infinite field and `2 ≤ r`, any
  unaligned nodal rational comb can be aligned by `A ∈ GL_{r+1}(k)` to form a `RationalComb`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section RationalCombDef

/-- Derivative of `veroneseHom r 1 z` with respect to `z`: entry `j` is `j * z^(j - 1)`. -/
def veroneseDeriv {R : Type*} [CommSemiring R] (r : ℕ) (z : R) : Fin (r + 1) → R :=
  fun j ↦ (j.val : R) * z ^ (j.val - 1)

/-- Entry `j` of the Veronese derivative `veroneseDeriv r z` is `j * z ^ (j - 1)`. -/
@[simp]
theorem veroneseDeriv_apply {R : Type*} [CommSemiring R] (r : ℕ) (z : R) (j : Fin (r + 1)) :
    veroneseDeriv r z j = (j.val : R) * z ^ (j.val - 1) :=
  rfl

/-- An embedded nodal rational comb `C₀ = R₀ ∪ R₁ ∪ ⋯ ∪ R_s ⊂ ℙʳ_k` in aligned coordinates,
having exact transverse nodes between spine `comp 0` and teeth `comp i.succ`, pairwise disjoint
teeth, basepoint-free projection `[X₀ : Xᵣ] : C₀ → ℙ¹`, and maximal quadric rank. -/
structure RationalComb (k : Type*) [Field k] (r s : ℕ) where
  /-- Invertible matrices defining the `s + 1` rational normal curves (`0` = spine,
  `i.succ` = `i`-th tooth). -/
  comp : Fin (s + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) k
  /-- Every component matrix `comp α` is invertible (nonzero determinant). -/
  comp_det_ne_zero : ∀ α, (comp α).det ≠ 0
  /-- Spine parameters `(1, spinePt i m)` of the `s * (r + 2)` nodes on `R₀`. -/
  spinePt : Fin s → Fin (r + 2) → k
  /-- All `s * (r + 2)` spine node parameters are pairwise distinct. -/
  spinePt_injective : Function.Injective (fun p : Fin s × Fin (r + 2) ↦ spinePt p.1 p.2)
  /-- Tooth parameters `(1, toothPt i m)` of the `r + 2` nodes on `R_{i+1}`. -/
  toothPt : Fin s → Fin (r + 2) → k
  /-- For each tooth `i`, the `r + 2` tooth node parameters are pairwise distinct. -/
  toothPt_injective : ∀ i, Function.Injective (toothPt i)
  /-- Each tooth `i` meets the spine at `(1, spinePt i m)` via its parameter `(1, toothPt i m)`. -/
  hits_node : ∀ (i : Fin s) (m : Fin (r + 2)),
    ∃ c : k, c ≠ 0 ∧
      (comp i.succ).mulVec (veroneseHom r 1 (toothPt i m)) =
        c • (comp 0).mulVec (veroneseHom r 1 (spinePt i m))
  /-- Each tooth `i` intersects the spine exclusively at its `r + 2` prescribed finite nodes. -/
  exact_spine_tooth : ∀ (i : Fin s) (u₀ v₀ u₁ v₁ : k),
    (u₀ ≠ 0 ∨ v₀ ≠ 0) → (u₁ ≠ 0 ∨ v₁ ≠ 0) →
    ∀ c : k, c ≠ 0 →
      (comp i.succ).mulVec (veroneseHom r u₁ v₁) =
        c • (comp 0).mulVec (veroneseHom r u₀ v₀) →
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ ∃ m : Fin (r + 2),
        v₀ / u₀ = spinePt i m ∧ v₁ / u₁ = toothPt i m
  /-- Distinct teeth `comp i.succ` and `comp j.succ` are projectively disjoint. -/
  teeth_disjoint : ∀ {i j : Fin s}, i ≠ j →
    ∀ (u₁ v₁ u₂ v₂ c : k),
      (u₁ ≠ 0 ∨ v₁ ≠ 0) → (u₂ ≠ 0 ∨ v₂ ≠ 0) → c ≠ 0 →
      (comp i.succ).mulVec (veroneseHom r u₁ v₁) ≠
        c • (comp j.succ).mulVec (veroneseHom r u₂ v₂)
  /-- At every node `(i, m)`, the node point and the spine and tooth tangent vectors are
  linearly independent in `k^{r+1}`. -/
  transverse : ∀ (i : Fin s) (m : Fin (r + 2)),
    LinearIndependent k
      ![(comp 0).mulVec (veroneseHom r 1 (spinePt i m)),
        (comp 0).mulVec (veroneseDeriv r (spinePt i m)),
        (comp i.succ).mulVec (veroneseDeriv r (toothPt i m))]
  /-- On every component `α`, the point at infinity `[0 : 1]` does not lie on `{X₀ = 0}`. -/
  inf_X0_ne_zero : ∀ α : Fin (s + 1), ((comp α).mulVec (veroneseHom r 0 1)) 0 ≠ 0
  /-- On every component `α`, the point at infinity `[0 : 1]` does not lie on `{Xᵣ = 0}`. -/
  inf_Xr_ne_zero : ∀ α : Fin (s + 1), ((comp α).mulVec (veroneseHom r 0 1)) (Fin.last r) ≠ 0
  /-- No spine-tooth node lies on the hyperplane `{X₀ = 0}`. -/
  node_X0_ne_zero : ∀ (i : Fin s) (m : Fin (r + 2)),
    ((comp 0).mulVec (veroneseHom r 1 (spinePt i m))) 0 ≠ 0
  /-- No spine-tooth node lies on the hyperplane `{Xᵣ = 0}`. -/
  node_Xr_ne_zero : ∀ (i : Fin s) (m : Fin (r + 2)),
    ((comp 0).mulVec (veroneseHom r 1 (spinePt i m))) (Fin.last r) ≠ 0
  /-- On every component `α`, the coordinates `X₀` and `Xᵣ` have no common projective zero,
  so `[X₀ : Xᵣ]` is basepoint-free on the comb. -/
  X0_Xr_coprime : ∀ (α : Fin (s + 1)) (u v : k), (u ≠ 0 ∨ v ≠ 0) →
    ((comp α).mulVec (veroneseHom r u v)) 0 ≠ 0 ∨
      ((comp α).mulVec (veroneseHom r u v)) (Fin.last r) ≠ 0
  /-- Maximal quadric rank: the space of quadrics vanishing on all components has dimension
  at most `r.choose 2 - s * (r - 1)` (truncated `ℕ` subtraction, i.e.
  `max(0, C(r, 2) - s * (r - 1))`). -/
  quadricKer_le :
    Module.finrank k ↥(⨅ α : Fin (s + 1), curveQuadricKer (comp α)) ≤
      r.choose 2 - s * (r - 1)

/-- The space of quadrics in `ℙʳ_k` vanishing on every component of a `RationalComb`. -/
def RationalComb.quadricKer {k : Type*} [Field k] {r s : ℕ} (C : RationalComb k r s) :
    Submodule k (Quadric k r) :=
  ⨅ α : Fin (s + 1), curveQuadricKer (C.comp α)

/-- A quadric belongs to `C.quadricKer` iff it vanishes identically on every component of `C`. -/
@[simp]
theorem RationalComb.mem_quadricKer_iff {k : Type*} [Field k] {r s : ℕ}
    (C : RationalComb k r s) (Q : Quadric k r) :
    Q ∈ C.quadricKer ↔
      ∀ (α : Fin (s + 1)) (u v : k),
        evalQuadric Q ((C.comp α).mulVec (veroneseHom r u v)) = 0 := by
  simp [RationalComb.quadricKer]

end RationalCombDef

section CoordinateAlignment

/-- Given a finite set `S` of nonzero vectors in `k^{r+1}`, there exists a linear functional
`h` with `h ⬝ᵥ v ≠ 0` for all `v ∈ S`. -/
private theorem exists_dotProduct_ne_zero {k : Type*} [Field k] [Infinite k] {r : ℕ}
    (S : Finset (Fin (r + 1) → k)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ h : Fin (r + 1) → k, ∀ v ∈ S, h ⬝ᵥ v ≠ 0 := by
  let P : MvPolynomial (Fin (r + 1)) k :=
    ∏ v ∈ S, ∑ j : Fin (r + 1), MvPolynomial.X j * MvPolynomial.C (v j)
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v hv h0 ↦ ?_
    have hv_ne : v ≠ 0 := hS v hv
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hev := congrArg (MvPolynomial.eval (Pi.single j₀ (1 : k))) h0
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at hev
    rw [Finset.sum_eq_single j₀] at hev
    · simp only [Pi.single_eq_same, one_mul] at hev; exact hj₀ hev
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  obtain ⟨h, hh⟩ := exists_eval_ne_zero_of_mvPoly_ne_zero hP_ne
  refine ⟨h, fun v hv ↦ ?_⟩
  have hfac := Finset.prod_ne_zero_iff.mp (by simpa [P, map_prod] using hh) v hv
  simpa [dotProduct, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] using hfac

/-- Given linearly independent `h₀, hᵣ : Fin (r + 1) → k` (`r ≥ 2`), there exists an invertible
matrix `A` with row `0` equal to `h₀` and row `Fin.last r` equal to `hᵣ`. -/
private theorem exists_matrix_with_first_last_row {k : Type*} [Field k] {r : ℕ} (hr : 2 ≤ r)
    (h₀ hᵣ : Fin (r + 1) → k)
    (hli : ∀ a b : k, a • h₀ + b • hᵣ = 0 → a = 0 ∧ b = 0) :
    ∃ A : Matrix (Fin (r + 1)) (Fin (r + 1)) k,
      A.det ≠ 0 ∧ A.row 0 = h₀ ∧ A.row (Fin.last r) = hᵣ := by
  classical
  have hh0_ne : h₀ ≠ 0 := fun h ↦ one_ne_zero (hli 1 0 (by simp [h])).1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, h₀ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hh0_ne (funext hall)
  let diff : Fin (r + 1) → k := hᵣ - (hᵣ i₀ / h₀ i₀) • h₀
  have hdiff_ne : diff ≠ 0 := fun h ↦ by
    have hcomb : (-(hᵣ i₀ / h₀ i₀)) • h₀ + (1 : k) • hᵣ = 0 := by
      ext j; have hj := congrFun h j
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      linear_combination hj
    exact one_ne_zero (hli _ _ hcomb).2
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, diff i₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hdiff_ne (funext hall)
  have hi01 : i₀ ≠ i₁ := by
    intro h; subst h; apply hi₁
    simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi₀, sub_self]
  have hdet2 : h₀ i₀ * hᵣ i₁ - h₀ i₁ * hᵣ i₀ ≠ 0 := by
    have heq : h₀ i₀ * hᵣ i₁ - h₀ i₁ * hᵣ i₀ = h₀ i₀ * diff i₁ := by
      simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hi₀]
    rw [heq]; exact mul_ne_zero hi₀ hi₁
  let Srows : Finset (Fin (r + 1)) := Finset.univ.erase 0 |>.erase (Fin.last r)
  let Scols : Finset (Fin (r + 1)) := Finset.univ.erase i₀ |>.erase i₁
  have h0_ne_last : (0 : Fin (r + 1)) ≠ Fin.last r := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hcard_eq : Srows.card = Scols.card := by
    have h1 : Srows.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have h2 : Scols.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    rw [h1, h2]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq (by simpa [Fintype.card_coe] using hcard_eq :
    Fintype.card {x // x ∈ Srows} = Fintype.card {y // y ∈ Scols})
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun d j ↦
      if d = 0 then h₀ j
      else if d = Fin.last r then hᵣ j
      else if hd : d ∈ Srows then if j = (e ⟨d, hd⟩).1 then 1 else 0
      else 0
  have hrow0 : A.row 0 = h₀ := by ext j; simp [A]
  have hrowr : A.row (Fin.last r) = hᵣ := by ext j; simp [A, h0_ne_last.symm]
  have hA_det : A.det ≠ 0 := by
    have hinj : Function.Injective A.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hsum_j : ∀ j : Fin (r + 1),
          h₀ j * x 0 + hᵣ j * x (Fin.last r) +
            ∑ d ∈ Srows, (if hd : d ∈ Srows then if j = (e ⟨d, hd⟩).1 then (1 : k) else 0
              else 0) * x d = 0 := fun j ↦ by
        have hj := congrFun hx j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
        have hdecomp : Finset.univ =
            insert (0 : Fin (r + 1)) (insert (Fin.last r) Srows) := by
          ext d
          simp only [Finset.mem_univ, Finset.mem_insert, Srows, Finset.mem_erase, true_iff]
          by_cases h0 : d = 0
          · exact Or.inl h0
          · by_cases hr' : d = Fin.last r
            · exact Or.inr (Or.inl hr')
            · exact Or.inr (Or.inr ⟨hr', h0, trivial⟩)
        have h0_not : (0 : Fin (r + 1)) ∉ insert (Fin.last r) Srows := by
          simp [Srows, h0_ne_last]
        have hr_not : Fin.last r ∉ Srows := by simp [Srows]
        rw [hdecomp, Finset.sum_insert h0_not, Finset.sum_insert hr_not] at hj
        have hterm0 : A 0 j = h₀ j := by simp [A]
        have htermr : A (Fin.last r) j = hᵣ j := by simp [A, h0_ne_last.symm]
        have hsum_S : ∑ d ∈ Srows, A d j * x d =
            ∑ d ∈ Srows, (if hd : d ∈ Srows then if j = (e ⟨d, hd⟩).1 then (1 : k) else 0
              else 0) * x d := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
          have hdr : d ≠ Fin.last r := (Finset.mem_erase.mp hd).1
          simp [A, hd0, hdr, hd]
        rw [hterm0, htermr, hsum_S] at hj
        linear_combination hj
      have hpair : ∀ j : Fin (r + 1), j ∉ Scols →
          h₀ j * x 0 + hᵣ j * x (Fin.last r) = 0 := fun j hj ↦ by
        have h := hsum_j j
        have hzero : ∑ d ∈ Srows,
            (if hd : d ∈ Srows then
              if j = (e ⟨d, hd⟩).1 then (1 : k) else 0 else 0) * x d = 0 := by
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          have hne : j ≠ (e ⟨d, hd⟩).1 := fun heq ↦ hj (heq ▸ (e ⟨d, hd⟩).2)
          simp [hd, hne]
        rw [hzero, add_zero] at h
        exact h
      have hi0_not : i₀ ∉ Scols := by simp [Scols]
      have hi1_not : i₁ ∉ Scols := by simp [Scols]
      have heq0 := hpair i₀ hi0_not
      have heq1 := hpair i₁ hi1_not
      have hx0 : x 0 = 0 := by
        have hmul : (h₀ i₀ * hᵣ i₁ - h₀ i₁ * hᵣ i₀) * x 0 = 0 := by
          linear_combination hᵣ i₁ * heq0 - hᵣ i₀ * heq1
        exact (mul_eq_zero.mp hmul).resolve_left hdet2
      have hxr : x (Fin.last r) = 0 := by
        have hmul : (h₀ i₀ * hᵣ i₁ - h₀ i₁ * hᵣ i₀) * x (Fin.last r) = 0 := by
          linear_combination -h₀ i₁ * heq0 + h₀ i₀ * heq1
        exact (mul_eq_zero.mp hmul).resolve_left hdet2
      ext d
      simp only [Pi.zero_apply]
      by_cases hd0 : d = 0
      · rw [hd0]; exact hx0
      · by_cases hdr : d = Fin.last r
        · rw [hdr]; exact hxr
        · have hdS : d ∈ Srows :=
            Finset.mem_erase.mpr ⟨hdr, Finset.mem_erase.mpr ⟨hd0, Finset.mem_univ _⟩⟩
          have h := hsum_j (e ⟨d, hdS⟩).1
          rw [hx0, hxr, mul_zero, mul_zero, add_zero, zero_add] at h
          rw [Finset.sum_eq_single d] at h
          · simpa [hdS] using h
          · intro d' hd' hne
            have hne_col : (e ⟨d, hdS⟩).1 ≠ (e ⟨d', hd'⟩).1 := fun hcol ↦
              hne (congrArg Subtype.val (e.injective (Subtype.ext hcol))).symm
            simp [hd', hne_col]
          · intro hnot; exact absurd hdS hnot
    have hsurj : Function.Surjective A.transpose.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
      Matrix.of fun i j ↦ (hsurj (Pi.single j 1)).choose i
    have hAB : A.transpose * B = 1 := by
      ext i j
      have h := congrFun (hsurj (Pi.single j 1)).choose_spec i
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.single_apply] at h
      simpa [B, eq_comm] using h
    have hdet_mul := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact fun h0 ↦ one_ne_zero (by rw [← hdet_mul, Matrix.det_transpose, h0, zero_mul])
  exact ⟨A, hA_det, hrow0, hrowr⟩

/-- A nonsingular matrix maps every nonzero projective Veronese vector to a nonzero vector. -/
private theorem mulVec_veroneseHom_ne_zero {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hM : M.det ≠ 0)
    {u v : k} (huv : u ≠ 0 ∨ v ≠ 0) :
    M.mulVec (veroneseHom r u v) ≠ 0 := by
  intro h0
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)
  have hv0 : veroneseHom r u v = 0 := by
    have := congrArg M⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  rcases huv with hu | hv
  · have := congrFun hv0 ⟨0, by omega⟩
    simp only [veroneseHom_apply, Nat.sub_zero, pow_zero, mul_one, Pi.zero_apply] at this
    exact pow_ne_zero r hu this
  · have := congrFun hv0 (Fin.last r)
    simp only [veroneseHom_apply, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
      Pi.zero_apply] at this
    exact pow_ne_zero r hv this

/-- Chooses `A ∈ GL_{r+1}(k)` aligning `X₀` and `Xᵣ` away from all points at infinity, all spine
nodes, and all common zeros on every component `comp0 α`. -/
private theorem exists_aligning_matrix {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (hr : 2 ≤ r)
    (comp0 : Fin (s + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (hcomp0_det : ∀ α, (comp0 α).det ≠ 0)
    (spinePt0 : Fin s → Fin (r + 2) → k) :
    ∃ A : Matrix (Fin (r + 1)) (Fin (r + 1)) k,
      A.det ≠ 0 ∧
      (∀ α : Fin (s + 1), ((A * comp0 α).mulVec (veroneseHom r 0 1)) 0 ≠ 0) ∧
      (∀ α : Fin (s + 1), ((A * comp0 α).mulVec (veroneseHom r 0 1)) (Fin.last r) ≠ 0) ∧
      (∀ (i : Fin s) (m : Fin (r + 2)),
        ((A * comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m))) 0 ≠ 0) ∧
      (∀ (i : Fin s) (m : Fin (r + 2)),
        ((A * comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m))) (Fin.last r) ≠ 0) ∧
      (∀ (α : Fin (s + 1)) (u v : k), (u ≠ 0 ∨ v ≠ 0) →
        ((A * comp0 α).mulVec (veroneseHom r u v)) 0 ≠ 0 ∨
          ((A * comp0 α).mulVec (veroneseHom r u v)) (Fin.last r) ≠ 0) := by
  classical
  let vecInf : Fin (s + 1) → Fin (r + 1) → k :=
    fun α ↦ (comp0 α).mulVec (veroneseHom r 0 1)
  let vecNode : Fin s × Fin (r + 2) → Fin (r + 1) → k :=
    fun p ↦ (comp0 0).mulVec (veroneseHom r 1 (spinePt0 p.1 p.2))
  let S0 : Finset (Fin (r + 1) → k) :=
    Finset.univ.image vecInf ∪ Finset.univ.image vecNode
  obtain ⟨h₀, hh₀⟩ := exists_dotProduct_ne_zero S0 (by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨α, _, rfl⟩
      exact mulVec_veroneseHom_ne_zero (comp0 α) (hcomp0_det α) (Or.inr one_ne_zero)
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
      exact mulVec_veroneseHom_ne_zero (comp0 0) (hcomp0_det 0) (Or.inl one_ne_zero))
  have hh0_ne : h₀ ≠ 0 := fun h ↦
    hh₀ (vecInf 0)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      (by simp [h])
  let w₀ : Fin (r + 1) → k :=
    if h₀ 0 = 0 then Pi.single 0 1
    else h₀ ⟨1, by omega⟩ • Pi.single 0 1 - h₀ 0 • Pi.single ⟨1, by omega⟩ 1
  have hw₀_ne : w₀ ≠ 0 := by
    by_cases h0 : h₀ 0 = 0
    · intro h; have := congrFun h 0; simp [w₀, h0] at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp [w₀, h0] at this
  have hw₀_orth : h₀ ⬝ᵥ w₀ = 0 := by
    by_cases h0 : h₀ 0 = 0
    · simp [w₀, h0, dotProduct_single]
    · simp only [w₀, h0, ↓reduceIte, dotProduct_sub, dotProduct_smul, dotProduct_single,
        smul_eq_mul, mul_one]
      ring
  let Fpoly : Fin (s + 1) → k[X] := fun α ↦
    ∑ d : Fin (r + 1), Polynomial.C (h₀ d) *
      (((comp0 α).map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X) d)
  have hFpoly_eval : ∀ (α : Fin (s + 1)) (z : k),
      (Fpoly α).eval z = h₀ ⬝ᵥ (comp0 α).mulVec (veroneseHom r 1 z) := fun α z ↦ by
    simp only [Fpoly, dotProduct]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd : ((((comp0 α).map Polynomial.C).mulVec (veroneseHom r 1 Polynomial.X)) d).eval z =
        (comp0 α).mulVec (veroneseHom r 1 z) d := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, one_mul]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hd]
  have hFpoly_ne : ∀ α : Fin (s + 1), Fpoly α ≠ 0 := fun α h0 ↦ by
    have hcoeff : (Fpoly α).coeff r = h₀ ⬝ᵥ vecInf α := by
      simp only [Fpoly, vecInf, dotProduct]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow, one_mul,
        mul_one]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j = Fin.last r
      · subst hj; simp
      · have hlt : j.val < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
          (fun h ↦ hj (Fin.ext h))
        have hne : r - j.val ≠ 0 := by omega
        have hne' : r ≠ j.val := Nat.ne_of_gt hlt
        simp [hne', zero_pow hne]
    have hne : h₀ ⬝ᵥ vecInf α ≠ 0 :=
      hh₀ (vecInf α)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, Finset.mem_univ α, rfl⟩))
    rw [← hcoeff, h0, Polynomial.coeff_zero] at hne
    exact hne rfl
  let Sroots : Finset (Fin (r + 1) → k) :=
    Finset.univ.biUnion fun α : Fin (s + 1) ↦
      (Fpoly α).roots.toFinset.image fun z ↦ (comp0 α).mulVec (veroneseHom r 1 z)
  let Sr : Finset (Fin (r + 1) → k) := insert w₀ (S0 ∪ Sroots)
  obtain ⟨hᵣ, hhᵣ⟩ := exists_dotProduct_ne_zero Sr (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hw₀_ne
    · rcases Finset.mem_union.mp hv' with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · rcases Finset.mem_image.mp h1a with ⟨α, _, rfl⟩
          exact mulVec_veroneseHom_ne_zero (comp0 α) (hcomp0_det α) (Or.inr one_ne_zero)
        · rcases Finset.mem_image.mp h1b with ⟨p, _, rfl⟩
          exact mulVec_veroneseHom_ne_zero (comp0 0) (hcomp0_det 0) (Or.inl one_ne_zero)
      · rcases Finset.mem_biUnion.mp h2 with ⟨α, _, hα⟩
        rcases Finset.mem_image.mp hα with ⟨z, _, rfl⟩
        exact mulVec_veroneseHom_ne_zero (comp0 α) (hcomp0_det α) (Or.inl one_ne_zero))
  have hh_li : ∀ a b : k, a • h₀ + b • hᵣ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hdw := congrArg (· ⬝ᵥ w₀) hab
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hw₀_orth,
      mul_zero, zero_add] at hdw
    have hb : b = 0 := (mul_eq_zero.mp hdw).resolve_right
      (hhᵣ w₀ (Finset.mem_insert_self _ _))
    rw [hb, zero_smul, add_zero] at hab
    have ha : a = 0 := (smul_eq_zero.mp hab).resolve_right hh0_ne
    exact ⟨ha, hb⟩
  obtain ⟨A, hA_det, hA_row0, hA_rowr⟩ := exists_matrix_with_first_last_row hr h₀ hᵣ hh_li
  have hA_coord0 : ∀ v, (A.mulVec v) 0 = h₀ ⬝ᵥ v := fun v ↦ by
    change A.row 0 ⬝ᵥ v = h₀ ⬝ᵥ v; rw [hA_row0]
  have hA_coordr : ∀ v, (A.mulVec v) (Fin.last r) = hᵣ ⬝ᵥ v := fun v ↦ by
    change A.row (Fin.last r) ⬝ᵥ v = hᵣ ⬝ᵥ v; rw [hA_rowr]
  refine ⟨A, hA_det, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    rw [← Matrix.mulVec_mulVec, hA_coord0]
    exact hh₀ (vecInf α)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩))
  · intro α
    rw [← Matrix.mulVec_mulVec, hA_coordr]
    exact hhᵣ (vecInf α) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩))))
  · intro i m
    rw [← Matrix.mulVec_mulVec, hA_coord0]
    exact hh₀ (vecNode (i, m))
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, m), Finset.mem_univ _, rfl⟩))
  · intro i m
    rw [← Matrix.mulVec_mulVec, hA_coordr]
    exact hhᵣ (vecNode (i, m)) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, m), Finset.mem_univ _, rfl⟩))))
  · intro α u v huv
    rw [← Matrix.mulVec_mulVec, hA_coord0, hA_coordr]
    by_cases hu : u = 0
    · subst hu
      have hv : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
      have hsc : veroneseHom r 0 v = v ^ r • veroneseHom r 0 1 := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply]
        by_cases hj : j.val = r
        · simp [hj]
        · have hne : r - j.val ≠ 0 := by omega
          simp [zero_pow hne]
      rw [hsc, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact Or.inl (mul_ne_zero (pow_ne_zero r hv)
        (hh₀ (vecInf α)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩))))
    · have hsc : veroneseHom r u v = u ^ r • veroneseHom r 1 (v / u) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, one_mul, div_pow]
        have hpow : u ^ r = u ^ (r - j.val) * u ^ j.val := by
          rw [← pow_add, show r - j.val + j.val = r by have := j.isLt; omega]
        rw [hpow]; field_simp [hu]
      rw [hsc, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      by_cases h0 : h₀ ⬝ᵥ (comp0 α).mulVec (veroneseHom r 1 (v / u)) = 0
      · right
        refine mul_ne_zero (pow_ne_zero r hu) ?_
        have hroot : v / u ∈ (Fpoly α).roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (hFpoly_ne α), Polynomial.IsRoot.def,
            hFpoly_eval]
          exact h0
        exact hhᵣ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨v / u, hroot, rfl⟩⟩)))
      · exact Or.inl (mul_ne_zero (pow_ne_zero r hu) h0)

/-- Global `GL_{r+1}(k)` alignment: over any infinite field with `2 ≤ r`, any unaligned nodal
rational comb with transverse nodes, disjoint teeth, and maximal quadric rank can be transformed
by a single invertible matrix into an aligned `RationalComb k r s`. -/
theorem exists_aligned_rationalComb {k : Type*} [Field k] [Infinite k] {r s : ℕ}
    (hr : 2 ≤ r)
    (comp0 : Fin (s + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (hcomp0_det : ∀ α, (comp0 α).det ≠ 0)
    (spinePt0 : Fin s → Fin (r + 2) → k)
    (hsp_inj : Function.Injective (fun p : Fin s × Fin (r + 2) ↦ spinePt0 p.1 p.2))
    (toothPt0 : Fin s → Fin (r + 2) → k)
    (htoothPt0_inj : ∀ i, Function.Injective (toothPt0 i))
    (hhits0 : ∀ (i : Fin s) (m : Fin (r + 2)),
      ∃ c : k, c ≠ 0 ∧
        (comp0 i.succ).mulVec (veroneseHom r 1 (toothPt0 i m)) =
          c • (comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m)))
    (hexact0 : ∀ (i : Fin s) (u₀ v₀ u₁ v₁ : k),
      (u₀ ≠ 0 ∨ v₀ ≠ 0) → (u₁ ≠ 0 ∨ v₁ ≠ 0) →
      ∀ c : k, c ≠ 0 →
        (comp0 i.succ).mulVec (veroneseHom r u₁ v₁) =
          c • (comp0 0).mulVec (veroneseHom r u₀ v₀) →
        u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ ∃ m : Fin (r + 2),
          v₀ / u₀ = spinePt0 i m ∧ v₁ / u₁ = toothPt0 i m)
    (hdisj0 : ∀ {i j : Fin s}, i ≠ j →
      ∀ (u₁ v₁ u₂ v₂ c : k),
        (u₁ ≠ 0 ∨ v₁ ≠ 0) → (u₂ ≠ 0 ∨ v₂ ≠ 0) → c ≠ 0 →
        (comp0 i.succ).mulVec (veroneseHom r u₁ v₁) ≠
          c • (comp0 j.succ).mulVec (veroneseHom r u₂ v₂))
    (htrans0 : ∀ (i : Fin s) (m : Fin (r + 2)),
      LinearIndependent k
        ![(comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m)),
          (comp0 0).mulVec (veroneseDeriv r (spinePt0 i m)),
          (comp0 i.succ).mulVec (veroneseDeriv r (toothPt0 i m))])
    (hker0_le : Module.finrank k ↥(⨅ α : Fin (s + 1), curveQuadricKer (comp0 α)) ≤
      r.choose 2 - s * (r - 1)) :
    ∃ (A : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (C : RationalComb k r s),
      A.det ≠ 0 ∧ (∀ α, C.comp α = A * comp0 α) ∧
        C.spinePt = spinePt0 ∧ C.toothPt = toothPt0 := by
  obtain ⟨A, hA_det, hinf0, hinfr, hnode0, hnoder, hcop⟩ :=
    exists_aligning_matrix hr comp0 hcomp0_det spinePt0
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_det)
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    have := congrArg A⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hA_inv] using this
  refine ⟨A, {
    comp := fun α ↦ A * comp0 α
    comp_det_ne_zero := fun α ↦ by
      rw [Matrix.det_mul]; exact mul_ne_zero hA_det (hcomp0_det α)
    spinePt := spinePt0
    spinePt_injective := hsp_inj
    toothPt := toothPt0
    toothPt_injective := htoothPt0_inj
    hits_node := fun i m ↦ by
      obtain ⟨c, hc, heq⟩ := hhits0 i m
      exact ⟨c, hc, by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul]⟩
    exact_spine_tooth := fun i u₀ v₀ u₁ v₁ huv₀ huv₁ c hc heq ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at heq
      exact hexact0 i u₀ v₀ u₁ v₁ huv₀ huv₁ c hc (hA_inj heq)
    teeth_disjoint := fun {i j} hij u₁ v₁ u₂ v₂ c huv₁ huv₂ hc heq ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at heq
      exact hdisj0 hij u₁ v₁ u₂ v₂ c huv₁ huv₂ hc (hA_inj heq)
    transverse := fun i m ↦ by
      have hli := htrans0 i m
      have hlin_inj : Function.Injective A.mulVecLin := hA_inj
      have heq_vec :
          ![(A * comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m)),
            (A * comp0 0).mulVec (veroneseDeriv r (spinePt0 i m)),
            (A * comp0 i.succ).mulVec (veroneseDeriv r (toothPt0 i m))] =
          A.mulVecLin ∘
            ![(comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m)),
              (comp0 0).mulVec (veroneseDeriv r (spinePt0 i m)),
              (comp0 i.succ).mulVec (veroneseDeriv r (toothPt0 i m))] := by
        ext j d; fin_cases j <;> simp [Matrix.mulVec_mulVec]
      rw [heq_vec]
      exact hli.map' A.mulVecLin (LinearMap.ker_eq_bot.mpr hlin_inj)
    inf_X0_ne_zero := hinf0
    inf_Xr_ne_zero := hinfr
    node_X0_ne_zero := hnode0
    node_Xr_ne_zero := hnoder
    X0_Xr_coprime := hcop
    quadricKer_le := by
      let e := pullbackQuadricEquiv A hA_det
      have hmap : Submodule.map e.toLinearMap
          (⨅ α : Fin (s + 1), curveQuadricKer (A * comp0 α)) =
          ⨅ α : Fin (s + 1), curveQuadricKer (comp0 α) := by
        ext Q
        simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨Q', hQ', rfl⟩
          rw [Submodule.mem_iInf] at hQ' ⊢
          intro α
          have hQα := hQ' α
          rw [mem_curveQuadricKer] at hQα ⊢
          intro u v
          have h := hQα u v
          rw [← Matrix.mulVec_mulVec] at h
          simpa [e, pullbackQuadricEquiv_apply, evalQuadric_pullbackQuadric] using h
        · intro hQ
          refine ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩
          rw [Submodule.mem_iInf] at hQ ⊢
          intro α
          have hQα := hQ α
          rw [mem_curveQuadricKer] at hQα ⊢
          intro u v
          have h := hQα u v
          have hQeq : e (e.symm Q) = Q := e.apply_symm_apply Q
          have h' : evalQuadric (e (e.symm Q)) ((comp0 α).mulVec (veroneseHom r u v)) = 0 := by
            rw [hQeq]; exact h
          rw [← Matrix.mulVec_mulVec]
          simpa [e, pullbackQuadricEquiv_apply, evalQuadric_pullbackQuadric] using h'
      rw [← LinearEquiv.finrank_map_eq e, hmap]
      exact hker0_le }, hA_det, fun _ ↦ rfl, rfl, rfl⟩

end CoordinateAlignment

end AlgebraicGeometry
