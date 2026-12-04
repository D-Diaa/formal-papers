module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWordsCore1
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWords
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurvesCore1

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves

/-!
# Triangulated Planar Normal Curves, Normal Coordinates, and Orbit Counting

This module develops the combinatorial and linear-algebraic theory of normal curves on a
finite triangulated planar surface:

1. **Triangulations and normal-arc coordinates**: Combinatorial triangulations with interior
   edge gluings, normal-arc coordinate vectors, side weights, and the linear matching equations.
2. **Normal curve reconstruction**: Explicit reconstruction of an embedded, non-crossing normal
   curve collection (via port-to-port interior and gluing involutions) from any valid
   non-negative integer normal coordinate vector, recovering exact arc multiplicities.
3. **Orbit structure and interval-shift counting**: Connected component counts via orbits of
   the dihedral action of interior and gluing involutions, together with the Euclidean
   interval-shift orbit count `gcd(m, d)`.
4. **Determinant bounds, basic feasible solutions, and bounded integer solutions**: Row-L1
   subdeterminant bounds, Carathéodory basic feasible solutions, orthant kernel cone
   decompositions, and proximity bounds for non-negative integer solutions of linear systems.
5. **Exponential upper bounds**: Application of the basic-solution and proximity bounds to the
   normal-curve matching equations and triangulated string realizations, yielding explicit
   `2 ^ poly(n)` bounds on normal coordinates and crossing counts.
-/

/-! ## Section 1: Combinatorial Triangulations and Normal-Arc Coordinates -/

/-- A nonzero vector of minimal nonempty support in an orthant kernel cone is a positive
rational multiple of a nonzero integer kernel vector in the same cone with entries bounded
by `R ^ m`. -/
lemma exists_bounded_int_ray_of_minimal_supp {m N R : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (hA : rowL1Bound A R) (hR : 1 ≤ R) (s : Fin N → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (d : Fin N → ℚ) (hd_cone : InOrthantCone A s d) (hd_ne : d ≠ 0)
    (hd_min : ∀ u : Fin N → ℚ, InOrthantCone A s u → u ≠ 0 →
      vecSupp u ⊆ vecSupp d → vecSupp u = vecSupp d) :
    ∃ (r : Fin N → ℤ) (μ : ℚ),
      0 < μ ∧
      Matrix.mulVec A r = 0 ∧
      r ≠ 0 ∧
      (∀ j, 0 ≤ s j * r j) ∧
      (∀ j, |r j| ≤ (R : ℤ) ^ m) ∧
      (∀ j, d j = μ * (r j : ℚ)) := by
  classical
  have hd_supp_nonempty : (vecSupp d).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hd_ne
    funext j
    simp only [Pi.zero_apply]
    by_contra hj
    have hmem : j ∈ vecSupp d := by simp [vecSupp, hj]
    rw [h] at hmem
    exact Finset.notMem_empty j hmem
  obtain ⟨j₀, hj₀⟩ := hd_supp_nonempty
  have hdj₀ : d j₀ ≠ 0 := by simpa [vecSupp] using hj₀
  let S' : Finset (Fin N) := (vecSupp d).erase j₀
  let k : ℕ := Fintype.card ↥S'
  let e : Fin k ≃ ↥S' := (Fintype.equivFin ↥S').symm
  let col : Fin k → Fin N := fun c => (e c).1
  have hcol_inj : Function.Injective col := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  have hcol_mem : ∀ c : Fin k, col c ∈ S' := fun c => (e c).2
  have hcol_ne : ∀ c : Fin k, col c ≠ j₀ := fun c => (Finset.mem_erase.mp (hcol_mem c)).1
  have hs_ne : ∀ j : Fin N, (s j : ℚ) ≠ 0 := by
    intro j
    rcases hs j with h | h <;> simp [h]
  -- Step 1: Linear independence of the columns indexed by S'
  have h_indep : LinearIndependent ℚ (fun c : Fin k => fun i : Fin m => ratMat A i (col c)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hv_ne
    push Not at hv_ne
    obtain ⟨c₀, hc₀⟩ := hv_ne
    let w : Fin N → ℚ := fun j => if h : j ∈ S' then v (e.symm ⟨j, h⟩) else 0
    have hw_zero_outside : ∀ j ∉ S', w j = 0 := fun j hj => dite_eq_right hj
    have hw_col : ∀ c : Fin k, w (col c) = v c := by
      intro c
      simp only [w, hcol_mem c, ↓reduceDIte]
      have : (⟨col c, hcol_mem c⟩ : ↥S') = e c := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have hw_mul : Matrix.mulVec (ratMat A) w = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsum1 : ∑ j : Fin N, ratMat A i j * w j = ∑ j ∈ S', ratMat A i j * w j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp [hw_zero_outside j hj]
      rw [hsum1, ← Finset.sum_coe_sort S']
      rw [← Equiv.sum_comp e (fun x : ↥S' => ratMat A i x.1 * w x.1)]
      have hvi := congr_fun hv i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvi
      have hsum2 : ∑ c : Fin k, ratMat A i (e c).1 * w (e c).1 =
          ∑ c : Fin k, v c * ratMat A i (col c) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        change ratMat A i (col c) * w (col c) = v c * ratMat A i (col c)
        rw [hw_col c, mul_comm]
      rw [hsum2, hvi]
    have hsw_ne : (s (col c₀) : ℚ) * w (col c₀) ≠ 0 :=
      mul_ne_zero (hs_ne (col c₀)) (by rw [hw_col]; exact hc₀)
    let w' : Fin N → ℚ := if 0 < (s (col c₀) : ℚ) * w (col c₀) then w else -w
    have hw'_pos : 0 < (s (col c₀) : ℚ) * w' (col c₀) := by
      dsimp only [w']
      split_ifs with h
      · exact h
      · simp only [Pi.neg_apply, mul_neg, neg_pos]
        exact lt_of_le_of_ne (not_lt.mp h) hsw_ne
    have hw'_mul : Matrix.mulVec (ratMat A) w' = 0 := by
      dsimp only [w']
      split_ifs
      · exact hw_mul
      · rw [Matrix.mulVec_neg, hw_mul, neg_zero]
    have hw'_zero_outside : ∀ j ∉ S', w' j = 0 := by
      intro j hj
      dsimp only [w']
      split_ifs
      · exact hw_zero_outside j hj
      · simp [hw_zero_outside j hj]
    let P : Finset (Fin N) := S'.filter (fun j => 0 < (s j : ℚ) * w' j)
    have hP_nonempty : P.Nonempty := ⟨col c₀, Finset.mem_filter.mpr ⟨hcol_mem c₀, hw'_pos⟩⟩
    obtain ⟨j₁, hj₁_mem, hj₁_min⟩ :=
      Finset.exists_min_image P (fun j => d j / w' j) hP_nonempty
    have hj₁_S' : j₁ ∈ S' := (Finset.mem_filter.mp hj₁_mem).1
    have hj₁_sw' : 0 < (s j₁ : ℚ) * w' j₁ := (Finset.mem_filter.mp hj₁_mem).2
    have hj₁_w'_ne : w' j₁ ≠ 0 := fun h => by simp [h] at hj₁_sw'
    have hj₁_d_ne : d j₁ ≠ 0 := by
      have hmem : j₁ ∈ vecSupp d := Finset.mem_of_mem_erase hj₁_S'
      simpa [vecSupp] using hmem
    have hj₁_sd_pos : 0 < (s j₁ : ℚ) * d j₁ :=
      lt_of_le_of_ne (hd_cone.2 j₁) (Ne.symm (mul_ne_zero (hs_ne j₁) hj₁_d_ne))
    let t₀ : ℚ := d j₁ / w' j₁
    have ht₀_eq : t₀ = ((s j₁ : ℚ) * d j₁) / ((s j₁ : ℚ) * w' j₁) := by
      dsimp only [t₀]
      rw [mul_div_mul_left _ _ (hs_ne j₁)]
    have ht₀_pos : 0 < t₀ := by
      rw [ht₀_eq]
      exact div_pos hj₁_sd_pos hj₁_sw'
    let u : Fin N → ℚ := fun j => d j - t₀ * w' j
    have hu_cone : InOrthantCone A s u := by
      constructor
      · have hu_eq : u = d - t₀ • w' := rfl
        rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hd_cone.1, hw'_mul, smul_zero, sub_zero]
      · intro j
        by_cases hjS : j ∈ S'
        · by_cases hjp : 0 < (s j : ℚ) * w' j
          · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨hjS, hjp⟩
            have hle : t₀ ≤ d j / w' j := hj₁_min j hjP
            rw [← mul_div_mul_left (d j) (w' j) (hs_ne j)] at hle
            have hmul : t₀ * ((s j : ℚ) * w' j) ≤ (s j : ℚ) * d j :=
              (le_div_iff₀ hjp).mp hle
            have : (s j : ℚ) * u j = (s j : ℚ) * d j - t₀ * ((s j : ℚ) * w' j) := by
              dsimp only [u]; ring
            linarith
          · have hle : (s j : ℚ) * w' j ≤ 0 := not_lt.mp hjp
            have h1 : 0 ≤ (s j : ℚ) * d j := hd_cone.2 j
            have h2 : t₀ * ((s j : ℚ) * w' j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hle
            have : (s j : ℚ) * u j = (s j : ℚ) * d j - t₀ * ((s j : ℚ) * w' j) := by
              dsimp only [u]; ring
            linarith
        · have hw0 : w' j = 0 := hw'_zero_outside j hjS
          have : u j = d j := by dsimp only [u]; rw [hw0, mul_zero, sub_zero]
          rw [this]
          exact hd_cone.2 j
    have hu_j₀ : u j₀ = d j₀ := by
      have hj₀_not_S' : j₀ ∉ S' := Finset.notMem_erase j₀ (vecSupp d)
      dsimp only [u]
      rw [hw'_zero_outside j₀ hj₀_not_S', mul_zero, sub_zero]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have : u j₀ = 0 := by rw [hu0]; rfl
      rw [hu_j₀] at this
      exact hdj₀ this
    have hu_supp : vecSupp u ⊆ vecSupp d := by
      intro j hj
      by_contra hjd
      have hjS : j ∉ S' := fun h => hjd (Finset.mem_of_mem_erase h)
      have hdj : d j = 0 := by
        by_contra hne
        exact hjd (by simp [vecSupp, hne])
      have huj : u j = 0 := by
        dsimp only [u]
        rw [hdj, hw'_zero_outside j hjS, mul_zero, sub_zero]
      have huj_ne : u j ≠ 0 := by simpa [vecSupp] using hj
      exact huj_ne huj
    have hu_eq_supp : vecSupp u = vecSupp d := hd_min u hu_cone hu_ne hu_supp
    have huj₁ : u j₁ = 0 := by
      dsimp only [u, t₀]
      rw [div_mul_cancel₀ _ hj₁_w'_ne, sub_self]
    have hj₁_in_d : j₁ ∈ vecSupp d := Finset.mem_of_mem_erase hj₁_S'
    rw [← hu_eq_supp] at hj₁_in_d
    have hj₁_u_ne : u j₁ ≠ 0 := by simpa [vecSupp] using hj₁_in_d
    exact hj₁_u_ne huj₁
  -- Step 2: Extract an invertible k × k submatrix B
  obtain ⟨row, hrow_inj, hB_det_ne_raw⟩ :=
    exists_invertible_submatrix_of_linearIndependent
      (Matrix.of fun (i : Fin m) (c : Fin k) => ratMat A i (col c)) h_indep
  have hkm : k ≤ m := by
    simpa using Fintype.card_le_of_injective row hrow_inj
  let B : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i c => A (row i) (col c)
  let B_Q : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i c => ratMat A (row i) (col c)
  have hB_det_ne : B_Q.det ≠ 0 := by
    simpa [B_Q] using hB_det_ne_raw
  have hB_Q_eq : B_Q = B.map (Int.castRingHom ℚ) := by
    ext i c
    simp [B_Q, B, ratMat]
  have hB_det_cast : (B.det : ℚ) = B_Q.det := by
    rw [hB_Q_eq]
    simpa using (RingHom.map_det (Int.castRingHom ℚ) B)
  have hB_det_ne_int : B.det ≠ 0 := by
    intro h0
    apply hB_det_ne
    rw [← hB_det_cast, h0]
    simp
  -- Step 3: Define integer vector r₀ via Cramer's rule
  let b_int : Fin k → ℤ := fun i => A (row i) j₀
  let y_int : Fin k → ℤ := Matrix.cramer B b_int
  let r₀ : Fin N → ℤ := fun j =>
    if j = j₀ then B.det
    else if h : j ∈ S' then - y_int (e.symm ⟨j, h⟩)
    else 0
  have hr₀_j₀ : r₀ j₀ = B.det := by simp [r₀]
  have hr₀_col : ∀ c : Fin k, r₀ (col c) = - y_int c := by
    intro c
    simp only [r₀, hcol_ne c, ↓reduceIte, hcol_mem c, ↓reduceDIte]
    have : (⟨col c, hcol_mem c⟩ : ↥S') = e c := Subtype.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hr₀_outside : ∀ j, j ∉ vecSupp d → r₀ j = 0 := by
    intro j hj
    have hj_ne : j ≠ j₀ := fun h => hj (h ▸ hj₀)
    have hj_S' : j ∉ S' := fun h => hj (Finset.mem_of_mem_erase h)
    simp [r₀, hj_ne, hj_S']
  -- Relate d to r₀: d = α • r₀ where α = d j₀ / B.det
  let α : ℚ := d j₀ / (B.det : ℚ)
  have hα_ne : α ≠ 0 := div_ne_zero hdj₀ (by exact_mod_cast hB_det_ne_int)
  have hd_col_eq : ∀ c : Fin k, d (col c) = α * (r₀ (col c) : ℚ) := by
    let v₁ : Fin k → ℚ := fun c => d (col c)
    let v₂ : Fin k → ℚ := fun c => α * (- (y_int c : ℚ))
    have hv_eq : B_Q.mulVec v₁ = B_Q.mulVec v₂ := by
      funext i
      have hrow_zero : Matrix.mulVec (ratMat A) d (row i) = 0 := by
        rw [hd_cone.1]; rfl
      simp only [Matrix.mulVec, dotProduct] at hrow_zero ⊢
      have hsum_supp : ∑ j : Fin N, ratMat A (row i) j * d j =
          ∑ j ∈ vecSupp d, ratMat A (row i) j * d j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hdj : d j = 0 := by
          by_contra hne
          exact hj (by simp [vecSupp, hne])
        simp [hdj]
      rw [hsum_supp, ← Finset.add_sum_erase _ _ hj₀] at hrow_zero
      have hsum_S' : ∑ j ∈ S', ratMat A (row i) j * d j =
          ∑ c : Fin k, B_Q i c * v₁ c := by
        rw [← Finset.sum_coe_sort S']
        rw [← Equiv.sum_comp e (fun x : ↥S' => ratMat A (row i) x.1 * d x.1)]
        rfl
      have hLHS : ∑ c : Fin k, B_Q i c * v₁ c = -(ratMat A (row i) j₀ * d j₀) := by
        rw [← hsum_S']
        linarith
      have hcramer_i : (B.mulVec y_int i : ℚ) = ((B.det : ℤ) * b_int i : ℚ) := by
        have h := congr_fun (Matrix.mulVec_cramer B b_int) i
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact_mod_cast h
      have hcramer_sum : ∑ c : Fin k, B_Q i c * (y_int c : ℚ) =
          (B.det : ℚ) * ratMat A (row i) j₀ := by
        have h1 : (B.mulVec y_int i : ℚ) = ∑ c : Fin k, B_Q i c * (y_int c : ℚ) := by
          simp [Matrix.mulVec, dotProduct, B, B_Q, ratMat]
        rw [← h1, hcramer_i]
        simp [b_int, ratMat]
      have hRHS : ∑ c : Fin k, B_Q i c * v₂ c = -(ratMat A (row i) j₀ * d j₀) := by
        have h2 : ∑ c : Fin k, B_Q i c * v₂ c =
            (-α) * ∑ c : Fin k, B_Q i c * (y_int c : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          dsimp only [v₂]
          ring
        rw [h2, hcramer_sum]
        have hB_ne_q : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB_det_ne_int
        dsimp only [α]
        field_simp [hB_ne_q]
      rw [hLHS, hRHS]
    have hadj : B_Q.adjugate.mulVec (B_Q.mulVec v₁) = B_Q.adjugate.mulVec (B_Q.mulVec v₂) :=
      congrArg B_Q.adjugate.mulVec hv_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hadj
    intro c
    have hc := congr_fun hadj c
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    have hvc : v₁ c = v₂ c := mul_left_cancel₀ hB_det_ne hc
    rw [hr₀_col c]
    simpa [v₁, v₂] using hvc
  have hd_eq_r₀ : ∀ j : Fin N, d j = α * (r₀ j : ℚ) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      rw [hr₀_j₀]
      have hB_ne_q : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB_det_ne_int
      dsimp only [α]
      rw [div_mul_cancel₀ _ hB_ne_q]
    · by_cases hmem : j ∈ S'
      · have hc : col (e.symm ⟨j, hmem⟩) = j := by
          dsimp only [col]
          rw [Equiv.apply_symm_apply]
        simpa [hc] using hd_col_eq (e.symm ⟨j, hmem⟩)
      · have hj_not_supp : j ∉ vecSupp d := fun h => hmem (Finset.mem_erase.mpr ⟨hj, h⟩)
        have hdj : d j = 0 := by
          by_contra hne
          exact hj_not_supp (by simp [vecSupp, hne])
        rw [hdj, hr₀_outside j hj_not_supp]
        simp
  -- Step 4: Bound |r₀ j| ≤ R ^ m
  have h_rowL1_sub : ∀ (col' : Fin k → Fin N), Function.Injective col' →
      rowL1Bound (Matrix.of fun i c => A (row i) (col' c)) R := by
    intro col' hcol'_inj i
    calc ∑ c : Fin k, |A (row i) (col' c)|
        = ∑ j ∈ Finset.univ.image col', |A (row i) j| := by
            rw [Finset.sum_image (fun a _ b _ h => hcol'_inj h)]
      _ ≤ ∑ j : Fin N, |A (row i) j| := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro j
            exact abs_nonneg _
      _ ≤ (R : ℤ) := hA (row i)
  have hpow_le : (R : ℤ) ^ k ≤ (R : ℤ) ^ m := by
    exact pow_le_pow_right₀ (by exact_mod_cast hR) hkm
  have hr₀_bound : ∀ j : Fin N, |r₀ j| ≤ (R : ℤ) ^ m := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      rw [hr₀_j₀]
      exact (abs_det_le_pow_of_rowL1Bound B (h_rowL1_sub col hcol_inj)).trans hpow_le
    · by_cases hmem : j ∈ S'
      · let c := e.symm ⟨j, hmem⟩
        have hc : col c = j := by
          dsimp only [col, c]
          rw [Equiv.apply_symm_apply]
        rw [← hc, hr₀_col c, abs_neg]
        dsimp only [y_int]
        rw [Matrix.cramer_apply]
        let col' : Fin k → Fin N := Function.update col c j₀
        have hcol'_inj : Function.Injective col' := by
          intro a b hab
          by_cases ha : a = c <;> by_cases hb : b = c
          · rw [ha, hb]
          · simp only [col', ha, Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hcol_ne b)
          · simp only [col', hb, Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hcol_ne a)
          · simp only [col', Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact hcol_inj hab
        have hupd : B.updateCol c b_int = Matrix.of (fun i c' => A (row i) (col' c')) := by
          ext i c'
          by_cases hcc' : c' = c
          · subst hcc'
            simp [Matrix.updateCol_self, b_int, col']
          · simp [Matrix.updateCol_ne hcc', B, col', Function.update_of_ne hcc']
        rw [hupd]
        exact (abs_det_le_pow_of_rowL1Bound _ (h_rowL1_sub col' hcol'_inj)).trans hpow_le
      · have hj_not_supp : j ∉ vecSupp d := fun h => hmem (Finset.mem_erase.mpr ⟨hj, h⟩)
        rw [hr₀_outside j hj_not_supp, abs_zero]
        exact pow_nonneg (Nat.cast_nonneg R) m
  -- Step 5: Choose sign of r and μ > 0
  let r : Fin N → ℤ := if 0 < α then r₀ else -r₀
  let μ : ℚ := if 0 < α then α else -α
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    split_ifs with h
    · exact h
    · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hα_ne)
  have hd_eq_r : ∀ j : Fin N, d j = μ * (r j : ℚ) := by
    intro j
    dsimp only [r, μ]
    split_ifs
    · exact hd_eq_r₀ j
    · simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, neg_neg]
      exact hd_eq_r₀ j
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h0 : d j₀ = 0 := by
      rw [hd_eq_r j₀, hr0]
      simp
    exact hdj₀ h0
  have hr_mul : Matrix.mulVec A r = 0 := by
    funext i
    have hi_q : ((Matrix.mulVec A r i : ℤ) : ℚ) = 0 := by
      have h1 : Matrix.mulVec (ratMat A) d i = 0 := by rw [hd_cone.1]; rfl
      have h2 : Matrix.mulVec (ratMat A) d i = μ * ((Matrix.mulVec A r i : ℤ) : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, ratMat, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hd_eq_r j]
        ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hμ_pos.ne'
    exact_mod_cast hi_q
  have hr_cone : ∀ j : Fin N, 0 ≤ s j * r j := by
    intro j
    have h1 : 0 ≤ (s j : ℚ) * d j := hd_cone.2 j
    rw [hd_eq_r j] at h1
    have h2 : 0 ≤ μ * ((s j * r j : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : 0 ≤ ((s j * r j : ℤ) : ℚ) := nonneg_of_mul_nonneg_right h2 hμ_pos
    exact_mod_cast h3
  have hr_bound : ∀ j : Fin N, |r j| ≤ (R : ℤ) ^ m := by
    intro j
    dsimp only [r]
    split_ifs
    · exact hr₀_bound j
    · simp only [Pi.neg_apply, abs_neg]
      exact hr₀_bound j
  exact ⟨r, μ, hμ_pos, hr_mul, hr_ne, hr_cone, hr_bound, hd_eq_r⟩

/-- Every vector in an orthant kernel cone of `A` decomposes as a positive rational
combination of at most `N` nonzero integer kernel vectors in the same cone, each with
infinity norm at most `R ^ m`. -/
lemma orthant_cone_decomp {m N R : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (hA : rowL1Bound A R) (hR : 1 ≤ R) (s : Fin N → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (d : Fin N → ℚ) (hd_cone : InOrthantCone A s d) :
    ∃ (k : ℕ) (_hk : k ≤ N) (lam : Fin k → ℚ) (rays : Fin k → Fin N → ℤ),
      (∀ i, 0 < lam i) ∧
      (∀ i, Matrix.mulVec A (rays i) = 0 ∧ rays i ≠ 0 ∧
        (∀ j, 0 ≤ s j * rays i j) ∧ (∀ j, |rays i j| ≤ (R : ℤ) ^ m)) ∧
      (∀ j, d j = ∑ i : Fin k, lam i * (rays i j : ℚ)) := by
  classical
  suffices hmain : ∀ c : ℕ, ∀ d : Fin N → ℚ,
      InOrthantCone A s d → (vecSupp d).card = c →
      ∃ (k : ℕ) (_ : k ≤ c) (lam : Fin k → ℚ) (rays : Fin k → Fin N → ℤ),
        (∀ i, 0 < lam i) ∧
        (∀ i, Matrix.mulVec A (rays i) = 0 ∧ rays i ≠ 0 ∧
          (∀ j, 0 ≤ s j * rays i j) ∧ (∀ j, |rays i j| ≤ (R : ℤ) ^ m)) ∧
        (∀ j, d j = ∑ i : Fin k, lam i * (rays i j : ℚ)) by
    obtain ⟨k, hk, lam, rays, hlam, hrays, hsum⟩ := hmain (vecSupp d).card d hd_cone rfl
    refine ⟨k, hk.trans ?_, lam, rays, hlam, hrays, hsum⟩
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro d hd_cone hc
    by_cases hd0 : d = 0
    · refine ⟨0, Nat.zero_le c, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun j => ?_⟩
      simp [hd0]
    · have hS_ne : ∃ n : ℕ, ∃ u : Fin N → ℚ,
          InOrthantCone A s u ∧ u ≠ 0 ∧ vecSupp u ⊆ vecSupp d ∧ (vecSupp u).card = n :=
        ⟨(vecSupp d).card, d, hd_cone, hd0, Finset.Subset.refl _, rfl⟩
      let n₀ := Nat.find hS_ne
      obtain ⟨u, hu_cone, hu_ne, hu_sub, hu_card⟩ := Nat.find_spec hS_ne
      have hu_min : ∀ v : Fin N → ℚ, InOrthantCone A s v → v ≠ 0 →
          vecSupp v ⊆ vecSupp u → vecSupp v = vecSupp u := by
        intro v hv_cone hv_ne hv_sub
        have hle : n₀ ≤ (vecSupp v).card :=
          Nat.find_min' hS_ne ⟨v, hv_cone, hv_ne, hv_sub.trans hu_sub, rfl⟩
        exact Finset.eq_of_subset_of_card_le hv_sub (hu_card.symm ▸ hle)
      obtain ⟨r, μ, hμ, hr_ker, hr_ne, hr_sign, hr_bound, hu_eq⟩ :=
        exists_bounded_int_ray_of_minimal_supp A hA hR s hs u hu_cone hu_ne hu_min
      let Rsupp : Finset (Fin N) := Finset.univ.filter (fun j => r j ≠ 0)
      have hRsupp_ne : Rsupp.Nonempty := by
        by_contra hne
        apply hr_ne
        funext j
        by_contra hj
        exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have hRsupp_sub : Rsupp ⊆ vecSupp d := by
        intro j hj
        have hrj : r j ≠ 0 := (Finset.mem_filter.mp hj).2
        have huj : u j ≠ 0 := by
          rw [hu_eq j]
          exact mul_ne_zero (ne_of_gt hμ) (Int.cast_ne_zero.mpr hrj)
        have hju : j ∈ vecSupp u := by
          simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact huj
        exact hu_sub hju
      have hratio_pos : ∀ j ∈ Rsupp, 0 < d j / (r j : ℚ) := by
        intro j hj
        have hrj : r j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hdj : d j ≠ 0 := by
          have hmem := hRsupp_sub hj
          simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem
        have hsd := hd_cone.2 j
        have hsr : (0 : ℚ) ≤ (s j : ℚ) * (r j : ℚ) := by
          exact_mod_cast hr_sign j
        rcases hs j with hs1 | hs1 <;> rw [hs1] at hsd hsr
        · have hd_pos : 0 < d j := lt_of_le_of_ne (by simpa using hsd) (Ne.symm hdj)
          have hr_pos : (0 : ℚ) < (r j : ℚ) :=
            lt_of_le_of_ne (by simpa using hsr) (Ne.symm (Int.cast_ne_zero.mpr hrj))
          exact div_pos hd_pos hr_pos
        · have hd_neg : d j < 0 := by
            have hle : d j ≤ 0 := by simpa using hsd
            exact lt_of_le_of_ne hle hdj
          have hr_neg : (r j : ℚ) < 0 := by
            have hle : (r j : ℚ) ≤ 0 := by simpa using hsr
            exact lt_of_le_of_ne hle (Int.cast_ne_zero.mpr hrj)
          exact div_pos_of_neg_of_neg hd_neg hr_neg
      obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
        Finset.exists_min_image Rsupp (fun j => d j / (r j : ℚ)) hRsupp_ne
      let α : ℚ := d j₀ / (r j₀ : ℚ)
      have hα_pos : 0 < α := hratio_pos j₀ hj₀_mem
      let d' : Fin N → ℚ := fun j => d j - α * (r j : ℚ)
      have hd'_cone : InOrthantCone A s d' := by
        refine ⟨?_, ?_⟩
        · ext i
          have h1 : Matrix.mulVec (ratMat A) d i = 0 := congr_fun hd_cone.1 i
          have h2 : Matrix.mulVec (ratMat A) (fun j => (r j : ℚ)) i = 0 := by
            simp only [Matrix.mulVec, dotProduct, ratMat, Matrix.map_apply]
            have hker_i : ∑ j : Fin N, A i j * r j = 0 := congr_fun hr_ker i
            exact_mod_cast hker_i
          simp only [Matrix.mulVec, dotProduct, d', Pi.zero_apply] at h1 h2 ⊢
          calc ∑ j : Fin N, ratMat A i j * (d j - α * (r j : ℚ))
              = (∑ j : Fin N, ratMat A i j * d j) -
                α * (∑ j : Fin N, ratMat A i j * (r j : ℚ)) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  congr 1; ext j; ring
            _ = 0 - α * 0 := by rw [h1, h2]
            _ = 0 := by ring
        · intro j
          by_cases hrj : r j = 0
          · simp only [d', hrj, Int.cast_zero, mul_zero, sub_zero]
            exact hd_cone.2 j
          · have hj_mem : j ∈ Rsupp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
            have hle : α ≤ d j / (r j : ℚ) := hj₀_min j hj_mem
            have hsr : (0 : ℚ) ≤ (s j : ℚ) * (r j : ℚ) := by exact_mod_cast hr_sign j
            rcases hs j with hs1 | hs1 <;> rw [hs1] at hsr ⊢
            · have hr_pos : (0 : ℚ) < (r j : ℚ) :=
                lt_of_le_of_ne (by simpa using hsr) (Ne.symm (Int.cast_ne_zero.mpr hrj))
              have hmul : α * (r j : ℚ) ≤ d j := (le_div_iff₀ hr_pos).mp hle
              simp only [d', Int.cast_one, one_mul]
              linarith
            · have hr_neg : (r j : ℚ) < 0 :=
                lt_of_le_of_ne (by simpa using hsr) (Int.cast_ne_zero.mpr hrj)
              have hmul : d j ≤ α * (r j : ℚ) := (le_div_iff_of_neg hr_neg).mp hle
              simp only [d', Int.cast_neg, Int.cast_one, neg_mul, one_mul]
              linarith
      have hsub' : vecSupp d' ⊆ vecSupp d := by
        intro j hj
        simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hdj0
        apply hj
        have hrj0 : r j = 0 := by
          by_contra hrj
          have hj_mem : j ∈ vecSupp d := hRsupp_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩)
          simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
          exact hj_mem hdj0
        simp [d', hdj0, hrj0]
      have hj₀_not_mem : j₀ ∉ vecSupp d' := by
        simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        have hrj₀ : (r j₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_filter.mp hj₀_mem).2
        simp [d', α, div_mul_cancel₀ _ hrj₀]
      have hcard_lt : (vecSupp d').card < c := by
        rw [← hc]
        exact Finset.card_lt_card ⟨hsub', fun h => hj₀_not_mem (h (hRsupp_sub hj₀_mem))⟩
      obtain ⟨k', hk', lam', rays', hlam', hrays', hsum'⟩ :=
        ih (vecSupp d').card hcard_lt d' hd'_cone rfl
      refine ⟨k' + 1, by omega, Fin.cons α lam', Fin.cons r rays', ?_, ?_, ?_⟩
      · intro i
        exact Fin.cases hα_pos hlam' i
      · intro i
        exact Fin.cases ⟨hr_ker, hr_ne, hr_sign, hr_bound⟩ hrays' i
      · intro j
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hsum' j]
        simp [d']

/-- Given a rational reference vector `x*` and an integer solution `x₀` to `A *ᵥ x = b`, there
exists a non-negative integer solution `y` minimizing the `L1` distance to `x*`. -/
lemma exists_l1_closest_nat_solution {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (b : Fin m → ℤ) (xstar : Fin N → ℚ) (x₀ : Fin N → ℕ)
    (hx₀ : Matrix.mulVec A (fun j => (x₀ j : ℤ)) = b) :
    ∃ y : Fin N → ℕ,
      Matrix.mulVec A (fun j => (y j : ℤ)) = b ∧
      ∀ z : Fin N → ℕ, Matrix.mulVec A (fun j => (z j : ℤ)) = b →
        ∑ j : Fin N, |(y j : ℚ) - xstar j| ≤ ∑ j : Fin N, |(z j : ℚ) - xstar j| := by
  classical
  let D : ℕ := ∏ j : Fin N, (xstar j).den
  have hD_pos : 0 < D := Finset.prod_pos (fun j _ => (xstar j).den_pos)
  have hD_qpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
  let f : (Fin N → ℕ) → ℕ := fun z =>
    ∑ j : Fin N, Int.natAbs ((D : ℤ) * (z j : ℤ) - ((D / (xstar j).den : ℕ) : ℤ) * (xstar j).num)
  have hf : ∀ z : Fin N → ℕ,
      (f z : ℚ) = (D : ℚ) * ∑ j : Fin N, |(z j : ℚ) - xstar j| := by
    intro z
    rw [Finset.mul_sum]
    simp only [f, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdvd : (xstar j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul_den : ((D / (xstar j).den : ℕ) : ℚ) * ((xstar j).num : ℚ) = (D : ℚ) * xstar j := by
      rw [← Rat.mul_den_eq_num (xstar j)]
      have h1 : ((D / (xstar j).den : ℕ) : ℚ) * ((xstar j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc
        ((D / (xstar j).den : ℕ) : ℚ) * (xstar j * ((xstar j).den : ℚ))
            = (((D / (xstar j).den : ℕ) : ℚ) * ((xstar j).den : ℚ)) * xstar j := by ring
        _ = (D : ℚ) * xstar j := by rw [h1]
    have hnatAbs : ∀ a : ℤ, ((a.natAbs : ℕ) : ℚ) = |(a : ℚ)| := by
      intro a
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hnatAbs]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [hmul_den, ← mul_sub, abs_mul, abs_of_pos hD_qpos]
  let P : ℕ → Prop := fun k =>
    ∃ y : Fin N → ℕ, Matrix.mulVec A (fun j => (y j : ℤ)) = b ∧ f y = k
  have hP : ∃ k, P k := ⟨f x₀, x₀, hx₀, rfl⟩
  obtain ⟨y, hy_sol, hy_f⟩ := Nat.find_spec hP
  refine ⟨y, hy_sol, fun z hz_sol => ?_⟩
  have hle_nat : f y ≤ f z := by
    rw [hy_f]
    exact Nat.find_min' hP ⟨z, hz_sol, rfl⟩
  have hle_q : (f y : ℚ) ≤ (f z : ℚ) := Nat.cast_le.mpr hle_nat
  rw [hf y, hf z] at hle_q
  exact le_of_mul_le_mul_left hle_q hD_qpos

/-- **Bounded Non-Negative Integer Solution Theorem**: If `A *ᵥ x = b` admits a non-negative
integer solution, where `A` has row `L1` norms `≤ R` (`1 ≤ R`) and `|b i| ≤ Bnd`, then it
admits a non-negative integer solution `y` with every entry bounded by
`(m * Bnd + N) * R ^ m`. -/
theorem exists_bounded_nat_solution {m N R Bnd : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (b : Fin m → ℤ) (hA : rowL1Bound A R) (hR : 1 ≤ R) (hb : ∀ i, |b i| ≤ (Bnd : ℤ))
    (x₀ : Fin N → ℕ) (hx₀ : Matrix.mulVec A (fun j => (x₀ j : ℤ)) = b) :
    ∃ y : Fin N → ℕ,
      Matrix.mulVec A (fun j => (y j : ℤ)) = b ∧
      ∀ j : Fin N, y j ≤ (m * Bnd + N) * R ^ m := by
  have hx₀_rat : Matrix.mulVec (ratMat A) (fun j => (x₀ j : ℚ)) = fun i => (b i : ℚ) := by
    funext i
    have hi := congr_fun hx₀ i
    simp only [ratMat, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    rw [← hi]
    push_cast
    rfl
  obtain ⟨xstar, hxstar_nonneg, hxstar_sol, hxstar_indep⟩ :=
    exists_basic_solution A b (fun j => (x₀ j : ℚ)) (fun j => Nat.cast_nonneg _) hx₀_rat
  have hxstar_bound := basic_solution_entry_bound A b hA hb xstar hxstar_sol hxstar_indep
  obtain ⟨y, hy_sol, hy_min⟩ := exists_l1_closest_nat_solution A b xstar x₀ hx₀
  refine ⟨y, hy_sol, ?_⟩
  have hy_rat : Matrix.mulVec (ratMat A) (fun j => (y j : ℚ)) = fun i => (b i : ℚ) := by
    funext i
    have hi := congr_fun hy_sol i
    simp only [ratMat, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    rw [← hi]
    push_cast
    rfl
  let d : Fin N → ℚ := fun j => (y j : ℚ) - xstar j
  let s : Fin N → ℤ := fun j => if 0 ≤ d j then 1 else -1
  have hs : ∀ j, s j = 1 ∨ s j = -1 := by
    intro j
    dsimp [s]
    split_ifs <;> simp
  have hd_cone : InOrthantCone A s d := by
    refine ⟨?_, ?_⟩
    · have hfun : d = (fun j => (y j : ℚ)) - xstar := rfl
      rw [hfun, Matrix.mulVec_sub, hy_rat, hxstar_sol, sub_self]
    · intro j
      dsimp [s]
      split_ifs with h
      · simp [h]
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
        linarith
  obtain ⟨k, hk, lam, rays, hlam_pos, hrays, hd_eq⟩ :=
    orthant_cone_decomp A hA hR s hs d hd_cone
  have hlam_lt : ∀ i : Fin k, lam i < 1 := by
    intro i₀
    by_contra hge
    push Not at hge
    have hsd_sub : ∀ j, 0 ≤ (s j : ℚ) * (d j - (rays i₀ j : ℚ)) := by
      intro j
      rw [hd_eq j]
      have hsplit : (∑ i : Fin k, lam i * (rays i j : ℚ)) - (rays i₀ j : ℚ) =
          (lam i₀ - 1) * (rays i₀ j : ℚ) +
          ∑ i ∈ Finset.univ.erase i₀, lam i * (rays i j : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        ring
      rw [hsplit, mul_add, Finset.mul_sum]
      apply add_nonneg
      · have hsr : 0 ≤ (s j : ℚ) * (rays i₀ j : ℚ) := by
          exact_mod_cast (hrays i₀).2.2.1 j
        nlinarith
      · apply Finset.sum_nonneg
        intro i _
        have hsr : 0 ≤ (s j : ℚ) * (rays i j : ℚ) := by
          exact_mod_cast (hrays i).2.2.1 j
        have hl : 0 < lam i := hlam_pos i
        nlinarith
    have hy_sub_nonneg : ∀ j, 0 ≤ (y j : ℤ) - rays i₀ j := by
      intro j
      have h1 := hsd_sub j
      have h2 : 0 ≤ (s j : ℚ) * (rays i₀ j : ℚ) := by
        exact_mod_cast (hrays i₀).2.2.1 j
      have hxnn : 0 ≤ xstar j := hxstar_nonneg j
      have hq : (0 : ℚ) ≤ (y j : ℚ) - (rays i₀ j : ℚ) := by
        rcases hs j with h | h
        · rw [h] at h1
          simp only [Int.cast_one, one_mul] at h1
          dsimp [d] at h1
          linarith
        · rw [h] at h2
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h2
          have : (0 : ℚ) ≤ (y j : ℚ) := Nat.cast_nonneg _
          linarith
      exact_mod_cast hq
    let z : Fin N → ℕ := fun j => ((y j : ℤ) - rays i₀ j).toNat
    have hz_cast : ∀ j, (z j : ℤ) = (y j : ℤ) - rays i₀ j := fun j =>
      Int.toNat_of_nonneg (hy_sub_nonneg j)
    have hz_sol : Matrix.mulVec A (fun j => (z j : ℤ)) = b := by
      have hfun : (fun j => (z j : ℤ)) = (fun j => (y j : ℤ)) - rays i₀ := by
        funext j; exact hz_cast j
      rw [hfun, Matrix.mulVec_sub, hy_sol, (hrays i₀).1, sub_zero]
    have hterm : ∀ j, |(z j : ℚ) - xstar j| = |d j| - |(rays i₀ j : ℚ)| := by
      intro j
      have hz_q : (z j : ℚ) - xstar j = d j - (rays i₀ j : ℚ) := by
        have hc : (z j : ℚ) = (y j : ℚ) - (rays i₀ j : ℚ) := by
          exact_mod_cast hz_cast j
        dsimp [d]; linarith
      rw [hz_q]
      have h1 := hsd_sub j
      have h2 := hd_cone.2 j
      have h3 : 0 ≤ (s j : ℚ) * (rays i₀ j : ℚ) := by exact_mod_cast (hrays i₀).2.2.1 j
      rcases hs j with h | h
      · rw [h] at h1 h2 h3
        simp only [Int.cast_one, one_mul] at h1 h2 h3
        rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
      · rw [h] at h1 h2 h3
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h1 h2 h3
        have h1' : d j - (rays i₀ j : ℚ) ≤ 0 := by linarith
        have h2' : d j ≤ 0 := by linarith
        have h3' : (rays i₀ j : ℚ) ≤ 0 := by linarith
        rw [abs_of_nonpos h1', abs_of_nonpos h2', abs_of_nonpos h3']
        ring
    have hr_pos : 0 < ∑ j : Fin N, |(rays i₀ j : ℚ)| := by
      have hne : rays i₀ ≠ 0 := (hrays i₀).2.1
      have ⟨j₀, hj₀⟩ : ∃ j₀, rays i₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      have hpos : 0 < |(rays i₀ j₀ : ℚ)| := abs_pos.mpr (by exact_mod_cast hj₀)
      exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, hpos⟩
    have hmin := hy_min z hz_sol
    have hsum_eq : ∑ j : Fin N, |(z j : ℚ) - xstar j| =
        (∑ j : Fin N, |(y j : ℚ) - xstar j|) - ∑ j : Fin N, |(rays i₀ j : ℚ)| := by
      simp_rw [hterm, Finset.sum_sub_distrib]
      rfl
    linarith
  intro j
  have hd_bound : |d j| ≤ (N : ℚ) * (R : ℚ) ^ m := by
    rw [hd_eq j]
    calc |∑ i : Fin k, lam i * (rays i j : ℚ)|
        ≤ ∑ i : Fin k, |lam i * (rays i j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (R : ℚ) ^ m := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_pos (hlam_pos i)]
          have h1 : lam i ≤ 1 := le_of_lt (hlam_lt i)
          have h2 : |(rays i j : ℚ)| ≤ (R : ℚ) ^ m := by
            exact_mod_cast (hrays i).2.2.2 j
          have h3 : 0 ≤ |(rays i j : ℚ)| := abs_nonneg _
          nlinarith
      _ = (k : ℚ) * (R : ℚ) ^ m := by simp
      _ ≤ (N : ℚ) * (R : ℚ) ^ m := by gcongr
  have hpow : (R : ℚ) ^ (m - 1) ≤ (R : ℚ) ^ m := by
    exact pow_le_pow_right₀ (by exact_mod_cast hR) (Nat.sub_le m 1)
  have hy_q : (y j : ℚ) ≤ (((m * Bnd + N) * R ^ m : ℕ) : ℚ) := by
    have h1 : (y j : ℚ) = xstar j + d j := by dsimp [d]; ring
    have h2 : xstar j ≤ |xstar j| := le_abs_self _
    have h3 : d j ≤ |d j| := le_abs_self _
    have h4 : |xstar j| ≤ (m : ℚ) * (Bnd : ℚ) * (R : ℚ) ^ m := by
      have hb1 := hxstar_bound j
      have hmb : (0 : ℚ) ≤ (m : ℚ) * (Bnd : ℚ) := by positivity
      nlinarith
    push_cast
    linarith
  exact_mod_cast hy_q

/-! ## Section 6: Exponential Upper Bounds for Normal Curves and String Realizations -/

/-- A specification of prescribed side weights on selected triangle sides (such as boundary
sides or witness-crossing sides) of a triangulation `T`. -/
structure BoundarySpec (T : Triangulation) where
  /-- Number of constrained triangle sides. -/
  numBdry : ℕ
  /-- The constrained half-edges `(t, s)`. -/
  bdrySide : Fin numBdry → Fin T.numTri × Fin 3
  /-- The prescribed side weight on each constrained half-edge. -/
  bdryWeight : Fin numBdry → ℕ

/-- A normal coordinate vector satisfies a boundary specification if its side weights match
the prescribed values on all constrained half-edges. -/
def SatisfiesBoundary (T : Triangulation) (S : BoundarySpec T) (x : NormalCoord T) : Prop :=
  ∀ i : Fin S.numBdry, sideWeight T x (S.bdrySide i).1 (S.bdrySide i).2 = S.bdryWeight i

/-- Reindexing equivalence `Fin (3 * T.numTri) ≃ Fin T.numTri × Fin 3`. -/
def coordEquiv (T : Triangulation) : Fin (3 * T.numTri) ≃ Fin T.numTri × Fin 3 :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 3) (Fin T.numTri)))

/-- Augmented integer constraint matrix combining the interior matching equations of `T` and
the side-weight constraints of `S`, indexed by `Fin (T.numGluing + S.numBdry)` and
`Fin (3 * T.numTri)`. -/
def augmentedMatrix (T : Triangulation) (S : BoundarySpec T) :
    Matrix (Fin (T.numGluing + S.numBdry)) (Fin (3 * T.numTri)) ℤ :=
  fun r c =>
    let p := coordEquiv T c
    if h : r.1 < T.numGluing then
      matchingMatrix T ⟨r.1, h⟩ p
    else
      let i : Fin S.numBdry := ⟨r.1 - T.numGluing, by omega⟩
      if p.1 = (S.bdrySide i).1 ∧ p.2 ≠ (S.bdrySide i).2 then 1 else 0

/-- Augmented right-hand side vector: `0` on interior matching rows and `S.bdryWeight i` on
boundary rows. -/
def augmentedRHS (T : Triangulation) (S : BoundarySpec T) :
    Fin (T.numGluing + S.numBdry) → ℤ :=
  fun r =>
    if h : r.1 < T.numGluing then 0
    else (S.bdryWeight ⟨r.1 - T.numGluing, by omega⟩ : ℤ)

/-- Every row of `augmentedMatrix T S` has `L1` norm at most `4`. -/
lemma augmentedMatrix_rowL1Bound (T : Triangulation) (S : BoundarySpec T) :
    rowL1Bound (augmentedMatrix T S) 4 := by
  intro r
  by_cases h : r.1 < T.numGluing
  · have hrew : ∑ c : Fin (3 * T.numTri), |augmentedMatrix T S r c| =
        ∑ p : Fin T.numTri × Fin 3, |matchingMatrix T ⟨r.1, h⟩ p| := by
      refine Fintype.sum_equiv (coordEquiv T) _ _ fun c => ?_
      dsimp only [augmentedMatrix]
      rw [dite_eq_left h]
    rw [hrew]
    exact matchingMatrix_row_l1_le T ⟨r.1, h⟩
  · set i : Fin S.numBdry := ⟨r.1 - T.numGluing, by omega⟩
    have hrew : ∑ c : Fin (3 * T.numTri), |augmentedMatrix T S r c| =
        ∑ p : Fin T.numTri × Fin 3,
          if p.1 = (S.bdrySide i).1 ∧ p.2 ≠ (S.bdrySide i).2 then (1 : ℤ) else 0 := by
      refine Fintype.sum_equiv (coordEquiv T) _ _ fun c => ?_
      dsimp only [augmentedMatrix]
      rw [dite_eq_right h]
      split_ifs <;> simp
    rw [hrew, Fintype.sum_prod_type]
    have hsum :
        ∑ t : Fin T.numTri, ∑ c : Fin 3,
          (if t = (S.bdrySide i).1 ∧ c ≠ (S.bdrySide i).2 then (1 : ℤ) else 0) =
        ∑ c : Fin 3, if c ≠ (S.bdrySide i).2 then (1 : ℤ) else 0 := by
      rw [Finset.sum_eq_single (S.bdrySide i).1]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp
      · intro t _ ht
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [ht]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    have hle : ∑ c : Fin 3, (if c ≠ (S.bdrySide i).2 then (1 : ℤ) else 0) ≤
        ∑ _c : Fin 3, (1 : ℤ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs <;> omega
    calc ∑ c : Fin 3, (if c ≠ (S.bdrySide i).2 then (1 : ℤ) else 0)
        ≤ ∑ _c : Fin 3, (1 : ℤ) := hle
      _ = 3 := by simp
      _ ≤ 4 := by omega

/-- A normal coordinate vector satisfies both the interior matching equations and the boundary
specification if and only if its flattened vector solves the augmented linear system. -/
lemma isMatching_and_boundary_iff (T : Triangulation) (S : BoundarySpec T)
    (x : NormalCoord T) :
    (IsMatching T x ∧ SatisfiesBoundary T S x) ↔
      Matrix.mulVec (augmentedMatrix T S)
        (fun c => (x (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) =
        augmentedRHS T S := by
  have hmul : ∀ r : Fin (T.numGluing + S.numBdry),
      Matrix.mulVec (augmentedMatrix T S)
        (fun c => (x (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) r =
      if h : r.1 < T.numGluing then
        (sideWeight T x (T.gluing ⟨r.1, h⟩).1.1 (T.gluing ⟨r.1, h⟩).1.2 : ℤ) -
        (sideWeight T x (T.gluing ⟨r.1, h⟩).2.1 (T.gluing ⟨r.1, h⟩).2.2 : ℤ)
      else
        (sideWeight T x (S.bdrySide ⟨r.1 - T.numGluing, by omega⟩).1
          (S.bdrySide ⟨r.1 - T.numGluing, by omega⟩).2 : ℤ) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, augmentedMatrix]
    by_cases h : r.1 < T.numGluing
    · simp only [h, ↓reduceDIte]
      have hsum :
          (∑ c : Fin (3 * T.numTri),
            matchingMatrix T ⟨r.1, h⟩ (coordEquiv T c) *
              (x (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) =
          ∑ p : Fin T.numTri × Fin 3,
            matchingMatrix T ⟨r.1, h⟩ p * coordToInt T x p :=
        Equiv.sum_comp (coordEquiv T)
          (fun p => matchingMatrix T ⟨r.1, h⟩ p * coordToInt T x p)
      rw [hsum]
      exact matchingMatrix_mulVec_apply T x ⟨r.1, h⟩
    · simp only [h, ↓reduceDIte]
      set i : Fin S.numBdry := ⟨r.1 - T.numGluing, by omega⟩
      have hsum :
          (∑ c : Fin (3 * T.numTri),
            (if (coordEquiv T c).1 = (S.bdrySide i).1 ∧ (coordEquiv T c).2 ≠ (S.bdrySide i).2
              then (1 : ℤ) else 0) *
              (x (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) =
          ∑ p : Fin T.numTri × Fin 3,
            (if p.1 = (S.bdrySide i).1 ∧ p.2 ≠ (S.bdrySide i).2 then (1 : ℤ) else 0) *
              (x p.1 p.2 : ℤ) :=
        Equiv.sum_comp (coordEquiv T)
          (fun p => (if p.1 = (S.bdrySide i).1 ∧ p.2 ≠ (S.bdrySide i).2 then (1 : ℤ) else 0) *
            (x p.1 p.2 : ℤ))
      rw [hsum, Fintype.sum_prod_type, sideWeight_eq_sum_ne]
      rw [Finset.sum_eq_single (S.bdrySide i).1]
      · simp
      · intro t _ ht
        simp [ht]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  constructor
  · rintro ⟨hm, hb⟩
    funext r
    rw [hmul r]
    simp only [augmentedRHS]
    split_ifs with h
    · have := hm ⟨r.1, h⟩
      omega
    · have := hb ⟨r.1 - T.numGluing, by omega⟩
      exact_mod_cast this
  · intro heq
    constructor
    · intro g
      have hr := congrFun heq ⟨g.1, by omega⟩
      rw [hmul] at hr
      simp only [augmentedRHS, g.2, ↓reduceDIte] at hr
      exact Int.ofNat.inj (sub_eq_zero.mp hr)
    · intro i
      have hr := congrFun heq ⟨T.numGluing + i.1, by omega⟩
      rw [hmul] at hr
      have hnot : ¬ (T.numGluing + i.1 < T.numGluing) := by omega
      simp only [augmentedRHS, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hr
      exact_mod_cast hr

/-- Elementary polynomial-vs-exponential bound used to simplify the normal-coordinate bound. -/
lemma poly_mul_four_pow_le_two_pow (t g b B : ℕ) :
    3 * t * ((g + b) * B + 3 * t) * 4 ^ (g + b) ≤ 2 ^ (4 * (t + g + b + B) + 4) := by
  set S := t + g + b + B
  have h1 : ∀ n : ℕ, 3 * n ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | n
      · norm_num
      · have hpow : 2 ^ (n + 1 + 1 + 1) = 2 * 2 ^ (n + 1 + 1) := by ring
        omega
  have h2 : ∀ n : ℕ, n ^ 2 + 3 * n ≤ 2 ^ (n + 3) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | n
      · norm_num
      · norm_num
      · have hpow : 2 ^ (n + 1 + 1 + 1 + 3) = 2 * 2 ^ (n + 1 + 1 + 3) := by ring
        nlinarith
  have ht : 3 * t ≤ 2 ^ (S + 1) :=
    le_trans (by omega) (h1 S)
  have hmid : (g + b) * B + 3 * t ≤ 2 ^ (S + 3) := by
    have hgb : (g + b) * B ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have h3t : 3 * t ≤ 3 * S := by omega
    calc
      (g + b) * B + 3 * t ≤ S * S + 3 * S := Nat.add_le_add hgb h3t
      _ = S ^ 2 + 3 * S := by ring
      _ ≤ 2 ^ (S + 3) := h2 S
  have h4 : 4 ^ (g + b) ≤ 2 ^ (2 * S) := by
    calc
      4 ^ (g + b) = (2 ^ 2) ^ (g + b) := by norm_num
      _ = 2 ^ (2 * (g + b)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    3 * t * ((g + b) * B + 3 * t) * 4 ^ (g + b)
        ≤ 2 ^ (S + 1) * 2 ^ (S + 3) * 2 ^ (2 * S) :=
      Nat.mul_le_mul (Nat.mul_le_mul ht hmid) h4
    _ = 2 ^ (4 * S + 4) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- **Bounded Normal Coordinate Theorem**: If a triangulated normal curve system with boundary
weights at most `Bnd` is feasible, then it admits a valid non-negative integer normal
coordinate vector with every entry bounded by
`((T.numGluing + S.numBdry) * Bnd + 3 * T.numTri) * 4 ^ (T.numGluing + S.numBdry)`. -/
theorem exists_bounded_normalCoord (T : Triangulation) (S : BoundarySpec T) (Bnd : ℕ)
    (hB : ∀ i, S.bdryWeight i ≤ Bnd) (x₀ : NormalCoord T)
    (hx₀_match : IsMatching T x₀) (hx₀_bdry : SatisfiesBoundary T S x₀) :
    ∃ y : NormalCoord T,
      IsMatching T y ∧
      SatisfiesBoundary T S y ∧
      ∀ t c, y t c ≤
        ((T.numGluing + S.numBdry) * Bnd + 3 * T.numTri) * 4 ^ (T.numGluing + S.numBdry) := by
  have hb : ∀ r, |augmentedRHS T S r| ≤ (Bnd : ℤ) := by
    intro r
    simp only [augmentedRHS]
    split_ifs
    · simp
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hB _
  have hx₀' : Matrix.mulVec (augmentedMatrix T S)
      (fun c => (x₀ (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) = augmentedRHS T S :=
    (isMatching_and_boundary_iff T S x₀).mp ⟨hx₀_match, hx₀_bdry⟩
  obtain ⟨y', hy'_sol, hy'_bnd⟩ := exists_bounded_nat_solution
    (augmentedMatrix T S) (augmentedRHS T S) (augmentedMatrix_rowL1Bound T S) (by omega) hb
    (fun c => x₀ (coordEquiv T c).1 (coordEquiv T c).2) hx₀'
  let y : NormalCoord T := fun t c => y' ((coordEquiv T).symm (t, c))
  have hy_eq : (fun c => (y (coordEquiv T c).1 (coordEquiv T c).2 : ℤ)) = fun j => (y' j : ℤ) := by
    funext c
    simp [y]
  have ⟨hy_match, hy_bdry⟩ :=
    (isMatching_and_boundary_iff T S y).mpr (by rw [hy_eq]; exact hy'_sol)
  exact ⟨y, hy_match, hy_bdry, fun t c => hy'_bnd ((coordEquiv T).symm (t, c))⟩

/-- **Exponential Upper Bound on Total Normal Arcs**: Any feasible normal curve system on `T`
with boundary weights at most `Bnd` admits a realization with at most
`2 ^ (4 * (T.numTri + T.numGluing + S.numBdry + Bnd) + 4)` total normal arcs. -/
theorem exists_exp_bounded_totalArcs (T : Triangulation) (S : BoundarySpec T) (Bnd : ℕ)
    (hB : ∀ i, S.bdryWeight i ≤ Bnd) (x₀ : NormalCoord T)
    (hx₀_match : IsMatching T x₀) (hx₀_bdry : SatisfiesBoundary T S x₀) :
    ∃ y : NormalCoord T,
      IsMatching T y ∧
      SatisfiesBoundary T S y ∧
      totalArcs T y ≤ 2 ^ (4 * (T.numTri + T.numGluing + S.numBdry + Bnd) + 4) := by
  obtain ⟨y, hy_match, hy_bdry, hy_bound⟩ :=
    exists_bounded_normalCoord T S Bnd hB x₀ hx₀_match hx₀_bdry
  refine ⟨y, hy_match, hy_bdry, ?_⟩
  calc
    totalArcs T y = ∑ t : Fin T.numTri, ∑ c : Fin 3, y t c := rfl
    _ ≤ ∑ _t : Fin T.numTri, ∑ _c : Fin 3,
        (((T.numGluing + S.numBdry) * Bnd + 3 * T.numTri) * 4 ^ (T.numGluing + S.numBdry)) := by
      gcongr with t _ c _
      exact hy_bound t c
    _ = 3 * T.numTri * ((T.numGluing + S.numBdry) * Bnd + 3 * T.numTri) *
        4 ^ (T.numGluing + S.numBdry) := by
      simp [Finset.sum_const, Finset.card_univ]
      ring
    _ ≤ 2 ^ (4 * (T.numTri + T.numGluing + S.numBdry + Bnd) + 4) :=
      poly_mul_four_pow_le_two_pow T.numTri T.numGluing S.numBdry Bnd

/-- A triangulated normal-curve witness for a string realization of an `n`-vertex graph, with
quadratic triangulation size and linear boundary-weight bound. -/
structure TriangulatedStringRealization (n C₁ C₂ C₃ C₄ : ℕ) where
  /-- Underlying triangulation of the witness complement. -/
  tri : Triangulation
  /-- Boundary crossing specification determined by the witness intersections. -/
  bdry : BoundarySpec tri
  /-- Quadratic bound on the number of triangles. -/
  numTri_le : tri.numTri ≤ C₁ * n ^ 2
  /-- Quadratic bound on the number of interior gluings. -/
  numGluing_le : tri.numGluing ≤ C₂ * n ^ 2
  /-- Quadratic bound on the number of constrained boundary sides. -/
  numBdry_le : bdry.numBdry ≤ C₃ * n ^ 2
  /-- Linear bound on prescribed boundary side weights. -/
  bdryWeight_le : ∀ i, bdry.bdryWeight i ≤ C₄ * n
  /-- Existence of an initial valid normal coordinate realization. -/
  coord : NormalCoord tri
  coord_matching : IsMatching tri coord
  coord_boundary : SatisfiesBoundary tri bdry coord

/-- **Exponential Upper Bound on String Realizations**: Every triangulated string realization
on `n` vertices admits a valid normal-curve realization whose total arc count (and hence
total edge-crossing count) is at most `2 ^ (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4)`. -/
theorem exists_stringRealization_exp_bound {n C₁ C₂ C₃ C₄ : ℕ}
    (W : TriangulatedStringRealization n C₁ C₂ C₃ C₄) :
    ∃ y : NormalCoord W.tri,
      IsMatching W.tri y ∧
      SatisfiesBoundary W.tri W.bdry y ∧
      totalArcs W.tri y ≤ 2 ^ (4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4) := by
  obtain ⟨y, hy_match, hy_bdry, hy_arcs⟩ :=
    exists_exp_bounded_totalArcs W.tri W.bdry (C₄ * n) W.bdryWeight_le
      W.coord W.coord_matching W.coord_boundary
  refine ⟨y, hy_match, hy_bdry, le_trans hy_arcs (Nat.pow_le_pow_right (by omega) ?_)⟩
  have h1 := W.numTri_le
  have h2 := W.numGluing_le
  have h3 := W.numBdry_le
  calc 4 * (W.tri.numTri + W.tri.numGluing + W.bdry.numBdry + C₄ * n) + 4
      ≤ 4 * (C₁ * n ^ 2 + C₂ * n ^ 2 + C₃ * n ^ 2 + C₄ * n) + 4 := by omega
    _ = 4 * (C₁ + C₂ + C₃) * n ^ 2 + 4 * C₄ * n + 4 := by ring

end PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves
