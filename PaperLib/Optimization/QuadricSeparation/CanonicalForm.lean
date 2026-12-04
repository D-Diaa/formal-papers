module

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Optimization.QuadricSeparation.Defs

import Mathlib.Order.Prod.Lex.Basic

/-!
# Affine Canonical Forms of Real Inhomogeneous Quadrics

For finite-dimensional real inhomogeneous quadratic forms
`Matrix.inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀` with symmetric `A`, this module
establishes the affine classification into two canonical normal forms via real orthogonal spectral
diagonalization (`Matrix.IsHermitian.eigenvectorBasis`), rescaling nonzero eigenvalues to `±1`,
completing the square, and reducing any remaining linear tail on the nullspace:

1. **Canonical normal forms**:
   `PaperLib.Optimization.QuadricSeparation.signedDiagQuad k m c`
   (`-∑_{i < k} yᵢ² + ∑_{k ≤ i < m} yᵢ² + c`) and
   `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad k m`
   (`-∑_{i < k} yᵢ² + ∑_{k ≤ i < m} yᵢ² + y_m` for `m < n`) on `Fin n → ℝ`, with definitional and
   evaluation lemmas.
2. **Affine classification
   (`PaperLib.Optimization.QuadricSeparation.exists_affineEquiv_inhomogQuad_canonicalForm`)**:
   every `Matrix.inhomogQuad A a a₀` (`A.IsSymm`) on `Fin n → ℝ` is equivalent under an invertible
   real affine transformation `e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)` to either:
   - `signedDiagQuad k m c` for some `k ≤ m ≤ n` and `c : ℝ`; or
   - `signedDiagLinearQuad k m` for some `k ≤ m < n`.

## Main declarations

- `PaperLib.Optimization.QuadricSeparation.signedDiagQuad`,
  `PaperLib.Optimization.QuadricSeparation.signedDiagQuad_def`,
  `PaperLib.Optimization.QuadricSeparation.signedDiagQuad_apply`,
  `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad`,
  `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad_def`,
  `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad_apply`: canonical quadratic normal
  forms on `Fin n → ℝ`.
- `PaperLib.Optimization.QuadricSeparation.exists_affineEquiv_inhomogQuad_canonicalForm`: two-case
  affine classification of real symmetric inhomogeneous quadratic forms on `Fin n → ℝ`.
-/

public section

open Set Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PaperLib.Optimization.QuadricSeparation

/-! ### Canonical Quadratic Normal Forms -/

section CanonicalDefs

/-- Signed diagonal quadratic normal form on `Fin n → ℝ`:
`-∑_{i < k} xᵢ² + ∑_{k ≤ i < m} xᵢ² + c`. -/
def signedDiagQuad {n : ℕ} (k m : ℕ) (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2) + c

/-- Definitional expansion of `PaperLib.Optimization.QuadricSeparation.signedDiagQuad`. -/
lemma signedDiagQuad_def {n : ℕ} (k m : ℕ) (c : ℝ) :
    signedDiagQuad (n := n) k m c = fun x ↦
      -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2) + c := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.QuadricSeparation.signedDiagQuad`. -/
@[simp, grind =]
lemma signedDiagQuad_apply {n : ℕ} (k m : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    signedDiagQuad k m c x =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (x i) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (x i) ^ 2) + c := by
  rfl

/-- Signed diagonal quadratic plus linear coordinate normal form on `Fin n → ℝ`:
`-∑_{i < k} xᵢ² + ∑_{k ≤ i < m} xᵢ² + x_m` (when `m < n`). -/
def signedDiagLinearQuad {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) : ℝ :=
  signedDiagQuad k m 0 x + if hm : m < n then x ⟨m, hm⟩ else 0

/-- Definitional expansion of `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad`. -/
lemma signedDiagLinearQuad_def {n : ℕ} (k m : ℕ) :
    signedDiagLinearQuad (n := n) k m = fun x ↦
      signedDiagQuad k m 0 x + if hm : m < n then x ⟨m, hm⟩ else 0 := by
  rfl

/-- Evaluation formula for `PaperLib.Optimization.QuadricSeparation.signedDiagLinearQuad`. -/
@[simp, grind =]
lemma signedDiagLinearQuad_apply {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) :
    signedDiagLinearQuad k m x =
      signedDiagQuad k m 0 x + if hm : m < n then x ⟨m, hm⟩ else 0 := by
  rfl

end CanonicalDefs

/-! ### Affine Classification of Symmetric Inhomogeneous Quadrics -/

section Classification

private theorem spectralDiagLinearEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) :
    ∃ (σ : Fin n ≃ Fin n) (s : Fin n → ℝ) (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)),
      (∀ i : Fin n,
        (hH.eigenvalues (σ i) < 0 ∧ s i = -1) ∨
        (0 < hH.eigenvalues (σ i) ∧ s i = 1) ∨
        (hH.eigenvalues (σ i) = 0 ∧ s i = 0)) ∧
      (∀ i j : Fin n, i ≤ j →
        (s i = -1 ∨ s j ≠ -1) ∧ (s i ≠ 0 ∨ s j = 0)) ∧
      ∀ y : Fin n → ℝ, (L y) ⬝ᵥ A *ᵥ (L y) = ∑ i : Fin n, s i * (y i) ^ 2 := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH.eigenvectorBasis
  let μ : Fin n → ℝ := hH.eigenvalues
  let rankKey : Fin n → ℕ := fun i ↦ if μ i < 0 then 0 else if 0 < μ i then 1 else 2
  let σ : Fin n ≃ Fin n := Tuple.sort (fun i ↦ toLex (rankKey i, i))
  have hσ_mono : Monotone (fun i ↦ toLex (rankKey (σ i), σ i)) :=
    Tuple.monotone_sort (fun i ↦ toLex (rankKey i, i))
  let s : Fin n → ℝ := fun i ↦
    if μ (σ i) < 0 then -1 else if 0 < μ (σ i) then 1 else 0
  let scale : Fin n → ℝ := fun i ↦
    if μ (σ i) < 0 then (Real.sqrt (-μ (σ i)))⁻¹
    else if 0 < μ (σ i) then (Real.sqrt (μ (σ i)))⁻¹
    else 1
  have hscale_ne : ∀ i : Fin n, scale i ≠ 0 := fun i ↦ by
    dsimp [scale]
    split_ifs with hneg hpos
    · exact inv_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
    · exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    · exact one_ne_zero
  let scaleEquiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y i ↦ scale i * y i
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun r y ↦ funext fun i ↦ by simp [mul_left_comm]
      invFun := fun z i ↦ (scale i)⁻¹ * z i
      left_inv := fun y ↦ funext fun i ↦ by
        simp [← mul_assoc, inv_mul_cancel₀ (hscale_ne i)]
      right_inv := fun z ↦ funext fun i ↦ by
        simp [← mul_assoc, mul_inv_cancel₀ (hscale_ne i)] }
  let permEquiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) σ
  let lpEquiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    scaleEquiv.trans
      (permEquiv.trans (lpEquiv.symm.trans (b.repr.symm.toLinearEquiv.trans lpEquiv)))
  refine ⟨σ, s, L, fun i ↦ ?_, fun i j hij ↦ ?_, fun y ↦ ?_⟩
  · dsimp [s]
    rcases lt_trichotomy (μ (σ i)) 0 with hneg | hzero | hpos
    · exact Or.inl ⟨hneg, by simp [hneg]⟩
    · exact Or.inr (Or.inr ⟨hzero, by simp [hzero]⟩)
    · refine Or.inr (Or.inl ⟨hpos, ?_⟩)
      simp [not_lt_of_gt hpos, hpos]
  · have hlex := hσ_mono hij
    have hkey : rankKey (σ i) ≤ rankKey (σ j) := by
      rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    dsimp [s, rankKey] at hkey ⊢
    split_ifs at hkey ⊢ <;> (try omega) <;> norm_num
  · let z : Fin n → ℝ := fun j ↦ scale (σ.symm j) * y (σ.symm j)
    have hLy : L y = (b.repr.symm (WithLp.toLp 2 z)).ofLp := by
      dsimp [L, scaleEquiv, permEquiv, lpEquiv, LinearEquiv.piCongrLeft,
        LinearEquiv.piCongrLeft', z]
      exact congrArg (fun f ↦ (b.repr.symm (WithLp.toLp 2 f)).ofLp)
        (funext fun j ↦ by simp)
    have hspec : (b.repr.symm (WithLp.toLp 2 z)).ofLp ⬝ᵥ
        A *ᵥ (b.repr.symm (WithLp.toLp 2 z)).ofLp =
        ∑ j : Fin n, μ j * (z j) ^ 2 := by
      have hrepr : b.repr.symm (WithLp.toLp 2 z) = ∑ j : Fin n, z j • b j := by
        apply b.repr.injective
        ext j
        simp [b.repr_self, Pi.single_apply]
      rw [hrepr]
      have hof : (∑ j : Fin n, z j • b j).ofLp = ∑ j : Fin n, z j • (b j).ofLp := by
        ext r; simp
      rw [hof, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_dotProduct, Finset.sum_eq_single j]
      · rw [mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hnorm1 : (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
          have hn := b.orthonormal.1 j
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos zero_lt_one] at hn
          simpa [dotProduct, sq] using hn.symm
        rw [hnorm1]
        ring
      · intro l _ hlj
        rw [mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have horth : (b l).ofLp ⬝ᵥ (b j).ofLp = 0 := by
          have ho := b.orthonormal.2 hlj
          dsimp only at ho
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
          exact ho
        rw [horth]
        ring
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hLy, hspec, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z, s, scale]
    rw [Equiv.symm_apply_apply]
    rcases lt_trichotomy (μ (σ i)) 0 with hneg | hzero | hpos
    · simp only [hneg, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt (neg_pos.mpr hneg).le]
      field_simp [hneg.ne']
      rw [mul_div_cancel_left₀ _ hneg.ne]
    · simp [hzero]
    · simp only [not_lt_of_gt hpos, hpos, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']

private theorem linearTailEquiv {n m : ℕ} (d : Fin n → ℝ)
    (hd : ∃ j : Fin n, m ≤ j.val ∧ d j ≠ 0) :
    ∃ (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hm' : m < n),
      (∀ i : Fin n, i.val < m → ∀ w : Fin n → ℝ, T w i = w i) ∧
      ∀ w : Fin n → ℝ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.val), d j * T w j = w ⟨m, hm'⟩ := by
  classical
  obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hd
  have hm' : m < n := lt_of_le_of_lt hj₀_ge j₀.isLt
  let mFin : Fin n := ⟨m, hm'⟩
  let swapIdx : Fin n ≃ Fin n := Equiv.swap mFin j₀
  let d' : Fin n → ℝ := fun i ↦ d (swapIdx i)
  have hd'_m : d' mFin ≠ 0 := by
    dsimp [d', swapIdx]
    rwa [Equiv.swap_apply_left]
  let P : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i ↦
        if i = mFin then
          (d' mFin)⁻¹ *
            (u mFin - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val), d' j * u j)
        else u i
      map_add' := fun u v ↦ funext fun i ↦ by
        simp only [Pi.add_apply]
        by_cases hi : i = mFin
        · have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m + 1 ≤ x.val),
              d' x * (u x + v x)) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m + 1 ≤ x.val), d' x * u x) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ m + 1 ≤ x.val), d' x * v x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          simp only [hi, ↓reduceIte, hsum]
          ring
        · simp [hi]
      map_smul' := fun r u ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hi : i = mFin
        · have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val),
              d' j * (r * u j)) =
              r * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val), d' j * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [hi, ↓reduceIte, hsum]
          ring
        · simp [hi]
      invFun := fun w i ↦
        if i = mFin then
          d' mFin * w mFin +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val), d' j * w j
        else w i
      left_inv := fun u ↦ funext fun i ↦ by
        by_cases hi : i = mFin
        · subst hi
          have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val),
              d' j * (if j = mFin then
                (d' mFin)⁻¹ * (u mFin -
                  ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ m + 1 ≤ l.val), d' l * u l)
              else u j)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val), d' j * u j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ mFin := by
              intro hEq
              have hlt := (Finset.mem_filter.mp hj).2
              subst hEq; simp [mFin] at hlt
            rw [ite_eq_right (fun h ↦ absurd h hne)]
          simp only [↓reduceIte, hsum]
          rw [← mul_assoc, mul_inv_cancel₀ hd'_m, one_mul, sub_add_cancel]
        · simp [hi]
      right_inv := fun w ↦ funext fun i ↦ by
        by_cases hi : i = mFin
        · subst hi
          have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val),
              d' j * (if j = mFin then
                d' mFin * w mFin +
                  ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ m + 1 ≤ l.val), d' l * w l
              else w j)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.val), d' j * w j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ mFin := by
              intro hEq
              have hlt := (Finset.mem_filter.mp hj).2
              subst hEq; simp [mFin] at hlt
            rw [ite_eq_right (fun h ↦ absurd h hne)]
          simp only [↓reduceIte, hsum, add_sub_cancel_right]
          rw [← mul_assoc, inv_mul_cancel₀ hd'_m, one_mul]
        · simp [hi] }
  let S : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) swapIdx
  have hS_apply : ∀ (u : Fin n → ℝ) (i : Fin n), S u i = u (swapIdx i) := fun u i ↦ by
    dsimp [S, LinearEquiv.piCongrLeft, Equiv.piCongrLeft, swapIdx]
    simp
  refine ⟨P.trans S, hm', fun i hi w ↦ ?_, fun w ↦ ?_⟩
  · have h_im : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at hi
    have h_ij₀ : i ≠ j₀ := by intro hEq; subst hEq; omega
    have hswap_i : swapIdx i = i := Equiv.swap_apply_of_ne_of_ne h_im h_ij₀
    change S (P w) i = w i
    rw [hS_apply, hswap_i]
    dsimp [P]
    rw [ite_eq_right (fun h ↦ absurd h h_im)]
  · have hsum_swap :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.val), d j * (P.trans S) w j) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ m ≤ l.val), d' l * P w l := by
      refine Finset.sum_bij (fun j _ ↦ swapIdx j) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ swapIdx.injective h)
        (fun l hl ↦ ⟨swapIdx l, ?_, Equiv.swap_apply_self _ _ _⟩) (fun j _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        dsimp [swapIdx]
        by_cases h1 : j = mFin
        · subst h1; rw [Equiv.swap_apply_left]; exact hj₀_ge
        · by_cases h2 : j = j₀
          · subst h2; rw [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        dsimp [swapIdx]
        by_cases h1 : l = mFin
        · subst h1; rw [Equiv.swap_apply_left]; exact hj₀_ge
        · by_cases h2 : l = j₀
          · subst h2; rw [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hl
      · change d j * S (P w) j = d' (swapIdx j) * P w (swapIdx j)
        rw [hS_apply]
        dsimp [d', swapIdx]
        rw [Equiv.swap_apply_self]
    rw [hsum_swap]
    have hsplit : (Finset.univ.filter fun l : Fin n ↦ m ≤ l.val) =
        insert mFin (Finset.univ.filter fun l : Fin n ↦ m + 1 ≤ l.val) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, mFin]
      omega
    have hnotmem : mFin ∉ Finset.univ.filter (fun l : Fin n ↦ m + 1 ≤ l.val) := by
      simp [mFin]
    rw [hsplit, Finset.sum_insert hnotmem]
    have hrest :
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ m + 1 ≤ l.val), d' l * P w l) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ m + 1 ≤ l.val), d' l * w l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : l ≠ mFin := by
        intro hEq
        have hlt := (Finset.mem_filter.mp hl).2
        subst hEq; simp [mFin] at hlt
      dsimp [P]
      rw [ite_eq_right (fun h ↦ absurd h hne)]
    rw [hrest]
    dsimp [P]
    simp only [↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ hd'_m, one_mul, sub_add_cancel]

/-- **Affine classification of real symmetric inhomogeneous quadratic functions**:
for any `n : ℕ`, symmetric `A : Matrix (Fin n) (Fin n) ℝ`, `a : Fin n → ℝ`, and `a₀ : ℝ`,
there exists an invertible real affine transformation `e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)` such
that `(Matrix.inhomogQuad A a a₀) ∘ e` equals either `signedDiagQuad k m c` (`k ≤ m ≤ n`, `c : ℝ`)
or `signedDiagLinearQuad k m` (`k ≤ m < n`). -/
theorem exists_affineEquiv_inhomogQuad_canonicalForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) :
    ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
      (∃ k m : ℕ, k ≤ m ∧ m ≤ n ∧ ∃ c : ℝ,
        Matrix.inhomogQuad A a a₀ ∘ e = signedDiagQuad k m c) ∨
      (∃ k m : ℕ, k ≤ m ∧ m < n ∧
        Matrix.inhomogQuad A a a₀ ∘ e = signedDiagLinearQuad k m) := by
  classical
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨σ, s, L, hs_vals, hs_mono, hL_quad⟩ := spectralDiagLinearEquiv hH
  let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ s i = -1).card
  let m : ℕ := (Finset.univ.filter fun i : Fin n ↦ s i ≠ 0).card
  have hs_neg_iff : ∀ i : Fin n, s i = -1 ↔ i.val < k := by
    intro i
    have hsub : (Finset.univ.filter fun j : Fin n ↦ s j = -1) =
        Finset.univ.filter fun j : Fin n ↦ j.val < k := by
      have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
        have hk_le : k ≤ n := le_trans (Finset.card_le_univ _) (by simp)
        rw [Finset.card_filter]
        have hsum_eq : (∑ j : Fin n, if j.val < k then 1 else 0) =
            ∑ r ∈ Finset.range n, if r < k then 1 else 0 := by
          refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
            (fun j₁ _ j₂ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_one]
        have hfilter : (Finset.range n).filter (fun r ↦ r < k) = Finset.range k := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilter, Finset.card_range]
      refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [hcard_eq])
      by_contra hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hnot
      have hsub_le : (Finset.univ.filter fun l : Fin n ↦ l.val ≤ j.val) ⊆
          Finset.univ.filter fun l : Fin n ↦ s l = -1 := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases (hs_mono l j (Fin.le_iff_val_le_val.mpr hl)).1 with h1 | h2
        · exact h1
        · exact absurd hj h2
      have hcard1 := Finset.card_le_card hsub_le
      have hcard2 : k + 1 ≤ (Finset.univ.filter fun l : Fin n ↦ l.val ≤ j.val).card := by
        rw [Finset.card_filter]
        have hsum_eq : (∑ l : Fin n, if l.val ≤ j.val then 1 else 0) =
            ∑ r ∈ Finset.range n, if r ≤ j.val then 1 else 0 := by
          refine Finset.sum_bij (fun l _ ↦ l.val) (fun l _ ↦ Finset.mem_range.mpr l.isLt)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_one]
        have hfilter : (Finset.range n).filter (fun r ↦ r ≤ j.val) =
            Finset.range (j.val + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilter, Finset.card_range]
        omega
      omega
    have hmem := Finset.ext_iff.mp hsub i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hs_nz_iff : ∀ i : Fin n, s i ≠ 0 ↔ i.val < m := by
    intro i
    have hm_le : m ≤ n := le_trans (Finset.card_le_univ _) (by simp)
    have hsub : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0) =
        Finset.univ.filter fun j : Fin n ↦ j.val < m := by
      have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m := by
        rw [Finset.card_filter]
        have hsum_eq : (∑ j : Fin n, if j.val < m then 1 else 0) =
            ∑ r ∈ Finset.range n, if r < m then 1 else 0 := by
          refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
            (fun j₁ _ j₂ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_one]
        have hfilter : (Finset.range n).filter (fun r ↦ r < m) = Finset.range m := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilter, Finset.card_range]
      refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [hcard_eq])
      by_contra hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hnot
      have hsub_le : (Finset.univ.filter fun l : Fin n ↦ l.val ≤ j.val) ⊆
          Finset.univ.filter fun l : Fin n ↦ s l ≠ 0 := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        intro hsl
        exact hj ((hs_mono l j (Fin.le_iff_val_le_val.mpr hl)).2.resolve_left (not_not.mpr hsl))
      have hcard1 := Finset.card_le_card hsub_le
      have hcard2 : m + 1 ≤ (Finset.univ.filter fun l : Fin n ↦ l.val ≤ j.val).card := by
        rw [Finset.card_filter]
        have hsum_eq : (∑ l : Fin n, if l.val ≤ j.val then 1 else 0) =
            ∑ r ∈ Finset.range n, if r ≤ j.val then 1 else 0 := by
          refine Finset.sum_bij (fun l _ ↦ l.val) (fun l _ ↦ Finset.mem_range.mpr l.isLt)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_one]
        have hfilter : (Finset.range n).filter (fun r ↦ r ≤ j.val) =
            Finset.range (j.val + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilter, Finset.card_range]
        omega
      omega
    have hmem := Finset.ext_iff.mp hsub i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hk_le_m : k ≤ m := Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hj]; norm_num
  have hm_le_n : m ≤ n := le_trans (Finset.card_le_univ _) (by simp)
  let c : Fin n → ℝ := fun i ↦ 2 * (a ⬝ᵥ L (Pi.single i 1))
  have hlin_expand : ∀ y : Fin n → ℝ, 2 * (a ⬝ᵥ L y) = ∑ i : Fin n, c i * y i := by
    intro y
    have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hy, map_sum, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul]
    dsimp [c]; ring
  let shift : Fin n → ℝ := fun i ↦
    if i.val < k then c i / 2
    else if i.val < m then -(c i / 2)
    else 0
  let const₀ : ℝ :=
    a₀ + (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (c i / 2) ^ 2) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (c i / 2) ^ 2)
  have hcomplete : ∀ u : Fin n → ℝ,
      inhomogQuad A a a₀ (L (u + shift)) =
        signedDiagQuad k m const₀ u +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.val), c j * u j := by
    intro u
    rw [inhomogQuad_apply, hL_quad, hlin_expand]
    have hsplit_all : ∀ g : Fin n → ℝ,
        (∑ i : Fin n, g i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), g i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), g i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), g i) := by
      intro g
      have h12 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), g i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), g i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), g i) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter fun i : Fin n ↦ i.val < m)
          (p := fun i : Fin n ↦ i.val < k)]
        congr 1 <;> refine Finset.sum_congr (by ext i; simp; omega) (fun _ _ ↦ rfl)
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin n ↦ i.val < m), h12]
      congr 1
      refine Finset.sum_congr (by ext i; simp) (fun _ _ ↦ rfl)
    simp only [Pi.add_apply]
    rw [hsplit_all (fun i ↦ s i * (u i + shift i) ^ 2),
      hsplit_all (fun i ↦ c i * (u i + shift i))]
    have hneg_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), s i * (u i + shift i) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), c i * (u i + shift i)) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (u i) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), (c i / 2) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      have hsi : s i = -1 := (hs_neg_iff i).mpr hik
      dsimp [shift]
      simp only [hsi, hik, ↓reduceIte]
      ring
    have hpos_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
          s i * (u i + shift i) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m),
            c i * (u i + shift i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (u i) ^ 2) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < m), (c i / 2) ^ 2) := by
      rw [← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hik, him⟩ := (Finset.mem_filter.mp hi).2
      have hnotk : ¬ i.val < k := not_lt.mpr hik
      have hne0 : s i ≠ 0 := (hs_nz_iff i).mpr him
      have hne1 : s i ≠ -1 := fun h1 ↦ hnotk ((hs_neg_iff i).mp h1)
      have hsi : s i = 1 := by
        rcases hs_vals i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
      dsimp [shift]
      simp only [hsi, hnotk, him, ↓reduceIte]
      ring
    have hzero_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), s i * (u i + shift i) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), c i * (u i + shift i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), c i * u i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : m ≤ i.val := (Finset.mem_filter.mp hi).2
      have hnotk : ¬ i.val < k := by omega
      have hnotm : ¬ i.val < m := not_lt.mpr him
      have hsi : s i = 0 := by
        by_contra hne0
        exact hnotm ((hs_nz_iff i).mp hne0)
      dsimp [shift]
      simp only [hsi, hnotk, hnotm, ↓reduceIte]
      ring
    dsimp [signedDiagQuad, const₀]
    linarith [hneg_sum, hpos_sum, hzero_sum]
  by_cases htail : ∃ j : Fin n, m ≤ j.val ∧ c j ≠ 0
  · obtain ⟨T, hm', hT_pres, hT_lin⟩ := linearTailEquiv c htail
    let mFin : Fin n := ⟨m, hm'⟩
    let shiftAff : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      AffineEquiv.constVAdd ℝ (Fin n → ℝ) (-const₀ • Pi.single mFin (1 : ℝ))
    let e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      shiftAff.trans ((T.toAffineEquiv).trans
        ((AffineEquiv.constVAdd ℝ (Fin n → ℝ) shift).trans L.toAffineEquiv))
    have heval : ∀ w : Fin n → ℝ,
        inhomogQuad A a a₀ (e w) = signedDiagLinearQuad k m w := by
      intro w
      let w' : Fin n → ℝ := (-const₀ • Pi.single mFin (1 : ℝ)) +ᵥ w
      have hew : e w = L (T w' + shift) := by
        change L (shift +ᵥ T w') = L (T w' + shift)
        rw [vadd_eq_add, add_comm]
      rw [hew, hcomplete (T w'), hT_lin w']
      have hquad_eq : signedDiagQuad k m const₀ (T w') = signedDiagQuad k m const₀ w := by
        dsimp [signedDiagQuad]
        congr 1; congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i.val < k := (Finset.mem_filter.mp hi).2
          have him : i.val < m := lt_of_lt_of_le hik hk_le_m
          rw [hT_pres i him w']
          have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
          simp [w', vadd_eq_add, hne]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i.val < m := (Finset.mem_filter.mp hi).2.2
          rw [hT_pres i him w']
          have hne : i ≠ mFin := by intro hEq; subst hEq; simp [mFin] at him
          simp [w', vadd_eq_add, hne]
      rw [hquad_eq]
      have hwm : w' mFin = w mFin - const₀ := by
        simp [w', vadd_eq_add]; ring
      dsimp [signedDiagLinearQuad, signedDiagQuad]
      simp only [hm', ↓reduceDIte]
      change _ + w' mFin = _ + w mFin
      rw [hwm]
      ring
    exact ⟨e, Or.inr ⟨k, m, hk_le_m, hm', funext heval⟩⟩
  · push Not at htail
    let e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      (AffineEquiv.constVAdd ℝ (Fin n → ℝ) shift).trans L.toAffineEquiv
    have heval : ∀ u : Fin n → ℝ,
        inhomogQuad A a a₀ (e u) = signedDiagQuad k m const₀ u := by
      intro u
      have heu : e u = L (u + shift) := by
        change L (shift +ᵥ u) = L (u + shift)
        rw [vadd_eq_add, add_comm]
      rw [heu, hcomplete u]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.val), c j * u j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [htail j (Finset.mem_filter.mp hj).2, zero_mul]
      rw [hzero, add_zero]
    exact ⟨e, Or.inl ⟨k, m, hk_le_m, hm_le_n, const₀, funext heval⟩⟩

end Classification

end PaperLib.Optimization.QuadricSeparation
