module

public import Mathlib.Data.Set.Card
public import PaperLib.NumberTheory.Diophantine.FixedRankMatrices
public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.SmithNormalForm

/-!
# Siegel Reduction and Cylinder Counting for Fixed-Rank Integer Matrices

Under standard Lean axioms, this module establishes the asymptotic upper bound
`Matrix.fixedRankIntCount n k H = O(H ^ (k * n) * Real.log H)` as `H → ∞` for all integers
`1 ≤ k < n`, counting `n × n` integer matrices of rational rank `k` with entrywise supremum norm
at most `H`.

The proof combines four ingredients:
1. Primitive row-basis factorization via rectangular integer Smith normal form and Siegel lattice
   basis reduction (`PaperLib.Diophantine.exists_siegelReduced_factorization_of_rank_eq`), writing
   every rank-`k` matrix `A` as `U * Bᵀ` with `B` having linearly independent Siegel-reduced
   columns in `ℝⁿ`.
2. An orthonormal coordinate quantization and Parseval pigeonhole bound for integer points in a
   Gram–Schmidt cylinder (`PaperLib.Diophantine.card_intVec_gso_cylinder_le`).
3. A summation-by-parts identity rewriting the Siegel dyadic shell exponent sum in terms of
   nonnegative adjacent shell increments (`PaperLib.Diophantine.sum_siegel_exponent_identity`).
4. Dyadic shell decomposition of Gram–Schmidt lengths and backward-substitution entry bounds on
   `U` (`PaperLib.Diophantine.fixedRankIntCount_isBigO`).

## Main results

* `PaperLib.Diophantine.exists_siegelReduced_factorization_of_rank_eq`: factorization `A = U * Bᵀ`
  of any `n × n` integer matrix of rational rank `k` with `B` linearly independent and
  Siegel-reduced.
* `PaperLib.Diophantine.card_intVec_gso_cylinder_le`: finiteness and explicit upper bound on the
  number of integer vectors in a Gram–Schmidt cylinder over an orthonormal `s`-frame in `ℝⁿ`.
* `PaperLib.Diophantine.sum_siegel_exponent_identity`: Abel summation identity for the Siegel
  shell exponent `(k - 1 - 2 * r) * j r`.
* `PaperLib.Diophantine.fixedRankIntCount_isBigO`: for `1 ≤ k < n`,
  `(fun H : ℝ ↦ (Matrix.fixedRankIntCount n k H : ℝ)) =O[Filter.atTop]
    fun H ↦ H ^ (k * n) * Real.log H`.

## References

* Y. R. Katznelson, *Integral matrices of fixed rank*, Proc. Amer. Math. Soc. **120** (1994),
  667–675.
* A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. **261** (1982), 515–534.
-/

public section

namespace PaperLib.Diophantine

open Asymptotics Filter
open scoped Matrix

/-! ### Siegel-Reduced Row-Basis Factorization -/

private lemma rank_rectDiagonal_rat_of_pos {n r : ℕ} (hrn : r ≤ n) {d : Fin r → ℤ}
    (hd : ∀ i : Fin r, 0 < d i) :
    ((Matrix.rectDiagonal n n d).map (Int.castRingHom ℚ)).rank = r := by
  let φ := Int.castRingHom ℚ
  let D : Matrix (Fin n) (Fin n) ℚ := (Matrix.rectDiagonal n n d).map φ
  have hD : D = Matrix.rectDiagonal n n (fun i : Fin r ↦ (d i : ℚ)) := by
    ext i j
    simp only [D, Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
    split_ifs <;> simp [φ]
  let g : (Fin r → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun w i ↦ if hi : (i : ℕ) < r then w ⟨i, hi⟩ else 0
      map_add' := fun w₁ w₂ ↦ by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c w ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hg_inj : Function.Injective g := fun w₁ w₂ hw ↦ by
    ext t; simpa [g, t.isLt] using congr_fun hw (Fin.castLE hrn t)
  have hrange : LinearMap.range D.mulVecLin = LinearMap.range g := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hD]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun t ↦ (d t : ℚ) * v (Fin.castLE hrn t), ?_⟩
      ext i; rw [Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < r <;> simp [g, hi, i.isLt, Fin.castLE]
    · rintro ⟨w, rfl⟩
      refine ⟨fun j ↦ if hj : (j : ℕ) < r then (d ⟨j, hj⟩ : ℚ)⁻¹ * w ⟨j, hj⟩ else 0, ?_⟩
      ext i; rw [Matrix.rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < r
      · have hd_ne : (d ⟨i, hi⟩ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hd ⟨i, hi⟩).ne'
        simp [g, hi, i.isLt, mul_inv_cancel_left₀ hd_ne]
      · simp [g, hi]
  rw [Matrix.rank, hrange, LinearMap.finrank_range_of_inj hg_inj, Module.finrank_fin_fun]

private lemma isUnit_det_map_gl_rat {n : ℕ} (P : GL (Fin n) ℤ) :
    IsUnit (((P : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)).det) := by
  have hdet : ((P : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)).det =
      Int.castRingHom ℚ (P : Matrix (Fin n) (Fin n) ℤ).det := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (Int.castRingHom ℚ) (P : Matrix (Fin n) (Fin n) ℤ)).symm
  rw [hdet]
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit).map (Int.castRingHom ℚ)

private lemma linearIndependent_transpose_colVec_of_minorGcd_ne_zero {k n : ℕ}
    {V : Matrix (Fin k) (Fin n) ℤ} (hV : V.minorGcd ≠ 0) :
    LinearIndependent ℝ Vᵀ.colVec := by
  have hex : ∃ e : Fin k ↪ Fin n, (V.submatrix id e).det ≠ 0 := by
    by_contra h; push Not at h; exact hV (Matrix.minorGcd_eq_zero_iff.mpr h)
  obtain ⟨e, he⟩ := hex
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin k) (Fin k) ℝ := ((V.submatrix id e)ᵀ).map (Int.castRingHom ℝ)
  have hMc : M *ᵥ c = 0 := by
    ext i
    have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x (e i)) hc
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hdet : M.det ≠ 0 := by
    have hmap : M.det = Int.castRingHom ℝ ((V.submatrix id e)ᵀ).det := by
      simpa [M, RingHom.mapMatrix_apply] using
        (RingHom.map_det (Int.castRingHom ℝ) ((V.submatrix id e)ᵀ)).symm
    rw [hmap, Matrix.det_transpose, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr he
  exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet hMc)

/-- Every `n × n` integer matrix `A` of rational rank `k` factors as `A = U * Bᵀ` for integer
matrices `U, B : Matrix (Fin n) (Fin k) ℤ` such that the columns of `B` are linearly independent
over `ℝ` and form a Siegel-reduced basis in `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_siegelReduced_factorization_of_rank_eq {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : (A.map (Int.castRingHom ℚ)).rank = k) :
    ∃ U B : Matrix (Fin n) (Fin k) ℤ,
      A = U * Bᵀ ∧ LinearIndependent ℝ B.colVec ∧ ZLattice.IsSiegelReduced B.colVec := by
  obtain ⟨r, hrn, _, P, Q, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form A
  have hrk : r = k := by
    let φ := Int.castRingHom ℚ
    have hmap := congr_arg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ (M.map φ).rank) hSNF
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_map_gl_rat Q),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map_gl_rat P),
      rank_rectDiagonal_rat_of_pos hrn hd_pos, hA] at hmap
    exact hmap.symm
  subst r
  let U₀ : Matrix (Fin n) (Fin k) ℤ :=
    (↑P⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.rectDiagonal n k d
  let V₀ : Matrix (Fin k) (Fin n) ℤ :=
    Matrix.rectDiagonal k n (fun _ : Fin k ↦ (1 : ℤ)) * (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  have hfac₀ : A = U₀ * V₀ := by
    have hA_eq : A = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.rectDiagonal n n d *
        (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
      calc A = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℤ) * ((P : Matrix (Fin n) (Fin n) ℤ) * A *
              (Q : Matrix (Fin n) (Fin n) ℤ)) * (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
              simp [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.rectDiagonal n n d *
              (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by rw [hSNF]
    have hprod : Matrix.rectDiagonal n k d * Matrix.rectDiagonal k n (fun _ : Fin k ↦ (1 : ℤ)) =
        Matrix.rectDiagonal n n d := by
      simpa using Matrix.rectDiagonal_mul_rectDiagonal n k n d (fun _ ↦ 1)
    rw [hA_eq, ← hprod]
    simp only [U₀, V₀, Matrix.mul_assoc]
  have hgcd : V₀.minorGcd = 1 := by
    rw [Matrix.minorGcd_mul_unit, Matrix.minorGcd_rectDiagonal_ones hrn]
  have hlin₀ : LinearIndependent ℝ V₀ᵀ.colVec :=
    linearIndependent_transpose_colVec_of_minorGcd_ne_zero (by omega)
  obtain ⟨G, hred⟩ := Matrix.exists_gl_isSiegelReduced V₀ᵀ hlin₀
  let B : Matrix (Fin n) (Fin k) ℤ := V₀ᵀ * (G : Matrix (Fin k) (Fin k) ℤ)
  let U : Matrix (Fin n) (Fin k) ℤ := U₀ * (↑G⁻¹ : Matrix (Fin k) (Fin k) ℤ)ᵀ
  refine ⟨U, B, ?_, Matrix.linearIndependent_colVec_mul_gl hlin₀ G, hred⟩
  have hBT : Bᵀ = (G : Matrix (Fin k) (Fin k) ℤ)ᵀ * V₀ := by simp [B, Matrix.transpose_mul]
  calc A = U₀ * V₀ := hfac₀
    _ = U₀ * (((G : Matrix (Fin k) (Fin k) ℤ) * (↑G⁻¹ : Matrix (Fin k) (Fin k) ℤ))ᵀ * V₀) := by
        simp
    _ = U * Bᵀ := by rw [Matrix.transpose_mul, hBT]; simp only [U, Matrix.mul_assoc]

/-! ### Integer-Point Count in a Gram–Schmidt Cylinder -/

private noncomputable def intToEuclid {n : ℕ} (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (v i : ℝ)

private lemma norm_sq_intToEuclid {n : ℕ} (v : Fin n → ℤ) :
    ‖intToEuclid v‖ ^ 2 = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma norm_sq_sub_intToEuclid {n : ℕ} (v v' : Fin n → ℤ) :
    ‖intToEuclid v - intToEuclid v'‖ ^ 2 = ∑ i : Fin n, ((v i : ℝ) - (v' i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma parseval_sq_euclid {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ t : Fin n, inner ℝ x (b t) ^ 2 := by
  rw [← b.sum_sq_norm_inner_right x]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma exists_orthonormalBasis_extending_prefix {n s : ℕ}
    {e : Fin s → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ (t : Fin n) (ht : (t : ℕ) < s), b t = e ⟨t, ht⟩ := by
  let sSet : Set (Fin n) := {t : Fin n | (t : ℕ) < s}
  let v₀ : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if ht : (t : ℕ) < s then e ⟨t, ht⟩ else 0
  have hv_ortho : Orthonormal ℝ (sSet.domRestrict v₀) := by
    rw [orthonormal_iff_ite] at he ⊢
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : (x : ℕ) < s := hx
    have hy' : (y : ℕ) < s := hy
    simp only [Set.domRestrict_apply, v₀, hx', hy', ↓reduceDIte, Subtype.mk.injEq]
    rw [he ⟨x, hx'⟩ ⟨y, hy'⟩]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (⟨x, hx'⟩ : Fin s) ≠ ⟨y, hy'⟩ := fun h ↦ hxy (Fin.ext (by simpa using h))
      simp [hxy, hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, fun t ht ↦ by simpa [v₀, ht] using hb t ht⟩

/-- For `s ≤ n`, an orthonormal family `e : Fin s → EuclideanSpace ℝ (Fin n)`, and real bounds
`L : Fin s → ℝ` and `R` bounded below by `c₀ > 0`, the set `S` of integer vectors `v : Fin n → ℤ`
whose Euclidean image `v_E = WithLp.toLp 2 (fun i ↦ (v i : ℝ))` satisfies
`|inner ℝ v_E (e r)| ≤ L r / 2` for all `r : Fin s` and
`‖v_E - ∑ r : Fin s, inner ℝ v_E (e r) • e r‖ ≤ R` is finite and has cardinality at most
`(4 * n + 3 * ⌈c₀⁻¹⌉) ^ n * (∏ r : Fin s, L r) * R ^ (n - s)`. -/
theorem card_intVec_gso_cylinder_le {n s : ℕ} (hsn : s ≤ n)
    {e : Fin s → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e)
    {L : Fin s → ℝ} {R c₀ : ℝ} (hc₀ : 0 < c₀) (hL : ∀ r : Fin s, c₀ ≤ L r) (hR : c₀ ≤ R) :
    let S : Set (Fin n → ℤ) :=
      {v | (∀ r : Fin s,
            |inner ℝ (WithLp.toLp 2 fun i ↦ (v i : ℝ)) (e r)| ≤ L r / 2) ∧
          ‖(WithLp.toLp 2 fun i ↦ (v i : ℝ)) -
              ∑ r : Fin s, inner ℝ (WithLp.toLp 2 fun i ↦ (v i : ℝ)) (e r) • e r‖ ≤ R}
    S.Finite ∧
      (S.ncard : ℝ) ≤
        (4 * (n : ℝ) + 3 * (⌈c₀⁻¹⌉ : ℝ)) ^ n * (∏ r : Fin s, L r) * R ^ (n - s) := by
  classical
  intro S
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extending_prefix he
  let A : Fin n → ℝ := fun t ↦ if ht : (t : ℕ) < s then L ⟨t, ht⟩ / 2 else R
  have hA_pos : ∀ t : Fin n, 0 < A t := fun t ↦ by
    dsimp only [A]; split_ifs with ht <;> [linarith [hL ⟨t, ht⟩]; linarith]
  have hcoord : ∀ v ∈ S, ∀ t : Fin n, |inner ℝ (intToEuclid v) (b t)| ≤ A t := by
    intro v hv t
    dsimp only [A]
    split_ifs with ht
    · rw [hb t ht]; exact hv.1 ⟨t, ht⟩
    · let vPerp : EuclideanSpace ℝ (Fin n) :=
        intToEuclid v - ∑ r : Fin s, inner ℝ (intToEuclid v) (e r) • e r
      have hinner_eq : inner ℝ (intToEuclid v) (b t) = inner ℝ vPerp (b t) := by
        dsimp only [vPerp]
        rw [inner_sub_left, sum_inner]
        have hzero : ∑ r : Fin s,
            inner ℝ (inner ℝ (intToEuclid v) (e r) • e r) (b t) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hbr : e r = b (Fin.castLE hsn r) := (hb (Fin.castLE hsn r) r.isLt).symm
          have hne : Fin.castLE hsn r ≠ t := fun h ↦ ht (h ▸ r.isLt)
          rw [inner_smul_left, RCLike.conj_to_real, hbr, b.orthonormal.2 hne, mul_zero]
        rw [hzero, sub_zero]
      rw [hinner_eq]
      calc |inner ℝ vPerp (b t)| ≤ ‖vPerp‖ * ‖b t‖ := abs_real_inner_le_norm vPerp (b t)
        _ = ‖vPerp‖ := by rw [b.orthonormal.1 t, mul_one]
        _ ≤ R := hv.2
  have hS_fin : S.Finite := by
    let K : ℝ := ∑ t : Fin n, A t ^ 2
    let B₀ : ℕ := ⌈K⌉₊ + 1
    refine (Finset.finite_toSet
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(B₀ : ℤ)) (B₀ : ℤ))).subset fun v hv ↦ ?_
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hvi_sq : (v i : ℝ) ^ 2 ≤ (B₀ : ℝ) ^ 2 := by
      have h1 : (v i : ℝ) ^ 2 ≤ ∑ j : Fin n, (v j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j : ℝ)) (Finset.mem_univ i)
      have h2 : ∑ j : Fin n, (v j : ℝ) ^ 2 = ∑ t : Fin n, inner ℝ (intToEuclid v) (b t) ^ 2 := by
        rw [← norm_sq_intToEuclid, parseval_sq_euclid b]
      have h3 : ∑ t : Fin n, inner ℝ (intToEuclid v) (b t) ^ 2 ≤ K := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hct := hcoord v hv t
        have hAt := (hA_pos t).le
        nlinarith [sq_abs (inner ℝ (intToEuclid v) (b t)),
          abs_nonneg (inner ℝ (intToEuclid v) (b t))]
      have h4 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
      have h5 : (⌈K⌉₊ : ℝ) ≤ (B₀ : ℝ) ^ 2 := by
        dsimp only [B₀]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈K⌉₊]
      linarith
    have habs : |(v i : ℝ)| ≤ (B₀ : ℝ) := by
      have hB₀_nonneg : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg B₀
      simpa [abs_of_nonneg hB₀_nonneg] using sq_le_sq.mp hvi_sq
    rw [← abs_le]; exact_mod_cast habs
  refine ⟨hS_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s = 0 := Nat.eq_zero_of_le_zero hsn
    subst hs0
    have hcard_le : hS_fin.toFinset.card ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, Nat.sub_self, mul_one]
    exact_mod_cast hcard_le
  · let N : Fin n → ℕ := fun t ↦ ⌈2 * Real.sqrt n * A t⌉₊
    let g : (Fin n → ℤ) → (Fin n → ℤ) :=
      fun v t ↦ ⌊2 * Real.sqrt n * inner ℝ (intToEuclid v) (b t)⌋
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun t : Fin n ↦ Finset.Icc (-(N t : ℤ)) (N t : ℤ)
    have hmaps : ∀ v ∈ hS_fin.toFinset, g v ∈ box := by
      intro v hv
      have hvS : v ∈ S := hS_fin.mem_toFinset.mp hv
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro t
      have hct := hcoord v hvS t
      have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt n := by positivity
      have habs_x : |2 * Real.sqrt n * inner ℝ (intToEuclid v) (b t)| ≤ (N t : ℝ) := by
        calc |2 * Real.sqrt n * inner ℝ (intToEuclid v) (b t)|
            = (2 * Real.sqrt n) * |inner ℝ (intToEuclid v) (b t)| := by
              rw [abs_mul, abs_of_nonneg hsqrt_nonneg]
          _ ≤ 2 * Real.sqrt n * A t := by gcongr
          _ ≤ (N t : ℝ) := Nat.le_ceil _
      obtain ⟨hlow, hhigh⟩ := abs_le.mp habs_x
      exact ⟨Int.le_floor.mpr (by simpa using hlow),
        Int.cast_le (R := ℝ).mp ((Int.floor_le _).trans (by simpa using hhigh))⟩
    have hinj : Set.InjOn g (hS_fin.toFinset : Set (Fin n → ℤ)) := by
      intro v hv v' hv' hgv
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have h2sqrt_pos : 0 < 2 * Real.sqrt n := by positivity
      have hcoord_lt : ∀ t : Fin n,
          inner ℝ (intToEuclid v - intToEuclid v') (b t) ^ 2 < 1 / (4 * (n : ℝ)) := by
        intro t
        have hfl : ⌊2 * Real.sqrt n * inner ℝ (intToEuclid v) (b t)⌋ =
            ⌊2 * Real.sqrt n * inner ℝ (intToEuclid v') (b t)⌋ := congr_fun hgv t
        set x := 2 * Real.sqrt n * inner ℝ (intToEuclid v) (b t)
        set x' := 2 * Real.sqrt n * inner ℝ (intToEuclid v') (b t)
        have h1 : x < x' + 1 := by
          calc x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
            _ = (⌊x'⌋ : ℝ) + 1 := by rw [hfl]
            _ ≤ x' + 1 := by linarith [Int.floor_le x']
        have h2 : x' < x + 1 := by
          calc x' < (⌊x'⌋ : ℝ) + 1 := Int.lt_floor_add_one x'
            _ = (⌊x⌋ : ℝ) + 1 := by rw [hfl]
            _ ≤ x + 1 := by linarith [Int.floor_le x]
        have hdiff_eq : x - x' = 2 * Real.sqrt n *
            inner ℝ (intToEuclid v - intToEuclid v') (b t) := by
          simp only [x, x', inner_sub_left]; ring
        have habs_lt : |inner ℝ (intToEuclid v - intToEuclid v') (b t)| <
            1 / (2 * Real.sqrt n) := by
          rw [lt_div_iff₀ h2sqrt_pos, mul_comm, ← abs_of_pos h2sqrt_pos, ← abs_mul, ← hdiff_eq,
            abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hsq_lt : |inner ℝ (intToEuclid v - intToEuclid v') (b t)| ^ 2 <
            (1 / (2 * Real.sqrt n)) ^ 2 :=
          pow_lt_pow_left₀ habs_lt (abs_nonneg _) two_ne_zero
        rw [sq_abs] at hsq_lt
        refine hsq_lt.trans_eq ?_
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      have hsum_lt : ∑ i : Fin n, ((v i : ℝ) - (v' i : ℝ)) ^ 2 < 1 := by
        rw [← norm_sq_sub_intToEuclid, parseval_sq_euclid b]
        have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        calc ∑ t : Fin n, inner ℝ (intToEuclid v - intToEuclid v') (b t) ^ 2
            < ∑ _t : Fin n, (1 / (4 * (n : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty hne_univ fun t _ ↦ hcoord_lt t
          _ = (n : ℝ) * (1 / (4 * (n : ℝ))) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ = 1 / 4 := by field_simp [hn_pos.ne']
          _ < 1 := by norm_num
      have hint_lt : (∑ i : Fin n, (v i - v' i) ^ 2 : ℤ) < 1 := by exact_mod_cast hsum_lt
      have hint_le : (∑ i : Fin n, (v i - v' i) ^ 2 : ℤ) ≤ 0 := by omega
      ext i
      have hi_nonneg : (v i - v' i) ^ 2 ≤ ∑ j : Fin n, (v j - v' j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j - v' j)) (Finset.mem_univ i)
      have hi0 : (v i - v' i) ^ 2 = 0 := le_antisymm (hi_nonneg.trans hint_le) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have hcard_nat : hS_fin.toFinset.card ≤ ∏ t : Fin n, (2 * N t + 1) := by
      calc hS_fin.toFinset.card ≤ box.card := Finset.card_le_card_of_injOn g hmaps hinj
        _ = ∏ t : Fin n, (Finset.Icc (-(N t : ℤ)) (N t : ℤ)).card := Fintype.card_piFinset _
        _ = ∏ t : Fin n, (2 * N t + 1) :=
            Finset.prod_congr rfl fun t _ ↦ by rw [Int.card_Icc]; omega
    let M : ℤ := ⌈c₀⁻¹⌉
    let C₀ : ℝ := 4 * (n : ℝ) + 3 * (M : ℝ)
    have hMc₀ : 1 ≤ (M : ℝ) * c₀ := by
      calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm
        _ ≤ (M : ℝ) * c₀ := mul_le_mul_of_nonneg_right (Int.le_ceil c₀⁻¹) hc₀.le
    have hM_nonneg : (0 : ℝ) ≤ M := by
      have : (0 : ℝ) < c₀⁻¹ := inv_pos.mpr hc₀
      linarith [Int.le_ceil c₀⁻¹]
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : Real.sqrt n ^ 2 ≤ (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hfactor : ∀ t : Fin n,
        (2 * (N t : ℝ) + 1) ≤ C₀ * (if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) := by
      intro t
      have hNt_lt : (N t : ℝ) < 2 * (n : ℝ) * A t + 1 := by
        calc (N t : ℝ) < 2 * Real.sqrt n * A t + 1 :=
              Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hA_pos t).le)
          _ ≤ 2 * (n : ℝ) * A t + 1 := by have := (hA_pos t).le; nlinarith
      dsimp only [A] at hNt_lt
      split_ifs with ht
      · simp only [ht, ↓reduceDIte] at hNt_lt
        have hLt_pos : 0 < L ⟨t, ht⟩ := hc₀.trans_le (hL ⟨t, ht⟩)
        have h1_le : 1 ≤ (M : ℝ) * L ⟨t, ht⟩ :=
          hMc₀.trans (mul_le_mul_of_nonneg_left (hL ⟨t, ht⟩) hM_nonneg)
        dsimp only [C₀]; nlinarith
      · simp only [ht, ↓reduceDIte] at hNt_lt
        have h1_le : 1 ≤ (M : ℝ) * R := hMc₀.trans (mul_le_mul_of_nonneg_left hR hM_nonneg)
        dsimp only [C₀]; nlinarith
    have hprod_bound : (hS_fin.toFinset.card : ℝ) ≤
        ∏ t : Fin n, (C₀ * if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) := by
      calc (hS_fin.toFinset.card : ℝ)
          ≤ ((∏ t : Fin n, (2 * N t + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ = ∏ t : Fin n, (2 * (N t : ℝ) + 1) := by simp
        _ ≤ ∏ t : Fin n, (C₀ * if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) := by
            gcongr with t _; exact hfactor t
    let eSplit : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsn))
    have hprod_split : (∏ t : Fin n, if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) =
        (∏ r : Fin s, L r) * R ^ (n - s) := by
      rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hval : (eSplit (Sum.inl r) : ℕ) = r.1 := by simp [eSplit]
        simp [hval, r.isLt]
      · trans (∏ _u : Fin (n - s), R)
        · refine Finset.prod_congr rfl fun u _ ↦ ?_
          have hval : (eSplit (Sum.inr u) : ℕ) = s + u.1 := by simp [eSplit]
          have hnot : ¬ (eSplit (Sum.inr u) : ℕ) < s := by omega
          simp [hnot]
        · simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (hS_fin.toFinset.card : ℝ)
        ≤ ∏ t : Fin n, (C₀ * if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) := hprod_bound
      _ = (∏ _t : Fin n, C₀) * ∏ t : Fin n, (if ht : (t : ℕ) < s then L ⟨t, ht⟩ else R) :=
          Finset.prod_mul_distrib
      _ = C₀ ^ n * ((∏ r : Fin s, L r) * R ^ (n - s)) := by
          rw [hprod_split]; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = C₀ ^ n * (∏ r : Fin s, L r) * R ^ (n - s) := by ring

/-! ### Summation-by-Parts Identity for Siegel Shell Exponents -/

private lemma sum_siegel_exponent_partial (k : ℕ) (j : ℕ → ℤ) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((k : ℤ) - 1 - 2 * (r : ℤ)) * j r =
      ((m : ℤ) + 1) * ((k : ℤ) - ((m : ℤ) + 1)) * j m -
        ∑ s ∈ Finset.range m, (((s : ℤ) + 1) * ((k : ℤ) - 1 - (s : ℤ))) * (j (s + 1) - j s) := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, sub_zero,
      zero_add, Finset.range_zero, Finset.sum_empty]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

/-- Summation-by-parts identity rewriting the Siegel shell exponent sum
`∑ r ∈ Finset.range k, (k - 1 - 2 * r) * j r` in terms of adjacent differences `j (s + 1) - j s`.
-/
theorem sum_siegel_exponent_identity {k : ℕ} (hk : 1 ≤ k) (j : ℕ → ℤ) :
    ∑ r ∈ Finset.range k, ((k : ℤ) - 1 - 2 * (r : ℤ)) * j r =
      - ∑ s ∈ Finset.range (k - 1),
          (((s : ℤ) + 1) * ((k : ℤ) - 1 - (s : ℤ))) * (j (s + 1) - j s) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h := sum_siegel_exponent_partial k j (k - 1)
  rw [hk_eq] at h
  have hcast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hk_eq
  rw [h, hcast, sub_self, mul_zero, zero_mul, zero_sub]

/-! ### Dyadic Gram–Schmidt Shells and Upper Bound Theorem -/

private lemma gsoVec_comp_castSucc {n m : ℕ} (b : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (r : Fin m) :
    ZLattice.gsoVec (b ∘ Fin.castSucc) r = ZLattice.gsoVec b (Fin.castSucc r) := by
  suffices h : ∀ (t : ℕ) (r : Fin m), r.1 = t →
      ZLattice.gsoVec (b ∘ Fin.castSucc) r = ZLattice.gsoVec b (Fin.castSucc r) from h r.1 r rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro r hrt
    rw [ZLattice.gsoVec_eq_sub_sum, ZLattice.gsoVec_eq_sub_sum, Function.comp_apply]
    congr 1
    refine Finset.sum_bij (fun (j : Fin m) _ ↦ Fin.castSucc j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hj))
    · intro _ _ _ _ h; exact Fin.castSucc_injective m h
    · intro j' hj'
      have hj'_lt : j'.1 < r.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hj')
      exact ⟨⟨j'.1, hj'_lt.trans r.2⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hj'_lt), Fin.ext rfl⟩
    · intro j hj
      have hj_lt : j.1 < t := hrt ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hj)
      simp only [ZLattice.gsoMu_def, Function.comp_apply, ih j.1 hj_lt j rfl]

private lemma gsoMu_comp_castSucc {n m : ℕ} (b : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    ZLattice.gsoMu (b ∘ Fin.castSucc) i j =
      ZLattice.gsoMu b (Fin.castSucc i) (Fin.castSucc j) := by
  rw [ZLattice.gsoMu_def, ZLattice.gsoMu_def, Function.comp_apply, gsoVec_comp_castSucc]

private def InShellPrefix {n k : ℕ} (j : Fin k → ℤ) (m : ℕ) (hm : m ≤ k)
    (P : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  LinearIndependent ℝ P.colVec ∧
    ZLattice.IsSizeReduced P.colVec ∧
    ∀ r : Fin m,
      (2 : ℝ) ^ j (Fin.castLE hm r) ≤ ‖ZLattice.gsoVec P.colVec r‖ ∧
        ‖ZLattice.gsoVec P.colVec r‖ < (2 : ℝ) ^ (j (Fin.castLE hm r) + 1)

private lemma exists_finset_inShellPrefix {n k : ℕ} (hkn : k ≤ n) {j : Fin k → ℤ}
    (hj_low : ∀ r : Fin k, -((k : ℤ) - 1) ≤ j r) :
    let c₀ : ℝ := (2 : ℝ) ^ (-((k : ℤ) - 2))
    let C₁ : ℝ := (2 * (4 * (n : ℝ) + 3 * (⌈c₀⁻¹⌉ : ℝ))) ^ n
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ F : Finset (Matrix (Fin n) (Fin m) ℤ),
        (∀ P : Matrix (Fin n) (Fin m) ℤ, InShellPrefix j m hm P → P ∈ F) ∧
        (F.card : ℝ) ≤
          C₁ ^ m * ∏ s : Fin m,
            (((2 : ℝ) ^ j (Fin.castLE hm s)) ^ (n - s.1) *
              ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE hm r)) := by
  classical
  intro c₀ C₁
  have hc₀_pos : 0 < c₀ := by positivity
  have hC₀_nonneg : 0 ≤ 4 * (n : ℝ) + 3 * (⌈c₀⁻¹⌉ : ℝ) := by
    have : (0 : ℝ) < c₀⁻¹ := inv_pos.mpr hc₀_pos
    have : (0 : ℝ) ≤ (⌈c₀⁻¹⌉ : ℝ) := by linarith [Int.le_ceil c₀⁻¹]
    positivity
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  intro m
  induction m with
  | zero =>
    intro _
    let M₀ : Matrix (Fin n) (Fin 0) ℤ := Matrix.of fun _ i ↦ Fin.elim0 i
    exact ⟨{M₀}, fun P _ ↦ Finset.mem_singleton.mpr (by ext _ i; exact Fin.elim0 i), by simp⟩
  | succ m ih =>
    intro hm1
    have hm : m ≤ k := Nat.le_of_succ_le hm1
    have hmn : m ≤ n := hm.trans hkn
    obtain ⟨F_m, hmem_m, hcard_m⟩ := ih hm
    let L : Fin m → ℝ := fun r ↦ (2 : ℝ) ^ (j (Fin.castLE hm r) + 1)
    let R : ℝ := (2 : ℝ) ^ (j ⟨m, hm1⟩ + 1)
    have hL_ge : ∀ r : Fin m, c₀ ≤ L r := fun r ↦
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by linarith [hj_low (Fin.castLE hm r)])
    have hR_ge : c₀ ≤ R :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mpr (by linarith [hj_low ⟨m, hm1⟩])
    let eOf (P₀ : Matrix (Fin n) (Fin m) ℤ) : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun r ↦ (‖ZLattice.gsoVec P₀.colVec r‖)⁻¹ • ZLattice.gsoVec P₀.colVec r
    have he_ortho : ∀ {P₀ : Matrix (Fin n) (Fin m) ℤ},
        LinearIndependent ℝ P₀.colVec → Orthonormal ℝ (eOf P₀) := by
      intro P₀ hlin₀
      rw [orthonormal_iff_ite]
      intro r₁ r₂
      dsimp only [eOf]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      by_cases hrr : r₁ = r₂
      · subst r₂; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        have hne : ‖ZLattice.gsoVec P₀.colVec r₁‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (ZLattice.gsoVec_ne_zero hlin₀ r₁)
        field_simp [hne]
      · simp only [hrr, ↓reduceIte]
        rw [ZLattice.gsoVec_orthogonal P₀.colVec hrr, mul_zero, mul_zero]
    let extFinset (P₀ : Matrix (Fin n) (Fin m) ℤ) : Finset (Fin n → ℤ) :=
      if hlin₀ : LinearIndependent ℝ P₀.colVec then
        (card_intVec_gso_cylinder_le hmn (he_ortho hlin₀) hc₀_pos hL_ge hR_ge).1.toFinset
      else ∅
    let appendCol (P₀ : Matrix (Fin n) (Fin m) ℤ) (v : Fin n → ℤ) :
        Matrix (Fin n) (Fin (m + 1)) ℤ :=
      Matrix.of fun i c ↦ Fin.lastCases (v i) (P₀ i) c
    let F_next : Finset (Matrix (Fin n) (Fin (m + 1)) ℤ) :=
      F_m.biUnion fun P₀ ↦ (extFinset P₀).image (appendCol P₀)
    refine ⟨F_next, ?_, ?_⟩
    · intro P ⟨hlin, hsize, hshell⟩
      let P₀ : Matrix (Fin n) (Fin m) ℤ := P.submatrix id Fin.castSucc
      let v : Fin n → ℤ := fun i ↦ P i (Fin.last m)
      have hcol_eq : P₀.colVec = P.colVec ∘ Fin.castSucc := rfl
      have hlin₀ : LinearIndependent ℝ P₀.colVec :=
        hlin.comp Fin.castSucc (Fin.castSucc_injective m)
      have hsize₀ : ZLattice.IsSizeReduced P₀.colVec := fun r₁ r₂ hr₂₁ ↦ by
        rw [hcol_eq, gsoMu_comp_castSucc]
        exact hsize (Fin.castSucc r₁) (Fin.castSucc r₂) (Fin.castSucc_lt_castSucc_iff.mpr hr₂₁)
      have hP₀_shell : InShellPrefix j m hm P₀ := ⟨hlin₀, hsize₀, fun r ↦ by
        rw [hcol_eq, gsoVec_comp_castSucc]; exact hshell (Fin.castSucc r)⟩
      have hP₀_mem : P₀ ∈ F_m := hmem_m P₀ hP₀_shell
      have hv_mem : v ∈ extFinset P₀ := by
        simp only [extFinset, hlin₀, ↓reduceDIte, Set.Finite.mem_toFinset]
        change (∀ r : Fin m,
              |inner ℝ (WithLp.toLp 2 fun i ↦ (v i : ℝ)) (eOf P₀ r)| ≤ L r / 2) ∧
            ‖(WithLp.toLp 2 fun i ↦ (v i : ℝ)) -
                ∑ r : Fin m, inner ℝ (WithLp.toLp 2 fun i ↦ (v i : ℝ)) (eOf P₀ r) • eOf P₀ r‖ ≤ R
        have hvE : (WithLp.toLp 2 fun i ↦ (v i : ℝ)) = P.colVec (Fin.last m) := rfl
        rw [hvE]
        have hinner_e : ∀ r : Fin m,
            inner ℝ (P.colVec (Fin.last m)) (eOf P₀ r) =
              ZLattice.gsoMu P.colVec (Fin.last m) (Fin.castSucc r) *
                ‖ZLattice.gsoVec P.colVec (Fin.castSucc r)‖ := by
          intro r
          dsimp only [eOf]
          rw [hcol_eq, gsoVec_comp_castSucc, inner_smul_right, ZLattice.gsoMu_def]
          have hne : ‖ZLattice.gsoVec P.colVec (Fin.castSucc r)‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (ZLattice.gsoVec_ne_zero hlin (Fin.castSucc r))
          field_simp [hne]
        refine ⟨fun r ↦ ?_, ?_⟩
        · rw [hinner_e r, abs_mul, abs_norm]
          have hmu_le : |ZLattice.gsoMu P.colVec (Fin.last m) (Fin.castSucc r)| ≤ 1 / 2 :=
            hsize (Fin.last m) (Fin.castSucc r) (Fin.castSucc_lt_last r)
          have hnorm_le : ‖ZLattice.gsoVec P.colVec (Fin.castSucc r)‖ ≤ L r :=
            (hshell (Fin.castSucc r)).2.le
          calc |ZLattice.gsoMu P.colVec (Fin.last m) (Fin.castSucc r)| *
                ‖ZLattice.gsoVec P.colVec (Fin.castSucc r)‖
              ≤ (1 / 2) * L r := mul_le_mul hmu_le hnorm_le (norm_nonneg _) (by norm_num)
            _ = L r / 2 := by ring
        · have hsum_eq : ∑ r : Fin m,
              inner ℝ (P.colVec (Fin.last m)) (eOf P₀ r) • eOf P₀ r =
                ∑ c ∈ Finset.Iio (Fin.last m),
                  ZLattice.gsoMu P.colVec (Fin.last m) c • ZLattice.gsoVec P.colVec c := by
            refine Finset.sum_bij (fun (r : Fin m) _ ↦ Fin.castSucc r) ?_ ?_ ?_ ?_
            · intro r _; exact Finset.mem_Iio.mpr (Fin.castSucc_lt_last r)
            · intro _ _ _ _ h; exact Fin.castSucc_injective m h
            · intro c hc
              have hc_lt : c.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hc)
              exact ⟨⟨c.1, hc_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro r _
              rw [hinner_e r]; dsimp only [eOf]
              rw [hcol_eq, gsoVec_comp_castSucc, smul_smul]
              congr 1
              have hne : ‖ZLattice.gsoVec P.colVec (Fin.castSucc r)‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (ZLattice.gsoVec_ne_zero hlin (Fin.castSucc r))
              field_simp [hne]
          rw [hsum_eq, ← ZLattice.gsoVec_eq_sub_sum P.colVec (Fin.last m)]
          exact (hshell (Fin.last m)).2.le
      have hrec : appendCol P₀ v = P := by
        ext i c; cases c using Fin.lastCases <;> simp [appendCol, P₀, v]
      exact Finset.mem_biUnion.mpr ⟨P₀, hP₀_mem, Finset.mem_image.mpr ⟨v, hv_mem, hrec⟩⟩
    · let C₀ : ℝ := 4 * (n : ℝ) + 3 * (⌈c₀⁻¹⌉ : ℝ)
      let B_step : ℝ := C₁ * (((2 : ℝ) ^ j ⟨m, hm1⟩) ^ (n - m) *
        ∏ r : Fin m, (2 : ℝ) ^ j (Fin.castLE hm r))
      have hB_nonneg : 0 ≤ B_step := by positivity
      have hfiber_le : ∀ P₀ ∈ F_m,
          (((extFinset P₀).image (appendCol P₀)).card : ℝ) ≤ B_step := by
        intro P₀ _
        by_cases hlin₀ : LinearIndependent ℝ P₀.colVec
        · let hCyl := card_intVec_gso_cylinder_le hmn (he_ortho hlin₀) hc₀_pos hL_ge hR_ge
          have hc := hCyl.2
          rw [Set.ncard_eq_toFinset_card _ hCyl.1] at hc
          have himg : ((extFinset P₀).image (appendCol P₀)).card ≤ (extFinset P₀).card :=
            Finset.card_image_le
          have hcard_eq : extFinset P₀ = hCyl.1.toFinset := by
            simp only [extFinset, hlin₀, ↓reduceDIte]
          have hL_prod : ∏ r : Fin m, L r =
              (2 : ℝ) ^ m * ∏ r : Fin m, (2 : ℝ) ^ j (Fin.castLE hm r) := by
            trans ∏ r : Fin m, ((2 : ℝ) * (2 : ℝ) ^ j (Fin.castLE hm r))
            · exact Finset.prod_congr rfl fun r _ ↦ by
                dsimp only [L]; rw [zpow_add_one₀ two_ne_zero, mul_comm]
            · rw [Finset.prod_mul_distrib]
              simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hR_pow : R ^ (n - m) =
              (2 : ℝ) ^ (n - m) * ((2 : ℝ) ^ j ⟨m, hm1⟩) ^ (n - m) := by
            dsimp only [R]; rw [zpow_add_one₀ two_ne_zero, mul_comm, mul_pow]
          have h2_pow : C₀ ^ n * (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) = C₁ := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn, mul_comm (C₀ ^ n), ← mul_pow]
          calc (((extFinset P₀).image (appendCol P₀)).card : ℝ)
              ≤ ((extFinset P₀).card : ℝ) := by exact_mod_cast himg
            _ ≤ C₀ ^ n * (∏ r : Fin m, L r) * R ^ (n - m) := by rwa [hcard_eq]
            _ = (C₀ ^ n * (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m)) *
                  (((2 : ℝ) ^ j ⟨m, hm1⟩) ^ (n - m) *
                    ∏ r : Fin m, (2 : ℝ) ^ j (Fin.castLE hm r)) := by
                  rw [hL_prod, hR_pow]; ring
            _ = B_step := by rw [h2_pow]
        · simp [extFinset, hlin₀, hB_nonneg]
      have hcard_biUnion : F_next.card ≤
          ∑ P₀ ∈ F_m, ((extFinset P₀).image (appendCol P₀)).card := Finset.card_biUnion_le
      have hprod_succ : (∏ s : Fin (m + 1),
          (((2 : ℝ) ^ j (Fin.castLE hm1 s)) ^ (n - s.1) *
            ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE hm1 r))) =
          (∏ s : Fin m, (((2 : ℝ) ^ j (Fin.castLE hm s)) ^ (n - s.1) *
            ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE hm r))) *
            (((2 : ℝ) ^ j ⟨m, hm1⟩) ^ (n - m) *
              ∏ r : Fin m, (2 : ℝ) ^ j (Fin.castLE hm r)) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          congr 1; symm
          refine Finset.prod_bij (fun (r : Fin m) _ ↦ Fin.castSucc r) ?_ ?_ ?_ ?_
          · intro r hr
            exact Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hr))
          · intro _ _ _ _ h; exact Fin.castSucc_injective m h
          · intro c hc
            have hc_lt : c.1 < s.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hc)
            exact ⟨⟨c.1, hc_lt.trans s.2⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hc_lt), Fin.ext rfl⟩
          · intro _ _; rfl
        · congr 1; symm
          refine Finset.prod_bij (fun (r : Fin m) _ ↦ Fin.castSucc r) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_Iio.mpr (Fin.castSucc_lt_last r)
          · intro _ _ _ _ h; exact Fin.castSucc_injective m h
          · intro c hc
            have hc_lt : c.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hc)
            exact ⟨⟨c.1, hc_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
      calc (F_next.card : ℝ)
          ≤ ((∑ P₀ ∈ F_m, ((extFinset P₀).image (appendCol P₀)).card : ℕ) : ℝ) := by
              exact_mod_cast hcard_biUnion
        _ = ∑ P₀ ∈ F_m, (((extFinset P₀).image (appendCol P₀)).card : ℝ) := by simp
        _ ≤ ∑ _P₀ ∈ F_m, B_step := Finset.sum_le_sum hfiber_le
        _ = (F_m.card : ℝ) * B_step := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ ^ m * ∏ s : Fin m,
              (((2 : ℝ) ^ j (Fin.castLE hm s)) ^ (n - s.1) *
                ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE hm r))) * B_step :=
            mul_le_mul_of_nonneg_right hcard_m hB_nonneg
        _ = C₁ ^ (m + 1) * ∏ s : Fin (m + 1),
              (((2 : ℝ) ^ j (Fin.castLE hm1 s)) ^ (n - s.1) *
                ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE hm1 r)) := by
            rw [hprod_succ]; dsimp only [B_step]; ring

private lemma prod_two_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ x ∈ s, (2 : ℝ) ^ f x = (2 : ℝ) ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ two_ne_zero, ih]

private lemma shell_prod_eq_two_zpow {n k : ℕ} (hkn : k ≤ n) (j : Fin k → ℤ) :
    (∏ s : Fin k, (((2 : ℝ) ^ j s) ^ (n - s.1) * ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j r)) =
      (2 : ℝ) ^ (∑ r : Fin k, ((n : ℤ) + (k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r) := by
  have hterm : ∀ s : Fin k,
      (((2 : ℝ) ^ j s) ^ (n - s.1) * ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j r) =
        (2 : ℝ) ^ (((n : ℤ) - (s.1 : ℤ)) * j s + ∑ r ∈ Finset.Iio s, j r) := by
    intro s
    have hs_le : s.1 ≤ n := s.2.le.trans hkn
    have hpow : ((2 : ℝ) ^ j s) ^ (n - s.1) = (2 : ℝ) ^ (((n : ℤ) - (s.1 : ℤ)) * j s) := by
      rw [← zpow_natCast, ← zpow_mul, Nat.cast_sub hs_le, mul_comm]
    rw [hpow, prod_two_zpow, ← zpow_add₀ two_ne_zero]
  trans (∏ s : Fin k, (2 : ℝ) ^ (((n : ℤ) - (s.1 : ℤ)) * j s + ∑ r ∈ Finset.Iio s, j r))
  · exact Finset.prod_congr rfl fun s _ ↦ hterm s
  rw [prod_two_zpow]
  congr 1
  rw [Finset.sum_add_distrib]
  have hdouble : (∑ s : Fin k, ∑ r ∈ Finset.Iio s, j r) =
      ∑ r : Fin k, ((k : ℤ) - 1 - (r.1 : ℤ)) * j r := by
    have h1 : (∑ s : Fin k, ∑ r ∈ Finset.Iio s, j r) =
        ∑ s : Fin k, ∑ r : Fin k, if r < s then j r else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 : (∑ s : Fin k, if r < s then j r else 0) = ∑ _s ∈ Finset.Ioi r, j r := by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [h2, Finset.sum_const, Fin.card_Ioi r, nsmul_eq_mul]
    have hr1 : r.1 + 1 ≤ k := r.2
    congr 1; omega
  rw [hdouble, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma siegel_norm_first_ge_one {n k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin n) (Fin k) ℤ}
    (hlin : LinearIndependent ℝ B.colVec) :
    1 ≤ ‖ZLattice.gsoVec B.colVec ⟨0, hk⟩‖ := by
  rw [ZLattice.gsoVec_zero hk]
  have hne : B.colVec ⟨0, hk⟩ ≠ 0 := hlin.ne_zero ⟨0, hk⟩
  have hex : ∃ i : Fin n, B i ⟨0, hk⟩ ≠ 0 := by
    by_contra h; push Not at h; apply hne; ext i; simp [h i]
  obtain ⟨i₀, hi₀⟩ := hex
  have hsq1 : (1 : ℝ) ≤ ‖B.colVec ⟨0, hk⟩‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi_le : (1 : ℝ) ≤ ‖(B.colVec ⟨0, hk⟩).ofLp i₀‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      change (1 : ℝ) ≤ (B i₀ ⟨0, hk⟩ : ℝ) ^ 2
      have h1 : (1 : ℤ) ≤ (B i₀ ⟨0, hk⟩) ^ 2 := by
        have habs : 1 ≤ |B i₀ ⟨0, hk⟩| := Int.one_le_abs hi₀
        nlinarith [sq_abs (B i₀ ⟨0, hk⟩)]
      exact_mod_cast h1
    exact hi_le.trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(B.colVec ⟨0, hk⟩).ofLp i‖)
        (Finset.mem_univ i₀))
  nlinarith [norm_nonneg (B.colVec ⟨0, hk⟩)]

private lemma siegel_norm_lt_two_mul_succ {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℤ}
    (hlin : LinearIndependent ℝ B.colVec) (hred : ZLattice.IsSiegelReduced B.colVec)
    (r : Fin k) (hr : r.1 + 1 < k) :
    ‖ZLattice.gsoVec B.colVec r‖ < 2 * ‖ZLattice.gsoVec B.colVec ⟨r.1 + 1, hr⟩‖ := by
  have hsq := hred.2 r hr
  have hpos := ZLattice.gsoVec_norm_sq_pos hlin ⟨r.1 + 1, hr⟩
  have hlt_sq : ‖ZLattice.gsoVec B.colVec r‖ ^ 2 <
      (2 * ‖ZLattice.gsoVec B.colVec ⟨r.1 + 1, hr⟩‖) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (ZLattice.gsoVec B.colVec r),
    norm_nonneg (ZLattice.gsoVec B.colVec ⟨r.1 + 1, hr⟩)]

private lemma siegel_norm_le_pow_mul_of_le {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℤ}
    (hlin : LinearIndependent ℝ B.colVec) (hred : ZLattice.IsSiegelReduced B.colVec)
    {r s : Fin k} (hrs : r ≤ s) :
    ‖ZLattice.gsoVec B.colVec r‖ ≤ (2 : ℝ) ^ (s.1 - r.1) * ‖ZLattice.gsoVec B.colVec s‖ := by
  suffices h : ∀ (d : ℕ) (r s : Fin k), r.1 + d = s.1 →
      ‖ZLattice.gsoVec B.colVec r‖ ≤ (2 : ℝ) ^ d * ‖ZLattice.gsoVec B.colVec s‖ from
    h (s.1 - r.1) r s (Nat.add_sub_of_le hrs)
  intro d
  induction d with
  | zero =>
    intro r s hd; have hrs_eq : r = s := Fin.ext (by omega)
    subst hrs_eq; simp
  | succ d ih =>
    intro r s hd
    have hr1 : r.1 + 1 < k := by omega
    have hstep := (siegel_norm_lt_two_mul_succ hlin hred r hr1).le
    have hrest := ih ⟨r.1 + 1, hr1⟩ s (by dsimp; omega)
    calc ‖ZLattice.gsoVec B.colVec r‖
        ≤ 2 * ‖ZLattice.gsoVec B.colVec ⟨r.1 + 1, hr1⟩‖ := hstep
      _ ≤ 2 * ((2 : ℝ) ^ d * ‖ZLattice.gsoVec B.colVec s‖) := by gcongr
      _ = (2 : ℝ) ^ (d + 1) * ‖ZLattice.gsoVec B.colVec s‖ := by rw [pow_succ']; ring

private lemma one_add_sum_geom (x : ℝ) (m : ℕ) :
    1 + ∑ u ∈ Finset.range m, x * (1 + x) ^ u = (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma entry_U_and_last_gso_bound {n k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hH : 0 < H)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A ∈ Matrix.fixedRankIntMatrices n k H)
    {U B : Matrix (Fin n) (Fin k) ℤ} (hfac : A = U * Bᵀ)
    (hlin : LinearIndependent ℝ B.colVec) (hred : ZLattice.IsSiegelReduced B.colVec) :
    ‖ZLattice.gsoVec B.colVec ⟨k - 1, by omega⟩‖ ≤ (n : ℝ) * H ∧
      ∀ (i : Fin n) (r : Fin k),
        |(U i r : ℝ)| ≤ ((1 + (2 : ℝ) ^ k) ^ k * (n : ℝ)) * H / ‖ZLattice.gsoVec B.colVec r‖ := by
  rw [Matrix.mem_fixedRankIntMatrices_iff] at hA
  have hsys : ∀ (i : Fin n) (r : Fin k),
      |(U i r : ℝ) + ∑ s ∈ Finset.Ioi r, (U i s : ℝ) * ZLattice.gsoMu B.colVec s r| ≤
        (n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖ := by
    intro i r
    let w : EuclideanSpace ℝ (Fin n) := ∑ s : Fin k, (U i s : ℝ) • B.colVec s
    have hw_apply : ∀ j : Fin n, w.ofLp j = (A i j : ℝ) := fun j ↦ by
      have hij := congr_arg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ (M i j : ℝ)) hfac
      change w j = (A i j : ℝ)
      simpa [w, Matrix.mul_apply] using hij.symm
    have hw_norm : ‖w‖ ≤ (n : ℝ) * H := by
      have hsq : ‖w‖ ^ 2 ≤ ((n : ℝ) * H) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ j : Fin n, ‖w.ofLp j‖ ^ 2 ≤ ∑ _j : Fin n, H ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hw_apply j, Real.norm_eq_abs]
          have hij : |(A i j : ℝ)| ≤ H := by simpa [Int.cast_abs] using hA.1 i j
          nlinarith [abs_nonneg (A i j : ℝ), sq_abs (A i j : ℝ)]
        have h2 : (∑ _j : Fin n, H ^ 2) ≤ ((n : ℝ) * H) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · norm_num
            · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
              nlinarith
          nlinarith [sq_nonneg H]
        exact h1.trans h2
      exact le_of_sq_le_sq hsq (by positivity)
    have hinner_w : inner ℝ w (ZLattice.gsoVec B.colVec r) =
        ((U i r : ℝ) + ∑ s ∈ Finset.Ioi r, (U i s : ℝ) * ZLattice.gsoMu B.colVec s r) *
          ‖ZLattice.gsoVec B.colVec r‖ ^ 2 := by
      dsimp only [w]; rw [sum_inner]
      have hterm : ∀ s : Fin k,
          inner ℝ ((U i s : ℝ) • B.colVec s) (ZLattice.gsoVec B.colVec r) =
            (U i s : ℝ) * ZLattice.gsoMu B.colVec s r * ‖ZLattice.gsoVec B.colVec r‖ ^ 2 := by
        intro s
        rw [inner_smul_left, RCLike.conj_to_real, ZLattice.gsoMu_def]
        have hne : ‖ZLattice.gsoVec B.colVec r‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (ZLattice.gsoVec_ne_zero hlin r)
        field_simp [hne]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ZLattice.gsoMu_self hlin r, mul_one]
      congr 1; symm
      refine Finset.sum_subset (fun s hs ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hs).ne',
        Finset.mem_univ s⟩) fun s hs hnot ↦ ?_
      have hsr : s < r := by
        have hne : s ≠ r := (Finset.mem_erase.mp hs).1
        have hnlt : ¬ r < s := fun h ↦ hnot (Finset.mem_Ioi.mpr h)
        omega
      rw [ZLattice.gsoMu_eq_zero_of_lt B.colVec hsr, mul_zero]
    have hLr_pos : 0 < ‖ZLattice.gsoVec B.colVec r‖ :=
      norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin r)
    have hcs : |inner ℝ w (ZLattice.gsoVec B.colVec r)| ≤
        (n : ℝ) * H * ‖ZLattice.gsoVec B.colVec r‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    rw [hinner_w, abs_mul, abs_of_pos (sq_pos_of_pos hLr_pos)] at hcs
    rw [le_div_iff₀ hLr_pos]; nlinarith
  let last : Fin k := ⟨k - 1, by omega⟩
  have hlast_col_ne : ∃ i₀ : Fin n, U i₀ last ≠ 0 := by
    by_contra hzero; push Not at hzero
    let U' : Matrix (Fin n) (Fin (k - 1)) ℤ := U.submatrix id (Fin.castLE (by omega))
    let B' : Matrix (Fin n) (Fin (k - 1)) ℤ := B.submatrix id (Fin.castLE (by omega))
    have hfac' : A = U' * B'ᵀ := by
      ext i j
      rw [hfac, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      rw [hzero i, zero_mul, zero_add]; symm
      refine Finset.sum_bij (fun s _ ↦ Fin.castLE (by omega) s) ?_ ?_ ?_ ?_
      · intro s _
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [last]; omega), Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact Fin.castLE_injective _ h
      · intro s hs
        have hne : s.1 ≠ k - 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
        exact ⟨⟨s.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    let φ := Int.castRingHom ℚ
    have hrk_le : (A.map φ).rank ≤ k - 1 := by
      rw [hfac', Matrix.map_mul]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    have hrk_eq : (A.map φ).rank = k := hA.2
    omega
  obtain ⟨i₀, hi₀⟩ := hlast_col_ne
  have hlast_bound : ‖ZLattice.gsoVec B.colVec last‖ ≤ (n : ℝ) * H := by
    have h1 : (1 : ℝ) ≤ |(U i₀ last : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    have hIoi_empty : Finset.Ioi last = ∅ := by
      ext s; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
      dsimp [last]; omega
    have h2 := hsys i₀ last
    rw [hIoi_empty, Finset.sum_empty, add_zero] at h2
    have hL_pos : 0 < ‖ZLattice.gsoVec B.colVec last‖ :=
      norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin last)
    exact (one_le_div hL_pos).mp (h1.trans h2)
  have hstep_bound : ∀ (m : ℕ) (i : Fin n) (r : Fin k), k - 1 - r.1 = m →
      |(U i r : ℝ)| ≤
        (1 + (2 : ℝ) ^ k) ^ m * ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i r hm
      have htri : |(U i r : ℝ)| ≤ (n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖ +
          ∑ s ∈ Finset.Ioi r, |(U i s : ℝ)| * |ZLattice.gsoMu B.colVec s r| := by
        set S_tail := ∑ s ∈ Finset.Ioi r, (U i s : ℝ) * ZLattice.gsoMu B.colVec s r
        have h1 : |(U i r : ℝ)| ≤ |(U i r : ℝ) + S_tail| + |S_tail| := by
          rcases abs_cases (U i r : ℝ) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases ((U i r : ℝ) + S_tail) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases S_tail with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have h2 : |S_tail| ≤
            ∑ s ∈ Finset.Ioi r, |(U i s : ℝ)| * |ZLattice.gsoMu B.colVec s r| := by
          simpa [S_tail, abs_mul] using Finset.abs_sum_le_sum_abs
            (fun s ↦ (U i s : ℝ) * ZLattice.gsoMu B.colVec s r) (Finset.Ioi r)
        linarith [hsys i r]
      have hterm_le : ∀ s ∈ Finset.Ioi r,
          |(U i s : ℝ)| * |ZLattice.gsoMu B.colVec s r| ≤
            ((2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1)) *
              ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := by
        intro s hs
        have hrs : r < s := Finset.mem_Ioi.mp hs
        have hrs_val : r.1 < s.1 := hrs
        have hm_lt : k - 1 - s.1 < m := by omega
        have hUs := ih (k - 1 - s.1) hm_lt i s rfl
        have hmu : |ZLattice.gsoMu B.colVec s r| ≤ 1 := by linarith [hred.1 s r hrs]
        have hLs_pos : 0 < ‖ZLattice.gsoVec B.colVec s‖ :=
          norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin s)
        have hLr_pos : 0 < ‖ZLattice.gsoVec B.colVec r‖ :=
          norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin r)
        have hratio : 1 / ‖ZLattice.gsoVec B.colVec s‖ ≤
            (2 : ℝ) ^ k / ‖ZLattice.gsoVec B.colVec r‖ := by
          rw [div_le_div_iff₀ hLs_pos hLr_pos, one_mul]
          have hpow := siegel_norm_le_pow_mul_of_le hlin hred hrs.le
          have h2le : (2 : ℝ) ^ (s.1 - r.1) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ one_le_two (by omega)
          exact hpow.trans (mul_le_mul_of_nonneg_right h2le hLs_pos.le)
        calc |(U i s : ℝ)| * |ZLattice.gsoMu B.colVec s r|
            ≤ |(U i s : ℝ)| * 1 := mul_le_mul_of_nonneg_left hmu (abs_nonneg _)
          _ = |(U i s : ℝ)| := mul_one _
          _ ≤ (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1) *
                ((n : ℝ) * H * (1 / ‖ZLattice.gsoVec B.colVec s‖)) := by
                simpa [div_eq_mul_inv] using hUs
          _ ≤ (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1) *
                ((n : ℝ) * H * ((2 : ℝ) ^ k / ‖ZLattice.gsoVec B.colVec r‖)) := by gcongr
          _ = ((2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1)) *
                ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := by ring
      have hsum_idx : (∑ s ∈ Finset.Ioi r,
          (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1)) =
          ∑ u ∈ Finset.range m, (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ u := by
        refine Finset.sum_bij (fun (s : Fin k) _ ↦ k - 1 - s.1) ?_ ?_ ?_ ?_
        · intro s hs
          have hrs : r.1 < s.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hs)
          have hs_lt : s.1 < k := s.2
          exact Finset.mem_range.mpr (by omega)
        · intro s₁ _ s₂ _ h
          have h1 : s₁.1 < k := s₁.2
          have h2 : s₂.1 < k := s₂.2
          exact Fin.ext (by omega)
        · intro u hu
          have hu_lt : u < m := Finset.mem_range.mp hu
          have hr_lt : r.1 < k := r.2
          let s_u : Fin k := ⟨k - 1 - u, by omega⟩
          exact ⟨s_u, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp [s_u]; omega)),
            by dsimp [s_u]; omega⟩
        · intro _ _; rfl
      calc |(U i r : ℝ)|
          ≤ (n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖ +
              ∑ s ∈ Finset.Ioi r,
                ((2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1)) *
                  ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) :=
            htri.trans (add_le_add_right (Finset.sum_le_sum hterm_le) _)
        _ = (1 + ∑ s ∈ Finset.Ioi r, (2 : ℝ) ^ k * (1 + (2 : ℝ) ^ k) ^ (k - 1 - s.1)) *
              ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := by rw [← Finset.sum_mul]; ring
        _ = (1 + (2 : ℝ) ^ k) ^ m * ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := by
            rw [hsum_idx, one_add_sum_geom]
  refine ⟨hlast_bound, fun i r ↦ ?_⟩
  have h1 := hstep_bound (k - 1 - r.1) i r rfl
  have h12k_ge : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ k := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    linarith
  have hpow_le : (1 + (2 : ℝ) ^ k) ^ (k - 1 - r.1) ≤ (1 + (2 : ℝ) ^ k) ^ k :=
    pow_le_pow_right₀ h12k_ge (by omega)
  have hLr_pos : 0 < ‖ZLattice.gsoVec B.colVec r‖ :=
    norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin r)
  calc |(U i r : ℝ)|
      ≤ (1 + (2 : ℝ) ^ k) ^ (k - 1 - r.1) * ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) := h1
    _ ≤ (1 + (2 : ℝ) ^ k) ^ k * ((n : ℝ) * H / ‖ZLattice.gsoVec B.colVec r‖) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((1 + (2 : ℝ) ^ k) ^ k * (n : ℝ)) * H / ‖ZLattice.gsoVec B.colVec r‖ := by ring

private lemma sum_inv_two_pow_le_two (M : ℕ) :
    ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
  have heq : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ m = 2 - 2 * ((2 : ℝ)⁻¹) ^ M := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq M]
  have hnonneg : (0 : ℝ) ≤ 2 * ((2 : ℝ)⁻¹) ^ M := by positivity
  linarith

/-- For integers `1 ≤ k < n`, the number `Matrix.fixedRankIntCount n k H` of `n × n` integer
matrices of rational rank `k` with supremum norm at most `H` is `O(H ^ (k * n) * Real.log H)`
as `H → ∞`. -/
theorem fixedRankIntCount_isBigO {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (fun H : ℝ ↦ (Matrix.fixedRankIntCount n k H : ℝ)) =O[Filter.atTop]
      fun H ↦ H ^ (k * n) * Real.log H := by
  classical
  let c₀ : ℝ := (2 : ℝ) ^ (-((k : ℤ) - 2))
  let C₁ : ℝ := (2 * (4 * (n : ℝ) + 3 * (⌈c₀⁻¹⌉ : ℝ))) ^ n
  let C_U : ℝ := (1 + (2 : ℝ) ^ k) ^ k * (n : ℝ)
  let C₂ : ℝ := C₁ ^ k * (3 * C_U) ^ (k * n)
  let C_final : ℝ := C₂ * (2 : ℝ) ^ (k ^ 3) * (2 : ℝ) ^ (k - 1) * (5 / Real.log 2)
  refine IsBigO.of_bound C_final ?_
  filter_upwards [eventually_ge_atTop (max 4 ((2 : ℝ) ^ k * (n : ℝ)))] with H hH
  have hH4 : (4 : ℝ) ≤ H := le_of_max_le_left hH
  have hH_scale : (2 : ℝ) ^ k * (n : ℝ) ≤ H := le_of_max_le_right hH
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc₀_pos : 0 < c₀ := by positivity
  have hC₁_nonneg : 0 ≤ C₁ := by
    have : (0 : ℝ) < c₀⁻¹ := inv_pos.mpr hc₀_pos
    have : (0 : ℝ) ≤ (⌈c₀⁻¹⌉ : ℝ) := by linarith [Int.le_ceil c₀⁻¹]
    positivity
  have hCU_pos : 0 < C_U := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH_pos.le _) hlogH_pos.le)]
  let M_H : ℕ := 2 ^ k * n * (⌊H⌋₊ + 1)
  let J_H : ℕ := Nat.clog 2 M_H
  let IsAdm (j : Fin k → ℤ) : Prop :=
    0 ≤ j ⟨0, hk⟩ ∧
      (∀ r : Fin k, -((k : ℤ) - 1) ≤ j r ∧ j r ≤ (J_H : ℤ)) ∧
      (∀ s : Fin (k - 1), j ⟨s.1, by omega⟩ - 1 ≤ j ⟨s.1 + 1, by omega⟩) ∧
      (∀ r : Fin k, (2 : ℝ) ^ j r ≤ C_U * H)
  let reconstructJ (j₀ : ℕ) (d : Fin (k - 1) → ℕ) (r : Fin k) : ℤ :=
    (j₀ : ℤ) + ∑ s : Fin (k - 1), if s.1 < r.1 then ((d s : ℤ) - 1) else 0
  have hreconstruct_diff : ∀ (j₀ : ℕ) (d : Fin (k - 1) → ℕ) (s : Fin (k - 1)),
      reconstructJ j₀ d ⟨s.1 + 1, by omega⟩ - reconstructJ j₀ d ⟨s.1, by omega⟩ =
        (d s : ℤ) - 1 := by
    intro j₀ d s
    dsimp only [reconstructJ]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      have hne : t.1 ≠ s.1 := Fin.val_ne_of_ne hts
      by_cases hlt : t.1 < s.1
      · have hlt2 : t.1 < s.1 + 1 := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ t.1 < s.1 + 1 := by omega
        simp [hlt, hlt2]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hshell_bound : ∀ (j₀ : ℕ) (d : Fin (k - 1) → ℕ),
      IsAdm (reconstructJ j₀ d) →
      ∃ F_mat : Finset (Matrix (Fin n) (Fin n) ℤ),
        (∀ U B : Matrix (Fin n) (Fin k) ℤ,
          InShellPrefix (reconstructJ j₀ d) k le_rfl B →
          (∀ i r, |(U i r : ℝ)| ≤ C_U * H / (2 : ℝ) ^ reconstructJ j₀ d r) →
          U * Bᵀ ∈ F_mat) ∧
        (F_mat.card : ℝ) ≤
          C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s) := by
    intro j₀ d hadm
    let j := reconstructJ j₀ d
    obtain ⟨F_B, hmem_B, hcard_B⟩ :=
      exists_finset_inShellPrefix hkn.le (fun r ↦ (hadm.2.1 r).1) k le_rfl
    let N_U (r : Fin k) : ℕ := ⌊C_U * H / (2 : ℝ) ^ j r⌋₊
    let F_U : Finset (Matrix (Fin n) (Fin k) ℤ) :=
      (Fintype.piFinset fun _ : Fin n ↦
        Fintype.piFinset fun r : Fin k ↦ Finset.Icc (-(N_U r : ℤ)) (N_U r : ℤ)).map
        Matrix.of.toEmbedding
    let F_mat : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (F_U ×ˢ F_B).image fun p ↦ p.1 * p.2ᵀ
    refine ⟨F_mat, ?_, ?_⟩
    · intro U B hB hU
      refine Finset.mem_image.mpr ⟨(U, B), Finset.mem_product.mpr ⟨?_, hmem_B B hB⟩, rfl⟩
      simp only [F_U, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨U, fun i r ↦ ?_, rfl⟩
      have h1 : |(U i r : ℝ)| ≤ C_U * H / (2 : ℝ) ^ j r := hU i r
      have hnat : (U i r).natAbs ≤ N_U r := Nat.le_floor (by simpa [Int.cast_abs] using h1)
      have habs : |U i r| ≤ (N_U r : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
      exact abs_le.mp habs
    · have hcard_U : (F_U.card : ℝ) ≤
          (3 * C_U * H) ^ (k * n) * (2 : ℝ) ^ (∑ r : Fin k, -(n : ℤ) * j r) := by
        have hcU_nat : F_U.card = ∏ _i : Fin n, ∏ r : Fin k, (2 * N_U r + 1) := by
          simp only [F_U, Finset.card_map, Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun r _ ↦ by
            rw [Int.card_Icc]; omega
        have hfactor_U : ∀ r : Fin k,
            (2 * (N_U r : ℝ) + 1) ≤ 3 * C_U * H * (2 : ℝ) ^ (-j r) := by
          intro r
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ j r := by positivity
          have h1_le : 1 ≤ C_U * H / (2 : ℝ) ^ j r := (one_le_div h2pos).mpr (hadm.2.2.2 r)
          have hfl : (N_U r : ℝ) ≤ C_U * H / (2 : ℝ) ^ j r := Nat.floor_le (by positivity)
          have h3 : 2 * (N_U r : ℝ) + 1 ≤ 3 * (C_U * H / (2 : ℝ) ^ j r) := by linarith
          refine h3.trans_eq ?_
          rw [zpow_neg, div_eq_mul_inv]; ring
        calc (F_U.card : ℝ)
            = ∏ _i : Fin n, ∏ r : Fin k, (2 * (N_U r : ℝ) + 1) := by rw [hcU_nat]; simp
          _ ≤ ∏ _i : Fin n, ∏ r : Fin k, (3 * C_U * H * (2 : ℝ) ^ (-j r)) := by
              gcongr with _ _ r _; exact hfactor_U r
          _ = (∏ r : Fin k, (3 * C_U * H * (2 : ℝ) ^ (-j r))) ^ n := by
              simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ((3 * C_U * H) ^ k * (2 : ℝ) ^ (∑ r : Fin k, -j r)) ^ n := by
              rw [Finset.prod_mul_distrib, prod_two_zpow]
              simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (3 * C_U * H) ^ (k * n) * (2 : ℝ) ^ (∑ r : Fin k, -(n : ℤ) * j r) := by
              rw [mul_pow, ← pow_mul, ← zpow_natCast ((2 : ℝ) ^ (∑ r : Fin k, -j r)) n,
                ← zpow_mul, mul_comm _ (n : ℤ), Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hcard_B' : (F_B.card : ℝ) ≤
          C₁ ^ k * (2 : ℝ) ^ (∑ r : Fin k, ((n : ℤ) + (k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r) := by
        have hcast_id : (∏ s : Fin k,
            (((2 : ℝ) ^ j (Fin.castLE le_rfl s)) ^ (n - s.1) *
              ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j (Fin.castLE le_rfl r))) =
            ∏ s : Fin k, (((2 : ℝ) ^ j s) ^ (n - s.1) * ∏ r ∈ Finset.Iio s, (2 : ℝ) ^ j r) := rfl
        rw [hcast_id, shell_prod_eq_two_zpow hkn.le j] at hcard_B
        exact hcard_B
      have hexp_le : ∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r ≤
          (k ^ 3 : ℕ) - ∑ s : Fin (k - 1), (d s : ℤ) := by
        let jNat : ℕ → ℤ := fun r ↦ if hr : r < k then j ⟨r, hr⟩ else 0
        have hsum_eq : (∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r) =
            ∑ r ∈ Finset.range k, ((k : ℤ) - 1 - 2 * (r : ℤ)) * jNat r := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [jNat, r.isLt]
        rw [hsum_eq, sum_siegel_exponent_identity hk jNat, ← Fin.sum_univ_eq_sum_range]
        have hneg_sum : - ∑ s : Fin (k - 1),
              (((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ))) * (jNat (s.1 + 1) - jNat s.1) =
            ∑ s : Fin (k - 1),
              (((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ))) * (1 - (d s : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hs1 : s.1 + 1 < k := by omega
          have hs0 : s.1 < k := by omega
          have hdiff : jNat (s.1 + 1) - jNat s.1 = (d s : ℤ) - 1 := by
            simp only [jNat, hs1, hs0, ↓reduceDIte]
            exact hreconstruct_diff j₀ d s
          rw [hdiff]; ring
        rw [hneg_sum]
        have hterm_le : ∀ s : Fin (k - 1),
            (((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ))) * (1 - (d s : ℤ)) ≤
              (k : ℤ) ^ 2 - (d s : ℤ) := by
          intro s
          have hs_lt : s.1 < k - 1 := s.2
          have hc_ge : 1 ≤ ((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ)) := by
            have h1 : (1 : ℤ) ≤ (s.1 : ℤ) + 1 := by omega
            have h2 : (1 : ℤ) ≤ (k : ℤ) - 1 - (s.1 : ℤ) := by omega
            nlinarith
          have hc_le : ((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ)) ≤ (k : ℤ) ^ 2 := by
            have h1 : (s.1 : ℤ) + 1 ≤ (k : ℤ) := by omega
            have h2 : (k : ℤ) - 1 - (s.1 : ℤ) ≤ (k : ℤ) := by omega
            have h3 : (0 : ℤ) ≤ (s.1 : ℤ) + 1 := by omega
            have h4 : (0 : ℤ) ≤ (k : ℤ) - 1 - (s.1 : ℤ) := by omega
            nlinarith
          have hd_nonneg : (0 : ℤ) ≤ (d s : ℤ) := Nat.cast_nonneg _
          nlinarith
        calc ∑ s : Fin (k - 1),
              (((s.1 : ℤ) + 1) * ((k : ℤ) - 1 - (s.1 : ℤ))) * (1 - (d s : ℤ))
            ≤ ∑ s : Fin (k - 1), ((k : ℤ) ^ 2 - (d s : ℤ)) :=
              Finset.sum_le_sum fun s _ ↦ hterm_le s
          _ = ((k - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2 - ∑ s : Fin (k - 1), (d s : ℤ) := by
              rw [Finset.sum_sub_distrib]
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (k ^ 3 : ℕ) - ∑ s : Fin (k - 1), (d s : ℤ) := by
              have hk1_le : ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
              push_cast; nlinarith [sq_nonneg (k : ℤ)]
      have hzpow_le : (2 : ℝ) ^ (∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r) ≤
          (2 : ℝ) ^ (k ^ 3) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s) := by
        calc (2 : ℝ) ^ (∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r)
            ≤ (2 : ℝ) ^ ((k ^ 3 : ℕ) - ∑ s : Fin (k - 1), (d s : ℤ)) :=
              (zpow_le_zpow_iff_right₀ one_lt_two).mpr hexp_le
          _ = (2 : ℝ) ^ (k ^ 3) * (2 : ℝ) ^ (- ∑ s : Fin (k - 1), (d s : ℤ)) := by
              rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_natCast]
          _ = (2 : ℝ) ^ (k ^ 3) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s) := by
              congr 1
              rw [← Finset.sum_neg_distrib, ← prod_two_zpow]
              exact Finset.prod_congr rfl fun s _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
      have himg_card : F_mat.card ≤ F_U.card * F_B.card :=
        Finset.card_image_le.trans (Finset.card_product F_U F_B).le
      calc (F_mat.card : ℝ)
          ≤ (F_U.card : ℝ) * (F_B.card : ℝ) := by exact_mod_cast himg_card
        _ ≤ ((3 * C_U * H) ^ (k * n) * (2 : ℝ) ^ (∑ r : Fin k, -(n : ℤ) * j r)) *
              (C₁ ^ k * (2 : ℝ) ^ (∑ r : Fin k, ((n : ℤ) + (k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r)) :=
            mul_le_mul hcard_U hcard_B' (Nat.cast_nonneg _) (by positivity)
        _ = C₂ * H ^ (k * n) *
              ((2 : ℝ) ^ (∑ r : Fin k, -(n : ℤ) * j r) *
                (2 : ℝ) ^ (∑ r : Fin k, ((n : ℤ) + (k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r)) := by
            dsimp only [C₂]; rw [mul_pow]; ring
        _ = C₂ * H ^ (k * n) * (2 : ℝ) ^ (∑ r : Fin k, ((k : ℤ) - 1 - 2 * (r.1 : ℤ)) * j r) := by
            rw [← zpow_add₀ two_ne_zero, ← Finset.sum_add_distrib]
            congr 2; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ C₂ * H ^ (k * n) * ((2 : ℝ) ^ (k ^ 3) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s)) :=
            mul_le_mul_of_nonneg_left hzpow_le (by positivity)
        _ = C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s) := by
            ring
  let boxIdx : Finset (ℕ × (Fin (k - 1) → ℕ)) :=
    Finset.range (J_H + 1) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.range (J_H + k + 1))
  let admIdx : Finset (ℕ × (Fin (k - 1) → ℕ)) :=
    boxIdx.filter fun p ↦ IsAdm (reconstructJ p.1 p.2)
  let matFinset (p : ℕ × (Fin (k - 1) → ℕ)) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    if hadm : IsAdm (reconstructJ p.1 p.2) then (hshell_bound p.1 p.2 hadm).choose else ∅
  have hcover : Matrix.fixedRankIntMatrices n k H ⊆ admIdx.biUnion matFinset := by
    intro A hA
    have hA_rk : (A.map (Int.castRingHom ℚ)).rank = k :=
      (Matrix.mem_fixedRankIntMatrices_iff.mp hA).2
    obtain ⟨U, B, hfac, hlin, hred⟩ := exists_siegelReduced_factorization_of_rank_eq A hA_rk
    obtain ⟨hlast_le, hU_le⟩ := entry_U_and_last_gso_bound hk hH_pos hA hfac hlin hred
    let j : Fin k → ℤ := fun r ↦ Int.log 2 ‖ZLattice.gsoVec B.colVec r‖
    have hLr_pos : ∀ r : Fin k, 0 < ‖ZLattice.gsoVec B.colVec r‖ :=
      fun r ↦ norm_pos_iff.mpr (ZLattice.gsoVec_ne_zero hlin r)
    have hj_low_le : ∀ r : Fin k, (2 : ℝ) ^ j r ≤ ‖ZLattice.gsoVec B.colVec r‖ :=
      fun r ↦ by simpa [j] using Int.zpow_log_le_self one_lt_two (hLr_pos r)
    have hj_up_lt : ∀ r : Fin k, ‖ZLattice.gsoVec B.colVec r‖ < (2 : ℝ) ^ (j r + 1) :=
      fun r ↦ by simpa [j] using Int.lt_zpow_succ_log_self one_lt_two ‖ZLattice.gsoVec B.colVec r‖
    have hj0_nonneg : 0 ≤ j ⟨0, hk⟩ := by
      have h1 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (j ⟨0, hk⟩ + 1) := by
        simpa using (siegel_norm_first_ge_one hk hlin).trans_lt (hj_up_lt ⟨0, hk⟩)
      have hlt := (zpow_lt_zpow_iff_right₀ one_lt_two).mp h1
      omega
    have hj_step : ∀ s : Fin (k - 1), j ⟨s.1, by omega⟩ - 1 ≤ j ⟨s.1 + 1, by omega⟩ := by
      intro s
      have hs1 : s.1 + 1 < k := by omega
      have hlt : (2 : ℝ) ^ j ⟨s.1, by omega⟩ < (2 : ℝ) ^ (j ⟨s.1 + 1, hs1⟩ + 2) := by
        calc (2 : ℝ) ^ j ⟨s.1, by omega⟩
            ≤ ‖ZLattice.gsoVec B.colVec ⟨s.1, by omega⟩‖ := hj_low_le _
          _ < 2 * ‖ZLattice.gsoVec B.colVec ⟨s.1 + 1, hs1⟩‖ :=
              siegel_norm_lt_two_mul_succ hlin hred ⟨s.1, by omega⟩ hs1
          _ < 2 * (2 : ℝ) ^ (j ⟨s.1 + 1, hs1⟩ + 1) :=
              mul_lt_mul_of_pos_left (hj_up_lt _) two_pos
          _ = (2 : ℝ) ^ (j ⟨s.1 + 1, hs1⟩ + 2) := by
              rw [mul_comm (2 : ℝ), ← zpow_add_one₀ two_ne_zero]; congr 1; ring
      have hlt_exp := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt
      omega
    have hj_min : ∀ r : Fin k, -((k : ℤ) - 1) ≤ j r := by
      suffices h : ∀ (m : ℕ) (hm : m < k), -(m : ℤ) ≤ j ⟨m, hm⟩ by
        intro r
        have hr : -(r.1 : ℤ) ≤ j r := h r.1 r.2
        have hr_lt : r.1 < k := r.2
        omega
      intro m
      induction m with
      | zero => intro _; simpa using hj0_nonneg
      | succ m ih =>
        intro hm1
        have hm : m < k := by omega
        have hprev := ih hm
        have hst := hj_step ⟨m, by omega⟩
        dsimp at hst; omega
    have hLr_upper : ∀ r : Fin k,
        ‖ZLattice.gsoVec B.colVec r‖ ≤ (2 : ℝ) ^ (k - 1) * (n : ℝ) * H := by
      intro r
      let last : Fin k := ⟨k - 1, by omega⟩
      have hr_le : r ≤ last := Fin.le_def.mpr (by dsimp [last]; omega)
      have h1 := siegel_norm_le_pow_mul_of_le hlin hred hr_le
      have h2 : (2 : ℝ) ^ (last.1 - r.1) ≤ (2 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ one_le_two (by dsimp [last]; omega)
      calc ‖ZLattice.gsoVec B.colVec r‖
          ≤ (2 : ℝ) ^ (last.1 - r.1) * ‖ZLattice.gsoVec B.colVec last‖ := h1
        _ ≤ (2 : ℝ) ^ (k - 1) * ((n : ℝ) * H) :=
            mul_le_mul h2 hlast_le (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (k - 1) * (n : ℝ) * H := by ring
    have hj_max : ∀ r : Fin k, j r ≤ (J_H : ℤ) := by
      intro r
      have hlt_MH : (2 : ℝ) ^ j r < (M_H : ℝ) := by
        have hfl_lt : H < (⌊H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H
        have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ one_le_two (by omega)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        calc (2 : ℝ) ^ j r
            ≤ ‖ZLattice.gsoVec B.colVec r‖ := hj_low_le r
          _ ≤ (2 : ℝ) ^ (k - 1) * (n : ℝ) * H := hLr_upper r
          _ ≤ (2 : ℝ) ^ k * (n : ℝ) * H := by gcongr
          _ < (2 : ℝ) ^ k * (n : ℝ) * ((⌊H⌋₊ : ℝ) + 1) := by gcongr
          _ = (M_H : ℝ) := by dsimp [M_H]; push_cast; ring
      have hMH_le : (M_H : ℝ) ≤ (2 : ℝ) ^ (J_H : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M_H
      exact ((zpow_lt_zpow_iff_right₀ one_lt_two).mp (hlt_MH.trans_le hMH_le)).le
    have hj_CU : ∀ r : Fin k, (2 : ℝ) ^ j r ≤ C_U * H := by
      intro r
      have hCU_ge : (2 : ℝ) ^ (k - 1) * (n : ℝ) ≤ C_U := by
        dsimp only [C_U]
        have h1 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (by omega)
        have h2 : (2 : ℝ) ^ k ≤ (1 + (2 : ℝ) ^ k) ^ 1 := by rw [pow_one]; linarith
        have h12k_ge : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ k := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
          linarith
        have h3 : (1 + (2 : ℝ) ^ k) ^ 1 ≤ (1 + (2 : ℝ) ^ k) ^ k := pow_le_pow_right₀ h12k_ge hk
        exact mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) (Nat.cast_nonneg n)
      calc (2 : ℝ) ^ j r ≤ ‖ZLattice.gsoVec B.colVec r‖ := hj_low_le r
        _ ≤ ((2 : ℝ) ^ (k - 1) * (n : ℝ)) * H := by linarith [hLr_upper r]
        _ ≤ C_U * H := mul_le_mul_of_nonneg_right hCU_ge hH_pos.le
    have hadm : IsAdm j := ⟨hj0_nonneg, fun r ↦ ⟨hj_min r, hj_max r⟩, hj_step, hj_CU⟩
    let j₀ : ℕ := (j ⟨0, hk⟩).toNat
    let d : Fin (k - 1) → ℕ := fun s ↦ (j ⟨s.1 + 1, by omega⟩ - j ⟨s.1, by omega⟩ + 1).toNat
    have hrec_eq : reconstructJ j₀ d = j := by
      ext r
      suffices h : ∀ (m : ℕ) (hm : m < k), reconstructJ j₀ d ⟨m, hm⟩ = j ⟨m, hm⟩ from h r.1 r.2
      intro m
      induction m with
      | zero =>
        intro hm0
        have h0_eq : (⟨0, hm0⟩ : Fin k) = ⟨0, hk⟩ := rfl
        rw [h0_eq]; dsimp only [reconstructJ, j₀]
        have hzero : (∑ s : Fin (k - 1), if s.1 < 0 then ((d s : ℤ) - 1) else 0) = 0 := by simp
        rw [hzero, add_zero, Int.toNat_of_nonneg hj0_nonneg]
      | succ m ih =>
        intro hm1
        have hm : m < k := by omega
        let s₀ : Fin (k - 1) := ⟨m, by omega⟩
        have hdiff_rec := hreconstruct_diff j₀ d s₀
        have hd_cast : (d s₀ : ℤ) - 1 = j ⟨m + 1, hm1⟩ - j ⟨m, hm⟩ := by
          have hnonneg : 0 ≤ j ⟨m + 1, hm1⟩ - j ⟨m, hm⟩ + 1 := by
            have := hj_step s₀; dsimp [s₀] at this; omega
          dsimp only [d, s₀]; rw [Int.toNat_of_nonneg hnonneg]; ring
        linarith [ih hm]
    have hp_box : (j₀, d) ∈ boxIdx := by
      simp only [boxIdx, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
      refine ⟨?_, fun s ↦ ?_⟩
      · have hj0_le : j ⟨0, hk⟩ ≤ (J_H : ℤ) := hj_max ⟨0, hk⟩
        dsimp only [j₀]; omega
      · have h1 := hj_max ⟨s.1 + 1, by omega⟩
        have h2 := hj_min ⟨s.1, by omega⟩
        dsimp only [d]; omega
    have hadm' : IsAdm (reconstructJ j₀ d) := hrec_eq.symm ▸ hadm
    have hp_adm : (j₀, d) ∈ admIdx := Finset.mem_filter.mpr ⟨hp_box, hadm'⟩
    refine Finset.mem_biUnion.mpr ⟨(j₀, d), hp_adm, ?_⟩
    simp only [matFinset, hadm', ↓reduceDIte]
    rw [hfac]
    refine (hshell_bound j₀ d hadm').choose_spec.1 U B ?_ ?_
    · rw [hrec_eq]; exact ⟨hlin, hred.1, fun r ↦ ⟨hj_low_le r, hj_up_lt r⟩⟩
    · intro i r
      rw [hrec_eq]
      calc |(U i r : ℝ)|
          ≤ C_U * H / ‖ZLattice.gsoVec B.colVec r‖ := hU_le i r
        _ ≤ C_U * H / (2 : ℝ) ^ j r :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (hj_low_le r)
  have hJH_bound : (J_H : ℝ) + 1 ≤ (5 / Real.log 2) * Real.log H := by
    have hMH_gt1 : 1 < M_H := by
      have h2k : 2 ≤ 2 ^ k := le_self_pow₀ (by decide : 1 ≤ 2) (by omega)
      have hn1 : 1 ≤ n := by omega
      have hfl1 : 1 ≤ ⌊H⌋₊ + 1 := by omega
      calc 1 < 2 * 1 * 1 := by decide
        _ ≤ 2 ^ k * n * (⌊H⌋₊ + 1) := Nat.mul_le_mul (Nat.mul_le_mul h2k hn1) hfl1
    have hJH_pos : 1 ≤ J_H := Nat.clog_pos (by decide : 1 < 2) hMH_gt1
    have hpow_lt : 2 ^ (J_H - 1) < M_H := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 hMH_gt1
    have hMH_real_le : (M_H : ℝ) ≤ 2 * H ^ 2 := by
      have hfl_le : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH_pos.le
      calc (M_H : ℝ) = ((2 : ℝ) ^ k * (n : ℝ)) * ((⌊H⌋₊ : ℝ) + 1) := by
            dsimp [M_H]; push_cast; ring
        _ ≤ H * (H + 1) := mul_le_mul hH_scale (by linarith) (by positivity) hH_pos.le
        _ ≤ 2 * H ^ 2 := by nlinarith
    have hpow_real_le : (2 : ℝ) ^ (J_H - 1) ≤ 2 * H ^ 2 := by
      have hlt : ((2 ^ (J_H - 1) : ℕ) : ℝ) < (M_H : ℝ) := by exact_mod_cast hpow_lt
      simpa using hlt.le.trans hMH_real_le
    have hlog_ineq : Real.log ((2 : ℝ) ^ (J_H - 1)) ≤ Real.log (2 * H ^ 2) :=
      Real.log_le_log (by positivity) hpow_real_le
    rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Real.log_pow,
      Nat.cast_sub hJH_pos] at hlog_ineq
    push_cast at hlog_ineq
    have hlog2_le_H : Real.log 2 ≤ Real.log H := Real.log_le_log two_pos (by linarith)
    have hmul : ((J_H : ℝ) + 1) * Real.log 2 ≤ 5 * Real.log H := by linarith
    exact ((le_div_iff₀ hlog2_pos).mpr hmul).trans_eq (by ring)
  have hsum_box : (∑ p ∈ boxIdx,
      C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (p.2 s)) ≤
      C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ((J_H : ℝ) + 1) * (2 : ℝ) ^ (k - 1) := by
    dsimp only [boxIdx]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    have hpi_sum : (∑ d ∈ Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.range (J_H + k + 1)),
        ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (d s)) =
        (∑ m ∈ Finset.range (J_H + k + 1), ((2 : ℝ)⁻¹) ^ m) ^ (k - 1) := by
      rw [← Finset.prod_univ_sum]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_geom : (∑ m ∈ Finset.range (J_H + k + 1), ((2 : ℝ)⁻¹) ^ m) ^ (k - 1) ≤
        (2 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_inv_two_pow_le_two _) _
    rw [hpi_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) *
            (((J_H : ℝ) + 1) * (∑ m ∈ Finset.range (J_H + k + 1), ((2 : ℝ)⁻¹) ^ m) ^ (k - 1))
        = C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ((J_H : ℝ) + 1) *
            (∑ m ∈ Finset.range (J_H + k + 1), ((2 : ℝ)⁻¹) ^ m) ^ (k - 1) := by ring
      _ ≤ C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ((J_H : ℝ) + 1) * (2 : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow_geom (by positivity)
  have hcount_nat : Matrix.fixedRankIntCount n k H ≤ ∑ p ∈ admIdx, (matFinset p).card := by
    rw [Matrix.fixedRankIntCount_def]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc (Matrix.fixedRankIntCount n k H : ℝ)
      ≤ ((∑ p ∈ admIdx, (matFinset p).card : ℕ) : ℝ) := by exact_mod_cast hcount_nat
    _ = ∑ p ∈ admIdx, ((matFinset p).card : ℝ) := by simp
    _ ≤ ∑ p ∈ admIdx,
          (C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) *
            ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (p.2 s)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hadm : IsAdm (reconstructJ p.1 p.2) := (Finset.mem_filter.mp hp).2
        simp only [matFinset, hadm, ↓reduceDIte]
        exact (hshell_bound p.1 p.2 hadm).choose_spec.2
    _ ≤ ∑ p ∈ boxIdx,
          (C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) *
            ∏ s : Fin (k - 1), ((2 : ℝ)⁻¹) ^ (p.2 s)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)
    _ ≤ C₂ * (2 : ℝ) ^ (k ^ 3) * H ^ (k * n) * ((J_H : ℝ) + 1) * (2 : ℝ) ^ (k - 1) := hsum_box
    _ = C₂ * (2 : ℝ) ^ (k ^ 3) * (2 : ℝ) ^ (k - 1) * H ^ (k * n) * ((J_H : ℝ) + 1) := by ring
    _ ≤ C₂ * (2 : ℝ) ^ (k ^ 3) * (2 : ℝ) ^ (k - 1) * H ^ (k * n) *
          ((5 / Real.log 2) * Real.log H) :=
        mul_le_mul_of_nonneg_left hJH_bound (by positivity)
    _ = C_final * (H ^ (k * n) * Real.log H) := by dsimp [C_final]; ring

end PaperLib.Diophantine
