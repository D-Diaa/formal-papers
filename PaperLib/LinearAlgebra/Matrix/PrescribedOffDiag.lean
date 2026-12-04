module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Zero-Diagonal Matrices with Prescribed Off-Diagonal Entries

Reusable theory of square zero-diagonal matrices whose off-diagonal entries lie in a prescribed
set `L` (also known as `L`-matrices, following Bukh), together with Bukh's extremal order function,
the general Alon–Babai–Rónyai / Bukh polynomial rank lower bound over arbitrary fields, affine
rank bounds for shifted Gram matrices, minimal cubic power scaling, principal submatrix extraction,
and non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.IsPrescribedOffDiag`: predicate characterizing square zero-diagonal matrices whose
  off-diagonal entries belong to a prescribed set `L`.
- `Matrix.maxPrescribedOffDiagOrder`: Bukh's extremal function giving the maximum order of an
  `L`-matrix of rank at most `r` over a field `K`.
- `Matrix.card_le_choose_rank_add_of_isPrescribedOffDiag`: general polynomial rank lower bound
  `Fintype.card ι ≤ (M.rank + L.card).choose L.card` over any field `K` and finite `L` with
  `0 ∉ L`.
- `Matrix.cbrt_le_rank_add_three_of_isPrescribedOffDiag`: real cube-root specialization for
  `|L| = 3` and `0 ∉ L`.
- `Matrix.maxPrescribedOffDiagOrder_le_choose`: upper bound
  `maxPrescribedOffDiagOrder K r (L : Set K) ≤ (r + L.card).choose L.card`.
- `Matrix.rank_smul_allOnes_add_smul_mul_transpose_le` and
  `Matrix.rank_map_int_smul_allOnes_add_smul_mul_transpose_le`: affine shifted Gram matrix rank
  bounds over fields and over `ℤ` mapped to `ℚ`.
- `Matrix.exists_pow_cube_ge_and_pow_le_mul_cbrt`: minimal cubic power scaling for incidence
  constructions.
- `Matrix.exists_principal_fin_submatrix_of_card_le` and
  `Matrix.exists_principal_fin_submatrix_int_of_card_le`: principal `n × n` submatrix extraction
  preserving symmetry, `IsPrescribedOffDiag`, and rank upper bounds.
- `Matrix.exists_isSymm_isPrescribedOffDiag_rank_two`,
  `Matrix.exists_not_isPrescribedOffDiag`,
  `Matrix.exists_isPrescribedOffDiag_rank_zero_of_zero_mem`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Section 1: Zero-Diagonal Matrices with Prescribed Off-Diagonal Entries -/

section PrescribedOffDiag

variable {m n R S : Type*}

/-- A square matrix `M` has prescribed off-diagonal entries in `L` (i.e. is an `L`-matrix) if all
diagonal entries are zero and all off-diagonal entries belong to `L`. -/
def IsPrescribedOffDiag [Zero R] (L : Set R) (M : Matrix n n R) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, i ≠ j → M i j ∈ L

theorem isPrescribedOffDiag_def [Zero R] (L : Set R) (M : Matrix n n R) :
    M.IsPrescribedOffDiag L ↔ (∀ i, M i i = 0) ∧ ∀ i j, i ≠ j → M i j ∈ L :=
  Iff.rfl

@[simp, grind =]
theorem isPrescribedOffDiag_iff [Zero R] {L : Set R} {M : Matrix n n R} :
    M.IsPrescribedOffDiag L ↔ (∀ i, M i i = 0) ∧ ∀ i j, i ≠ j → M i j ∈ L :=
  Iff.rfl

theorem IsPrescribedOffDiag.diag_eq_zero [Zero R] {L : Set R} {M : Matrix n n R}
    (h : M.IsPrescribedOffDiag L) (i : n) : M i i = 0 :=
  h.1 i

theorem IsPrescribedOffDiag.offDiag_mem [Zero R] {L : Set R} {M : Matrix n n R}
    (h : M.IsPrescribedOffDiag L) {i j : n} (hij : i ≠ j) : M i j ∈ L :=
  h.2 i j hij

/-- Monotonicity of `IsPrescribedOffDiag` with respect to enlarging the prescribed entry set. -/
theorem IsPrescribedOffDiag.mono [Zero R] {L₁ L₂ : Set R} (hL : L₁ ⊆ L₂) {M : Matrix n n R}
    (h : M.IsPrescribedOffDiag L₁) : M.IsPrescribedOffDiag L₂ :=
  ⟨h.1, fun i j hij ↦ hL (h.2 i j hij)⟩

/-- Transposing a matrix preserves `IsPrescribedOffDiag`. -/
theorem IsPrescribedOffDiag.transpose [Zero R] {L : Set R} {M : Matrix n n R}
    (h : M.IsPrescribedOffDiag L) : Mᵀ.IsPrescribedOffDiag L :=
  ⟨fun i ↦ h.1 i, fun i j hij ↦ h.2 j i hij.symm⟩

/-- Equivalence form of transpose invariance for `IsPrescribedOffDiag`. -/
theorem isPrescribedOffDiag_transpose_iff [Zero R] {L : Set R} {M : Matrix n n R} :
    Mᵀ.IsPrescribedOffDiag L ↔ M.IsPrescribedOffDiag L :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Extracting a principal submatrix along an injective index map preserves
`IsPrescribedOffDiag`. -/
theorem IsPrescribedOffDiag.submatrix [Zero R] {L : Set R} {M : Matrix n n R}
    (h : M.IsPrescribedOffDiag L) {f : m → n} (hf : Function.Injective f) :
    (M.submatrix f f).IsPrescribedOffDiag L :=
  ⟨fun i ↦ h.1 (f i), fun i j hij ↦ h.2 (f i) (f j) (hf.ne hij)⟩

/-- Applying a zero-preserving homomorphism entrywise sends an `L`-matrix to a `(φ '' L)`-matrix. -/
theorem IsPrescribedOffDiag.map [Zero R] [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (φ : F) {L : Set R} {M : Matrix n n R} (h : M.IsPrescribedOffDiag L) :
    (M.map φ).IsPrescribedOffDiag (φ '' L) :=
  ⟨fun i ↦ by simp [h.1 i], fun i j hij ↦ ⟨M i j, h.2 i j hij, rfl⟩⟩

/-- The zero matrix is an `L`-matrix whenever `0 ∈ L`. -/
theorem IsPrescribedOffDiag.zero [Zero R] {L : Set R} (h0 : (0 : R) ∈ L) :
    (0 : Matrix n n R).IsPrescribedOffDiag L :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ h0⟩

/-- On a subsingleton index type, the zero matrix is an `L`-matrix for every set `L`. -/
theorem isPrescribedOffDiag_of_subsingleton [Zero R] [Subsingleton n] (L : Set R) :
    (0 : Matrix n n R).IsPrescribedOffDiag L :=
  ⟨fun _ ↦ rfl, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- Over a field, a matrix of rank zero is the zero matrix. -/
theorem eq_zero_of_rank_zero {K : Type*} [Field K] [Fintype n] {M : Matrix m n K}
    (hr : M.rank = 0) : M = 0 := by
  have hrange : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hr
  have hlin : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
  classical
  ext i j
  have hv := congr_fun (congr_arg (fun f : (n → K) →ₗ[K] (m → K) ↦ f (Pi.single j 1)) hlin) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv

/-- If `0 ∉ L` and the zero matrix is an `L`-matrix, then the index type is subsingleton. -/
theorem IsPrescribedOffDiag.subsingleton_of_zero_notMem_of_eq_zero [Zero R] {L : Set R}
    (h0 : (0 : R) ∉ L) {M : Matrix n n R} (hM : M.IsPrescribedOffDiag L) (hzero : M = 0) :
    Subsingleton n := by
  refine ⟨fun i j ↦ ?_⟩
  by_contra hij
  have hmem : M i j ∈ L := hM.offDiag_mem hij
  rw [hzero, Matrix.zero_apply] at hmem
  exact h0 hmem

/-- If `0 ∉ L` and an `L`-matrix over a field has rank zero, then its order is at most `1`. -/
theorem IsPrescribedOffDiag.card_le_one_of_zero_notMem_of_rank_zero {K : Type*} [Field K]
    [Fintype n] {L : Set K} (h0 : (0 : K) ∉ L) {M : Matrix n n K}
    (hM : M.IsPrescribedOffDiag L) (hr : M.rank = 0) : Fintype.card n ≤ 1 := by
  have : Subsingleton n :=
    hM.subsingleton_of_zero_notMem_of_eq_zero h0 (eq_zero_of_rank_zero hr)
  exact Fintype.card_le_one_iff_subsingleton.mpr this

end PrescribedOffDiag

/-! ### Section 2: Bukh's Extremal Order Function -/

section ExtremalOrder

variable (K : Type*) [Field K]

/-- Bukh's extremal function: the supremum of orders `n` for which there exists an `n × n`
`L`-matrix over `K` of rank at most `r`. When bounded above (in particular when `L` is finite and
`0 ∉ L`), this equals the maximum order of such a matrix. -/
noncomputable def maxPrescribedOffDiagOrder (r : ℕ) (L : Set K) : ℕ :=
  sSup {n : ℕ | ∃ M : Matrix (Fin n) (Fin n) K, M.IsPrescribedOffDiag L ∧ M.rank ≤ r}

theorem maxPrescribedOffDiagOrder_def (r : ℕ) (L : Set K) :
    maxPrescribedOffDiagOrder K r L =
      sSup {n : ℕ | ∃ M : Matrix (Fin n) (Fin n) K, M.IsPrescribedOffDiag L ∧ M.rank ≤ r} :=
  rfl

/-- Any `n × n` `L`-matrix of rank at most `r` yields a lower bound `n ≤ maxPrescribedOffDiagOrder`,
assuming the set of achievable orders is bounded above. -/
theorem le_maxPrescribedOffDiagOrder {r n : ℕ} {L : Set K}
    (hbdd : BddAbove {m : ℕ | ∃ M : Matrix (Fin m) (Fin m) K,
      M.IsPrescribedOffDiag L ∧ M.rank ≤ r})
    {M : Matrix (Fin n) (Fin n) K} (hM : M.IsPrescribedOffDiag L) (hr : M.rank ≤ r) :
    n ≤ maxPrescribedOffDiagOrder K r L :=
  le_csSup hbdd ⟨M, hM, hr⟩

/-- Whenever the achievable orders are bounded above, `maxPrescribedOffDiagOrder K r L ≥ 1`,
witnessed by the `1 × 1` zero matrix. -/
theorem one_le_maxPrescribedOffDiagOrder_of_bddAbove {r : ℕ} {L : Set K}
    (hbdd : BddAbove {m : ℕ | ∃ M : Matrix (Fin m) (Fin m) K,
      M.IsPrescribedOffDiag L ∧ M.rank ≤ r}) :
    1 ≤ maxPrescribedOffDiagOrder K r L := by
  refine le_maxPrescribedOffDiagOrder K hbdd (M := (0 : Matrix (Fin 1) (Fin 1) K))
    (isPrescribedOffDiag_of_subsingleton L) ?_
  rw [Matrix.rank_zero]
  exact Nat.zero_le r

/-- If every `L`-matrix over `K` of rank at most `r` has order at most `B`, then
`maxPrescribedOffDiagOrder K r L ≤ B`. -/
theorem maxPrescribedOffDiagOrder_le {r B : ℕ} {L : Set K}
    (hB : ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) K,
      M.IsPrescribedOffDiag L → M.rank ≤ r → n ≤ B) :
    maxPrescribedOffDiagOrder K r L ≤ B := by
  refine csSup_le ?_ ?_
  · refine ⟨1, (0 : Matrix (Fin 1) (Fin 1) K), isPrescribedOffDiag_of_subsingleton L, ?_⟩
    rw [Matrix.rank_zero]
    exact Nat.zero_le r
  · rintro n ⟨M, hM, hr⟩
    exact hB n M hM hr

end ExtremalOrder

/-! ### Section 3: General Polynomial Rank Lower Bound -/

section PolynomialLowerBound

private lemma linearForm_totalDegree_le_one {r : ℕ} {K : Type*} [CommRing K] (u : Fin r → K) :
    (∑ k : Fin r, MvPolynomial.C (u k) * MvPolynomial.X k).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  refine Finset.sup_le fun k _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  by_cases hnt : Nontrivial K
  · exact (MvPolynomial.totalDegree_X k).le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : (MvPolynomial.X k : MvPolynomial (Fin r) K) = 0 := Subsingleton.elim _ _
    rw [hzero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1

private lemma prod_sub_C_mem_restrictTotalDegree {r : ℕ} {K : Type*} [CommRing K]
    (L : Finset K) (p : MvPolynomial (Fin r) K) (hp : p.totalDegree ≤ 1) :
    (∏ a ∈ L, (p - MvPolynomial.C a)) ∈ MvPolynomial.restrictTotalDegree (Fin r) K L.card := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine (MvPolynomial.totalDegree_finsetProd L _).trans ?_
  calc ∑ a ∈ L, (p - MvPolynomial.C a).totalDegree
      ≤ ∑ _a ∈ L, 1 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
        rw [← map_neg, MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
    _ = L.card := by simp

/-- **Alon–Babai–Rónyai / Bukh Polynomial Rank Lower Bound**: Over any field `K` and any finite
set `L : Finset K` with `0 ∉ L`, every `L`-matrix `M : Matrix ι ι K` satisfies
`Fintype.card ι ≤ (M.rank + L.card).choose L.card`. -/
theorem card_le_choose_rank_add_of_isPrescribedOffDiag {ι K : Type*} [Fintype ι] [Field K]
    {L : Finset K} (h0 : (0 : K) ∉ L) {M : Matrix ι ι K}
    (hM : M.IsPrescribedOffDiag (L : Set K)) :
    Fintype.card ι ≤ (M.rank + L.card).choose L.card := by
  classical
  obtain ⟨U, V, hUV⟩ := M.exists_eq_mul_fin_rank
  let r := M.rank
  let lin : ι → MvPolynomial (Fin r) K :=
    fun i ↦ ∑ k : Fin r, MvPolynomial.C (U i k) * MvPolynomial.X k
  let f : ι → MvPolynomial (Fin r) K :=
    fun i ↦ ∏ a ∈ L, (lin i - MvPolynomial.C a)
  have hf_mem : ∀ i, f i ∈ MvPolynomial.restrictTotalDegree (Fin r) K L.card :=
    fun i ↦ prod_sub_C_mem_restrictTotalDegree L (lin i) (linearForm_totalDegree_le_one (U i))
  let g : ι → MvPolynomial.restrictTotalDegree (Fin r) K L.card :=
    fun i ↦ ⟨f i, hf_mem i⟩
  have heval_lin : ∀ i j, MvPolynomial.eval (fun k ↦ V k j) (lin i) = M i j := by
    intro i j
    have hMij : M i j = (U * V) i j := congr_fun (congr_fun hUV i) j
    rw [hMij, Matrix.mul_apply]
    simp only [lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl
  have heval_f : ∀ i j, MvPolynomial.eval (fun k ↦ V k j) (f i) = ∏ a ∈ L, (M i j - a) := by
    intro i j
    simp only [f, map_prod, map_sub, MvPolynomial.eval_C, heval_lin]
  have hdiag_ne : (∏ a ∈ L, ((0 : K) - a)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a ha hzero
    exact h0 (by rwa [sub_eq_zero.mp hzero])
  have hlinind : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : MvPolynomial.eval (fun k ↦ V k j) (∑ i : ι, c i • f i) = 0 := by
      have hsub : (∑ i : ι, c i • f i) = ((∑ i : ι, c i • g i :
          MvPolynomial.restrictTotalDegree (Fin r) K L.card) : MvPolynomial (Fin r) K) := by
        simp [g]
      rw [hsub, hc, Submodule.coe_zero, map_zero]
    rw [map_sum] at hval
    have hsum : ∑ i : ι, c i * MvPolynomial.eval (fun k ↦ V k j) (f i) =
        c j * ∏ a ∈ L, ((0 : K) - a) := by
      rw [Finset.sum_eq_single j]
      · rw [heval_f, hM.diag_eq_zero j]
      · intro i _ hij
        rw [heval_f, Finset.prod_eq_zero (hM.offDiag_mem hij) (sub_self _), mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hev_smul : ∀ i, MvPolynomial.eval (fun k ↦ V k j) (c i • f i) =
        c i * MvPolynomial.eval (fun k ↦ V k j) (f i) := by
      intro i
      rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    simp_rw [hev_smul] at hval
    rw [hsum] at hval
    exact (mul_eq_zero.mp hval).resolve_right hdiag_ne
  have hcard :
      Fintype.card ι ≤ Module.finrank K (MvPolynomial.restrictTotalDegree (Fin r) K L.card) :=
    hlinind.fintype_card_le_finrank
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.add_comm L.card r,
    Nat.choose_symm_add] at hcard
  exact hcard

/-- Cube-root rank lower bound for three-element forbidden sets `L` with `0 ∉ L`:
`(6 * Fintype.card ι) ^ (1 / 3) - 3 ≤ M.rank`. -/
theorem cbrt_le_rank_add_three_of_isPrescribedOffDiag {ι K : Type*} [Fintype ι] [Field K]
    {L : Finset K} (h0 : (0 : K) ∉ L) (hcard : L.card = 3) {M : Matrix ι ι K}
    (hM : M.IsPrescribedOffDiag (L : Set K)) :
    ((6 * (Fintype.card ι : ℝ)) ^ (1 / 3 : ℝ)) - 3 ≤ (M.rank : ℝ) := by
  have hpoly := card_le_choose_rank_add_of_isPrescribedOffDiag h0 hM
  rw [hcard] at hpoly
  have h6 : 6 * Fintype.card ι ≤ (M.rank + 3) ^ 3 := by
    have hfac : (M.rank + 3).choose 3 * 6 = (M.rank + 3) * (M.rank + 2) * (M.rank + 1) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (M.rank + 3) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdesc
      have hsub1 : M.rank + 3 - 2 = M.rank + 1 := by omega
      have hsub2 : M.rank + 3 - 1 = M.rank + 2 := by omega
      have hsub0 : M.rank + 3 - 0 = M.rank + 3 := by omega
      rw [hsub1, hsub2, hsub0] at hdesc
      linarith
    have hmul : 6 * Fintype.card ι ≤ (M.rank + 3).choose 3 * 6 := by omega
    have hcube : (M.rank + 3) * (M.rank + 2) * (M.rank + 1) ≤ (M.rank + 3) ^ 3 := by
      have h1 : M.rank + 2 ≤ M.rank + 3 := by omega
      have h2 : M.rank + 1 ≤ M.rank + 3 := by omega
      calc (M.rank + 3) * (M.rank + 2) * (M.rank + 1)
          ≤ (M.rank + 3) * (M.rank + 3) * (M.rank + 3) := by gcongr
        _ = (M.rank + 3) ^ 3 := by ring
    omega
  have h6r : (6 * (Fintype.card ι : ℝ)) ≤ ((M.rank : ℝ) + 3) ^ (3 : ℕ) := by
    exact_mod_cast h6
  have hrpos : (0 : ℝ) ≤ (M.rank : ℝ) + 3 := by positivity
  have hcbrt : (6 * (Fintype.card ι : ℝ)) ^ (1 / 3 : ℝ) ≤ (M.rank : ℝ) + 3 := by
    calc (6 * (Fintype.card ι : ℝ)) ^ (1 / 3 : ℝ)
        ≤ (((M.rank : ℝ) + 3) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = ((M.rank : ℝ) + 3) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos]
          norm_num
      _ = (M.rank : ℝ) + 3 := by norm_num
  linarith

/-- For any finite set `L : Finset K` with `0 ∉ L`, the set of orders of `L`-matrices of rank at
most `r` is bounded above by `(r + L.card).choose L.card`. -/
theorem bddAbove_prescribedOffDiagOrder_of_finite (K : Type*) [Field K] (r : ℕ) {L : Finset K}
    (h0 : (0 : K) ∉ L) :
    BddAbove {n : ℕ | ∃ M : Matrix (Fin n) (Fin n) K,
      M.IsPrescribedOffDiag (L : Set K) ∧ M.rank ≤ r} := by
  refine ⟨(r + L.card).choose L.card, ?_⟩
  rintro n ⟨M, hM, hr⟩
  have hcard := card_le_choose_rank_add_of_isPrescribedOffDiag h0 hM
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (Nat.choose_le_choose L.card (Nat.add_le_add_right hr L.card))

/-- Upper bound on Bukh's extremal function:
`maxPrescribedOffDiagOrder K r L ≤ (r + |L| choose |L|)` whenever `L` is finite and `0 ∉ L`. -/
theorem maxPrescribedOffDiagOrder_le_choose (K : Type*) [Field K] (r : ℕ) {L : Finset K}
    (h0 : (0 : K) ∉ L) :
    maxPrescribedOffDiagOrder K r (L : Set K) ≤ (r + L.card).choose L.card := by
  refine maxPrescribedOffDiagOrder_le K fun n M hM hr ↦ ?_
  have hcard := card_le_choose_rank_add_of_isPrescribedOffDiag h0 hM
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (Nat.choose_le_choose L.card (Nat.add_le_add_right hr L.card))

end PolynomialLowerBound

/-! ### Section 4: Shifted Gram Matrix Rank Bounds, Cubic Scaling, and Submatrix Extraction -/

section ShiftedGramAndExtraction

/-- Over a field, any constant matrix has rank at most `1`. -/
theorem rank_of_const_le_one {m n K : Type*} [Fintype n] [Field K] (c : K) :
    (Matrix.of (fun (_ : m) (_ : n) ↦ c)).rank ≤ 1 := by
  have heq : Matrix.of (fun (_ : m) (_ : n) ↦ c) =
      Matrix.vecMulVec (fun _ : m ↦ c) (fun _ : n ↦ (1 : K)) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

/-- Scaling a matrix over a field does not increase its rank. -/
theorem rank_smul_le {m n K : Type*} [Fintype n] [Field K] (c : K) (A : Matrix m n K) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, Matrix.rank_zero]
    exact Nat.zero_le _
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- Rank bound for affine shifts of Gram matrices: over any field `K`,
`(a • J + δ • (B * Bᵀ)).rank ≤ 1 + Fintype.card n` where `J` is the all-ones matrix. -/
theorem rank_smul_allOnes_add_smul_mul_transpose_le {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] (a δ : K) (B : Matrix m n K) :
    (a • Matrix.of (fun (_ _ : m) ↦ (1 : K)) + δ • (B * Bᵀ)).rank ≤ 1 + Fintype.card n := by
  have h1 : (a • Matrix.of (fun (_ _ : m) ↦ (1 : K))).rank ≤ 1 :=
    (rank_smul_le a _).trans (rank_of_const_le_one 1)
  have h2 : (δ • (B * Bᵀ)).rank ≤ Fintype.card n :=
    (rank_smul_le δ _).trans ((Matrix.rank_mul_le_left B Bᵀ).trans B.rank_le_card_width)
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add h1 h2)

/-- Integer-to-rational rank transfer for affine shifted Gram matrices: for `B : Matrix m n ℤ` and
integers `a, δ`, the rational image of `a • J + δ • (B * Bᵀ)` has rank at most
`1 + Fintype.card n`. -/
theorem rank_map_int_smul_allOnes_add_smul_mul_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    (a δ : ℤ) (B : Matrix m n ℤ) :
    ((a • Matrix.of (fun (_ _ : m) ↦ (1 : ℤ)) + δ • (B * Bᵀ)).map (Int.castRingHom ℚ)).rank ≤
      1 + Fintype.card n := by
  have hmap :
      (a • Matrix.of (fun (_ _ : m) ↦ (1 : ℤ)) + δ • (B * Bᵀ)).map (Int.castRingHom ℚ) =
        (a : ℚ) • Matrix.of (fun (_ _ : m) ↦ (1 : ℚ)) +
          (δ : ℚ) • (B.map (Int.castRingHom ℚ) * (B.map (Int.castRingHom ℚ))ᵀ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hmap]
  exact rank_smul_allOnes_add_smul_mul_transpose_le (a : ℚ) (δ : ℚ) (B.map (Int.castRingHom ℚ))

/-- Minimal cubic power scaling: for every `r ≥ 2` and `n ≥ 1`, there exists `k ≥ 1` such that
`n ≤ r ^ (3 * k)`, `(r ^ k : ℝ) ≤ r * n ^ (1 / 3)`, and for every `D : ℕ`,
`1 + D * r ^ k ≤ (1 + D * r) * n ^ (1 / 3)`. -/
theorem exists_pow_cube_ge_and_pow_le_mul_cbrt {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n ≤ r ^ (3 * k) ∧
      ((r : ℝ) ^ k ≤ (r : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      ∀ D : ℕ, (1 + (D : ℝ) * (r : ℝ) ^ k) ≤ (1 + (D : ℝ) * (r : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ n ≤ r ^ (3 * k) := by
    refine ⟨n, hn, ?_⟩
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    have hbase : 2 ^ n ≤ r ^ (3 * n) := by
      calc 2 ^ n ≤ r ^ n := Nat.pow_le_pow_left hr n
        _ ≤ r ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    exact hpow.le.trans hbase
  let k := Nat.find hex
  have hk : 1 ≤ k ∧ n ≤ r ^ (3 * k) := Nat.find_spec hex
  have h1le_cbrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.one_le_rpow hn1 (by norm_num)
  have hpow_le : (r : ℝ) ^ k ≤ (r : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_cases hk1 : k = 1
    · rw [hk1, pow_one]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
        _ ≤ (r : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h1le_cbrt hr0
    · have hk2 : 2 ≤ k := by omega
      have hnot : ¬ (1 ≤ k - 1 ∧ n ≤ r ^ (3 * (k - 1))) :=
        Nat.find_min hex (by omega : k - 1 < k)
      have hlt_nat : r ^ (3 * (k - 1)) < n := by omega
      have hlt_real : ((r : ℝ) ^ (k - 1)) ^ (3 : ℕ) ≤ (n : ℝ) := by
        have hnat : (r ^ (k - 1)) ^ 3 ≤ n := by
          rw [← pow_mul, mul_comm]
          exact hlt_nat.le
        exact_mod_cast hnat
      have hrk1_nonneg : (0 : ℝ) ≤ (r : ℝ) ^ (k - 1) := by positivity
      have hcbrt : (r : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        calc (r : ℝ) ^ (k - 1)
            = ((r : ℝ) ^ (k - 1)) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by norm_num
          _ = (((r : ℝ) ^ (k - 1)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
              rw [Real.rpow_mul hrk1_nonneg]
              norm_num
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      have hr_pow : (r : ℝ) ^ k = (r : ℝ) * (r : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hr_pow]
      exact mul_le_mul_of_nonneg_left hcbrt (by positivity)
  refine ⟨k, hk.1, hk.2, hpow_le, fun D ↦ ?_⟩
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
  calc 1 + (D : ℝ) * (r : ℝ) ^ k
      ≤ 1 * (n : ℝ) ^ (1 / 3 : ℝ) + (D : ℝ) * ((r : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
        gcongr
        simpa using h1le_cbrt
    _ = (1 + (D : ℝ) * (r : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by ring

/-- Principal `n × n` submatrix extraction over a field: given a matrix `M : Matrix α α K` on a
finite type `α` of cardinality at least `n`, there exists a principal submatrix
`N : Matrix (Fin n) (Fin n) K` inheriting symmetry, `IsPrescribedOffDiag L`, and
`N.rank ≤ M.rank`. -/
theorem exists_principal_fin_submatrix_of_card_le {α K : Type*} [Fintype α] [Field K] {n : ℕ}
    (hn : n ≤ Fintype.card α) {L : Set K} {M : Matrix α α K}
    (hsymm : M.IsSymm) (hM : M.IsPrescribedOffDiag L) :
    ∃ N : Matrix (Fin n) (Fin n) K, N.IsSymm ∧ N.IsPrescribedOffDiag L ∧ N.rank ≤ M.rank := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : Fin n → α := fun i ↦ e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 := e.symm.injective hij
    exact Fin.ext (Fin.mk.inj h1)
  exact ⟨M.submatrix f f, hsymm.submatrix f, hM.submatrix hf, Matrix.rank_submatrix_le M f f⟩

/-- Principal `n × n` submatrix extraction over `ℤ` with rational rank bound: given an integer
matrix `M : Matrix α α ℤ` with `n ≤ Fintype.card α`, there exists `N : Matrix (Fin n) (Fin n) ℤ`
inheriting symmetry, `IsPrescribedOffDiag L`, and rational rank bound
`(N.map (Int.castRingHom ℚ)).rank ≤ (M.map (Int.castRingHom ℚ)).rank`. -/
theorem exists_principal_fin_submatrix_int_of_card_le {α : Type*} [Fintype α] {n : ℕ}
    (hn : n ≤ Fintype.card α) {L : Set ℤ} {M : Matrix α α ℤ}
    (hsymm : M.IsSymm) (hM : M.IsPrescribedOffDiag L) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ,
      N.IsSymm ∧ N.IsPrescribedOffDiag L ∧
        (N.map (Int.castRingHom ℚ)).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : Fin n → α := fun i ↦ e.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 := e.symm.injective hij
    exact Fin.ext (Fin.mk.inj h1)
  refine ⟨M.submatrix f f, hsymm.submatrix f, hM.submatrix hf, ?_⟩
  have hsub : (M.submatrix f f).map (Int.castRingHom ℚ) =
      (M.map (Int.castRingHom ℚ)).submatrix f f := by
    ext i j
    rfl
  rw [hsub]
  exact Matrix.rank_submatrix_le (M.map (Int.castRingHom ℚ)) f f

end ShiftedGramAndExtraction

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ℚ`: the `2 × 2` exchange matrix is symmetric, has prescribed
off-diagonal entry set `{1}`, and has rank `2`. -/
theorem exists_isSymm_isPrescribedOffDiag_rank_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ,
      M.IsSymm ∧ M.IsPrescribedOffDiag ({1} : Set ℚ) ∧ M.rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp [M]
    · simp [M, h, Ne.symm h]
  · refine ⟨fun i ↦ by simp [M], fun i j hij ↦ by simp [M, hij]⟩
  · have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [M]
    simpa using Matrix.rank_of_det_ne_zero hdet

/-- Negative witness over `ℚ`: the `2 × 2` identity matrix is not a `{1}`-matrix. -/
theorem exists_not_isPrescribedOffDiag :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ, ¬ M.IsPrescribedOffDiag ({1} : Set ℚ) := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ), fun h ↦ ?_⟩
  have h00 := h.diag_eq_zero 0
  norm_num at h00

/-- Non-vacuity witness in positive characteristic (`ZMod 5`): the `2 × 2` exchange matrix is a
symmetric `{1}`-matrix of rank `2`. -/
theorem exists_isSymm_isPrescribedOffDiag_zmod5 :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 5),
      M.IsSymm ∧ M.IsPrescribedOffDiag ({1} : Set (ZMod 5)) ∧ M.rank = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp [M]
    · simp [M, h, Ne.symm h]
  · refine ⟨fun i ↦ by simp [M], fun i j hij ↦ by simp [M, hij]⟩
  · have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [M]
    simpa using Matrix.rank_of_det_ne_zero hdet

/-- Sharpness witness for the `0 ∉ L` hypothesis: when `0 ∈ L` (here `L = {0, 1, 2}` over `ℚ`),
for every `n : ℕ` there exists a symmetric `n × n` `L`-matrix of rank `0`. -/
theorem exists_isPrescribedOffDiag_rank_zero_of_zero_mem (n : ℕ) :
    ∃ M : Matrix (Fin n) (Fin n) ℚ,
      M.IsSymm ∧ M.IsPrescribedOffDiag ({0, 1, 2} : Set ℚ) ∧ M.rank = 0 :=
  ⟨0, Matrix.isSymm_zero, IsPrescribedOffDiag.zero (by simp), Matrix.rank_zero⟩

end Witnesses

end Matrix
