module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Matrix.InnerProductSup

/-!
# Discrete Sign Optimum and Hilbert-Space Relaxation for Real Matrices

This module develops the two canonical bilinear optima underlying Grothendieck's inequality for
finite real matrices `A : Matrix μ ν ℝ`:

1. The discrete bilinear sign optimum `PaperLib.Grothendieck.signOpt`, defined as the maximum of
   `|∑ i, ∑ j, A i j * (x i * y j)|` over sign vectors `x : μ → {-1, 1}`, `y : ν → {-1, 1}`,
   together with its equivalence to the `ℓ_∞` unit-cube scalar supremum `|x i| ≤ 1, |y j| ≤ 1`,
   finitary attainment, definiteness, homogeneity, and symmetry under negation, transposition, and
   bijective reindexing.
2. The Hilbert unit-sphere (semidefinite programming) relaxation `PaperLib.Grothendieck.hilbertOpt`,
   defined as the supremum of `|∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|` over finite-dimensional Euclidean
   unit vectors. Using compactness of closed unit balls in `EuclideanSpace ℝ (μ ⊕ ν)` and
   coordinatewise boundary dilation onto the unit sphere, we prove that `hilbertOpt A` coincides
   with `A.innerProductSup`, attains its value on the unit sphere in
   `EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν))` whenever
   `0 < Fintype.card μ + Fintype.card ν`, and dominates unit-ball inner-product bilinear forms in
   every real inner product space.
3. Exact evaluation of both optima on the `2 × 2` Hadamard (CHSH) matrix `!![(1 : ℝ), 1; 1, -1]`,
   giving `signOpt = 2` and `hilbertOpt = 2 * √2`.

## Main definitions

* `PaperLib.Grothendieck.IsSignVec`: predicate that every coordinate of `x : μ → ℝ` lies in
  `{-1, 1}`.
* `PaperLib.Grothendieck.signOpt`: discrete bilinear sign optimum
  `max_{x, y ∈ {-1, 1}} |∑ i, ∑ j, A i j * (x i * y j)|`.
* `PaperLib.Grothendieck.hilbertOpt`: Hilbert unit-sphere bilinear optimum
  `sup_{d, ‖u_i‖ = ‖w_j‖ = 1} |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|`.

## Main results

* `PaperLib.Grothendieck.exists_isSignVec_eq_signOpt`: attainment of `signOpt A` by sign vectors.
* `PaperLib.Grothendieck.abs_sum_le_signOpt_of_abs_le_one` and
  `PaperLib.Grothendieck.signOpt_eq_sSup_scalar`: equivalence of `signOpt A` with the scalar
  `[-1, 1]` unit-cube supremum.
* `PaperLib.Grothendieck.hilbertOpt_eq_innerProductSup`: identification
  `hilbertOpt A = A.innerProductSup` for all finite index types.
* `PaperLib.Grothendieck.exists_unit_attainment_hilbertOpt`: spherical attainment of `hilbertOpt A`
  in dimension `Fintype.card μ + Fintype.card ν` whenever `0 < Fintype.card μ + Fintype.card ν`.
* `PaperLib.Grothendieck.abs_sum_inner_le_hilbertOpt`: domination of unit-ball bilinear forms in
  any real inner product space by `hilbertOpt A`.
* `PaperLib.Grothendieck.signOpt_le_hilbertOpt`: relaxation inequality `signOpt A ≤ hilbertOpt A`.
* `PaperLib.Grothendieck.signOpt_hadamardTwo` and `PaperLib.Grothendieck.hilbertOpt_hadamardTwo`:
  exact values `2` and `2 * √2` on the `2 × 2` Hadamard matrix.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  Bol. Soc. Mat. São Paulo 8 (1953), 1–79.
* G. Pisier, *Similarity Problems and Completely Bounded Maps*, 2nd ed., Lecture Notes in
  Mathematics 1618, Springer, 2001.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Studies in Advanced
  Mathematics 78, Cambridge University Press, 2003.
* G. Pisier, *Grothendieck's Theorem, past and present*, Bull. Amer. Math. Soc. (N.S.) 49 (2012),
  no. 2, 237–323 (published electronically 2011).

## Tags

Grothendieck inequality, sign optimum, Hilbert relaxation, semidefinite relaxation, Hadamard matrix
-/

public section

namespace PaperLib.Grothendieck

open scoped InnerProductSpace Matrix

/-! ### Sign vectors -/

section SignVec

variable {μ : Type*}

/-- A vector `x : μ → ℝ` is a sign vector if every coordinate lies in `{-1, 1}`. -/
@[expose] def IsSignVec (x : μ → ℝ) : Prop :=
  ∀ i, x i = 1 ∨ x i = -1

/-- Every coordinate of a sign vector has absolute value `1`. -/
theorem IsSignVec.abs_eq_one {x : μ → ℝ} (hx : IsSignVec x) (i : μ) : |x i| = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Every coordinate of a sign vector squares to `1`. -/
theorem IsSignVec.sq_eq_one {x : μ → ℝ} (hx : IsSignVec x) (i : μ) : x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- The negation of a sign vector is a sign vector. -/
theorem IsSignVec.neg {x : μ → ℝ} (hx : IsSignVec x) : IsSignVec (-x) := fun i ↦ by
  rcases hx i with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- The constant `1` vector is a sign vector. -/
theorem isSignVec_one : IsSignVec (fun _ : μ ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

end SignVec

/-! ### Discrete sign optimum -/

section SignOpt

variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- The discrete bilinear sign optimum
`OPT(A) = max_{x, y ∈ {±1}} |∑ i, ∑ j, A i j * (x i * y j)|`. -/
noncomputable def signOpt (A : Matrix μ ν ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
    v = |∑ i, ∑ j, A i j * (x i * y j)|}

/-- Definitional expansion of `signOpt`. -/
theorem signOpt_def (A : Matrix μ ν ℝ) :
    signOpt A = sSup {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = |∑ i, ∑ j, A i j * (x i * y j)|} := by
  rfl

private lemma signOptSet_nonempty (A : Matrix μ ν ℝ) :
    {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = |∑ i, ∑ j, A i j * (x i * y j)|}.Nonempty :=
  ⟨_, fun _ ↦ 1, fun _ ↦ 1, isSignVec_one, isSignVec_one, rfl⟩

private lemma abs_sum_mul_le_sum_sum_abs (A : Matrix μ ν ℝ) {x : μ → ℝ} {y : ν → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |∑ i, ∑ j, A i j * (x i * y j)| ≤ ∑ i, ∑ j, |A i j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hy j)).trans (hx i))

private lemma bddAbove_signOptSet (A : Matrix μ ν ℝ) :
    BddAbove {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = |∑ i, ∑ j, A i j * (x i * y j)|} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨x, y, hx, hy, rfl⟩
  exact abs_sum_mul_le_sum_sum_abs A (fun i ↦ (hx.abs_eq_one i).le) (fun j ↦ (hy.abs_eq_one j).le)

/-- Every pair of sign vectors achieves at most `signOpt A` in absolute bilinear value. -/
theorem abs_sum_le_signOpt (A : Matrix μ ν ℝ) {x : μ → ℝ} {y : ν → ℝ}
    (hx : IsSignVec x) (hy : IsSignVec y) :
    |∑ i, ∑ j, A i j * (x i * y j)| ≤ signOpt A :=
  le_csSup (bddAbove_signOptSet A) ⟨x, y, hx, hy, rfl⟩

/-- Every pair of sign vectors achieves at most `signOpt A` in signed bilinear value. -/
theorem sum_le_signOpt (A : Matrix μ ν ℝ) {x : μ → ℝ} {y : ν → ℝ}
    (hx : IsSignVec x) (hy : IsSignVec y) :
    ∑ i, ∑ j, A i j * (x i * y j) ≤ signOpt A :=
  (le_abs_self _).trans (abs_sum_le_signOpt A hx hy)

/-- `signOpt A` is bounded above by `C` iff all sign bilinear values are bounded by `C`. -/
theorem signOpt_le_iff (A : Matrix μ ν ℝ) {C : ℝ} :
    signOpt A ≤ C ↔ ∀ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x → IsSignVec y →
      |∑ i, ∑ j, A i j * (x i * y j)| ≤ C := by
  constructor
  · intro h x y hx hy
    exact (abs_sum_le_signOpt A hx hy).trans h
  · intro h
    refine csSup_le (signOptSet_nonempty A) ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact h x y hx hy

/-- `signOpt A` is always nonnegative. -/
theorem signOpt_nonneg (A : Matrix μ ν ℝ) : 0 ≤ signOpt A :=
  (abs_nonneg _).trans (abs_sum_le_signOpt A isSignVec_one isSignVec_one)

/-- `signOpt A` is attained by an explicit pair of sign vectors. -/
theorem exists_isSignVec_eq_signOpt (A : Matrix μ ν ℝ) :
    ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      |∑ i, ∑ j, A i j * (x i * y j)| = signOpt A := by
  classical
  let toSign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let val : (μ → Bool) × (ν → Bool) → ℝ := fun p ↦
    |∑ i, ∑ j, A i j * (toSign (p.1 i) * toSign (p.2 j))|
  have htoSign : ∀ b, toSign b = 1 ∨ toSign b = -1 := fun b ↦ by cases b <;> simp [toSign]
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ val Finset.univ_nonempty
  refine ⟨fun i ↦ toSign (p.1 i), fun j ↦ toSign (p.2 j),
    fun _ ↦ htoSign _, fun _ ↦ htoSign _, ?_⟩
  apply le_antisymm (abs_sum_le_signOpt A (fun _ ↦ htoSign _) (fun _ ↦ htoSign _))
  rw [signOpt_le_iff]
  intro x y hx hy
  let q : (μ → Bool) × (ν → Bool) := (fun i ↦ decide (x i = 1), fun j ↦ decide (y j = 1))
  have hq : val q = |∑ i, ∑ j, A i j * (x i * y j)| := by
    dsimp only [val, q, toSign]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hxi : (if decide (x i = 1) then (1 : ℝ) else -1) = x i := by
      rcases hx i with h | h <;> norm_num [h]
    have hyj : (if decide (y j = 1) then (1 : ℝ) else -1) = y j := by
      rcases hy j with h | h <;> norm_num [h]
    rw [hxi, hyj]
  rw [← hq]
  exact hp q (Finset.mem_univ q)

/-- `signOpt` equals the un-absoluted maximum `max_{x, y ∈ {±1}} ∑ i, ∑ j, A i j * x i * y j`. -/
theorem signOpt_eq_sSup_signed (A : Matrix μ ν ℝ) :
    signOpt A = sSup {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = ∑ i, ∑ j, A i j * (x i * y j)} := by
  have hne : {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = ∑ i, ∑ j, A i j * (x i * y j)}.Nonempty :=
    ⟨_, fun _ ↦ 1, fun _ ↦ 1, isSignVec_one, isSignVec_one, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ), IsSignVec x ∧ IsSignVec y ∧
      v = ∑ i, ∑ j, A i j * (x i * y j)} := by
    refine ⟨signOpt A, ?_⟩
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact sum_le_signOpt A hx hy
  apply le_antisymm
  · rw [signOpt_le_iff]
    intro x y hx hy
    rcases le_total 0 (∑ i, ∑ j, A i j * (x i * y j)) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_csSup hbdd ⟨x, y, hx, hy, rfl⟩
    · rw [abs_of_nonpos hneg]
      refine le_csSup hbdd ⟨x, -y, hx, hy.neg, ?_⟩
      simp [mul_neg, Finset.sum_neg_distrib]
  · refine csSup_le hne ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact sum_le_signOpt A hx hy

/-- By coordinatewise sign replacement, any vectors `x, y` in the `ℓ_∞` unit cube `[-1, 1]`
achieve bilinear value at most `signOpt A`. -/
theorem abs_sum_le_signOpt_of_abs_le_one (A : Matrix μ ν ℝ) {x : μ → ℝ} {y : ν → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |∑ i, ∑ j, A i j * (x i * y j)| ≤ signOpt A := by
  classical
  let a : μ → ℝ := fun i ↦ ∑ j, A i j * y j
  let ε : μ → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
  have hε : IsSignVec ε := fun i ↦ by dsimp [ε]; split_ifs <;> simp
  have haε (i : μ) : a i * ε i = |a i| := by
    dsimp [ε]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have step1 : |∑ i, ∑ j, A i j * (x i * y j)| ≤ |∑ i, ∑ j, A i j * (ε i * y j)| := by
    have hsplit (z : μ → ℝ) : ∑ i, ∑ j, A i j * (z i * y j) = ∑ i, a i * z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit x, hsplit ε]
    calc
      |∑ i, a i * x i| ≤ ∑ i, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |a i| * |x i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i, |a i| := Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _) (hx i)
      _ = ∑ i, a i * ε i := Finset.sum_congr rfl fun i _ ↦ (haε i).symm
      _ ≤ |∑ i, a i * ε i| := le_abs_self _
  let b : ν → ℝ := fun j ↦ ∑ i, A i j * ε i
  let δ : ν → ℝ := fun j ↦ if 0 ≤ b j then 1 else -1
  have hδ : IsSignVec δ := fun j ↦ by dsimp [δ]; split_ifs <;> simp
  have hbδ (j : ν) : b j * δ j = |b j| := by
    dsimp [δ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have step2 : |∑ i, ∑ j, A i j * (ε i * y j)| ≤ |∑ i, ∑ j, A i j * (ε i * δ j)| := by
    have hsplit (z : ν → ℝ) : ∑ i, ∑ j, A i j * (ε i * z j) = ∑ j, b j * z j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit y, hsplit δ]
    calc
      |∑ j, b j * y j| ≤ ∑ j, |b j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |b j| * |y j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, |b j| := Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (abs_nonneg _) (hy j)
      _ = ∑ j, b j * δ j := Finset.sum_congr rfl fun j _ ↦ (hbδ j).symm
      _ ≤ |∑ j, b j * δ j| := le_abs_self _
  exact step1.trans (step2.trans (abs_sum_le_signOpt A hε hδ))

/-- `signOpt A ≤ C` iff `C` bounds `|∑ i, ∑ j, A i j * (x i * y j)|` for all real scalars in
`[-1, 1]`. -/
theorem signOpt_le_iff_scalar (A : Matrix μ ν ℝ) {C : ℝ} :
    signOpt A ≤ C ↔ ∀ (x : μ → ℝ) (y : ν → ℝ), (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) →
      |∑ i, ∑ j, A i j * (x i * y j)| ≤ C := by
  refine ⟨fun h x y hx hy ↦ (abs_sum_le_signOpt_of_abs_le_one A hx hy).trans h,
    fun h ↦ (signOpt_le_iff A).2 fun x y hx hy ↦
      h x y (fun i ↦ (hx.abs_eq_one i).le) (fun j ↦ (hy.abs_eq_one j).le)⟩

/-- `signOpt A` equals the supremum of `|∑ i, ∑ j, A i j * (x i * y j)|` over real scalar families
with `|x i| ≤ 1` and `|y j| ≤ 1`. -/
theorem signOpt_eq_sSup_scalar (A : Matrix μ ν ℝ) :
    signOpt A = sSup {v : ℝ | ∃ (x : μ → ℝ) (y : ν → ℝ),
      (∀ i, |x i| ≤ 1) ∧ (∀ j, |y j| ≤ 1) ∧ v = |∑ i, ∑ j, A i j * (x i * y j)|} := by
  refine le_antisymm ?_ ?_
  · refine (signOpt_le_iff A).2 fun x y hx hy ↦ le_csSup ?_
      ⟨x, y, fun i ↦ (hx.abs_eq_one i).le, fun j ↦ (hy.abs_eq_one j).le, rfl⟩
    refine ⟨signOpt A, ?_⟩
    rintro _ ⟨s, t, hs, ht, rfl⟩
    exact abs_sum_le_signOpt_of_abs_le_one A hs ht
  · refine csSup_le ⟨_, 0, 0, by simp, by simp, rfl⟩ ?_
    rintro _ ⟨s, t, hs, ht, rfl⟩
    exact abs_sum_le_signOpt_of_abs_le_one A hs ht

/-- `signOpt A` is bounded above by the sum of absolute values of all entries. -/
theorem signOpt_le_sum_sum_abs (A : Matrix μ ν ℝ) : signOpt A ≤ ∑ i, ∑ j, |A i j| :=
  (signOpt_le_iff A).2 fun _ _ hx hy ↦
    abs_sum_mul_le_sum_sum_abs A (fun i ↦ (hx.abs_eq_one i).le) (fun j ↦ (hy.abs_eq_one j).le)

/-- `signOpt 0 = 0`. -/
@[simp]
theorem signOpt_zero : signOpt (0 : Matrix μ ν ℝ) = 0 :=
  le_antisymm (by simpa using signOpt_le_sum_sum_abs (0 : Matrix μ ν ℝ)) (signOpt_nonneg 0)

/-- Each matrix entry has magnitude bounded by `signOpt A`. -/
theorem abs_entry_le_signOpt (A : Matrix μ ν ℝ) (i₀ : μ) (j₀ : ν) :
    |A i₀ j₀| ≤ signOpt A := by
  classical
  have h := abs_sum_le_signOpt_of_abs_le_one A
    (x := fun i ↦ if i = i₀ then 1 else 0)
    (y := fun j ↦ if j = j₀ then 1 else 0)
    (fun i ↦ by split_ifs <;> norm_num)
    (fun j ↦ by split_ifs <;> norm_num)
  simpa using h

/-- `signOpt A = 0` iff `A = 0`. -/
theorem signOpt_eq_zero_iff {A : Matrix μ ν ℝ} : signOpt A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    exact abs_eq_zero.mp (le_antisymm ((abs_entry_le_signOpt A i j).trans h.le) (abs_nonneg _))
  · rintro rfl
    exact signOpt_zero

private lemma signOpt_smul_le (c : ℝ) (A : Matrix μ ν ℝ) :
    signOpt (c • A) ≤ |c| * signOpt A := by
  refine (signOpt_le_iff (c • A)).2 fun x y hx hy ↦ ?_
  have hsum : ∑ i, ∑ j, (c • A) i j * (x i * y j) = c * ∑ i, ∑ j, A i j * (x i * y j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_signOpt A hx hy) (abs_nonneg c)

/-- `signOpt` is absolutely homogeneous under scalar multiplication. -/
theorem signOpt_smul (c : ℝ) (A : Matrix μ ν ℝ) : signOpt (c • A) = |c| * signOpt A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (signOpt_smul_le c A) ?_
  have h := signOpt_smul_le c⁻¹ (c • A)
  rw [inv_smul_smul₀ hc, abs_inv] at h
  exact (le_inv_mul_iff₀ (abs_pos.2 hc)).1 h

/-- Negating a matrix preserves `signOpt`. -/
@[simp]
theorem signOpt_neg (A : Matrix μ ν ℝ) : signOpt (-A) = signOpt A := by
  simpa using signOpt_smul (-1) A

/-- Transposing a matrix preserves `signOpt`. -/
@[simp]
theorem signOpt_transpose (A : Matrix μ ν ℝ) : signOpt Aᵀ = signOpt A := by
  refine le_antisymm ?_ ?_
  · refine (signOpt_le_iff Aᵀ).2 fun x y hx hy ↦ ?_
    have hsum : ∑ j, ∑ i, Aᵀ j i * (x j * y i) = ∑ i, ∑ j, A i j * (y i * x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [Matrix.transpose_apply, mul_comm]
    rw [hsum]
    exact abs_sum_le_signOpt A hy hx
  · refine (signOpt_le_iff A).2 fun x y hx hy ↦ ?_
    have hsum : ∑ i, ∑ j, A i j * (x i * y j) = ∑ j, ∑ i, Aᵀ j i * (y j * x i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.transpose_apply, mul_comm]
    rw [hsum]
    exact abs_sum_le_signOpt Aᵀ hy hx

/-- Reindexing rows and columns by equivalences via `Matrix.submatrix` preserves `signOpt`. -/
theorem signOpt_submatrix_equiv {μ' ν' : Type*} [Fintype μ'] [Fintype ν']
    (A : Matrix μ ν ℝ) (e₁ : μ' ≃ μ) (e₂ : ν' ≃ ν) :
    signOpt (A.submatrix e₁ e₂) = signOpt A := by
  refine le_antisymm ?_ ?_
  · refine (signOpt_le_iff (A.submatrix e₁ e₂)).2 fun x y hx hy ↦ ?_
    have hsum : ∑ i', ∑ j', A.submatrix e₁ e₂ i' j' * (x i' * y j') =
        ∑ i, ∑ j, A i j * (x (e₁.symm i) * y (e₂.symm j)) := by
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e₂.sum_comp]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp
    rw [hsum]
    exact abs_sum_le_signOpt A (fun i ↦ hx (e₁.symm i)) (fun j ↦ hy (e₂.symm j))
  · refine (signOpt_le_iff A).2 fun x y hx hy ↦ ?_
    have hsum : ∑ i, ∑ j, A i j * (x i * y j) =
        ∑ i', ∑ j', A.submatrix e₁ e₂ i' j' * (x (e₁ i') * y (e₂ j')) := by
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e₂.sum_comp]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp
    rw [hsum]
    exact abs_sum_le_signOpt (A.submatrix e₁ e₂) (fun i' ↦ hx (e₁ i')) (fun j' ↦ hy (e₂ j'))

/-- Reindexing rows and columns by equivalences via `Matrix.reindex` preserves `signOpt`. -/
theorem signOpt_reindex {μ' ν' : Type*} [Fintype μ'] [Fintype ν']
    (e₁ : μ ≃ μ') (e₂ : ν ≃ ν') (A : Matrix μ ν ℝ) :
    signOpt (Matrix.reindex e₁ e₂ A) = signOpt A :=
  signOpt_submatrix_equiv A e₁.symm e₂.symm

end SignOpt

/-! ### Hilbert unit-sphere optimum and spherical attainment -/

section HilbertOpt

variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- The Hilbert-space (semidefinite programming) relaxation optimum
`SDP(A) = sup_{d, ‖u_i‖ = ‖w_j‖ = 1} |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|`. -/
noncomputable def hilbertOpt (A : Matrix μ ν ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
    (w : ν → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧ v = |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|}

/-- Definitional expansion of `hilbertOpt`. -/
theorem hilbertOpt_def (A : Matrix μ ν ℝ) :
    hilbertOpt A = sSup {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧ v = |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|} := by
  rfl

private lemma hilbertOptSet_nonempty (A : Matrix μ ν ℝ) :
    {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      v = |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|}.Nonempty := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨_, 1, fun _ ↦ e, fun _ ↦ e, fun _ ↦ he, fun _ ↦ he, rfl⟩

private lemma bddAbove_hilbertOptSet (A : Matrix μ ν ℝ) :
    BddAbove {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      v = |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨d, u, w, hu, hw, rfl⟩
  calc |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|
      ≤ ∑ i, ∑ j, |A i j * ⟪u i, w j⟫_ℝ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |A i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        calc |⟪u i, w j⟫_ℝ| ≤ ‖u i‖ * ‖w j‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hu i, hw j, mul_one]

/-- Unit vectors in `EuclideanSpace ℝ (Fin d)` achieve bilinear value at most `hilbertOpt A`. -/
theorem abs_sum_inner_euclidean_le_hilbertOpt (A : Matrix μ ν ℝ) {d : ℕ}
    {u : μ → EuclideanSpace ℝ (Fin d)} {w : ν → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ hilbertOpt A :=
  le_csSup (bddAbove_hilbertOptSet A) ⟨d, u, w, hu, hw, rfl⟩

/-- `hilbertOpt A` is bounded by `C` iff every finite-dimensional unit-vector assignment is bounded
by `C`. -/
theorem hilbertOpt_le_iff (A : Matrix μ ν ℝ) {C : ℝ} :
    hilbertOpt A ≤ C ↔ ∀ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) → (∀ j, ‖w j‖ = 1) → |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ C := by
  constructor
  · intro h d u w hu hw
    exact (abs_sum_inner_euclidean_le_hilbertOpt A hu hw).trans h
  · intro h
    refine csSup_le (hilbertOptSet_nonempty A) ?_
    rintro _ ⟨d, u, w, hu, hw, rfl⟩
    exact h d u w hu hw

private lemma exists_unit_step_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (A : Matrix μ ν ℝ) (u : μ → E) (v : ν → E) (i₀ : μ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ u' : μ → E, (∀ i, i ≠ i₀ → u' i = u i) ∧ (∀ i, ‖u' i‖ ≤ 1) ∧ ‖u' i₀‖ = 1 ∧
      |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ |∑ i, ∑ j, A i j * ⟪u' i, v j⟫_ℝ| := by
  classical
  let w : E := ∑ j, A i₀ j • v j
  let c : ℝ := ∑ i ∈ Finset.univ.erase i₀, ∑ j, A i j * ⟪u i, v j⟫_ℝ
  have hsum (u₁ : μ → E) (hrest : ∀ i, i ≠ i₀ → u₁ i = u i) :
      ∑ i, ∑ j, A i j * ⟪u₁ i, v j⟫_ℝ = c + ⟪u₁ i₀, w⟫_ℝ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have htail : ∑ i ∈ Finset.univ.erase i₀, ∑ j, A i j * ⟪u₁ i, v j⟫_ℝ = c := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrest i (Finset.ne_of_mem_erase hi)]
    have hhead : ∑ j, A i₀ j * ⟪u₁ i₀, v j⟫_ℝ = ⟪u₁ i₀, w⟫_ℝ := by
      simp only [w, inner_sum, inner_smul_right]
    rw [htail, hhead, add_comm]
  obtain ⟨e₀, he₀_ne⟩ := exists_ne (0 : E)
  let e : E := if w = 0 then ‖e₀‖⁻¹ • e₀ else ‖w‖⁻¹ • w
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    split_ifs with hw
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₀_ne)]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  let x : E := if 0 ≤ c then e else -e
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]
    split_ifs <;> simp [he_norm]
  let u' : μ → E := Function.update u i₀ x
  refine ⟨u', fun i hi ↦ Function.update_of_ne hi x u, fun i ↦ ?_, ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [u', hx_norm]
    · simp [u', hi, hu i]
  · simp [u', hx_norm]
  · rw [hsum u (fun _ _ ↦ rfl), hsum u' (fun i hi ↦ Function.update_of_ne hi x u)]
    simp only [u', Function.update_self]
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      have he_eq : e = ‖w‖⁻¹ • w := by simp [e, hw]
      have hew : ⟪e, w⟫_ℝ = ‖w‖ := by
        rw [he_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_pos.ne', one_mul]
      have huw : |⟪u i₀, w⟫_ℝ| ≤ ‖w‖ :=
        (abs_real_inner_le_norm (u i₀) w).trans (mul_le_of_le_one_left hw_pos.le (hu i₀))
      dsimp [x]
      split_ifs with hc
      · rw [hew]
        calc
          |c + ⟪u i₀, w⟫_ℝ| ≤ |c| + |⟪u i₀, w⟫_ℝ| := abs_add_le _ _
          _ ≤ c + ‖w‖ := by rw [abs_of_nonneg hc]; linarith
          _ = |c + ‖w‖| := (abs_of_nonneg (by linarith [hw_pos.le])).symm
      · rw [inner_neg_left, hew]
        have hc_neg : c < 0 := lt_of_not_ge hc
        calc
          |c + ⟪u i₀, w⟫_ℝ| ≤ |c| + |⟪u i₀, w⟫_ℝ| := abs_add_le _ _
          _ ≤ -c + ‖w‖ := by rw [abs_of_neg hc_neg]; linarith
          _ = |-c + ‖w‖| := (abs_of_nonneg (by linarith [hw_pos.le])).symm
          _ = |c + -‖w‖| := by rw [← abs_neg]; congr 1; ring

private lemma exists_unit_left_on_finset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (A : Matrix μ ν ℝ) (v : ν → E) :
    ∀ S : Finset μ, ∀ u : μ → E, (∀ i, ‖u i‖ ≤ 1) →
      ∃ u' : μ → E, (∀ i, ‖u' i‖ ≤ 1) ∧ (∀ i ∈ S, ‖u' i‖ = 1) ∧
        |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ |∑ i, ∑ j, A i j * ⟪u' i, v j⟫_ℝ| := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro u hu
    exact ⟨u, hu, fun i hi ↦ absurd hi (Finset.notMem_empty i), le_rfl⟩
  | @insert i₀ S hi₀ ih =>
    intro u hu
    obtain ⟨u₁, hu₁_le, hu₁_eq, hsum₁⟩ := ih u hu
    obtain ⟨u₂, hu₂_rest, hu₂_le, hu₂_i₀, hsum₂⟩ := exists_unit_step_left A u₁ v i₀ hu₁_le
    refine ⟨u₂, hu₂_le, fun i hi ↦ ?_, hsum₁.trans hsum₂⟩
    rcases Finset.mem_insert.1 hi with rfl | hiS
    · exact hu₂_i₀
    · rw [hu₂_rest i (ne_of_mem_of_not_mem hiS hi₀)]
      exact hu₁_eq i hiS

private lemma exists_unit_vectors_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (A : Matrix μ ν ℝ) {u : μ → E} {v : ν → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (x : μ → E) (y : ν → E), (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧
      |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ| := by
  obtain ⟨x, _, hx_eq, hsum₁⟩ := exists_unit_left_on_finset A v Finset.univ u hu
  have hswap (v' : ν → E) :
      ∑ i, ∑ j, A i j * ⟪x i, v' j⟫_ℝ = ∑ j, ∑ i, Aᵀ j i * ⟪v' j, x i⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, real_inner_comm]
  obtain ⟨y, _, hy_eq, hsum₂⟩ := exists_unit_left_on_finset Aᵀ x Finset.univ v hv
  refine ⟨x, y, fun i ↦ hx_eq i (Finset.mem_univ i), fun j ↦ hy_eq j (Finset.mem_univ j), ?_⟩
  refine hsum₁.trans ?_
  rw [hswap v, hswap y]
  exact hsum₂

private lemma continuous_finset_sum_fun {X α σ : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [AddCommMonoid α] [ContinuousAdd α] (s : Finset σ) (g : σ → X → α)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
      funext x; exact Finset.sum_insert hat
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_bilinear_abs (A : Matrix μ ν ℝ) :
    Continuous (fun p : (μ → EuclideanSpace ℝ (μ ⊕ ν)) × (ν → EuclideanSpace ℝ (μ ⊕ ν)) ↦
      |∑ i, ∑ j, A i j * ⟪p.1 i, p.2 j⟫_ℝ|) := by
  refine continuous_abs.comp <| continuous_finset_sum_fun Finset.univ _ fun i _ ↦
    continuous_finset_sum_fun Finset.univ _ fun j _ ↦ continuous_const.mul ?_
  exact ((continuous_apply i).comp continuous_fst).inner ((continuous_apply j).comp continuous_snd)

private lemma exists_unit_attainment_innerProductSup (A : Matrix μ ν ℝ)
    (hcard : 0 < Fintype.card μ + Fintype.card ν) :
    ∃ (u : μ → EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν)))
      (w : ν → EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν))),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| = A.innerProductSup := by
  let d : ℕ := Fintype.card μ + Fintype.card ν
  let B₁ : Set (μ → EuclideanSpace ℝ (μ ⊕ ν)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall 0 1
  let B₂ : Set (ν → EuclideanSpace ℝ (μ ⊕ ν)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall 0 1
  have hK_comp : IsCompact (B₁ ×ˢ B₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1)
  have hK_ne : (B₁ ×ˢ B₂).Nonempty := ⟨(0, 0), ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  obtain ⟨⟨u₀, v₀⟩, hu₀v₀_mem, hmax⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_bilinear_abs A).continuousOn
  have hu₀ : ∀ i, ‖u₀ i‖ ≤ 1 := fun i ↦ by simpa [B₁] using hu₀v₀_mem.1 i trivial
  have hv₀ : ∀ j, ‖v₀ j‖ ≤ 1 := fun j ↦ by simpa [B₂] using hu₀v₀_mem.2 j trivial
  have hsup_eq : |∑ i, ∑ j, A i j * ⟪u₀ i, v₀ j⟫_ℝ| = A.innerProductSup := by
    refine le_antisymm (A.abs_sum_sum_mul_inner_le_innerProductSup hu₀ hv₀) ?_
    refine A.innerProductSup_le_iff.2 fun u v hu hv ↦ ?_
    have huv : (u, v) ∈ B₁ ×ˢ B₂ :=
      ⟨fun i _ ↦ by simpa [B₁] using hu i, fun j _ ↦ by simpa [B₂] using hv j⟩
    have h1 := hmax huv
    dsimp only at h1
    convert h1
  let e : (μ ⊕ ν) ≃ Fin d := Fintype.equivOfCardEq (by simp [d])
  let L : EuclideanSpace ℝ (μ ⊕ ν) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have _ : Nonempty (Fin d) := ⟨⟨0, hcard⟩⟩
  let u₁ : μ → EuclideanSpace ℝ (Fin d) := fun i ↦ L (u₀ i)
  let v₁ : ν → EuclideanSpace ℝ (Fin d) := fun j ↦ L (v₀ j)
  have hu₁ : ∀ i, ‖u₁ i‖ ≤ 1 := fun i ↦ by simpa [u₁, L.norm_map] using hu₀ i
  have hv₁ : ∀ j, ‖v₁ j‖ ≤ 1 := fun j ↦ by simpa [v₁, L.norm_map] using hv₀ j
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_unit_vectors_of_norm_le_one A hu₁ hv₁
  have hL_sum : |∑ i, ∑ j, A i j * ⟪u₁ i, v₁ j⟫_ℝ| = A.innerProductSup := by
    rw [← hsup_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [u₁, v₁, L.inner_map_map]
  refine ⟨x, y, hx, hy, le_antisymm ?_ (hL_sum ▸ hxy)⟩
  exact A.abs_sum_sum_mul_inner_le_innerProductSup (fun i ↦ (hx i).le) (fun j ↦ (hy j).le)

/-- **Equality of `hilbertOpt` and `Matrix.innerProductSup`**: for every finite real matrix `A`,
`hilbertOpt A = A.innerProductSup`. -/
theorem hilbertOpt_eq_innerProductSup (A : Matrix μ ν ℝ) :
    hilbertOpt A = A.innerProductSup := by
  have hle : hilbertOpt A ≤ A.innerProductSup :=
    (hilbertOpt_le_iff A).2 fun _ _ _ hu hw ↦
      A.abs_sum_sum_mul_inner_le_innerProductSup (fun i ↦ (hu i).le) (fun j ↦ (hw j).le)
  by_cases hcard : 0 < Fintype.card μ + Fintype.card ν
  · refine le_antisymm hle ?_
    obtain ⟨u, w, hu, hw, huw⟩ := exists_unit_attainment_innerProductSup A hcard
    rw [← huw]
    exact abs_sum_inner_euclidean_le_hilbertOpt A hu hw
  · have hμ : IsEmpty μ := Fintype.card_eq_zero_iff.1 (by omega)
    have hH : hilbertOpt A = 0 := by
      refine le_antisymm ((hilbertOpt_le_iff A).2 fun _ _ _ _ _ ↦ by simp) ?_
      let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he : ‖e‖ = 1 := by simp [e]
      exact (abs_nonneg _).trans (abs_sum_inner_euclidean_le_hilbertOpt A
        (u := fun _ ↦ e) (w := fun _ ↦ e) (fun _ ↦ he) (fun _ ↦ he))
    have hΓ : A.innerProductSup = 0 :=
      le_antisymm (by simpa using A.innerProductSup_le_sum_sum_abs) A.innerProductSup_nonneg
    rw [hH, hΓ]

/-- **Finite-dimensional spherical attainment**: whenever `0 < Fintype.card μ + Fintype.card ν`,
`hilbertOpt A` is attained by unit vectors in
`EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν))`. -/
theorem exists_unit_attainment_hilbertOpt (A : Matrix μ ν ℝ)
    (hcard : 0 < Fintype.card μ + Fintype.card ν) :
    ∃ (u : μ → EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν)))
      (w : ν → EuclideanSpace ℝ (Fin (Fintype.card μ + Fintype.card ν))),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| = hilbertOpt A := by
  rw [hilbertOpt_eq_innerProductSup A]
  exact exists_unit_attainment_innerProductSup A hcard

/-- Any vectors in the closed unit ball of an arbitrary real inner product space `E` achieve
bilinear value at most `hilbertOpt A`. -/
theorem abs_sum_inner_le_hilbertOpt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix μ ν ℝ) {u : μ → E} {w : ν → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ hilbertOpt A := by
  rw [hilbertOpt_eq_innerProductSup A]
  exact A.abs_sum_sum_mul_inner_le_innerProductSup hu hw

/-- The SDP relaxation never undershoots the discrete sign optimum: `signOpt A ≤ hilbertOpt A`. -/
theorem signOpt_le_hilbertOpt (A : Matrix μ ν ℝ) : signOpt A ≤ hilbertOpt A := by
  rw [signOpt_le_iff]
  intro x y hx hy
  let u : μ → EuclideanSpace ℝ (Fin 1) := fun i ↦ EuclideanSpace.single 0 (x i)
  let w : ν → EuclideanSpace ℝ (Fin 1) := fun j ↦ EuclideanSpace.single 0 (y j)
  have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by simp [u, hx.abs_eq_one i]
  have hw : ∀ j, ‖w j‖ = 1 := fun j ↦ by simp [w, hy.abs_eq_one j]
  have hsum : (∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ) = ∑ i, ∑ j, A i j * (x i * y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, w, mul_comm (y j) (x i)]
  rw [← hsum]
  exact abs_sum_inner_euclidean_le_hilbertOpt A hu hw

/-- `hilbertOpt A` is always nonnegative. -/
theorem hilbertOpt_nonneg (A : Matrix μ ν ℝ) : 0 ≤ hilbertOpt A :=
  (signOpt_nonneg A).trans (signOpt_le_hilbertOpt A)

/-- `hilbertOpt A` is bounded above by the sum of absolute values of all entries. -/
theorem hilbertOpt_le_sum_sum_abs (A : Matrix μ ν ℝ) : hilbertOpt A ≤ ∑ i, ∑ j, |A i j| := by
  rw [hilbertOpt_eq_innerProductSup A]
  exact A.innerProductSup_le_sum_sum_abs

/-- `hilbertOpt 0 = 0`. -/
@[simp]
theorem hilbertOpt_zero : hilbertOpt (0 : Matrix μ ν ℝ) = 0 := by
  rw [hilbertOpt_eq_innerProductSup, Matrix.innerProductSup_zero]

/-- `hilbertOpt` is absolutely homogeneous under scalar multiplication. -/
theorem hilbertOpt_smul (c : ℝ) (A : Matrix μ ν ℝ) :
    hilbertOpt (c • A) = |c| * hilbertOpt A := by
  rw [hilbertOpt_eq_innerProductSup, hilbertOpt_eq_innerProductSup, Matrix.innerProductSup_smul]

/-- Negating a matrix preserves `hilbertOpt`. -/
@[simp]
theorem hilbertOpt_neg (A : Matrix μ ν ℝ) : hilbertOpt (-A) = hilbertOpt A := by
  simpa using hilbertOpt_smul (-1) A

/-- `hilbertOpt A` equals the un-absoluted supremum over unit vectors. -/
theorem hilbertOpt_eq_sSup_signed (A : Matrix μ ν ℝ) :
    hilbertOpt A = sSup {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧ v = ∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ} := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hne : {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      v = ∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ}.Nonempty :=
    ⟨_, 1, fun _ ↦ e, fun _ ↦ e, fun _ ↦ he, fun _ ↦ he, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ (d : ℕ) (u : μ → EuclideanSpace ℝ (Fin d))
      (w : ν → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      v = ∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ} := by
    refine ⟨hilbertOpt A, ?_⟩
    rintro _ ⟨d, u, w, hu, hw, rfl⟩
    exact (le_abs_self _).trans (abs_sum_inner_euclidean_le_hilbertOpt A hu hw)
  apply le_antisymm
  · rw [hilbertOpt_le_iff]
    intro d u w hu hw
    rcases le_total 0 (∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_csSup hbdd ⟨d, u, w, hu, hw, rfl⟩
    · rw [abs_of_nonpos hneg]
      refine le_csSup hbdd ⟨d, u, -w, hu, fun j ↦ by simp [hw j], ?_⟩
      simp [inner_neg_right, mul_neg, Finset.sum_neg_distrib]
  · refine csSup_le hne ?_
    rintro _ ⟨d, u, w, hu, hw, rfl⟩
    exact (le_abs_self _).trans (abs_sum_inner_euclidean_le_hilbertOpt A hu hw)

/-- `hilbertOpt A ≤ c` iff `c` bounds `|∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ|` over closed unit balls
in `EuclideanSpace ℝ (μ ⊕ ν)`. -/
theorem hilbertOpt_le_iff_ball (A : Matrix μ ν ℝ) {c : ℝ} :
    hilbertOpt A ≤ c ↔
      ∀ (u : μ → EuclideanSpace ℝ (μ ⊕ ν)) (w : ν → EuclideanSpace ℝ (μ ⊕ ν)),
        (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) → |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ c := by
  rw [hilbertOpt_eq_innerProductSup A, Matrix.innerProductSup_le_iff]

/-- Transposing a matrix preserves `hilbertOpt`. -/
@[simp]
theorem hilbertOpt_transpose (A : Matrix μ ν ℝ) : hilbertOpt Aᵀ = hilbertOpt A := by
  refine le_antisymm ?_ ?_
  · rw [hilbertOpt_le_iff_ball]
    intro u w hu hw
    have hsum : ∑ j, ∑ i, Aᵀ j i * ⟪u j, w i⟫_ℝ = ∑ i, ∑ j, A i j * ⟪w i, u j⟫_ℝ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.transpose_apply, real_inner_comm]
    rw [hsum]
    exact abs_sum_inner_le_hilbertOpt A hw hu
  · rw [hilbertOpt_le_iff_ball]
    intro u w hu hw
    have hsum : ∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ = ∑ j, ∑ i, Aᵀ j i * ⟪w j, u i⟫_ℝ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_apply, real_inner_comm]
    rw [hsum]
    exact abs_sum_inner_le_hilbertOpt Aᵀ hw hu

/-- Reindexing rows and columns by equivalences via `Matrix.submatrix` preserves `hilbertOpt`. -/
theorem hilbertOpt_submatrix_equiv {μ' ν' : Type*} [Fintype μ'] [Fintype ν']
    (A : Matrix μ ν ℝ) (e₁ : μ' ≃ μ) (e₂ : ν' ≃ ν) :
    hilbertOpt (A.submatrix e₁ e₂) = hilbertOpt A := by
  refine le_antisymm ?_ ?_
  · rw [hilbertOpt_le_iff_ball]
    intro u w hu hw
    have hsum : ∑ i', ∑ j', A.submatrix e₁ e₂ i' j' * ⟪u i', w j'⟫_ℝ =
        ∑ i, ∑ j, A i j * ⟪u (e₁.symm i), w (e₂.symm j)⟫_ℝ := by
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e₂.sum_comp]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp
    rw [hsum]
    exact abs_sum_inner_le_hilbertOpt A (fun i ↦ hu (e₁.symm i)) (fun j ↦ hw (e₂.symm j))
  · rw [hilbertOpt_le_iff_ball]
    intro u w hu hw
    have hsum : ∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ =
        ∑ i', ∑ j', A.submatrix e₁ e₂ i' j' * ⟪u (e₁ i'), w (e₂ j')⟫_ℝ := by
      rw [← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← e₂.sum_comp]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp
    rw [hsum]
    exact abs_sum_inner_le_hilbertOpt (A.submatrix e₁ e₂)
      (fun i' ↦ hu (e₁ i')) (fun j' ↦ hw (e₂ j'))

/-- Reindexing rows and columns by equivalences via `Matrix.reindex` preserves `hilbertOpt`. -/
theorem hilbertOpt_reindex {μ' ν' : Type*} [Fintype μ'] [Fintype ν']
    (e₁ : μ ≃ μ') (e₂ : ν ≃ ν') (A : Matrix μ ν ℝ) :
    hilbertOpt (Matrix.reindex e₁ e₂ A) = hilbertOpt A :=
  hilbertOpt_submatrix_equiv A e₁.symm e₂.symm

end HilbertOpt

/-! ### Explicit `2 × 2` Hadamard witness -/

section HadamardWitness

/-- The `2 × 2` Hadamard matrix `!![(1 : ℝ), 1; 1, -1]` has discrete sign optimum `2`. -/
theorem signOpt_hadamardTwo : signOpt !![(1 : ℝ), 1; 1, -1] = 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  refine le_antisymm ?_ ?_
  · refine (signOpt_le_iff H).2 fun x y hx hy ↦ ?_
    have hx0 : x 0 ^ 2 = 1 := hx.sq_eq_one 0
    have hx1 : x 1 ^ 2 = 1 := hx.sq_eq_one 1
    have hy0 : y 0 ^ 2 = 1 := hy.sq_eq_one 0
    have hy1 : y 1 ^ 2 = 1 := hy.sq_eq_one 1
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, H i j * (x i * y j) =
        x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1) := by
      simp [H, Fin.sum_univ_two]
      ring
    have hsq : (x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1)) ^ 2 = 2 ^ 2 := by
      calc
        (x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1)) ^ 2
            = x 0 ^ 2 * (y 0 + y 1) ^ 2 + 2 * (x 0 * x 1) * (y 0 ^ 2 - y 1 ^ 2) +
              x 1 ^ 2 * (y 0 - y 1) ^ 2 := by ring
        _ = 1 * (y 0 + y 1) ^ 2 + 2 * (x 0 * x 1) * (1 - 1) + 1 * (y 0 - y 1) ^ 2 := by
              rw [hx0, hx1, hy0, hy1]
        _ = 2 * y 0 ^ 2 + 2 * y 1 ^ 2 := by ring
        _ = 2 ^ 2 := by rw [hy0, hy1]; norm_num
    rw [hsum]
    have habs : |x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1)| = 2 := by
      simpa using (sq_eq_sq_iff_abs_eq_abs _ 2).1 hsq
    exact habs.le
  · have hsum : |∑ i : Fin 2, ∑ j : Fin 2, H i j * ((1 : ℝ) * (1 : ℝ))| = 2 := by
      simp [H, Fin.sum_univ_two]
      norm_num
    exact hsum ▸ abs_sum_le_signOpt H isSignVec_one isSignVec_one

/-- The `2 × 2` Hadamard matrix `!![(1 : ℝ), 1; 1, -1]` has Hilbert optimum `2 * √2`. -/
theorem hilbertOpt_hadamardTwo : hilbertOpt !![(1 : ℝ), 1; 1, -1] = 2 * Real.sqrt 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine le_antisymm ?_ ?_
  · rw [hilbertOpt_le_iff_ball]
    intro u w hu hw
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, H i j * ⟪u i, w j⟫_ℝ =
        ⟪u 0, w 0 + w 1⟫_ℝ + ⟪u 1, w 0 - w 1⟫_ℝ := by
      simp only [H, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_sub_right]
      ring
    have h1 : |⟪u 0, w 0 + w 1⟫_ℝ| ≤ ‖w 0 + w 1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu 0))
    have h2 : |⟪u 1, w 0 - w 1⟫_ℝ| ≤ ‖w 0 - w 1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu 1))
    have hsq : (‖w 0 + w 1‖ + ‖w 0 - w 1‖) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have hpar := parallelogram_law_with_norm ℝ (w 0) (w 1)
      have hw0 : ‖w 0‖ ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hw 0)
      have hw1 : ‖w 1‖ ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hw 1)
      calc
        (‖w 0 + w 1‖ + ‖w 0 - w 1‖) ^ 2
            ≤ 2 * (‖w 0 + w 1‖ ^ 2 + ‖w 0 - w 1‖ ^ 2) := by
              nlinarith [sq_nonneg (‖w 0 + w 1‖ - ‖w 0 - w 1‖)]
        _ = 4 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by linarith
        _ ≤ 4 * (1 + 1) := by linarith
        _ = (2 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hs2_sq]; norm_num
    have htri : ‖w 0 + w 1‖ + ‖w 0 - w 1‖ ≤ 2 * Real.sqrt 2 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    rw [hsum]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans htri)
  · let r := (Real.sqrt 2)⁻¹
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![r, r], WithLp.toLp 2 ![r, -r]]
    have hu : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
      fin_cases i
      · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        simp [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        simp [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hw : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ by
      have hr2 : r ^ 2 = 1 / 2 := by
        dsimp [r]; rw [inv_pow, hs2_sq]; norm_num
      fin_cases j
      · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hr2]; norm_num
      · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hr2]; norm_num
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, H i j * ⟪u i, w j⟫_ℝ = 2 * Real.sqrt 2 := by
      simp only [H, u, w, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        WithLp.ofLp_toLp]
      have h4r : 4 * r = 2 * Real.sqrt 2 := by
        dsimp [r]
        field_simp [hs2_pos.ne']
        linarith
      linarith
    have hval := abs_sum_inner_le_hilbertOpt H hu hw
    rw [hsum, abs_of_pos (by positivity)] at hval
    exact hval

example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < signOpt A ∧ signOpt A < hilbertOpt A := by
  refine ⟨!![(1 : ℝ), 1; 1, -1], ?_, ?_⟩
  · rw [signOpt_hadamardTwo]
    norm_num
  · rw [signOpt_hadamardTwo, hilbertOpt_hadamardTwo]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    linarith

end HadamardWitness

end PaperLib.Grothendieck
