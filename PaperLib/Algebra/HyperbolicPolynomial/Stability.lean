module

public import PaperLib.Algebra.Polynomial.RouthHurwitz
public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Multivariate Right-Half-Plane Stability and Directional Slice Bounds

This module develops multivariate right-half-plane stability (`MvPolynomial.IsHStable`,
`MvPolynomial.IsStronglyHStable`) for homogeneous polynomials, bridges to
`MvPolynomial.IsHalfPlaneStable` and `MvPolynomial.IsRealStable`, linear matrix coordinate
substitutions (`MvPolynomial.compLinearMatrix`), directional root characterizations
(`MvPolynomial.dirDiffPoly`), modulus domination on the closed right half-polydomain, and real-line
slice root reality.

## Main declarations

- `MvPolynomial.IsHStable`, `MvPolynomial.IsStronglyHStable`,
  `MvPolynomial.IsHomogeneous.isHStable_iff_isHalfPlaneStable`,
  `MvPolynomial.IsHomogeneous.isHStable_map_real_iff_isRealStable`: multivariate right-half-plane
  stability and bridges to upper-half-plane and real stability.
- `MvPolynomial.compLinearMatrix`, `MvPolynomial.IsHStable.compLinearMatrix_of_nonneg`,
  `MvPolynomial.IsHStable.isStronglyHStable_compLinearMatrix_of_pos`: matrix substitution closure.
- `MvPolynomial.dirDiffPoly`, `MvPolynomial.IsHomogeneous.isHStable_iff_pos_roots_dirDiffPoly`,
  `MvPolynomial.IsHomogeneous.norm_eval_ge_norm_eval_re_of_isHStable`,
  `MvPolynomial.IsHomogeneous.im_eq_zero_of_eval_line_eq_zero_of_isHStable`: directional roots,
  modulus bound, and real-line slices.
-/

public section

noncomputable section

open Filter Finset Topology

namespace MvPolynomial

/-- Homogeneous evaluation scaling: `eval (c • x) p = c ^ n * eval x p` for degree-`n` homogeneous
`p`. -/
theorem eval_smul_of_isHomogeneous {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : R) (x : ι → R) :
    eval (c • x) p = c ^ n * eval x p := by
  classical
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs_deg : ∑ i ∈ s.support, s i = n := (hp.degree_eq_sum_deg_support hs).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hs_deg]
  ring

private lemma multiset_norm_prod_c (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-! ### Multivariate right-half-plane stability (`IsHStable` and `IsStronglyHStable`) -/

/-- A complex multivariate polynomial `p` is *H-stable* (right-half-plane stable) if `eval z p ≠ 0`
whenever `(z i).re > 0` for every coordinate `i : ι`. -/
def IsHStable {ι : Type*} (p : MvPolynomial ι ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).re) → eval z p ≠ 0

/-- Unfolding identity for `MvPolynomial.IsHStable`. -/
theorem isHStable_def {ι : Type*} (p : MvPolynomial ι ℂ) :
    p.IsHStable = (∀ z : ι → ℂ, (∀ i, 0 < (z i).re) → eval z p ≠ 0) := by rfl

/-- Equivalence unfolding `MvPolynomial.IsHStable` on the open right half-plane `{Re z_i > 0}`. -/
@[simp]
theorem isHStable_iff {ι : Type*} {p : MvPolynomial ι ℂ} :
    p.IsHStable ↔ ∀ z : ι → ℂ, (∀ i, 0 < (z i).re) → eval z p ≠ 0 := by rfl

/-- Every H-stable multivariate polynomial is nonzero. -/
theorem IsHStable.ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p.IsHStable) : p ≠ 0 := by
  intro h0
  exact hp (fun _ ↦ 1) (fun _ ↦ by simp) (by simp [h0])

/-- An H-stable polynomial is nonvanishing whenever every coordinate has positive real part. -/
theorem IsHStable.eval_ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p.IsHStable)
    {z : ι → ℂ} (hz : ∀ i, 0 < (z i).re) : eval z p ≠ 0 := hp z hz

/-- The product of two H-stable multivariate polynomials is H-stable. -/
theorem IsHStable.mul {ι : Type*} {p q : MvPolynomial ι ℂ} (hp : p.IsHStable) (hq : q.IsHStable) :
    (p * q).IsHStable := fun z hz ↦ by
  rw [map_mul]
  exact mul_ne_zero (hp z hz) (hq z hz)

/-- A product `p * q` is H-stable if and only if both `p` and `q` are H-stable. -/
theorem isHStable_mul_iff {ι : Type*} {p q : MvPolynomial ι ℂ} :
    (p * q).IsHStable ↔ p.IsHStable ∧ q.IsHStable := by
  refine ⟨fun hpq ↦ ⟨fun z hz h0 ↦ hpq z hz (by simp [map_mul, h0]),
    fun z hz h0 ↦ hpq z hz (by simp [map_mul, h0])⟩, fun h ↦ h.1.mul h.2⟩

/-- Any natural power `p ^ n` of an H-stable polynomial `p` is H-stable. -/
theorem IsHStable.pow {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p.IsHStable) (n : ℕ) :
    (p ^ n).IsHStable := fun z hz ↦ by
  rw [map_pow]
  exact pow_ne_zero n (hp z hz)

/-- H-stability is preserved under arbitrary variable-renaming homomorphisms
`MvPolynomial.rename φ`. -/
theorem IsHStable.rename {ι κ : Type*} {p : MvPolynomial ι ℂ} (hp : p.IsHStable) (φ : ι → κ) :
    (MvPolynomial.rename φ p).IsHStable := fun z hz ↦ by
  rw [eval_rename]
  exact hp (z ∘ φ) fun i ↦ hz (φ i)

/-- Relabeling variables along a bijection `e : ι ≃ κ` preserves H-stability in both directions. -/
theorem isHStable_rename_equiv_iff {ι κ : Type*} (e : ι ≃ κ) (p : MvPolynomial ι ℂ) :
    (MvPolynomial.rename e p).IsHStable ↔ p.IsHStable := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ h.rename e⟩
  have := h (z ∘ e.symm) (fun k ↦ hz (e.symm k))
  rwa [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this

/-- A complex multivariate polynomial `p` is *strongly H-stable* (`H-SStable` in Gurvits) if
`p ≠ 0` and `eval z p ≠ 0` whenever `(z i).re ≥ 0` for all `i` and `(z i₀).re > 0` for some `i₀`. -/
def IsStronglyHStable {ι : Type*} (p : MvPolynomial ι ℂ) : Prop :=
  p ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) → (∃ i, 0 < (z i).re) → eval z p ≠ 0

/-- Unfolding identity for `MvPolynomial.IsStronglyHStable`. -/
theorem isStronglyHStable_def {ι : Type*} (p : MvPolynomial ι ℂ) :
    p.IsStronglyHStable =
      (p ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) → (∃ i, 0 < (z i).re) → eval z p ≠ 0) := by rfl

/-- Equivalence unfolding `MvPolynomial.IsStronglyHStable`. -/
@[simp]
theorem isStronglyHStable_iff {ι : Type*} {p : MvPolynomial ι ℂ} :
    p.IsStronglyHStable ↔
      p ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) → (∃ i, 0 < (z i).re) → eval z p ≠ 0 := by rfl

/-- Every strongly H-stable polynomial is nonzero. -/
theorem IsStronglyHStable.ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p.IsStronglyHStable) :
    p ≠ 0 := hp.1

/-- On a nonempty index type, every strongly H-stable polynomial is H-stable. -/
theorem IsStronglyHStable.isHStable {ι : Type*} [Nonempty ι] {p : MvPolynomial ι ℂ}
    (hp : p.IsStronglyHStable) : p.IsHStable := fun z hz ↦
  hp.2 z (fun i ↦ (hz i).le) ⟨Classical.arbitrary ι, hz _⟩

/-- Strong H-stability is preserved under relabeling variables along a bijection `e : ι ≃ κ`. -/
theorem IsStronglyHStable.rename_equiv {ι κ : Type*} (e : ι ≃ κ) {p : MvPolynomial ι ℂ}
    (hp : p.IsStronglyHStable) : (MvPolynomial.rename e p).IsStronglyHStable := by
  refine ⟨fun h0 ↦ hp.1 ((renameEquiv ℂ e).injective (by simpa using h0)), ?_⟩
  intro z hz ⟨k₀, hk₀⟩
  rw [eval_rename]
  exact hp.2 (z ∘ e) (fun i ↦ hz (e i)) ⟨e.symm k₀, by simpa using hk₀⟩

/-- On homogeneous polynomials, right-half-plane stability (`IsHStable`) coincides with
upper-half-plane stability (`IsHalfPlaneStable`) via `z ↦ -i z`. -/
theorem IsHomogeneous.isHStable_iff_isHalfPlaneStable {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) : p.IsHStable ↔ p.IsHalfPlaneStable := by
  rw [isHStable_iff, isHalfPlaneStable_iff_forall]
  constructor
  · intro h w hw
    have hscale : eval (fun i ↦ -Complex.I * w i) p = (-Complex.I) ^ n * eval w p :=
      eval_smul_of_isHomogeneous hp_hom (-Complex.I) w
    have hre : ∀ i, 0 < (-Complex.I * w i).re := fun i ↦ by simpa using hw i
    have hne := h (fun i ↦ -Complex.I * w i) hre
    rw [hscale] at hne
    exact right_ne_zero_of_mul hne
  · intro h z hz
    have hscale : eval (fun i ↦ Complex.I * z i) p = Complex.I ^ n * eval z p :=
      eval_smul_of_isHomogeneous hp_hom Complex.I z
    have him : ∀ i, 0 < (Complex.I * z i).im := fun i ↦ by simpa using hz i
    have hne := h (fun i ↦ Complex.I * z i) him
    rw [hscale] at hne
    exact right_ne_zero_of_mul hne

/-- For a nonzero real homogeneous polynomial `p`, `(p.map (algebraMap ℝ ℂ)).IsHStable` is
equivalent to `p.IsRealStable`. -/
theorem IsHomogeneous.isHStable_map_real_iff_isRealStable {ι : Type*} {p : MvPolynomial ι ℝ}
    {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp0 : p ≠ 0) :
    (p.map (algebraMap ℝ ℂ)).IsHStable ↔ p.IsRealStable := by
  have hmap_hom : (p.map (algebraMap ℝ ℂ)).IsHomogeneous n := hp_hom.map (algebraMap ℝ ℂ)
  rw [hmap_hom.isHStable_iff_isHalfPlaneStable, isHalfPlaneStable_iff_forall, isRealStable_iff]
  constructor
  · intro h
    right
    intro z hz
    have hev : MvPolynomial.aeval z p = eval z (p.map (algebraMap ℝ ℂ)) := by
      rw [eval_map, MvPolynomial.aeval_def]
    rw [hev]
    exact h z hz
  · rintro (rfl | h)
    · exact absurd rfl hp0
    · intro z hz
      have hev : eval z (p.map (algebraMap ℝ ℂ)) = MvPolynomial.aeval z p := by
        rw [eval_map, MvPolynomial.aeval_def]
      rw [hev]
      exact h z hz

/-! ### Linear matrix substitution (`compLinearMatrix`) -/

/-- Substitution `p_A(z) = p(A z)` of a real matrix `A : Matrix ι κ ℝ` into
`p : MvPolynomial ι ℂ`. -/
def compLinearMatrix {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (p : MvPolynomial ι ℂ) :
    MvPolynomial κ ℂ :=
  aeval (fun i ↦ ∑ j : κ, C (A i j : ℂ) * X j) p

/-- Unfolding identity for `MvPolynomial.compLinearMatrix`. -/
theorem compLinearMatrix_def {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (p : MvPolynomial ι ℂ) :
    compLinearMatrix A p = aeval (fun i ↦ ∑ j : κ, C (A i j : ℂ) * X j) p := by rfl

/-- Evaluates `compLinearMatrix A p` at `z` as `p(A z)`. -/
@[simp]
theorem eval_compLinearMatrix {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (p : MvPolynomial ι ℂ) (z : κ → ℂ) :
    eval z (compLinearMatrix A p) = eval (fun i ↦ ∑ j : κ, (A i j : ℂ) * z j) p := by
  rw [compLinearMatrix_def]
  change (eval z) (aeval (fun i ↦ ∑ j : κ, C (A i j : ℂ) * X j) p) = _
  have hcomp : (eval z).comp (aeval (fun i ↦ ∑ j : κ, C (A i j : ℂ) * X j)).toRingHom =
      eval (fun i ↦ ∑ j : κ, (A i j : ℂ) * z j) := by
    ext j <;> simp [map_sum]
  exact RingHom.congr_fun hcomp p

/-- Linear variable substitution `compLinearMatrix A` preserves homogeneous degree `n`. -/
theorem IsHomogeneous.compLinearMatrix {ι κ : Type*} [Fintype κ] {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (A : Matrix ι κ ℝ) :
    (MvPolynomial.compLinearMatrix A p).IsHomogeneous n := by
  rw [compLinearMatrix_def]
  simpa [one_mul] using hp.aeval (fun i ↦ ∑ j : κ, C (A i j : ℂ) * X j)
    (fun i ↦ IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X _ _)

/-- Nonnegative linear substitution without zero rows preserves `IsHStable`. -/
theorem IsHStable.compLinearMatrix_of_nonneg {ι κ : Type*} [Fintype κ] {p : MvPolynomial ι ℂ}
    (hp : p.IsHStable) {A : Matrix ι κ ℝ} (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, ∃ j, 0 < A i j) :
    (MvPolynomial.compLinearMatrix A p).IsHStable := by
  intro z hz
  rw [eval_compLinearMatrix]
  refine hp _ fun i ↦ ?_
  obtain ⟨j₀, hj₀⟩ := hA_row i
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact lt_of_lt_of_le (mul_pos hj₀ (hz j₀))
    (single_le_sum (fun j _ ↦ mul_nonneg (hA_nn i j) (hz j).le) (mem_univ j₀))

/-- Strictly positive linear substitution upgrades `IsHStable` to `IsStronglyHStable`. -/
theorem IsHStable.isStronglyHStable_compLinearMatrix_of_pos {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {p : MvPolynomial ι ℂ} (hp : p.IsHStable) {A : Matrix ι κ ℝ} (hA_pos : ∀ i j, 0 < A i j) :
    (MvPolynomial.compLinearMatrix A p).IsStronglyHStable := by
  have hev_ne : ∀ z : κ → ℂ, (∀ j, 0 ≤ (z j).re) → (∃ j, 0 < (z j).re) →
      eval z (compLinearMatrix A p) ≠ 0 := by
    intro z hz_nn ⟨j₀, hj₀⟩
    rw [eval_compLinearMatrix]
    refine hp _ fun i ↦ ?_
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact lt_of_lt_of_le (mul_pos (hA_pos i j₀) hj₀)
      (single_le_sum (fun j _ ↦ mul_nonneg (hA_pos i j).le (hz_nn j)) (mem_univ j₀))
  refine ⟨fun h0 ↦ ?_, hev_ne⟩
  exact hev_ne (fun _ ↦ 1) (fun _ ↦ by simp) ⟨Classical.arbitrary κ, by simp⟩ (by simp [h0])

/-! ### Directional slice polynomial, modulus bound, and structural H-stability properties -/

/-- The univariate polynomial `t ↦ p(t x - y)` over `ℂ` for `x, y : ι → ℝ`. -/
def dirDiffPoly {ι : Type*} (p : MvPolynomial ι ℂ) (x y : ι → ℝ) : Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (x i : ℂ) * Polynomial.X - Polynomial.C (y i : ℂ)) p

/-- Unfolding identity for `MvPolynomial.dirDiffPoly`. -/
theorem dirDiffPoly_def {ι : Type*} (p : MvPolynomial ι ℂ) (x y : ι → ℝ) :
    dirDiffPoly p x y =
      aeval (fun i ↦ Polynomial.C (x i : ℂ) * Polynomial.X - Polynomial.C (y i : ℂ)) p := by rfl

/-- Evaluates `dirDiffPoly p x y` at `t : ℂ` as `p(t • x - y)`. -/
@[simp]
theorem eval_dirDiffPoly {ι : Type*} (p : MvPolynomial ι ℂ) (x y : ι → ℝ) (t : ℂ) :
    (dirDiffPoly p x y).eval t = eval (fun i ↦ (x i : ℂ) * t - (y i : ℂ)) p := by
  rw [dirDiffPoly_def]
  change Polynomial.evalRingHom t _ = _
  have hcomp : (Polynomial.evalRingHom t).comp
      (aeval (fun i ↦ Polynomial.C (x i : ℂ) * Polynomial.X - Polynomial.C (y i : ℂ))).toRingHom =
      eval (fun i ↦ (x i : ℂ) * t - (y i : ℂ)) := by
    ext i <;> simp
  exact RingHom.congr_fun hcomp p

private lemma poly_prod_natDegree_and_coeff {α R : Type*} [CommRing R] (S : Finset α)
    (P : α → Polynomial R) (d : α → ℕ) (hd : ∀ i ∈ S, (P i).natDegree ≤ d i) :
    (∏ i ∈ S, P i).natDegree ≤ ∑ i ∈ S, d i ∧
      (∏ i ∈ S, P i).coeff (∑ i ∈ S, d i) = ∏ i ∈ S, (P i).coeff (d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    obtain ⟨hdegT, hcoeffT⟩ := ih (fun i hi ↦ hd i (mem_insert_of_mem hi))
    have hdega : (P a).natDegree ≤ d a := hd a (mem_insert_self a T)
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdega hdegT), ?_⟩
    rw [Polynomial.coeff_mul]
    have hmem : (d a, ∑ i ∈ T, d i) ∈ antidiagonal (d a + ∑ i ∈ T, d i) :=
      mem_antidiagonal.mpr rfl
    rw [sum_eq_single (d a, ∑ i ∈ T, d i), hcoeffT]
    · intro uv huv hne
      rw [mem_antidiagonal] at huv
      by_cases hu : uv.1 ≤ d a
      · have hv : ∑ i ∈ T, d i < uv.2 := by
          rcases eq_or_lt_of_le hu with heq | hlt
          · exfalso; exact hne (Prod.ext heq (by omega))
          · omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegT hv), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdega (not_le.mp hu)),
          zero_mul]
    · intro h; exact absurd hmem h

private lemma linear_pow_natDegree_and_coeff {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ k).natDegree ≤ k ∧
      ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ k).coeff k = a ^ k := by
  have h1 : (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le
  have hc1 : (Polynomial.C a * Polynomial.X - Polynomial.C b).coeff 1 = a := by simp
  have h := poly_prod_natDegree_and_coeff (range k)
    (fun _ ↦ Polynomial.C a * Polynomial.X - Polynomial.C b) (fun _ ↦ 1) (fun _ _ ↦ h1)
  simpa [hc1] using h

/-- For a degree-`n` homogeneous polynomial `p`, `dirDiffPoly p x y` has degree at most `n`. -/
theorem IsHomogeneous.natDegree_dirDiffPoly_le {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) (x y : ι → ℝ) :
    (dirDiffPoly p x y).natDegree ≤ n := by
  classical
  rw [dirDiffPoly_def]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun s hs ↦ ?_⟩
  have hdeg_s : ∑ i ∈ s.support, s i = n := (hp_hom.degree_eq_sum_deg_support hs).symm
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  have hprod := (poly_prod_natDegree_and_coeff s.support
    (fun i ↦ (Polynomial.C (x i : ℂ) * Polynomial.X - Polynomial.C (y i : ℂ)) ^ s i)
    (fun i ↦ s i) (fun i _ ↦ (linear_pow_natDegree_and_coeff (x i : ℂ) (y i : ℂ) (s i)).1)).1
  simpa [Finsupp.sum, hdeg_s] using hprod

/-- For a degree-`n` homogeneous polynomial `p`, the degree-`n` coefficient of `dirDiffPoly p x y`
equals `p(x)`. -/
theorem IsHomogeneous.coeff_dirDiffPoly_top {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp_hom : p.IsHomogeneous n) (x y : ι → ℝ) :
    (dirDiffPoly p x y).coeff n = eval (fun i ↦ (x i : ℂ)) p := by
  classical
  rw [dirDiffPoly_def]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, eval_eq]
  refine sum_congr rfl fun s hs ↦ ?_
  have hdeg_s : ∑ i ∈ s.support, s i = n := (hp_hom.degree_eq_sum_deg_support hs).symm
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  congr 1
  rw [Finsupp.prod, ← hdeg_s]
  rw [(poly_prod_natDegree_and_coeff s.support
    (fun i ↦ (Polynomial.C (x i : ℂ) * Polynomial.X - Polynomial.C (y i : ℂ)) ^ s i)
    (fun i ↦ s i) (fun i _ ↦ (linear_pow_natDegree_and_coeff (x i : ℂ) (y i : ℂ) (s i)).1)).2]
  exact prod_congr rfl fun i _ ↦ (linear_pow_natDegree_and_coeff (x i : ℂ) (y i : ℂ) (s i)).2

private lemma exists_pos_shift_above {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (u : ι → ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ i, 0 < u i + c * x i := by
  cases nonempty_fintype ι
  by_cases hemp : IsEmpty ι
  · exact ⟨1, one_pos, fun i ↦ hemp.elim i⟩
  · rw [not_isEmpty_iff] at hemp
    let B : ℝ := univ.sup' univ_nonempty fun i ↦ |u i| / x i
    refine ⟨B + 1, ?_, fun i ↦ ?_⟩
    · have h0 : 0 ≤ |u (Classical.arbitrary ι)| / x (Classical.arbitrary ι) :=
        div_nonneg (abs_nonneg _) (hx _).le
      exact lt_of_le_of_lt (h0.trans (le_sup' (fun j ↦ |u j| / x j) (mem_univ _))) (by linarith)
    · have hmul : |u i| ≤ B * x i :=
        (div_le_iff₀ (hx i)).mp (le_sup' (fun j ↦ |u j| / x j) (mem_univ i))
      nlinarith [hx i, neg_abs_le (u i)]

/-- **Positive-orthant root characterization of homogeneous H-stability**: a degree-`n`
homogeneous polynomial `p` is H-stable if and only if `p(x) ≠ 0` on `ℝ_{>0}^ι` and for all
`x, y ∈ ℝ_{>0}^ι` every complex root of `t ↦ p(t x - y)` is real and strictly positive. -/
theorem IsHomogeneous.isHStable_iff_pos_roots_dirDiffPoly {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) :
    p.IsHStable ↔
      (∀ x : ι → ℝ, (∀ i, 0 < x i) → eval (fun i ↦ (x i : ℂ)) p ≠ 0) ∧
        ∀ x y : ι → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
          ∀ z ∈ (dirDiffPoly p x y).roots, z.im = 0 ∧ 0 < z.re := by
  constructor
  · intro hp
    refine ⟨fun x hx ↦ hp (fun i ↦ (x i : ℂ)) (fun i ↦ by simpa using hx i), ?_⟩
    intro x y hx hy z hz
    have hroot : eval (fun i ↦ (x i : ℂ) * z - (y i : ℂ)) p = 0 := by
      rw [← eval_dirDiffPoly]
      exact Polynomial.isRoot_of_mem_roots hz
    have him : z.im = 0 := by
      by_contra hne
      set c : ℂ := Complex.I * (z.im : ℂ)
      have hc0 : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
      have hsc := eval_smul_of_isHomogeneous hp_hom c⁻¹ (fun i ↦ (x i : ℂ) * z - (y i : ℂ))
      rw [hroot, mul_zero] at hsc
      refine hp (fun i ↦ c⁻¹ * ((x i : ℂ) * z - (y i : ℂ))) (fun i ↦ ?_) hsc
      have hc_inv : c⁻¹ = -Complex.I * ((z.im : ℝ)⁻¹ : ℂ) := by
        dsimp [c]
        rw [mul_inv_rev, Complex.inv_I, mul_comm, ← Complex.ofReal_inv]
      rw [hc_inv]
      have hre_calc :
          (-Complex.I * ((z.im : ℝ)⁻¹ : ℂ) * ((x i : ℂ) * z - (y i : ℂ))).re = x i := by
        have hmul_eq : -Complex.I * ((z.im : ℝ)⁻¹ : ℂ) * ((x i : ℂ) * z - (y i : ℂ)) =
            ((z.im⁻¹ * (x i * z.im) : ℝ) : ℂ) +
              Complex.I * ((-z.im⁻¹ * (x i * z.re - y i) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hmul_eq]; simp; field_simp [hne]
      rw [hre_calc]; exact hx i
    refine ⟨him, ?_⟩
    by_contra hle
    have hre_le : z.re ≤ 0 := not_lt.mp hle
    have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzeq] at hroot
    have hneg : (fun i ↦ (x i : ℂ) * (z.re : ℂ) - (y i : ℂ)) =
        (-1 : ℂ) • (fun i ↦ ((y i - x i * z.re : ℝ) : ℂ)) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [hneg, eval_smul_of_isHomogeneous hp_hom] at hroot
    refine hp (fun i ↦ ((y i - x i * z.re : ℝ) : ℂ))
      (fun i ↦ by change 0 < y i - x i * z.re; nlinarith [hx i, hy i]) ?_
    exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero n (by norm_num))
  · rintro ⟨hne_pos, hroots_pos⟩ z hz
    set x : ι → ℝ := fun i ↦ (z i).re
    set u : ι → ℝ := fun i ↦ -(z i).im
    obtain ⟨c, _, hux_pos⟩ := exists_pos_shift_above hz u
    intro heval0
    have hshift : eval (fun i ↦ (x i : ℂ) * ((c : ℂ) - Complex.I) -
        ((u i + c * x i : ℝ) : ℂ)) p = 0 := by
      have heq_vec : (fun i ↦ (x i : ℂ) * ((c : ℂ) - Complex.I) -
          ((u i + c * x i : ℝ) : ℂ)) = (-Complex.I) • z := by
        ext i; dsimp [x, u]; exact Complex.ext (by simp; ring) (by simp)
      rw [heq_vec, eval_smul_of_isHomogeneous hp_hom, heval0, mul_zero]
    have hpoly_ne : dirDiffPoly p x (fun i ↦ u i + c * x i) ≠ 0 := by
      intro h0
      have := hp_hom.coeff_dirDiffPoly_top x (fun i ↦ u i + c * x i)
      rw [h0, Polynomial.coeff_zero] at this
      exact hne_pos x hz this.symm
    have hmem : (c : ℂ) - Complex.I ∈ (dirDiffPoly p x (fun i ↦ u i + c * x i)).roots := by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def, eval_dirDiffPoly]
      exact hshift
    have him := (hroots_pos x (fun i ↦ u i + c * x i) hz hux_pos _ hmem).1
    simp at him

/-- **Modulus domination on the closed right half-polydomain**: if `p` is homogeneous of degree `n`
and H-stable, then `‖p(Re z)‖ ≤ ‖p(z)‖` whenever `(z i).re ≥ 0` for all `i : ι`. -/
theorem IsHomogeneous.norm_eval_ge_norm_eval_re_of_isHStable {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp : p.IsHStable)
    {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re) :
    ‖eval (fun i ↦ ((z i).re : ℂ)) p‖ ≤ ‖eval z p‖ := by
  have hstrict : ∀ w : ι → ℂ, (∀ i, 0 < (w i).re) →
      ‖eval (fun i ↦ ((w i).re : ℂ)) p‖ ≤ ‖eval w p‖ := by
    intro w hw
    set x : ι → ℝ := fun i ↦ (w i).re
    set y : ι → ℝ := fun i ↦ -(w i).im
    obtain ⟨hne_pos, hroots_pos⟩ := (hp_hom.isHStable_iff_pos_roots_dirDiffPoly).mp hp
    have hx_ne : eval (fun i ↦ (x i : ℂ)) p ≠ 0 := hne_pos x hw
    set P : Polynomial ℂ := dirDiffPoly p x y
    have hP_deg : P.natDegree = n :=
      le_antisymm (hp_hom.natDegree_dirDiffPoly_le x y)
        (Polynomial.le_natDegree_of_ne_zero ((hp_hom.coeff_dirDiffPoly_top x y).symm ▸ hx_ne))
    have hP_lc : P.leadingCoeff = eval (fun i ↦ (x i : ℂ)) p := by
      rw [Polynomial.leadingCoeff, hP_deg, hp_hom.coeff_dirDiffPoly_top]
    have hreal_roots : ∀ r ∈ P.roots, r.im = 0 := by
      obtain ⟨c, _, hyc_pos⟩ := exists_pos_shift_above hw y
      intro r hr
      have hr0 : P.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      have hshift0 : (dirDiffPoly p x (fun i ↦ y i + c * x i)).eval (r + c) = 0 := by
        rw [eval_dirDiffPoly]; rw [eval_dirDiffPoly] at hr0
        rw [← hr0]; congr 2; funext i; push_cast; ring
      have hQ_ne : dirDiffPoly p x (fun i ↦ y i + c * x i) ≠ 0 := by
        intro h0
        have := hp_hom.coeff_dirDiffPoly_top x (fun i ↦ y i + c * x i)
        rw [h0, Polynomial.coeff_zero] at this
        exact hx_ne this.symm
      have hmem := (Polynomial.mem_roots hQ_ne).mpr hshift0
      simpa using (hroots_pos x (fun i ↦ y i + c * x i) hw hyc_pos _ hmem).1
    have hev_negI : P.eval (-Complex.I) = (-Complex.I) ^ n * eval w p := by
      rw [eval_dirDiffPoly]
      have hw_eq : (fun i ↦ (x i : ℂ) * (-Complex.I) - (y i : ℂ)) = (-Complex.I) • w := by
        ext i; dsimp [x, y]; apply Complex.ext <;> simp
      rw [hw_eq, eval_smul_of_isHomogeneous hp_hom]
    have hnorm_P : ‖P.eval (-Complex.I)‖ = ‖eval w p‖ := by
      rw [hev_negI, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    rw [← hnorm_P, (IsAlgClosed.splits P).eq_prod_roots, Polynomial.eval_mul, Polynomial.eval_C,
      hP_lc, norm_mul, Polynomial.eval_multiset_prod, Multiset.map_map, multiset_norm_prod_c,
      Multiset.map_map]
    refine le_mul_of_one_le_right (norm_nonneg _) (Multiset.one_le_prod fun v hv ↦ ?_)
    rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩
    have h1 : |(-Complex.I - r).im| ≤ ‖-Complex.I - r‖ := Complex.abs_im_le_norm (-Complex.I - r)
    have h2 : (-Complex.I - r).im = -1 := by simp [hreal_roots r hr]
    rw [h2, abs_neg, abs_one] at h1
    simpa [Function.comp_def] using h1
  have hcont_L : Continuous fun t : ℝ ↦ ‖eval (fun i ↦ (((z i).re + t : ℝ) : ℂ)) p‖ := by
    refine continuous_norm.comp ?_; simp_rw [eval_eq]
    refine continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).pow _)
  have hcont_R : Continuous fun t : ℝ ↦ ‖eval (fun i ↦ z i + (t : ℂ)) p‖ := by
    refine continuous_norm.comp ?_; simp_rw [eval_eq]
    refine continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦
        (continuous_const.add Complex.continuous_ofReal).pow _)
  have hseq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle_seq : ∀ m : ℕ,
      ‖eval (fun i ↦ (((z i).re + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) p‖ ≤
        ‖eval (fun i ↦ z i + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) p‖ := fun m ↦ by
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hre_eq : (fun i ↦ (((z i).re + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) =
        fun i ↦ ((z i + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)).re : ℂ) := by
      ext i; simp only [Complex.add_re, Complex.ofReal_re]
    rw [hre_eq]
    exact hstrict (fun i ↦ z i + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))
      (fun i ↦ by simp only [Complex.add_re, Complex.ofReal_re]; linarith [hz i, hm_pos])
  simpa using le_of_tendsto_of_tendsto (hcont_L.continuousAt.tendsto.comp hseq)
    (hcont_R.continuousAt.tendsto.comp hseq) (Eventually.of_forall hle_seq)

/-- If `p` is homogeneous of degree `n` and H-stable, and `x, y : ι → ℝ` satisfy `0 < x i + y i`
for all `i`, then every complex root `t` of `p(t x + y) = 0` is real. -/
theorem IsHomogeneous.im_eq_zero_of_eval_line_eq_zero_of_isHStable {ι : Type*} [Finite ι]
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp_hom : p.IsHomogeneous n) (hp : p.IsHStable)
    {x y : ι → ℝ} (hxy : ∀ i, 0 < x i + y i) {t : ℂ}
    (ht : eval (fun i ↦ t * (x i : ℂ) + (y i : ℂ)) p = 0) :
    t.im = 0 := by
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hp (fun i ↦ ((x i + y i : ℝ) : ℂ)) (fun i ↦ by simpa using hxy i)
      (by simpa [Complex.ofReal_add] using ht)
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hsc := eval_smul_of_isHomogeneous hp_hom (1 - t)⁻¹ (fun i ↦ t * (x i : ℂ) + (y i : ℂ))
  rw [ht, mul_zero] at hsc
  by_contra him
  have hinv_im : ((1 - t)⁻¹).im ≠ 0 := by
    intro him0
    set a : ℝ := ((1 - t)⁻¹).re
    have ht_eq : 1 - t = ((a⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      conv_lhs => rw [← inv_inv (1 - t)]
      congr 1
      exact Complex.ext rfl (by simp [him0])
    have ht_im : (1 - t).im = 0 := by rw [ht_eq]; rfl
    exact him (by simpa using ht_im)
  set w : ℂ := (1 - t)⁻¹
  have heq : (w • fun i ↦ t * (x i : ℂ) + (y i : ℂ)) =
      fun i ↦ ((x i + y i : ℝ) : ℂ) * w - (x i : ℂ) := by
    ext i; dsimp [w]
    have hw1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1t
    calc (1 - t)⁻¹ * (t * (x i : ℂ) + (y i : ℂ))
        = ((x i : ℂ) + (y i : ℂ)) * (1 - t)⁻¹ - ((1 - t)⁻¹ * (1 - t)) * (x i : ℂ) := by ring
      _ = ((x i + y i : ℝ) : ℂ) * (1 - t)⁻¹ - (x i : ℂ) := by rw [hw1, one_mul, Complex.ofReal_add]
  rw [heq] at hsc
  obtain ⟨c, _, hxc_pos⟩ := exists_pos_shift_above hxy x
  obtain ⟨hne_pos, hroots_pos⟩ := (hp_hom.isHStable_iff_pos_roots_dirDiffPoly).mp hp
  have hQ_ne : dirDiffPoly p (fun i ↦ x i + y i) (fun i ↦ x i + c * (x i + y i)) ≠ 0 := by
    intro h0
    have := hp_hom.coeff_dirDiffPoly_top (fun i ↦ x i + y i) (fun i ↦ x i + c * (x i + y i))
    rw [h0, Polynomial.coeff_zero] at this
    exact hne_pos _ hxy this.symm
  have hroot_wc : (dirDiffPoly p (fun i ↦ x i + y i)
      (fun i ↦ x i + c * (x i + y i))).eval (w + c) = 0 := by
    rw [eval_dirDiffPoly, ← hsc]; congr 2; funext i; push_cast; ring
  have hwim := (hroots_pos _ _ hxy hxc_pos _ ((Polynomial.mem_roots hQ_ne).mpr hroot_wc)).1
  exact hinv_im (by simpa using hwim)

end MvPolynomial
