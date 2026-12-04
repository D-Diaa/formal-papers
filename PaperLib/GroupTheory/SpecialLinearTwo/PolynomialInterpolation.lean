module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Lagrange

/-!
# Bivariate Schwartz–Zippel Vanishing and Subfield Lagrange Interpolation

Over an arbitrary field $L$, this module develops two quantitative polynomial rigidity criteria on
finite grids $S \times S \subseteq L \times L$:

1. **Bivariate Schwartz–Zippel vanishing**: a nonzero bivariate polynomial
   $F \in L[X_0, X_1]$ of total degree at most $D$ has at most $D \lvert S \rvert$ zeros in
   $S \times S$; in particular, strictly more than $D \lvert S \rvert$ zeros (or proportion
   $\eta > 0$ with $\lvert S \rvert > D / \eta$) forces $F = 0$.
2. **Univariate and bivariate subfield Lagrange interpolation**: if $k_0 \le L$ is a subfield
   containing $S$, then a univariate polynomial $f \in L[X]$ of degree at most $D < \lvert S \rvert$
   taking values in $k_0$ on $S$ has all coefficients in $k_0$. For a bivariate polynomial
   $F \in L[X_0, X_1]$ of total degree at most $D$, if strictly more than $2 D \lvert S \rvert$
   pairs in $S \times S$ satisfy $F(x, y) \in k_0$ (in particular, a proportion $\eta > 0$ when
   $\lvert S \rvert > 2 D / \eta$), then all coefficients of $F$ lie in $k_0$.

## Main declarations

* `MvPolynomial.card_filter_eval_eq_zero_le_totalDegree_mul`: bivariate Schwartz–Zippel counting
  bound on any finite grid `S ×ˢ S` over a field `L`.
* `MvPolynomial.eq_zero_of_totalDegree_mul_lt_card_filter_eval_eq_zero`: strict counting threshold
  forcing `F = 0`.
* `MvPolynomial.eq_zero_of_proportion_eval_eq_zero`: real-proportion form of bivariate
  Schwartz–Zippel vanishing.
* `Polynomial.coeff_mem_subfield_of_eval_mem`: univariate Lagrange interpolation criterion for
  coefficients to lie in a subfield `k₀`.
* `Polynomial.coeff_mem_subfield_of_natDegree_lt_card`: `natDegree` form of univariate subfield
  Lagrange interpolation.
* `MvPolynomial.coeff_mem_subfield_of_two_mul_totalDegree_mul_lt_card`: bivariate subfield
  interpolation criterion under the sharp counting threshold `2 * D * S.card < Good.card`.
* `MvPolynomial.coeff_mem_subfield_of_proportion_eval_mem`: real-proportion form of bivariate
  subfield Lagrange interpolation.
-/

public section

open scoped Polynomial

namespace MvPolynomial

section BivariateSchwartzZippel

variable {L : Type*} [Field L]

/-- **Bivariate Schwartz–Zippel bound on an arbitrary finite grid.** For any nonzero
`F : MvPolynomial (Fin 2) L` and finite subset `S : Finset L`, the number of pairs `(x, y) ∈ S ×ˢ S`
at which `eval ![x, y] F = 0` is at most `F.totalDegree * S.card`. -/
theorem card_filter_eval_eq_zero_le_totalDegree_mul [DecidableEq L]
    {F : MvPolynomial (Fin 2) L} (hF : F ≠ 0) (S : Finset L) :
    ((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F = 0).card ≤ F.totalDegree * S.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  have hS_pos : 0 < S.card := hS_ne.card_pos
  have hsz := schwartz_zippel_totalDegree hF S
  have hcard_eq : ((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F = 0).card =
      ((Fintype.piFinset fun _ : Fin 2 ↦ S).filter fun v ↦ eval v F = 0).card := by
    refine Finset.card_bij (fun p _ ↦ ![p.1, p.2]) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun i ↦ ?_, hp.2⟩
      fin_cases i
      · exact hp.1.1
      · exact hp.1.2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro v hv
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hv
      have hv_eq : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      refine ⟨(v 0, v 1), ?_, hv_eq⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hv.1 0, hv.1 1⟩, by rw [hv_eq]; exact hv.2⟩
  rw [← hcard_eq] at hsz
  have hSq_pos : (0 : ℚ≥0) < (S.card : ℚ≥0) := Nat.cast_pos.mpr hS_pos
  have hSq2_ne : ((S.card : ℚ≥0) ^ 2) ≠ 0 := pow_ne_zero 2 hSq_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hSq_pos.le 2)
  rw [div_mul_cancel₀ _ hSq2_ne, sq, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_right₀ _ hSq_pos.ne'] at hmul
  exact_mod_cast hmul

/-- If a bivariate polynomial `F : MvPolynomial (Fin 2) L` of total degree at most `D` vanishes at
strictly more than `D * S.card` points of `S ×ˢ S`, then `F = 0`. -/
theorem eq_zero_of_totalDegree_mul_lt_card_filter_eval_eq_zero [DecidableEq L]
    {F : MvPolynomial (Fin 2) L} {D : ℕ} (hdeg : F.totalDegree ≤ D) {S : Finset L}
    (hcard : D * S.card < ((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F = 0).card) :
    F = 0 := by
  by_contra hF
  have hle := (card_filter_eval_eq_zero_le_totalDegree_mul hF S).trans
    (Nat.mul_le_mul_right S.card hdeg)
  omega

/-- **Real-proportion bivariate Schwartz–Zippel vanishing.** If `η > 0`, `F` has total degree at
most `D`, `D / η < S.card`, and `F` vanishes on at least a proportion `η` of `S ×ˢ S`, then
`F = 0`. -/
theorem eq_zero_of_proportion_eval_eq_zero [DecidableEq L]
    {F : MvPolynomial (Fin 2) L} {D : ℕ} (hdeg : F.totalDegree ≤ D) {S : Finset L}
    {η : ℝ} (hη : 0 < η) (hS : (D : ℝ) / η < S.card)
    (hprop : η * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F = 0).card : ℝ)) :
    F = 0 := by
  refine eq_zero_of_totalDegree_mul_lt_card_filter_eval_eq_zero hdeg (S := S) ?_
  have hSpos : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) hS
  have hDlt : (D : ℝ) < S.card * η := (div_lt_iff₀ hη).mp hS
  have hlt_real : (D : ℝ) * S.card <
      (((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F = 0).card : ℝ) := by
    calc (D : ℝ) * S.card < (S.card * η) * S.card := mul_lt_mul_of_pos_right hDlt hSpos
      _ = η * (S.card : ℝ) ^ 2 := by ring
      _ ≤ _ := hprop
  exact_mod_cast hlt_real

end BivariateSchwartzZippel

end MvPolynomial

namespace Polynomial

section SubfieldInterpolation

variable {L : Type*} [Field L]

private lemma coeff_mem_subfield_of_mul {k₀ : Subfield L} {p q : L[X]}
    (hp : ∀ n, p.coeff n ∈ k₀) (hq : ∀ n, q.coeff n ∈ k₀) :
    ∀ n, (p * q).coeff n ∈ k₀ := by
  intro n
  rw [coeff_mul]
  exact k₀.toSubring.toAddSubgroup.sum_mem fun x _ ↦ k₀.mul_mem (hp x.1) (hq x.2)

private lemma coeff_mem_subfield_of_prod {ι : Type*} {k₀ : Subfield L} {s : Finset ι}
    {f : ι → L[X]} (hf : ∀ i ∈ s, ∀ n, (f i).coeff n ∈ k₀) :
    ∀ n, (∏ i ∈ s, f i).coeff n ∈ k₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · exact k₀.one_mem
    · exact k₀.zero_mem
  | insert a t ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    exact coeff_mem_subfield_of_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n

/-- **Univariate subfield Lagrange interpolation.** If `f : L[X]` has `f.degree < S.card` for a
finite subset `S ⊆ k₀` of a subfield `k₀ : Subfield L`, and `f.eval x ∈ k₀` for every `x ∈ S`, then
every coefficient of `f` lies in `k₀`. -/
theorem coeff_mem_subfield_of_eval_mem {k₀ : Subfield L} {S : Finset L}
    (hS : ∀ x ∈ S, x ∈ k₀) {f : L[X]} (hdeg : f.degree < S.card)
    (heval : ∀ x ∈ S, f.eval x ∈ k₀) :
    ∀ n, f.coeff n ∈ k₀ := by
  classical
  have hinterp := Lagrange.eq_interpolate (v := id) (s := S) (f := f)
    (Set.injOn_id _) hdeg
  rw [hinterp]
  intro n
  rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
  refine k₀.toSubring.toAddSubgroup.sum_mem fun i hi ↦ ?_
  rw [Polynomial.lcoeff_apply, coeff_C_mul]
  refine k₀.mul_mem (heval i hi) ?_
  rw [Lagrange.basis]
  refine coeff_mem_subfield_of_prod (fun j hj m ↦ ?_) n
  have hjS : j ∈ S := Finset.mem_of_mem_erase hj
  rw [Lagrange.basisDivisor, coeff_C_mul, coeff_sub, coeff_X, coeff_C]
  refine k₀.mul_mem (k₀.inv_mem (k₀.sub_mem (hS i hi) (hS j hjS))) ?_
  refine k₀.sub_mem ?_ ?_
  · split_ifs
    · exact k₀.one_mem
    · exact k₀.zero_mem
  · split_ifs
    · exact hS j hjS
    · exact k₀.zero_mem

/-- Degree-bounded (`natDegree`) form of univariate subfield Lagrange interpolation. -/
theorem coeff_mem_subfield_of_natDegree_lt_card {k₀ : Subfield L} {S : Finset L}
    (hS : ∀ x ∈ S, x ∈ k₀) {f : L[X]} {D : ℕ} (hdeg : f.natDegree ≤ D) (hDS : D < S.card)
    (heval : ∀ x ∈ S, f.eval x ∈ k₀) :
    ∀ n, f.coeff n ∈ k₀ := by
  refine coeff_mem_subfield_of_eval_mem hS ?_ heval
  exact lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (lt_of_le_of_lt hdeg hDS))

end SubfieldInterpolation

end Polynomial

namespace MvPolynomial

section BivariateSubfieldInterpolation

variable {L : Type*} [Field L]

private lemma finsupp_sum_single_add_single (i j : ℕ) :
    ∑ k ∈ (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j).support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) k = i + j := by
  change (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j).sum (fun _ e ↦ e) = i + j
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  simp

private noncomputable def coeffPolyY (F : MvPolynomial (Fin 2) L) (i : ℕ) : L[X] :=
  ∑ j ∈ Finset.range (F.totalDegree + 1),
    Polynomial.C (F.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) * Polynomial.X ^ j

private lemma coeff_coeffPolyY (F : MvPolynomial (Fin 2) L) (i j : ℕ) :
    (coeffPolyY F i).coeff j = F.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  dsimp only [coeffPolyY]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < F.totalDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      refine coeff_eq_zero_of_totalDegree_lt ?_
      rw [finsupp_sum_single_add_single]
      omega
    · intro b hb
      have hb_ne : j ≠ b := by have := Finset.mem_range.mp hb; omega
      simp [hb_ne]

private lemma natDegree_coeffPolyY_le (F : MvPolynomial (Fin 2) L) (i : ℕ) :
    (coeffPolyY F i).natDegree ≤ F.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_coeffPolyY]
  refine coeff_eq_zero_of_totalDegree_lt ?_
  rw [finsupp_sum_single_add_single]
  omega

private noncomputable def evalSliceX (F : MvPolynomial (Fin 2) L) (y : L) : L[X] :=
  ∑ i ∈ Finset.range (F.totalDegree + 1),
    Polynomial.C ((coeffPolyY F i).eval y) * Polynomial.X ^ i

private lemma coeff_evalSliceX (F : MvPolynomial (Fin 2) L) (y : L) (i : ℕ) :
    (evalSliceX F y).coeff i = (coeffPolyY F i).eval y := by
  dsimp only [evalSliceX]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < F.totalDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      have hzero : coeffPolyY F i = 0 := by
        ext j
        rw [coeff_coeffPolyY, Polynomial.coeff_zero]
        refine coeff_eq_zero_of_totalDegree_lt ?_
        rw [finsupp_sum_single_add_single]
        omega
      rw [hzero, Polynomial.eval_zero]
    · intro b hb
      have hb_ne : i ≠ b := by have := Finset.mem_range.mp hb; omega
      simp [hb_ne]

private lemma natDegree_evalSliceX_le (F : MvPolynomial (Fin 2) L) (y : L) :
    (evalSliceX F y).natDegree ≤ F.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [coeff_evalSliceX]
  have hzero : coeffPolyY F i = 0 := by
    ext j
    rw [coeff_coeffPolyY, Polynomial.coeff_zero]
    refine coeff_eq_zero_of_totalDegree_lt ?_
    rw [finsupp_sum_single_add_single]
    omega
  rw [hzero, Polynomial.eval_zero]

private lemma eval_evalSliceX (F : MvPolynomial (Fin 2) L) (x y : L) :
    (evalSliceX F y).eval x = eval ![x, y] F := by
  classical
  dsimp only [evalSliceX, coeffPolyY]
  have heval_sum : ∀ {s : Finset ℕ} (f : ℕ → L[X]) (z : L),
      (∑ k ∈ s, f k).eval z = ∑ k ∈ s, (f k).eval z := fun f z ↦
    map_sum (Polynomial.evalRingHom z) f _
  simp only [heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  rw [eval_eq']
  have hpair : ∀ m : Fin 2 →₀ ℕ, m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    intro m; ext k; fin_cases k <;> simp
  have hsupp : F.support ⊆
      ((Finset.range (F.totalDegree + 1)) ×ˢ (Finset.range (F.totalDegree + 1))).image
        (fun p : ℕ × ℕ ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2) := by
    intro m hm
    have hle : m.sum (fun _ e ↦ e) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
    have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    rw [Finset.mem_image]
    exact ⟨(m 0, m 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, (hpair m).symm⟩
  rw [Finset.sum_subset hsupp (fun m _ hm ↦ by simp [notMem_support_iff.mp hm])]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : (∏ k : Fin 2,
        (![x, y] k) ^ ((Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) k)) =
        x ^ i * y ^ j := by
      rw [Fin.prod_univ_two]
      simp
    rw [hprod]
    ring
  · intro p₁ _ p₂ _ heq
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    exact Prod.ext (by simpa using h0) (by simpa using h1)

/-- **Bivariate subfield Lagrange interpolation (sharp counting form).** Let `k₀ : Subfield L`,
`S : Finset L` with `S ⊆ k₀`, and `F : MvPolynomial (Fin 2) L` with `F.totalDegree ≤ D`. If
strictly more than `2 * D * S.card` pairs `(x, y) ∈ S ×ˢ S` satisfy `eval ![x, y] F ∈ k₀`, then
every coefficient of `F` lies in `k₀`. -/
theorem coeff_mem_subfield_of_two_mul_totalDegree_mul_lt_card
    {k₀ : Subfield L} {S : Finset L} (hS : ∀ x ∈ S, x ∈ k₀)
    {F : MvPolynomial (Fin 2) L} {D : ℕ} (hdeg : F.totalDegree ≤ D)
    [DecidablePred fun p : L × L ↦ eval ![p.1, p.2] F ∈ k₀]
    (hcard : 2 * D * S.card < ((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F ∈ k₀).card) :
    ∀ m : Fin 2 →₀ ℕ, F.coeff m ∈ k₀ := by
  classical
  let Good : Finset (L × L) := (S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F ∈ k₀
  let S_y : L → Finset L := fun y ↦ S.filter fun x ↦ eval ![x, y] F ∈ k₀
  let A : Finset L := S.filter fun y ↦ D < (S_y y).card
  have hGood_sum : Good.card = ∑ y ∈ S, (S_y y).card := by
    have hbij : Good.card = (S.sigma fun y ↦ S_y y).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Good, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_sigma, S_y, Finset.mem_filter]
        exact ⟨hp.1.2, hp.1.1, hp.2⟩
      · intro p₁ _ p₂ _ h
        have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
        exact Prod.ext h2 h1
      · intro q hq
        simp only [Finset.mem_sigma, S_y, Finset.mem_filter] at hq
        exact ⟨(q.2, q.1), by simp [Good, hq.1, hq.2.1, hq.2.2], rfl⟩
    rw [hbij, Finset.card_sigma]
  have hsum_le : ∑ y ∈ S, (S_y y).card ≤ A.card * S.card + S.card * D := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun y ↦ D < (S_y y).card)]
    have h1 : ∑ y ∈ A, (S_y y).card ≤ A.card * S.card := by
      calc ∑ y ∈ A, (S_y y).card ≤ ∑ _y ∈ A, S.card :=
            Finset.sum_le_sum fun y _ ↦ Finset.card_filter_le S _
        _ = A.card * S.card := by simp
    have h2 : ∑ y ∈ S.filter (fun y ↦ ¬ D < (S_y y).card), (S_y y).card ≤ S.card * D := by
      calc ∑ y ∈ S.filter (fun y ↦ ¬ D < (S_y y).card), (S_y y).card
          ≤ ∑ _y ∈ S.filter (fun y ↦ ¬ D < (S_y y).card), D :=
            Finset.sum_le_sum fun y hy ↦ Nat.le_of_not_lt (Finset.mem_filter.mp hy).2
        _ = (S.filter (fun y ↦ ¬ D < (S_y y).card)).card * D := by simp
        _ ≤ S.card * D := Nat.mul_le_mul_right D (Finset.card_filter_le S _)
    exact Nat.add_le_add h1 h2
  have hA_gt : D < A.card := by
    have hGood_eq : Good.card = ((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F ∈ k₀).card := by
      congr 1
    have hSpos : 0 < S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      simp at hcard
    have hmul_lt : D * S.card < A.card * S.card := by
      have : 2 * D * S.card < A.card * S.card + S.card * D := by omega
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hcoeff_eval_mem : ∀ i : ℕ, ∀ y ∈ A, (coeffPolyY F i).eval y ∈ k₀ := by
    intro i y hyA
    have hSy_gt : D < (S_y y).card := (Finset.mem_filter.mp hyA).2
    have hg_deg : (evalSliceX F y).natDegree ≤ D := (natDegree_evalSliceX_le F y).trans hdeg
    have hg_eval : ∀ x ∈ S_y y, (evalSliceX F y).eval x ∈ k₀ := by
      intro x hx
      rw [eval_evalSliceX]
      exact (Finset.mem_filter.mp hx).2
    have hSy_sub : ∀ x ∈ S_y y, x ∈ k₀ := fun x hx ↦ hS x (Finset.mem_filter.mp hx).1
    have hcoeff :=
      Polynomial.coeff_mem_subfield_of_natDegree_lt_card hSy_sub hg_deg hSy_gt hg_eval i
    rwa [coeff_evalSliceX] at hcoeff
  intro m
  have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext k; fin_cases k <;> simp
  rw [hm_eq, ← coeff_coeffPolyY F (m 0) (m 1)]
  have hA_sub : ∀ y ∈ A, y ∈ k₀ := fun y hy ↦ hS y (Finset.mem_filter.mp hy).1
  have hfi_deg : (coeffPolyY F (m 0)).natDegree ≤ D := (natDegree_coeffPolyY_le F (m 0)).trans hdeg
  exact Polynomial.coeff_mem_subfield_of_natDegree_lt_card hA_sub hfi_deg hA_gt
    (hcoeff_eval_mem (m 0)) (m 1)

/-- **Real-proportion bivariate subfield Lagrange interpolation.** If `η > 0`, `S ⊆ k₀`, `F` has
total degree at most `D`, `2 * D / η < S.card`, and `eval ![x, y] F ∈ k₀` holds on at least a
proportion `η` of `S ×ˢ S`, then every coefficient of `F` lies in `k₀`. -/
theorem coeff_mem_subfield_of_proportion_eval_mem
    {k₀ : Subfield L} {S : Finset L} (hS : ∀ x ∈ S, x ∈ k₀)
    {F : MvPolynomial (Fin 2) L} {D : ℕ} (hdeg : F.totalDegree ≤ D)
    {η : ℝ} (hη : 0 < η) (hS_gt : (2 * D : ℝ) / η < S.card)
    [DecidablePred fun p : L × L ↦ eval ![p.1, p.2] F ∈ k₀]
    (hprop : η * (S.card : ℝ) ^ 2 ≤
      (((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F ∈ k₀).card : ℝ)) :
    ∀ m : Fin 2 →₀ ℕ, F.coeff m ∈ k₀ := by
  refine coeff_mem_subfield_of_two_mul_totalDegree_mul_lt_card hS hdeg ?_
  have hSpos : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) hS_gt
  have h2Dlt : (2 * D : ℝ) < S.card * η := (div_lt_iff₀ hη).mp hS_gt
  have hlt_real : (2 * D : ℝ) * S.card <
      (((S ×ˢ S).filter fun p ↦ eval ![p.1, p.2] F ∈ k₀).card : ℝ) := by
    calc (2 * D : ℝ) * S.card < (S.card * η) * S.card := mul_lt_mul_of_pos_right h2Dlt hSpos
      _ = η * (S.card : ℝ) ^ 2 := by ring
      _ ≤ _ := hprop
  exact_mod_cast hlt_real

end BivariateSubfieldInterpolation

end MvPolynomial
