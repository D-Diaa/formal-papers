module

public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjective
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence

/-!
# Complete-Intersection Quotients and Halperin's Parity Theorem

This module formalizes the Hilbert–Poincaré series and polynomial identities for quotients of
polynomial algebras by homogeneous weakly regular sequences, the Artinian complete-intersection
balance theorem ($r = p$) via $(1 - X)$-cancellation and geometric-sum polynomials, Halperin's
parity and Euler characteristic theorem (`List.TFAE` characterizations of positive and vanishing
Euler characteristics together with rational Whitehead–Serre acyclicity), explicit Halperin
invariants for spheres, complex projective spaces, and finite products, and the sharpness of
finite-dimensionality on infinite complex projective space $\mathbb{CP}^\infty$.

## Main declarations

* `Polynomial.geomSumPoly`, `Polynomial.one_sub_X_mul_geomSumPoly`,
  `Polynomial.eval_one_geomSumPoly`, `Polynomial.length_eq_of_mul_prod_one_sub_X_pow_eq`,
  `Polynomial.card_eq_of_mul_prod_one_sub_X_pow_eq`: geometric-sum polynomial
  $\Phi^{(m)}(X) = \sum_{s = 0}^{m - 1} X^s \in \mathbb{Z}[X]$, $(1 - X)$-factorization, Artinian
  relation-count balance ($r = p$), cancelled polynomial identity, and total-dimension product.
* `TauCeti.GradedAlgebra.moduleFinite_piece_of_bijective_aeval`,
  `TauCeti.GradedAlgebra.moduleFinite_quotientPiece_of_bijective_aeval`,
  `TauCeti.GradedAlgebra.mk_finrank_quotientPiece_mul_prod_one_sub_X_pow`: degreewise
  finite-dimensionality and formal power series Hilbert identity in $\mathbb{Z}[\![X]\!]$.
* `TauCeti.GradedAlgebra.finrank_quotientPiece_zero_eq_one`,
  `TauCeti.GradedAlgebra.hilbertPoincarePoly_quotientPiece_mul_prod_one_sub_X_pow`,
  `TauCeti.GradedAlgebra.length_eq_of_hasFiniteGradedDim_quotientPiece`,
  `TauCeti.GradedAlgebra.hilbertPoincarePoly_quotientPiece_mul_geomSumPoly`,
  `TauCeti.GradedAlgebra.eval_one_hilbertPoincarePoly_quotientPiece_mul_prod`: connected
  degree-zero normalization, lifted $\mathbb{Z}[X]$ Hilbert–Poincaré identity, relation-count
  equality `fs.length = p`, cancelled geometric-sum identity, and total-dimension product formula.
* `TauCeti.halperin_base_even_concentration`, `TauCeti.halperin_parity_and_euler_inequalities`,
  `TauCeti.halperin_pos_euler_tfae`, `TauCeti.halperin_zero_euler_tfae`,
  `TauCeti.prod_lt_prod_of_forall_lt_equiv`, `TauCeti.halperin_eval_one_eq_one_iff`: Halperin's
  even-degree base concentration, parity and Euler characteristic inequalities ($p \le r + k$,
  $\chi_\pi = -k \le 0$, $\chi \ge 0$), `List.TFAE` equivalences for $\chi > 0$ and $\chi = 0$,
  and rational Whitehead–Serre acyclicity ($P(1) = 1 \iff p = 0 \wedge r + k = 0$).
* `TauCeti.oddSpherePoincarePoly`, `TauCeti.evenSpherePoincarePoly`,
  `TauCeti.complexProjPoincarePoly`, `TauCeti.halperin_oddSphere`,
  `TauCeti.halperin_evenSphere`, `TauCeti.halperin_complexProj`,
  `TauCeti.halperin_prod_euler_tfae`: explicit Hilbert–Poincaré polynomials and Halperin
  invariants of $S^{2m+1}$, $S^{2m}$, $\mathbb{CP}^n$, and finite products.
* `TauCeti.not_exists_poly_mul_one_sub_X_pow_eq_one`,
  `TauCeti.not_exists_poly_mul_one_sub_X_sq_eq_one`,
  `TauCeti.not_hasFiniteGradedDim_infiniteComplexProj`,
  `TauCeti.not_hasFiniteGradedDim_weightedPolynomial`: algebraic obstruction to polynomial
  balance when $p = 1 > 0 = r$ and infinite graded cohomology dimension of $\mathbb{CP}^\infty$.
-/

@[expose] public section

namespace Polynomial

/-! ### Geometric-sum polynomials and $(1 - X)$-cancellation in $\mathbb{Z}[X]$ -/

section GeomSumPoly

/-- The geometric-sum polynomial $\Phi^{(m)}(X) = \sum_{s = 0}^{m - 1} X^s \in \mathbb{Z}[X]$
satisfying $(1 - X)\,\Phi^{(m)}(X) = 1 - X^m$. -/
noncomputable def geomSumPoly (m : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range m, Polynomial.X ^ s

/-- Definitional expansion of `Polynomial.geomSumPoly`. -/
theorem geomSumPoly_def (m : ℕ) :
    geomSumPoly m = ∑ s ∈ Finset.range m, Polynomial.X ^ s := rfl

/-- The `0`-th geometric-sum polynomial is `0`. -/
@[simp, grind =] theorem geomSumPoly_zero : geomSumPoly 0 = 0 := by simp [geomSumPoly]

/-- The `1`-st geometric-sum polynomial is `1`. -/
@[simp, grind =] theorem geomSumPoly_one : geomSumPoly 1 = 1 := by simp [geomSumPoly]

/-- Step recurrence `geomSumPoly (m + 1) = geomSumPoly m + X ^ m`. -/
theorem geomSumPoly_succ (m : ℕ) :
    geomSumPoly (m + 1) = geomSumPoly m + Polynomial.X ^ m :=
  Finset.sum_range_succ (fun s ↦ (Polynomial.X : Polynomial ℤ) ^ s) m

/-- Multiplying `geomSumPoly m` on the left by `1 - X` gives `1 - X ^ m`. -/
theorem one_sub_X_mul_geomSumPoly (m : ℕ) :
    (1 - Polynomial.X) * geomSumPoly m = 1 - Polynomial.X ^ m :=
  mul_neg_geom_sum Polynomial.X m

/-- Multiplying `geomSumPoly m` on the right by `1 - X` gives `1 - X ^ m`. -/
theorem geomSumPoly_mul_one_sub_X (m : ℕ) :
    geomSumPoly m * (1 - Polynomial.X) = 1 - Polynomial.X ^ m := by
  rw [mul_comm, one_sub_X_mul_geomSumPoly]

/-- Evaluating `geomSumPoly m` at `1` yields `(m : ℤ)`. -/
@[simp, grind =] theorem eval_one_geomSumPoly (m : ℕ) : (geomSumPoly m).eval 1 = (m : ℤ) := by
  rw [geomSumPoly_def, eval_geom_sum]; simp

/-- The degree-`n` coefficient of `geomSumPoly m` is `1` when `n < m` and `0` otherwise. -/
@[simp, grind =] theorem coeff_geomSumPoly (m n : ℕ) :
    (geomSumPoly m).coeff n = if n < m then 1 else 0 := by
  rw [geomSumPoly_def, finsetSum_coeff]; simp_rw [coeff_X_pow]
  by_cases hnm : n < m
  · rw [Finset.sum_eq_single n]
    · simp [hnm]
    · intro s _ hsn; exact ite_eq_right_iff.mpr fun hns ↦ absurd hns.symm hsn
    · intro hn; exact absurd (Finset.mem_range.mpr hnm) hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs; exact ite_eq_right_iff.mpr fun hns ↦ by omega

private theorem one_sub_X_ne_zero_int : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
  intro h; have h0 := congrArg (Polynomial.eval 0) h; simp at h0

private theorem eval_one_list_prod_geomSumPoly (ds : List ℕ) :
    ((ds.map geomSumPoly).prod).eval 1 = (ds.map fun d : ℕ ↦ (d : ℤ)).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, eval_mul, eval_one_geomSumPoly, ih,
      List.map_cons, List.prod_cons]

private theorem list_prod_natCast_ne_zero {ds : List ℕ} (hds : ∀ d ∈ ds, d ≠ 0) :
    (ds.map fun d : ℕ ↦ (d : ℤ)).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hds d List.mem_cons_self))
      (ih fun x hx ↦ hds x (List.mem_cons_of_mem d hx))

/-- Factoring `(1 - X) ^ ds.length` out of a list product `∏_{d ∈ ds} (1 - X ^ d)`. -/
theorem list_prod_one_sub_X_pow_eq_pow_mul (ds : List ℕ) :
    (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod =
      (1 - Polynomial.X) ^ ds.length * (ds.map geomSumPoly).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.prod_cons,
      ← one_sub_X_mul_geomSumPoly, ih]; ring

/-- Factoring `(1 - X) ^ s.card` out of a finite-set product `∏_{i ∈ s} (1 - X ^ d i)`. -/
theorem prod_one_sub_X_pow_eq_pow_mul {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    (∏ i ∈ s, (1 - Polynomial.X ^ d i : Polynomial ℤ)) =
      (1 - Polynomial.X) ^ s.card * ∏ i ∈ s, geomSumPoly (d i) := by
  simp_rw [← one_sub_X_mul_geomSumPoly]; rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **Artinian $(1 - X)$-cancellation and relation balance (list form).** If `P₀ ∈ ℤ[X]` satisfies
`P₀.eval 1 ≠ 0`, `ds` and `es` are lists of positive exponents, and
`P₀ * ∏_{d ∈ ds} (1 - X ^ d) = ∏_{e ∈ es} (1 - X ^ e)`, then `es.length = ds.length`,
`P₀ * ∏_{d ∈ ds} geomSumPoly d = ∏_{e ∈ es} geomSumPoly e`, and
`P₀.eval 1 * ∏_{d ∈ ds} d = ∏_{e ∈ es} e`. -/
theorem length_eq_of_mul_prod_one_sub_X_pow_eq {P₀ : Polynomial ℤ} (hP₀ : P₀.eval 1 ≠ 0)
    {ds es : List ℕ} (hds : ∀ d ∈ ds, d ≠ 0) (hes : ∀ e ∈ es, e ≠ 0)
    (h : P₀ * (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod =
      (es.map fun e ↦ (1 - Polynomial.X ^ e : Polynomial ℤ)).prod) :
    es.length = ds.length ∧
      P₀ * (ds.map geomSumPoly).prod = (es.map geomSumPoly).prod ∧
      P₀.eval 1 * (ds.map fun d : ℕ ↦ (d : ℤ)).prod =
        (es.map fun e : ℕ ↦ (e : ℤ)).prod := by
  have hfac : (1 - Polynomial.X) ^ ds.length * (P₀ * (ds.map geomSumPoly).prod) =
      (1 - Polynomial.X) ^ es.length * (es.map geomSumPoly).prod := by
    calc (1 - Polynomial.X) ^ ds.length * (P₀ * (ds.map geomSumPoly).prod)
      _ = P₀ * ((1 - Polynomial.X) ^ ds.length * (ds.map geomSumPoly).prod) := by ring
      _ = P₀ * (ds.map fun d ↦ (1 - Polynomial.X ^ d : Polynomial ℤ)).prod := by
          rw [← list_prod_one_sub_X_pow_eq_pow_mul]
      _ = (es.map fun e ↦ (1 - Polynomial.X ^ e : Polynomial ℤ)).prod := h
      _ = (1 - Polynomial.X) ^ es.length * (es.map geomSumPoly).prod :=
          list_prod_one_sub_X_pow_eq_pow_mul es
  have hd_ne := list_prod_natCast_ne_zero hds
  have he_ne := list_prod_natCast_ne_zero hes
  have hlen : es.length = ds.length := by
    rcases lt_trichotomy es.length ds.length with hlt | heq | hgt
    · have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ ds.length =
          (1 - Polynomial.X) ^ es.length * (1 - Polynomial.X) ^ (ds.length - es.length) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow, mul_assoc] at hfac
      have hcan := mul_left_cancel₀ (pow_ne_zero es.length one_sub_X_ne_zero_int) hfac
      have hev := congrArg (Polynomial.eval 1) hcan
      have hzero : ((1 - Polynomial.X : Polynomial ℤ) ^ (ds.length - es.length)).eval 1 = 0 := by
        rw [eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega)]
      rw [eval_mul, hzero, zero_mul, eval_one_list_prod_geomSumPoly] at hev
      exact absurd hev.symm he_ne
    · exact heq
    · have hpow : (1 - Polynomial.X : Polynomial ℤ) ^ es.length =
          (1 - Polynomial.X) ^ ds.length * (1 - Polynomial.X) ^ (es.length - ds.length) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, mul_assoc] at hfac
      have hcan := mul_left_cancel₀ (pow_ne_zero ds.length one_sub_X_ne_zero_int) hfac
      have hev := congrArg (Polynomial.eval 1) hcan
      have hzero : ((1 - Polynomial.X : Polynomial ℤ) ^ (es.length - ds.length)).eval 1 = 0 := by
        rw [eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow (by omega)]
      rw [eval_mul, eval_mul, hzero, zero_mul, eval_one_list_prod_geomSumPoly] at hev
      exact absurd hev (mul_ne_zero hP₀ hd_ne)
  rw [hlen] at hfac
  have hcan := mul_left_cancel₀ (pow_ne_zero ds.length one_sub_X_ne_zero_int) hfac
  have hev := congrArg (Polynomial.eval 1) hcan
  rw [eval_mul, eval_one_list_prod_geomSumPoly, eval_one_list_prod_geomSumPoly] at hev
  exact ⟨hlen, hcan, hev⟩

/-- **Artinian $(1 - X)$-cancellation and relation balance (`Fin`-indexed form).** Given
`P₀ : Polynomial ℤ` with `P₀.eval 1 ≠ 0` and positive exponent families `d : Fin p → ℕ` and
`e : Fin r → ℕ` satisfying `P₀ * ∏ i, (1 - X ^ d i) = ∏ j, (1 - X ^ e j)`, we have `r = p`,
`P₀ * ∏ i, geomSumPoly (d i) = ∏ j, geomSumPoly (e j)`, and
`P₀.eval 1 * ∏ i, (d i : ℤ) = ∏ j, (e j : ℤ)`. -/
theorem card_eq_of_mul_prod_one_sub_X_pow_eq {P₀ : Polynomial ℤ} (hP₀ : P₀.eval 1 ≠ 0)
    {p r : ℕ} {d : Fin p → ℕ} {e : Fin r → ℕ}
    (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0)
    (h : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ d i) =
      ∏ j : Fin r, (1 - Polynomial.X ^ e j)) :
    r = p ∧
      P₀ * ∏ i : Fin p, geomSumPoly (d i) = ∏ j : Fin r, geomSumPoly (e j) ∧
      P₀.eval 1 * ∏ i : Fin p, (d i : ℤ) = ∏ j : Fin r, (e j : ℤ) := by
  let ds := List.ofFn d
  let es := List.ofFn e
  have hds : ∀ x ∈ ds, x ≠ 0 := fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hd i
  have hes : ∀ y ∈ es, y ≠ 0 := fun y hy ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact he j
  have hlist : P₀ * (ds.map fun x ↦ (1 - Polynomial.X ^ x : Polynomial ℤ)).prod =
      (es.map fun y ↦ (1 - Polynomial.X ^ y : Polynomial ℤ)).prod := by
    simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using h
  obtain ⟨hlen, hgeom, hprod⟩ := length_eq_of_mul_prod_one_sub_X_pow_eq hP₀ hds hes hlist
  refine ⟨by simpa [ds, es] using hlen, ?_, ?_⟩
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using hgeom
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn] using hprod

end GeomSumPoly

end Polynomial

namespace TauCeti

/-- Any integer polynomial `P₀` with non-negative coefficients and `P₀.coeff 0 = 1` satisfies
`1 ≤ P₀.eval 1`. -/
theorem one_le_eval_one_of_coeff_nonneg {P₀ : Polynomial ℤ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1) : 1 ≤ P₀.eval 1 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', h0]
  simp only [one_pow, mul_one, pow_zero]
  have hsum : 0 ≤ ∑ k ∈ Finset.range P₀.natDegree, P₀.coeff (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ hnonneg (k + 1)
  omega

end TauCeti

namespace TauCeti.GradedAlgebra

/-! ### Complete-intersection Hilbert–Poincaré identities for homogeneous regular quotients -/

section CompleteIntersectionHilbert

private theorem coe_list_prod_one_sub_X_pow {α : Type*} (fs : List (α × ℕ)) :
    (((fs.map fun q ↦ (1 - Polynomial.X ^ q.2 : Polynomial ℤ)).prod : Polynomial ℤ) :
        PowerSeries ℤ) =
      (fs.map fun q ↦ (1 - PowerSeries.X ^ q.2 : PowerSeries ℤ)).prod := by
  induction fs with
  | nil => simp
  | cons q fs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_sub, map_one, map_pow]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, ih]

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- If `A` is presented by a bijective evaluation homomorphism `MvPolynomial (Fin p) k →ₐ[k] A`
on homogeneous generators `f i ∈ 𝒜 (d i)` of positive degrees `d i ≠ 0`, then every homogeneous
piece `𝒜 n` is finite-dimensional over `k`. -/
theorem moduleFinite_piece_of_bijective_aeval {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (n : ℕ) : Module.Finite k (𝒜 n) := by
  rw [← map_aeval_weightedHomogeneousSubmodule 𝒜 hf hbij.2]
  have : Module.Finite k (MvPolynomial.weightedHomogeneousSubmodule k d n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg k d hd n)
  exact Module.Finite.map _ _

/-- Under a bijective positive-degree polynomial presentation of `A`, every descended piece
`quotientPiece 𝒜 I n` modulo a two-sided ideal `I` is finite-dimensional over `k`. -/
theorem moduleFinite_quotientPiece_of_bijective_aeval {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (I : Ideal A) (n : ℕ) :
    Module.Finite k (quotientPiece 𝒜 I n) := by
  have := moduleFinite_piece_of_bijective_aeval 𝒜 hf hbij hd n
  exact finite_quotientPiece 𝒜 I n

/-- **Formal power series Hilbert identity for homogeneous regular quotients.** If `A` has a
bijective polynomial presentation on `p` homogeneous generators `f i ∈ 𝒜 (d i)` of positive
degrees `d i ≠ 0` and `fs : List (A × ℕ)` is a homogeneous weakly regular sequence in `A`, then
in `PowerSeries ℤ`,
`(∑ n, finrank (A / I)_n X^n) * ∏ i, (1 - X ^ d i) = ∏_{q ∈ fs} (1 - X ^ q.2)`. -/
theorem mk_finrank_quotientPiece_mul_prod_one_sub_X_pow {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst)) :
    PowerSeries.mk
        (fun n ↦ (Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) : ℤ)) *
      ∏ i : Fin p, (1 - PowerSeries.X ^ d i) =
      (fs.map fun q ↦ (1 - PowerSeries.X ^ q.2 : PowerSeries ℤ)).prod := by
  have : ∀ n, Module.Finite k (𝒜 n) := moduleFinite_piece_of_bijective_aeval 𝒜 hf hbij hd
  rw [mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) 𝒜 fs hhom hreg,
    mul_right_comm, mk_finrank_mul_prod_one_sub_X_pow 𝒜 ℤ hf hbij hd, one_mul]

private theorem finrank_piece_zero_of_bijective_aeval {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) : Module.finrank k (𝒜 0) = 1 := by
  rw [finrank_eq_natCard_weight 𝒜 hf hbij 0]
  have : Unique {e : Fin p →₀ ℕ // Finsupp.weight d e = 0} :=
    { default := ⟨0, map_zero _⟩
      uniq := fun ⟨e, he⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        by_contra hi
        have hle : d i ≤ Finsupp.weight d e := Finsupp.le_weight_of_ne_zero' d hi
        have hdi := hd i; omega }
  exact Nat.card_unique

private theorem finrank_quotientPiece_zero_of_pos_degrees {fs : List (A × ℕ)}
    (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2) (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) 0) =
      Module.finrank k (𝒜 0) := by
  induction fs with
  | nil => rw [List.map_nil, Ideal.ofList_nil, finrank_quotientPiece_bot]
  | cons q fs ih =>
    have hq_mem : q.1 ∈ 𝒜 q.2 := hhom q List.mem_cons_self
    have hq_pos : 0 < q.2 := Nat.pos_of_ne_zero (hfs_pos q List.mem_cons_self)
    have hhom' : ∀ r ∈ fs, r.1 ∈ 𝒜 r.2 := fun r hr ↦ hhom r (List.mem_cons_of_mem q hr)
    have hpos' : ∀ r ∈ fs, r.2 ≠ 0 := fun r hr ↦ hfs_pos r (List.mem_cons_of_mem q hr)
    let I := Ideal.ofList (fs.map Prod.fst)
    let := gradedAlgebraQuotientPiece 𝒜 I (isHomogeneous_ofList 𝒜 hhom')
    have hq' : Ideal.Quotient.mk I q.1 ∈ quotientPiece 𝒜 I q.2 := mk_mem_quotientPiece 𝒜 I hq_mem
    have hstep := finrank_quotientPiece_span_singleton_of_lt (quotientPiece 𝒜 I) hq' hq_pos
    have hmap := map_quotientPiece_quotientPiece 𝒜 I (Ideal.span {q.1}) 0
    let e := (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.span {q.1})).toLinearEquiv
    have hdim := (e.finrank_map_eq _).symm.trans (congrArg
      (fun m : Submodule k (A ⧸ (I ⊔ Ideal.span {q.1})) ↦ Module.finrank k m) hmap)
    rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.mkₐ_eq_mk] at hdim
    have hsup : Ideal.ofList ((q :: fs).map Prod.fst) = I ⊔ Ideal.span {q.1} := by
      rw [List.map_cons, Ideal.ofList_cons, sup_comm]
    rw [hsup, ← hdim, hstep, ih hhom' hpos']

/-- When `A` is presented by positive-degree polynomial generators and `fs` consists of
positive-degree homogeneous relations, the degree-zero quotient piece `(A / I)_0` has dimension `1`
over `k`. -/
theorem finrank_quotientPiece_zero_eq_one {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) {fs : List (A × ℕ)}
    (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2) (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0) :
    Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) 0) = 1 := by
  rw [finrank_quotientPiece_zero_of_pos_degrees 𝒜 hhom hfs_pos,
    finrank_piece_zero_of_bijective_aeval 𝒜 hf hbij hd]

/-- Under `HasFiniteGradedDim`, the constant coefficient of the Hilbert–Poincaré polynomial of a
positive-degree homogeneous quotient of a positive-degree polynomial algebra equals `1`. -/
theorem coeff_zero_hilbertPoincarePoly_quotientPiece {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) {fs : List (A × ℕ)}
    (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2) (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    (hilbertPoincarePoly k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)).coeff 0 = 1 := by
  rw [coeff_hilbertPoincarePoly hfin 0,
    finrank_quotientPiece_zero_eq_one 𝒜 hf hbij hd hhom hfs_pos, Nat.cast_one]

/-- Under `HasFiniteGradedDim`, evaluating the Hilbert–Poincaré polynomial of a positive-degree
homogeneous quotient at `1` yields at least `1`. -/
theorem one_le_eval_one_hilbertPoincarePoly_quotientPiece {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) {fs : List (A × ℕ)}
    (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2) (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    1 ≤ (hilbertPoincarePoly k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)).eval 1 :=
  one_le_eval_one_of_coeff_nonneg
    (fun n ↦ by rw [coeff_hilbertPoincarePoly hfin n]; exact Nat.cast_nonneg _)
    (coeff_zero_hilbertPoincarePoly_quotientPiece 𝒜 hf hbij hd hhom hfs_pos hfin)

/-- **Polynomial Hilbert–Poincaré identity for Artinian complete-intersection quotients.** When
`quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst))` has finite graded dimension over `k`, lifting
along `Polynomial ℤ ↪ PowerSeries ℤ` gives
`hilbertPoincarePoly k (quotientPiece 𝒜 I) * ∏ i, (1 - X ^ d i) = ∏_{q ∈ fs} (1 - X ^ q.2)` in
`Polynomial ℤ`. -/
theorem hilbertPoincarePoly_quotientPiece_mul_prod_one_sub_X_pow {p : ℕ}
    {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst))
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    hilbertPoincarePoly k (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) *
      ∏ i : Fin p, (1 - Polynomial.X ^ d i) =
      (fs.map fun q ↦ (1 - Polynomial.X ^ q.2 : Polynomial ℤ)).prod := by
  apply Polynomial.coe_injective ℤ
  have hcoe :
      ((hilbertPoincarePoly k
        (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) : Polynomial ℤ) :
        PowerSeries ℤ) =
      PowerSeries.mk fun n ↦
        (Module.finrank k (quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) : ℤ) := by
    ext n; rw [Polynomial.coeff_coe, coeff_hilbertPoincarePoly hfin, PowerSeries.coeff_mk]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_prod]
  simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, hcoe, coe_list_prod_one_sub_X_pow]
  exact mk_finrank_quotientPiece_mul_prod_one_sub_X_pow 𝒜 hf hbij hd fs hhom hreg

private theorem complete_intersection_quotient_package {p : ℕ}
    {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst))
    (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    fs.length = p ∧
      hilbertPoincarePoly k (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) *
        ∏ i : Fin p, Polynomial.geomSumPoly (d i) =
        (fs.map fun q ↦ Polynomial.geomSumPoly q.2).prod ∧
      (hilbertPoincarePoly k
        (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)).eval 1 *
        ∏ i : Fin p, (d i : ℤ) =
        (fs.map fun q ↦ (q.2 : ℤ)).prod := by
  have hge1 := one_le_eval_one_hilbertPoincarePoly_quotientPiece 𝒜 hf hbij hd hhom hfs_pos hfin
  have hpoly := hilbertPoincarePoly_quotientPiece_mul_prod_one_sub_X_pow 𝒜 hf hbij hd fs hhom
    hreg hfin
  let ds := List.ofFn d
  let es := fs.map Prod.snd
  have hds : ∀ x ∈ ds, x ≠ 0 := fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hd i
  have hes : ∀ y ∈ es, y ≠ 0 := fun y hy ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact hfs_pos q hq
  have hlist :
      hilbertPoincarePoly k (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) *
        (ds.map fun x ↦ (1 - Polynomial.X ^ x : Polynomial ℤ)).prod =
      (es.map fun y ↦ (1 - Polynomial.X ^ y : Polynomial ℤ)).prod := by
    simpa [ds, es, List.map_ofFn, Fin.prod_ofFn, List.map_map, Function.comp_def] using hpoly
  obtain ⟨hlen, hgeom, hprod⟩ :=
    Polynomial.length_eq_of_mul_prod_one_sub_X_pow_eq (by omega) hds hes hlist
  refine ⟨by simpa [ds, es] using hlen, ?_, ?_⟩
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn, List.map_map, Function.comp_def] using hgeom
  · simpa [ds, es, List.map_ofFn, Fin.prod_ofFn, List.map_map, Function.comp_def] using hprod

/-- **Artinian complete-intersection relation count ($r = p$).** If the quotient of a polynomial
algebra on `p` positive-degree homogeneous generators by a homogeneous weakly regular sequence `fs`
of positive degrees has finite graded dimension over `k`, then `fs.length = p`. -/
theorem length_eq_of_hasFiniteGradedDim_quotientPiece {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst))
    (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    fs.length = p :=
  (complete_intersection_quotient_package 𝒜 hf hbij hd fs hhom hreg hfs_pos hfin).1

/-- **Cancelled geometric-sum polynomial identity for Artinian complete intersections.** -/
theorem hilbertPoincarePoly_quotientPiece_mul_geomSumPoly {p : ℕ} {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst))
    (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    hilbertPoincarePoly k (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n) *
      ∏ i : Fin p, Polynomial.geomSumPoly (d i) =
      (fs.map fun q ↦ Polynomial.geomSumPoly q.2).prod :=
  (complete_intersection_quotient_package 𝒜 hf hbij hd fs hhom hreg hfs_pos hfin).2.1

/-- **Total-dimension product formula for Artinian complete intersections:**
`P_{A/I}(1) * ∏ i, d_i = ∏_{q ∈ fs} q.2`. -/
theorem eval_one_hilbertPoincarePoly_quotientPiece_mul_prod {p : ℕ}
    {f : Fin p → A} {d : Fin p → ℕ}
    (hf : ∀ i, f i ∈ 𝒜 (d i)) (hbij : Function.Bijective (MvPolynomial.aeval (R := k) f))
    (hd : ∀ i, d i ≠ 0) (fs : List (A × ℕ)) (hhom : ∀ q ∈ fs, q.1 ∈ 𝒜 q.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst))
    (hfs_pos : ∀ q ∈ fs, q.2 ≠ 0)
    (hfin : HasFiniteGradedDim k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)) :
    (hilbertPoincarePoly k
      (fun n ↦ quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst)) n)).eval 1 *
      ∏ i : Fin p, (d i : ℤ) =
      (fs.map fun q ↦ (q.2 : ℤ)).prod :=
  (complete_intersection_quotient_package 𝒜 hf hbij hd fs hhom hreg hfs_pos hfin).2.2

end CompleteIntersectionHilbert

end TauCeti.GradedAlgebra

namespace TauCeti

/-! ### Halperin's parity and Euler characteristic theorem -/

section HalperinTheorem

private theorem prod_one_sub_X_pow_two_ne_zero {p : ℕ} (a : Fin p → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i) : Polynomial ℤ)) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Polynomial.eval_prod, Polynomial.eval_zero] at h0
  have h1 : (∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i) : Polynomial ℤ).eval 0) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hai : 2 * a i ≠ 0 := by have := ha i; omega
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow hai, sub_zero]
  rw [h1] at h0; exact one_ne_zero h0

private theorem comp_neg_X_prod_even {p : ℕ} (a : Fin p → ℕ) :
    (∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i) : Polynomial ℤ)).comp (-Polynomial.X) =
      ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i) : Polynomial ℤ) := by
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
    pow_mul, neg_sq, ← pow_mul]

/-- If `P₀ * ∏ i, (1 - X ^ (2 * a i)) = ∏ j, (1 - X ^ (2 * b j))` with `1 ≤ a i`, then `P₀` is
invariant under `X ↦ -X`. -/
theorem comp_neg_X_eq_self_of_even_relations {P₀ : Polynomial ℤ} {p r : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    P₀.comp (-Polynomial.X) = P₀ := by
  have hc := congrArg (fun q : Polynomial ℤ ↦ q.comp (-Polynomial.X)) hrel
  rw [Polynomial.mul_comp, comp_neg_X_prod_even, comp_neg_X_prod_even, ← hrel] at hc
  exact mul_right_cancel₀ (prod_one_sub_X_pow_two_ne_zero a ha) hc

private theorem coeff_comp_neg_X (P₀ : Polynomial ℤ) (n : ℕ) :
    (P₀.comp (-Polynomial.X)).coeff n = (-1 : ℤ) ^ n * P₀.coeff n := by
  induction P₀ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, mul_add]
  | monomial k c =>
    have hneg : (-Polynomial.X : Polynomial ℤ) ^ k =
        Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ k := by
      have hx : (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1 : ℤ) * Polynomial.X := by simp
      rw [hx, mul_pow, ← map_pow]
    rw [Polynomial.monomial_comp, hneg, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · have hnk : n ≠ k := Ne.symm hkn; simp [hnk]

/-- Every odd-degree coefficient of an even polynomial `P₀.comp (-X) = P₀` in `ℤ[X]` vanishes. -/
theorem coeff_odd_eq_zero_of_comp_neg_X_eq_self {P₀ : Polynomial ℤ}
    (heven : P₀.comp (-Polynomial.X) = P₀) (m : ℕ) :
    P₀.coeff (2 * m + 1) = 0 := by
  have h := congrArg (fun q : Polynomial ℤ ↦ q.coeff (2 * m + 1)) heven
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [coeff_comp_neg_X, hodd.neg_one_pow] at h; omega

/-- Any polynomial `P₀` invariant under `X ↦ -X` satisfies `P₀.eval (-1) = P₀.eval 1`. -/
theorem eval_neg_one_eq_eval_one_of_comp_neg_X_eq_self {P₀ : Polynomial ℤ}
    (heven : P₀.comp (-Polynomial.X) = P₀) :
    P₀.eval (-1) = P₀.eval 1 := by
  simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval 1) heven

/-- **Halperin's Theorem, Part 1 (even-degree concentration of the base quotient).** If `P₀ ∈ ℤ[X]`
has non-negative coefficients with `P₀.coeff 0 = 1`, and positive integer weights `a : Fin p → ℕ`,
`b : Fin r → ℕ` satisfy `P₀ * ∏ i, (1 - X ^ (2 * a i)) = ∏ j, (1 - X ^ (2 * b j))`, then `r = p`,
`P₀.comp (-X) = P₀`, all odd-degree coefficients of `P₀` vanish, `P₀.eval (-1) = P₀.eval 1 ≥ 1`,
and `P₀.eval 1 * ∏ i, a i = ∏ j, b j`. -/
theorem halperin_base_even_concentration {P₀ : Polynomial ℤ} {p r : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    r = p ∧
      P₀.comp (-Polynomial.X) = P₀ ∧
      (∀ m, P₀.coeff (2 * m + 1) = 0) ∧
      P₀.eval (-1) = P₀.eval 1 ∧
      1 ≤ P₀.eval 1 ∧
      P₀.eval 1 * ∏ i : Fin p, (a i : ℤ) = ∏ j : Fin r, (b j : ℤ) := by
  have hge1 : 1 ≤ P₀.eval 1 := one_le_eval_one_of_coeff_nonneg hnonneg h0
  have ha2 : ∀ i, 2 * a i ≠ 0 := fun i ↦ by have := ha i; omega
  have hb2 : ∀ j, 2 * b j ≠ 0 := fun j ↦ by have := hb j; omega
  obtain ⟨hrp, _, hprod2⟩ :=
    Polynomial.card_eq_of_mul_prod_one_sub_X_pow_eq (by omega) ha2 hb2 hrel
  have heven := comp_neg_X_eq_self_of_even_relations ha hrel
  have hodd := fun m ↦ coeff_odd_eq_zero_of_comp_neg_X_eq_self heven m
  have hev_eq := eval_neg_one_eq_eval_one_of_comp_neg_X_eq_self heven
  have hprod : P₀.eval 1 * ∏ i : Fin p, (a i : ℤ) = ∏ j : Fin r, (b j : ℤ) := by
    subst hrp
    have hcast (g : Fin r → ℕ) : (∏ i : Fin r, ((2 * g i : ℕ) : ℤ)) =
        (2 : ℤ) ^ r * ∏ i : Fin r, (g i : ℤ) := by
      simp_rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul : (2 : ℤ) ^ r * (P₀.eval 1 * ∏ i : Fin r, (a i : ℤ)) =
        (2 : ℤ) ^ r * ∏ j : Fin r, (b j : ℤ) := by
      calc (2 : ℤ) ^ r * (P₀.eval 1 * ∏ i : Fin r, (a i : ℤ))
        _ = P₀.eval 1 * ((2 : ℤ) ^ r * ∏ i : Fin r, (a i : ℤ)) := by ring
        _ = P₀.eval 1 * ∏ i : Fin r, ((2 * a i : ℕ) : ℤ) := by rw [← hcast a]
        _ = ∏ j : Fin r, ((2 * b j : ℕ) : ℤ) := hprod2
        _ = (2 : ℤ) ^ r * ∏ j : Fin r, (b j : ℤ) := hcast b
    exact mul_left_cancel₀ (pow_ne_zero r (by norm_num)) hmul
  exact ⟨hrp, heven, hodd, hev_eq, hge1, hprod⟩

private theorem eval_prod_odd_at_neg_one {k : ℕ} (c : Fin k → ℕ) :
    (∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1) : Polynomial ℤ)).eval (-1) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hk⟩ : Fin k)) ?_
    have hodd : Odd (2 * c ⟨0, Nat.pos_of_ne_zero hk⟩ + 1) := ⟨_, rfl⟩
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      hodd.neg_one_pow]; ring

private theorem eval_prod_odd_at_one {k : ℕ} (c : Fin k → ℕ) :
    (∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1) : Polynomial ℤ)).eval 1 = (2 : ℤ) ^ k := by
  rw [Polynomial.eval_prod]
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin k)),
      (1 + Polynomial.X ^ (2 * c l + 1) : Polynomial ℤ).eval 1 = (2 : ℤ) := fun l _ ↦ by
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Halperin's Theorem, Part 2 (parity and Euler characteristic inequalities).** Under the
hypotheses of Halperin's theorem, setting `P = P₀ * ∏ l : Fin k, (1 + X ^ (2 * c l + 1))` gives
`p ≤ r + k`, homotopy Euler characteristic `(p : ℤ) - ((r + k : ℕ) : ℤ) = -(k : ℤ) ≤ 0`, explicit
Euler evaluation `P.eval (-1) = if k = 0 then P₀.eval 1 else 0`, and `0 ≤ P.eval (-1)`. -/
theorem halperin_parity_and_euler_inequalities {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    p ≤ r + k ∧
      (p : ℤ) - ((r + k : ℕ) : ℤ) = -(k : ℤ) ∧
      (p : ℤ) - ((r + k : ℕ) : ℤ) ≤ 0 ∧
      (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) =
        (if k = 0 then P₀.eval 1 else 0) ∧
      0 ≤ (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) := by
  obtain ⟨hrp, _, _, hev_eq, hge1, _⟩ := halperin_base_even_concentration hnonneg h0 ha hb hrel
  have hev_P : (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) =
      if k = 0 then P₀.eval 1 else 0 := by
    rw [Polynomial.eval_mul, hev_eq, eval_prod_odd_at_neg_one]; split_ifs <;> ring
  refine ⟨by omega, by omega, by omega, hev_P, ?_⟩
  rw [hev_P]; split_ifs <;> omega

/-- **Halperin's Theorem, Part 3 (`List.TFAE` for positive Euler characteristic).** For
`P = P₀ * ∏ l : Fin k, (1 + X ^ (2 * c l + 1))`, the conditions `0 < P.eval (-1)`,
`P.eval (-1) ≠ 0`, `(p : ℤ) - ((r + k : ℕ) : ℤ) = 0`, `p = r + k`, and `k = 0` are all
equivalent. -/
theorem halperin_pos_euler_tfae {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    [0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1),
      (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) ≠ 0,
      (p : ℤ) - ((r + k : ℕ) : ℤ) = 0, p = r + k, k = 0].TFAE := by
  obtain ⟨hrp, _, _, _, hge1, _⟩ := halperin_base_even_concentration hnonneg h0 ha hb hrel
  have hev := (halperin_parity_and_euler_inequalities c hnonneg h0 ha hb hrel).2.2.2.1
  tfae_have 1 → 2 := ne_of_gt
  tfae_have 2 → 5 := fun hne ↦ by
    by_contra hk; rw [hev, ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hne; exact hne rfl
  tfae_have 5 → 4 := fun hk ↦ by omega
  tfae_have 4 → 3 := fun hpq ↦ by omega
  tfae_have 3 → 1 := fun hchi ↦ by
    have hk : k = 0 := by omega
    rw [hev, ite_eq_left_iff.mpr fun h ↦ absurd hk h]; omega
  tfae_finish

/-- Pairwise equivalence `0 < P.eval (-1) ↔ k = 0` in Halperin's theorem. -/
theorem halperin_pos_euler_iff_eq_zero {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) ↔ k = 0 :=
  (halperin_pos_euler_tfae c hnonneg h0 ha hb hrel).out 1 5

/-- Pairwise equivalence `0 < P.eval (-1) ↔ (p : ℤ) - ((r + k : ℕ) : ℤ) = 0` in Halperin's
theorem. -/
theorem halperin_pos_euler_iff_homotopy_euler_eq_zero {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) ↔
      (p : ℤ) - ((r + k : ℕ) : ℤ) = 0 :=
  (halperin_pos_euler_tfae c hnonneg h0 ha hb hrel).out 1 3

/-- **Halperin's Theorem, Part 4 (`List.TFAE` for vanishing Euler characteristic).** For
`P = P₀ * ∏ l : Fin k, (1 + X ^ (2 * c l + 1))`, the conditions `P.eval (-1) = 0`,
`(p : ℤ) - ((r + k : ℕ) : ℤ) < 0`, `p < r + k`, and `1 ≤ k` are all equivalent. -/
theorem halperin_zero_euler_tfae {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    [(P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) = 0,
      (p : ℤ) - ((r + k : ℕ) : ℤ) < 0, p < r + k, 1 ≤ k].TFAE := by
  obtain ⟨hrp, _, _, _, hge1, _⟩ := halperin_base_even_concentration hnonneg h0 ha hb hrel
  have hev := (halperin_parity_and_euler_inequalities c hnonneg h0 ha hb hrel).2.2.2.1
  tfae_have 1 → 4 := fun hz ↦ by
    by_contra hk
    have hk0 : k = 0 := by omega
    rw [hev, ite_eq_left_iff.mpr fun h ↦ absurd hk0 h] at hz; omega
  tfae_have 4 → 3 := fun hk ↦ by omega
  tfae_have 3 → 2 := fun hlt ↦ by omega
  tfae_have 2 → 1 := fun hneg ↦ by
    have hk : k ≠ 0 := by omega
    rw [hev, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  tfae_finish

/-- Pairwise equivalence `P.eval (-1) = 0 ↔ 1 ≤ k` in Halperin's theorem. -/
theorem halperin_zero_euler_iff_one_le {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) = 0 ↔ 1 ≤ k :=
  (halperin_zero_euler_tfae c hnonneg h0 ha hb hrel).out 1 4

/-- Pairwise equivalence `P.eval (-1) = 0 ↔ (p : ℤ) - ((r + k : ℕ) : ℤ) < 0` in Halperin's
theorem. -/
theorem halperin_zero_euler_iff_homotopy_euler_lt_zero {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j))) :
    (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) = 0 ↔
      (p : ℤ) - ((r + k : ℕ) : ℤ) < 0 :=
  (halperin_zero_euler_tfae c hnonneg h0 ha hb hrel).out 1 2

/-- If `a : Fin p → ℕ` has positive entries and `e : Fin p ≃ Fin r` matches each `a i` with a
strictly larger `b (e i)`, then `∏ i, a i < ∏ j, b j` whenever `1 ≤ p`. -/
theorem prod_lt_prod_of_forall_lt_equiv {p r : ℕ} {a : Fin p → ℕ} {b : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) (e : Fin p ≃ Fin r) (hlt : ∀ i, a i < b (e i)) (hp : 1 ≤ p) :
    ∏ i : Fin p, a i < ∏ j : Fin r, b j := by
  rw [← e.prod_comp b]
  exact Finset.prod_lt_prod₀ (fun i _ ↦ ha i) (fun i _ ↦ (hlt i).le)
    ⟨⟨0, hp⟩, Finset.mem_univ _, hlt ⟨0, hp⟩⟩

/-- **Halperin's Theorem, Part 5 (rational Whitehead–Serre acyclicity).** Under the hypotheses of
Halperin's theorem together with the decomposability degree inequality
`1 ≤ p → ∏ i, a i < ∏ j, b j`, the total cohomological dimension `P.eval 1` equals `1` if and only
if `p = 0` and `r + k = 0`. -/
theorem halperin_eval_one_eq_one_iff {P₀ : Polynomial ℤ} {p r k : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j)))
    (hdec : 1 ≤ p → ∏ i : Fin p, a i < ∏ j : Fin r, b j) :
    (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval 1 = 1 ↔
      p = 0 ∧ r + k = 0 := by
  obtain ⟨hrp, _, _, _, hge1, hprod⟩ := halperin_base_even_concentration hnonneg h0 ha hb hrel
  constructor
  · intro hev1
    rw [Polynomial.eval_mul, eval_prod_odd_at_one] at hev1
    have hk0 : k = 0 := by
      rcases eq_or_ne k 0 with hk0 | hkne
      · exact hk0
      · have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k :=
          (pow_one (2 : ℤ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
        have hmul : (2 : ℤ) ≤ P₀.eval 1 * (2 : ℤ) ^ k := by nlinarith
        omega
    subst hk0; rw [pow_zero, mul_one] at hev1; rw [hev1, one_mul] at hprod
    have hnat_prod : ∏ i : Fin p, a i = ∏ j : Fin r, b j := by exact_mod_cast hprod
    have hp0 : p = 0 := by by_contra hp_ne; have := hdec (by omega); omega
    exact ⟨hp0, by omega⟩
  · rintro ⟨hp0, hrk0⟩
    have hr0 : r = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hp0; subst hr0; subst hk0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hrel ⊢
    rw [hrel, Polynomial.eval_one]

end HalperinTheorem

/-! ### Standard examples: spheres, complex projective spaces, and finite products -/

section StandardExamples

/-- Hilbert–Poincaré polynomial `1 + X ^ (2 * m + 1) ∈ ℤ[X]` of an odd sphere `S ^ (2 * m + 1)`. -/
noncomputable def oddSpherePoincarePoly (m : ℕ) : Polynomial ℤ :=
  1 + Polynomial.X ^ (2 * m + 1)

/-- Definitional expansion of `TauCeti.oddSpherePoincarePoly`. -/
theorem oddSpherePoincarePoly_def (m : ℕ) :
    oddSpherePoincarePoly m = 1 + Polynomial.X ^ (2 * m + 1) := rfl

/-- Evaluating `oddSpherePoincarePoly m` at `-1` yields the Euler characteristic `0`. -/
@[simp, grind =] theorem eval_neg_one_oddSpherePoincarePoly (m : ℕ) :
    (oddSpherePoincarePoly m).eval (-1) = 0 := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [oddSpherePoincarePoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, hodd.neg_one_pow]; ring

/-- Evaluating `oddSpherePoincarePoly m` at `1` yields the total Betti dimension `2`. -/
@[simp, grind =] theorem eval_one_oddSpherePoincarePoly (m : ℕ) :
    (oddSpherePoincarePoly m).eval 1 = 2 := by
  rw [oddSpherePoincarePoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow]; norm_num

/-- **Halperin invariants of an odd sphere $S^{2m+1}$ ($m \ge 0$):** $p = 0$, $r = 0$, $k = 1$,
$q = 1$, $P(t) = 1 + t^{2m+1}$, $\chi = 0$, and $\chi_\pi = -1$. -/
theorem halperin_oddSphere (m : ℕ) :
    ((1 : Polynomial ℤ) * ∏ l : Fin 1, (1 + Polynomial.X ^ (2 * (fun _ ↦ m) l + 1))) =
        oddSpherePoincarePoly m ∧
      (oddSpherePoincarePoly m).eval (-1) = 0 ∧
      ((0 : ℕ) : ℤ) - (((0 + 1 : ℕ) : ℤ)) = -1 := by
  refine ⟨?_, eval_neg_one_oddSpherePoincarePoly m, by norm_num⟩
  rw [Fin.prod_univ_one, one_mul, oddSpherePoincarePoly_def]

/-- Hilbert–Poincaré polynomial `1 + X ^ (2 * m) ∈ ℤ[X]` of an even sphere `S ^ (2 * m)`. -/
noncomputable def evenSpherePoincarePoly (m : ℕ) : Polynomial ℤ :=
  1 + Polynomial.X ^ (2 * m)

/-- Definitional expansion of `TauCeti.evenSpherePoincarePoly`. -/
theorem evenSpherePoincarePoly_def (m : ℕ) :
    evenSpherePoincarePoly m = 1 + Polynomial.X ^ (2 * m) := rfl

/-- Complete-intersection polynomial identity
`(1 + X ^ (2 * m)) * (1 - X ^ (2 * m)) = 1 - X ^ (4 * m)` for the even sphere `S ^ (2 * m)`. -/
theorem evenSpherePoincarePoly_mul_one_sub (m : ℕ) :
    evenSpherePoincarePoly m * (1 - Polynomial.X ^ (2 * m)) = 1 - Polynomial.X ^ (4 * m) := by
  rw [evenSpherePoincarePoly_def]
  have hpow : (Polynomial.X : Polynomial ℤ) ^ (2 * m) * Polynomial.X ^ (2 * m) =
      Polynomial.X ^ (4 * m) := by rw [← pow_add]; congr 1; omega
  calc ((1 : Polynomial ℤ) + Polynomial.X ^ (2 * m)) * (1 - Polynomial.X ^ (2 * m))
    _ = 1 - Polynomial.X ^ (2 * m) * Polynomial.X ^ (2 * m) := by ring
    _ = 1 - Polynomial.X ^ (4 * m) := by rw [hpow]

/-- Evaluating `evenSpherePoincarePoly m` at `-1` yields the Euler characteristic `2`. -/
@[simp, grind =] theorem eval_neg_one_evenSpherePoincarePoly (m : ℕ) :
    (evenSpherePoincarePoly m).eval (-1) = 2 := by
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [evenSpherePoincarePoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, hev.neg_one_pow]; norm_num

/-- Evaluating `evenSpherePoincarePoly m` at `1` yields the total Betti dimension `2`. -/
@[simp, grind =] theorem eval_one_evenSpherePoincarePoly (m : ℕ) :
    (evenSpherePoincarePoly m).eval 1 = 2 := by
  rw [evenSpherePoincarePoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow]; norm_num

/-- **Halperin invariants of an even sphere $S^{2m}$ ($m \ge 1$):** $p = 1$ (degree $2m$), $r = 1$
(relation degree $4m$), $k = 0$, $P_0(t) = 1 + t^{2m}$, $\chi = 2 > 0$, and $\chi_\pi = 0$. -/
theorem halperin_evenSphere {m : ℕ} (hm : 1 ≤ m) :
    (∀ n, 0 ≤ (evenSpherePoincarePoly m).coeff n) ∧
      (evenSpherePoincarePoly m).coeff 0 = 1 ∧
      evenSpherePoincarePoly m *
          ∏ i : Fin 1, (1 - Polynomial.X ^ (2 * (fun _ : Fin 1 ↦ m) i)) =
        ∏ j : Fin 1, (1 - Polynomial.X ^ (2 * (fun _ : Fin 1 ↦ 2 * m) j)) ∧
      (evenSpherePoincarePoly m).eval (-1) = 2 ∧
      0 < (evenSpherePoincarePoly m).eval (-1) ∧
      ((1 : ℕ) : ℤ) - (((1 + 0 : ℕ) : ℤ)) = 0 := by
  have h2m : 2 * m ≠ 0 := by omega
  refine ⟨fun n ↦ ?_, ?_, ?_, eval_neg_one_evenSpherePoincarePoly m, ?_, by norm_num⟩
  · rw [evenSpherePoincarePoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]; split_ifs <;> omega
  · rw [evenSpherePoincarePoly_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm h2m, add_zero]
  · rw [Fin.prod_univ_one, Fin.prod_univ_one, evenSpherePoincarePoly_mul_one_sub]
    have h4 : 4 * m = 2 * (2 * m) := by omega
    rw [h4]
  · rw [eval_neg_one_evenSpherePoincarePoly]; norm_num

/-- Hilbert–Poincaré polynomial $\sum_{s = 0}^n X^{2s} \in \mathbb{Z}[X]$ of complex projective
space $\mathbb{CP}^n$. -/
noncomputable def complexProjPoincarePoly (n : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range (n + 1), Polynomial.X ^ (2 * s)

/-- Definitional expansion of `TauCeti.complexProjPoincarePoly`. -/
theorem complexProjPoincarePoly_def (n : ℕ) :
    complexProjPoincarePoly n = ∑ s ∈ Finset.range (n + 1), Polynomial.X ^ (2 * s) := rfl

/-- Complete-intersection polynomial identity
`complexProjPoincarePoly n * (1 - X ^ 2) = 1 - X ^ (2 * (n + 1))` for $\mathbb{CP}^n$. -/
theorem complexProjPoincarePoly_mul_one_sub_X_sq (n : ℕ) :
    complexProjPoincarePoly n * (1 - Polynomial.X ^ 2) = 1 - Polynomial.X ^ (2 * (n + 1)) := by
  rw [complexProjPoincarePoly_def, mul_comm]
  have hsum : (∑ s ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ (2 * s)) =
      ∑ s ∈ Finset.range (n + 1), (Polynomial.X ^ 2) ^ s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [← pow_mul]
  rw [hsum, mul_neg_geom_sum, ← pow_mul]

/-- Evaluating `complexProjPoincarePoly n` at `-1` yields the Euler characteristic `n + 1`. -/
@[simp, grind =] theorem eval_neg_one_complexProjPoincarePoly (n : ℕ) :
    (complexProjPoincarePoly n).eval (-1) = (n : ℤ) + 1 := by
  rw [complexProjPoincarePoly_def, Polynomial.eval_finsetSum]
  have hterm : ∀ s ∈ Finset.range (n + 1),
      ((Polynomial.X : Polynomial ℤ) ^ (2 * s)).eval (-1) = 1 := fun s _ ↦ by
    have hev : Even (2 * s) := ⟨s, by omega⟩
    rw [Polynomial.eval_pow, Polynomial.eval_X, hev.neg_one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]

/-- Evaluating `complexProjPoincarePoly n` at `1` yields the total Betti dimension `n + 1`. -/
@[simp, grind =] theorem eval_one_complexProjPoincarePoly (n : ℕ) :
    (complexProjPoincarePoly n).eval 1 = (n : ℤ) + 1 := by
  rw [complexProjPoincarePoly_def, Polynomial.eval_finsetSum]; simp

/-- **Halperin invariants of complex projective space $\mathbb{CP}^n$ ($n \ge 1$):** $p = 1$
(degree $2$), $r = 1$ (relation degree $2n + 2$), $k = 0$, $P_0(t) = \sum_{s = 0}^n t^{2s}$,
$\chi = n + 1 > 0$, and $\chi_\pi = 0$. -/
theorem halperin_complexProj {n : ℕ} (hn : 1 ≤ n) :
    (∀ m, 0 ≤ (complexProjPoincarePoly n).coeff m) ∧
      (complexProjPoincarePoly n).coeff 0 = 1 ∧
      complexProjPoincarePoly n *
          ∏ i : Fin 1, (1 - Polynomial.X ^ (2 * (fun _ : Fin 1 ↦ 1) i)) =
        ∏ j : Fin 1, (1 - Polynomial.X ^ (2 * (fun _ : Fin 1 ↦ n + 1) j)) ∧
      (complexProjPoincarePoly n).eval (-1) = (n : ℤ) + 1 ∧
      2 ≤ (complexProjPoincarePoly n).eval (-1) ∧
      ((1 : ℕ) : ℤ) - (((1 + 0 : ℕ) : ℤ)) = 0 := by
  refine ⟨fun m ↦ ?_, ?_, ?_, eval_neg_one_complexProjPoincarePoly n, ?_, by norm_num⟩
  · rw [complexProjPoincarePoly_def, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rw [Polynomial.coeff_X_pow]; split_ifs <;> omega
  · rw [complexProjPoincarePoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0; rw [Polynomial.coeff_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    · simp
  · rw [Fin.prod_univ_one, Fin.prod_univ_one]
    simpa using complexProjPoincarePoly_mul_one_sub_X_sq n
  · rw [eval_neg_one_complexProjPoincarePoly]; omega

/-- **Finite product invariance of Halperin's inequalities and positive Euler equivalences.** Given
`m` factors with generator counts `(p s, q s)` and Euler characteristics `χ s` satisfying
`p s ≤ q s`, `0 ≤ χ s`, and `0 < χ s ↔ p s = q s`, the product satisfies `∑ s, p s ≤ ∑ s, q s`,
homotopy Euler inequality `∑ s, ((p s : ℤ) - (q s : ℤ)) ≤ 0`, `0 ≤ ∏ s, χ s`, and the `List.TFAE`
equivalence of `0 < ∏ s, χ s`, `∀ s, 0 < χ s`, `∀ s, p s = q s`, `∑ s, p s = ∑ s, q s`, and
`∑ s, ((p s : ℤ) - (q s : ℤ)) = 0`. -/
theorem halperin_prod_euler_tfae {m : ℕ} {p q : Fin m → ℕ} {χ : Fin m → ℤ}
    (hpq : ∀ s, p s ≤ q s) (hχ : ∀ s, 0 ≤ χ s)
    (heq : ∀ s, 0 < χ s ↔ p s = q s) :
    (∑ s : Fin m, p s ≤ ∑ s : Fin m, q s) ∧
      (∑ s : Fin m, ((p s : ℤ) - (q s : ℤ)) ≤ 0) ∧
      (0 ≤ ∏ s : Fin m, χ s) ∧
      [0 < ∏ s : Fin m, χ s, ∀ s : Fin m, 0 < χ s, ∀ s : Fin m, p s = q s,
        ∑ s : Fin m, p s = ∑ s : Fin m, q s,
        ∑ s : Fin m, ((p s : ℤ) - (q s : ℤ)) = 0].TFAE := by
  refine ⟨Finset.sum_le_sum fun s _ ↦ hpq s,
    Finset.sum_nonpos fun s _ ↦ by have := hpq s; omega,
    Finset.prod_nonneg fun s _ ↦ hχ s, ?_⟩
  tfae_have 1 → 2 := fun hpos s ↦ by
    by_contra hs
    have hs0 : χ s = 0 := le_antisymm (not_lt.mp hs) (hχ s)
    have hp0 : ∏ t : Fin m, χ t = 0 := Finset.prod_eq_zero (Finset.mem_univ s) hs0
    omega
  tfae_have 2 → 3 := fun h s ↦ (heq s).mp (h s)
  tfae_have 3 → 4 := fun h ↦ Finset.sum_congr rfl fun s _ ↦ h s
  tfae_have 4 → 5 := fun h ↦ by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h, sub_self]
  tfae_have 5 → 3 := fun h s ↦ by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sub_eq_zero] at h
    exact (Finset.sum_eq_sum_iff_of_le fun t _ ↦ hpq t).mp (Nat.cast_inj.mp h) s
      (Finset.mem_univ s)
  tfae_have 3 → 2 := fun h s ↦ (heq s).mpr (h s)
  tfae_have 2 → 1 := fun h ↦ Finset.prod_pos fun s _ ↦ h s
  tfae_finish

/-- Pairwise equivalence `0 < ∏ s, χ s ↔ ∀ s, 0 < χ s` for finite products of Halperin factors. -/
theorem halperin_prod_pos_iff_forall_pos {m : ℕ} {p q : Fin m → ℕ} {χ : Fin m → ℤ}
    (hpq : ∀ s, p s ≤ q s) (hχ : ∀ s, 0 ≤ χ s) (heq : ∀ s, 0 < χ s ↔ p s = q s) :
    0 < ∏ s : Fin m, χ s ↔ ∀ s : Fin m, 0 < χ s :=
  (halperin_prod_euler_tfae hpq hχ heq).2.2.2.out 1 2

/-- Pairwise equivalence `0 < ∏ s, χ s ↔ ∑ s, p s = ∑ s, q s` for finite products of Halperin
factors. -/
theorem halperin_prod_pos_iff_sum_eq {m : ℕ} {p q : Fin m → ℕ} {χ : Fin m → ℤ}
    (hpq : ∀ s, p s ≤ q s) (hχ : ∀ s, 0 ≤ χ s) (heq : ∀ s, 0 < χ s ↔ p s = q s) :
    0 < ∏ s : Fin m, χ s ↔ ∑ s : Fin m, p s = ∑ s : Fin m, q s :=
  (halperin_prod_euler_tfae hpq hχ heq).2.2.2.out 1 4

end StandardExamples

/-! ### Sharpness of finite-dimensionality on $\mathbb{CP}^\infty$ -/

section SharpnessCPInfty

/-- For any positive degree `d ≥ 1`, `1 - X ^ d ≠ 0` in `ℤ[X]` while no polynomial `P₀ ∈ ℤ[X]`
satisfies `P₀ * (1 - X ^ d) = 1` (reflecting $r = 0 \ne 1 = p$). -/
theorem not_exists_poly_mul_one_sub_X_pow_eq_one {d : ℕ} (hd : 1 ≤ d) :
    (1 - Polynomial.X ^ d : Polynomial ℤ) ≠ 0 ∧
      ¬ ∃ P₀ : Polynomial ℤ, P₀ * (1 - Polynomial.X ^ d) = 1 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hev0 := congrArg (Polynomial.eval 0) h0
    have hd0 : d ≠ 0 := by omega
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow hd0, sub_zero, Polynomial.eval_zero] at hev0
    exact one_ne_zero hev0
  · rintro ⟨P₀, h⟩
    have hev := congrArg (Polynomial.eval 1) h
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, sub_self, mul_zero] at hev
    exact one_ne_zero hev.symm

/-- Sharpness obstruction for $\mathbb{CP}^\infty$ ($d = 2, p = 1, r = 0$): no polynomial
`P₀ ∈ ℤ[X]` with `1 ≤ P₀.eval 1` satisfies `P₀ * (1 - X ^ 2) = 1`. -/
theorem not_exists_poly_mul_one_sub_X_sq_eq_one :
    ¬ ∃ P₀ : Polynomial ℤ, 1 ≤ P₀.eval 1 ∧ P₀ * (1 - Polynomial.X ^ 2) = 1 := by
  rintro ⟨P₀, _, h⟩
  exact (not_exists_poly_mul_one_sub_X_pow_eq_one (by norm_num : 1 ≤ 2)).2 ⟨P₀, h⟩

private theorem infiniteComplexProj_evalPoly {R : Type*} [CommRing R] :
    ∃ φ : SignedSym (SignedSym.infiniteComplexProjGrading R) →ₐ[R] Polynomial R,
      φ (SignedSym.generator (SignedSym.infiniteComplexProjGrading R) (Finsupp.single () 1)) =
        Polynomial.X ^ 2 := by
  let f : (Unit →₀ R) →ₗ[R] Polynomial R :=
    Finsupp.linearCombination R fun _ : Unit ↦ Polynomial.X ^ 2
  refine ⟨SignedSym.lift (SignedSym.infiniteComplexProjGrading R) f fun p q x y hx hy ↦ ?_,
    by simp [f]⟩
  have hxu : x = Finsupp.single () (x ()) := Finsupp.ext fun u ↦ by cases u; simp
  have hyu : y = Finsupp.single () (y ()) := Finsupp.ext fun u ↦ by cases u; simp
  by_cases hx0 : x () = 0
  · have hxz : x = 0 := by rw [hxu, hx0, Finsupp.single_zero]
    simp [hxz]
  · by_cases hy0 : y () = 0
    · have hyz : y = 0 := by rw [hyu, hy0, Finsupp.single_zero]
      simp [hyz]
    · rw [SignedSym.infiniteComplexProjGrading_def] at hx hy
      have hp : 2 = p := (InternalGrading.mem_finsupp_piece_iff.1 hx) () hx0
      have hq : 2 = q := (InternalGrading.mem_finsupp_piece_iff.1 hy) () hy0
      subst hp; subst hq
      have hev : ((-1 : ℤˣ) ^ (2 * 2 : ℤ)) = 1 := by decide
      rw [hev, one_smul, mul_comm]

/-- **Infinite cohomology dimension of the $\mathbb{CP}^\infty$ minimal Sullivan model.** Over any
field `K` (in particular `ℚ`), the cohomology grading of the minimal Sullivan algebra
`(SignedSym (infiniteComplexProjGrading K), 0)` (which has $p = 1$ even generator, $q = 0$ odd
generators, and $\chi_\pi = 1 > 0$) does NOT satisfy `HasFiniteGradedDim K`. -/
theorem not_hasFiniteGradedDim_infiniteComplexProj (K : Type*) [Field K] :
    ¬ HasFiniteGradedDim K
      (fun n : ℕ ↦ (SignedSym.isDGAlgebra_infiniteComplexProj (R := K)).cohomologyGrading
        (n : ℤ)) := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.exists_bound
  obtain ⟨φ, hφ⟩ := infiniteComplexProj_evalPoly (R := K)
  let x := SignedSym.generator (SignedSym.infiniteComplexProjGrading K) (Finsupp.single () 1)
  have hx_piece : (Finsupp.single () (1 : K)) ∈
      (SignedSym.infiniteComplexProjGrading K).piece 2 := by
    rw [SignedSym.infiniteComplexProjGrading_def]
    exact InternalGrading.single_mem_finsupp_piece () 1
  have hx_mem : x ∈ signedSymPiece (SignedSym.infiniteComplexProjGrading K) 2 :=
    generator_mem_signedSymPiece _ hx_piece
  have hpow_mem : ∀ m : ℕ,
      x ^ m ∈ signedSymPiece (SignedSym.infiniteComplexProjGrading K) ((2 * m : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero => rw [pow_zero, mul_zero, Nat.cast_zero]; exact SetLike.one_mem_graded _
    | succ m ih =>
      rw [pow_succ]
      have hdeg : ((2 * m : ℕ) : ℤ) + 2 = ((2 * (m + 1) : ℕ) : ℤ) := by push_cast; ring
      exact hdeg ▸ SetLike.mul_mem_graded ih hx_mem
  let m := N + 1
  have := hN (2 * m) (by omega)
  let dga := SignedSym.isDGAlgebra_infiniteComplexProj (R := K)
  let z : dga.cycles := ⟨x ^ m, dga.mem_cycles.mpr rfl⟩
  let cl : dga.Cohomology := Ideal.Quotient.mk dga.boundaries.asIdeal z
  have hcl_mem : cl ∈ dga.cohomologyGrading ((2 * m : ℕ) : ℤ) :=
    dga.mem_cohomologyGrading.mpr ⟨z, hpow_mem m, rfl⟩
  have hcl_eq0 : cl = 0 := congrArg Subtype.val
    (Subsingleton.elim (⟨cl, hcl_mem⟩ : dga.cohomologyGrading ((2 * m : ℕ) : ℤ)) 0)
  have hz_bnd : z ∈ dga.boundaries := dga.quotientMk_eq_zero_iff.mp hcl_eq0
  have hbnd_bot : dga.boundaries = ⊥ := boundaries_isDGAlgebra_zero _
  rw [hbnd_bot, TwoSidedIdeal.mem_bot] at hz_bnd
  have hφ_pow : φ (x ^ m) = Polynomial.X ^ (2 * m) := by rw [map_pow, hφ, ← pow_mul]
  have hxm_zero : x ^ m = 0 := congrArg Subtype.val hz_bnd
  rw [hxm_zero, map_zero] at hφ_pow
  have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff (2 * m)) hφ_pow.symm
  simp at hcoeff

/-- Over any field `K` and positive generator weight `d ≥ 1`, the weighted polynomial grading
`MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ d)` does not have finite graded
dimension. -/
theorem not_hasFiniteGradedDim_weightedPolynomial (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasFiniteGradedDim K
      (fun n : ℕ ↦ MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ d) n) := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.exists_bound
  let m := N + 1
  have hm_gt : m * d > N := by
    calc N < m * 1 := by omega
      _ ≤ m * d := Nat.mul_le_mul_left m hd
  have := hN (m * d) hm_gt
  let p : MvPolynomial (Fin 1) K := MvPolynomial.X 0 ^ m
  have hp_mem : p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ d) (m * d) := by
    have hx : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K).IsWeightedHomogeneous
        (fun _ : Fin 1 ↦ d) d := MvPolynomial.isWeightedHomogeneous_X K _ 0
    simpa [p, smul_eq_mul] using hx.pow m
  have hp0 : p = 0 := congrArg Subtype.val
    (Subsingleton.elim
      (⟨p, hp_mem⟩ : MvPolynomial.weightedHomogeneousSubmodule K (fun _ : Fin 1 ↦ d) (m * d)) 0)
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : K))) hp0
  simp [p] at hev

end SharpnessCPInfty

end TauCeti
