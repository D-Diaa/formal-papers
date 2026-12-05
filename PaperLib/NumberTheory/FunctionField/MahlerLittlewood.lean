module

public import PaperLib.NumberTheory.FunctionField.LaurentInf

/-!
# Mahler Even-Odd Descent for $t$-adic Diophantine Approximation

Elementary, (under standard Lean axioms) **Mahler Even-Odd Descent Theorem** for polynomial
Diophantine
approximation in `LaurentSeries K` under the `LaurentInf` uniformizer convention
($T = X_{\mathrm{poly}} \mapsto \mathrm{single}(-1)\,1$, $T^{-1} \mapsto \mathrm{single}\,1\,1$).

## Main declarations

- `LaurentSeries.evenPartPoly`, `LaurentSeries.oddPartPoly`,
  `LaurentSeries.eq_expandTwo_evenPart_add_X_mul_oddPart`
- `LaurentSeries.substSqRingHom`, `LaurentSeries.evenPartLaurent`, `LaurentSeries.oddPartLaurent`,
  `LaurentSeries.eq_substSq_evenPart_add_X_mul_substSq_oddPart`,
  `LaurentSeries.evenPartLaurent_substSq_mul`, `LaurentSeries.oddPartLaurent_substSq_mul`,
  `LaurentSeries.evenPartLaurent_X_mul_substSq_mul`,
  `LaurentSeries.oddPartLaurent_X_mul_substSq_mul`
- `LaurentSeries.IsNonSquareDivisible`, `LaurentSeries.mahler_littlewood_descent`
- `LaurentSeries.paperfoldingMahlerPoly`,
  `LaurentSeries.isNonSquareDivisible_paperfoldingPoly_zmod`,
  `LaurentSeries.mahler_littlewood_descent_of_mul_sub_one`
-/

@[expose] public section

open scoped Polynomial

namespace LaurentSeries

/-! ### Even-odd decomposition of `Polynomial K` -/

section PolyEvenOdd

/-- The even-indexed part $M_0(T) = \sum_j m_{2j} T^j$ of a polynomial $M \in K[T]$. -/
noncomputable def evenPartPoly {K : Type*} [Semiring K] (M : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (M.natDegree / 2 + 1), Polynomial.monomial j (M.coeff (2 * j))

lemma evenPartPoly_def {K : Type*} [Semiring K] (M : K[X]) : evenPartPoly M =
    ∑ j ∈ Finset.range (M.natDegree / 2 + 1), Polynomial.monomial j (M.coeff (2 * j)) := rfl

/-- The odd-indexed part $M_1(T) = \sum_j m_{2j+1} T^j$ of a polynomial $M \in K[T]$. -/
noncomputable def oddPartPoly {K : Type*} [Semiring K] (M : K[X]) : K[X] :=
  ∑ j ∈ Finset.range ((M.natDegree + 1) / 2 + 1), Polynomial.monomial j (M.coeff (2 * j + 1))

lemma oddPartPoly_def {K : Type*} [Semiring K] (M : K[X]) : oddPartPoly M =
    ∑ j ∈ Finset.range ((M.natDegree + 1) / 2 + 1),
      Polynomial.monomial j (M.coeff (2 * j + 1)) := rfl

@[simp, grind =] theorem coeff_evenPartPoly {K : Type*} [Semiring K] (M : K[X]) (j : ℕ) :
    (evenPartPoly M).coeff j = M.coeff (2 * j) := by
  rw [evenPartPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
    ite_eq_left_iff, not_lt]
  exact fun _ ↦ (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp, grind =] theorem coeff_oddPartPoly {K : Type*} [Semiring K] (M : K[X]) (j : ℕ) :
    (oddPartPoly M).coeff j = M.coeff (2 * j + 1) := by
  rw [oddPartPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
    ite_eq_left_iff, not_lt]
  exact fun _ ↦ (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp, grind =] theorem evenPartPoly_zero {K : Type*} [Semiring K] :
    evenPartPoly (0 : K[X]) = 0 := by ext j; simp

@[simp, grind =] theorem oddPartPoly_zero {K : Type*} [Semiring K] :
    oddPartPoly (0 : K[X]) = 0 := by ext j; simp

@[simp, grind =] theorem evenPartPoly_add {K : Type*} [Semiring K] (M N : K[X]) :
    evenPartPoly (M + N) = evenPartPoly M + evenPartPoly N := by ext j; simp

@[simp, grind =] theorem oddPartPoly_add {K : Type*} [Semiring K] (M N : K[X]) :
    oddPartPoly (M + N) = oddPartPoly M + oddPartPoly N := by ext j; simp

@[grind =] theorem evenPartPoly_coeff_zero {K : Type*} [Semiring K] (M : K[X]) :
    (evenPartPoly M).coeff 0 = M.coeff 0 := by simp

/-- Degree bound $2 \deg(M_0) \le \deg(M)$ for the even part of a polynomial $M$. -/
theorem two_mul_natDegree_evenPartPoly_le {K : Type*} [Semiring K] (M : K[X]) :
    2 * (evenPartPoly M).natDegree ≤ M.natDegree := by
  by_cases h0 : evenPartPoly M = 0
  · simp [h0]
  · exact Polynomial.le_natDegree_of_ne_zero (by
      rw [← coeff_evenPartPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr h0)

/-- Degree bound $2 \deg(M_1) + 1 \le \deg(M)$ whenever the odd part $M_1$ is nonzero. -/
theorem two_mul_natDegree_oddPartPoly_add_one_le {K : Type*} [Semiring K] {M : K[X]}
    (h1 : oddPartPoly M ≠ 0) : 2 * (oddPartPoly M).natDegree + 1 ≤ M.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by
    rw [← coeff_oddPartPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr h1)

/-- Even-odd decomposition of a polynomial: $M(T) = M_0(T^2) + T M_1(T^2)$. -/
theorem eq_expandTwo_evenPart_add_X_mul_oddPart {K : Type*} [CommSemiring K] (M : K[X]) :
    M = Polynomial.expand K 2 (evenPartPoly M) +
      Polynomial.X * Polynomial.expand K 2 (oddPartPoly M) := by
  ext n; rw [Polynomial.coeff_add]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · rw [add_zero, Polynomial.coeff_X_mul_zero, add_zero, ← mul_zero 2,
        Polynomial.coeff_expand_mul' (by decide : 0 < 2), coeff_evenPartPoly, mul_zero]
    · rw [← two_mul, Polynomial.coeff_expand_mul' (by decide : 0 < 2), coeff_evenPartPoly,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Polynomial.coeff_X_mul,
        Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), add_zero]
  · rw [Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide : 0 < 2), coeff_oddPartPoly]

end PolyEvenOdd

/-! ### Squaring substitution and even-odd decomposition of `LaurentSeries K` -/

section LaurentEvenOdd

/-- The ring endomorphism of `LaurentSeries K` substituting $T \mapsto T^2$ (`n ↦ 2 * n`),
sending `single (-1) 1 ↦ single (-2) 1` and intertwining `Polynomial.expand K 2`. -/
noncomputable def substSqRingHom (K : Type*) [NonAssocSemiring K] :
    LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (fun _ _ h ↦ by dsimp [AddMonoidHom.mulLeft] at h; omega)
    (fun _ _ ↦ by dsimp [AddMonoidHom.mulLeft]; omega)

lemma substSqRingHom_def (K : Type*) [NonAssocSemiring K] :
    substSqRingHom K = HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
      (fun _ _ h ↦ by dsimp [AddMonoidHom.mulLeft] at h; omega)
      (fun _ _ ↦ by dsimp [AddMonoidHom.mulLeft]; omega) := rfl

@[simp, grind =] theorem substSqRingHom_single {K : Type*} [NonAssocSemiring K]
    (n : ℤ) (c : K) : substSqRingHom K (HahnSeries.single n c) = HahnSeries.single (2 * n) c :=
  HahnSeries.embDomain_single

@[simp, grind =] theorem substSqRingHom_coeff_two_mul {K : Type*} [NonAssocSemiring K]
    (x : LaurentSeries K) (n : ℤ) : (substSqRingHom K x).coeff (2 * n) = x.coeff n := by
  rw [substSqRingHom_def]; exact HahnSeries.embDomain_coeff

/-- Odd-exponent coefficients of `substSqRingHom K x` vanish. -/
theorem substSqRingHom_coeff_of_not_even {K : Type*} [NonAssocSemiring K]
    (x : LaurentSeries K) {n : ℤ} (hn : ∀ k : ℤ, 2 * k ≠ n) :
    (substSqRingHom K x).coeff n = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hn k hk

/-- `substSqRingHom` agrees with `Polynomial.expand K 2` under `RatFunc.toLaurentInf`. -/
theorem substSqRingHom_toLaurentInf_poly {K : Type*} [Field K] (p : K[X]) :
    substSqRingHom K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p)) =
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.expand K 2 p)) := by
  ext n; rw [RatFunc.coeff_toLaurentInf_poly]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, substSqRingHom_coeff_two_mul, RatFunc.coeff_toLaurentInf_poly]
    split_ifs <;> try omega
    · rw [show (-(2 * k)).toNat = 2 * (-k).toNat by omega,
        Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
    · rfl
  · rw [substSqRingHom_coeff_of_not_even _ (fun j ↦ by omega)]
    split_ifs
    · rw [Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right (by omega)]
    · rfl

/-- The even part $x_0$ of a Laurent series $x \in K((T^{-1}))$ (`coeff j = x.coeff (2 * j)`). -/
noncomputable def evenPartLaurent {K : Type*} [Zero K] (x : LaurentSeries K) : LaurentSeries K where
  coeff j := x.coeff (2 * j)
  isPWO_support' := by
    have hwf : Set.WellFoundedOn {j : ℤ | x.coeff (2 * j) ≠ 0} (fun a b ↦ 2 * a < 2 * b) :=
      x.isPWO_support.isWF.mapsTo (fun j ↦ 2 * j) (fun _ hj ↦ hj)
    have heq : (fun a b : ℤ ↦ 2 * a < 2 * b) = (· < ·) :=
      funext fun _ ↦ funext fun _ ↦ propext (Int.mul_lt_mul_left (by decide))
    rw [heq] at hwf; exact Set.IsWF.isPWO hwf

lemma evenPartLaurent_def {K : Type*} [Zero K] (x : LaurentSeries K) (j : ℤ) :
    (evenPartLaurent x).coeff j = x.coeff (2 * j) := rfl

/-- The odd part $x_1$ of a Laurent series $x \in K((T^{-1}))$ (`coeff j = x.coeff (2 * j - 1)`). -/
noncomputable def oddPartLaurent {K : Type*} [Zero K] (x : LaurentSeries K) : LaurentSeries K where
  coeff j := x.coeff (2 * j - 1)
  isPWO_support' := by
    have hwf : Set.WellFoundedOn {j : ℤ | x.coeff (2 * j - 1) ≠ 0}
        (fun a b ↦ 2 * a - 1 < 2 * b - 1) :=
      x.isPWO_support.isWF.mapsTo (fun j ↦ 2 * j - 1) (fun _ hj ↦ hj)
    have heq : (fun a b : ℤ ↦ 2 * a - 1 < 2 * b - 1) = (· < ·) :=
      funext fun _ ↦ funext fun _ ↦ propext ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    rw [heq] at hwf; exact Set.IsWF.isPWO hwf

lemma oddPartLaurent_def {K : Type*} [Zero K] (x : LaurentSeries K) (j : ℤ) :
    (oddPartLaurent x).coeff j = x.coeff (2 * j - 1) := rfl

@[simp, grind =] theorem coeff_evenPartLaurent {K : Type*} [Zero K] (x : LaurentSeries K)
    (j : ℤ) : (evenPartLaurent x).coeff j = x.coeff (2 * j) := rfl

@[simp, grind =] theorem coeff_oddPartLaurent {K : Type*} [Zero K] (x : LaurentSeries K)
    (j : ℤ) : (oddPartLaurent x).coeff j = x.coeff (2 * j - 1) := rfl

@[simp, grind =] theorem evenPartLaurent_zero {K : Type*} [Zero K] :
    evenPartLaurent (0 : LaurentSeries K) = 0 := by ext j; simp

@[simp, grind =] theorem oddPartLaurent_zero {K : Type*} [Zero K] :
    oddPartLaurent (0 : LaurentSeries K) = 0 := by ext j; simp

@[simp, grind =] theorem evenPartLaurent_one {K : Type*} [MulZeroOneClass K] :
    evenPartLaurent (1 : LaurentSeries K) = 1 := by
  ext j; rw [coeff_evenPartLaurent, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> first | rfl | omega

@[simp, grind =] theorem oddPartLaurent_one {K : Type*} [MulZeroOneClass K] :
    oddPartLaurent (1 : LaurentSeries K) = 0 := by
  ext j; rw [coeff_oddPartLaurent, HahnSeries.coeff_one, HahnSeries.coeff_zero,
    ite_eq_right (by omega)]

@[simp, grind =] theorem evenPartLaurent_add {K : Type*} [AddMonoid K] (x y : LaurentSeries K) :
    evenPartLaurent (x + y) = evenPartLaurent x + evenPartLaurent y := by ext j; simp

@[simp, grind =] theorem oddPartLaurent_add {K : Type*} [AddMonoid K] (x y : LaurentSeries K) :
    oddPartLaurent (x + y) = oddPartLaurent x + oddPartLaurent y := by ext j; simp

@[simp, grind =] theorem evenPartLaurent_single_neg_one_mul {K : Type*} [NonAssocSemiring K]
    (x : LaurentSeries K) : evenPartLaurent (HahnSeries.single (-1) 1 * x) =
      HahnSeries.single (-1) 1 * oddPartLaurent x := by
  ext j; rw [coeff_evenPartLaurent, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    coeff_oddPartLaurent]; congr 2; omega

@[simp, grind =] theorem oddPartLaurent_single_neg_one_mul {K : Type*} [NonAssocSemiring K]
    (x : LaurentSeries K) :
    oddPartLaurent (HahnSeries.single (-1) 1 * x) = evenPartLaurent x := by
  ext j; rw [coeff_oddPartLaurent, HahnSeries.coeff_single_mul, coeff_evenPartLaurent, one_mul]
  congr 1; omega

/-- Even-odd decomposition of a Laurent series: $x = x_0(T^2) + T x_1(T^2)$. -/
theorem eq_substSq_evenPart_add_X_mul_substSq_oddPart {K : Type*} [NonAssocSemiring K]
    (x : LaurentSeries K) : x = substSqRingHom K (evenPartLaurent x) +
      HahnSeries.single (-1) 1 * substSqRingHom K (oddPartLaurent x) := by
  ext n; rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, substSqRingHom_coeff_two_mul, coeff_evenPartLaurent,
      substSqRingHom_coeff_of_not_even _ (fun j ↦ by omega), mul_zero, add_zero]
  · rw [substSqRingHom_coeff_of_not_even _ (fun j ↦ by omega), zero_add, one_mul,
      show 2 * k + 1 - -1 = 2 * (k + 1) by omega, substSqRingHom_coeff_two_mul,
      coeff_oddPartLaurent]; congr 1; omega

@[simp, grind =] theorem evenPartLaurent_toLaurentInf_poly {K : Type*} [Field K] (p : K[X]) :
    evenPartLaurent (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p)) =
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (evenPartPoly p)) := by
  ext j; simp only [coeff_evenPartLaurent, RatFunc.coeff_toLaurentInf_poly]
  split_ifs <;> try omega
  · rw [coeff_evenPartPoly, show (-(2 * j)).toNat = 2 * (-j).toNat by omega]
  · rfl

@[simp, grind =] theorem oddPartLaurent_toLaurentInf_poly {K : Type*} [Field K] (p : K[X]) :
    oddPartLaurent (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) p)) =
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (oddPartPoly p)) := by
  ext j; simp only [coeff_oddPartLaurent, RatFunc.coeff_toLaurentInf_poly]
  split_ifs <;> try omega
  · rw [coeff_oddPartPoly, show (-(2 * j - 1)).toNat = 2 * (-j).toNat + 1 by omega]
  · rfl

/-- Coefficient vanishing propagation to `evenPartLaurent`. -/
theorem evenPartLaurent_coeff_eq_zero_of_le {K : Type*} [Zero K] {R : LaurentSeries K}
    {L : ℤ} (hR : ∀ j ≤ L, R.coeff j = 0) {i : ℤ} (hi : 2 * i ≤ L) :
    (evenPartLaurent R).coeff i = 0 := hR (2 * i) hi

/-- Coefficient vanishing propagation to `oddPartLaurent`. -/
theorem oddPartLaurent_coeff_eq_zero_of_le {K : Type*} [Zero K] {R : LaurentSeries K}
    {L : ℤ} (hR : ∀ j ≤ L, R.coeff j = 0) {i : ℤ} (hi : 2 * i - 1 ≤ L) :
    (oddPartLaurent R).coeff i = 0 := hR (2 * i - 1) hi

private lemma coeff_substSq_mul_parity {K : Type*} [NonAssocSemiring K]
    (x y z : LaurentSeries K) (c : ℤ) (hc : ∀ k, z.coeff k = y.coeff (2 * k - c)) (j : ℤ) :
    (substSqRingHom K x * y).coeff (2 * j - c) = (x * z).coeff j := by
  have hmem : ∀ {i}, i ∈ (substSqRingHom K x).support → ∃ k ∈ x.support, 2 * k = i :=
    fun hi ↦ HahnSeries.support_embDomain_subset (by dsimp only [substSqRingHom] at hi; exact hi)
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  refine Finset.sum_bij' (fun ij _ ↦ (ij.1 / 2, (ij.2 + c) / 2))
    (fun kl _ ↦ (2 * kl.1, 2 * kl.2 - c)) (fun ij hij ↦ ?_) (fun kl hkl ↦ ?_)
    (fun ij hij ↦ ?_) (fun kl _ ↦ ?_) (fun ij hij ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hij ⊢; obtain ⟨k, hk, h2k⟩ := hmem hij.1
    refine ⟨by rwa [← h2k, Int.mul_ediv_cancel_left _ (by decide)], ?_, by omega⟩
    rw [HahnSeries.mem_support, hc, show 2 * ((ij.2 + c) / 2) - c = ij.2 by omega]; exact hij.2.1
  · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, hc] at hkl ⊢
    exact ⟨by rw [substSqRingHom_coeff_two_mul]; exact hkl.1, hkl.2.1, by omega⟩
  · rw [Finset.mem_antidiagonal] at hij; obtain ⟨_, -, _⟩ := hmem hij.1
    ext <;> dsimp <;> omega
  · ext <;> dsimp <;> omega
  · rw [Finset.mem_antidiagonal] at hij; obtain ⟨k, -, h2k⟩ := hmem hij.1
    rw [← h2k, substSqRingHom_coeff_two_mul, Int.mul_ediv_cancel_left _ (by decide), hc,
      show 2 * ((ij.2 + c) / 2) - c = ij.2 by omega]

/-- `evenPartLaurent` pulls out a left factor `substSqRingHom K x`. -/
@[simp, grind =] theorem evenPartLaurent_substSq_mul {K : Type*} [NonAssocSemiring K]
    (x y : LaurentSeries K) : evenPartLaurent (substSqRingHom K x * y) = x * evenPartLaurent y := by
  ext j; simpa using coeff_substSq_mul_parity x y (evenPartLaurent y) 0 (fun _ ↦ by simp) j

/-- `oddPartLaurent` pulls out a left factor `substSqRingHom K x`. -/
@[simp, grind =] theorem oddPartLaurent_substSq_mul {K : Type*} [NonAssocSemiring K]
    (x y : LaurentSeries K) : oddPartLaurent (substSqRingHom K x * y) = x * oddPartLaurent y := by
  ext j; exact coeff_substSq_mul_parity x y (oddPartLaurent y) 1 (fun _ ↦ rfl) j

/-- `evenPartLaurent` applied to `T * substSqRingHom K x * y`. -/
@[simp, grind =] theorem evenPartLaurent_X_mul_substSq_mul {K : Type*} [Semiring K]
    (x y : LaurentSeries K) : evenPartLaurent (HahnSeries.single (-1) 1 * substSqRingHom K x * y) =
      HahnSeries.single (-1) 1 * x * oddPartLaurent y := by
  rw [mul_assoc, evenPartLaurent_single_neg_one_mul, oddPartLaurent_substSq_mul, mul_assoc]

/-- `oddPartLaurent` applied to `T * substSqRingHom K x * y`. -/
@[simp, grind =] theorem oddPartLaurent_X_mul_substSq_mul {K : Type*} [Semiring K]
    (x y : LaurentSeries K) :
    oddPartLaurent (HahnSeries.single (-1) 1 * substSqRingHom K x * y) = x * evenPartLaurent y := by
  rw [mul_assoc, oddPartLaurent_single_neg_one_mul, evenPartLaurent_substSq_mul]

@[simp, grind =] theorem evenPartLaurent_substSq {K : Type*} [Semiring K] (x : LaurentSeries K) :
    evenPartLaurent (substSqRingHom K x) = x := by simpa using evenPartLaurent_substSq_mul x 1

@[simp, grind =] theorem oddPartLaurent_substSq {K : Type*} [Semiring K] (x : LaurentSeries K) :
    oddPartLaurent (substSqRingHom K x) = 0 := by simpa using oddPartLaurent_substSq_mul x 1

end LaurentEvenOdd

/-! ### Mahler Even-Odd Descent Theorem -/

section MahlerDescent

/-- The quadratic non-residue divisibility hypothesis for $m \in \mathbb{N}$ and $G \in K[T]$:
whenever $T^m + 1$ divides $G \cdot (T M_1^2 - M_0^2)$, it divides both $M_0$ and $M_1$. -/
def IsNonSquareDivisible {K : Type*} [CommRing K] (m : ℕ) (G : K[X]) : Prop :=
  ∀ M₀ M₁ : K[X], (Polynomial.X ^ m + 1) ∣ G * (Polynomial.X * M₁ ^ 2 - M₀ ^ 2) →
    (Polynomial.X ^ m + 1) ∣ M₀ ∧ (Polynomial.X ^ m + 1) ∣ M₁

lemma isNonSquareDivisible_def {K : Type*} [CommRing K] (m : ℕ) (G : K[X]) :
    IsNonSquareDivisible m G ↔ ∀ M₀ M₁ : K[X],
      (Polynomial.X ^ m + 1) ∣ G * (Polynomial.X * M₁ ^ 2 - M₀ ^ 2) →
        (Polynomial.X ^ m + 1) ∣ M₀ ∧ (Polynomial.X ^ m + 1) ∣ M₁ := Iff.rfl

private noncomputable def toLInf (K : Type*) [Field K] : K[X] →+* LaurentSeries K :=
  (RatFunc.toLaurentInf K).toRingHom.comp (algebraMap K[X] (RatFunc K))

private lemma toLInf_X {K : Type*} [Field K] :
    toLInf K Polynomial.X = HahnSeries.single (-1) 1 := by simp [toLInf, RatFunc.algebraMap_X]

private lemma substSq_toLInf {K : Type*} [Field K] (p : K[X]) :
    substSqRingHom K (toLInf K p) = toLInf K (Polynomial.expand K 2 p) :=
  substSqRingHom_toLaurentInf_poly p

private lemma coeff_toLInf_mul_eq_zero_of_le {K : Type*} [Field K] (Q : K[X])
    {S : LaurentSeries K} {B : ℤ} (hS : ∀ i : ℤ, i ≤ B → S.coeff i = 0)
    {i : ℤ} (hi : i ≤ B - (Q.natDegree : ℤ)) : (toLInf K Q * S).coeff i = 0 := by
  rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal] at hkl; have hQ : ((toLInf K) Q).coeff kl.1 ≠ 0 := hkl.1
  simp only [toLInf, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Function.comp_apply, RatFunc.coeff_toLaurentInf_poly] at hQ
  have hkl1_le : kl.1 ≤ 0 := by by_contra hlt; exact hQ (ite_eq_right hlt)
  have hnat := Polynomial.le_natDegree_of_ne_zero (by rwa [ite_eq_left hkl1_le] at hQ)
  rw [hS kl.2 (by omega), mul_zero]

private lemma poly_eq_zero_of_toLInf_eq_zero_le {K : Type*} [Field K] (Q : K[X])
    {Z : LaurentSeries K} (hQZ : toLInf K Q = Z) (hZ : ∀ i ≤ 0, Z.coeff i = 0) : Q = 0 := by
  ext j; have h := congrArg (fun x : LaurentSeries K ↦ x.coeff (-(j : ℤ))) hQZ
  change (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) Q)).coeff (-(j : ℤ)) = _ at h
  rw [RatFunc.coeff_toLaurentInf_poly, ite_eq_left (by omega),
    show (-(-(j : ℤ))).toNat = j by omega, hZ (-(j : ℤ)) (by omega)] at h; exact h

private lemma isCoprime_X_pow_add_one_X_pow {K : Type*} [CommRing K] {m : ℕ}
    (hm : 1 ≤ m) (r : ℕ) : IsCoprime (Polynomial.X ^ m + 1 : K[X]) (Polynomial.X ^ r) :=
  IsCoprime.pow_right ⟨1, -Polynomial.X ^ (m - 1), by
    calc 1 * (Polynomial.X ^ m + 1) + (-Polynomial.X ^ (m - 1)) * Polynomial.X
        = Polynomial.X ^ m + 1 - Polynomial.X ^ ((m - 1) + 1) := by ring
      _ = 1 := by rw [show (m - 1) + 1 = m by omega]; ring⟩

private lemma toLInf_pow_even_split {K : Type*} [Field K] (r : ℕ) (M₀ M₁ : K[X]) :
    toLInf K (Polynomial.X ^ (2 * r) *
      (Polynomial.expand K 2 M₀ + Polynomial.X * Polynomial.expand K 2 M₁)) =
      substSqRingHom K (toLInf K (Polynomial.X ^ r * M₀)) +
        HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K (Polynomial.X ^ r * M₁)) := by
  simp only [map_mul, map_add, map_pow, substSq_toLInf, Polynomial.expand_X, ← pow_mul,
    ← toLInf_X]; ring

private lemma toLInf_pow_odd_split {K : Type*} [Field K] (r : ℕ) (M₀ M₁ : K[X]) :
    toLInf K (Polynomial.X ^ (2 * r + 1) *
      (Polynomial.expand K 2 M₀ + Polynomial.X * Polynomial.expand K 2 M₁)) =
      substSqRingHom K (toLInf K (Polynomial.X ^ (r + 1) * M₁)) +
        HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K (Polynomial.X ^ r * M₀)) := by
  simp only [map_mul, map_add, map_pow, substSq_toLInf, Polynomial.expand_X, pow_succ, pow_mul,
    ← toLInf_X]; ring

private lemma mahler_split_core {K : Type*} [Field K] {m : ℕ} {G : K[X]} {Ψ : LaurentSeries K}
    (hMahler : toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ =
      substSqRingHom K Ψ + toLInf K (Polynomial.X * Polynomial.expand K 2 G))
    {A B P₀ P₁ Q : K[X]} {S : LaurentSeries K}
    (hSplit : toLInf K Q = substSqRingHom K (toLInf K A) +
      HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K B))
    (hEq : toLInf K Q * (toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ) =
      substSqRingHom K (toLInf K P₀) +
        HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K P₁) + S) :
    (toLInf K A * Ψ + toLInf K (Polynomial.X * G) * toLInf K B =
      toLInf K P₀ + evenPartLaurent S) ∧
    (toLInf K B * Ψ + toLInf K G * toLInf K A = toLInf K P₁ + oddPartLaurent S) := by
  have hsq : (HahnSeries.single (-1) (1 : K) : LaurentSeries K) * HahnSeries.single (-1) 1 =
      substSqRingHom K (toLInf K Polynomial.X) := by
    rw [toLInf_X, substSqRingHom_single, HahnSeries.single_mul_single, mul_one]; congr 1
  have hL : toLInf K Q * (toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ) =
      substSqRingHom K (toLInf K A * Ψ + toLInf K (Polynomial.X * G) * toLInf K B) +
      HahnSeries.single (-1) 1 *
        substSqRingHom K (toLInf K B * Ψ + toLInf K G * toLInf K A) := by
    rw [hSplit, hMahler, show toLInf K (Polynomial.X * Polynomial.expand K 2 G) =
      HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K G) by
        rw [map_mul, toLInf_X, ← substSq_toLInf]]
    calc _ = substSqRingHom K (toLInf K A) * substSqRingHom K Ψ +
            (HahnSeries.single (-1) 1 * HahnSeries.single (-1) 1) *
              (substSqRingHom K (toLInf K B) * substSqRingHom K (toLInf K G)) +
            HahnSeries.single (-1) 1 *
              (substSqRingHom K (toLInf K B) * substSqRingHom K Ψ +
                substSqRingHom K (toLInf K G) * substSqRingHom K (toLInf K A)) := by ring
      _ = _ := by rw [hsq]; simp only [map_add, map_mul]; ring
  have hE := congrArg evenPartLaurent (hL.symm.trans hEq)
  have hO := congrArg oddPartLaurent (hL.symm.trans hEq)
  simp only [evenPartLaurent_add, evenPartLaurent_substSq, evenPartLaurent_single_neg_one_mul,
    oddPartLaurent_substSq, mul_zero, add_zero, oddPartLaurent_add,
    oddPartLaurent_single_neg_one_mul, zero_add] at hE hO
  exact ⟨hE, hO⟩

private lemma mahler_descent_dvd {K : Type*} [Field K] {m k d : ℕ} (hm : 1 ≤ m) {G : K[X]}
    {Ψ : LaurentSeries K}
    (hMahler : toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ =
      substSqRingHom K Ψ + toLInf K (Polynomial.X * Polynomial.expand K 2 G))
    {M P : K[X]} (hd : M.natDegree = d) {R : LaurentSeries K}
    (hEq : toLInf K (Polynomial.X ^ k * M) * Ψ = toLInf K P + R)
    (hR : ∀ j : ℤ, j ≤ (d : ℤ) + 2 * m → R.coeff j = 0) :
    (Polynomial.X ^ m + 1) ∣ G * (Polynomial.X * oddPartPoly M ^ 2 - evenPartPoly M ^ 2) := by
  set M₀ := evenPartPoly M; set M₁ := oddPartPoly M
  set P₀ := evenPartPoly P; set P₁ := oddPartPoly P
  set E₀ := toLInf K (Polynomial.X ^ m + 1) * evenPartLaurent R
  set E₁ := toLInf K (Polynomial.X ^ m + 1) * oddPartLaurent R
  have hdeg_Xm1 : (Polynomial.X ^ m + 1 : K[X]).natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hE₀ : ∀ i : ℤ, i ≤ (d / 2 : ℕ) → E₀.coeff i = 0 := fun i hi ↦
    coeff_toLInf_mul_eq_zero_of_le (Polynomial.X ^ m + 1) (B := (d / 2 : ℕ) + (m : ℤ))
      (fun _ _ ↦ evenPartLaurent_coeff_eq_zero_of_le hR (by omega)) (by omega)
  have hE₁ : ∀ i : ℤ, i ≤ ((d + 1) / 2 : ℕ) → E₁.coeff i = 0 := fun i hi ↦
    coeff_toLInf_mul_eq_zero_of_le (Polynomial.X ^ m + 1) (B := ((d + 1) / 2 : ℕ) + (m : ℤ))
      (fun _ _ ↦ oddPartLaurent_coeff_eq_zero_of_le hR (by omega)) (by omega)
  have hM₀_deg : M₀.natDegree ≤ d / 2 := by
    have : 2 * M₀.natDegree ≤ M.natDegree := two_mul_natDegree_evenPartPoly_le M; omega
  have hM₁_deg : M₁.natDegree ≤ d / 2 := by
    by_cases h1 : M₁ = 0
    · simp [h1]
    · have : 2 * M₁.natDegree + 1 ≤ M.natDegree := two_mul_natDegree_oddPartPoly_add_one_le h1
      omega
  have hEq' : toLInf K (Polynomial.X ^ k *
      (Polynomial.expand K 2 M₀ + Polynomial.X * Polynomial.expand K 2 M₁)) *
      (toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ) =
      substSqRingHom K (toLInf K ((Polynomial.X ^ m + 1) * P₀)) +
      HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K ((Polynomial.X ^ m + 1) * P₁)) +
      substSqRingHom K (toLInf K (Polynomial.X ^ m + 1)) * R := by
    rw [eq_expandTwo_evenPart_add_X_mul_oddPart M,
      eq_expandTwo_evenPart_add_X_mul_oddPart P] at hEq
    calc _ = toLInf K (Polynomial.X ^ (2 * m) + 1) * (toLInf K (Polynomial.X ^ k *
          (Polynomial.expand K 2 M₀ +
            Polynomial.X * Polynomial.expand K 2 M₁)) * Ψ) := by ring
      _ = _ := by
          rw [hEq, mul_add, show toLInf K (Polynomial.X ^ (2 * m) + 1) =
            substSqRingHom K (toLInf K (Polynomial.X ^ m + 1)) by
              rw [substSq_toLInf]; congr 1
              rw [map_add, map_pow, map_one, Polynomial.expand_X, ← pow_mul]]
          simp only [map_mul, map_add, substSq_toLInf, ← toLInf_X]; ring
  have hcanc : ∀ (C D Q₂ : K[X]), C.natDegree ≤ d / 2 → D.natDegree ≤ (d + 1) / 2 →
      toLInf K (Q₂ - (Polynomial.X ^ m + 1) * (C * P₀ - D * P₁)) =
        toLInf K C * E₀ - toLInf K D * E₁ →
      (Polynomial.X ^ m + 1) ∣ Q₂ := fun C D Q₂ hC hD hZ ↦
    ⟨C * P₀ - D * P₁, by
      have hQ0 := poly_eq_zero_of_toLInf_eq_zero_le _ hZ fun i hi ↦ by
        rw [HahnSeries.coeff_sub, coeff_toLInf_mul_eq_zero_of_le C hE₀ (by omega),
          coeff_toLInf_mul_eq_zero_of_le D hE₁ (by omega), sub_zero]
      have hQ' := eq_add_of_sub_eq hQ0; rw [zero_add] at hQ'; linear_combination hQ'⟩
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega] at hEq'
    obtain ⟨hEven, hOdd⟩ := mahler_split_core hMahler (toLInf_pow_even_split r M₀ M₁) hEq'
    simp only [evenPartLaurent_substSq_mul, oddPartLaurent_substSq_mul] at hEven hOdd
    exact (isCoprime_X_pow_add_one_X_pow hm r).dvd_of_dvd_mul_left (hcanc M₁ M₀ _ hM₁_deg
      (by omega) (by
        have hsub := congrArg₂ (· - ·)
          (congrArg (toLInf K M₁ * ·) hEven) (congrArg (toLInf K M₀ * ·) hOdd)
        simp only [map_sub, map_mul, map_add, map_pow, map_one, E₀, E₁] at hsub ⊢
        linear_combination hsub))
  · obtain ⟨hEven, hOdd⟩ := mahler_split_core hMahler (toLInf_pow_odd_split r M₀ M₁) hEq'
    simp only [evenPartLaurent_substSq_mul, oddPartLaurent_substSq_mul] at hEven hOdd
    have hXM₁ : (Polynomial.X * M₁).natDegree ≤ (d + 1) / 2 := by
      by_cases hM1 : M₁ = 0
      · simp [hM1]
      · have h2 : 2 * M₁.natDegree + 1 ≤ M.natDegree :=
          two_mul_natDegree_oddPartPoly_add_one_le hM1
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hM1, Polynomial.natDegree_X]; omega
    exact dvd_neg.mp ((isCoprime_X_pow_add_one_X_pow hm (r + 1)).dvd_of_dvd_mul_left
      (hcanc M₀ (Polynomial.X * M₁) (Polynomial.X ^ (r + 1) * (-(G * (Polynomial.X * M₁ ^ 2 -
        M₀ ^ 2)))) hM₀_deg hXM₁ (by
        have h1 := congrArg (toLInf K M₀ * ·) hEven
        have h2 := congrArg (toLInf K (Polynomial.X * M₁) * ·) hOdd
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_one, pow_add, pow_one,
          E₀, E₁] at hsub ⊢
        linear_combination hsub)))

/-- **Mahler Even-Odd Descent Theorem**: Let $K$ be a field, $m \ge 1$, $G \in K[T]$, and
$\Psi \in K((T^{-1}))$ satisfy $(T^{2m} + 1)\Psi(T) = \Psi(T^2) + T G(T^2)$ together with
`IsNonSquareDivisible m G`. Then for every $k \in \mathbb{N}$ and every $M \in K[T]$ with
$M(0) \neq 0$, the fractional part $R := \{T^k M(T)\Psi(T)\}$ is nonzero and satisfies
$\deg_\infty(R) \ge -(\deg M + 2m)$. -/
theorem mahler_littlewood_descent {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) {G : K[X]}
    {Ψ : LaurentSeries K}
    (hMahler :
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ (2 * m) + 1)) * Ψ =
      substSqRingHom K Ψ +
        RatFunc.toLaurentInf K
          (algebraMap K[X] (RatFunc K) (Polynomial.X * Polynomial.expand K 2 G)))
    (hns : IsNonSquareDivisible m G) :
    ∀ (k : ℕ) (M : K[X]), M.coeff 0 ≠ 0 →
      infFracPart K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K)
        (Polynomial.X ^ k * M)) * Ψ) ≠ 0 ∧
      -((M.natDegree : ℤ) + 2 * m) ≤
        infDeg (infFracPart K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K)
          (Polynomial.X ^ k * M)) * Ψ)) := by
  intro k M hM0
  suffices h : ∀ d : ℕ, ∀ (k : ℕ) (M : K[X]), M.natDegree = d → M.coeff 0 ≠ 0 →
      ∃ j : ℤ, j ≤ (d : ℤ) + 2 * m ∧
        (infFracPart K (toLInf K (Polynomial.X ^ k * M) * Ψ)).coeff j ≠ 0 by
    obtain ⟨j, hj_le, hj_ne⟩ := h M.natDegree k M rfl hM0
    set R := infFracPart K (toLInf K (Polynomial.X ^ k * M) * Ψ)
    refine ⟨fun h0 ↦ hj_ne (by change R = 0 at h0; rw [h0, HahnSeries.coeff_zero]), ?_⟩
    have hord := HahnSeries.order_le_of_coeff_ne_zero hj_ne
    change -((M.natDegree : ℤ) + 2 * m) ≤ infDeg R; rw [infDeg_def]; omega
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k M hd hM0; by_contra hcontra; push Not at hcontra
    set R := infFracPart K (toLInf K (Polynomial.X ^ k * M) * Ψ)
    set P := infPolyPart K (toLInf K (Polynomial.X ^ k * M) * Ψ)
    set P₀ := evenPartPoly P; set P₁ := oddPartPoly P
    have hEq_PR : toLInf K (Polynomial.X ^ k * M) * Ψ = toLInf K P + R :=
      (toLaurentInf_infPolyPart_add_infFracPart _).symm
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ :=
      hns _ _ (mahler_descent_dvd hm hMahler hd hEq_PR hcontra)
    have hXm1_0 : (Polynomial.X ^ m + 1 : K[X]).coeff 0 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_gt hm).symm,
        (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), zero_add]
    have hA0 : A.coeff 0 ≠ 0 := by
      have h0 : (evenPartPoly M).coeff 0 = (Polynomial.X ^ m + 1 : K[X]).coeff 0 * A.coeff 0 := by
        rw [hA, Polynomial.mul_coeff_zero]
      rw [hXm1_0, one_mul, evenPartPoly_coeff_zero] at h0; exact h0 ▸ hM0
    have hXm1_ne : (Polynomial.X ^ m + 1 : K[X]) ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0)
      (by rw [← hXm1_0, h0, Polynomial.coeff_zero])
    have hM₀_deg := two_mul_natDegree_evenPartPoly_le M
    have hM₀_eq : (evenPartPoly M).natDegree = m + A.natDegree := by
      rw [hA, Polynomial.natDegree_mul hXm1_ne (fun h0 ↦ hA0 (by simp [h0])),
        Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hm),
        Polynomial.natDegree_X_pow]
    have hA_lt_d : A.natDegree < d := by omega
    have hEq_split : ∀ N : ℕ, k = N → toLInf K (Polynomial.X ^ N *
        (Polynomial.expand K 2 A + Polynomial.X * Polynomial.expand K 2 B)) *
          (toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ) = substSqRingHom K (toLInf K P₀) +
            HahnSeries.single (-1) 1 * substSqRingHom K (toLInf K P₁) + R := fun N hNk ↦ by
      have hM_fac : M = (Polynomial.X ^ (2 * m) + 1) *
          (Polynomial.expand K 2 A + Polynomial.X * Polynomial.expand K 2 B) := by
        rw [eq_expandTwo_evenPart_add_X_mul_oddPart M, hA, hB, map_mul, map_mul,
          show Polynomial.expand K 2 (Polynomial.X ^ m + 1) = Polynomial.X ^ (2 * m) + 1 by
            rw [map_add, map_pow, map_one, Polynomial.expand_X, ← pow_mul]]; ring
      rw [show toLInf K (Polynomial.X ^ N *
          (Polynomial.expand K 2 A + Polynomial.X * Polynomial.expand K 2 B)) *
            (toLInf K (Polynomial.X ^ (2 * m) + 1) * Ψ) =
          toLInf K (Polynomial.X ^ k * M) * Ψ by rw [hNk, hM_fac]; simp only [map_mul]; ring,
        hEq_PR, eq_expandTwo_evenPart_add_X_mul_oddPart P, map_add, map_mul, toLInf_X,
        ← substSq_toLInf, ← substSq_toLInf]
    have hfinish : ∀ (r : ℕ) (Q : K[X]) (S : LaurentSeries K),
        toLInf K (Polynomial.X ^ r * A) * Ψ = toLInf K Q + S →
        (∀ i : ℤ, i ≤ (A.natDegree : ℤ) + 2 * m → S.coeff i = 0) → False :=
      fun r Q S hA_eq hS_vanish ↦ by
        obtain ⟨j, hj_le, hj_ne⟩ := ih A.natDegree hA_lt_d r A rfl hA0
        exact ((infPolyPart_eq_and_infFracPart_eq_of_eq_add hA_eq
          fun i hi ↦ hS_vanish i (by omega)).2 ▸ hj_ne) (hS_vanish j hj_le)
    rcases Nat.even_or_odd k with ⟨r, hk⟩ | ⟨r, hk⟩
    · obtain ⟨hEven, -⟩ := mahler_split_core hMahler (toLInf_pow_even_split r A B)
        (hEq_split (2 * r) (by omega))
      exact hfinish r (P₀ - Polynomial.X ^ (r + 1) * G * B) (evenPartLaurent R)
        (by simp only [map_sub, map_mul, map_pow, pow_succ] at hEven ⊢; linear_combination hEven)
        fun _ _ ↦ evenPartLaurent_coeff_eq_zero_of_le hcontra (by omega)
    · obtain ⟨-, hOdd⟩ := mahler_split_core hMahler (toLInf_pow_odd_split r A B)
        (hEq_split (2 * r + 1) hk)
      exact hfinish r (P₁ - Polynomial.X ^ (r + 1) * G * B) (oddPartLaurent R)
        (by simp only [map_sub, map_mul, map_pow, pow_succ] at hOdd ⊢; linear_combination hOdd)
        fun _ _ ↦ oddPartLaurent_coeff_eq_zero_of_le hcontra (by omega)

end MahlerDescent

/-! ### Arithmetic criterion for `ZMod p` and the paperfolding Mahler polynomial -/

section ZModCriterion

/-- The paperfolding Mahler polynomial
$G_n(T) = \sum_{j=0}^{2^n - 1} j \, T^{2^n - 1 - j} \in K[T]$. -/
noncomputable def paperfoldingMahlerPoly (K : Type*) [Semiring K] (n : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (2 ^ n), (j : K) • Polynomial.X ^ (2 ^ n - 1 - j)

lemma paperfoldingMahlerPoly_def (K : Type*) [Semiring K] (n : ℕ) : paperfoldingMahlerPoly K n =
    ∑ j ∈ Finset.range (2 ^ n), (j : K) • Polynomial.X ^ (2 ^ n - 1 - j) := rfl

@[simp, grind =] theorem eval_paperfoldingMahlerPoly {K : Type*} [CommSemiring K] (n : ℕ)
    (x : K) : (paperfoldingMahlerPoly K n).eval x =
      ∑ j ∈ Finset.range (2 ^ n), (j : K) * x ^ (2 ^ n - 1 - j) := by
  rw [paperfoldingMahlerPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]

private lemma two_mul_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with | zero => omega | succ n => simp [pow_succ, mul_comm]

private lemma splits_and_nodup_roots_X_pow_add_one_zmod {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hdvd : 2 ^ n ∣ p - 1) :
    (Polynomial.X ^ (2 ^ (n - 1)) + 1 : (ZMod p)[X]).Splits ∧
      (Polynomial.X ^ (2 ^ (n - 1)) + 1 : (ZMod p)[X]).roots.Nodup := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (Polynomial.X ^ (2 ^ 0) + 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (-1) by
      rw [pow_zero, pow_one, map_neg, map_one, sub_neg_eq_add], Polynomial.roots_X_sub_C]
    exact ⟨Polynomial.Splits.X_sub_C (-1), Multiset.nodup_singleton _⟩
  · have hdvd1 : (Polynomial.X ^ (2 ^ (n - 1)) + 1 : (ZMod p)[X]) ∣
        Polynomial.X ^ (2 ^ n) - 1 := ⟨Polynomial.X ^ (2 ^ (n - 1)) - 1, by
      rw [← two_mul_two_pow_sub_one hn, mul_comm 2, pow_mul]; ring⟩
    have hdvd2 : (Polynomial.X ^ (2 ^ n) - 1 : (ZMod p)[X]) ∣ Polynomial.X ^ (p - 1) - 1 := by
      obtain ⟨k, hk⟩ := hdvd; rw [hk, pow_mul]
      simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ (2 ^ n) : (ZMod p)[X]) 1 k
    have hdvd_all := hdvd1.trans (hdvd2.trans ⟨Polynomial.X, by
      have := (Nat.Prime.one_lt (Fact.out : Nat.Prime p)).le
      rw [sub_mul, ← pow_succ, show (p - 1) + 1 = p by omega, one_mul]⟩)
    have hne : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero (by simpa [ZMod.card] using Nat.Prime.one_lt Fact.out)
    have hroots : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots = Finset.univ.val := by
      simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    have hsplits_all : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Splits := by
      rw [Polynomial.splits_iff_card_roots, hroots,
        show (Finset.univ.val : Multiset (ZMod p)).card = Finset.univ.card from rfl,
        Finset.card_univ, ZMod.card,
        Polynomial.natDegree_X_pow_sub_X (Nat.Prime.one_lt Fact.out)]
    exact ⟨hsplits_all.of_dvd hne hdvd_all, Multiset.nodup_of_le
      (Polynomial.roots.le_of_dvd hne hdvd_all) (hroots ▸ Finset.univ.nodup)⟩

private lemma not_sq_eq_of_pow_eq_neg_one_zmod {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (hdvd : 2 ^ n ∣ p - 1) (hndvd : ¬ 2 ^ (n + 1) ∣ p - 1)
    {ζ : ZMod p} (hζ : ζ ^ (2 ^ (n - 1)) = -1) : ∀ α : ZMod p, α ^ 2 ≠ ζ := by
  intro α hα
  have h2z : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at h0
    have hp2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) h0) (Nat.Prime.two_le Fact.out)
    have h1 : 2 ^ n ≤ 2 - 1 := by simpa [hp2] using Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2; omega
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow (by decide : 2 ≠ 0)] at hα
    rw [← hα, zero_pow (pow_pos (by decide) _).ne'] at hζ
    exact one_ne_zero (by rw [← neg_neg (1 : ZMod p), ← hζ, neg_zero])
  obtain ⟨k, hk⟩ := hdvd
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun ⟨j, hj⟩ ↦
    hndvd ⟨j, by rw [hk, hj, pow_succ]; ring⟩
  have h1 : (1 : ZMod p) = -1 := (ZMod.pow_card_sub_one_eq_one hα0).symm.trans
    (by rw [hk, ← two_mul_two_pow_sub_one hn, mul_assoc, pow_mul, pow_mul, hα, hζ,
      hk_odd.neg_one_pow])
  exact h2z (by linear_combination h1)

private lemma mul_sum_range_sub_telescoping {K : Type*} [CommRing K] (x : K) (N : ℕ) :
    (x - 1) * ∑ j ∈ Finset.range N, (j : K) * x ^ (N - 1 - j) =
      (∑ m ∈ Finset.range N, x ^ m) - (N : K) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum : ∑ j ∈ Finset.range (N + 1), (j : K) * x ^ (N + 1 - 1 - j) =
        (∑ j ∈ Finset.range N, (j : K) * x ^ (N - 1 - j)) * x + (N : K) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        Finset.sum_mul]
      refine congrArg (· + (N : K)) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [mul_assoc, ← pow_succ, show N - 1 - j + 1 = N - j by rw [Finset.mem_range] at hj; omega]
    have hgeom :
        (∑ m ∈ Finset.range N, x ^ m) * x + 1 = ∑ m ∈ Finset.range (N + 1), x ^ m := by
      rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun m _ ↦ (pow_succ x m).symm)
    rw [hsum, mul_add, ← mul_assoc, ih, Nat.cast_add, Nat.cast_one]; linear_combination hgeom

private lemma mul_eval_paperfoldingMahlerPoly_of_pow_eq_neg_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) {ζ : K} (hζ : ζ ^ (2 ^ (n - 1)) = -1) :
    (ζ - 1) * (paperfoldingMahlerPoly K n).eval ζ = -((2 ^ n : ℕ) : K) := by
  have hζne : ζ - 1 ≠ 0 := fun h0 ↦ h2 (by
    rw [sub_eq_zero.mp h0, one_pow] at hζ; rw [← one_add_one_eq_two]; linear_combination hζ)
  have hζ_pow : ζ ^ (2 ^ n) = 1 := by
    rw [← two_mul_two_pow_sub_one hn, mul_comm 2, pow_mul, hζ, neg_one_sq]
  have hsum_geom : ∑ m ∈ Finset.range (2 ^ n), ζ ^ m = 0 :=
    (mul_eq_zero.mp (by rw [mul_geom_sum, hζ_pow, sub_self])).resolve_left hζne
  rw [eval_paperfoldingMahlerPoly, mul_sum_range_sub_telescoping, hsum_geom, zero_sub]

/-- **Arithmetic criterion over `ZMod p`**: for any odd prime $p$ and $n \ge 1$ with
$2^n \mid p - 1$ and $2^{n+1} \nmid p - 1$, `paperfoldingMahlerPoly (ZMod p) n` satisfies
`IsNonSquareDivisible (2^(n-1))`. -/
theorem isNonSquareDivisible_paperfoldingPoly_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (hn : 1 ≤ n) (hdvd : 2 ^ n ∣ p - 1) (hndvd : ¬ 2 ^ (n + 1) ∣ p - 1) :
    IsNonSquareDivisible (2 ^ (n - 1)) (paperfoldingMahlerPoly (ZMod p) n) := by
  set m := 2 ^ (n - 1); set G := paperfoldingMahlerPoly (ZMod p) n
  have h2z : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at h0
    exact hp2 ((Nat.dvd_prime Fact.out).mp h0 |>.resolve_left (Fact.out : Nat.Prime p).ne_one)
  obtain ⟨hsplits, hnodup⟩ := splits_and_nodup_roots_X_pow_add_one_zmod (p := p) hdvd
  have hXm1_ne : (Polynomial.X ^ m + 1 : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (Nat.ne_of_gt (Nat.one_le_pow (n - 1) 2 (by decide))).symm,
      Polynomial.coeff_one, zero_add, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  intro M₀ M₁ h_dvd
  have hroot : ∀ ζ ∈ (Polynomial.X ^ m + 1 : (ZMod p)[X]).roots,
      M₀.eval ζ = 0 ∧ M₁.eval ζ = 0 := fun ζ hζ ↦ by
    have hζ_pow : ζ ^ m = -1 := by
      have hr := (Polynomial.mem_roots hXm1_ne).mp hζ
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hr; exact eq_neg_of_add_eq_zero_left hr
    have hG_ne : G.eval ζ ≠ 0 := fun h0 ↦ by
      have hmul := mul_eval_paperfoldingMahlerPoly_of_pow_eq_neg_one h2z hn hζ_pow
      rw [h0, mul_zero] at hmul
      exact (by push_cast; exact neg_ne_zero.mpr (pow_ne_zero n h2z) :
        -((2 ^ n : ℕ) : ZMod p) ≠ 0) hmul.symm
    have heval0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h_dvd (by
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        hζ_pow, neg_add_cancel])
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_pow] at heval0
    have hdiff0 := (mul_eq_zero.mp heval0).resolve_left hG_ne
    have hM1_0 : M₁.eval ζ = 0 := by
      by_contra hM1_ne
      refine not_sq_eq_of_pow_eq_neg_one_zmod hn hdvd hndvd hζ_pow
        (M₀.eval ζ * (M₁.eval ζ)⁻¹) ?_
      have hsq : ζ * (M₁.eval ζ) ^ 2 = (M₀.eval ζ) ^ 2 := sub_eq_zero.mp hdiff0
      calc (M₀.eval ζ * (M₁.eval ζ)⁻¹) ^ 2
          = (M₀.eval ζ) ^ 2 * ((M₁.eval ζ) ^ 2)⁻¹ := by ring
        _ = (ζ * (M₁.eval ζ) ^ 2) * ((M₁.eval ζ) ^ 2)⁻¹ := by rw [← hsq]
        _ = ζ := by field_simp [hM1_ne]
    refine ⟨?_, hM1_0⟩
    rw [hM1_0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub, neg_eq_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0)] at hdiff0; exact hdiff0
  have hdvd_of : ∀ Q : (ZMod p)[X],
      (∀ ζ ∈ (Polynomial.X ^ m + 1 : (ZMod p)[X]).roots, Q.eval ζ = 0) →
      (Polynomial.X ^ m + 1 : (ZMod p)[X]) ∣ Q := fun Q hQ ↦ by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · refine hsplits.dvd_of_roots_le_roots hXm1_ne (Multiset.le_iff_count.mpr fun a ↦ ?_)
      by_cases ha : a ∈ (Polynomial.X ^ m + 1 : (ZMod p)[X]).roots
      · have := Multiset.nodup_iff_count_le_one.mp hnodup a
        have := Multiset.count_pos.mpr ((Polynomial.mem_roots hQ0).mpr (hQ a ha)); omega
      · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _
  exact ⟨hdvd_of M₀ fun ζ hζ ↦ (hroot ζ hζ).1,
    hdvd_of M₁ fun ζ hζ ↦ (hroot ζ hζ).2⟩

/-- Descent consequence for a series $\Theta \in K((T^{-1}))$ when
$\Psi = (T^{2^n} - 1)\Theta$ satisfies the Mahler equation at $m = 2^{n-1}$ and
`IsNonSquareDivisible (2^(n-1)) G`. -/
theorem mahler_littlewood_descent_of_mul_sub_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {G : K[X]} {Ψ Θ : LaurentSeries K}
    (hΨ_eq : Ψ = RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K)
      (Polynomial.X ^ (2 ^ n) - 1)) * Θ)
    (hMahler :
      RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ (2 ^ n) + 1)) * Ψ =
      substSqRingHom K Ψ +
        RatFunc.toLaurentInf K
          (algebraMap K[X] (RatFunc K) (Polynomial.X * Polynomial.expand K 2 G)))
    (hns : IsNonSquareDivisible (2 ^ (n - 1)) G) :
    ∀ (k : ℕ) (M : K[X]), M.coeff 0 ≠ 0 →
      infFracPart K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K)
        (Polynomial.X ^ k * M)) * Θ) ≠ 0 ∧
      -((M.natDegree : ℤ) + 2 ^ (n + 1)) ≤
        infDeg (infFracPart K (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K)
          (Polynomial.X ^ k * M)) * Θ)) := by
  have hm : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have h2m := two_mul_two_pow_sub_one hn; rw [← h2m] at hMahler
  intro k M hM0; obtain ⟨hR1_ne, hR1_deg⟩ := mahler_littlewood_descent hm hMahler hns k M hM0
  set RΘ := infFracPart K (toLInf K (Polynomial.X ^ k * M) * Θ)
  set PΘ := infPolyPart K (toLInf K (Polynomial.X ^ k * M) * Θ)
  set RΨ := infFracPart K (toLInf K (Polynomial.X ^ k * M) * Ψ)
  have hRΨ_eq : RΨ = infFracPart K (toLInf K (Polynomial.X ^ (2 ^ n) - 1) * RΘ) := by
    have hPR : toLInf K (Polynomial.X ^ k * M) * Θ = toLInf K PΘ + RΘ :=
      (toLaurentInf_infPolyPart_add_infFracPart _).symm
    change Ψ = toLInf K (Polynomial.X ^ (2 ^ n) - 1) * Θ at hΨ_eq
    change infFracPart K (toLInf K (Polynomial.X ^ k * M) * Ψ) = _
    rw [show toLInf K (Polynomial.X ^ k * M) * Ψ =
        toLInf K (Polynomial.X ^ (2 ^ n) - 1) * RΘ +
        toLInf K ((Polynomial.X ^ (2 ^ n) - 1) * PΘ) by
      rw [hΨ_eq, show toLInf K (Polynomial.X ^ k * M) *
          (toLInf K (Polynomial.X ^ (2 ^ n) - 1) * Θ) =
          toLInf K (Polynomial.X ^ (2 ^ n) - 1) * (toLInf K (Polynomial.X ^ k * M) * Θ) by ring,
        hPR, map_mul]; ring]
    exact infFracPart_add_toLaurentInf_poly _ _
  have hex : ∃ j : ℤ, j ≤ (M.natDegree : ℤ) + 2 ^ (n + 1) ∧ RΘ.coeff j ≠ 0 := by
    by_contra hcontra; push Not at hcontra
    have hdeg_sub : (Polynomial.X ^ (2 ^ n) - 1 : K[X]).natDegree ≤ 2 ^ n :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hpow_sum : (2 ^ (n + 1) : ℤ) = (2 ^ n : ℤ) + (2 ^ n : ℤ) := by rw [pow_succ]; ring
    have h2m_z : (2 * (2 ^ (n - 1) : ℕ) : ℤ) = (2 ^ n : ℤ) := by exact_mod_cast h2m
    have hord_lt : (M.natDegree : ℤ) + 2 ^ n < RΨ.order := by
      by_contra hle; push Not at hle
      have hlc : RΨ.coeff RΨ.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hR1_ne
      refine hlc ?_; rw [hRΨ_eq, coeff_infFracPart]; split_ifs
      · exact coeff_toLInf_mul_eq_zero_of_le (Polynomial.X ^ (2 ^ n) - 1)
          (B := (M.natDegree : ℤ) + 2 ^ (n + 1)) hcontra (by rw [← hRΨ_eq]; omega)
      · rfl
    change -((M.natDegree : ℤ) + 2 * (2 ^ (n - 1) : ℕ)) ≤ infDeg RΨ at hR1_deg
    rw [infDeg_def, h2m_z] at hR1_deg; omega
  obtain ⟨j, hj_le, hj_ne⟩ := hex
  refine ⟨fun h0 ↦ hj_ne (by change RΘ = 0 at h0; rw [h0, HahnSeries.coeff_zero]), ?_⟩
  have hord := HahnSeries.order_le_of_coeff_ne_zero hj_ne
  change -((M.natDegree : ℤ) + 2 ^ (n + 1)) ≤ infDeg RΘ; rw [infDeg_def]; omega

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: over `ZMod 3` ($3 \equiv 3 \pmod 4$). -/
theorem isNonSquareDivisible_paperfoldingPoly_zmod3_one :
    IsNonSquareDivisible 1 (paperfoldingMahlerPoly (ZMod 3) 1) :=
  isNonSquareDivisible_paperfoldingPoly_zmod 3 (by decide) 1 le_rfl (by decide) (by decide)

/-- Positive witness: over `ZMod 7` ($7 \equiv 3 \pmod 4$). -/
theorem isNonSquareDivisible_paperfoldingPoly_zmod7_one :
    IsNonSquareDivisible 1 (paperfoldingMahlerPoly (ZMod 7) 1) :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  isNonSquareDivisible_paperfoldingPoly_zmod 7 (by decide) 1 le_rfl (by decide) (by decide)

/-- Positive witness: over `ZMod 11` ($11 \equiv 3 \pmod 4$). -/
theorem isNonSquareDivisible_paperfoldingPoly_zmod11_one :
    IsNonSquareDivisible 1 (paperfoldingMahlerPoly (ZMod 11) 1) :=
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  isNonSquareDivisible_paperfoldingPoly_zmod 11 (by decide) 1 le_rfl (by decide) (by decide)

/-- Positive witness: over `ZMod 5` ($5 \equiv 5 \pmod 8$). -/
theorem isNonSquareDivisible_paperfoldingPoly_zmod5_two :
    IsNonSquareDivisible 2 (paperfoldingMahlerPoly (ZMod 5) 2) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  isNonSquareDivisible_paperfoldingPoly_zmod 5 (by decide) 2 (by decide) (by decide) (by decide)

/-- Negative witness: over `ZMod 5` ($4 \mid 5 - 1$), $-1 = 2^2$ is a square. -/
theorem not_isNonSquareDivisible_paperfoldingPoly_zmod5_one :
    ¬ IsNonSquareDivisible 1 (paperfoldingMahlerPoly (ZMod 5) 1) := by
  have h2sq : ((2 : ZMod 5) ^ 2) = -1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hdvd : (Polynomial.X ^ 1 + 1 : (ZMod 5)[X]) ∣ paperfoldingMahlerPoly (ZMod 5) 1 *
      (Polynomial.X * (Polynomial.C 1) ^ 2 - (Polynomial.C 2) ^ 2) :=
    ⟨paperfoldingMahlerPoly (ZMod 5) 1, by
      rw [pow_one, map_one, one_pow, mul_one, show (Polynomial.C (2 : ZMod 5)) ^ 2 = -1 by
        rw [← map_pow, h2sq, map_neg, map_one]]; ring⟩
  have hle := Polynomial.natDegree_le_of_dvd (h _ _ hdvd).2 (by simp)
  rw [pow_one, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, Polynomial.natDegree_C] at hle
  omega

end ZModCriterion

end LaurentSeries
