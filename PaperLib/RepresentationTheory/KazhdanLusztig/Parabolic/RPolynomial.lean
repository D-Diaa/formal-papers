module

public import PaperLib.RepresentationTheory.KazhdanLusztig.Parabolic.HeckeModule

/-!
# Deodhar Parabolic $R$-Polynomials and the Parabolic Bruhat $P$-Kernel

For any Coxeter system `cs : CoxeterSystem M W`, any standard parabolic subset `J : Set B`, and
Deodhar's parameter $x \in \{-1, q\}$, this module defines Deodhar's parabolic $R$-polynomials
$R^{J, x}_{u, v}(q) \in \mathbb{Z}[q]$ (`CoxeterSystem.parabolicRPoly`), establishes their support
and degree bounds, empty-parabolic specialization, evaluation at $q = v^2$, grade-reflection
duality between $x = q$ and $x = -1$, ordinary and parabolic three-case left recurrences, and
realizes $R^{J, x}$ as a two-sided Stanley $P$-kernel `CoxeterSystem.parabolicBruhatPKernel` on
the graded Bruhat poset `cs.MinCosetRep J`.

## Main declarations

* `CoxeterSystem.parabolicRPoly`, `CoxeterSystem.parabolicRPoly_eq_sum_bruhatIccFinset`,
  `CoxeterSystem.parabolicRPoly_empty`, `CoxeterSystem.eval₂_T_two_parabolicRPoly`,
  `CoxeterSystem.reflect_parabolicRPoly`.
* `CoxeterSystem.bruhatRPoly_simple_mul`, `CoxeterSystem.parabolicRPoly_simple_mul`.
* `CoxeterSystem.parabolicBruhatPKernel`, `CoxeterSystem.isPKernel_parabolicBruhatPKernel`.
-/

public section

open CoxeterSystem Finset LaurentPolynomial PaperLib
open scoped Polynomial CoxeterSystem.Parabolic

namespace CoxeterSystem

/-! ### 4. Deodhar Parabolic $R$-Polynomials & Parabolic Bruhat $P$-Kernel -/
section ParabolicRPolyAndPKernel
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
private lemma reflect_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).reflect d = ∑ i ∈ s, (f i).reflect d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]

private lemma reflect_add_left {a b : ℕ} {p : ℤ[X]} (hdeg : p.natDegree ≤ b) :
    p.reflect (a + b) = Polynomial.X ^ a * p.reflect b := by
  ext k; rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow_mul']
  by_cases hka : a ≤ k
  · rw [ite_eq_left hka, Polynomial.coeff_reflect]
    by_cases hkab : k ≤ a + b
    · rw [Polynomial.revAt_le hkab, Polynomial.revAt_le (by omega)]; congr 1; omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [ite_eq_right hka, Polynomial.revAt_le (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma eval₂_T_two_injective :
    Function.Injective (Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ)) := fun p q hpq ↦ by
  have hev (r : ℤ[X]) (k : ℕ) : (Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ) r).coeff
      (2 * (k : ℤ)) = r.coeff k := by
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, Polynomial.coeff_add]
    | monomial n a =>
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, T_pow, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
      by_cases h : n = k <;> simp [h] <;> omega
  ext k; rw [← hev p k, ← hev q k, hpq]

/-- Evaluation at $q = v^2$ of the parabolic coset $R$-polynomial sum for any $u \in W^J$ and
$t \in W$. -/
theorem eval₂_T_two_coset_sum {J : Set B} (x : ParabolicKLType)
    [DecidablePred (· ∈ cs.parabolic J)] (u : cs.MinCosetRep J) (t : W) :
    Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ)
        (∑ y ∈ (cs.bruhatIccFinset u.1 t).filter (fun y ↦ u.1⁻¹ * y ∈ cs.parabolic J),
          x.rPolyWeight ^ (cs.length y - cs.length u.1) * cs.bruhatRPoly y t) =
      T ((cs.length t - cs.length u.1 : ℕ) : ℤ) *
        cs.parabolicHeckeProj J x (IwahoriHeckeAlgebra.klHeckeBar M ℤ
          (IwahoriHeckeAlgebra.Tw (IwahoriHeckeAlgebra.soergelParam ℤ) cs t)) u := by
  let ev := Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ)
  change ev _ = _; rw [map_sum, cs.parabolicHeckeProj_klHeckeBar_Tw_apply x u t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨huy, hyt⟩ := cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1
  have hl1 := huy.length_le; have hl2 := hyt.length_le
  have hev := cs.eval₂_T_two_bruhatRPoly ℤ hyt
  simp only [Int.castRingHom_int, RingHom.comp_id] at hev
  rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, x.eval₂_T_two_rPolyWeight, hev, mul_pow, T_pow,
    show (T ((cs.length t - cs.length u.1 : ℕ) : ℤ) : LaurentPolynomial ℤ) =
      T ((cs.length y - cs.length u.1 : ℕ) * (1 : ℤ)) * T ((cs.length t - cs.length y : ℕ) : ℤ) by
      rw [← T_add]; congr 1; omega]; ring

/-- Deodhar's parabolic $R$-polynomial $R^{J, x}_{u, v}(q) \in \mathbb{Z}[q]$, defined on
$W^J \times W^J$ by $\sum_{u \le y \le v,\; u^{-1} y \in W_J} (-x)^{\ell(y) - \ell(u)} R_{y, v}$
and $0$ outside $W^J \times W^J$. -/
noncomputable def parabolicRPoly (J : Set B) (x : ParabolicKLType) (u v : W) : ℤ[X] :=
  if @Decidable.decide (cs.IsMinimalCosetRep J u ∧ cs.IsMinimalCosetRep J v)
      (Classical.propDecidable _) then
    ∑ y ∈ @Finset.filter W (fun y ↦ u⁻¹ * y ∈ cs.parabolic J) (Classical.decPred _)
        (cs.bruhatIccFinset u v),
      x.rPolyWeight ^ (cs.length y - cs.length u) * cs.bruhatRPoly y v
  else 0

/-- Definitional expansion of `cs.parabolicRPoly`. -/
lemma parabolicRPoly_def (J : Set B) (x : ParabolicKLType)
    [DecidablePred (cs.IsMinimalCosetRep J)] [DecidablePred (· ∈ cs.parabolic J)] (u v : W) :
    cs.parabolicRPoly J x u v =
      if cs.IsMinimalCosetRep J u ∧ cs.IsMinimalCosetRep J v then
        ∑ y ∈ (cs.bruhatIccFinset u v).filter (fun y ↦ u⁻¹ * y ∈ cs.parabolic J),
          x.rPolyWeight ^ (cs.length y - cs.length u) * cs.bruhatRPoly y v
      else 0 := by
  simp only [parabolicRPoly, decide_eq_true_iff]; split_ifs; · congr 1; ext y; simp
  · rfl

/-- Coset-sum formula for `cs.parabolicRPoly` on minimal coset representatives $u, v \in W^J$. -/
theorem parabolicRPoly_eq_sum_bruhatIccFinset {J : Set B} (x : ParabolicKLType)
    [DecidablePred (· ∈ cs.parabolic J)] {u v : W}
    (hu : cs.IsMinimalCosetRep J u) (hv : cs.IsMinimalCosetRep J v) :
    cs.parabolicRPoly J x u v =
      ∑ y ∈ (cs.bruhatIccFinset u v).filter (fun y ↦ u⁻¹ * y ∈ cs.parabolic J),
        x.rPolyWeight ^ (cs.length y - cs.length u) * cs.bruhatRPoly y v := by
  classical
  have h := cs.parabolicRPoly_def J x u v; rw [ite_eq_left ⟨hu, hv⟩] at h
  exact h.trans (Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl)

/-- Support vanishing $R^{J, x}_{u, v}(q) = 0$ whenever $u \not\le v$. -/
theorem parabolicRPoly_eq_zero_of_not_bruhatLE (J : Set B) (x : ParabolicKLType) {u v : W}
    (huv : ¬cs.BruhatLE u v) : cs.parabolicRPoly J x u v = 0 := by
  classical rw [cs.parabolicRPoly_def, cs.bruhatIccFinset_eq_empty_of_not_bruhatLE huv]; simp

/-- Vanishing $R^{J, x}_{u, v}(q) = 0$ whenever $u \notin W^J$. -/
theorem parabolicRPoly_eq_zero_of_not_isMinimalCosetRep_left {J : Set B} (x : ParabolicKLType)
    {u v : W} (hu : ¬cs.IsMinimalCosetRep J u) : cs.parabolicRPoly J x u v = 0 := by
  classical rw [cs.parabolicRPoly_def, ite_eq_right (fun h ↦ hu h.1)]

/-- Vanishing $R^{J, x}_{u, v}(q) = 0$ whenever $v \notin W^J$. -/
theorem parabolicRPoly_eq_zero_of_not_isMinimalCosetRep_right {J : Set B} (x : ParabolicKLType)
    {u v : W} (hv : ¬cs.IsMinimalCosetRep J v) : cs.parabolicRPoly J x u v = 0 := by
  classical rw [cs.parabolicRPoly_def, ite_eq_right (fun h ↦ hv h.2)]

/-- Diagonal normalization $R^{J, x}_{u, u}(q) = 1$ for $u \in W^J$. -/
@[grind =] theorem parabolicRPoly_self {J : Set B} (x : ParabolicKLType) {u : W}
    (hu : cs.IsMinimalCosetRep J u) : cs.parabolicRPoly J x u u = 1 := by
  classical
  rw [cs.parabolicRPoly_eq_sum_bruhatIccFinset x hu hu, cs.bruhatIccFinset_self,
    Finset.filter_singleton, ite_eq_left (by simp), Finset.sum_singleton]; simp

/-- Degree bound $\deg R^{J, x}_{u, v} \le \ell(v) - \ell(u)$. -/
theorem natDegree_parabolicRPoly_le (J : Set B) (x : ParabolicKLType) (u v : W) :
    (cs.parabolicRPoly J x u v).natDegree ≤ cs.length v - cs.length u := by
  classical
  rw [cs.parabolicRPoly_def]; split_ifs with hmin
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun y hy ↦ ?_⟩
    dsimp only [Function.comp_apply]
    obtain ⟨huy, hyv⟩ := cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1
    have hdeg_w : x.rPolyWeight.natDegree ≤ 1 := by cases x <;> simp
    have h1 := Polynomial.natDegree_mul_le (p := x.rPolyWeight ^ (cs.length y - cs.length u))
      (q := cs.bruhatRPoly y v)
    have h2 := Polynomial.natDegree_pow_le (p := x.rPolyWeight) (n := cs.length y - cs.length u)
    have h3 := cs.natDegree_bruhatRPoly_le y v
    have hl1 := huy.length_le; have hl2 := hyv.length_le
    have h4 : (cs.length y - cs.length u) * x.rPolyWeight.natDegree ≤ cs.length y - cs.length u :=
      (Nat.mul_le_mul_left _ hdeg_w).trans_eq (Nat.mul_one _)
    omega
  · simp

/-- Empty-parabolic specialization: $R^{\emptyset, x}_{u, v}(q) = R_{u, v}(q)$ for both $x$. -/
theorem parabolicRPoly_empty (x : ParabolicKLType) (u v : W) :
    cs.parabolicRPoly (∅ : Set B) x u v = cs.bruhatRPoly u v := by
  classical
  by_cases huv : cs.BruhatLE u v
  · rw [cs.parabolicRPoly_eq_sum_bruhatIccFinset x (cs.isMinimalCosetRep_empty u)
      (cs.isMinimalCosetRep_empty v)]
    have hfilt : (cs.bruhatIccFinset u v).filter (fun y ↦ u⁻¹ * y ∈ cs.parabolic ∅) = {u} := by
      ext y; simp only [Finset.mem_filter, cs.mem_bruhatIccFinset_iff, cs.parabolic_empty,
        Subgroup.mem_bot, inv_mul_eq_one, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨⟨h ▸ cs.bruhatLE_refl u, h ▸ huv⟩, h.symm⟩⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · rw [cs.parabolicRPoly_eq_zero_of_not_bruhatLE _ _ huv,
      cs.bruhatRPoly_eq_zero_of_not_bruhatLE huv]

/-- Substitution bridge $R^{J, x}_{u, v}(v^2) = v^{\ell(v) - \ell(u)} r^{J, x}_{u, v}(v)$. -/
theorem eval₂_T_two_parabolicRPoly {J : Set B} (x : ParabolicKLType) (u v : cs.MinCosetRep J) :
    Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) (cs.parabolicRPoly J x u.1 v.1) =
      T ((cs.length v.1 - cs.length u.1 : ℕ) : ℤ) * cs.parabolicSoergelRPoly J x u v := by
  classical
  rw [cs.parabolicRPoly_eq_sum_bruhatIccFinset x u.2 v.2, cs.eval₂_T_two_coset_sum x u v.1,
    cs.parabolicSoergelRPoly_def, cs.parabolicHeckeBar_single, map_one, one_smul]

/-- **Grade-reflection duality for parabolic $R$-polynomials**:
$q^{\ell(v) - \ell(u)} R^{J, x}_{u, v}(q^{-1}) = (-1)^{\ell(v) - \ell(u)}
R^{J, x^\vee}_{u, v}(q)$. -/
theorem reflect_parabolicRPoly (J : Set B) (x : ParabolicKLType) (u v : W) :
    (cs.parabolicRPoly J x u v).reflect (cs.length v - cs.length u) =
      (-1 : ℤ) ^ (cs.length v - cs.length u) • cs.parabolicRPoly J x.dual u v := by
  classical
  by_cases hu : cs.IsMinimalCosetRep J u
  · by_cases hv : cs.IsMinimalCosetRep J v
    · rw [cs.parabolicRPoly_eq_sum_bruhatIccFinset x hu hv,
        cs.parabolicRPoly_eq_sum_bruhatIccFinset x.dual hu hv, reflect_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨huy, hyv⟩ := cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1
      have hl1 := huy.length_le; have hl2 := hyv.length_le
      have hdeg := cs.natDegree_bruhatRPoly_le y v
      have hadd : cs.length v - cs.length u =
          (cs.length y - cs.length u) + (cs.length v - cs.length y) := by omega
      cases x with
      | negOne =>
        rw [ParabolicKLType.rPolyWeight_negOne, one_pow, one_mul, ParabolicKLType.dual_negOne,
          ParabolicKLType.rPolyWeight_q, hadd, reflect_add_left hdeg, cs.reflect_bruhatRPoly,
          neg_pow (Polynomial.X : ℤ[X]), zsmul_eq_mul, zsmul_eq_mul, pow_add]
        push_cast; ring_nf
        rw [show (-1 : ℤ[X]) ^ ((cs.length y - cs.length u) * 2) = 1 by
          rw [mul_comm, pow_mul]; norm_num, mul_one]
      | q =>
        rw [ParabolicKLType.rPolyWeight_q, ParabolicKLType.dual_q,
          ParabolicKLType.rPolyWeight_negOne, one_pow, one_mul, neg_pow, mul_assoc,
          show (-1 : ℤ[X]) ^ (cs.length y - cs.length u) =
            Polynomial.C ((-1 : ℤ) ^ (cs.length y - cs.length u)) by simp,
          Polynomial.reflect_C_mul, hadd, Polynomial.reflect_mul _ _
            (Polynomial.natDegree_X_pow_le _) hdeg, Polynomial.reflect_monomial,
          Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, one_mul, cs.reflect_bruhatRPoly,
          zsmul_eq_mul, zsmul_eq_mul, pow_add]
        push_cast; simp only [map_pow, map_neg, map_one, mul_assoc]
    · simp [cs.parabolicRPoly_eq_zero_of_not_isMinimalCosetRep_right _ hv]
  · simp [cs.parabolicRPoly_eq_zero_of_not_isMinimalCosetRep_left _ hu]

/-- Classical left recurrence for `cs.bruhatRPoly` when `cs.IsLeftDescent v i`. -/
theorem bruhatRPoly_simple_mul {u v : W} {i : B} (hi : cs.IsLeftDescent v i)
    [Decidable (cs.IsLeftDescent u i)] :
    cs.bruhatRPoly u v =
      if cs.IsLeftDescent u i then cs.bruhatRPoly (cs.simple i * u) (cs.simple i * v)
      else Polynomial.X * cs.bruhatRPoly (cs.simple i * u) (cs.simple i * v) +
        (Polynomial.X - 1) * cs.bruhatRPoly u (cs.simple i * v) := by
  have hv'_nd : ¬cs.IsLeftDescent (cs.simple i * v) i :=
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
  have hv'_le : cs.BruhatLE (cs.simple i * v) v := by
    simpa [cs.simple_mul_simple_cancel_left] using
      (cs.bruhatLE_refl (cs.simple i * v)).bruhatLE_simple_mul hv'_nd
  have hv_len := cs.isLeftDescent_iff.mp hi
  by_cases huv : cs.BruhatLE u v
  · apply eval₂_T_two_injective
    change Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) _ =
      Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) _
    have hev {a b : W} (h : cs.BruhatLE a b) :
        Polynomial.eval₂ C (T 2 : LaurentPolynomial ℤ) (cs.bruhatRPoly a b) =
          T ↑(cs.length b - cs.length a) * cs.soergelRPoly ℤ a b := by
      simpa [Int.castRingHom_int] using cs.eval₂_T_two_bruhatRPoly ℤ h
    have hrec := cs.soergelRPoly_simple_mul ℤ hv'_nd u
    rw [cs.simple_mul_simple_cancel_left] at hrec
    rw [hev huv, hrec]
    by_cases hdu : cs.IsLeftDescent u i
    · have hu_len := cs.isLeftDescent_iff.mp hdu
      rw [ite_eq_left hdu, ite_eq_left hdu, add_zero,
        hev (huv.simple_mul_simple_mul_of_isLeftDescent hdu)]; congr 2; omega
    · have hu_len := cs.not_isLeftDescent_iff.mp hdu
      have huv' := huv.bruhatLE_simple_mul hdu; have hl_uv' := huv'.length_le
      rw [ite_eq_right hdu, ite_eq_right hdu, mul_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_one, hev huv']; congr 1
      · by_cases hsu : cs.BruhatLE (cs.simple i * u) (cs.simple i * v)
        · have hl_su := hsu.length_le; rw [hev hsu, ← mul_assoc, ← T_add]; congr 2; omega
        · rw [cs.soergelRPoly_eq_zero_of_not_bruhatLE ℤ hsu,
            cs.bruhatRPoly_eq_zero_of_not_bruhatLE hsu]; simp
      · rw [show ((cs.length v - cs.length u : ℕ) : ℤ) =
            1 + ((cs.length (cs.simple i * v) - cs.length u : ℕ) : ℤ) by omega, T_add,
          show (T 2 - 1 : LaurentPolynomial ℤ) = T 1 * (T 1 - T (-1)) by
            rw [mul_sub, ← T_add, ← T_add]; norm_num]; ring
  · rw [cs.bruhatRPoly_eq_zero_of_not_bruhatLE huv]
    have hnuv' : ¬cs.BruhatLE u (cs.simple i * v) := fun h ↦ huv (h.trans hv'_le)
    split_ifs with hdu
    · exact (cs.bruhatRPoly_eq_zero_of_not_bruhatLE fun h ↦ huv <| by
        simpa [cs.simple_mul_simple_cancel_left] using
          h.simple_mul_of_not_isLeftDescent i hv'_nd).symm
    · rw [cs.bruhatRPoly_eq_zero_of_not_bruhatLE fun h ↦
          huv (((cs.bruhatLE_refl u).bruhatLE_simple_mul hdu).trans (h.trans hv'_le)),
        cs.bruhatRPoly_eq_zero_of_not_bruhatLE hnuv']; simp

/-- **Deodhar's three-case left recurrence for parabolic $R$-polynomials** when
`cs.IsLeftDescent v i`. -/
theorem parabolicRPoly_simple_mul {J : Set B} (x : ParabolicKLType) {u v : W} {i : B}
    (hu : cs.IsMinimalCosetRep J u) (hv : cs.IsMinimalCosetRep J v) (hi : cs.IsLeftDescent v i)
    [Decidable (cs.IsLeftDescent u i)] [Decidable (cs.IsMinimalCosetRep J (cs.simple i * u))] :
    cs.parabolicRPoly J x u v =
      if cs.IsLeftDescent u i then
        cs.parabolicRPoly J x (cs.simple i * u) (cs.simple i * v)
      else if cs.IsMinimalCosetRep J (cs.simple i * u) then
        Polynomial.X * cs.parabolicRPoly J x (cs.simple i * u) (cs.simple i * v) +
          (Polynomial.X - 1) * cs.parabolicRPoly J x u (cs.simple i * v)
      else x.recurrenceFactor * cs.parabolicRPoly J x u (cs.simple i * v) := by
  classical
  have hv' := hv.simple_mul_of_isLeftDescent cs hi
  have hv'_le : cs.BruhatLE (cs.simple i * v) v := by
    simpa [cs.simple_mul_simple_cancel_left] using
      (cs.bruhatLE_refl (cs.simple i * v)).bruhatLE_simple_mul
        (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi)
  set S := PaperLib.CoxeterSystem.bruhatIicFinset cs v ∪
    (PaperLib.CoxeterSystem.bruhatIicFinset cs v).image (cs.simple i * ·)
  have hS_sub {a b : W} (ha : cs.IsMinimalCosetRep J a) (hb : cs.IsMinimalCosetRep J b)
      (hS : PaperLib.CoxeterSystem.bruhatIicFinset cs b ⊆ S) : cs.parabolicRPoly J x a b =
      ∑ y ∈ S.filter (fun y ↦ a⁻¹ * y ∈ cs.parabolic J),
        x.rPolyWeight ^ (cs.length y - cs.length a) * cs.bruhatRPoly y b := by
    rw [cs.parabolicRPoly_eq_sum_bruhatIccFinset x ha hb]
    refine Finset.sum_subset (fun y hy ↦ Finset.mem_filter.mpr
        ⟨hS (cs.mem_bruhatIicFinset_iff.mpr
          (cs.mem_bruhatIccFinset_iff.mp (Finset.mem_filter.mp hy).1).2),
          (Finset.mem_filter.mp hy).2⟩) fun y hy hnot ↦ ?_
    have hm := (Finset.mem_filter.mp hy).2
    rw [cs.bruhatRPoly_eq_zero_of_not_bruhatLE fun h ↦ hnot (Finset.mem_filter.mpr
      ⟨cs.mem_bruhatIccFinset_iff.mpr ⟨by simpa using ha.bruhatLE_mul cs hm, h⟩, hm⟩), mul_zero]
  have hSv' : PaperLib.CoxeterSystem.bruhatIicFinset cs (cs.simple i * v) ⊆ S :=
    fun y hy ↦ Finset.subset_union_left
      (cs.mem_bruhatIicFinset_iff.mpr ((cs.mem_bruhatIicFinset_iff.mp hy).trans hv'_le))
  have hS_inv {y : W} (hy : y ∈ S) : cs.simple i * y ∈ S := by
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      rw [cs.simple_mul_simple_cancel_left]; exact Finset.mem_union_left _ hz
  set F := S.filter (fun y ↦ u⁻¹ * y ∈ cs.parabolic J)
  have hlen {y : W} (hmin : cs.IsMinimalCosetRep J (cs.simple i * u))
      (hm : u⁻¹ * y ∈ cs.parabolic J) :
      cs.length y = cs.length u + cs.length (u⁻¹ * y) ∧
      cs.length (cs.simple i * y) = cs.length (cs.simple i * u) + cs.length (u⁻¹ * y) :=
    ⟨by conv_lhs => rw [show y = u * (u⁻¹ * y) by simp]
        exact cs.length_mul_of_isMinimalCosetRep hu hm,
     by conv_lhs => rw [show cs.simple i * y = (cs.simple i * u) * (u⁻¹ * y) by group]
        exact cs.length_mul_of_isMinimalCosetRep hmin hm⟩
  have hbij (hmin : cs.IsMinimalCosetRep J (cs.simple i * u)) :
      ∑ y ∈ F, x.rPolyWeight ^ (cs.length y - cs.length u) *
          cs.bruhatRPoly (cs.simple i * y) (cs.simple i * v) =
        cs.parabolicRPoly J x (cs.simple i * u) (cs.simple i * v) := by
    rw [hS_sub hmin hv' hSv']
    exact Finset.sum_nbij' (cs.simple i * ·) (cs.simple i * ·)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨hS_inv (Finset.mem_filter.mp hy).1, by
        simpa [mul_assoc, cs.inv_simple, cs.simple_mul_simple_cancel_left] using
          (Finset.mem_filter.mp hy).2⟩)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨hS_inv (Finset.mem_filter.mp hy).1, by
        simpa [mul_assoc, cs.inv_simple, cs.simple_mul_simple_cancel_left] using
          (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ ↦ cs.simple_mul_simple_cancel_left i)
      (fun _ _ ↦ cs.simple_mul_simple_cancel_left i) fun y hy ↦ by
        obtain ⟨hl1, hl2⟩ := hlen hmin (Finset.mem_filter.mp hy).2
        rw [show cs.length y - cs.length u =
          cs.length (cs.simple i * y) - cs.length (cs.simple i * u) by omega]
  rw [hS_sub hu hv Finset.subset_union_left]
  by_cases hdu : cs.IsLeftDescent u i
  · have hmin := hu.simple_mul_of_isLeftDescent cs hdu
    rw [ite_eq_left hdu, ← hbij hmin]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨hl1, hl2⟩ := hlen hmin (Finset.mem_filter.mp hy).2
    have hlu := cs.isLeftDescent_iff.mp hdu
    rw [cs.bruhatRPoly_simple_mul hi, ite_eq_left (cs.isLeftDescent_iff.mpr (by omega))]
  · rw [ite_eq_right hdu]
    by_cases hmin : cs.IsMinimalCosetRep J (cs.simple i * u)
    · rw [ite_eq_left hmin, ← hbij hmin, hS_sub hu hv' hSv', Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hl1, hl2⟩ := hlen hmin (Finset.mem_filter.mp hy).2
      have hlu := cs.not_isLeftDescent_iff.mp hdu
      rw [cs.bruhatRPoly_simple_mul hi, ite_eq_right (cs.not_isLeftDescent_iff.mpr (by omega))]
      ring
    · obtain h' | ⟨j, hj, hsu⟩ := hu.simple_mul_or_exists_eq_mul_simple cs i
      · exact absurd h' hmin
      · rw [ite_eq_right hmin, hS_sub hu hv' hSv', Finset.mul_sum]
        have hpar {y : W} (hy : u⁻¹ * y ∈ cs.parabolic J) :
            u⁻¹ * (cs.simple i * y) ∈ cs.parabolic J := by
          have hstep : u⁻¹ * cs.simple i = cs.simple j * u⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hsu, mul_assoc, mul_inv_cancel, mul_one]
          rw [show u⁻¹ * (cs.simple i * y) = cs.simple j * (u⁻¹ * y) by
            rw [← mul_assoc, hstep, mul_assoc]]; exact mul_mem (cs.simple_mem_parabolic hj) hy
        have hsplit : ∑ y ∈ F, x.rPolyWeight ^ (cs.length y - cs.length u) * cs.bruhatRPoly y v =
            (∑ y ∈ F, (if cs.IsLeftDescent y i then 1 else Polynomial.X) *
                x.rPolyWeight ^ (cs.length y - cs.length u) *
                cs.bruhatRPoly (cs.simple i * y) (cs.simple i * v)) +
              ∑ y ∈ F, (if cs.IsLeftDescent y i then 0 else Polynomial.X - 1) *
                x.rPolyWeight ^ (cs.length y - cs.length u) *
                cs.bruhatRPoly y (cs.simple i * v) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [cs.bruhatRPoly_simple_mul hi]; split_ifs <;> ring
        have hreidx : ∑ y ∈ F, (if cs.IsLeftDescent y i then 1 else Polynomial.X) *
              x.rPolyWeight ^ (cs.length y - cs.length u) *
              cs.bruhatRPoly (cs.simple i * y) (cs.simple i * v) =
            ∑ y ∈ F, (if cs.IsLeftDescent y i then Polynomial.X else 1) *
              x.rPolyWeight ^ (cs.length (cs.simple i * y) - cs.length u) *
              cs.bruhatRPoly y (cs.simple i * v) :=
          Finset.sum_nbij' (cs.simple i * ·) (cs.simple i * ·)
            (fun y hy ↦ Finset.mem_filter.mpr
              ⟨hS_inv (Finset.mem_filter.mp hy).1, hpar (Finset.mem_filter.mp hy).2⟩)
            (fun y hy ↦ Finset.mem_filter.mpr
              ⟨hS_inv (Finset.mem_filter.mp hy).1, hpar (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ ↦ cs.simple_mul_simple_cancel_left i)
            (fun _ _ ↦ cs.simple_mul_simple_cancel_left i) fun y _ ↦ by
              rw [cs.simple_mul_simple_cancel_left]
              by_cases hdy : cs.IsLeftDescent y i
              · rw [ite_eq_left hdy,
                  ite_eq_right (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hdy)]
              · rw [ite_eq_right hdy, ite_eq_left
                  (not_not.mp (cs.isLeftDescent_iff_not_isLeftDescent_mul.not.mp hdy))]
        rw [hsplit, hreidx, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hm := (Finset.mem_filter.mp hy).2
        have h1 : cs.length u ≤ cs.length y :=
          (show cs.BruhatLE u y by simpa using hu.bruhatLE_mul cs hm).length_le
        have h2 : cs.length u ≤ cs.length (cs.simple i * y) :=
          (show cs.BruhatLE u (cs.simple i * y) by
            simpa using hu.bruhatLE_mul cs (hpar hm)).length_le
        by_cases hdy : cs.IsLeftDescent y i
        · have hl := cs.isLeftDescent_iff.mp hdy
          rw [ite_eq_left hdy, ite_eq_left hdy, zero_mul, zero_mul, add_zero,
            show cs.length y - cs.length u =
              (cs.length (cs.simple i * y) - cs.length u) + 1 by omega, pow_succ']
          cases x <;> simp
        · have hl := cs.not_isLeftDescent_iff.mp hdy
          rw [ite_eq_right hdy, ite_eq_right hdy, show cs.length (cs.simple i * y) - cs.length u =
              (cs.length y - cs.length u) + 1 by omega, pow_succ']
          cases x <;> simp <;> ring

/-- Parabolic Bruhat $P$-kernel $\kappa^{J, x}(u, v) = R^{J, x}_{u, v}(q)$ on
`cs.MinCosetRep J`. -/
noncomputable def parabolicBruhatPKernel (J : Set B) (x : ParabolicKLType) :
    IncidenceAlgebra ℤ[X] (cs.MinCosetRep J) where
  toFun u v := cs.parabolicRPoly J x u.1 v.1
  eq_zero_of_not_le' _ _ huv :=
    cs.parabolicRPoly_eq_zero_of_not_bruhatLE J x ((cs.minCosetRep_le_iff).not.mp huv)

/-- Definitional expansion of `cs.parabolicBruhatPKernel`. -/
lemma parabolicBruhatPKernel_def (J : Set B) (x : ParabolicKLType) (u v : cs.MinCosetRep J) :
    cs.parabolicBruhatPKernel J x u v = cs.parabolicRPoly J x u.1 v.1 := (rfl)

@[simp, grind =] theorem parabolicBruhatPKernel_apply (J : Set B) (x : ParabolicKLType)
    (u v : cs.MinCosetRep J) : cs.parabolicBruhatPKernel J x u v = cs.parabolicRPoly J x u.1 v.1 :=
  (rfl)

/-- **Stanley $P$-kernel theorem for Deodhar's parabolic $R$-polynomials**:
`cs.parabolicBruhatPKernel J x` is a two-sided Stanley $P$-kernel on `cs.MinCosetRep J`. -/
theorem isPKernel_parabolicBruhatPKernel (J : Set B) (x : ParabolicKLType)
    [DecidableEq (cs.MinCosetRep J)] :
    IncidenceAlgebra.IsPKernel (cs.parabolicBruhatPKernel J x) := by
  refine IncidenceAlgebra.isPKernel_iff.mpr
    ⟨IncidenceAlgebra.isGradeBounded_iff.mpr fun u v _ ↦ by
        rw [parabolicBruhatPKernel_apply, relRank_minCosetRep]
        exact cs.natDegree_parabolicRPoly_le J x u.1 v.1,
      IncidenceAlgebra.isUnitriangular_iff.mpr fun u ↦ cs.parabolicRPoly_self x u.2,
      IncidenceAlgebra.ext fun u v _ ↦ ?_⟩
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, cs.Icc_minCosetRep]
  let ev := Polynomial.eval₂RingHom C (T 2 : LaurentPolynomial ℤ)
  apply eval₂_T_two_injective; change ev _ = ev _; rw [map_sum]
  have hsum : ∑ z ∈ cs.minCosetRepBruhatIcc J u v,
        ev (IncidenceAlgebra.gradeReflect (cs.parabolicBruhatPKernel J x) u z *
          cs.parabolicBruhatPKernel J x z v) =
      T ((cs.length v.1 - cs.length u.1 : ℕ) : ℤ) *
        invert (∑ z ∈ cs.minCosetRepBruhatIcc J u v,
          cs.parabolicSoergelRPoly J x u z * invert (cs.parabolicSoergelRPoly J x z v)) := by
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨huz, hzv⟩ := cs.mem_minCosetRepBruhatIcc_iff.mp hz
    have hl1 := ((cs.minCosetRep_le_iff).mp huz).length_le
    have hl2 := ((cs.minCosetRep_le_iff).mp hzv).length_le
    rw [IncidenceAlgebra.gradeReflect_apply, relRank_minCosetRep, parabolicBruhatPKernel_apply,
      parabolicBruhatPKernel_apply, cs.reflect_parabolicRPoly, map_mul, map_zsmul,
      Polynomial.coe_eval₂RingHom, cs.eval₂_T_two_parabolicRPoly x.dual u z,
      cs.eval₂_T_two_parabolicRPoly x z v, map_mul, LaurentPolynomial.involutive_invert,
      ← mul_smul_comm, ← cs.invert_parabolicSoergelRPoly x u z,
      show (T ((cs.length v.1 - cs.length u.1 : ℕ) : ℤ) : LaurentPolynomial ℤ) =
        T ((cs.length z.1 - cs.length u.1 : ℕ) : ℤ) *
          T ((cs.length v.1 - cs.length z.1 : ℕ) : ℤ) by rw [← T_add]; congr 1; omega]; ring
  rw [hsum, cs.sum_parabolicSoergelRPoly_mul_invert x u v]; by_cases heq : u = v <;> simp [heq, ev]
end ParabolicRPolyAndPKernel

end CoxeterSystem

end
