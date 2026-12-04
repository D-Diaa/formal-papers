module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentOperators

/-!
# Master Algebraic Laurent Recursion for Higher-Genus Catalan Polynomials

This module defines the quadratic and linear prefactors, auxiliary operator $Q$, divided-difference
merging operator `mergeLaurentOp`, and well-founded recursive Laurent polynomials
$F_{g,n} \in \mathbb{Q}[t_0^{\pm 1}, \dots, t_{n-1}^{\pm 1}]$ (`catalanRecPoly`), and establishes
their cleared-denominator divided-difference identity, specialization at $t_{k+1} = 1$, base values,
unstable vanishing, coordinate parity, derivative recursion, and boundary vanishing at $t_0 = -1$,
under standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.quadPrefactor`, `PaperLib.CellGraph.linPrefactor1`, `PaperLib.CellGraph.qOp`,
  `PaperLib.CellGraph.liftExp`, `PaperLib.CellGraph.divDiffTerm`,
  `PaperLib.CellGraph.mergeLaurentOp`: algebraic prefactors and divided-difference merging operator.
* `PaperLib.CellGraph.catalanRecPoly`, `PaperLib.CellGraph.catalanRecDeriv`: well-founded recursive
  higher-genus Catalan Laurent polynomials and their $t_0$-derivative right-hand sides.

## Main results

* `PaperLib.CellGraph.mul_divDiffTerm`, `PaperLib.CellGraph.laurentEvalVar_one_mergeLaurentOp`:
  cleared-denominator divided-difference identity and specialization of `mergeLaurentOp` at
  $t_{k+1} = 1$.
* `PaperLib.CellGraph.mergeLaurentOp_add`, `PaperLib.CellGraph.mergeLaurentOp_sub`,
  `PaperLib.CellGraph.mergeLaurentOp_smul`, `PaperLib.CellGraph.mergeLaurentOp_sum`:
  $\mathbb{Q}$-linearity of `mergeLaurentOp`.
* `PaperLib.CellGraph.catalanRecPoly_one_one`, `PaperLib.CellGraph.catalanRecPoly_zero_three`,
  `PaperLib.CellGraph.catalanRecPoly_of_unstable`,
  `PaperLib.CellGraph.catalanRecPoly_eq_int_deriv`,
  `PaperLib.CellGraph.isOddOrConst_catalanRecPoly`,
  `PaperLib.CellGraph.isEvenInVar_catalanRecDeriv`,
  `PaperLib.CellGraph.catalanRecPoly_succ_deriv`,
  `PaperLib.CellGraph.evalVar_negOne_catalanRecPoly`:
  base values, parity, derivative recursion, and boundary vanishing at $t_0 = -1$.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Master Algebraic Recursion Operators -/

/-- Quadratic prefactor $-\frac{1}{32}(t_0^4 - 3 t_0^2 + 3 - t_0^{-2}) =
-\frac{(t_0^2 - 1)^3}{32 t_0^2}$ in `LaurentPoly (n + 1)`. -/
@[expose] noncomputable def quadPrefactor (n : ℕ) : LaurentPoly (n + 1) :=
  (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2)

/-- Explicit polynomial expansion of `quadPrefactor n`. -/
theorem quadPrefactor_eq (n : ℕ) :
    quadPrefactor n =
      (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2) := rfl

/-- Linear prefactor $-\frac{1}{16}(t_0^2 - 2 + t_0^{-2}) = -\frac{(t_0^2 - 1)^2}{16 t_0^2}$
in `LaurentPoly (n + 1)`. -/
@[expose] noncomputable def linPrefactor1 (n : ℕ) : LaurentPoly (n + 1) :=
  (-1 / 16 : ℚ) • (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2)

/-- Explicit polynomial expansion of `linPrefactor1 n`. -/
theorem linPrefactor1_eq (n : ℕ) :
    linPrefactor1 n = (-1 / 16 : ℚ) • (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) := rfl

/-- Auxiliary Laurent operator $Q(H) = \frac{1}{16}(t_0^4 - 3 t_0^2 + 3 - t_0^{-2})
\partial_{t_0} H$ on `LaurentPoly (m + 1)`. -/
@[expose] noncomputable def qOp {m : ℕ} (H : LaurentPoly (m + 1)) : LaurentPoly (m + 1) :=
  (1 / 16 : ℚ) •
    ((laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2) * laurentDeriv 0 H)

/-- Explicit operator formula for `qOp H`. -/
theorem qOp_eq {m : ℕ} (H : LaurentPoly (m + 1)) :
    qOp H =
      (1 / 16 : ℚ) •
        ((laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2) *
          laurentDeriv 0 H) := rfl

/-- Lift an exponent `e : Fin (m + 1) →₀ ℤ` into `Fin (m + 2) →₀ ℤ` by erasing coordinate `0`,
reindexing along `k.succ.succAbove`, and assigning exponents `a` at `0` and `b` at `k.succ`. -/
@[expose] noncomputable def liftExp {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    Fin (m + 2) →₀ ℤ :=
  Finsupp.mapDomain k.succ.succAbove (e.erase 0) + Finsupp.single 0 a + Finsupp.single k.succ b

private lemma succAbove_succ_zero {m : ℕ} (k : Fin (m + 1)) :
    k.succ.succAbove (0 : Fin (m + 1)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]
  rfl

/-- The `0`-th coordinate of `liftExp k e a b` is `a`. -/
@[simp] theorem liftExp_zero {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    liftExp k e a b 0 = a := by
  simp only [liftExp, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm, add_zero]
  rw [← succAbove_succ_zero k,
    Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective,
    Finsupp.erase_same, zero_add]

/-- The `k.succ`-th coordinate of `liftExp k e a b` is `b`. -/
@[simp] theorem liftExp_k_succ {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    liftExp k e a b k.succ = b := by
  simp only [liftExp, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Fin.succ_ne_zero k)]
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj)]
  simp

/-- The `(k.succ.succAbove j.succ)`-th coordinate of `liftExp k e a b` is `e j.succ`. -/
theorem liftExp_succAbove_succ {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ)
    (a b : ℤ) (j : Fin m) :
    liftExp k e a b (k.succ.succAbove j.succ) = e j.succ := by
  have hne0 : k.succ.succAbove j.succ ≠ 0 := by
    rw [← succAbove_succ_zero k]
    exact k.succ.succAbove_right_injective.ne (Fin.succ_ne_zero j)
  have hnek : k.succ.succAbove j.succ ≠ k.succ := Fin.succAbove_ne k.succ j.succ
  simp only [liftExp, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective,
    Finsupp.erase_ne (Fin.succ_ne_zero j), Finsupp.single_eq_of_ne hne0,
    Finsupp.single_eq_of_ne hnek, add_zero]

private lemma liftExp_add_first {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b d : ℤ) :
    liftExp k e a b + Finsupp.single 0 d = liftExp k e (a + d) b := by
  ext x; simp only [liftExp, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> ring

private lemma liftExp_add_second {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b d : ℤ) :
    liftExp k e a b + Finsupp.single k.succ d = liftExp k e a (b + d) := by
  ext x; simp only [liftExp, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> ring

private lemma mapDomain_succAbove_eq_liftExp {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) :
    Finsupp.mapDomain k.succ.succAbove e = liftExp k e (e 0) 0 := by
  ext x
  by_cases hx : x = k.succ
  · subst hx
    rw [liftExp_k_succ, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective]
    cases y using Fin.cases with
    | zero => rw [succAbove_succ_zero, liftExp_zero]
    | succ j => rw [liftExp_succAbove_succ]

private lemma mapDomain_substZero_eq_liftExp {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) :
    Finsupp.mapDomain (substZeroMap k.succ) e = liftExp k e 0 (e 0) := by
  ext x
  by_cases hx : x = k.succ
  · subst hx
    rw [liftExp_k_succ]
    simpa [substZeroMap_zero] using
      Finsupp.mapDomain_apply_of_injective (substZeroMap_injective k.succ) e 0
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
    cases y using Fin.cases with
    | zero =>
      rw [succAbove_succ_zero, liftExp_zero, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨u, hu⟩
      cases u using Fin.cases with
      | zero =>
        rw [substZeroMap_zero] at hu
        exact Fin.succ_ne_zero k hu
      | succ j =>
        rw [substZeroMap_succ] at hu
        rw [← succAbove_succ_zero k] at hu
        exact Fin.succ_ne_zero j (k.succ.succAbove_right_injective hu)
    | succ j =>
      have hs : k.succ.succAbove j.succ = substZeroMap k.succ j.succ :=
        (substZeroMap_succ k.succ j).symm
      rw [liftExp_succAbove_succ, hs,
        Finsupp.mapDomain_apply_of_injective (substZeroMap_injective k.succ)]

/-- Linear divided-difference operator representing
$-t_{k+1} \frac{Q(t_0) - Q(t_{k+1})}{t_0^2 - t_{k+1}^2}$ on Laurent polynomials even in $t_0$. -/
noncomputable def divDiffTerm {m : ℕ} (k : Fin (m + 1)) :
    LaurentPoly (m + 1) →ₗ[ℚ] LaurentPoly (m + 2) where
  toFun Q := Q.coeff.sum fun e c ↦
    if Even (e 0) then
      if 0 < e 0 / 2 then
        (-c) • ∑ j ∈ Finset.range (e 0 / 2).toNat,
          AddMonoidAlgebra.single
            (liftExp k e (2 * (j : ℤ)) (2 * (((e 0 / 2).toNat - 1 - j : ℕ) : ℤ) + 1)) 1
      else if e 0 / 2 < 0 then
        c • ∑ j ∈ Finset.range (-(e 0 / 2)).toNat,
          AddMonoidAlgebra.single
            (liftExp k e (-2 * ((j : ℤ) + 1)) (1 - 2 * (((-(e 0 / 2)).toNat - j : ℕ) : ℤ))) 1
      else 0
    else 0
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index'
      (fun e ↦ by split_ifs <;> simp)
      (fun e c₁ c₂ ↦ by
        split_ifs
        · rw [neg_add, add_smul]
        · rw [add_smul]
        · simp
        · simp)
  map_smul' r Q := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun e ↦ by split_ifs <;> simp)]
    simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]; congr 1; ring
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    · simp
    · simp

/-- Action of `divDiffTerm k` on a single monomial. -/
theorem divDiffTerm_single {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (c : ℚ) :
    divDiffTerm k (AddMonoidAlgebra.single e c) =
      if Even (e 0) then
        if 0 < e 0 / 2 then
          (-c) • ∑ j ∈ Finset.range (e 0 / 2).toNat,
            AddMonoidAlgebra.single
              (liftExp k e (2 * (j : ℤ)) (2 * (((e 0 / 2).toNat - 1 - j : ℕ) : ℤ) + 1)) 1
        else if e 0 / 2 < 0 then
          c • ∑ j ∈ Finset.range (-(e 0 / 2)).toNat,
            AddMonoidAlgebra.single
              (liftExp k e (-2 * ((j : ℤ) + 1)) (1 - 2 * (((-(e 0 / 2)).toNat - j : ℕ) : ℤ))) 1
        else 0
      else 0 := by
  change (AddMonoidAlgebra.single e c).coeff.sum
    (fun (e : Fin (m + 1) →₀ ℤ) (c : ℚ) ↦
      if Even (e 0) then
        if 0 < e 0 / 2 then
          (-c) • ∑ j ∈ Finset.range (e 0 / 2).toNat,
            AddMonoidAlgebra.single
              (liftExp k e (2 * (j : ℤ)) (2 * (((e 0 / 2).toNat - 1 - j : ℕ) : ℤ) + 1)) 1
        else if e 0 / 2 < 0 then
          c • ∑ j ∈ Finset.range (-(e 0 / 2)).toNat,
            AddMonoidAlgebra.single
              (liftExp k e (-2 * ((j : ℤ) + 1)) (1 - 2 * (((-(e 0 / 2)).toNat - j : ℕ) : ℤ))) 1
        else 0
      else 0) = _
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

/-- **Cleared-denominator divided-difference identity**: for `Q` even in variable `0`,
`(t_0^2 - t_{k+1}^2) * divDiffTerm k Q =
-t_{k+1} * (insertZeroVar k.succ Q - substZeroTo k.succ Q)`. -/
theorem mul_divDiffTerm {m : ℕ} (k : Fin (m + 1)) {Q : LaurentPoly (m + 1)}
    (hQ : IsEvenInVar 0 Q) :
    (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) * divDiffTerm k Q =
      -laurentVar k.succ * (insertZeroVar k.succ Q - substZeroTo k.succ Q) := by
  have hfun := laurentPoly_eq_sum_single Q
  conv_lhs => rw [hfun]
  conv_rhs => rw [hfun]
  simp only [Finsupp.sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heven : Even (e 0) := (isEvenInVar_iff 0 Q).mp hQ e he
  set c := Q.coeff e
  set q : ℤ := e 0 / 2
  have he0 : e 0 = 2 * q := by rcases heven with ⟨r, hr⟩; omega
  rw [divDiffTerm_single, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
  rw [insertZeroVar_single, substZeroTo_single, mapDomain_succAbove_eq_liftExp,
    mapDomain_substZero_eq_liftExp]
  have hrhs_eq : -laurentVar k.succ *
      (AddMonoidAlgebra.single (liftExp k e (e 0) 0) c -
        AddMonoidAlgebra.single (liftExp k e 0 (e 0)) c) =
      (-c) • (AddMonoidAlgebra.single (liftExp k e (e 0) 1) 1 -
        AddMonoidAlgebra.single (liftExp k e 0 (e 0 + 1)) 1) := by
    rw [laurentVar_eq_single, neg_mul, mul_sub, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, add_comm (Finsupp.single k.succ 1),
      add_comm (Finsupp.single k.succ 1), liftExp_add_second, liftExp_add_second, zero_add]
    simp only [one_mul, smul_sub, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      AddMonoidAlgebra.single_neg, neg_sub]
    abel
  rw [hrhs_eq]
  change (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) *
      (if 0 < q then _ else if q < 0 then _ else 0) = _
  split_ifs with hpos hneg
  · set r : ℕ := q.toNat
    have hr : (r : ℤ) = q := Int.toNat_of_nonneg (le_of_lt hpos)
    rw [mul_smul_comm]; congr 1
    let f : ℕ → LaurentPoly (m + 2) := fun j ↦
      AddMonoidAlgebra.single (liftExp k e (2 * (j : ℤ)) (2 * ((r - j : ℕ) : ℤ) + 1)) 1
    have htel : (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) *
        ∑ j ∈ Finset.range r,
          AddMonoidAlgebra.single
            (liftExp k e (2 * (j : ℤ)) (2 * ((r - 1 - j : ℕ) : ℤ) + 1)) 1 =
        ∑ j ∈ Finset.range r, (f (j + 1) - f j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      rw [sub_mul, laurentVar_sq_eq, laurentVar_sq_eq, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm (Finsupp.single 0 2),
        add_comm (Finsupp.single k.succ 2), liftExp_add_first, liftExp_add_second, mul_one]
      dsimp only [f]
      congr 1
      · congr 2; omega
      · congr 2; omega
    rw [htel, Finset.sum_range_sub f r]
    dsimp only [f]
    have h1 : 2 * (r : ℤ) = e 0 := by omega
    have h3 : (r - 0 : ℕ) = r := Nat.sub_zero r
    simp [h1, h3]
  · set r : ℕ := (-q).toNat
    have hr : (r : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    rw [mul_smul_comm]
    let g : ℕ → LaurentPoly (m + 2) := fun j ↦
      AddMonoidAlgebra.single (liftExp k e (-2 * (j : ℤ)) (1 - 2 * ((r - j : ℕ) : ℤ))) 1
    have htel : (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) *
        ∑ j ∈ Finset.range r,
          AddMonoidAlgebra.single
            (liftExp k e (-2 * ((j : ℤ) + 1)) (1 - 2 * ((r - j : ℕ) : ℤ))) 1 =
        ∑ j ∈ Finset.range r, (g j - g (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      rw [sub_mul, laurentVar_sq_eq, laurentVar_sq_eq, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm (Finsupp.single 0 2),
        add_comm (Finsupp.single k.succ 2), liftExp_add_first, liftExp_add_second, mul_one]
      dsimp only [g]
      congr 1
      · congr 2; omega
      · congr 2; omega
    rw [htel, Finset.sum_range_sub' g r]
    dsimp only [g]
    have h1 : -2 * (r : ℤ) = e 0 := by omega
    have h2 : (r - r : ℕ) = 0 := Nat.sub_self r
    have h3 : (r - 0 : ℕ) = r := Nat.sub_zero r
    have h4 : 1 - 2 * (r : ℤ) = e 0 + 1 := by omega
    simp only [Nat.cast_zero, mul_zero, h3, h4, h1, h2, sub_zero, neg_smul, ← smul_neg, neg_sub]
  · have : q = 0 := by omega
    have he0' : e 0 = 0 := by omega
    simp [he0']

/-- Linear merging operator `mergeLaurentOp k H : LaurentPoly (m + 2)` inserting variable `t_{k+1}`
into `H : LaurentPoly (m + 1)`. -/
@[expose] noncomputable def mergeLaurentOp {m : ℕ} (k : Fin (m + 1)) (H : LaurentPoly (m + 1)) :
    LaurentPoly (m + 2) :=
  linPrefactor1 (m + 1) * insertZeroVar k.succ (laurentDeriv 0 H) + divDiffTerm k (qOp H)

/-- Decomposition of `mergeLaurentOp k H` into its linear-prefactor and divided-difference parts. -/
theorem mergeLaurentOp_eq {m : ℕ} (k : Fin (m + 1)) (H : LaurentPoly (m + 1)) :
    mergeLaurentOp k H =
      linPrefactor1 (m + 1) * insertZeroVar k.succ (laurentDeriv 0 H) + divDiffTerm k (qOp H) := rfl

/-- `mergeLaurentOp k` is additive. -/
theorem mergeLaurentOp_add {m : ℕ} (k : Fin (m + 1)) (A B : LaurentPoly (m + 1)) :
    mergeLaurentOp k (A + B) = mergeLaurentOp k A + mergeLaurentOp k B := by
  simp only [mergeLaurentOp, qOp, map_add, mul_add, smul_add]; abel

/-- `mergeLaurentOp k` respects subtraction. -/
theorem mergeLaurentOp_sub {m : ℕ} (k : Fin (m + 1)) (A B : LaurentPoly (m + 1)) :
    mergeLaurentOp k (A - B) = mergeLaurentOp k A - mergeLaurentOp k B := by
  simp only [mergeLaurentOp, qOp, map_sub, mul_sub, smul_sub]; abel

/-- `mergeLaurentOp k` is `ℚ`-homogeneous. -/
theorem mergeLaurentOp_smul {m : ℕ} (k : Fin (m + 1)) (c : ℚ) (A : LaurentPoly (m + 1)) :
    mergeLaurentOp k (c • A) = c • mergeLaurentOp k A := by
  simp only [mergeLaurentOp, qOp, map_smul, mul_smul_comm, smul_add, smul_comm (1 / 16 : ℚ) c]

/-- `mergeLaurentOp k` distributes over finite sums. -/
theorem mergeLaurentOp_sum {m : ℕ} {ι : Type*} (k : Fin (m + 1)) (s : Finset ι)
    (f : ι → LaurentPoly (m + 1)) :
    mergeLaurentOp k (∑ a ∈ s, f a) = ∑ a ∈ s, mergeLaurentOp k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mergeLaurentOp, qOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, mergeLaurentOp_add, ih, Finset.sum_insert ha]

private lemma mul_t0_sq_sub_one_eq_zero {m : ℕ} {A : LaurentPoly (m + 1)}
    (h : (laurentVar 0 ^ 2 - 1) * A = 0) : A = 0 := by
  by_contra hA
  have hne : A.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hA (AddMonoidAlgebra.ext (by simpa using h0))
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image A.coeff.support (fun e ↦ e 0) hne
  have hc := congrArg (fun P : LaurentPoly (m + 1) ↦ P.coeff (e₀ + Finsupp.single 0 2)) h
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, laurentVar_sq_eq] at hc
  have hmul_coeff : ∀ B : LaurentPoly (m + 1),
      (AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) 2) (1 : ℚ) * B).coeff
        (e₀ + Finsupp.single 0 2) = B.coeff e₀ := fun B ↦ by
    induction B using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add A₁ A₂ h₁ h₂ => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]; rfl
    | single a c =>
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single]
      by_cases ha : a = e₀
      · subst ha; rw [add_comm (Finsupp.single 0 2) a, Finsupp.single_eq_same,
          Finsupp.single_eq_same]
      · have ha' : Finsupp.single 0 2 + a ≠ e₀ + Finsupp.single 0 2 := fun heq ↦
          ha (by
            have := congrArg (fun x ↦ x - Finsupp.single 0 2) heq
            simpa [add_comm] using this)
        rw [Finsupp.single_eq_of_ne (Ne.symm ha'), Finsupp.single_eq_of_ne (Ne.symm ha)]
  have hgt : e₀ + Finsupp.single 0 2 ∉ A.coeff.support := fun hmem ↦ by
    have := hmax _ hmem
    simp [Finsupp.add_apply] at this
  have hzero : A.coeff (e₀ + Finsupp.single 0 2) = 0 := Finsupp.notMem_support_iff.mp hgt
  rw [hmul_coeff A, hzero, sub_zero] at hc
  exact Finsupp.mem_support_iff.mp he₀ hc

private lemma isEvenInVar_prefactor_poly {m : ℕ} :
    IsEvenInVar (0 : Fin (m + 1))
      (laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2) := by
  have h3 : (3 : LaurentPoly (m + 1)) = AddMonoidAlgebra.single 0 3 := by
    rw [show (3 : LaurentPoly (m + 1)) = ((3 : ℕ) : LaurentPoly (m + 1)) from rfl,
      AddMonoidAlgebra.natCast_def]; rfl
  have hsingle : ∀ (k : ℤ) (c : ℚ), Even k →
      IsEvenInVar (0 : Fin (m + 1)) (AddMonoidAlgebra.single (Finsupp.single 0 k) c) := by
    intro k c hk
    rw [isEvenInVar_iff]
    intro e he
    by_cases hc : c = 0
    · simp [hc] at he
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at he
      subst he; simpa using hk
  refine isEvenInVar_sub (isEvenInVar_add (isEvenInVar_sub ?_ ?_) ?_) ?_
  · rw [laurentVar_pow_four_eq]; exact hsingle 4 1 ⟨2, rfl⟩
  · rw [laurentVar_sq_eq, ← Nat.cast_smul_eq_nsmul ℚ]
    exact isEvenInVar_smul _ (hsingle 2 1 ⟨1, rfl⟩)
  · rw [h3, isEvenInVar_iff]; intro e he
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ (by norm_num),
      Finset.mem_singleton] at he
    subst he; exact ⟨0, rfl⟩
  · rw [laurentInvVar_sq_eq]; exact hsingle (-2) 1 ⟨-1, rfl⟩

private lemma isEvenInVar_linPrefactor1 {m : ℕ} :
    IsEvenInVar (0 : Fin (m + 1)) (linPrefactor1 m) := by
  rw [linPrefactor1]
  have h2 : (2 : LaurentPoly (m + 1)) = AddMonoidAlgebra.single 0 2 := by
    rw [show (2 : LaurentPoly (m + 1)) = ((2 : ℕ) : LaurentPoly (m + 1)) from rfl,
      AddMonoidAlgebra.natCast_def]; rfl
  have hsingle : ∀ (k : ℤ) (c : ℚ), Even k →
      IsEvenInVar (0 : Fin (m + 1)) (AddMonoidAlgebra.single (Finsupp.single 0 k) c) := by
    intro k c hk
    rw [isEvenInVar_iff]
    intro e he
    by_cases hc : c = 0
    · simp [hc] at he
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at he
      subst he; simpa using hk
  refine isEvenInVar_smul _ (isEvenInVar_add (isEvenInVar_sub ?_ ?_) ?_)
  · rw [laurentVar_sq_eq]; exact hsingle 2 1 ⟨1, rfl⟩
  · rw [h2, isEvenInVar_iff]; intro e he
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ (by norm_num),
      Finset.mem_singleton] at he
    subst he; exact ⟨0, rfl⟩
  · rw [laurentInvVar_sq_eq]; exact hsingle (-2) 1 ⟨-1, rfl⟩

private lemma isEvenInVar_quadPrefactor {m : ℕ} :
    IsEvenInVar (0 : Fin (m + 1)) (quadPrefactor m) := by
  rw [quadPrefactor]; exact isEvenInVar_smul _ isEvenInVar_prefactor_poly

/-- **Specialization of `mergeLaurentOp k H` at `t_{k+1} = 1`**: for `H` odd-or-constant in `t_0`,
evaluating `t_{k+1} = 1` yields `(-1 / 8) * (t_0^2 - 2 + t_0^{-2}) * ∂_{t_0} H`. -/
theorem laurentEvalVar_one_mergeLaurentOp {m : ℕ} (k : Fin (m + 1)) {H : LaurentPoly (m + 1)}
    (hH : IsOddOrConstInVar 0 H) :
    laurentEvalVar k.succ 1 (mergeLaurentOp k H) =
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * laurentDeriv 0 H) := by
  have hQeven : IsEvenInVar 0 (qOp H) := by
    rw [qOp]
    exact isEvenInVar_smul _
      (isEvenInVar_mul isEvenInVar_prefactor_poly (isEvenInVar_laurentDeriv hH))
  have h0 : (0 : Fin (m + 2)) = k.succ.succAbove 0 := (succAbove_succ_zero k).symm
  have hlin : laurentEvalVar k.succ 1 (linPrefactor1 (m + 1)) = linPrefactor1 m := by
    rw [linPrefactor1, linPrefactor1, h0]
    simp only [map_smul, map_add, map_sub, map_pow, map_ofNat,
      laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove]
  have hsubQ : laurentEvalVar k.succ 1 (substZeroTo k.succ (qOp H)) = 0 := by
    rw [qOp]
    simp only [map_smul, map_mul, map_sub, map_add, map_pow, map_nsmul, map_ofNat,
      substZeroTo_laurentVar_zero, substZeroTo_laurentInvVar_zero,
      laurentEvalVar_laurentVar_self, laurentEvalVar_laurentInvVar_self,
      Units.val_one, inv_one, map_one, one_pow]
    have hzero : (1 : LaurentPoly (m + 1)) - 3 • 1 + 3 - 1 = 0 := by
      rw [nsmul_eq_mul]; norm_num
    rw [hzero, zero_mul, smul_zero]
  have hdiv : laurentEvalVar k.succ 1 (divDiffTerm k (qOp H)) =
      linPrefactor1 m * laurentDeriv 0 H := by
    have hmul := congrArg (laurentEvalVar k.succ 1) (mul_divDiffTerm k hQeven)
    simp only [map_mul, map_sub, map_neg, map_pow, laurentEvalVar_laurentVar_self, Units.val_one,
      map_one, one_pow, laurentEvalVar_insertZeroVar, hsubQ, sub_zero, neg_mul, one_mul] at hmul
    rw [h0, laurentEvalVar_laurentVar_succAbove] at hmul
    have hfactor : (laurentVar (0 : Fin (m + 1)) ^ 2 - 1) *
        (linPrefactor1 m * laurentDeriv 0 H) = -qOp H := by
      rw [linPrefactor1, qOp, smul_mul_assoc, mul_smul_comm, ← neg_smul]
      have hpoly : (laurentVar (0 : Fin (m + 1)) ^ 2 - 1) *
          (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) =
          laurentVar 0 ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2 := by
        have h1 : laurentVar (0 : Fin (m + 1)) ^ 2 * laurentInvVar 0 ^ 2 = 1 := by
          rw [← mul_pow, laurentVar_mul_laurentInvVar, one_pow]
        have h3 : (3 : ℕ) • laurentVar (0 : Fin (m + 1)) ^ 2 = 3 * laurentVar 0 ^ 2 :=
          nsmul_eq_mul 3 _
        rw [h3]
        calc (laurentVar (0 : Fin (m + 1)) ^ 2 - 1) *
              (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2)
            = laurentVar 0 ^ 4 - 3 * laurentVar 0 ^ 2 + 2 +
                laurentVar 0 ^ 2 * laurentInvVar 0 ^ 2 - laurentInvVar 0 ^ 2 := by ring
          _ = laurentVar 0 ^ 4 - 3 * laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2 := by
              rw [h1]; ring
      rw [← mul_assoc, hpoly]
      congr 1; norm_num
    have hdiff : (laurentVar (0 : Fin (m + 1)) ^ 2 - 1) *
        (laurentEvalVar k.succ 1 (divDiffTerm k (qOp H)) -
          linPrefactor1 m * laurentDeriv 0 H) = 0 := by
      rw [mul_sub, hmul, hfactor, sub_self]
    exact sub_eq_zero.mp (mul_t0_sq_sub_one_eq_zero hdiff)
  rw [mergeLaurentOp, map_add, map_mul, hlin, laurentEvalVar_insertZeroVar, hdiv,
    linPrefactor1, smul_mul_assoc, ← add_smul]
  congr 1; norm_num

/-! ### 2. Recursive Construction of `catalanRecPoly` and Algebraic Properties -/

/-- Recursive higher-genus Catalan Laurent polynomial `catalanRecPoly g n ∈ LaurentPoly n`,
defined by well-founded recursion on `2 * g + n`, matching `laurentWitness11` at `(1, 1)` and
`laurentWitness03` at `(0, 3)`. -/
noncomputable def catalanRecPoly : (g n : ℕ) → LaurentPoly n
  | _, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 1, 1 => laurentWitness11
  | 0, 3 => laurentWitness03
  | g, m + 1 =>
    laurentIntFromNegOne <|
      (match m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) +
      (if _h1 : 1 ≤ g then
        quadPrefactor m *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
       else 0) +
      quadPrefactor m *
        ∑ g₁ ∈ (Finset.range (g + 1)).attach, ∑ I : Finset (Fin m),
          if _hsplit : 2 < 2 * g₁.1 + (I.card + 1) ∧ 2 < 2 * (g - g₁.1) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁.1 (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁.1) (Iᶜ.card + 1)))
          else 0
termination_by g n => 2 * g + n
decreasing_by
  · omega
  · omega
  · have hg₁ : g₁.1 ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp g₁.2)
    have hcard : I.card + Iᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
    omega
  · have hg₁ : g₁.1 ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp g₁.2)
    have hcard : I.card + Iᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
    omega

/-- The right-hand side `∂_{t_0} F_{g, m+1}` of the master Laurent recursion for
`catalanRecPoly g (m + 1)`. -/
@[expose] noncomputable def catalanRecDeriv (g m : ℕ) : LaurentPoly (m + 1) :=
  (match m with
    | 0 => 0
    | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) +
  (if 1 ≤ g then
    quadPrefactor m *
      diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
   else 0) +
  quadPrefactor m *
    ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
      if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
        subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
          subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
      else 0

/-- Expansion of `catalanRecDeriv g m` into merging, genus-reduction, and splitting sums. -/
theorem catalanRecDeriv_eq (g m : ℕ) :
    catalanRecDeriv g m =
      (match m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) +
      (if 1 ≤ g then
        quadPrefactor m *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
       else 0) +
      quadPrefactor m *
        ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
          else 0 := rfl

/-- `catalanRecPoly g 0 = 0`. -/
@[simp] theorem catalanRecPoly_zero_right (g : ℕ) : catalanRecPoly g 0 = 0 := by
  rw [catalanRecPoly]

/-- `catalanRecPoly 0 1 = 0`. -/
@[simp] theorem catalanRecPoly_zero_one : catalanRecPoly 0 1 = 0 := by
  rw [catalanRecPoly]

/-- `catalanRecPoly 0 2 = 0`. -/
@[simp] theorem catalanRecPoly_zero_two : catalanRecPoly 0 2 = 0 := by
  rw [catalanRecPoly]

/-- Base value `catalanRecPoly 1 1 = laurentWitness11`. -/
@[simp] theorem catalanRecPoly_one_one : catalanRecPoly 1 1 = laurentWitness11 := by
  rw [catalanRecPoly]

/-- Base value `catalanRecPoly 0 3 = laurentWitness03`. -/
@[simp] theorem catalanRecPoly_zero_three : catalanRecPoly 0 3 = laurentWitness03 := by
  rw [catalanRecPoly]

/-- Unstable vanishing: `catalanRecPoly g n = 0` whenever `n = 0` or `2 * g + n ≤ 2`. -/
theorem catalanRecPoly_of_unstable {g n : ℕ} (h : n = 0 ∨ 2 * g + n ≤ 2) :
    catalanRecPoly g n = 0 := by
  rcases h with rfl | hle
  · exact catalanRecPoly_zero_right g
  · rcases n with _ | _ | _ | n
    · exact catalanRecPoly_zero_right g
    · have : g = 0 := by omega
      subst this; exact catalanRecPoly_zero_one
    · have : g = 0 := by omega
      subst this; exact catalanRecPoly_zero_two
    · omega

/-- Unfolding of `catalanRecPoly g (m + 1)` as `laurentIntFromNegOne (catalanRecDeriv g m)`
for every strictly inductive pair `3 < 2 * g + (m + 1)`. -/
theorem catalanRecPoly_eq_int_deriv {g m : ℕ} (h : 3 < 2 * g + (m + 1)) :
    catalanRecPoly g (m + 1) = laurentIntFromNegOne (catalanRecDeriv g m) := by
  have hattach : ∀ (g m : ℕ),
      ∑ g₁ ∈ (Finset.range (g + 1)).attach, ∑ I : Finset (Fin m),
        (if 2 < 2 * g₁.1 + (I.card + 1) ∧ 2 < 2 * (g - g₁.1) + (Iᶜ.card + 1) then
          subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁.1 (I.card + 1))) *
            subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁.1) (Iᶜ.card + 1)))
        else 0) =
      ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
        (if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
          subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
            subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
        else 0) := fun g m ↦
    Finset.sum_attach (Finset.range (g + 1)) (fun g₁ ↦ ∑ I : Finset (Fin m),
      if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
        subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
          subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
      else 0)
  rcases g with _ | _ | g
  · rcases m with _ | _ | _ | m
    · omega
    · omega
    · omega
    · rw [catalanRecPoly.eq_def, catalanRecDeriv.eq_def]; simp only [dite_eq_ite, hattach]
  · rcases m with _ | m
    · omega
    · rw [catalanRecPoly.eq_def, catalanRecDeriv.eq_def]; simp only [dite_eq_ite, hattach]
  · rw [catalanRecPoly.eq_def, catalanRecDeriv.eq_def]; simp only [dite_eq_ite, hattach]; rfl

private lemma isOddOrConstInVar_laurentWitness11 (i : Fin 1) :
    IsOddOrConstInVar i laurentWitness11 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hexp : laurentWitness11 =
      AddMonoidAlgebra.single (Finsupp.single 0 3) (-1 / 384 : ℚ) +
      AddMonoidAlgebra.single (Finsupp.single 0 1) (3 / 128 : ℚ) +
      AddMonoidAlgebra.single 0 (1 / 24 : ℚ) +
      AddMonoidAlgebra.single (Finsupp.single 0 (-1)) (3 / 128 : ℚ) +
      AddMonoidAlgebra.single (Finsupp.single 0 (-3)) (-1 / 384 : ℚ) := by
    have hv : ∀ k : ℤ,
        AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) k) (1 : ℚ) *
          AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) 1) 1 =
        AddMonoidAlgebra.single (Finsupp.single 0 (k + 1)) 1 := fun k ↦ by
      rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one]
    have h1 : laurentVar (0 : Fin 1) ^ 2 = AddMonoidAlgebra.single (Finsupp.single 0 2) 1 :=
      laurentVar_sq_eq 0
    have h2 : laurentVar (0 : Fin 1) ^ 3 = AddMonoidAlgebra.single (Finsupp.single 0 3) 1 := by
      rw [pow_succ, h1, laurentVar_eq_single, hv]; norm_num
    have hi2 : laurentInvVar (0 : Fin 1) ^ 2 =
        AddMonoidAlgebra.single (Finsupp.single 0 (-2)) 1 := laurentInvVar_sq_eq 0
    have hi3 : laurentInvVar (0 : Fin 1) ^ 3 =
        AddMonoidAlgebra.single (Finsupp.single 0 (-3)) 1 := by
      rw [pow_succ, hi2, laurentInvVar_eq_single, AddMonoidAlgebra.single_mul_single,
        ← Finsupp.single_add,
        mul_one]; congr 2
    have hprod : laurentVar (0 : Fin 1) * laurentInvVar 0 = 1 := laurentVar_mul_laurentInvVar 0
    rw [laurentWitness11_eq]
    have halg :
        (-1 / 384 : ℚ) • (laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 3 +
          (1 / 64 : ℚ) • (laurentVar 0 + laurentInvVar 0 + 2) ^ 2 =
        (-1 / 384 : ℚ) • (laurentVar 0 ^ 3 + laurentInvVar 0 ^ 3) +
          (3 / 128 : ℚ) • (laurentVar 0 + laurentInvVar 0) +
            (1 / 24 : ℚ) • (1 : LaurentPoly 1) := by
      have hsq : (laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 2 =
          laurentVar 0 ^ 2 + laurentInvVar 0 ^ 2 +
            (4 : ℚ) • laurentVar 0 + (4 : ℚ) • laurentInvVar 0 + (6 : ℚ) • (1 : LaurentPoly 1) := by
        have h4 : ∀ x : LaurentPoly 1, (4 : ℚ) • x = 4 * x := fun x ↦ by
          rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl
        have h6 : (6 : ℚ) • (1 : LaurentPoly 1) = 6 := by
          rw [show (6 : ℚ) = ((6 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
            mul_one]; rfl
        rw [h4, h4, h6]
        linear_combination 2 * hprod
      have hcube : (laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 3 =
          laurentVar 0 ^ 3 + laurentInvVar 0 ^ 3 +
            (6 : ℚ) • laurentVar 0 ^ 2 + (6 : ℚ) • laurentInvVar 0 ^ 2 +
            (15 : ℚ) • laurentVar 0 + (15 : ℚ) • laurentInvVar 0 +
            (20 : ℚ) • (1 : LaurentPoly 1) := by
        have h6 : ∀ x : LaurentPoly 1, (6 : ℚ) • x = 6 * x := fun x ↦ by
          rw [show (6 : ℚ) = ((6 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl
        have h15 : ∀ x : LaurentPoly 1, (15 : ℚ) • x = 15 * x := fun x ↦ by
          rw [show (15 : ℚ) = ((15 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl
        have h20 : (20 : ℚ) • (1 : LaurentPoly 1) = 20 := by
          rw [show (20 : ℚ) = ((20 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
            mul_one]; rfl
        rw [h6, h6, h15, h15, h20]
        calc (laurentVar (0 : Fin 1) + laurentInvVar 0 + 2) ^ 3
            = (laurentVar 0 + laurentInvVar 0 + 2) ^ 2 *
                (laurentVar 0 + laurentInvVar 0 + 2) := by ring
          _ = (laurentVar 0 ^ 2 + laurentInvVar 0 ^ 2 +
                4 * laurentVar 0 + 4 * laurentInvVar 0 + 6) *
                (laurentVar 0 + laurentInvVar 0 + 2) := by
              have h4 : ∀ x : LaurentPoly 1, (4 : ℚ) • x = 4 * x := fun x ↦ by
                rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul,
                  nsmul_eq_mul]; rfl
              have h6' : (6 : ℚ) • (1 : LaurentPoly 1) = 6 := by
                rw [show (6 : ℚ) = ((6 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul,
                  nsmul_eq_mul, mul_one]; rfl
              rw [hsq, h4, h4, h6']
          _ = laurentVar 0 ^ 3 + laurentInvVar 0 ^ 3 +
                6 * laurentVar 0 ^ 2 + 6 * laurentInvVar 0 ^ 2 +
                15 * laurentVar 0 + 15 * laurentInvVar 0 + 20 := by
              linear_combination (laurentVar (0 : Fin 1) + laurentInvVar 0 + 8) * hprod
      rw [hsq, hcube]
      module
    rw [halg, h2, hi3, laurentVar_eq_single, laurentInvVar_eq_single, AddMonoidAlgebra.one_def]
    simp only [smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; abel
  rw [hexp]
  have hs : ∀ (k : ℤ) (c : ℚ), (k = 0 ∨ Odd k) →
      IsOddOrConstInVar (0 : Fin 1) (AddMonoidAlgebra.single (Finsupp.single 0 k) c) := by
    intro k c hk
    rw [isOddOrConstInVar_iff]
    intro e he
    by_cases hc : c = 0
    · simp [hc] at he
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at he
      subst he; simpa using hk
  refine isOddOrConstInVar_add (isOddOrConstInVar_add (isOddOrConstInVar_add
    (isOddOrConstInVar_add ?_ ?_) ?_) ?_) ?_
  · exact hs 3 _ (Or.inr ⟨1, rfl⟩)
  · exact hs 1 _ (Or.inr ⟨0, rfl⟩)
  · simpa using hs 0 _ (Or.inl rfl)
  · exact hs (-1) _ (Or.inr ⟨-1, by norm_num⟩)
  · exact hs (-3) _ (Or.inr ⟨-2, by norm_num⟩)

private lemma isOddOrConstInVar_laurentWitness03 (i : Fin 3) :
    IsOddOrConstInVar i laurentWitness03 := by
  have hterm : ∀ (s : ℤ), (s = 0 ∨ Odd s) →
      IsOddOrConstInVar i
        ((AddMonoidAlgebra.single (Finsupp.single 0 s) (1 : ℚ) + 1) *
          (AddMonoidAlgebra.single (Finsupp.single 1 s) 1 + 1) *
          (AddMonoidAlgebra.single (Finsupp.single 2 s) 1 + 1)) := by
    intro s hs
    rw [isOddOrConstInVar_iff]
    intro e he
    have hfactor : ∀ (j : Fin 3) (a : Fin 3 →₀ ℤ),
        a ∈ (AddMonoidAlgebra.single (Finsupp.single j s) (1 : ℚ) + 1).coeff.support →
        a = Finsupp.single j s ∨ a = 0 := by
      intro j a ha
      rcases Finset.mem_union.mp (Finsupp.support_add ha) with h1 | h2
      · change a ∈ (AddMonoidAlgebra.single (Finsupp.single j s) (1 : ℚ)).coeff.support at h1
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at h1
        exact Or.inl h1
      · change a ∈ (1 : LaurentPoly 3).coeff.support at h2
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h2
        exact Or.inr h2
    classical
    open Pointwise in
    have h1 := AddMonoidAlgebra.support_coeff_mul_subset _ _ he
    obtain ⟨ab, hab, c, hc, rfl⟩ := Finset.mem_add.mp h1
    open Pointwise in
    have h2 := AddMonoidAlgebra.support_coeff_mul_subset _ _ hab
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h2
    rcases hfactor 0 a ha with rfl | rfl <;>
      rcases hfactor 1 b hb with rfl | rfl <;>
      rcases hfactor 2 c hc with rfl | rfl <;>
      fin_cases i <;>
      simp [Finsupp.add_apply, hs]
  simp only [laurentWitness03_eq, laurentVar_eq_single, laurentInvVar_eq_single]
  exact isOddOrConstInVar_add
    (isOddOrConstInVar_smul _ (hterm 1 (Or.inr ⟨0, rfl⟩)))
    (isOddOrConstInVar_smul _ (hterm (-1) (Or.inr ⟨-1, by norm_num⟩)))

private lemma isEvenInVar_zero_divDiffTerm {m : ℕ} (k : Fin (m + 1)) (Q : LaurentPoly (m + 1)) :
    IsEvenInVar 0 (divDiffTerm k Q) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simpa using isEvenInVar_zero 0
  | add Q₁ Q₂ h₁ h₂ => rw [map_add]; exact isEvenInVar_add h₁ h₂
  | single e c =>
    rw [divDiffTerm_single]
    split_ifs with heven hpos hneg
    · refine isEvenInVar_smul _ (isEvenInVar_sum _ _ fun j _ ↦ ?_)
      rw [isEvenInVar_iff]
      intro a ha
      rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at ha
      subst ha; rw [liftExp_zero]; exact ⟨j, by omega⟩
    · refine isEvenInVar_smul _ (isEvenInVar_sum _ _ fun j _ ↦ ?_)
      rw [isEvenInVar_iff]
      intro a ha
      rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at ha
      subst ha; rw [liftExp_zero]; exact ⟨-((j : ℤ) + 1), by omega⟩
    · exact isEvenInVar_zero 0
    · exact isEvenInVar_zero 0

private lemma isOddOrConstInVar_succ_divDiffTerm {m : ℕ} (k : Fin (m + 1)) (i : Fin (m + 1))
    {Q : LaurentPoly (m + 1)} (hQ : ∀ j : Fin m, IsOddOrConstInVar j.succ Q) :
    IsOddOrConstInVar i.succ (divDiffTerm k Q) := by
  rw [laurentPoly_eq_sum_single Q, Finsupp.sum, map_sum]
  refine isOddOrConstInVar_sum _ _ fun e he ↦ ?_
  rw [divDiffTerm_single]
  have check_exp : ∀ (a b : ℤ), Odd b →
      IsOddOrConstInVar i.succ (AddMonoidAlgebra.single (liftExp k e a b) (1 : ℚ)) := by
    intro a b hb
    rw [isOddOrConstInVar_iff]
    intro x hx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hx
    subst hx
    by_cases hik : i.succ = k.succ
    · rw [hik, liftExp_k_succ]; exact Or.inr hb
    · obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hik
      rw [← hy]
      cases y using Fin.cases with
      | zero => exact absurd (hy.symm.trans (succAbove_succ_zero k)) (Fin.succ_ne_zero i)
      | succ j => rw [liftExp_succAbove_succ]; exact (isOddOrConstInVar_iff _ _).mp (hQ j) e he
  split_ifs with heven hpos hneg
  · refine isOddOrConstInVar_smul _ (isOddOrConstInVar_sum _ _ fun j _ ↦ ?_)
    exact check_exp _ _ ⟨((e 0 / 2).toNat - 1 - j : ℕ), by omega⟩
  · refine isOddOrConstInVar_smul _ (isOddOrConstInVar_sum _ _ fun j _ ↦ ?_)
    exact check_exp _ _ ⟨-((((-(e 0 / 2)).toNat - j : ℕ) : ℤ)), by omega⟩
  · exact isOddOrConstInVar_zero _
  · exact isOddOrConstInVar_zero _

private lemma support_only_zero_mul {m : ℕ} {P Q : LaurentPoly (m + 1)} (i : Fin m)
    (hP : ∀ e ∈ P.coeff.support, e i.succ = 0) (hQ : IsOddOrConstInVar i.succ Q) :
    IsOddOrConstInVar i.succ (P * Q) := by
  classical
  rw [isOddOrConstInVar_iff]
  open Pointwise in
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset P Q he)
  simp only [Finsupp.add_apply, hP a ha, zero_add]
  exact (isOddOrConstInVar_iff _ _).mp hQ b hb

private lemma prefactor_poly_zero_succ {m : ℕ} (i : Fin m) :
    ∀ e ∈ (laurentVar (0 : Fin (m + 1)) ^ 4 - 3 • laurentVar 0 ^ 2 + 3 -
        laurentInvVar 0 ^ 2).coeff.support, e i.succ = 0 := by
  have hsingle : ∀ (k : ℤ) (c : ℚ) (e : Fin (m + 1) →₀ ℤ),
      e ∈ (AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) k) c).coeff.support →
      e i.succ = 0 := by
    intro k c e he
    by_cases hc : c = 0
    · simp [hc] at he
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at he
      subst he; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
  have hadd : ∀ {A B : LaurentPoly (m + 1)},
      (∀ e ∈ A.coeff.support, e i.succ = 0) → (∀ e ∈ B.coeff.support, e i.succ = 0) →
      ∀ e ∈ (A + B).coeff.support, e i.succ = 0 :=
    fun hA hB e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hA e) (hB e)
  have hsub : ∀ {A B : LaurentPoly (m + 1)},
      (∀ e ∈ A.coeff.support, e i.succ = 0) → (∀ e ∈ B.coeff.support, e i.succ = 0) →
      ∀ e ∈ (A - B).coeff.support, e i.succ = 0 := by
    intro A B hA hB e he
    rw [sub_eq_add_neg] at he
    exact hadd hA (fun x hx ↦ hB x (by simpa using hx)) e he
  refine hsub (hadd (hsub ?_ ?_) ?_) ?_
  · rw [laurentVar_pow_four_eq]; exact hsingle 4 1
  · rw [laurentVar_sq_eq, ← Nat.cast_smul_eq_nsmul ℚ]
    exact fun e he ↦ hsingle 2 1 e (Finsupp.support_smul he)
  · rw [show (3 : LaurentPoly (m + 1)) = ((3 : ℕ) : LaurentPoly (m + 1)) from rfl,
      AddMonoidAlgebra.natCast_def]
    intro e he
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ (by norm_num),
      Finset.mem_singleton] at he
    subst he; rfl
  · rw [laurentInvVar_sq_eq]; exact hsingle (-2) 1

private lemma linPrefactor1_zero_succ {m : ℕ} (i : Fin m) :
    ∀ e ∈ (linPrefactor1 m).coeff.support, e i.succ = 0 := by
  rw [linPrefactor1]
  intro e he; have he' := Finsupp.support_smul he
  have hsingle : ∀ (k : ℤ) (c : ℚ) (e : Fin (m + 1) →₀ ℤ),
      e ∈ (AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) k) c).coeff.support →
      e i.succ = 0 := by
    intro k c e he
    by_cases hc : c = 0
    · simp [hc] at he
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at he
      subst he; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
  have hadd : ∀ {A B : LaurentPoly (m + 1)},
      (∀ e ∈ A.coeff.support, e i.succ = 0) → (∀ e ∈ B.coeff.support, e i.succ = 0) →
      ∀ e ∈ (A + B).coeff.support, e i.succ = 0 :=
    fun hA hB e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hA e) (hB e)
  have hsub : ∀ {A B : LaurentPoly (m + 1)},
      (∀ e ∈ A.coeff.support, e i.succ = 0) → (∀ e ∈ B.coeff.support, e i.succ = 0) →
      ∀ e ∈ (A - B).coeff.support, e i.succ = 0 := by
    intro A B hA hB e he
    rw [sub_eq_add_neg] at he
    exact hadd hA (fun x hx ↦ hB x (by simpa using hx)) e he
  refine hadd (hsub ?_ ?_) ?_ e he'
  · rw [laurentVar_sq_eq]; exact hsingle 2 1
  · rw [show (2 : LaurentPoly (m + 1)) = ((2 : ℕ) : LaurentPoly (m + 1)) from rfl,
      AddMonoidAlgebra.natCast_def]
    intro a ha
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ (by norm_num),
      Finset.mem_singleton] at ha
    subst ha; rfl
  · rw [laurentInvVar_sq_eq]; exact hsingle (-2) 1

private lemma quadPrefactor_zero_succ {m : ℕ} (i : Fin m) :
    ∀ e ∈ (quadPrefactor m).coeff.support, e i.succ = 0 := by
  rw [quadPrefactor]
  exact fun e he ↦ prefactor_poly_zero_succ i e (Finsupp.support_smul he)

private lemma insertZeroVar_parity {m : ℕ} (k : Fin (m + 1)) {A : LaurentPoly (m + 1)}
    (h0 : IsEvenInVar 0 A) (hsucc : ∀ j : Fin m, IsOddOrConstInVar j.succ A) :
    IsEvenInVar 0 (insertZeroVar k.succ A) ∧
      ∀ i : Fin (m + 1), IsOddOrConstInVar i.succ (insertZeroVar k.succ A) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [isEvenInVar_iff]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_support_insertZeroVar k.succ A he
    rw [← succAbove_succ_zero k,
      Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective]
    exact (isEvenInVar_iff 0 A).mp h0 a ha
  · rw [isOddOrConstInVar_iff]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_support_insertZeroVar k.succ A he
    by_cases hik : i.succ = k.succ
    · rw [hik, Finsupp.mapDomain_of_notMem_range]
      · exact Or.inl rfl
      · rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj
    · obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hik
      rw [← hy, Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective]
      cases y using Fin.cases with
      | zero => exact absurd (hy.symm.trans (succAbove_succ_zero k)) (Fin.succ_ne_zero i)
      | succ j => exact (isOddOrConstInVar_iff j.succ A).mp (hsucc j) a ha

private lemma mergeLaurentOp_parity {m : ℕ} (k : Fin (m + 1)) {H : LaurentPoly (m + 1)}
    (hH : ∀ i : Fin (m + 1), IsOddOrConstInVar i H) :
    IsEvenInVar 0 (mergeLaurentOp k H) ∧
      ∀ i : Fin (m + 1), IsOddOrConstInVar i.succ (mergeLaurentOp k H) := by
  have hd0 : IsEvenInVar 0 (laurentDeriv 0 H) := isEvenInVar_laurentDeriv (hH 0)
  have hds : ∀ j : Fin m, IsOddOrConstInVar j.succ (laurentDeriv 0 H) := fun j ↦
    isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j).symm (hH j.succ)
  have hins := insertZeroVar_parity k hd0 hds
  have hqs : ∀ j : Fin m, IsOddOrConstInVar j.succ (qOp H) := fun j ↦ by
    rw [qOp]
    exact isOddOrConstInVar_smul _ (support_only_zero_mul j (prefactor_poly_zero_succ j) (hds j))
  rw [mergeLaurentOp]
  refine ⟨isEvenInVar_add (isEvenInVar_mul isEvenInVar_linPrefactor1 hins.1)
    (isEvenInVar_zero_divDiffTerm k _), fun i ↦ ?_⟩
  exact isOddOrConstInVar_add
    (support_only_zero_mul i (linPrefactor1_zero_succ i) (hins.2 i))
    (isOddOrConstInVar_succ_divDiffTerm k i hqs)

private lemma diagFirstTwo_parity {m : ℕ} {A : LaurentPoly (m + 2)}
    (h0 : IsEvenInVar 0 A) (h1 : IsEvenInVar 1 A)
    (hsucc : ∀ j : Fin m, IsOddOrConstInVar j.succ.succ A) :
    IsEvenInVar 0 (diagFirstTwo A) ∧
      ∀ j : Fin m, IsOddOrConstInVar j.succ (diagFirstTwo A) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [isEvenInVar_iff]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_support_diagFirstTwo A he
    rw [diagMap_mapDomain_zero]
    exact ((isEvenInVar_iff 0 A).mp h0 a ha).add ((isEvenInVar_iff 1 A).mp h1 a ha)
  · rw [isOddOrConstInVar_iff]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_support_diagFirstTwo A he
    rw [diagMap_mapDomain_succ]
    exact (isOddOrConstInVar_iff j.succ.succ A).mp (hsucc j) a ha

private lemma subsetEmbed_mul_compl_parity {m : ℕ} (I : Finset (Fin m))
    {A : LaurentPoly (I.card + 1)} {B : LaurentPoly (Iᶜ.card + 1)}
    (hA0 : IsEvenInVar 0 A) (hAs : ∀ j : Fin I.card, IsOddOrConstInVar j.succ A)
    (hB0 : IsEvenInVar 0 B) (hBs : ∀ j : Fin Iᶜ.card, IsOddOrConstInVar j.succ B) :
    IsEvenInVar 0 (subsetEmbed I A * subsetEmbed Iᶜ B) ∧
      ∀ k : Fin m, IsOddOrConstInVar k.succ (subsetEmbed I A * subsetEmbed Iᶜ B) := by
  have h0A : IsEvenInVar 0 (subsetEmbed I A) := by
    rw [isEvenInVar_iff]
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_support_subsetEmbed I A he
    have h0 : (0 : Fin (m + 1)) = subsetEmbedMap I 0 := (subsetEmbedMap_zero I).symm
    rw [h0, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I)]
    exact (isEvenInVar_iff 0 A).mp hA0 a ha
  have h0B : IsEvenInVar 0 (subsetEmbed Iᶜ B) := by
    rw [isEvenInVar_iff]
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_support_subsetEmbed Iᶜ B he
    have h0 : (0 : Fin (m + 1)) = subsetEmbedMap Iᶜ 0 := (subsetEmbedMap_zero Iᶜ).symm
    rw [h0, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective Iᶜ)]
    exact (isEvenInVar_iff 0 B).mp hB0 b hb
  refine ⟨isEvenInVar_mul h0A h0B, fun k ↦ ?_⟩
  rw [isOddOrConstInVar_iff]
  intro e he
  classical
  open Pointwise in
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
  obtain ⟨a, ha, rfl⟩ := mem_support_subsetEmbed I A hx
  obtain ⟨b, hb, rfl⟩ := mem_support_subsetEmbed Iᶜ B hy
  simp only [Finsupp.add_apply]
  by_cases hk : k ∈ I
  · have hnot : k.succ ∉ Set.range (subsetEmbedMap Iᶜ) := by
      rintro ⟨u, hu⟩
      cases u using Fin.cases with
      | zero =>
        rw [subsetEmbedMap_zero] at hu
        exact Fin.succ_ne_zero k hu.symm
      | succ j =>
        rw [subsetEmbedMap_succ] at hu
        have hmem := Finset.orderEmbOfFin_mem Iᶜ rfl j
        rw [Fin.succ_injective _ hu] at hmem
        exact (Finset.mem_compl.mp hmem) hk
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
    have hmem_range : k ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hk
    obtain ⟨j, hj⟩ := hmem_range
    have hj' : k.succ = subsetEmbedMap I j.succ := by rw [subsetEmbedMap_succ, hj]
    rw [hj', Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I)]
    exact (isOddOrConstInVar_iff j.succ A).mp (hAs j) a ha
  · have hnot : k.succ ∉ Set.range (subsetEmbedMap I) := by
      rintro ⟨u, hu⟩
      cases u using Fin.cases with
      | zero =>
        rw [subsetEmbedMap_zero] at hu
        exact Fin.succ_ne_zero k hu.symm
      | succ j =>
        rw [subsetEmbedMap_succ] at hu
        have hmem : I.orderEmbOfFin rfl j ∈ I := Finset.orderEmbOfFin_mem I rfl j
        rw [Fin.succ_injective _ hu] at hmem
        exact hk hmem
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add]
    have hkc : k ∈ Iᶜ := Finset.mem_compl.mpr hk
    have hmem_range : k ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hkc
    obtain ⟨j, hj⟩ := hmem_range
    have hj' : k.succ = subsetEmbedMap Iᶜ j.succ := by rw [subsetEmbedMap_succ, hj]
    rw [hj', Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective Iᶜ)]
    exact (isOddOrConstInVar_iff j.succ B).mp (hBs j) b hb

private lemma catalanRecDeriv_parity {g m : ℕ}
    (ih : ∀ g' n', 2 * g' + n' < 2 * g + (m + 1) →
      ∀ i : Fin n', IsOddOrConstInVar i (catalanRecPoly g' n')) :
    IsEvenInVar 0 (catalanRecDeriv g m) ∧
      ∀ j : Fin m, IsOddOrConstInVar j.succ (catalanRecDeriv g m) := by
  rw [catalanRecDeriv.eq_def]
  have hlin : IsEvenInVar 0 (match (motive := ∀ m, LaurentPoly (m + 1)) m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) ∧
      ∀ j : Fin m, IsOddOrConstInVar j.succ (match (motive := ∀ m, LaurentPoly (m + 1)) m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) := by
    cases m with
    | zero => exact ⟨isEvenInVar_zero 0, fun j ↦ Fin.elim0 j⟩
    | succ r =>
      have hrec := ih g (r + 1) (by omega)
      refine ⟨isEvenInVar_sum _ _ fun k _ ↦ (mergeLaurentOp_parity k hrec).1,
        fun j ↦ isOddOrConstInVar_sum _ _ fun k _ ↦ (mergeLaurentOp_parity k hrec).2 j⟩
  have hb1 : IsEvenInVar 0 (if 1 ≤ g then
        quadPrefactor m *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
        else 0) ∧
      ∀ j : Fin m, IsOddOrConstInVar j.succ (if 1 ≤ g then
        quadPrefactor m *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
        else 0) := by
    split_ifs with hg
    · have hrec := ih (g - 1) (m + 2) (by omega)
      have h1 : IsEvenInVar 1 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))) :=
        isEvenInVar_laurentDeriv (hrec 1)
      have h0 : IsOddOrConstInVar 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))) :=
        isOddOrConstInVar_laurentDeriv_ne Fin.zero_ne_one.symm (hrec 0)
      have h0' : IsEvenInVar 0
          (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2)))) :=
        isEvenInVar_laurentDeriv h0
      have h1' : IsEvenInVar 1
          (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2)))) :=
        isEvenInVar_laurentDeriv_ne Fin.zero_ne_one h1
      have hs' : ∀ j : Fin m, IsOddOrConstInVar j.succ.succ
          (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2)))) := fun j ↦
        isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero _).symm
          (isOddOrConstInVar_laurentDeriv_ne
            (by intro h; exact Fin.succ_ne_zero j (Fin.succ_injective _ h.symm))
            (hrec j.succ.succ))
      have hdiag := diagFirstTwo_parity h0' h1' hs'
      exact ⟨isEvenInVar_mul isEvenInVar_quadPrefactor hdiag.1,
        fun j ↦ support_only_zero_mul j (quadPrefactor_zero_succ j) (hdiag.2 j)⟩
    · exact ⟨isEvenInVar_zero 0, fun j ↦ isOddOrConstInVar_zero j.succ⟩
  have hb2 : IsEvenInVar 0 (quadPrefactor m *
        ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
          else 0) ∧
      ∀ j : Fin m, IsOddOrConstInVar j.succ (quadPrefactor m *
        ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
          else 0) := by
    have hsum0 : IsEvenInVar 0
        (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
          else 0) := by
      refine isEvenInVar_sum _ _ fun g₁ hg₁ ↦ isEvenInVar_sum _ _ fun I _ ↦ ?_
      split_ifs with hsp
      · have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
        have hcard : I.card + Iᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
        have hrec1 := ih g₁ (I.card + 1) (by omega)
        have hrec2 := ih (g - g₁) (Iᶜ.card + 1) (by omega)
        exact (subsetEmbed_mul_compl_parity I
          (isEvenInVar_laurentDeriv (hrec1 0))
          (fun j ↦ isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j).symm (hrec1 j.succ))
          (isEvenInVar_laurentDeriv (hrec2 0))
          (fun j ↦ isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j).symm (hrec2 j.succ))).1
      · exact isEvenInVar_zero 0
    have hsums : ∀ k : Fin m, IsOddOrConstInVar k.succ
        (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
            subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
              subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
          else 0) := fun k ↦ by
      refine isOddOrConstInVar_sum _ _ fun g₁ hg₁ ↦ isOddOrConstInVar_sum _ _ fun I _ ↦ ?_
      split_ifs with hsp
      · have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
        have hcard : I.card + Iᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
        have hrec1 := ih g₁ (I.card + 1) (by omega)
        have hrec2 := ih (g - g₁) (Iᶜ.card + 1) (by omega)
        exact (subsetEmbed_mul_compl_parity I
          (isEvenInVar_laurentDeriv (hrec1 0))
          (fun j ↦ isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j).symm (hrec1 j.succ))
          (isEvenInVar_laurentDeriv (hrec2 0))
          (fun j ↦ isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j).symm (hrec2 j.succ))).2 k
      · exact isOddOrConstInVar_zero _
    exact ⟨isEvenInVar_mul isEvenInVar_quadPrefactor hsum0,
      fun j ↦ support_only_zero_mul j (quadPrefactor_zero_succ j) (hsums j)⟩
  exact ⟨isEvenInVar_add (isEvenInVar_add hlin.1 hb1.1) hb2.1,
    fun j ↦ isOddOrConstInVar_add (isOddOrConstInVar_add (hlin.2 j) (hb1.2 j)) (hb2.2 j)⟩

/-- Every `catalanRecPoly g n` is odd-or-constant in every coordinate `i : Fin n`. -/
theorem isOddOrConst_catalanRecPoly (g n : ℕ) (i : Fin n) :
    IsOddOrConstInVar i (catalanRecPoly g n) := by
  suffices ∀ k g n, 2 * g + n = k → ∀ i : Fin n, IsOddOrConstInVar i (catalanRecPoly g n) from
    this (2 * g + n) g n rfl i
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g n hk i
    rcases n with _ | m
    · exact Fin.elim0 i
    · by_cases hle : 2 * g + (m + 1) ≤ 2
      · rw [catalanRecPoly_of_unstable (Or.inr hle)]; exact isOddOrConstInVar_zero i
      · by_cases h3 : 2 * g + (m + 1) = 3
        · rcases g with _ | _ | g
          · have hm : m = 2 := by omega
            subst hm; rw [catalanRecPoly_zero_three]; exact isOddOrConstInVar_laurentWitness03 i
          · have hm : m = 0 := by omega
            subst hm; rw [catalanRecPoly_one_one]; exact isOddOrConstInVar_laurentWitness11 i
          · omega
        · have hgt : 3 < 2 * g + (m + 1) := by omega
          rw [catalanRecPoly_eq_int_deriv hgt]
          have hderiv := catalanRecDeriv_parity (g := g) (m := m)
            (fun g' n' hlt ↦ ih (2 * g' + n') (by omega) g' n' rfl)
          cases i using Fin.cases with
          | zero => exact isOddOrConstInVar_laurentIntFromNegOne _
          | succ j => exact isOddOrConstInVar_succ_laurentIntFromNegOne j (hderiv.2 j)

/-- `catalanRecDeriv g m` is always even in variable `0`. -/
theorem isEvenInVar_catalanRecDeriv (g m : ℕ) : IsEvenInVar 0 (catalanRecDeriv g m) :=
  (catalanRecDeriv_parity (g := g) (m := m) fun g' n' _ ↦ isOddOrConst_catalanRecPoly g' n').1

/-- **Derivative recursion**: for `3 < 2 * g + (m + 1)`,
`laurentDeriv 0 (catalanRecPoly g (m + 1)) = catalanRecDeriv g m`. -/
theorem catalanRecPoly_succ_deriv {g m : ℕ} (h : 3 < 2 * g + (m + 1)) :
    laurentDeriv 0 (catalanRecPoly g (m + 1)) = catalanRecDeriv g m := by
  rw [catalanRecPoly_eq_int_deriv h]
  exact laurentDeriv_laurentIntFromNegOne (isEvenInVar_catalanRecDeriv g m)

/-- **Boundary vanishing**: every `catalanRecPoly g (m + 1)` vanishes at `t_0 = -1`. -/
theorem evalVar_negOne_catalanRecPoly (g m : ℕ) :
    laurentEvalVar 0 (-1) (catalanRecPoly g (m + 1)) = 0 := by
  by_cases hle : 2 * g + (m + 1) ≤ 2
  · rw [catalanRecPoly_of_unstable (Or.inr hle), map_zero]
  · by_cases h3 : 2 * g + (m + 1) = 3
    · rcases g with _ | _ | g
      · have hm : m = 2 := by omega
        subst hm; rw [catalanRecPoly_zero_three, laurentWitness03_eq]
        simp only [map_add, map_smul, map_mul, map_one, laurentEvalVar_laurentVar_self,
          laurentEvalVar_laurentInvVar_self]
        have hneg : ((-1 : ℚˣ) : ℚ) = -1 := rfl
        have hinv : (((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = -1 := by decide
        rw [hneg, hinv, map_neg, map_one]
        simp
      · have hm : m = 0 := by omega
        subst hm; rw [catalanRecPoly_one_one, laurentWitness11_eq]
        simp only [map_add, map_smul, map_pow, map_ofNat, laurentEvalVar_laurentVar_self,
          laurentEvalVar_laurentInvVar_self]
        have hneg : ((-1 : ℚˣ) : ℚ) = -1 := rfl
        have hinv : (((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = -1 := by decide
        rw [hneg, hinv, map_neg, map_one]
        have hw0 : (-1 : LaurentPoly 0) + (-1) + 2 = 0 := by ring
        rw [hw0]; simp
      · omega
    · rw [catalanRecPoly_eq_int_deriv (by omega), laurentEvalVar_negOne_laurentIntFromNegOne]

end PaperLib.CellGraph
