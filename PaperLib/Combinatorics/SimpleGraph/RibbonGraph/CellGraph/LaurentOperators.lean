module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.Defs

/-!
# Algebraic Operators, Parity, and Formal Integration on Multivariate Laurent Polynomials

This module develops the algebraic differential, Euler-derivation, evaluation, variable-reindexing,
parity, and formal integration operators on multivariate Laurent polynomials
$\mathbb{Q}[t_0^{\pm 1}, \dots, t_{n-1}^{\pm 1}]$, and establishes the spectral Euler-derivation
chain rule under Catalan series evaluation, under standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.laurentDeriv`, `PaperLib.CellGraph.laurentEulerDeriv`,
  `PaperLib.CellGraph.eulerDerivSeries`: partial and Euler derivations on Laurent polynomials and
  multivariate power series.
* `PaperLib.CellGraph.laurentEvalVar`, `PaperLib.CellGraph.permVarsLaurent`,
  `PaperLib.CellGraph.insertZeroVar`, `PaperLib.CellGraph.substZeroTo`,
  `PaperLib.CellGraph.diagFirstTwo`, `PaperLib.CellGraph.subsetEmbed`: single-variable evaluation
  and coordinate-reindexing homomorphisms.
* `PaperLib.CellGraph.IsOddOrConstInVar`, `PaperLib.CellGraph.IsEvenInVar`,
  `PaperLib.CellGraph.laurentIntFromNegOne`: coordinate parity predicates and formal antiderivative
  normalized to vanish at $t_0 = -1$.

## Main results

* `PaperLib.CellGraph.laurentDeriv_mul`, `PaperLib.CellGraph.laurentDeriv_comm`,
  `PaperLib.CellGraph.laurentEulerDeriv_mul`,
  `PaperLib.CellGraph.evalLaurentAtOne_laurentEulerDeriv`,
  `PaperLib.CellGraph.evalLaurentInSeries_laurentEulerDeriv`: Leibniz rules and spectral chain rule.
* `PaperLib.CellGraph.isEvenInVar_laurentDeriv`,
  `PaperLib.CellGraph.laurentDeriv_laurentIntFromNegOne`,
  `PaperLib.CellGraph.laurentEvalVar_negOne_laurentIntFromNegOne`,
  `PaperLib.CellGraph.isOddOrConstInVar_laurentIntFromNegOne`,
  `PaperLib.CellGraph.eq_laurentIntFromNegOne`: fundamental theorem of calculus on Laurent
  polynomials.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Differential, Evaluation, and Variable-Map Operators on `LaurentPoly` -/

/-- Monomial representation of `laurentVar i ^ 2`. -/
theorem laurentVar_sq_eq {n : ℕ} (i : Fin n) :
    laurentVar i ^ 2 = AddMonoidAlgebra.single (Finsupp.single i 2) 1 := by
  rw [laurentVar_eq_single, sq, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
    mul_one]; rfl

/-- Monomial representation of `laurentVar i ^ 4`. -/
theorem laurentVar_pow_four_eq {n : ℕ} (i : Fin n) :
    laurentVar i ^ 4 = AddMonoidAlgebra.single (Finsupp.single i 4) 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, laurentVar_sq_eq,
    AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one]; rfl

/-- Monomial representation of `laurentInvVar i ^ 2`. -/
theorem laurentInvVar_sq_eq {n : ℕ} (i : Fin n) :
    laurentInvVar i ^ 2 = AddMonoidAlgebra.single (Finsupp.single i (-2)) 1 := by
  rw [laurentInvVar_eq_single, sq, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
    mul_one]
  congr 2

/-- Monomial expansion of any Laurent polynomial over its coefficient support. -/
theorem laurentPoly_eq_sum_single {n : ℕ} (F : LaurentPoly n) :
    F = F.coeff.sum fun e c ↦ AddMonoidAlgebra.single e c := by
  symm
  rw [Finsupp.sum]
  have h : ∀ (s : Finset (Fin n →₀ ℤ)) (a : Fin n →₀ ℤ),
      (∑ b ∈ s, AddMonoidAlgebra.single b (F.coeff b)).coeff a =
        if a ∈ s then F.coeff a else 0 := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro a; simp
    | cons b s hb ih =>
      intro a
      rw [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        AddMonoidAlgebra.coeff_single]
      by_cases hab : a = b
      · subst hab; simp [hb]
      · simp [hab, Finsupp.single_eq_of_ne hab]
  ext a
  rw [h F.coeff.support a]
  split_ifs with ha
  · rfl
  · exact (Finsupp.notMem_support_iff.mp ha).symm

/-- Any exponent in the support of a finite sum of Laurent polynomials lies in the support of
some summand. -/
theorem mem_support_finset_sum {n : ℕ} {ι : Type*} {s : Finset ι} {f : ι → LaurentPoly n}
    {e : Fin n →₀ ℤ} (he : e ∈ (∑ a ∈ s, f a).coeff.support) :
    ∃ a ∈ s, e ∈ (f a).coeff.support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hmem⟩ := ih h2
      exact ⟨b, Finset.mem_insert_of_mem hb, hmem⟩

/-- Partial derivative $\partial / \partial t_i$ on `LaurentPoly n`, sending
`c * t^e` to `(e i : ℚ) * c * t^(e - single i 1)`. -/
noncomputable def laurentDeriv {n : ℕ} (i : Fin n) : LaurentPoly n →ₗ[ℚ] LaurentPoly n where
  toFun F := F.coeff.sum fun e c ↦
    AddMonoidAlgebra.single (e - Finsupp.single i 1) ((e i : ℚ) * c)
  map_add' F G := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun e ↦ by simp)
      (fun e c₁ c₂ ↦ by rw [mul_add, AddMonoidAlgebra.single_add])
  map_smul' r F := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun e ↦ by simp)]
    simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul, AddMonoidAlgebra.smul_single]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1; ring

/-- Action of `laurentDeriv i` on a single monomial. -/
@[simp] theorem laurentDeriv_single {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (c : ℚ) :
    laurentDeriv i (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (e - Finsupp.single i 1) ((e i : ℚ) * c) := by
  change (AddMonoidAlgebra.single e c).coeff.sum
    (fun (e : Fin n →₀ ℤ) (c : ℚ) ↦
      AddMonoidAlgebra.single (e - Finsupp.single i 1) ((e i : ℚ) * c)) = _
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

/-- Coefficient formula for `laurentDeriv i F`. -/
theorem coeff_laurentDeriv {n : ℕ} (i : Fin n) (F : LaurentPoly n) (a : Fin n →₀ ℤ) :
    (laurentDeriv i F).coeff a = ((a i + 1 : ℤ) : ℚ) * F.coeff (a + Finsupp.single i 1) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, hG]; ring
  | single e c =>
    rw [laurentDeriv_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : e - Finsupp.single i 1 = a
    · subst h
      have heq : e = e - Finsupp.single i 1 + Finsupp.single i 1 := by abel
      rw [Finsupp.single_eq_same, ← heq, Finsupp.single_eq_same]
      simp [Finsupp.sub_apply]
    · have h' : e ≠ a + Finsupp.single i 1 := fun heq ↦ h (by rw [heq]; abel)
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h'), mul_zero]

/-- `laurentDeriv i` annihilates `1`. -/
@[simp] theorem laurentDeriv_one {n : ℕ} (i : Fin n) :
    laurentDeriv i (1 : LaurentPoly n) = 0 := by
  rw [AddMonoidAlgebra.one_def, laurentDeriv_single]; simp

/-- `laurentDeriv i` on a coordinate variable `laurentVar j`. -/
theorem laurentDeriv_laurentVar {n : ℕ} (i j : Fin n) :
    laurentDeriv i (laurentVar j) = if i = j then 1 else 0 := by
  rw [laurentVar_eq_single, laurentDeriv_single]
  by_cases h : i = j
  · subst h; simp [AddMonoidAlgebra.one_def]
  · simp [h]

/-- `laurentDeriv i (laurentVar i) = 1`. -/
@[simp] theorem laurentDeriv_laurentVar_same {n : ℕ} (i : Fin n) :
    laurentDeriv i (laurentVar i) = 1 := by
  simp [laurentDeriv_laurentVar]

/-- `laurentDeriv i` on an inverse coordinate variable `laurentInvVar j`. -/
theorem laurentDeriv_laurentInvVar {n : ℕ} (i j : Fin n) :
    laurentDeriv i (laurentInvVar j) = if i = j then -(laurentInvVar i ^ 2) else 0 := by
  rw [laurentInvVar_eq_single, laurentDeriv_single]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, laurentInvVar_sq_eq,
      ← AddMonoidAlgebra.single_neg]
    have hexp : Finsupp.single i (-1 : ℤ) - Finsupp.single i 1 = Finsupp.single i (-2) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [hexp]; simp
  · simp [h]

/-- `laurentDeriv i (laurentInvVar i) = -(laurentInvVar i ^ 2)`. -/
@[simp] theorem laurentDeriv_laurentInvVar_same {n : ℕ} (i : Fin n) :
    laurentDeriv i (laurentInvVar i) = -(laurentInvVar i ^ 2) := by
  simp [laurentDeriv_laurentInvVar]

/-- Product rule for `laurentDeriv`. -/
theorem laurentDeriv_mul {n : ℕ} (i : Fin n) (F G : LaurentPoly n) :
    laurentDeriv i (F * G) = laurentDeriv i F * G + F * laurentDeriv i G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | single a c =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add G₁ G₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
    | single b d =>
      simp only [AddMonoidAlgebra.single_mul_single, laurentDeriv_single, Finsupp.add_apply,
        Int.cast_add]
      have h1 : a - Finsupp.single i 1 + b = a + b - Finsupp.single i 1 := by abel
      have h2 : a + (b - Finsupp.single i 1) = a + b - Finsupp.single i 1 := by abel
      rw [h1, h2, ← AddMonoidAlgebra.single_add]; congr 1; ring

/-- Mixed partial derivatives commute on `LaurentPoly n`. -/
theorem laurentDeriv_comm {n : ℕ} (i j : Fin n) (F : LaurentPoly n) :
    laurentDeriv i (laurentDeriv j F) = laurentDeriv j (laurentDeriv i F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, hF, hG]
  | single e c =>
    simp only [laurentDeriv_single]
    have hsub : e - Finsupp.single j 1 - Finsupp.single i 1 =
        e - Finsupp.single i 1 - Finsupp.single j 1 := by abel
    rw [hsub]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne hij,
        Finsupp.single_eq_of_ne (Ne.symm hij), sub_zero]
      congr 1; ring

/-- The spectral Euler derivation $\frac{1}{4}(t_i^3 - t_i^{-1}) \frac{\partial}{\partial t_i}$
on `LaurentPoly n`, corresponding to $u_i \frac{\partial}{\partial u_i}$ under spectral Catalan
evaluation. -/
noncomputable def laurentEulerDeriv {n : ℕ} (i : Fin n) : LaurentPoly n →ₗ[ℚ] LaurentPoly n where
  toFun F := (1 / 4 : ℚ) • ((laurentVar i ^ 3 - laurentInvVar i) * laurentDeriv i F)
  map_add' F G := by simp only [map_add, mul_add, smul_add]
  map_smul' r F := by
    simp only [map_smul, mul_smul_comm, RingHom.id_apply, smul_comm r (1 / 4 : ℚ)]

/-- Explicit formula for `laurentEulerDeriv i F`. -/
theorem laurentEulerDeriv_apply {n : ℕ} (i : Fin n) (F : LaurentPoly n) :
    laurentEulerDeriv i F =
      (1 / 4 : ℚ) • ((laurentVar i ^ 3 - laurentInvVar i) * laurentDeriv i F) := by
  rw [laurentEulerDeriv]; rfl

/-- Evaluation at `(1, ..., 1)` kills `laurentEulerDeriv i F`. -/
@[simp] theorem evalLaurentAtOne_laurentEulerDeriv {n : ℕ} (i : Fin n) (F : LaurentPoly n) :
    evalLaurentAtOne (laurentEulerDeriv i F) = 0 := by
  rw [laurentEulerDeriv_apply]
  simp only [map_smul, map_mul, map_sub, map_pow, evalLaurentAtOne_laurentVar,
    evalLaurentAtOne_laurentInvVar, one_pow, sub_self, zero_mul, smul_zero]

/-- Product rule for `laurentEulerDeriv`. -/
theorem laurentEulerDeriv_mul {n : ℕ} (i : Fin n) (F G : LaurentPoly n) :
    laurentEulerDeriv i (F * G) = laurentEulerDeriv i F * G + F * laurentEulerDeriv i G := by
  simp only [laurentEulerDeriv_apply, laurentDeriv_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, ← smul_add]
  congr 1; ring

/-- The Euler derivation $u_i \frac{\partial}{\partial u_i}$ on `MvPowerSeries (Fin n) ℚ`,
multiplying the `e`-th coefficient by `(e i : ℚ)`. -/
noncomputable def eulerDerivSeries {n : ℕ} (i : Fin n) :
    MvPowerSeries (Fin n) ℚ →ₗ[ℚ] MvPowerSeries (Fin n) ℚ where
  toFun f := fun e ↦ (e i : ℚ) * MvPowerSeries.coeff e f
  map_add' f g := by
    ext e
    change (e i : ℚ) * MvPowerSeries.coeff e (f + g) =
      (e i : ℚ) * MvPowerSeries.coeff e f + (e i : ℚ) * MvPowerSeries.coeff e g
    rw [map_add, mul_add]
  map_smul' r f := by
    ext e
    change (e i : ℚ) * MvPowerSeries.coeff e (r • f) =
      r * ((e i : ℚ) * MvPowerSeries.coeff e f)
    rw [map_smul, smul_eq_mul]; ring

/-- Coefficient formula for `eulerDerivSeries i f`. -/
@[simp] theorem coeff_eulerDerivSeries {n : ℕ} (i : Fin n) (f : MvPowerSeries (Fin n) ℚ)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (eulerDerivSeries i f) = (e i : ℚ) * MvPowerSeries.coeff e f := by
  rw [eulerDerivSeries]; rfl

/-- Product rule for `eulerDerivSeries`. -/
theorem eulerDerivSeries_mul {n : ℕ} (i : Fin n) (f g : MvPowerSeries (Fin n) ℚ) :
    eulerDerivSeries i (f * g) = eulerDerivSeries i f * g + f * eulerDerivSeries i g := by
  ext e
  simp only [coeff_eulerDerivSeries, map_add, MvPowerSeries.coeff_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum : pq.1 i + pq.2 i = e i := by
    have h := Finset.mem_antidiagonal.mp hpq
    simpa [Finsupp.add_apply] using congrArg (fun x : Fin n →₀ ℕ ↦ x i) h
  rw [← hsum, Nat.cast_add]; ring

private lemma eulerDerivSeries_one {n : ℕ} (i : Fin n) :
    eulerDerivSeries i (1 : MvPowerSeries (Fin n) ℚ) = 0 := by
  ext e; simp only [coeff_eulerDerivSeries, map_zero, MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · ring

private lemma eulerDerivSeries_X {n : ℕ} (i j : Fin n) :
    eulerDerivSeries i (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ) =
      if i = j then MvPowerSeries.X j else 0 := by
  ext e
  rw [coeff_eulerDerivSeries, MvPowerSeries.coeff_X]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, MvPowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, map_zero]
    split_ifs with h
    · subst h; simp [Finsupp.single_eq_of_ne hij]
    · simp

private lemma eulerDerivSeries_pow {n : ℕ} (i : Fin n) (f : MvPowerSeries (Fin n) ℚ) (k : ℕ) :
    eulerDerivSeries i (f ^ k) = (k : ℚ) • (f ^ (k - 1) * eulerDerivSeries i f) := by
  induction k with
  | zero => simp [eulerDerivSeries_one]
  | succ k ih =>
    rw [pow_succ, eulerDerivSeries_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [pow_succ, add_mul, smul_mul_assoc, mul_right_comm (f ^ k) (eulerDerivSeries i f) f]

private lemma eulerDerivSeries_toMvPowerSeries_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : PowerSeries ℚ) : eulerDerivSeries i (p.toMvPowerSeries j) = 0 := by
  ext e; simp only [coeff_eulerDerivSeries, map_zero]
  by_cases he : e i = 0
  · simp [he]
  · have hzero : MvPowerSeries.coeff e (p.toMvPowerSeries j) = 0 := by
      rw [PowerSeries.coeff_toMvPowerSeries, ite_eq_right_iff]
      intro hsupp
      have : e i = 0 := by
        rw [hsupp, Finsupp.single_eq_of_ne hij]
      exact absurd this he
    rw [hzero, mul_zero]

private lemma mul_catalanTUnit {n : ℕ} (i : Fin n) :
    (1 - catalanZSeries i) * (catalanTUnit i : MvPowerSeries (Fin n) ℚ) =
      -(1 + catalanZSeries i) ∧
    (1 + catalanZSeries i) * (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) :
      MvPowerSeries (Fin n) ℚ) = -(1 - catalanZSeries i) := by
  have h := mul_catalanTUnitUnivar
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (PowerSeries.toMvPowerSeries (R := ℚ) i) h.1
    simpa [catalanZSeries_eq_toMvPowerSeries, catalanTUnit, map_mul, map_sub, map_add, map_neg,
      map_one] using
      h1
  · have h2 := congrArg (PowerSeries.toMvPowerSeries (R := ℚ) i) h.2
    simpa [catalanZSeries_eq_toMvPowerSeries, catalanTUnit, map_mul, map_sub, map_add, map_neg,
      map_one] using
      h2

private lemma constantCoeff_catalanZSeries {n : ℕ} (i : Fin n) :
    MvPowerSeries.constantCoeff (catalanZSeries i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, catalanZSeries_eq_toMvPowerSeries,
    PowerSeries.coeff_toMvPowerSeries]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma isUnit_one_sub_catalanZSeries {n : ℕ} (i : Fin n) :
    IsUnit (1 - catalanZSeries i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, constantCoeff_catalanZSeries,
    sub_zero]
  exact isUnit_one

private lemma isUnit_one_add_catalanZSeries {n : ℕ} (i : Fin n) :
    IsUnit (1 + catalanZSeries i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_catalanZSeries,
    add_zero]
  exact isUnit_one

private lemma eulerDerivSeries_catalanTUnit_same {n : ℕ} (i : Fin n) :
    eulerDerivSeries i (catalanTUnit i : MvPowerSeries (Fin n) ℚ) =
      (1 / 4 : ℚ) • ((catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 3 -
        (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ)) := by
  set z := catalanZSeries i
  set t : MvPowerSeries (Fin n) ℚ := (catalanTUnit i : MvPowerSeries (Fin n) ℚ)
  set ti : MvPowerSeries (Fin n) ℚ :=
    (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ)
  have hz : z = MvPowerSeries.X i * (1 + z ^ 2) := catalanZSeries_eq i
  have hdz_eq : (1 - z ^ 2) * eulerDerivSeries i z = z * (1 + z ^ 2) := by
    have h1 := congrArg (eulerDerivSeries i) hz
    rw [eulerDerivSeries_mul, eulerDerivSeries_X,
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, map_add, eulerDerivSeries_one,
      zero_add, eulerDerivSeries_pow] at h1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h1
    have h1' : eulerDerivSeries i z =
        z + (2 : ℚ) • (MvPowerSeries.X i * (z * eulerDerivSeries i z)) := by
      calc eulerDerivSeries i z
          = MvPowerSeries.X i * (1 + z ^ 2) +
              MvPowerSeries.X i * ((2 : ℚ) • (z * eulerDerivSeries i z)) := h1
        _ = z + (2 : ℚ) • (MvPowerSeries.X i * (z * eulerDerivSeries i z)) := by
            rw [← hz, mul_smul_comm]
    have h2 : (1 + z ^ 2) * eulerDerivSeries i z =
        (1 + z ^ 2) * z + (2 : ℚ) • (z ^ 2 * eulerDerivSeries i z) := by
      calc (1 + z ^ 2) * eulerDerivSeries i z
          = (1 + z ^ 2) * (z + (2 : ℚ) • (MvPowerSeries.X i * (z * eulerDerivSeries i z))) := by
            rw [← h1']
        _ = (1 + z ^ 2) * z +
              (2 : ℚ) • ((MvPowerSeries.X i * (1 + z ^ 2)) * (z * eulerDerivSeries i z)) := by
            rw [mul_add, mul_smul_comm]; congr 2; ring
        _ = (1 + z ^ 2) * z + (2 : ℚ) • (z ^ 2 * eulerDerivSeries i z) := by
            rw [← hz]; congr 2; ring
    have h3 : (1 - z ^ 2) * eulerDerivSeries i z =
        (1 + z ^ 2) * eulerDerivSeries i z - (2 : ℚ) • (z ^ 2 * eulerDerivSeries i z) := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      push_cast; ring
    rw [h3, h2]; ring
  have hmt1 : (1 - z) * t = -(1 + z) := (mul_catalanTUnit i).1
  have hmt2 : (1 + z) * ti = -(1 - z) := (mul_catalanTUnit i).2
  have hdt_eq : (1 - z) ^ 2 * eulerDerivSeries i t = -(2 : ℚ) • eulerDerivSeries i z := by
    have h1 := congrArg (eulerDerivSeries i) hmt1
    rw [eulerDerivSeries_mul, map_sub, map_neg, map_add, eulerDerivSeries_one, zero_sub,
      zero_add] at h1
    have h2 : (1 - z) * eulerDerivSeries i t = eulerDerivSeries i z * (t - 1) := by
      linear_combination h1
    calc (1 - z) ^ 2 * eulerDerivSeries i t
        = (1 - z) * ((1 - z) * eulerDerivSeries i t) := by ring
      _ = eulerDerivSeries i z * ((1 - z) * t - (1 - z)) := by rw [h2]; ring
      _ = eulerDerivSeries i z * (-(1 + z) - (1 - z)) := by rw [hmt1]
      _ = -(2 : ℚ) • eulerDerivSeries i z := by
          rw [neg_smul, show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul,
            nsmul_eq_mul]
          push_cast; ring
  have h_lhs : (1 - z) ^ 3 * (1 + z) * eulerDerivSeries i t =
      -(2 : ℚ) • (z * (1 + z ^ 2)) := by
    calc (1 - z) ^ 3 * (1 + z) * eulerDerivSeries i t
        = (1 - z ^ 2) * ((1 - z) ^ 2 * eulerDerivSeries i t) := by ring
      _ = (1 - z ^ 2) * (-(2 : ℚ) • eulerDerivSeries i z) := by rw [hdt_eq]
      _ = -(2 : ℚ) • ((1 - z ^ 2) * eulerDerivSeries i z) := by simp
      _ = -(2 : ℚ) • (z * (1 + z ^ 2)) := by rw [hdz_eq]
  have h_rhs : (1 - z) ^ 3 * (1 + z) * ((1 / 4 : ℚ) • (t ^ 3 - ti)) =
      -(2 : ℚ) • (z * (1 + z ^ 2)) := by
    have ht3 : (1 - z) ^ 3 * t ^ 3 = -(1 + z) ^ 3 := by
      calc (1 - z) ^ 3 * t ^ 3 = ((1 - z) * t) ^ 3 := by ring
        _ = (-(1 + z)) ^ 3 := by rw [hmt1]
        _ = -(1 + z) ^ 3 := by ring
    rw [mul_smul_comm, mul_sub]
    have hpart1 : (1 - z) ^ 3 * (1 + z) * t ^ 3 = -(1 + z) ^ 4 := by
      calc (1 - z) ^ 3 * (1 + z) * t ^ 3 = (1 + z) * ((1 - z) ^ 3 * t ^ 3) := by ring
        _ = (1 + z) * (-(1 + z) ^ 3) := by rw [ht3]
        _ = -(1 + z) ^ 4 := by ring
    have hpart2 : (1 - z) ^ 3 * (1 + z) * ti = -(1 - z) ^ 4 := by
      calc (1 - z) ^ 3 * (1 + z) * ti = (1 - z) ^ 3 * ((1 + z) * ti) := by ring
        _ = (1 - z) ^ 3 * (-(1 - z)) := by rw [hmt2]
        _ = -(1 - z) ^ 4 := by ring
    rw [hpart1, hpart2]
    have h4 : (-(1 + z) ^ 4 - -(1 - z) ^ 4) = (-8 : ℚ) • (z * (1 + z ^ 2)) := by
      rw [show (-8 : ℚ) = -((8 : ℕ) : ℚ) by norm_num, neg_smul, Nat.cast_smul_eq_nsmul,
        nsmul_eq_mul]
      push_cast; ring
    rw [h4, smul_smul]; norm_num
  have hu : IsUnit ((1 - z) ^ 3 * (1 + z)) :=
    (isUnit_one_sub_catalanZSeries i).pow 3 |>.mul (isUnit_one_add_catalanZSeries i)
  exact hu.mul_left_cancel (h_lhs.trans h_rhs.symm)

private lemma eulerDerivSeries_unit_inv {n : ℕ} (i : Fin n)
    (u : (MvPowerSeries (Fin n) ℚ)ˣ) :
    eulerDerivSeries i ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) =
      -(((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) ^ 2 *
        eulerDerivSeries i (u : MvPowerSeries (Fin n) ℚ)) := by
  have h1 : (u : MvPowerSeries (Fin n) ℚ) *
      ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) = 1 := u.mul_inv
  have h2 := congrArg (eulerDerivSeries i) h1
  rw [eulerDerivSeries_mul, eulerDerivSeries_one] at h2
  have h3 := congrArg (fun x ↦ ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) * x)
    h2
  simp only [mul_zero, mul_add] at h3
  have h4 : ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) *
      ((u : MvPowerSeries (Fin n) ℚ) *
        eulerDerivSeries i ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ)) =
      eulerDerivSeries i ((u⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) := by
    rw [← mul_assoc, u.inv_mul, one_mul]
  rw [h4] at h3
  linear_combination h3

/-- **Spectral Euler-derivation chain rule**: `u_i ∂/∂u_i` on `evalLaurentInSeries F` equals
`evalLaurentInSeries (laurentEulerDeriv i F)`. -/
theorem evalLaurentInSeries_laurentEulerDeriv {n : ℕ} (i : Fin n) (F : LaurentPoly n) :
    eulerDerivSeries i (evalLaurentInSeries F) = evalLaurentInSeries (laurentEulerDeriv i F) := by
  have hvar : ∀ j : Fin n,
      eulerDerivSeries i (evalLaurentInSeries (laurentVar j)) =
        evalLaurentInSeries (laurentEulerDeriv i (laurentVar j)) := fun j ↦ by
    rw [evalLaurentInSeries_laurentVar, laurentEulerDeriv_apply,
      laurentDeriv_laurentVar]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, map_smul, map_sub, map_pow, evalLaurentInSeries_laurentVar,
        evalLaurentInSeries_laurentInvVar]
      exact eulerDerivSeries_catalanTUnit_same i
    · simp only [hij, ↓reduceIte, mul_zero, smul_zero, map_zero]
      exact eulerDerivSeries_toMvPowerSeries_ne hij _
  have hinv : ∀ j : Fin n,
      eulerDerivSeries i (evalLaurentInSeries (laurentInvVar j)) =
        evalLaurentInSeries (laurentEulerDeriv i (laurentInvVar j)) := fun j ↦ by
    rw [evalLaurentInSeries_laurentInvVar, laurentEulerDeriv_apply,
      laurentDeriv_laurentInvVar]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_neg, map_smul, map_neg, map_mul, map_sub, map_pow,
        evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar]
      rw [eulerDerivSeries_unit_inv i (catalanTUnit i), eulerDerivSeries_catalanTUnit_same i,
        mul_smul_comm, smul_neg]; congr 2; ring
    · simp only [hij, ↓reduceIte, mul_zero, smul_zero, map_zero]
      exact eulerDerivSeries_toMvPowerSeries_ne hij _
  have hmul : ∀ A B : LaurentPoly n,
      eulerDerivSeries i (evalLaurentInSeries A) = evalLaurentInSeries (laurentEulerDeriv i A) →
      eulerDerivSeries i (evalLaurentInSeries B) = evalLaurentInSeries (laurentEulerDeriv i B) →
      eulerDerivSeries i (evalLaurentInSeries (A * B)) =
        evalLaurentInSeries (laurentEulerDeriv i (A * B)) := fun A B hA hB ↦ by
    rw [map_mul, eulerDerivSeries_mul, hA, hB, laurentEulerDeriv_mul, map_add, map_mul, map_mul]
  have hzpow : ∀ (j : Fin n) (k : ℤ),
      eulerDerivSeries i (evalLaurentInSeries (AddMonoidAlgebra.single (Finsupp.single j k) 1)) =
        evalLaurentInSeries
          (laurentEulerDeriv i (AddMonoidAlgebra.single (Finsupp.single j k) 1)) := fun j k ↦ by
    cases k with
    | ofNat m =>
      induction m with
      | zero =>
        simp [← AddMonoidAlgebra.one_def, eulerDerivSeries_one, laurentEulerDeriv_apply]
      | succ m ih =>
        have hstep : AddMonoidAlgebra.single (Finsupp.single j (Int.ofNat (m + 1))) (1 : ℚ) =
            AddMonoidAlgebra.single (Finsupp.single j (Int.ofNat m)) (1 : ℚ) * laurentVar j := by
          rw [laurentVar_eq_single, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
            mul_one]
          rfl
        rw [hstep]; exact hmul _ _ ih (hvar j)
    | negSucc m =>
      induction m with
      | zero => simpa [laurentInvVar_eq_single] using hinv j
      | succ m ih =>
        have hstep : AddMonoidAlgebra.single (Finsupp.single j (Int.negSucc (m + 1))) (1 : ℚ) =
            AddMonoidAlgebra.single (Finsupp.single j (Int.negSucc m)) (1 : ℚ) *
              laurentInvVar j := by
          rw [laurentInvVar_eq_single, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
            mul_one]
          congr 2
        rw [hstep]; exact hmul _ _ ih (hinv j)
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    have hdecomp : AddMonoidAlgebra.single e c =
        c • ∏ j : Fin n, AddMonoidAlgebra.single (Finsupp.single j (e j)) (1 : ℚ) := by
      have hprod : ∀ s : Finset (Fin n),
          ∏ j ∈ s, AddMonoidAlgebra.single (Finsupp.single j (e j)) (1 : ℚ) =
            AddMonoidAlgebra.single (∑ j ∈ s, Finsupp.single j (e j)) 1 := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp [AddMonoidAlgebra.one_def]
        | cons a s ha ih =>
          rw [Finset.prod_cons, ih, AddMonoidAlgebra.single_mul_single, Finset.sum_cons, mul_one]
      have hsum_eq : ∑ j : Fin n, Finsupp.single j (e j) = e := by
        ext k; simp
      rw [hprod Finset.univ, hsum_eq, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hdecomp, map_smul, map_smul, map_smul, map_smul]
    congr 1
    suffices ∀ s : Finset (Fin n),
        eulerDerivSeries i
            (evalLaurentInSeries
              (∏ j ∈ s, AddMonoidAlgebra.single (Finsupp.single j (e j)) (1 : ℚ))) =
          evalLaurentInSeries
            (laurentEulerDeriv i
              (∏ j ∈ s, AddMonoidAlgebra.single (Finsupp.single j (e j)) (1 : ℚ))) from
      this Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty => simp [eulerDerivSeries_one, laurentEulerDeriv_apply]
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact hmul _ _ (hzpow a (e a)) ih

private noncomputable def dropVarExp {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) →₀ ℤ) →+ (Fin n →₀ ℤ) where
  toFun e := Finsupp.comapDomain i.succAbove e i.succAbove_right_injective.injOn
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

@[simp] private lemma dropVarExp_apply {n : ℕ} (i : Fin (n + 1)) (e : Fin (n + 1) →₀ ℤ)
    (j : Fin n) : dropVarExp i e j = e (i.succAbove j) := rfl

/-- Evaluate variable `i : Fin (n + 1)` of `LaurentPoly (n + 1)` at a unit `c : ℚˣ`, keeping the
remaining `n` variables via `i.succAbove`. -/
noncomputable def laurentEvalVar {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ) :
    LaurentPoly (n + 1) →ₐ[ℚ] LaurentPoly n :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℚ (LaurentPoly n))
    { toFun := fun m ↦ AddMonoidAlgebra.single
        (dropVarExp i (Multiplicative.toAdd m)) ((c ^ (Multiplicative.toAdd m i) : ℚˣ) : ℚ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, map_add, Finsupp.add_apply, zpow_add, Units.val_mul,
          AddMonoidAlgebra.single_mul_single] }
    fun _ _ ↦ Algebra.commutes _ _

/-- Action of `laurentEvalVar i c` on a single monomial. -/
@[simp] theorem laurentEvalVar_single {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (e : Fin (n + 1) →₀ ℤ) (a : ℚ) :
    laurentEvalVar i c (AddMonoidAlgebra.single e a) =
      AddMonoidAlgebra.single
        (Finsupp.comapDomain i.succAbove e i.succAbove_right_injective.injOn)
        (a * ((c ^ (e i) : ℚˣ) : ℚ)) := by
  change AddMonoidAlgebra.liftNC (Algebra.ofId ℚ (LaurentPoly n)).toAddMonoidHom _
    (AddMonoidAlgebra.single e a) = _
  simp [Algebra.algebraMap_eq_smul_one, dropVarExp]

/-- `laurentEvalVar i c` maps `laurentVar i` to `algebraMap ℚ _ (c : ℚ)`. -/
@[simp] theorem laurentEvalVar_laurentVar_self {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ) :
    laurentEvalVar i c (laurentVar i) = algebraMap ℚ (LaurentPoly n) (c : ℚ) := by
  rw [laurentVar_eq_single, laurentEvalVar_single, Finsupp.single_eq_same, zpow_one, one_mul,
    Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1; ext j; simp

/-- `laurentEvalVar i c` maps `laurentVar (i.succAbove j)` to `laurentVar j`. -/
@[simp] theorem laurentEvalVar_laurentVar_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (j : Fin n) : laurentEvalVar i c (laurentVar (i.succAbove j)) = laurentVar j := by
  rw [laurentVar_eq_single, laurentVar_eq_single, laurentEvalVar_single,
    Finsupp.single_eq_of_ne (Fin.succAbove_ne i j).symm, zpow_zero, Units.val_one, mul_one]
  congr 1; ext k
  simp only [Finsupp.comapDomain_apply]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, i.succAbove_right_injective.ne hk]

/-- `laurentEvalVar i c` maps `laurentInvVar i` to `algebraMap ℚ _ ((c⁻¹ : ℚˣ) : ℚ)`. -/
@[simp] theorem laurentEvalVar_laurentInvVar_self {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ) :
    laurentEvalVar i c (laurentInvVar i) = algebraMap ℚ (LaurentPoly n) ((c⁻¹ : ℚˣ) : ℚ) := by
  rw [laurentInvVar_eq_single, laurentEvalVar_single, Finsupp.single_eq_same, zpow_neg_one, one_mul,
    Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1; ext j; simp [Fin.succAbove_ne]

/-- `laurentEvalVar i c` maps `laurentInvVar (i.succAbove j)` to `laurentInvVar j`. -/
@[simp] theorem laurentEvalVar_laurentInvVar_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (j : Fin n) : laurentEvalVar i c (laurentInvVar (i.succAbove j)) = laurentInvVar j := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, laurentEvalVar_single,
    Finsupp.single_eq_of_ne (Fin.succAbove_ne i j).symm, zpow_zero, Units.val_one, mul_one]
  congr 1; ext k
  simp only [Finsupp.comapDomain_apply]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, i.succAbove_right_injective.ne hk]

/-- Specializing variable `i` at `1` commutes with `evalLaurentAtOne`. -/
@[simp] theorem evalLaurentAtOne_laurentEvalVar_one {n : ℕ} (i : Fin (n + 1))
    (F : LaurentPoly (n + 1)) :
    evalLaurentAtOne (laurentEvalVar i 1 F) = evalLaurentAtOne F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e a => simp [evalLaurentAtOne_single]

/-- Coordinate-permutation `ℚ`-algebra automorphism `t_i ↦ t_{σ i}` on `LaurentPoly n`. -/
noncomputable def permVarsLaurent {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    LaurentPoly n ≃ₐ[ℚ] LaurentPoly n :=
  AddMonoidAlgebra.domCongr ℚ ℚ (Finsupp.domCongr σ)

/-- Action of `permVarsLaurent σ` on a single monomial. -/
@[simp] theorem permVarsLaurent_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n →₀ ℤ) (c : ℚ) :
    permVarsLaurent σ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.domCongr σ e) c := by
  simp [permVarsLaurent]

/-- `permVarsLaurent σ` sends `laurentVar i` to `laurentVar (σ i)`. -/
@[simp] theorem permVarsLaurent_laurentVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permVarsLaurent σ (laurentVar i) = laurentVar (σ i) := by
  simp [laurentVar_eq_single]

/-- `permVarsLaurent σ` sends `laurentInvVar i` to `laurentInvVar (σ i)`. -/
@[simp] theorem permVarsLaurent_laurentInvVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permVarsLaurent σ (laurentInvVar i) = laurentInvVar (σ i) := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, permVarsLaurent_single,
    Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single]

/-- Lift `LaurentPoly n` into `LaurentPoly (n + 1)` by skipping coordinate `k`, sending
`laurentVar j` to `laurentVar (k.succAbove j)`. -/
noncomputable def insertZeroVar {n : ℕ} (k : Fin (n + 1)) :
    LaurentPoly n →ₐ[ℚ] LaurentPoly (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (Finsupp.mapDomain.addMonoidHom k.succAbove)

/-- Action of `insertZeroVar k` on a single monomial. -/
@[simp] theorem insertZeroVar_single {n : ℕ} (k : Fin (n + 1)) (e : Fin n →₀ ℤ) (c : ℚ) :
    insertZeroVar k (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain k.succAbove e) c := by
  simp [insertZeroVar]

/-- `insertZeroVar k` sends `laurentVar j` to `laurentVar (k.succAbove j)`. -/
@[simp] theorem insertZeroVar_laurentVar {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    insertZeroVar k (laurentVar j) = laurentVar (k.succAbove j) := by
  simp [laurentVar_eq_single]

/-- `insertZeroVar k` sends `laurentInvVar j` to `laurentInvVar (k.succAbove j)`. -/
@[simp] theorem insertZeroVar_laurentInvVar {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    insertZeroVar k (laurentInvVar j) = laurentInvVar (k.succAbove j) := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, insertZeroVar_single,
    Finsupp.mapDomain_single]

/-- Every exponent in the support of `insertZeroVar k A` is the image of an exponent in the
support of `A`. -/
theorem mem_support_insertZeroVar {n : ℕ} (k : Fin (n + 1)) (A : LaurentPoly n)
    {e : Fin (n + 1) →₀ ℤ} (he : e ∈ (insertZeroVar k A).coeff.support) :
    ∃ a ∈ A.coeff.support, e = Finsupp.mapDomain k.succAbove a := by
  rw [laurentPoly_eq_sum_single A, Finsupp.sum, map_sum] at he
  obtain ⟨a, ha, hmem⟩ := mem_support_finset_sum he
  rw [insertZeroVar_single, AddMonoidAlgebra.coeff_single] at hmem
  by_cases hc : A.coeff a = 0
  · exact absurd hc (Finsupp.mem_support_iff.mp ha)
  · rw [Finsupp.support_single _ hc, Finset.mem_singleton] at hmem
    exact ⟨a, ha, hmem⟩

/-- Evaluating variable `k` after `insertZeroVar k` recovers the original Laurent polynomial. -/
@[simp] theorem laurentEvalVar_insertZeroVar {n : ℕ} (k : Fin (n + 1)) (c : ℚˣ)
    (F : LaurentPoly n) : laurentEvalVar k c (insertZeroVar k F) = F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e a =>
    rw [insertZeroVar_single, laurentEvalVar_single]
    have hk : Finsupp.mapDomain k.succAbove e k = 0 :=
      Finsupp.mapDomain_of_notMem_range e k (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj)
    rw [hk, zpow_zero, Units.val_one, mul_one]
    congr 1; ext j
    simp [Finsupp.comapDomain_apply,
      Finsupp.mapDomain_apply_of_injective k.succAbove_right_injective]

/-- Index map sending `0 ↦ p` and `j.succ ↦ p.succAbove j.succ`. -/
def substZeroMap {m : ℕ} (p : Fin (m + 2)) : Fin (m + 1) → Fin (m + 2) :=
  Fin.cases p (fun j ↦ p.succAbove j.succ)

/-- `substZeroMap p 0 = p`. -/
@[simp] theorem substZeroMap_zero {m : ℕ} (p : Fin (m + 2)) : substZeroMap p 0 = p := by
  rw [substZeroMap]; rfl

/-- `substZeroMap p j.succ = p.succAbove j.succ`. -/
@[simp] theorem substZeroMap_succ {m : ℕ} (p : Fin (m + 2)) (j : Fin m) :
    substZeroMap p j.succ = p.succAbove j.succ := by
  rw [substZeroMap]; rfl

/-- `substZeroMap p` is injective. -/
theorem substZeroMap_injective {m : ℕ} (p : Fin (m + 2)) :
    Function.Injective (substZeroMap p) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b =>
      rw [substZeroMap_zero, substZeroMap_succ] at hab
      exact absurd hab.symm (Fin.succAbove_ne p b.succ)
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      rw [substZeroMap_succ, substZeroMap_zero] at hab
      exact absurd hab (Fin.succAbove_ne p a.succ)
    | succ b =>
      rw [substZeroMap_succ, substZeroMap_succ] at hab
      exact congrArg Fin.succ (Fin.succ_injective _ (p.succAbove_right_injective hab))

/-- Substitute `t_0 ↦ t_p` while lifting the remaining variables `t_{j+1} ↦ t_{p.succAbove (j+1)}`
identically to `insertZeroVar p`. -/
noncomputable def substZeroTo {m : ℕ} (p : Fin (m + 2)) :
    LaurentPoly (m + 1) →ₐ[ℚ] LaurentPoly (m + 2) :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (Finsupp.mapDomain.addMonoidHom (substZeroMap p))

/-- Action of `substZeroTo p` on a single monomial. -/
@[simp] theorem substZeroTo_single {m : ℕ} (p : Fin (m + 2)) (e : Fin (m + 1) →₀ ℤ) (c : ℚ) :
    substZeroTo p (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain (substZeroMap p) e) c := by
  simp [substZeroTo]

/-- `substZeroTo p` sends `laurentVar 0` to `laurentVar p`. -/
@[simp] theorem substZeroTo_laurentVar_zero {m : ℕ} (p : Fin (m + 2)) :
    substZeroTo p (laurentVar 0) = laurentVar p := by
  simp [laurentVar_eq_single]

/-- `substZeroTo p` sends `laurentVar j.succ` to `laurentVar (p.succAbove j.succ)`. -/
@[simp] theorem substZeroTo_laurentVar_succ {m : ℕ} (p : Fin (m + 2)) (j : Fin m) :
    substZeroTo p (laurentVar j.succ) = laurentVar (p.succAbove j.succ) := by
  simp [laurentVar_eq_single]

/-- `substZeroTo p` sends `laurentInvVar 0` to `laurentInvVar p`. -/
@[simp] theorem substZeroTo_laurentInvVar_zero {m : ℕ} (p : Fin (m + 2)) :
    substZeroTo p (laurentInvVar 0) = laurentInvVar p := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, substZeroTo_single,
    Finsupp.mapDomain_single,
    substZeroMap_zero]

/-- `substZeroTo p` sends `laurentInvVar j.succ` to `laurentInvVar (p.succAbove j.succ)`. -/
@[simp] theorem substZeroTo_laurentInvVar_succ {m : ℕ} (p : Fin (m + 2)) (j : Fin m) :
    substZeroTo p (laurentInvVar j.succ) = laurentInvVar (p.succAbove j.succ) := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, substZeroTo_single,
    Finsupp.mapDomain_single,
    substZeroMap_succ]

/-- Diagonal index map collapsing `0` and `1` to `0` and sending `j.succ.succ ↦ j.succ`. -/
def diagMap {n : ℕ} : Fin (n + 2) → Fin (n + 1) :=
  Fin.cases 0 id

/-- `diagMap 0 = 0`. -/
@[simp] theorem diagMap_zero {n : ℕ} : diagMap (0 : Fin (n + 2)) = 0 := by
  rw [diagMap]; rfl

/-- `diagMap j.succ = j`. -/
@[simp] theorem diagMap_succ {n : ℕ} (j : Fin (n + 1)) : diagMap j.succ = j := by
  rw [diagMap]; rfl

/-- The `0`-th coordinate of `Finsupp.mapDomain diagMap e` is `e 0 + e 1`. -/
theorem diagMap_mapDomain_zero {n : ℕ} (e : Fin (n + 2) →₀ ℤ) :
    Finsupp.mapDomain diagMap e 0 = e 0 + e 1 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have h1 : ∑ a ∈ e.support, (Finsupp.single (diagMap a) (e a)) 0 =
      ∑ a : Fin (n + 2), if diagMap a = 0 then e a else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ e.support)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Finsupp.single_apply]
    · intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha]
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ x : Fin n,
      (if diagMap x.succ.succ = (0 : Fin (n + 1)) then e x.succ.succ else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp
  rw [hrest, add_zero]
  have hd1 : diagMap (1 : Fin (n + 2)) = 0 := diagMap_succ 0
  simp [hd1]

/-- The `j.succ`-th coordinate of `Finsupp.mapDomain diagMap e` is `e j.succ.succ`. -/
theorem diagMap_mapDomain_succ {n : ℕ} (e : Fin (n + 2) →₀ ℤ) (j : Fin n) :
    Finsupp.mapDomain diagMap e j.succ = e j.succ.succ := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have h1 : ∑ a ∈ e.support, (Finsupp.single (diagMap a) (e a)) j.succ =
      ∑ a : Fin (n + 2), if diagMap a = j.succ then e a else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ e.support)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Finsupp.single_apply]
    · intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha]
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [diagMap_zero, diagMap_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hxj; simp [Fin.succ_injective _ |>.ne hxj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Diagonal specialization identifying variables `0` and `1` with `laurentVar 0` and shifting
`j.succ.succ ↦ j.succ`. -/
noncomputable def diagFirstTwo {n : ℕ} : LaurentPoly (n + 2) →ₐ[ℚ] LaurentPoly (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (Finsupp.mapDomain.addMonoidHom diagMap)

/-- Action of `diagFirstTwo` on a single monomial. -/
@[simp] theorem diagFirstTwo_single {n : ℕ} (e : Fin (n + 2) →₀ ℤ) (c : ℚ) :
    diagFirstTwo (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain diagMap e) c := by
  simp [diagFirstTwo]

/-- `diagFirstTwo` maps `laurentVar 0` to `laurentVar 0`. -/
@[simp] theorem diagFirstTwo_laurentVar_zero {n : ℕ} :
    diagFirstTwo (laurentVar (0 : Fin (n + 2))) = laurentVar (0 : Fin (n + 1)) := by
  simp [laurentVar_eq_single]

/-- `diagFirstTwo` maps `laurentVar 1` to `laurentVar 0`. -/
@[simp] theorem diagFirstTwo_laurentVar_one {n : ℕ} :
    diagFirstTwo (laurentVar (1 : Fin (n + 2))) = laurentVar (0 : Fin (n + 1)) := by
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [laurentVar_eq_single, laurentVar_eq_single, diagFirstTwo_single, Finsupp.mapDomain_single, h1,
    diagMap_succ]

/-- `diagFirstTwo` maps `laurentVar j.succ.succ` to `laurentVar j.succ`. -/
@[simp] theorem diagFirstTwo_laurentVar_succ_succ {n : ℕ} (j : Fin n) :
    diagFirstTwo (laurentVar j.succ.succ) = laurentVar j.succ := by
  simp [laurentVar_eq_single]

/-- Every exponent in the support of `diagFirstTwo A` is the image under `diagMap` of an exponent
in the support of `A`. -/
theorem mem_support_diagFirstTwo {n : ℕ} (A : LaurentPoly (n + 2))
    {e : Fin (n + 1) →₀ ℤ} (he : e ∈ (diagFirstTwo A).coeff.support) :
    ∃ a ∈ A.coeff.support, e = Finsupp.mapDomain diagMap a := by
  rw [laurentPoly_eq_sum_single A, Finsupp.sum, map_sum] at he
  obtain ⟨a, ha, hmem⟩ := mem_support_finset_sum he
  rw [diagFirstTwo_single, AddMonoidAlgebra.coeff_single] at hmem
  by_cases hc : A.coeff a = 0
  · exact absurd hc (Finsupp.mem_support_iff.mp ha)
  · rw [Finsupp.support_single _ hc, Finset.mem_singleton] at hmem
    exact ⟨a, ha, hmem⟩

/-- Subset-embedding index map sending `0 ↦ 0` and `j.succ ↦ (I.orderEmbOfFin rfl j).succ`. -/
def subsetEmbedMap {n : ℕ} (I : Finset (Fin n)) : Fin (I.card + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun j ↦ (I.orderEmbOfFin rfl j).succ)

/-- `subsetEmbedMap I 0 = 0`. -/
@[simp] theorem subsetEmbedMap_zero {n : ℕ} (I : Finset (Fin n)) :
    subsetEmbedMap I 0 = 0 := by
  rw [subsetEmbedMap]; rfl

/-- `subsetEmbedMap I j.succ = (I.orderEmbOfFin rfl j).succ`. -/
@[simp] theorem subsetEmbedMap_succ {n : ℕ} (I : Finset (Fin n)) (j : Fin I.card) :
    subsetEmbedMap I j.succ = (I.orderEmbOfFin rfl j).succ := by
  rw [subsetEmbedMap]; rfl

/-- `subsetEmbedMap I` is injective. -/
theorem subsetEmbedMap_injective {n : ℕ} (I : Finset (Fin n)) :
    Function.Injective (subsetEmbedMap I) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b =>
      rw [subsetEmbedMap_zero, subsetEmbedMap_succ] at hab
      exact absurd hab.symm (Fin.succ_ne_zero _)
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      rw [subsetEmbedMap_succ, subsetEmbedMap_zero] at hab
      exact absurd hab (Fin.succ_ne_zero _)
    | succ b =>
      rw [subsetEmbedMap_succ, subsetEmbedMap_succ] at hab
      exact congrArg Fin.succ ((I.orderEmbOfFin rfl).injective (Fin.succ_injective _ hab))

/-- Embed `LaurentPoly (I.card + 1)` into `LaurentPoly (n + 1)` via `0 ↦ 0` and
`j.succ ↦ (I.orderEmbOfFin rfl j).succ`. -/
noncomputable def subsetEmbed {n : ℕ} (I : Finset (Fin n)) :
    LaurentPoly (I.card + 1) →ₐ[ℚ] LaurentPoly (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (Finsupp.mapDomain.addMonoidHom (subsetEmbedMap I))

/-- Action of `subsetEmbed I` on a single monomial. -/
@[simp] theorem subsetEmbed_single {n : ℕ} (I : Finset (Fin n)) (e : Fin (I.card + 1) →₀ ℤ)
    (c : ℚ) :
    subsetEmbed I (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain (subsetEmbedMap I) e) c := by
  simp [subsetEmbed]

/-- `subsetEmbed I` sends `laurentVar 0` to `laurentVar 0`. -/
@[simp] theorem subsetEmbed_laurentVar_zero {n : ℕ} (I : Finset (Fin n)) :
    subsetEmbed I (laurentVar 0) = laurentVar 0 := by
  simp [laurentVar_eq_single]

/-- `subsetEmbed I` sends `laurentVar j.succ` to `laurentVar (I.orderEmbOfFin rfl j).succ`. -/
@[simp] theorem subsetEmbed_laurentVar_succ {n : ℕ} (I : Finset (Fin n)) (j : Fin I.card) :
    subsetEmbed I (laurentVar j.succ) = laurentVar (I.orderEmbOfFin rfl j).succ := by
  simp [laurentVar_eq_single]

/-- Every exponent in the support of `subsetEmbed I A` is the image under `subsetEmbedMap I` of
an exponent in the support of `A`. -/
theorem mem_support_subsetEmbed {n : ℕ} (I : Finset (Fin n)) (A : LaurentPoly (I.card + 1))
    {e : Fin (n + 1) →₀ ℤ} (he : e ∈ (subsetEmbed I A).coeff.support) :
    ∃ a ∈ A.coeff.support, e = Finsupp.mapDomain (subsetEmbedMap I) a := by
  rw [laurentPoly_eq_sum_single A, Finsupp.sum, map_sum] at he
  obtain ⟨a, ha, hmem⟩ := mem_support_finset_sum he
  rw [subsetEmbed_single, AddMonoidAlgebra.coeff_single] at hmem
  by_cases hc : A.coeff a = 0
  · exact absurd hc (Finsupp.mem_support_iff.mp ha)
  · rw [Finsupp.support_single _ hc, Finset.mem_singleton] at hmem
    exact ⟨a, ha, hmem⟩

/-! ### 2. Parity Predicates and Integration from `t_0 = -1` -/

/-- Predicate that every monomial in `F` has exponent `0` or odd in variable `i`. -/
def IsOddOrConstInVar {n : ℕ} (i : Fin n) (F : LaurentPoly n) : Prop :=
  ∀ e ∈ F.coeff.support, e i = 0 ∨ Odd (e i)

/-- Unfolding equivalence for `IsOddOrConstInVar`. -/
theorem isOddOrConstInVar_iff {n : ℕ} (i : Fin n) (F : LaurentPoly n) :
    IsOddOrConstInVar i F ↔ ∀ e ∈ F.coeff.support, e i = 0 ∨ Odd (e i) := by
  rw [IsOddOrConstInVar]

/-- Predicate that every monomial in `F` has even exponent in variable `i`. -/
def IsEvenInVar {n : ℕ} (i : Fin n) (F : LaurentPoly n) : Prop :=
  ∀ e ∈ F.coeff.support, Even (e i)

/-- Unfolding equivalence for `IsEvenInVar`. -/
theorem isEvenInVar_iff {n : ℕ} (i : Fin n) (F : LaurentPoly n) :
    IsEvenInVar i F ↔ ∀ e ∈ F.coeff.support, Even (e i) := by
  rw [IsEvenInVar]

/-- Zero is odd-or-constant in every variable. -/
theorem isOddOrConstInVar_zero {n : ℕ} (i : Fin n) :
    IsOddOrConstInVar i (0 : LaurentPoly n) := fun _ he ↦ by simp at he

/-- Addition preserves `IsOddOrConstInVar i`. -/
theorem isOddOrConstInVar_add {n : ℕ} {i : Fin n} {F G : LaurentPoly n}
    (hF : IsOddOrConstInVar i F) (hG : IsOddOrConstInVar i G) :
    IsOddOrConstInVar i (F + G) :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

/-- Scalar multiplication preserves `IsOddOrConstInVar i`. -/
theorem isOddOrConstInVar_smul {n : ℕ} {i : Fin n} (c : ℚ) {F : LaurentPoly n}
    (hF : IsOddOrConstInVar i F) : IsOddOrConstInVar i (c • F) :=
  fun e he ↦ hF e (Finsupp.support_smul he)

/-- Finite sums preserve `IsOddOrConstInVar i`. -/
theorem isOddOrConstInVar_sum {n : ℕ} {ι : Type*} {i : Fin n} (s : Finset ι)
    (f : ι → LaurentPoly n) (hf : ∀ a ∈ s, IsOddOrConstInVar i (f a)) :
    IsOddOrConstInVar i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOddOrConstInVar_zero i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isOddOrConstInVar_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Zero is even in every variable. -/
theorem isEvenInVar_zero {n : ℕ} (i : Fin n) : IsEvenInVar i (0 : LaurentPoly n) :=
  fun _ he ↦ by simp at he

/-- Addition preserves `IsEvenInVar i`. -/
theorem isEvenInVar_add {n : ℕ} {i : Fin n} {F G : LaurentPoly n}
    (hF : IsEvenInVar i F) (hG : IsEvenInVar i G) : IsEvenInVar i (F + G) :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

/-- Scalar multiplication preserves `IsEvenInVar i`. -/
theorem isEvenInVar_smul {n : ℕ} {i : Fin n} (c : ℚ) {F : LaurentPoly n}
    (hF : IsEvenInVar i F) : IsEvenInVar i (c • F) :=
  fun e he ↦ hF e (Finsupp.support_smul he)

/-- Negation preserves `IsEvenInVar i`. -/
theorem isEvenInVar_neg {n : ℕ} {i : Fin n} {F : LaurentPoly n} (hF : IsEvenInVar i F) :
    IsEvenInVar i (-F) := by
  simpa using isEvenInVar_smul (-1 : ℚ) hF

/-- Subtraction preserves `IsEvenInVar i`. -/
theorem isEvenInVar_sub {n : ℕ} {i : Fin n} {F G : LaurentPoly n}
    (hF : IsEvenInVar i F) (hG : IsEvenInVar i G) : IsEvenInVar i (F - G) := by
  rw [sub_eq_add_neg]; exact isEvenInVar_add hF (isEvenInVar_neg hG)

/-- Finite sums preserve `IsEvenInVar i`. -/
theorem isEvenInVar_sum {n : ℕ} {ι : Type*} {i : Fin n} (s : Finset ι)
    (f : ι → LaurentPoly n) (hf : ∀ a ∈ s, IsEvenInVar i (f a)) :
    IsEvenInVar i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEvenInVar_zero i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isEvenInVar_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

open Pointwise in
/-- Multiplication preserves `IsEvenInVar i`. -/
theorem isEvenInVar_mul {n : ℕ} {i : Fin n} {F G : LaurentPoly n}
    (hF : IsEvenInVar i F) (hG : IsEvenInVar i G) : IsEvenInVar i (F * G) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset F G he)
  exact (hF a ha).add (hG b hb)

/-- Differentiating an odd-or-constant Laurent polynomial in variable `i` yields an even
Laurent polynomial in variable `i`. -/
theorem isEvenInVar_laurentDeriv {n : ℕ} {i : Fin n} {F : LaurentPoly n}
    (hF : IsOddOrConstInVar i F) : IsEvenInVar i (laurentDeriv i F) := by
  intro a ha
  have hne : (laurentDeriv i F).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [coeff_laurentDeriv] at hne
  have h1 : (a i + 1 : ℤ) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have h2 : F.coeff (a + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rcases hF (a + Finsupp.single i 1) (Finsupp.mem_support_iff.mpr h2) with hzero | hodd
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hzero
    exact absurd hzero h1
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hodd
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- Differentiating in variable `i ≠ j` preserves `IsOddOrConstInVar j`. -/
theorem isOddOrConstInVar_laurentDeriv_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : LaurentPoly n} (hF : IsOddOrConstInVar j F) :
    IsOddOrConstInVar j (laurentDeriv i F) := by
  intro a ha
  have hne : (laurentDeriv i F).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [coeff_laurentDeriv] at hne
  have h2 : F.coeff (a + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have h := hF (a + Finsupp.single i 1) (Finsupp.mem_support_iff.mpr h2)
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij.symm] using h

/-- Differentiating in variable `i ≠ j` preserves `IsEvenInVar j`. -/
theorem isEvenInVar_laurentDeriv_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F : LaurentPoly n} (hF : IsEvenInVar j F) : IsEvenInVar j (laurentDeriv i F) := by
  intro a ha
  have hne : (laurentDeriv i F).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [coeff_laurentDeriv] at hne
  have h2 : F.coeff (a + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have h := hF (a + Finsupp.single i 1) (Finsupp.mem_support_iff.mpr h2)
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij.symm] using h

private lemma even_add_one_ne_zero {z : ℤ} (hz : Even z) : ((z : ℚ) + 1) ≠ 0 := by
  rcases hz with ⟨k, rfl⟩
  have h : (k + k : ℤ) + 1 ≠ 0 := by omega
  exact_mod_cast h

/-- Definite formal integration $\int_{-1}^{t_0} G(s, t_1, \dots, t_n)\,ds$ on `LaurentPoly (n + 1)`
supported on monomials even in variable `0`. -/
noncomputable def laurentIntFromNegOne {n : ℕ} :
    LaurentPoly (n + 1) →ₗ[ℚ] LaurentPoly (n + 1) where
  toFun G := G.coeff.sum fun e c ↦
    if Even (e 0) then
      (c / ((e 0 : ℚ) + 1)) •
        (AddMonoidAlgebra.single (e + Finsupp.single 0 1) 1 +
          AddMonoidAlgebra.single (e.erase 0) 1)
    else 0
  map_add' F G := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index'
      (fun e ↦ by split_ifs <;> simp)
      (fun e c₁ c₂ ↦ by
        split_ifs
        · rw [add_div, add_smul]
        · simp)
  map_smul' r F := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun e ↦ by split_ifs <;> simp)]
    simp only [Finsupp.sum, Finset.smul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [mul_div_assoc, mul_smul]
    · simp

/-- Action of `laurentIntFromNegOne` on a single monomial. -/
@[simp] theorem laurentIntFromNegOne_single {n : ℕ} (e : Fin (n + 1) →₀ ℤ) (c : ℚ) :
    laurentIntFromNegOne (AddMonoidAlgebra.single e c) =
      if Even (e 0) then
        (c / ((e 0 : ℚ) + 1)) •
          (AddMonoidAlgebra.single (e + Finsupp.single 0 1) 1 +
            AddMonoidAlgebra.single (e.erase 0) 1)
      else 0 := by
  change (AddMonoidAlgebra.single e c).coeff.sum
    (fun (e : Fin (n + 1) →₀ ℤ) (c : ℚ) ↦
      if Even (e 0) then
        (c / ((e 0 : ℚ) + 1)) •
          (AddMonoidAlgebra.single (e + Finsupp.single 0 1) 1 +
            AddMonoidAlgebra.single (e.erase 0) 1)
      else 0) = _
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

/-- Fundamental theorem of calculus for `laurentIntFromNegOne` on polynomials even in `t_0`. -/
theorem laurentDeriv_laurentIntFromNegOne {n : ℕ} {G : LaurentPoly (n + 1)}
    (hG : IsEvenInVar 0 G) : laurentDeriv 0 (laurentIntFromNegOne G) = G := by
  have hfun := laurentPoly_eq_sum_single G
  conv_lhs => rw [hfun]
  conv_rhs => rw [hfun]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heven : Even (e 0) := hG e he
  rw [laurentIntFromNegOne_single, ite_eq_left_iff.mpr fun h ↦ absurd heven h, map_smul, map_add,
    laurentDeriv_single, laurentDeriv_single]
  have herase : (e.erase 0) 0 = 0 := Finsupp.erase_same
  have hsub : e + Finsupp.single 0 1 - Finsupp.single 0 1 = e := by abel
  have hnz : ((e 0 : ℚ) + 1) ≠ 0 := even_add_one_ne_zero heven
  simp only [herase, Int.cast_zero, AddMonoidAlgebra.single_zero, add_zero, hsub,
    Finsupp.add_apply, Finsupp.single_eq_same, Int.cast_add, Int.cast_one, mul_one,
    AddMonoidAlgebra.smul_single, smul_eq_mul]
  congr 1; field_simp [hnz]

/-- `laurentIntFromNegOne G` vanishes upon evaluating `t_0 = -1`. -/
@[simp] theorem laurentEvalVar_negOne_laurentIntFromNegOne {n : ℕ} (G : LaurentPoly (n + 1)) :
    laurentEvalVar 0 (-1) (laurentIntFromNegOne G) = 0 := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add G₁ G₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | single e c =>
    rw [laurentIntFromNegOne_single]
    split_ifs with heven
    · rw [map_smul, map_add, laurentEvalVar_single, laurentEvalVar_single]
      have hdrop : Finsupp.comapDomain (0 : Fin (n + 1)).succAbove (e + Finsupp.single 0 1)
            (0 : Fin (n + 1)).succAbove_right_injective.injOn =
          Finsupp.comapDomain (0 : Fin (n + 1)).succAbove (e.erase 0)
            (0 : Fin (n + 1)).succAbove_right_injective.injOn := by
        ext j
        simp [Finsupp.comapDomain_apply, Finsupp.add_apply]
      rw [hdrop, Finsupp.erase_same, zpow_zero, Units.val_one, mul_one, one_mul,
        Finsupp.add_apply, Finsupp.single_eq_same]
      rcases heven with ⟨k, hk⟩
      have hpow : (((-1 : ℚˣ) ^ (e 0 + 1) : ℚˣ) : ℚ) = -1 := by
        rw [hk, show k + k + 1 = 2 * k + 1 by omega, zpow_add, zpow_mul, zpow_one]
        have hsq : ((-1 : ℚˣ) ^ (2 : ℤ) : ℚˣ) = 1 := by decide
        rw [hsq, one_zpow, one_mul]; rfl
      rw [hpow, ← AddMonoidAlgebra.single_add]; simp
    · simp

/-- `laurentIntFromNegOne G` is always odd-or-constant in variable `0`. -/
theorem isOddOrConstInVar_laurentIntFromNegOne {n : ℕ} (G : LaurentPoly (n + 1)) :
    IsOddOrConstInVar 0 (laurentIntFromNegOne G) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simpa using isOddOrConstInVar_zero 0
  | add G₁ G₂ h₁ h₂ => rw [map_add]; exact isOddOrConstInVar_add h₁ h₂
  | single e c =>
    rw [laurentIntFromNegOne_single]
    split_ifs with heven
    · refine isOddOrConstInVar_smul _ (isOddOrConstInVar_add ?_ ?_)
      · intro a ha
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at ha
        subst ha; right
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        rcases heven with ⟨k, hk⟩; exact ⟨k, by omega⟩
      · intro a ha
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at ha
        subst ha; left; exact Finsupp.erase_same
    · exact isOddOrConstInVar_zero 0

/-- `laurentIntFromNegOne` preserves `IsOddOrConstInVar j.succ` in the remaining variables. -/
theorem isOddOrConstInVar_succ_laurentIntFromNegOne {n : ℕ} (j : Fin n)
    {G : LaurentPoly (n + 1)} (hG : IsOddOrConstInVar j.succ G) :
    IsOddOrConstInVar j.succ (laurentIntFromNegOne G) := by
  rw [laurentPoly_eq_sum_single G, Finsupp.sum, map_sum]
  refine isOddOrConstInVar_sum _ _ fun e he ↦ ?_
  rw [laurentIntFromNegOne_single]
  split_ifs with heven
  · refine isOddOrConstInVar_smul _ (isOddOrConstInVar_add ?_ ?_)
    · intro a ha
      rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at ha
      subst ha
      simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] using hG e he
    · intro a ha
      rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
        Finset.mem_singleton] at ha
      subst ha
      simpa [Finsupp.erase_ne (Fin.succ_ne_zero j)] using hG e he
  · exact isOddOrConstInVar_zero _

/-- Uniqueness of odd-or-constant antiderivatives vanishing at `t_0 = -1`. -/
theorem eq_laurentIntFromNegOne {n : ℕ} {F G : LaurentPoly (n + 1)}
    (hodd : IsOddOrConstInVar 0 F) (hderiv : laurentDeriv 0 F = G)
    (heval : laurentEvalVar 0 (-1) F = 0) : F = laurentIntFromNegOne G := by
  have hGeven : IsEvenInVar 0 G := hderiv ▸ isEvenInVar_laurentDeriv hodd
  set H := F - laurentIntFromNegOne G
  have hHd : laurentDeriv 0 H = 0 := by
    simp [H, map_sub, hderiv, laurentDeriv_laurentIntFromNegOne hGeven]
  have hHe : laurentEvalVar 0 (-1) H = 0 := by
    simp [H, map_sub, heval]
  have hHconst : ∀ e ∈ H.coeff.support, e 0 = 0 := by
    intro e he
    by_contra hne
    have hcoeff := congrArg (fun P : LaurentPoly (n + 1) ↦ P.coeff (e - Finsupp.single 0 1)) hHd
    rw [coeff_laurentDeriv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hadd : e - Finsupp.single 0 1 + Finsupp.single 0 1 = e := by abel
    have hval : ((e - Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℤ) 0 + 1 : ℤ) =
        e 0 := by simp
    rw [hadd, hval] at hcoeff
    have hq : (e 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne
    exact Finsupp.mem_support_iff.mp he (mul_left_cancel₀ hq (by simpa using hcoeff))
  have hHlift : H = insertZeroVar 0 (laurentEvalVar 0 (-1) H) := by
    have hfun := laurentPoly_eq_sum_single H
    conv_lhs => rw [hfun]
    conv_rhs => rw [hfun]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he0 : e 0 = 0 := hHconst e he
    rw [laurentEvalVar_single, he0, zpow_zero, Units.val_one, mul_one, insertZeroVar_single]
    congr 1; ext k
    cases k using Fin.cases with
    | zero =>
      rw [he0, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩; exact Fin.succAbove_ne 0 j hj
    | succ j =>
      have hj : j.succ = (0 : Fin (n + 1)).succAbove j := by simp [Fin.succAbove]
      rw [hj, Finsupp.mapDomain_apply_of_injective (0 : Fin (n + 1)).succAbove_right_injective,
        Finsupp.comapDomain_apply]
  have hH0 : H = 0 := by rw [hHlift, hHe, map_zero]
  exact sub_eq_zero.mp hH0

end PaperLib.CellGraph
