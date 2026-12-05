module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.NumberTheory.ContinuedFractions.QContinuedFraction.Basic
public import PaperLib.NumberTheory.ContinuedFractions.QContinuedFraction.QRational
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Inverse

/-!
# Stabilization of $q$-Continued Fractions, Canonical $q$-Reals, and Metallic Quadratics

Develops the $q$-deformed Stern--Brocot matrices $R_q, L_q \in M_2(\mathbb{Z}[X])$, establishes
Morier-Genoud--Ovsienko coefficient stabilization of $q$-rational power series along rational
approximations to irrational numbers $x \ge 1$, defines the canonical $q$-real formal power series
`PaperLib.QAnalogue.qRealSeries x : ℤ⟦X⟧` and its complex radius of convergence
`PaperLib.QAnalogue.qRealRadius x : ℝ≥0∞`,
states the Leclere--Morier-Genoud--Ovsienko--Veselov radius
conjecture `PaperLib.QAnalogue.lmovRadiusConjecture`,
and proves the exact quadratic algebraic equation
satisfied by periodic metallic $q$-continued fractions.

## Main declarations

- `PaperLib.GenContFract.qMatR`, `PaperLib.GenContFract.qMatL`, `PaperLib.GenContFract.det_qMatR`,
  `PaperLib.GenContFract.det_qMatL`,
  `PaperLib.GenContFract.qMatR_pow`, `PaperLib.GenContFract.qMatL_pow`,
  `PaperLib.GenContFract.qWordMat`,
  `PaperLib.GenContFract.det_qWordMat`, `PaperLib.GenContFract.qWordMat_append_of_even`,
  `PaperLib.GenContFract.qWordMat_zero_zero_eq_mul_qNegCFNum`,
  `PaperLib.GenContFract.qWordMat_one_zero_eq_mul_qNegCFDen`,
  `PaperLib.GenContFract.qWordMat_coeff_zero`:
  $q$-deformed Stern--Brocot elementary and word matrices over `ℤ[X]`, determinants, continuant
  identities, and specialization at $X = 0$.
- `PaperLib.QAnalogue.qRatSeries_add_one`, `PaperLib.QAnalogue.constantCoeff_qRatSeries`,
  `PaperLib.QAnalogue.qWordMat_mul_qRatSeries`: shift identity, constant-term unity,
  and Möbius word action
  on canonical $q$-rational power series.
- `PaperLib.QAnalogue.qRealSeries`, `PaperLib.QAnalogue.qRealSeries_def`,
  `PaperLib.QAnalogue.qRealSeries_of_lt_one`,
  `PaperLib.QAnalogue.qRealSeries_rat`, `PaperLib.QAnalogue.qRealSeries_one`,
  `PaperLib.QAnalogue.coeff_qRealSeries_eventually_eq`,
  `PaperLib.QAnalogue.qRatSeries_stabilizes_of_irrational`,
  `PaperLib.QAnalogue.constantCoeff_qRealSeries`: Morier-Genoud--Ovsienko stabilization and
  canonical
  $q$-real formal power series under standard Lean axioms.
- `PaperLib.QAnalogue.qRealRadius`, `PaperLib.QAnalogue.qRealRadius_def`,
  `PaperLib.QAnalogue.qRealRadius_rat`,
  `PaperLib.QAnalogue.qRealRadius_one`, `PaperLib.QAnalogue.lmovRadiusConjecture`,
  `PaperLib.QAnalogue.lmovRadiusConjecture_def`,
  `PaperLib.QAnalogue.lmovRadiusConjecture_iff`: $q$-real radius of
  convergence and the canonical lower-bound conjecture $(3 - \sqrt{5}) / 2 \le R(x)$.
- `PaperLib.QAnalogue.qRealSeries_metallic_quad_eq`: exact quadratic functional equation in `ℤ⟦X⟧`
  for
  metallic numbers $\alpha_n = (n + \sqrt{n^2 + 4}) / 2$.
-/

public section

open QAnalogue GenContFract

namespace PaperLib.GenContFract

/-! ### 1. $q$-Deformed Stern--Brocot matrices and word matrices over `ℤ[X]` -/

section SternBrocotMatrices

open scoped Polynomial

/-- Right $q$-Stern--Brocot matrix $R_q = \begin{pmatrix} X & 1 \\ 0 & 1 \end{pmatrix}$ over
`ℤ[X]`. -/
@[expose] noncomputable def qMatR : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Polynomial.X | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

/-- Defining equation for `PaperLib.GenContFract.qMatR`. -/
lemma qMatR_def :
    qMatR =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Polynomial.X | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by rfl

@[simp, grind =] lemma qMatR_zero_zero : qMatR 0 0 = Polynomial.X := by rfl

@[simp, grind =] lemma qMatR_zero_one : qMatR 0 1 = 1 := by rfl

@[simp, grind =] lemma qMatR_one_zero : qMatR 1 0 = 0 := by rfl

@[simp, grind =] lemma qMatR_one_one : qMatR 1 1 = 1 := by rfl

/-- Left $q$-Stern--Brocot matrix $L_q = \begin{pmatrix} X & 0 \\ X & 1 \end{pmatrix}$ over
`ℤ[X]`. -/
@[expose] noncomputable def qMatL : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Polynomial.X | 0, 1 => 0 | 1, 0 => Polynomial.X | 1, 1 => 1

/-- Defining equation for `PaperLib.GenContFract.qMatL`. -/
lemma qMatL_def :
    qMatL =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Polynomial.X | 0, 1 => 0 | 1, 0 => Polynomial.X | 1, 1 => 1 := by rfl

@[simp, grind =] lemma qMatL_zero_zero : qMatL 0 0 = Polynomial.X := by rfl

@[simp, grind =] lemma qMatL_zero_one : qMatL 0 1 = 0 := by rfl

@[simp, grind =] lemma qMatL_one_zero : qMatL 1 0 = Polynomial.X := by rfl

@[simp, grind =] lemma qMatL_one_one : qMatL 1 1 = 1 := by rfl

/-- Determinant $\det(R_q) = X$. -/
@[simp, grind =] theorem det_qMatR : qMatR.det = Polynomial.X := by
  rw [Matrix.det_fin_two]; simp

/-- Determinant $\det(L_q) = X$. -/
@[simp, grind =] theorem det_qMatL : qMatL.det = Polynomial.X := by
  rw [Matrix.det_fin_two]; simp

/-- Closed form for powers $R_q^a = \begin{pmatrix} X^a & [a]_X \\ 0 & 1 \end{pmatrix}$. -/
theorem qMatR_pow (a : ℕ) :
    qMatR ^ a =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Polynomial.X ^ a | 0, 1 => polyQInt ℤ a
        | 1, 0 => 0 | 1, 1 => 1 := by
  induction a with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ a ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ, polyQInt_succ, add_comm]

/-- Closed form for powers $L_q^b = \begin{pmatrix} X^b & 0 \\ X [b]_X & 1 \end{pmatrix}$. -/
theorem qMatL_pow (b : ℕ) :
    qMatL ^ b =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Polynomial.X ^ b | 0, 1 => 0
        | 1, 0 => Polynomial.X * polyQInt ℤ b | 1, 1 => 1 := by
  induction b with
  | zero => refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | succ b ih =>
    rw [pow_succ, ih]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, polyQInt_def, qInt_succ']
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Alternating $q$-Stern--Brocot word matrix $R_q^{a_1} L_q^{b_1} \cdots$ associated to a word of
exponents. -/
@[expose] noncomputable def qWordMat : List ℕ → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | [a] => qMatR ^ a
  | a :: b :: rest => qMatR ^ a * qMatL ^ b * qWordMat rest

/-- Defining equation for `PaperLib.GenContFract.qWordMat`. -/
lemma qWordMat_def (l : List ℕ) :
    qWordMat l =
      match l with
      | [] => 1
      | [a] => qMatR ^ a
      | a :: b :: rest => qMatR ^ a * qMatL ^ b * qWordMat rest := by
  rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

@[simp, grind =] lemma qWordMat_nil : qWordMat [] = 1 := by rfl

@[simp, grind =] lemma qWordMat_singleton (a : ℕ) : qWordMat [a] = qMatR ^ a := by rfl

@[simp, grind =] lemma qWordMat_cons_cons (a b : ℕ) (rest : List ℕ) :
    qWordMat (a :: b :: rest) = qMatR ^ a * qMatL ^ b * qWordMat rest := by rfl

/-- Determinant $\det(\mathrm{qWordMat}(a)) = X^{\sum a}$. -/
@[simp, grind =] theorem det_qWordMat :
    ∀ a : List ℕ, (qWordMat a).det = Polynomial.X ^ a.sum
  | [] => by simp
  | [a] => by simp [Matrix.det_pow]
  | a :: b :: rest => by
    rw [qWordMat_cons_cons, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, Matrix.det_pow,
      det_qMatR, det_qMatL, det_qWordMat rest]
    simp [pow_add, mul_assoc]

/-- Multiplicativity of `PaperLib.GenContFract.qWordMat` under left concatenation by an even-length
prefix.
-/
theorem qWordMat_append_of_even :
    ∀ {u : List ℕ}, Even u.length → ∀ v : List ℕ, qWordMat (u ++ v) = qWordMat u * qWordMat v
  | [], _, _ => by simp
  | [_], hu, _ => by simp at hu
  | a :: b :: rest, hu, v => by
    have hrest : Even rest.length := by simpa [Nat.even_add] using hu
    rw [List.cons_append, List.cons_append, qWordMat_cons_cons, qWordMat_cons_cons,
      qWordMat_append_of_even hrest v]
    simp only [mul_assoc]

private lemma one_add_mul_qInt_sub_poly (k : ℕ) :
    (1 + (Polynomial.X : ℤ[X])) * polyQInt ℤ (k + 1) -
      Polynomial.X * polyQInt ℤ k = polyQInt ℤ (k + 2) := by
  simp only [polyQInt_def, qInt_succ (q := (Polynomial.X : ℤ[X])) (k + 1),
    qInt_succ (q := (Polynomial.X : ℤ[X])) k]
  ring

private lemma qNegCFPair_replicate_two_aux :
    ∀ k : ℕ, 1 ≤ k →
      qNegCFNum (List.replicate k 2) = polyQInt ℤ (k + 1) ∧
        qNegCFDen (List.replicate k 2) = polyQInt ℤ k
  | 0, hk => by omega
  | 1, _ => by simp [polyQInt_succ]
  | k + 2, _ => by
    have ih := qNegCFPair_replicate_two_aux (k + 1) (by omega)
    rw [List.replicate_succ, show List.replicate (k + 1) 2 = 2 :: List.replicate k 2 by rfl]
    refine ⟨?_, ?_⟩
    · rw [qNegCFNum_cons_cons, ← List.replicate_succ, ih.1, ih.2,
        show (2 : ℕ) - 1 = 1 from rfl, pow_one, polyQInt_succ ℤ 1, polyQInt_one]
      simpa [Nat.add_assoc] using one_add_mul_qInt_sub_poly (k + 1)
    · rw [qNegCFDen_cons_cons, ← List.replicate_succ, ih.1]

private lemma qNegCFPair_incHead_aux :
    ∀ {c : List ℕ}, c ≠ [] → (∀ x ∈ c, 2 ≤ x) →
      qNegCFNum (incHead c) = qNegCFDen c + Polynomial.X * qNegCFNum c ∧
        qNegCFDen (incHead c) = qNegCFDen c
  | [], hne, _ => absurd rfl hne
  | [c₀], _, _ => by simp [polyQInt_def, qInt_succ']
  | c₀ :: b :: rest, _, hge => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by have := hge c₀ List.mem_cons_self; omega :
      1 ≤ c₀ - 1)
    have hc1 : c₀ = m + 2 := by omega
    subst hc1
    simp only [incHead_cons, qNegCFNum_cons_cons, qNegCFDen_cons_cons,
      show m + 2 + 1 - 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 from rfl,
      polyQInt_def, qInt_succ' (Polynomial.X : ℤ[X]) (m + 2), pow_succ']
    exact ⟨by ring, trivial⟩

private lemma qNegCFPair_replicate_append_incHead_aux {c : List ℕ} (hc : c ≠ [])
    (hge : ∀ x ∈ c, 2 ≤ x) :
    ∀ i : ℕ,
      qNegCFNum (List.replicate i 2 ++ incHead c) =
        qNegCFDen c + Polynomial.X * polyQInt ℤ (i + 1) * qNegCFNum c ∧
      qNegCFDen (List.replicate i 2 ++ incHead c) =
        qNegCFDen c + Polynomial.X * polyQInt ℤ i * qNegCFNum c
  | 0 => by simpa [polyQInt_one, polyQInt_zero] using
      qNegCFPair_incHead_aux hc hge
  | i + 1 => by
    have ih := qNegCFPair_replicate_append_incHead_aux hc hge i
    have hne : List.replicate i 2 ++ incHead c ≠ [] := by
      rcases List.exists_cons_of_ne_nil hc with ⟨_, _, hz⟩; simp [hz]
    rw [List.replicate_succ, List.cons_append, qNegCFNum_cons_of_ne_nil _ hne,
      qNegCFDen_cons_of_ne_nil _ hne, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    have hpoly : polyQInt ℤ 2 = 1 + Polynomial.X := by
      simp [polyQInt_def, qInt_succ']
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hpoly]
    linear_combination (Polynomial.X * qNegCFNum c) * one_add_mul_qInt_sub_poly i

private lemma qWordMat_first_col_toNegEven :
    ∀ {a : List ℕ}, Even a.length → a ≠ [] → (∀ x ∈ a, 1 ≤ x) →
      qWordMat a 0 0 = Polynomial.X * qNegCFNum (toNegEven a) ∧
        qWordMat a 1 0 = Polynomial.X * qNegCFDen (toNegEven a)
  | [], _, hne, _ => absurd rfl hne
  | [_], hev, _, _ => by simp at hev
  | [_, _, _], hev, _, _ => by
    obtain ⟨m, hm⟩ := hev; simp only [List.length_cons, List.length_nil] at hm; omega
  | [a₀, b₀], _, _, hpos => by
    have hb₀ : 1 ≤ b₀ := hpos b₀ (by simp)
    rw [qWordMat_cons_cons, qWordMat_nil, mul_one, qMatR_pow, qMatL_pow]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, zero_mul, zero_add, one_mul,
      toNegEven_pair]
    rcases eq_or_lt_of_le hb₀ with rfl | hb2
    · simp only [Nat.sub_self, List.replicate_zero, qNegCFNum_singleton, qNegCFDen_singleton,
        polyQInt_succ ℤ a₀, polyQInt_one, pow_one, mul_one]
      exact ⟨by ring, trivial⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b₀ - 1)
      have hb_eq : b₀ = k + 2 := by omega
      subst hb_eq
      have hrep := qNegCFPair_replicate_two_aux (k + 1) (by omega)
      have hne : List.replicate (k + 1) 2 ≠ [] := by simp [List.replicate_succ]
      rw [show k + 2 - 1 = k + 1 from rfl, qNegCFNum_cons_of_ne_nil _ hne,
        qNegCFDen_cons_of_ne_nil _ hne, hrep.1, hrep.2]
      simp only [show a₀ + 1 - 1 = a₀ from rfl, polyQInt_succ ℤ a₀,
        polyQInt_succ ℤ (k + 1), pow_succ]
      exact ⟨by ring, trivial⟩
  | a₀ :: b₀ :: c₀ :: d₀ :: rest, hev, _, hpos => by
    set r := c₀ :: d₀ :: rest
    have hr_ev : Even r.length := by simpa [Nat.even_add] using hev
    have hr_pos : ∀ x ∈ r, 1 ≤ x :=
      fun x hx ↦ hpos x (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem b₀ hx))
    have hb₀ : 1 ≤ b₀ := hpos b₀ (by simp)
    obtain ⟨ih0, ih1⟩ := qWordMat_first_col_toNegEven hr_ev (by simp) hr_pos
    set c' := toNegEven r
    have hc'_ne : c' ≠ [] := toNegEven_ne_nil (by simp) hr_ev
    have hc'_ge : ∀ x ∈ c', 2 ≤ x := two_le_of_mem_toNegEven hr_ev hr_pos
    have hrep := qNegCFPair_replicate_append_incHead_aux hc'_ne hc'_ge (b₀ - 1)
    rw [Nat.sub_add_cancel hb₀] at hrep
    have hne_tail : List.replicate (b₀ - 1) 2 ++ incHead c' ≠ [] := by
      rcases List.exists_cons_of_ne_nil hc'_ne with ⟨_, _, hz⟩; simp [hz]
    have hto : toNegEven (a₀ :: b₀ :: r) = (a₀ + 1) :: List.replicate (b₀ - 1) 2 ++ incHead c' :=
      toNegEven_cons_cons_of_ne_nil a₀ b₀ (by simp)
    rw [qWordMat_cons_cons, qMatR_pow, qMatL_pow, hto, List.cons_append,
      qNegCFNum_cons_of_ne_nil _ hne_tail, qNegCFDen_cons_of_ne_nil _ hne_tail, hrep.1, hrep.2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, mul_zero, zero_mul, zero_add,
      one_mul, mul_one, ih0, ih1, show a₀ + 1 - 1 = a₀ from rfl, polyQInt_succ ℤ a₀]
    have hsub : polyQInt ℤ b₀ - polyQInt ℤ (b₀ - 1) =
        Polynomial.X ^ (b₀ - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb₀; simp [polyQInt_succ]
    have hpow : (Polynomial.X : ℤ[X]) ^ (b₀ - 1) * Polynomial.X = Polynomial.X ^ b₀ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb₀; simp [pow_succ]
    refine ⟨?_, by ring⟩
    calc
      (Polynomial.X ^ a₀ * Polynomial.X ^ b₀ +
          polyQInt ℤ a₀ * (Polynomial.X * polyQInt ℤ b₀)) *
            (Polynomial.X * qNegCFNum c') +
          polyQInt ℤ a₀ * (Polynomial.X * qNegCFDen c')
          = Polynomial.X * ((polyQInt ℤ a₀ + Polynomial.X ^ a₀) *
              (qNegCFDen c' + Polynomial.X * polyQInt ℤ b₀ * qNegCFNum c') -
              Polynomial.X ^ a₀ * (qNegCFDen c' + Polynomial.X *
                (polyQInt ℤ b₀ - Polynomial.X ^ (b₀ - 1)) * qNegCFNum c')) +
            Polynomial.X ^ a₀ * (Polynomial.X ^ b₀ - Polynomial.X ^ (b₀ - 1) * Polynomial.X) *
              Polynomial.X * qNegCFNum c' := by ring
      _ = Polynomial.X * ((polyQInt ℤ a₀ + Polynomial.X ^ a₀) *
            (qNegCFDen c' + Polynomial.X * polyQInt ℤ b₀ * qNegCFNum c') -
            Polynomial.X ^ a₀ * (qNegCFDen c' +
              Polynomial.X * polyQInt ℤ (b₀ - 1) * qNegCFNum c')) := by
        rw [hpow, sub_self, mul_zero, zero_mul, zero_mul, add_zero, ← hsub, sub_sub_cancel]

/-- Top-left entry identity $\mathrm{qWordMat}(a)_{0, 0} = X \cdot N_{\Phi(a)}(X)$ for nonempty
even-length positive words `a`. -/
theorem qWordMat_zero_zero_eq_mul_qNegCFNum {a : List ℕ} (hev : Even a.length) (hne : a ≠ [])
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    qWordMat a 0 0 = Polynomial.X * qNegCFNum (regToNeg a) := by
  rw [regToNeg_def, normalizeEven_eq_self_of_even hev]
  exact (qWordMat_first_col_toNegEven hev hne hpos).1

/-- Bottom-left entry identity $\mathrm{qWordMat}(a)_{1, 0} = X \cdot D_{\Phi(a)}(X)$ for nonempty
even-length positive words `a`. -/
theorem qWordMat_one_zero_eq_mul_qNegCFDen {a : List ℕ} (hev : Even a.length) (hne : a ≠ [])
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    qWordMat a 1 0 = Polynomial.X * qNegCFDen (regToNeg a) := by
  rw [regToNeg_def, normalizeEven_eq_self_of_even hev]
  exact (qWordMat_first_col_toNegEven hev hne hpos).2

private lemma coeff_zero_polyQInt_of_one_le {c : ℕ} (hc : 1 ≤ c) :
    (polyQInt ℤ c).coeff 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [polyQInt_succ, Polynomial.coeff_add, ihm (by omega), Polynomial.coeff_X_pow]
    simp

private lemma qWordMat_bottom_coeff_zero :
    ∀ a : List ℕ, (qWordMat a 1 0).coeff 0 = 0 ∧ (qWordMat a 1 1).coeff 0 = 1
  | [] => by simp
  | [a] => by rw [qWordMat_singleton, qMatR_pow]; simp
  | a :: b :: rest => by
    obtain ⟨ih0, ih1⟩ := qWordMat_bottom_coeff_zero rest
    rw [qWordMat_cons_cons, qMatR_pow, qMatL_pow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.mul_coeff_zero, ih0, ih1]

/-- Specialization of `PaperLib.GenContFract.qWordMat a` at $X = 0$ for nonempty even-length
positive words:
$\mathrm{qWordMat}(a)(0) = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem qWordMat_coeff_zero {a : List ℕ} (hev : Even a.length) (hne : a ≠ [])
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (qWordMat a 0 0).coeff 0 = 0 ∧ (qWordMat a 0 1).coeff 0 = 1 ∧
      (qWordMat a 1 0).coeff 0 = 0 ∧ (qWordMat a 1 1).coeff 0 = 1 := by
  rcases a with _ | ⟨a₀, _ | ⟨b₀, rest⟩⟩
  · exact absurd rfl hne
  · simp at hev
  · obtain ⟨hb0, hb1⟩ := qWordMat_bottom_coeff_zero rest
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hpos a₀ List.mem_cons_self)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hpos b₀ (by simp))
    have hc_a : (polyQInt ℤ (m + 1)).coeff 0 = 1 :=
      coeff_zero_polyQInt_of_one_le (by omega)
    rw [qWordMat_cons_cons, qMatR_pow, qMatL_pow]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.mul_coeff_zero, hb0, hb1, hc_a]

end SternBrocotMatrices

end PaperLib.GenContFract

namespace PaperLib.QAnalogue

/-! ### 2. Stern--Brocot action on $q$-rationals and Morier-Genoud--Ovsienko stabilization -/

section Stabilization

open scoped Polynomial PowerSeries ENNReal NNReal

/-- Right-shift identity $[r + 1]_q = 1 + X [r]_q$ in `ℤ⟦X⟧` for all $r \ge 1$. -/
theorem qRatSeries_add_one {r : ℚ} (hr : 1 ≤ r) :
    qRatSeries (r + 1) = 1 + PowerSeries.X * qRatSeries r := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · have h2 : (1 : ℚ) < 1 + 1 := by norm_num
    have hlist : GenContFract.regCFList (1 + 1 : ℚ) = [1, 1] :=
      (GenContFract.regCFList_eq_iff h2).mpr ⟨by decide, by simp, by decide, by norm_num⟩
    rw [qRatSeries_one, mul_one, qRatSeries_def]
    split_ifs with h1
    · norm_num at h1
    · dsimp only
      have hneg : GenContFract.regToNeg [1, 1] = [2] := rfl
      rw [hlist, hneg, GenContFract.qNegCFDen_singleton, Polynomial.coe_one, Ring.inverse_one,
        mul_one, GenContFract.qNegCFNum_singleton, polyQInt_succ ℤ 1, polyQInt_one, pow_one,
        Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  · set a := GenContFract.regCFList r
    have ha_ev : Even a.length := GenContFract.regCFList_even hr1
    have ha_ne : a ≠ [] := GenContFract.regCFList_ne_nil hr1.le
    have ha_pos : ∀ x ∈ a, 1 ≤ x := GenContFract.one_le_of_mem_regCFList hr1.le
    have ha_val : GenContFract.regCFVal a = r := GenContFract.regCFVal_regCFList hr1.le
    rcases a with _ | ⟨a₀, _ | ⟨b₀, rest⟩⟩
    · exact absurd rfl ha_ne
    · simp at ha_ev
    · set a' := (a₀ + 1) :: b₀ :: rest
      have ha'_pos : ∀ x ∈ a', 1 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | htail
        · omega
        · exact ha_pos x (List.mem_cons_of_mem a₀ htail)
      have ha'_val : GenContFract.regCFVal a' = r + 1 := by
        simp only [a', GenContFract.regCFVal_cons_cons, Nat.cast_add, Nat.cast_one]
        rw [← ha_val, GenContFract.regCFVal_cons_cons]; ring
      have ha'_ev : Even a'.length := ha_ev
      have hinc : GenContFract.regToNeg a' =
          GenContFract.incHead (GenContFract.regToNeg (a₀ :: b₀ :: rest)) := by
        rw [GenContFract.regToNeg_def, GenContFract.regToNeg_def,
          GenContFract.normalizeEven_eq_self_of_even ha'_ev,
          GenContFract.normalizeEven_eq_self_of_even ha_ev]
        cases rest <;> rfl
      set c := GenContFract.regToNeg (a₀ :: b₀ :: rest)
      have hc_ne : c ≠ [] := GenContFract.regToNeg_ne_nil ha_ne ha_pos
      have hc_ge : ∀ x ∈ c, 2 ≤ x := GenContFract.two_le_of_mem_regToNeg ha_ne (by simp) ha_pos
      have hpair : GenContFract.qNegCFNum (GenContFract.incHead c) =
            GenContFract.qNegCFDen c + Polynomial.X * GenContFract.qNegCFNum c ∧
          GenContFract.qNegCFDen (GenContFract.incHead c) = GenContFract.qNegCFDen c := by
        rcases c with _ | ⟨c₀, _ | ⟨b₁, tl⟩⟩
        · exact absurd rfl hc_ne
        · simp [polyQInt_def, qInt_succ']
        · obtain ⟨m, _⟩ := Nat.exists_eq_add_of_le'
            (by have := hc_ge c₀ List.mem_cons_self; omega : 1 ≤ c₀ - 1)
          have hc1 : c₀ = m + 2 := by omega
          subst hc1
          simp only [GenContFract.incHead_cons, GenContFract.qNegCFNum_cons_cons,
            GenContFract.qNegCFDen_cons_cons, show m + 2 + 1 - 1 = m + 2 from rfl,
            show m + 2 - 1 = m + 1 from rfl, polyQInt_def,
            qInt_succ' (Polynomial.X : ℤ[X]) (m + 2), pow_succ']
          exact ⟨by ring, trivial⟩
      have hunit : IsUnit (GenContFract.qNegCFDen c : ℤ⟦X⟧) :=
        isUnit_coe_qNegCFDen (Or.inr ⟨hc_ne, hc_ge⟩)
      rw [qRatSeries_eq_div_of_regCF (by simp [a']) ha'_pos ha'_val, hinc, hpair.1, hpair.2,
        Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, add_mul,
        Ring.mul_inverse_cancel _ hunit, mul_assoc,
        ← qRatSeries_eq_div_of_regCF ha_ne ha_pos ha_val]

/-- Constant coefficient `(qRatSeries r).constantCoeff = 1` for all $r \ge 1$. -/
theorem constantCoeff_qRatSeries {r : ℚ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff (qRatSeries r) = 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp
  · have hmul := congrArg (PowerSeries.constantCoeff (R := ℤ)) (qRatSeries_mul_qNegCFDen hr1)
    have hne : GenContFract.regCFList r ≠ [] := GenContFract.regCFList_ne_nil hr1.le
    have hpos : ∀ x ∈ GenContFract.regCFList r, 1 ≤ x :=
      GenContFract.one_le_of_mem_regCFList hr1.le
    have hne1 : GenContFract.regCFList r ≠ [1] := fun h ↦ by
      have hv := GenContFract.regCFVal_regCFList hr1.le; rw [h] at hv; simp at hv; linarith
    have hc : GenContFract.regToNeg (GenContFract.regCFList r) ≠ [] ∧
        ∀ x ∈ GenContFract.regToNeg (GenContFract.regCFList r), 2 ≤ x :=
      ⟨GenContFract.regToNeg_ne_nil hne hpos, GenContFract.two_le_of_mem_regToNeg hne hne1 hpos⟩
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      GenContFract.qNegCFDen_coeff_zero (Or.inr hc),
      GenContFract.qNegCFNum_coeff_zero (Or.inr hc), mul_one] at hmul
    exact hmul

private noncomputable def qPosRatSeries (r : ℚ) : ℤ⟦X⟧ :=
  if 1 ≤ r then qRatSeries r
  else PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (qRatSeries (r + 1))

private lemma qPosRatSeries_of_one_le {r : ℚ} (hr : 1 ≤ r) :
    qPosRatSeries r = qRatSeries r := by simp [qPosRatSeries, hr]

private lemma qPosRatSeries_add_one {y : ℚ} (hy : 0 < y) :
    qPosRatSeries (y + 1) = 1 + PowerSeries.X * qPosRatSeries y := by
  have hy1 : 1 ≤ y + 1 := by linarith
  rw [qPosRatSeries_of_one_le hy1]
  by_cases h1 : 1 ≤ y
  · rw [qPosRatSeries_of_one_le h1, qRatSeries_add_one h1]
  · rw [qPosRatSeries, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qRatSeries hy1]
    | succ n => simp [PowerSeries.coeff_succ_X_mul]

private lemma aeval_ratFunc_X_injective :
    Function.Injective (Polynomial.aeval (RatFunc.X : RatFunc ℚ) : ℤ[X] →ₐ[ℤ] RatFunc ℚ) := by
  intro p q hpq
  have hval : ∀ r : ℤ[X], Polynomial.aeval (RatFunc.X : RatFunc ℚ) r =
      algebraMap ℚ[X] (RatFunc ℚ) (r.map (Int.castRingHom ℚ)) := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add u v hu hv => simp [hu, hv]
    | monomial n a => simp [← RatFunc.algebraMap_X]
  rw [hval, hval] at hpq
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) hpq)

private lemma aeval_ratFunc_X_ne_zero_of_coeff_zero {p : ℤ[X]} (hp : p.coeff 0 = 1) :
    Polynomial.aeval (RatFunc.X : RatFunc ℚ) p ≠ 0 := fun h0 ↦ by
  have h1 : p = 0 := aeval_ratFunc_X_injective (by simpa using h0)
  rw [h1, Polynomial.coeff_zero] at hp
  exact zero_ne_one hp

private lemma qPosRatSeries_div_add_one {y : ℚ} (hy : 0 < y) :
    qPosRatSeries (y / (y + 1)) * (1 + PowerSeries.X * qPosRatSeries y) =
      PowerSeries.X * qPosRatSeries y := by
  set r := y / (y + 1)
  have hr_pos : 0 < r := div_pos hy (by linarith)
  have hr1_eq : 1 + PowerSeries.X * qPosRatSeries r = qRatSeries (r + 1) := by
    rw [← qPosRatSeries_add_one hr_pos, qPosRatSeries_of_one_le (by linarith)]
  have hy1_eq : 1 + PowerSeries.X * qPosRatSeries y = qRatSeries (y + 1) := by
    rw [← qPosRatSeries_add_one hy, qPosRatSeries_of_one_le (by linarith)]
  suffices hmain : qRatSeries (r + 1) * qRatSeries (y + 1) =
      qRatSeries (y + 1) + PowerSeries.X * (qRatSeries (y + 1) - 1) by
    rw [← hr1_eq, ← hy1_eq] at hmain
    have hsub : PowerSeries.X * (qPosRatSeries r * (1 + PowerSeries.X * qPosRatSeries y)) =
        PowerSeries.X * (PowerSeries.X * qPosRatSeries y) := by linear_combination hmain
    ext n
    simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hsub
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  by_cases hy_ge : 1 ≤ y
  · set a := GenContFract.regCFList y
    have ha_ne : a ≠ [] := GenContFract.regCFList_ne_nil hy_ge
    have ha_pos : ∀ x ∈ a, 1 ≤ x := GenContFract.one_le_of_mem_regCFList hy_ge
    have ha_val : GenContFract.regCFVal a = y := GenContFract.regCFVal_regCFList hy_ge
    set b := 1 :: 1 :: a
    have hb_ne : b ≠ [] := by simp [b]
    have hb_pos : ∀ x ∈ b, 1 ≤ x := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · exact ha_pos x h2
    have hb_val : GenContFract.regCFVal b = r + 1 := by
      have h1a : GenContFract.regCFVal (1 :: a) = 1 + y⁻¹ := by
        rcases List.exists_cons_of_ne_nil ha_ne with ⟨x, xs, hx⟩
        rw [hx, GenContFract.regCFVal_cons_cons, ← hx, ha_val]; simp
      rw [show b = 1 :: (1 :: a) from rfl, GenContFract.regCFVal_cons_cons, h1a, Nat.cast_one]
      dsimp [r]; field_simp [hy.ne', (by linarith : y + 1 ≠ 0)]; ring
    set cy := GenContFract.regToNeg a
    set cb := GenContFract.regToNeg b
    have hcy_cond : cy = [1] ∨ (cy ≠ [] ∧ ∀ x ∈ cy, 2 ≤ x) := by
      by_cases h1 : a = [1]
      · left; simp [cy, h1]
      · right; exact ⟨GenContFract.regToNeg_ne_nil ha_ne ha_pos,
          GenContFract.two_le_of_mem_regToNeg ha_ne h1 ha_pos⟩
    have hcb_spec : cb ≠ [] ∧ ∀ x ∈ cb, 2 ≤ x :=
      ⟨GenContFract.regToNeg_ne_nil hb_ne hb_pos,
        GenContFract.two_le_of_mem_regToNeg hb_ne (by simp [b]) hb_pos⟩
    set V : RatFunc ℚ := GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) a
    have h1a_aux : GenContFract.qRegCFValAux (RatFunc.X : RatFunc ℚ)⁻¹ (RatFunc.X : RatFunc ℚ)
        (1 :: a) = 1 + (RatFunc.X : RatFunc ℚ)⁻¹ / V := by
      rcases List.exists_cons_of_ne_nil ha_ne with ⟨x, xs, hx⟩
      simp [hx, GenContFract.qRegCFVal_def, V]
    have hFb_eq : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b =
        1 + (RatFunc.X : RatFunc ℚ) / (1 + (RatFunc.X : RatFunc ℚ)⁻¹ / V) := by
      simp [b, GenContFract.qRegCFVal_def, h1a_aux]
    set Ny := GenContFract.qNegCFNum cy; set Dy := GenContFract.qNegCFDen cy
    set Nb := GenContFract.qNegCFNum cb; set Db := GenContFract.qNegCFDen cb
    have hV_div : V =
        Polynomial.aeval (RatFunc.X : RatFunc ℚ) Ny /
          Polynomial.aeval (RatFunc.X : RatFunc ℚ) Dy := by
      dsimp only [V]
      rw [GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal ha_ne ha_pos,
        GenContFract.qNegCFVal_ratFunc_X hcy_cond]
    have hFb_div : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b =
        Polynomial.aeval (RatFunc.X : RatFunc ℚ) Nb /
          Polynomial.aeval (RatFunc.X : RatFunc ℚ) Db := by
      rw [GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal hb_ne hb_pos,
        GenContFract.qNegCFVal_ratFunc_X (Or.inr hcb_spec)]
    have hNy_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) Ny ≠ 0 :=
      aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFNum_coeff_zero hcy_cond)
    have hDy_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) Dy ≠ 0 :=
      aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFDen_coeff_zero hcy_cond)
    have hDb_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) Db ≠ 0 :=
      aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFDen_coeff_zero (Or.inr hcb_spec))
    have hDyXNy_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) (Dy + Polynomial.X * Ny) ≠ 0 :=
      aeval_ratFunc_X_ne_zero_of_coeff_zero <| by
        rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
          add_zero, GenContFract.qNegCFDen_coeff_zero hcy_cond]
    have hV_ne : V ≠ 0 := by rw [hV_div]; exact div_ne_zero hNy_ne hDy_ne
    have hXV1_ne : (RatFunc.X : RatFunc ℚ) * V + 1 ≠ 0 := fun h0 ↦ hDyXNy_ne <| by
      rw [hV_div] at h0
      have hm := congrArg (· * Polynomial.aeval (RatFunc.X : RatFunc ℚ) Dy) h0
      rw [zero_mul, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hDy_ne] at hm
      simpa only [map_add, map_mul, Polynomial.aeval_X, add_comm] using hm
    have hrat_id : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b *
          (1 + (RatFunc.X : RatFunc ℚ) * V) =
        (1 + (RatFunc.X : RatFunc ℚ) * V) + (RatFunc.X : RatFunc ℚ) ^ 2 * V := by
      rw [hFb_eq, show 1 + (RatFunc.X : RatFunc ℚ)⁻¹ / V =
          ((RatFunc.X : RatFunc ℚ) * V + 1) / ((RatFunc.X : RatFunc ℚ) * V) by
        field_simp [hX_ne, hV_ne]]
      field_simp [hX_ne, hV_ne, hXV1_ne]; ring
    rw [hFb_div, hV_div] at hrat_id
    have hpoly_eq : Nb * (Dy + Polynomial.X * Ny) =
        Db * (Dy + Polynomial.X * Ny + Polynomial.X ^ 2 * Ny) :=
      aeval_ratFunc_X_injective <| by
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X]
        have hc := congrArg
          (· * (Polynomial.aeval (RatFunc.X : RatFunc ℚ) Db *
            Polynomial.aeval (RatFunc.X : RatFunc ℚ) Dy)) hrat_id
        field_simp [hDb_ne, hDy_ne] at hc; linear_combination hc
    have hps_eq := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) hpoly_eq
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
      at hps_eq
    have huy : IsUnit (Dy : ℤ⟦X⟧) := isUnit_coe_qNegCFDen hcy_cond
    have hub : IsUnit (Db : ℤ⟦X⟧) := isUnit_coe_qNegCFDen (Or.inr hcb_spec)
    have hSy : qRatSeries y = (Ny : ℤ⟦X⟧) * Ring.inverse (Dy : ℤ⟦X⟧) :=
      qRatSeries_eq_div_of_regCF ha_ne ha_pos ha_val
    have hSy1 : qRatSeries (y + 1) =
        ((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧)) * Ring.inverse (Dy : ℤ⟦X⟧) := by
      rw [qRatSeries_add_one hy_ge, hSy, add_mul, Ring.mul_inverse_cancel _ huy, mul_assoc]
    have hSb : qRatSeries (r + 1) = (Nb : ℤ⟦X⟧) * Ring.inverse (Db : ℤ⟦X⟧) :=
      qRatSeries_eq_div_of_regCF hb_ne hb_pos hb_val
    rw [hSb, hSy1]
    calc
      ((Nb : ℤ⟦X⟧) * Ring.inverse (Db : ℤ⟦X⟧)) *
          (((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧)) * Ring.inverse (Dy : ℤ⟦X⟧))
          = ((Nb : ℤ⟦X⟧) * ((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧))) *
              (Ring.inverse (Db : ℤ⟦X⟧) * Ring.inverse (Dy : ℤ⟦X⟧)) := by ring
      _ = ((Db : ℤ⟦X⟧) * Ring.inverse (Db : ℤ⟦X⟧)) *
            (((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧) + PowerSeries.X ^ 2 * (Ny : ℤ⟦X⟧)) *
              Ring.inverse (Dy : ℤ⟦X⟧)) := by rw [hps_eq]; ring
      _ = ((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧)) * Ring.inverse (Dy : ℤ⟦X⟧) +
            PowerSeries.X * (((Dy : ℤ⟦X⟧) + PowerSeries.X * (Ny : ℤ⟦X⟧)) *
              Ring.inverse (Dy : ℤ⟦X⟧) - (Dy : ℤ⟦X⟧) * Ring.inverse (Dy : ℤ⟦X⟧)) := by
        rw [Ring.mul_inverse_cancel _ hub, one_mul]; ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ huy]
  · have hy_lt1 : y < 1 := lt_of_not_ge hy_ge
    set u := y⁻¹
    have hu_gt : 1 < u := (one_lt_inv₀ hy).mpr hy_lt1
    set a := GenContFract.regCFList u
    have ha_ev : Even a.length := GenContFract.regCFList_even hu_gt
    have ha_ne : a ≠ [] := GenContFract.regCFList_ne_nil hu_gt.le
    have ha_pos : ∀ x ∈ a, 1 ≤ x := GenContFract.one_le_of_mem_regCFList hu_gt.le
    have ha_val : GenContFract.regCFVal a = u := GenContFract.regCFVal_regCFList hu_gt.le
    rcases a with _ | ⟨a₀, _ | ⟨b₀, rest⟩⟩
    · exact absurd rfl ha_ne
    · simp at ha_ev
    · set b₁ := 1 :: a₀ :: b₀ :: rest
      set b₂ := 1 :: (a₀ + 1) :: b₀ :: rest
      have hb₁_ne : b₁ ≠ [] := by simp [b₁]
      have hb₂_ne : b₂ ≠ [] := by simp [b₂]
      have hb₁_pos : ∀ x ∈ b₁, 1 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hm
        · omega
        · exact ha_pos x hm
      have hb₂_pos : ∀ x ∈ b₂, 1 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hm
        · omega
        · rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact ha_pos x (List.mem_cons_of_mem a₀ hm')
      have hb₁_val : GenContFract.regCFVal b₁ = y + 1 := by
        rw [show b₁ = 1 :: (a₀ :: b₀ :: rest) from rfl, GenContFract.regCFVal_cons_cons,
          ha_val, Nat.cast_one]
        dsimp [u]; rw [inv_inv, add_comm]
      have hb₂_val : GenContFract.regCFVal b₂ = r + 1 := by
        have hinc_u : GenContFract.regCFVal ((a₀ + 1) :: b₀ :: rest) = u + 1 := by
          rw [GenContFract.regCFVal_cons_cons, Nat.cast_add, Nat.cast_one]
          rw [GenContFract.regCFVal_cons_cons] at ha_val; linarith
        rw [show b₂ = 1 :: ((a₀ + 1) :: b₀ :: rest) from rfl, GenContFract.regCFVal_cons_cons,
          hinc_u, Nat.cast_one]
        dsimp [r, u]; field_simp [hy.ne', (by linarith : y + 1 ≠ 0)]; ring
      set c₁ := GenContFract.regToNeg b₁
      set c₂ := GenContFract.regToNeg b₂
      have hc₁_spec : c₁ ≠ [] ∧ ∀ x ∈ c₁, 2 ≤ x :=
        ⟨GenContFract.regToNeg_ne_nil hb₁_ne hb₁_pos,
          GenContFract.two_le_of_mem_regToNeg hb₁_ne (by simp [b₁]) hb₁_pos⟩
      have hc₂_spec : c₂ ≠ [] ∧ ∀ x ∈ c₂, 2 ≤ x :=
        ⟨GenContFract.regToNeg_ne_nil hb₂_ne hb₂_pos,
          GenContFract.two_le_of_mem_regToNeg hb₂_ne (by simp [b₂]) hb₂_pos⟩
      set W : RatFunc ℚ := GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ)⁻¹ (a₀ :: b₀ :: rest)
      have hF₁_eq : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ =
          1 + (RatFunc.X : RatFunc ℚ) / W := by
        simp [b₁, GenContFract.qRegCFVal_def, W]
      have hF₂_eq : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₂ =
          1 + (RatFunc.X : RatFunc ℚ) / (1 + (RatFunc.X : RatFunc ℚ)⁻¹ * W) := by
        have hstep : GenContFract.qRegCFValAux (RatFunc.X : RatFunc ℚ)⁻¹ (RatFunc.X : RatFunc ℚ)
            ((a₀ + 1) :: b₀ :: rest) = 1 + (RatFunc.X : RatFunc ℚ)⁻¹ * W := by
          simp only [GenContFract.qRegCFValAux_cons_cons, qInt_succ', pow_succ', W,
            GenContFract.qRegCFVal_def, inv_inv]; ring
        simp only [b₂, GenContFract.qRegCFVal_def, GenContFract.qRegCFValAux_cons_cons,
          qInt_one_right, pow_one, hstep]
      set N₁ := GenContFract.qNegCFNum c₁; set D₁ := GenContFract.qNegCFDen c₁
      set N₂ := GenContFract.qNegCFNum c₂; set D₂ := GenContFract.qNegCFDen c₂
      have hF₁_div : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ =
          Polynomial.aeval (RatFunc.X : RatFunc ℚ) N₁ /
            Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₁ := by
        rw [GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal hb₁_ne hb₁_pos,
          GenContFract.qNegCFVal_ratFunc_X (Or.inr hc₁_spec)]
      have hF₂_div : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₂ =
          Polynomial.aeval (RatFunc.X : RatFunc ℚ) N₂ /
            Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₂ := by
        rw [GenContFract.qRegCFVal_ratFunc_X_eq_qNegCFVal hb₂_ne hb₂_pos,
          GenContFract.qNegCFVal_ratFunc_X (Or.inr hc₂_spec)]
      have hN₁_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) N₁ ≠ 0 :=
        aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFNum_coeff_zero (Or.inr hc₁_spec))
      have hD₁_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₁ ≠ 0 :=
        aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFDen_coeff_zero (Or.inr hc₁_spec))
      have hD₂_ne : Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₂ ≠ 0 :=
        aeval_ratFunc_X_ne_zero_of_coeff_zero (GenContFract.qNegCFDen_coeff_zero (Or.inr hc₂_spec))
      have hW_ne : W ≠ 0 := fun hW0 ↦ by
        have hF1_one : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ = 1 := by
          simp [hF₁_eq, hW0]
        rw [hF₁_div, div_eq_one_iff_eq hD₁_ne] at hF1_one
        have hND : N₁ = D₁ := aeval_ratFunc_X_injective hF1_one
        have hlt_real : Polynomial.aeval (1 : ℝ) D₁ < Polynomial.aeval (1 : ℝ) N₁ :=
          (GenContFract.real_nonneg_aeval_qNegCFDen_le_qNegCFNum (q := (1 : ℝ))
            zero_le_one hc₁_spec.1 hc₁_spec.2).2.2 zero_lt_one
        rw [hND] at hlt_real; exact lt_irrefl _ hlt_real
      have hXW_ne : (RatFunc.X : RatFunc ℚ) + W ≠ 0 := fun h0 ↦ by
        have hW_eq : W = -(RatFunc.X : RatFunc ℚ) := by linear_combination h0
        have hF1_zero : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ = 0 := by
          rw [hF₁_eq, hW_eq, div_neg, div_self hX_ne, add_neg_cancel]
        rw [hF₁_div, div_eq_zero_iff] at hF1_zero
        exact hF1_zero.elim hN₁_ne hD₁_ne
      have hrat_id : GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₂ *
            GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ =
          GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ +
            (RatFunc.X : RatFunc ℚ) * (GenContFract.qRegCFVal (RatFunc.X : RatFunc ℚ) b₁ - 1) := by
        rw [hF₁_eq, hF₂_eq, show 1 + (RatFunc.X : RatFunc ℚ)⁻¹ * W =
          ((RatFunc.X : RatFunc ℚ) + W) / (RatFunc.X : RatFunc ℚ) by field_simp [hX_ne]]
        field_simp [hX_ne, hW_ne, hXW_ne]; ring
      rw [hF₁_div, hF₂_div] at hrat_id
      have hpoly_eq : N₂ * N₁ = D₂ * (N₁ + Polynomial.X * (N₁ - D₁)) :=
        aeval_ratFunc_X_injective <| by
          simp only [map_mul, map_add, map_sub, Polynomial.aeval_X]
          have hc := congrArg
            (· * (Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₂ *
              Polynomial.aeval (RatFunc.X : RatFunc ℚ) D₁)) hrat_id
          field_simp [hD₁_ne, hD₂_ne] at hc; linear_combination hc
      have hps_eq := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) hpoly_eq
      simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X]
        at hps_eq
      have hu₁ : IsUnit (D₁ : ℤ⟦X⟧) := isUnit_coe_qNegCFDen (Or.inr hc₁_spec)
      have hu₂ : IsUnit (D₂ : ℤ⟦X⟧) := isUnit_coe_qNegCFDen (Or.inr hc₂_spec)
      rw [qRatSeries_eq_div_of_regCF hb₂_ne hb₂_pos hb₂_val,
        qRatSeries_eq_div_of_regCF hb₁_ne hb₁_pos hb₁_val]
      calc
        ((N₂ : ℤ⟦X⟧) * Ring.inverse (D₂ : ℤ⟦X⟧)) * ((N₁ : ℤ⟦X⟧) * Ring.inverse (D₁ : ℤ⟦X⟧))
            = ((N₂ : ℤ⟦X⟧) * (N₁ : ℤ⟦X⟧)) *
                (Ring.inverse (D₂ : ℤ⟦X⟧) * Ring.inverse (D₁ : ℤ⟦X⟧)) := by ring
        _ = ((D₂ : ℤ⟦X⟧) * Ring.inverse (D₂ : ℤ⟦X⟧)) *
              (((N₁ : ℤ⟦X⟧) + PowerSeries.X * ((N₁ : ℤ⟦X⟧) - (D₁ : ℤ⟦X⟧))) *
                Ring.inverse (D₁ : ℤ⟦X⟧)) := by rw [hps_eq]; ring
        _ = (N₁ : ℤ⟦X⟧) * Ring.inverse (D₁ : ℤ⟦X⟧) + PowerSeries.X *
              ((N₁ : ℤ⟦X⟧) * Ring.inverse (D₁ : ℤ⟦X⟧) - (D₁ : ℤ⟦X⟧) * Ring.inverse (D₁ : ℤ⟦X⟧)) :=
          by rw [Ring.mul_inverse_cancel _ hu₂, one_mul]; ring
        _ = _ := by rw [Ring.mul_inverse_cancel _ hu₁]

private noncomputable def sbMat : List Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | true :: w => GenContFract.qMatR * sbMat w
  | false :: w => GenContFract.qMatL * sbMat w

private lemma sbMat_append : ∀ u v : List Bool, sbMat (u ++ v) = sbMat u * sbMat v
  | [], _ => by simp [sbMat]
  | true :: u, v => by simp [sbMat, sbMat_append u v, mul_assoc]
  | false :: u, v => by simp [sbMat, sbMat_append u v, mul_assoc]

private lemma sbMat_replicate_true (n : ℕ) :
    sbMat (List.replicate n true) = GenContFract.qMatR ^ n := by
  induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, sbMat, ih, pow_succ']

private lemma sbMat_replicate_false (n : ℕ) :
    sbMat (List.replicate n false) = GenContFract.qMatL ^ n := by
  induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, sbMat, ih, pow_succ']

private lemma det_sbMat : ∀ w : List Bool, (sbMat w).det = Polynomial.X ^ w.length
  | [] => by simp [sbMat]
  | true :: w => by simp [sbMat, det_sbMat w, pow_succ']
  | false :: w => by simp [sbMat, det_sbMat w, pow_succ']

private def IsBottomUnitModX (M : Matrix (Fin 2) (Fin 2) ℤ[X]) : Prop :=
  (M 1 0).coeff 0 = 0 ∧ (M 1 1).coeff 0 = 1

private lemma isBottomUnitModX_one : IsBottomUnitModX 1 := ⟨by simp, by simp⟩

private lemma isBottomUnitModX_qMatR : IsBottomUnitModX GenContFract.qMatR := ⟨by simp, by simp⟩

private lemma isBottomUnitModX_qMatL : IsBottomUnitModX GenContFract.qMatL := ⟨by simp, by simp⟩

private lemma isBottomUnitModX_mul {M N : Matrix (Fin 2) (Fin 2) ℤ[X]}
    (hM : IsBottomUnitModX M) (hN : IsBottomUnitModX N) : IsBottomUnitModX (M * N) :=
  ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.mul_coeff_zero, hM.1, hM.2, hN.1],
    by simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.mul_coeff_zero, hM.1, hM.2, hN.2]⟩

private lemma isBottomUnitModX_sbMat : ∀ w : List Bool, IsBottomUnitModX (sbMat w)
  | [] => isBottomUnitModX_one
  | true :: w => isBottomUnitModX_mul isBottomUnitModX_qMatR (isBottomUnitModX_sbMat w)
  | false :: w => isBottomUnitModX_mul isBottomUnitModX_qMatL (isBottomUnitModX_sbMat w)

private lemma isBottomUnitModX_qWordMat : ∀ a : List ℕ, IsBottomUnitModX (GenContFract.qWordMat a)
  | [] => isBottomUnitModX_one
  | [a] => GenContFract.qWordMat_singleton a ▸ sbMat_replicate_true a ▸ isBottomUnitModX_sbMat _
  | a :: b :: rest => by
    rw [GenContFract.qWordMat_cons_cons, ← sbMat_replicate_true, ← sbMat_replicate_false]
    exact isBottomUnitModX_mul
      (isBottomUnitModX_mul (isBottomUnitModX_sbMat _) (isBottomUnitModX_sbMat _))
      (isBottomUnitModX_qWordMat rest)

private noncomputable def sbDen (M : Matrix (Fin 2) (Fin 2) ℤ[X]) (S : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  (M 1 0 : ℤ⟦X⟧) * S + (M 1 1 : ℤ⟦X⟧)

private noncomputable def sbNum (M : Matrix (Fin 2) (Fin 2) ℤ[X]) (S : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  (M 0 0 : ℤ⟦X⟧) * S + (M 0 1 : ℤ⟦X⟧)

private noncomputable def sbMobius (M : Matrix (Fin 2) (Fin 2) ℤ[X]) (S : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  sbNum M S * Ring.inverse (sbDen M S)

private lemma isUnit_sbDen {M : Matrix (Fin 2) (Fin 2) ℤ[X]} (hM : IsBottomUnitModX M)
    (S : ℤ⟦X⟧) : IsUnit (sbDen M S) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, sbDen, map_add, map_mul,
    Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, hM.1, hM.2, zero_mul, zero_add]
  exact isUnit_one

private lemma sbMobius_one (S : ℤ⟦X⟧) : sbMobius 1 S = S := by simp [sbMobius, sbNum, sbDen]

private lemma sbMobius_mul {M N : Matrix (Fin 2) (Fin 2) ℤ[X]} (hM : IsBottomUnitModX M)
    (hN : IsBottomUnitModX N) (S : ℤ⟦X⟧) :
    sbMobius (M * N) S = sbMobius M (sbMobius N S) := by
  have huN := isUnit_sbDen hN S
  have huMN := isUnit_sbDen (isBottomUnitModX_mul hM hN) S
  have huM_NS := isUnit_sbDen hM (sbMobius N S)
  have hden_eq : sbDen M (sbMobius N S) * sbDen N S = sbDen (M * N) S := by
    simp only [sbDen, sbMobius, sbNum, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coe_add,
      Polynomial.coe_mul]
    calc
      ((M 1 0 : ℤ⟦X⟧) * (((N 0 0 : ℤ⟦X⟧) * S + (N 0 1 : ℤ⟦X⟧)) * Ring.inverse (sbDen N S)) +
          (M 1 1 : ℤ⟦X⟧)) * sbDen N S
          = (M 1 0 : ℤ⟦X⟧) * ((N 0 0 : ℤ⟦X⟧) * S + (N 0 1 : ℤ⟦X⟧)) *
              (Ring.inverse (sbDen N S) * sbDen N S) +
            (M 1 1 : ℤ⟦X⟧) * sbDen N S := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ huN, mul_one, sbDen]; ring
  have hnum_eq : sbNum M (sbMobius N S) * sbDen N S = sbNum (M * N) S := by
    simp only [sbNum, sbMobius, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coe_add,
      Polynomial.coe_mul]
    calc
      ((M 0 0 : ℤ⟦X⟧) * (((N 0 0 : ℤ⟦X⟧) * S + (N 0 1 : ℤ⟦X⟧)) * Ring.inverse (sbDen N S)) +
          (M 0 1 : ℤ⟦X⟧)) * sbDen N S
          = (M 0 0 : ℤ⟦X⟧) * ((N 0 0 : ℤ⟦X⟧) * S + (N 0 1 : ℤ⟦X⟧)) *
              (Ring.inverse (sbDen N S) * sbDen N S) +
            (M 0 1 : ℤ⟦X⟧) * sbDen N S := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ huN, mul_one, sbDen]; ring
  have hclear : sbMobius (M * N) S * sbDen (M * N) S =
      sbMobius M (sbMobius N S) * sbDen (M * N) S := by
    rw [sbMobius, mul_assoc, Ring.inverse_mul_cancel _ huMN, mul_one, ← hden_eq, sbMobius,
      mul_assoc _ (Ring.inverse _), ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ huM_NS, one_mul, hnum_eq]
  simpa only [mul_assoc, Ring.mul_inverse_cancel _ huMN, mul_one] using
    congrArg (· * Ring.inverse (sbDen (M * N) S)) hclear

private lemma sbMobius_qMatR {y : ℚ} (hy : 0 < y) :
    qPosRatSeries (y + 1) = sbMobius GenContFract.qMatR (qPosRatSeries y) := by
  rw [qPosRatSeries_add_one hy, sbMobius, sbNum, sbDen]; simp [add_comm]

private lemma sbMobius_qMatL {y : ℚ} (hy : 0 < y) :
    qPosRatSeries (y / (y + 1)) = sbMobius GenContFract.qMatL (qPosRatSeries y) := by
  have hu : IsUnit (1 + PowerSeries.X * qPosRatSeries y) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hmul := congrArg (· * Ring.inverse (1 + PowerSeries.X * qPosRatSeries y))
    (qPosRatSeries_div_add_one hy)
  rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at hmul
  rw [hmul, sbMobius, sbNum, sbDen]; simp [add_comm]

private lemma sbMobius_sub {M : Matrix (Fin 2) (Fin 2) ℤ[X]} (hM : IsBottomUnitModX M)
    (S₁ S₂ : ℤ⟦X⟧) :
    sbMobius M S₁ - sbMobius M S₂ =
      (M.det : ℤ⟦X⟧) * (S₁ - S₂) * Ring.inverse (sbDen M S₁) * Ring.inverse (sbDen M S₂) := by
  have hu₁ := isUnit_sbDen hM S₁
  have hu₂ := isUnit_sbDen hM S₂
  have hdet : sbNum M S₁ * sbDen M S₂ - sbNum M S₂ * sbDen M S₁ =
      (M.det : ℤ⟦X⟧) * (S₁ - S₂) := by
    rw [Matrix.det_fin_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      sbNum, sbNum, sbDen, sbDen]; ring
  calc
    sbMobius M S₁ - sbMobius M S₂
        = (sbNum M S₁ * (sbDen M S₂ * Ring.inverse (sbDen M S₂))) * Ring.inverse (sbDen M S₁) -
            (sbNum M S₂ * (sbDen M S₁ * Ring.inverse (sbDen M S₁))) * Ring.inverse (sbDen M S₂) :=
      by rw [Ring.mul_inverse_cancel _ hu₂, Ring.mul_inverse_cancel _ hu₁, mul_one, mul_one]; rfl
    _ = (M.det : ℤ⟦X⟧) * (S₁ - S₂) * Ring.inverse (sbDen M S₁) * Ring.inverse (sbDen M S₂) := by
      rw [← hdet]; ring

private lemma coeff_X_pow_mul_eq_zero :
    ∀ {N s : ℕ}, s < N → ∀ G : ℤ⟦X⟧, PowerSeries.coeff s (PowerSeries.X ^ N * G) = 0
  | 0, _, hs, _ => by omega
  | N + 1, 0, _, _ => by simp [pow_succ', mul_assoc]
  | N + 1, s + 1, hs, G => by
    rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
    exact coeff_X_pow_mul_eq_zero (by omega) G

private lemma coeff_X_pow_mul_add (N k : ℕ) (G : ℤ⟦X⟧) :
    PowerSeries.coeff (N + k) (PowerSeries.X ^ N * G) = PowerSeries.coeff k G := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_add, pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih]

private lemma exists_X_pow_mul_of_coeff_eq_zero {N : ℕ} {F : ℤ⟦X⟧}
    (h : ∀ s < N, PowerSeries.coeff s F = 0) :
    ∃ G : ℤ⟦X⟧, F = PowerSeries.X ^ N * G := by
  refine ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff (N + k) F, ?_⟩
  ext s
  by_cases hs : s < N
  · rw [h s hs, coeff_X_pow_mul_eq_zero hs]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hs)
    rw [coeff_X_pow_mul_add, PowerSeries.coeff_mk]

private lemma coeff_sbMobius_sbMat_eq (w : List Bool) (S₁ S₂ : ℤ⟦X⟧) {s : ℕ} (hs : s < w.length) :
    PowerSeries.coeff s (sbMobius (sbMat w) S₁) =
      PowerSeries.coeff s (sbMobius (sbMat w) S₂) := by
  have hsub := sbMobius_sub (isBottomUnitModX_sbMat w) S₁ S₂
  rw [det_sbMat, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, mul_assoc] at hsub
  have hzero := coeff_X_pow_mul_eq_zero hs
    ((S₁ - S₂) * (Ring.inverse (sbDen (sbMat w) S₁) * Ring.inverse (sbDen (sbMat w) S₂)))
  rw [← hsub, map_sub] at hzero
  linarith

/-- Möbius action of `PaperLib.GenContFract.qWordMat a` on $q$-rational power series: for any
even-length
positive prefix `a` and nonempty positive tail `b`, writing $M = \mathrm{qWordMat}(a)$, $S_b =
[\mathrm{regCFVal}(b)]_q$, and $S = [\mathrm{regCFVal}(a \mathbin{+\!\!+} b)]_q$, we have
$S (M_{1,0} S_b + M_{1,1}) = M_{0,0} S_b + M_{0,1}$ in `ℤ⟦X⟧`. -/
theorem qWordMat_mul_qRatSeries :
    ∀ {a b : List ℕ}, Even a.length → (∀ x ∈ a, 1 ≤ x) → b ≠ [] → (∀ x ∈ b, 1 ≤ x) →
      qRatSeries (GenContFract.regCFVal (a ++ b)) *
          ((GenContFract.qWordMat a 1 0 : ℤ⟦X⟧) * qRatSeries (GenContFract.regCFVal b) +
            (GenContFract.qWordMat a 1 1 : ℤ⟦X⟧)) =
        (GenContFract.qWordMat a 0 0 : ℤ⟦X⟧) * qRatSeries (GenContFract.regCFVal b) +
          (GenContFract.qWordMat a 0 1 : ℤ⟦X⟧) := by
  suffices hmob : ∀ {a b : List ℕ}, Even a.length → (∀ x ∈ a, 1 ≤ x) → b ≠ [] →
      (∀ x ∈ b, 1 ≤ x) →
      qRatSeries (GenContFract.regCFVal (a ++ b)) =
        sbMobius (GenContFract.qWordMat a) (qRatSeries (GenContFract.regCFVal b)) by
    intro a b ha_ev ha_pos hb_ne hb_pos
    rw [hmob ha_ev ha_pos hb_ne hb_pos, sbMobius, ← sbDen, mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_sbDen (isBottomUnitModX_qWordMat a) _), mul_one, sbNum]
  intro a b ha_ev ha_pos hb_ne hb_pos
  have h_one_le_val : ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → 1 ≤ GenContFract.regCFVal l :=
    fun {l} hl hpl ↦ by
      by_cases h1 : l = [1]
      · subst h1; simp
      · have hgt := GenContFract.one_lt_regCFVal_of_even_pos
          (GenContFract.even_length_normalizeEven hl h1) (GenContFract.normalizeEven_ne_nil hl)
          (GenContFract.one_le_of_mem_normalizeEven hpl)
        have hq := GenContFract.qRegCFValAux_normalizeEven (1 : ℚ) 1 hpl
        have hr1 : GenContFract.qRegCFValAux (1 : ℚ) 1 l = GenContFract.regCFVal l := by
          simpa [GenContFract.qRegCFVal_def] using GenContFract.qRegCFVal_one_rat l
        have hr2 : GenContFract.qRegCFValAux (1 : ℚ) 1 (GenContFract.normalizeEven l) =
            GenContFract.regCFVal (GenContFract.normalizeEven l) := by
          simpa [GenContFract.qRegCFVal_def] using
            GenContFract.qRegCFVal_one_rat (GenContFract.normalizeEven l)
        rw [← hr1, ← hq, hr2]; exact hgt.le
  induction a using GenContFract.qWordMat.induct with
  | case1 => simp [sbMobius_one]
  | case2 _ => simp at ha_ev
  | case3 a₀ b₀ rest ih =>
    have hrest_ev : Even rest.length := by simpa [Nat.even_add] using ha_ev
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x :=
      fun x hx ↦ ha_pos x (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem b₀ hx))
    have hrb_ne : rest ++ b ≠ [] := by simp [hb_ne]
    have hrb_pos : ∀ x ∈ rest ++ b, 1 ≤ x := fun x hx ↦
      (List.mem_append.mp hx).elim (hrest_pos x) (hb_pos x)
    set r' := GenContFract.regCFVal (rest ++ b)
    have hr'_ge : 1 ≤ r' := h_one_le_val hrb_ne hrb_pos
    have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one hr'_ge
    have hL_pow : ∀ k : ℕ, qPosRatSeries (r' / ((k : ℚ) * r' + 1)) =
        sbMobius (GenContFract.qMatL ^ k) (qPosRatSeries r') := fun k ↦ by
      induction k with
      | zero => simp [sbMobius_one]
      | succ k ihk =>
        have hk_pos : 0 < r' / ((k : ℚ) * r' + 1) := div_pos hr'_pos (by positivity)
        have hstep : (r' / ((k : ℚ) * r' + 1)) / (r' / ((k : ℚ) * r' + 1) + 1) =
            r' / (((k + 1 : ℕ) : ℚ) * r' + 1) := by
          push_cast
          field_simp [(by positivity : (k : ℚ) * r' + 1 ≠ 0),
            (by positivity : (k + 1 : ℚ) * r' + 1 ≠ 0)]; ring
        rw [← hstep, sbMobius_qMatL hk_pos, ihk, ← sbMat_replicate_false k,
          ← sbMobius_mul isBottomUnitModX_qMatL (isBottomUnitModX_sbMat _),
          sbMat_replicate_false, pow_succ']
    have hR_pow : ∀ (k : ℕ) {z : ℚ}, 0 < z →
        qPosRatSeries ((k : ℚ) + z) = sbMobius (GenContFract.qMatR ^ k) (qPosRatSeries z) :=
      fun k {z} hz ↦ by
        induction k with
        | zero => simp [sbMobius_one]
        | succ k ihk =>
          rw [Nat.cast_succ, show (k : ℚ) + 1 + z = ((k : ℚ) + z) + 1 by ring,
            sbMobius_qMatR (by positivity), ihk, ← sbMat_replicate_true k,
            ← sbMobius_mul isBottomUnitModX_qMatR (isBottomUnitModX_sbMat _),
            sbMat_replicate_true, pow_succ']
    have hval_step : GenContFract.regCFVal ((a₀ :: b₀ :: rest) ++ b) =
        (a₀ : ℚ) + r' / ((b₀ : ℚ) * r' + 1) := by
      rcases List.exists_cons_of_ne_nil hrb_ne with ⟨x, xs, hx⟩
      rw [List.cons_append, List.cons_append, hx, GenContFract.regCFVal_cons_cons,
        GenContFract.regCFVal_cons_cons, ← hx]
      change (a₀ : ℚ) + ((b₀ : ℚ) + r'⁻¹)⁻¹ = (a₀ : ℚ) + r' / ((b₀ : ℚ) * r' + 1)
      field_simp [hr'_pos.ne', (by positivity : (b₀ : ℚ) * r' + 1 ≠ 0)]
    have hval_ge : 1 ≤ GenContFract.regCFVal ((a₀ :: b₀ :: rest) ++ b) :=
      h_one_le_val (by simp) fun x hx ↦ (List.mem_append.mp hx).elim (ha_pos x) (hb_pos x)
    rw [← qPosRatSeries_of_one_le hval_ge, hval_step,
      hR_pow a₀ (div_pos hr'_pos (by positivity)), hL_pow b₀,
      qPosRatSeries_of_one_le hr'_ge, ih hrest_ev hrest_pos,
      GenContFract.qWordMat_cons_cons, ← sbMat_replicate_true a₀, ← sbMat_replicate_false b₀,
      sbMobius_mul (isBottomUnitModX_mul (isBottomUnitModX_sbMat _) (isBottomUnitModX_sbMat _))
        (isBottomUnitModX_qWordMat rest),
      sbMobius_mul (isBottomUnitModX_sbMat _) (isBottomUnitModX_sbMat _)]

private def InSBCell : List Bool → ℝ → Prop
  | [], z => 0 < z
  | true :: w, z => 1 < z ∧ InSBCell w (z - 1)
  | false :: w, z => 0 < z ∧ z < 1 ∧ InSBCell w (z / (1 - z))

private lemma isOpen_inSBCell : ∀ w : List Bool, IsOpen {z : ℝ | InSBCell w z}
  | [] => isOpen_Ioi
  | true :: w =>
    isOpen_Ioi.inter ((isOpen_inSBCell w).preimage (continuous_id.sub continuous_const))
  | false :: w => by
    have hcont : ContinuousOn (fun z : ℝ ↦ z / (1 - z)) (Set.Ioo 0 1) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun z hz ↦ by linarith [hz.2]
    convert hcont.isOpen_inter_preimage isOpen_Ioo (isOpen_inSBCell w) using 1
    ext z; simp [InSBCell, Set.mem_Ioo, and_assoc]

private lemma exists_sbMobius_of_inSBCell :
    ∀ (w : List Bool) {r : ℚ}, InSBCell w (r : ℝ) →
      ∃ y : ℚ, 0 < y ∧ qPosRatSeries r = sbMobius (sbMat w) (qPosRatSeries y)
  | [], r, hr => ⟨r, by exact_mod_cast (show (0 : ℝ) < r from hr), by simp [sbMat, sbMobius_one]⟩
  | true :: w, r, ⟨hr1, hw⟩ => by
    have hr1_q : 1 < r := by exact_mod_cast hr1
    obtain ⟨y, hy, heq⟩ := exists_sbMobius_of_inSBCell w (r := r - 1) (by simpa using hw)
    refine ⟨y, hy, ?_⟩
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [sbMobius_qMatR (by linarith), heq, sbMat,
      sbMobius_mul isBottomUnitModX_qMatR (isBottomUnitModX_sbMat w)]
  | false :: w, r, ⟨hr0, hr1, hw⟩ => by
    have hr0_q : 0 < r := by exact_mod_cast hr0
    have hr1_q : r < 1 := by exact_mod_cast hr1
    set r' : ℚ := r / (1 - r)
    have hr'_pos : 0 < r' := div_pos hr0_q (by linarith)
    obtain ⟨y, hy, heq⟩ := exists_sbMobius_of_inSBCell w (r := r') (by simpa [r'] using hw)
    refine ⟨y, hy, ?_⟩
    have hr_div : r = r' / (r' + 1) := by
      dsimp [r']; field_simp [(by linarith : 1 - r ≠ 0), (by positivity : r / (1 - r) + 1 ≠ 0)]
      ring
    conv_lhs => rw [hr_div]
    rw [sbMobius_qMatL hr'_pos, heq, sbMat,
      sbMobius_mul isBottomUnitModX_qMatL (isBottomUnitModX_sbMat w)]

private noncomputable def sbStep (x : ℝ) : ℝ := if 1 < x then x - 1 else x / (1 - x)

private noncomputable def sbHead (x : ℝ) : Bool := decide (1 < x)

private noncomputable def sbPath (x : ℝ) : ℕ → List Bool
  | 0 => []
  | n + 1 => sbHead x :: sbPath (sbStep x) n

private lemma length_sbPath (x : ℝ) (n : ℕ) : (sbPath x n).length = n := by
  induction n generalizing x with | zero => rfl | succ n ih => simp [sbPath, ih]

private lemma sbPath_add (x : ℝ) (m k : ℕ) :
    sbPath x (m + k) = sbPath x m ++ sbPath (sbStep^[m] x) k := by
  induction m generalizing x with
  | zero => simp [sbPath]
  | succ m ih =>
    rw [Nat.succ_add, sbPath, sbPath, List.cons_append, ih (sbStep x), Function.iterate_succ_apply]

private lemma inSBCell_sbPath :
    ∀ (n : ℕ) {x : ℝ}, 0 < x → Irrational x → InSBCell (sbPath x n) x
  | 0, _, hx, _ => hx
  | n + 1, x, hx, hirr => by
    have hx_ne1 : x ≠ 1 := fun h1 ↦ hirr ⟨1, by simpa using h1.symm⟩
    by_cases hgt : 1 < x
    · rw [sbPath, show sbHead x = true from decide_eq_true hgt,
        show sbStep x = x - 1 by simp [sbStep, hgt]]
      exact ⟨hgt, inSBCell_sbPath n (by linarith) fun ⟨q, hq⟩ ↦
        hirr ⟨q + 1, by push_cast; linarith⟩⟩
    · have hlt : x < 1 := lt_of_le_of_ne (not_lt.mp hgt) hx_ne1
      have hpos' : 0 < x / (1 - x) := div_pos hx (by linarith)
      have hirr' : Irrational (x / (1 - x)) := by
        rintro ⟨q, hq⟩
        have hq1_ne : (q : ℝ) + 1 ≠ 0 := by linarith [hq ▸ hpos']
        refine hirr ⟨q / (q + 1), ?_⟩
        push_cast
        have hmul := congrArg (· * (1 - x)) hq.symm
        rw [div_mul_cancel₀ _ (by linarith)] at hmul
        rw [div_eq_iff hq1_ne]; linarith
      rw [sbPath, show sbHead x = false from decide_eq_false hgt,
        show sbStep x = x / (1 - x) by simp [sbStep, hgt]]
      exact ⟨hx, hlt, inSBCell_sbPath n hpos' hirr'⟩

/-- Canonical $q$-real formal power series $[x]_q \in \mathbb{Z}[\![X]\!]$: equal to `0` for
$x < 1$, to `PaperLib.QAnalogue.qRatSeries r` when $x = r \in \mathbb{Q}$ with $r \ge 1$, and to the
stabilized coefficientwise limit of `[r]_q` as $r \to x$ in $\mathbb{Q}$ when $x \ge 1$ is
irrational. -/
@[expose] noncomputable def qRealSeries (x : ℝ) : ℤ⟦X⟧ :=
  if x < 1 then 0
  else @dite _ (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
    (fun h ↦ qRatSeries h.choose) fun _ ↦
      PowerSeries.mk fun s ↦
        @dite _ (∃ c : ℤ, ∃ δ : ℝ, 0 < δ ∧
            ∀ r : ℚ, 1 ≤ r → |(r : ℝ) - x| < δ → PowerSeries.coeff s (qRatSeries r) = c)
          (Classical.propDecidable _) (fun h' ↦ h'.choose) fun _ ↦ 0

/-- Defining equation for `PaperLib.QAnalogue.qRealSeries`. -/
lemma qRealSeries_def (x : ℝ) :
    qRealSeries x =
      if x < 1 then 0
      else @dite _ (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
        (fun h ↦ qRatSeries h.choose) fun _ ↦
          PowerSeries.mk fun s ↦
            @dite _ (∃ c : ℤ, ∃ δ : ℝ, 0 < δ ∧
                ∀ r : ℚ, 1 ≤ r → |(r : ℝ) - x| < δ → PowerSeries.coeff s (qRatSeries r) = c)
              (Classical.propDecidable _) (fun h' ↦ h'.choose) fun _ ↦ 0 := by rfl

/-- For $x < 1$, `PaperLib.QAnalogue.qRealSeries x = 0`. -/
theorem qRealSeries_of_lt_one {x : ℝ} (hx : x < 1) : qRealSeries x = 0 := by
  rw [qRealSeries_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Agreement of `PaperLib.QAnalogue.qRealSeries` with `PaperLib.QAnalogue.qRatSeries` at every
rational $r \ge 1$. -/
theorem qRealSeries_rat {r : ℚ} (hr : 1 ≤ r) : qRealSeries (r : ℝ) = qRatSeries r := by
  have hge : ¬ (r : ℝ) < 1 := not_lt.mpr (by exact_mod_cast hr)
  have hex : ∃ q : ℚ, (q : ℝ) = (r : ℝ) := ⟨r, rfl⟩
  rw [qRealSeries_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
    dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg qRatSeries (Rat.cast_injective (Exists.choose_spec (of_eq_true (eq_true hex))))

@[simp, grind =] theorem qRealSeries_one : qRealSeries 1 = 1 := by
  simpa using qRealSeries_rat (r := 1) le_rfl

private lemma exists_local_const_coeff {x : ℝ} (hx : 1 ≤ x) (hirr : Irrational x) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, 1 ≤ r → |(r : ℝ) - x| < δ →
      PowerSeries.coeff s (qRatSeries r) =
        PowerSeries.coeff s (sbMobius (sbMat (sbPath x (s + 1))) 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_inSBCell (sbPath x (s + 1))) x
    (inSBCell_sbPath (s + 1) hx0 hirr)
  refine ⟨δ, hδ, fun r hr1 hdist ↦ ?_⟩
  obtain ⟨y, _, hy_eq⟩ := exists_sbMobius_of_inSBCell (sbPath x (s + 1))
    (hball (by simpa [Real.dist_eq] using hdist))
  rw [← qPosRatSeries_of_one_le hr1, hy_eq]
  exact coeff_sbMobius_sbMat_eq (sbPath x (s + 1)) (qPosRatSeries y) 1
    (by rw [length_sbPath]; omega)

private lemma coeff_qRealSeries_eq_sb {x : ℝ} (hx : 1 ≤ x) (hirr : Irrational x) (s : ℕ) :
    PowerSeries.coeff s (qRealSeries x) =
      PowerSeries.coeff s (sbMobius (sbMat (sbPath x (s + 1))) 1) := by
  have hge : ¬ x < 1 := not_lt.mpr hx
  have hx_gt1 : 1 < x := lt_of_le_of_ne hx fun h1 ↦ hirr ⟨1, by simpa using h1⟩
  obtain ⟨δ₀, hδ₀, hloc₀⟩ := exists_local_const_coeff hx hirr s
  set c₀ := PowerSeries.coeff s (sbMobius (sbMat (sbPath x (s + 1))) 1)
  have hex : ∃ c : ℤ, ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℚ, 1 ≤ r → |(r : ℝ) - x| < δ → PowerSeries.coeff s (qRatSeries r) = c :=
    ⟨c₀, δ₀, hδ₀, hloc₀⟩
  rw [qRealSeries_def, ite_eq_right_iff.mpr fun h ↦ absurd h hge,
    dite_eq_right_of_eq_false (eq_false (show ¬ ∃ r : ℚ, (r : ℝ) = x from hirr)),
    PowerSeries.coeff_mk, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨δ₁, hδ₁, hloc₁⟩ := Exists.choose_spec (of_eq_true (eq_true hex))
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x (lt_min hδ₀ hδ₁))
  have hr1 : 1 ≤ r := by exact_mod_cast (hx_gt1.trans hr_lo).le
  have hdist : |(r : ℝ) - x| < min δ₀ δ₁ := by rw [abs_of_pos (sub_pos.mpr hr_lo)]; linarith
  exact (hloc₁ r hr1 (hdist.trans_le (min_le_right _ _))).symm.trans
    (hloc₀ r hr1 (hdist.trans_le (min_le_left _ _)))

/-- Coefficientwise convergence along any rational sequence $u_k \to x$ ($u_k \ge 1$) to the
canonical $q$-real series `PaperLib.QAnalogue.qRealSeries x` when $x \ge 1$ is irrational. -/
theorem coeff_qRealSeries_eventually_eq {x : ℝ} (hx : 1 ≤ x) (hirr : Irrational x) {u : ℕ → ℚ}
    (hu1 : ∀ k, 1 ≤ u k) (hu : Filter.Tendsto (fun k ↦ (u k : ℝ)) Filter.atTop (nhds x))
    (s : ℕ) :
    ∀ᶠ k in Filter.atTop,
      PowerSeries.coeff s (qRatSeries (u k)) = PowerSeries.coeff s (qRealSeries x) := by
  obtain ⟨δ, hδ, hloc⟩ := exists_local_const_coeff hx hirr s
  rw [coeff_qRealSeries_eq_sb hx hirr s]
  filter_upwards [Metric.tendsto_nhds.mp hu δ hδ] with k hk
  exact hloc (u k) (hu1 k) (by simpa [Real.dist_eq] using hk)

/-- **Morier-Genoud--Ovsienko Stabilization Theorem**: for any irrational $x \ge 1$, any sequence
$u : \mathbb{N} \to \mathbb{Q}$ with $u_k \ge 1$ and $u_k \to x$, and every degree $s \in
\mathbb{N}$,
the $s$-th Taylor coefficient of `PaperLib.QAnalogue.qRatSeries (u k)` stabilizes eventually. -/
theorem qRatSeries_stabilizes_of_irrational {x : ℝ} (hx : 1 ≤ x) (hirr : Irrational x)
    {u : ℕ → ℚ} (hu1 : ∀ k, 1 ≤ u k)
    (hu : Filter.Tendsto (fun k ↦ (u k : ℝ)) Filter.atTop (nhds x)) (s : ℕ) :
    ∃ N, ∀ k ≥ N,
      PowerSeries.coeff s (qRatSeries (u k)) = PowerSeries.coeff s (qRatSeries (u N)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (coeff_qRealSeries_eventually_eq hx hirr hu1 hu s)
  exact ⟨N, fun k hk ↦ (hN k hk).trans (hN N le_rfl).symm⟩

/-- Constant coefficient `(qRealSeries x).constantCoeff = 1` for all $x \ge 1$. -/
theorem constantCoeff_qRealSeries {x : ℝ} (hx : 1 ≤ x) :
    PowerSeries.constantCoeff (qRealSeries x) = 1 := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = x
  · obtain ⟨r, rfl⟩ := hrat
    have hr : 1 ≤ r := by exact_mod_cast hx
    rw [qRealSeries_rat hr, constantCoeff_qRatSeries hr]
  · have hirr : Irrational x := hrat
    have hx_gt1 : 1 < x := lt_of_le_of_ne hx fun h1 ↦ hirr ⟨1, by simpa using h1⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qRealSeries_eq_sb hx hirr 0,
      show sbPath x 1 = [true] by simp [sbPath, sbHead, hx_gt1]]
    simp [sbMat, sbMobius, sbNum, sbDen]

end Stabilization

/-! ### 3. Radius of convergence, the LMOV conjecture, and metallic quadratic equations -/

section RadiusAndMetallic

open scoped Polynomial PowerSeries ENNReal NNReal

/-- Complex Cauchy--Hadamard radius of convergence of `(qRealSeries x).map (Int.castRingHom ℂ)`. -/
@[expose] noncomputable def qRealRadius (x : ℝ) : ℝ≥0∞ :=
  ((qRealSeries x).map (Int.castRingHom ℂ)).radius

/-- Defining equation for `PaperLib.QAnalogue.qRealRadius`. -/
lemma qRealRadius_def (x : ℝ) :
    qRealRadius x = ((qRealSeries x).map (Int.castRingHom ℂ)).radius := by rfl

/-- Agreement of `PaperLib.QAnalogue.qRealRadius` with `PaperLib.QAnalogue.qRatRadius` at every
rational $r \ge 1$. -/
theorem qRealRadius_rat {r : ℚ} (hr : 1 ≤ r) : qRealRadius (r : ℝ) = qRatRadius r := by
  rw [qRealRadius_def, qRealSeries_rat hr, qRatRadius_def]

@[simp, grind =] theorem qRealRadius_one : qRealRadius 1 = ⊤ := by
  simpa using (qRealRadius_rat (r := 1) le_rfl).trans qRatRadius_one

/-- **Leclere--Morier-Genoud--Ovsienko--Veselov Radius Conjecture**: for every real number
$x \ge 1$, the complex radius of convergence of the $q$-deformed formal power series $[x]_q$ is at
least $(3 - \sqrt{5}) / 2$ (attained at the golden ratio $\varphi = (1 + \sqrt{5}) / 2$). -/
@[expose] def lmovRadiusConjecture : Prop :=
  ∀ x : ℝ, 1 ≤ x → ENNReal.ofReal ((3 - Real.sqrt 5) / 2) ≤ qRealRadius x

/-- Defining equation for `PaperLib.QAnalogue.lmovRadiusConjecture`. -/
lemma lmovRadiusConjecture_def :
    lmovRadiusConjecture =
      (∀ x : ℝ, 1 ≤ x → ENNReal.ofReal ((3 - Real.sqrt 5) / 2) ≤ qRealRadius x) := by rfl

@[grind =] theorem lmovRadiusConjecture_iff :
    lmovRadiusConjecture ↔
      ∀ x : ℝ, 1 ≤ x → ENNReal.ofReal ((3 - Real.sqrt 5) / 2) ≤ qRealRadius x := by rfl

private lemma coeff_qRealSeries_eq_of_lt {x : ℝ} (hx : 1 ≤ x) (hirr : Irrational x) {s m : ℕ}
    (hsm : s < m) :
    PowerSeries.coeff s (qRealSeries x) =
      PowerSeries.coeff s (sbMobius (sbMat (sbPath x m)) 1) := by
  have hm : m = (s + 1) + (m - (s + 1)) := by omega
  set T := sbMobius (sbMat (sbPath (sbStep^[s + 1] x) (m - (s + 1)))) 1
  have hmul : sbMobius (sbMat (sbPath x m)) 1 = sbMobius (sbMat (sbPath x (s + 1))) T := by
    rw [hm, sbPath_add, sbMat_append,
      sbMobius_mul (isBottomUnitModX_sbMat _) (isBottomUnitModX_sbMat _)]
  rw [coeff_qRealSeries_eq_sb hx hirr s, hmul]
  exact coeff_sbMobius_sbMat_eq (sbPath x (s + 1)) 1 T (by rw [length_sbPath]; omega)

private lemma metallic_irrational_and_gt_one {n : ℕ} (hn : 1 ≤ n) :
    let α := ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2
    1 < α ∧ Irrational α ∧ α - (n : ℝ) = α⁻¹ := by
  intro α
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ n) i := fun _ _ ↦ hn
  set t := infEvalInt 0 (fun _ ↦ n)
  have ht_pos : 0 < t := infEvalInt_zero_pos ha
  have ht_rec : t = ((n : ℝ) + t)⁻¹ := by
    simpa [t, gaussBranch_eq_inv] using infEvalInt_zero_eq_gaussBranch ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht_mul : t * ((n : ℝ) + t) = 1 :=
    (congrArg (· * ((n : ℝ) + t)) ht_rec).trans (inv_mul_cancel₀ (by linarith))
  have hsqrt : 2 * t + (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * t + (n : ℝ)),
      show (2 * t + (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 + 4 by nlinarith]
  have hα_eq : α = (n : ℝ) + t := by dsimp [α]; linarith
  have hinf_eq : infEval (fun _ ↦ n) = α := by
    rw [infEval_def, infEvalInt_eq_add (n : ℤ) ha, Int.cast_natCast,
      hα_eq]
  exact ⟨by linarith, hinf_eq ▸ irrational_infEval ha,
    by rw [show α - (n : ℝ) = t by linarith, ht_rec, ← hα_eq]⟩

private lemma sbPath_metallic_true {n : ℕ} {α : ℝ} (hsub : α - (n : ℝ) = α⁻¹) (hα1 : 1 < α) :
    ∀ j ≤ n, sbPath α j = List.replicate j true ∧ sbStep^[j] α = α - (j : ℝ)
  | 0, _ => by simp [sbPath]
  | j + 1, hj => by
    obtain ⟨ihp, ihs⟩ := sbPath_metallic_true hsub hα1 j (by omega)
    have hgt : 1 < α - (j : ℝ) := by
      linarith [inv_pos.mpr (zero_lt_one.trans hα1), (show (j : ℝ) + 1 ≤ n by exact_mod_cast hj)]
    rw [sbPath_add α j 1, ihp, ihs, show sbPath (α - (j : ℝ)) 1 = [true] by
      simp [sbPath, sbHead, hgt], List.replicate_succ', Function.iterate_succ_apply', ihs]
    exact ⟨rfl, by simp [sbStep, hgt]; ring⟩

private lemma sbPath_metallic_false {n : ℕ} {α : ℝ} (hsub : α - (n : ℝ) = α⁻¹) (hα1 : 1 < α) :
    ∀ j ≤ n, sbPath α⁻¹ j = List.replicate j false ∧ sbStep^[j] α⁻¹ = (α - (j : ℝ))⁻¹
  | 0, _ => by simp [sbPath]
  | j + 1, hj => by
    obtain ⟨ihp, ihs⟩ := sbPath_metallic_false hsub hα1 j (by omega)
    have hgt : 1 < α - (j : ℝ) := by
      linarith [inv_pos.mpr (zero_lt_one.trans hα1), (show (j : ℝ) + 1 ≤ n by exact_mod_cast hj)]
    have hnot : ¬ 1 < (α - (j : ℝ))⁻¹ := not_lt.mpr (inv_lt_one_of_one_lt₀ hgt).le
    have hs1 : sbStep (α - (j : ℝ))⁻¹ = (α - ((j + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [sbStep, hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hne0 : α - (j : ℝ) ≠ 0 := by linarith
      rw [show 1 - (α - (j : ℝ))⁻¹ = (α - (j : ℝ) - 1) / (α - (j : ℝ)) by field_simp [hne0],
        div_div_eq_mul_div, inv_mul_cancel₀ hne0, one_div, sub_sub]
    rw [sbPath_add α⁻¹ j 1, ihp, ihs, show sbPath (α - (j : ℝ))⁻¹ 1 = [false] by
      simp [sbPath, sbHead, hnot], List.replicate_succ', Function.iterate_succ_apply', ihs, hs1]
    exact ⟨rfl, rfl⟩

/-- **Quadratic equation for periodic metallic $q$-continued fractions**: for every integer
$n \ge 1$, let $\alpha_n = (n + \sqrt{n^2 + 4}) / 2$ be the $n$-th metallic number and
$S = [\alpha_n]_q \in \mathbb{Z}[\![X]\!]$. Then
$$X S^2 - \bigl((X - 1)(X^n + 1) + X [n]_X\bigr) S - 1 = 0.$$ -/
theorem qRealSeries_metallic_quad_eq {n : ℕ} (hn : 1 ≤ n) :
    let α := ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2
    let S := qRealSeries α
    PowerSeries.X * S ^ 2 -
      ((PowerSeries.X - 1) * (PowerSeries.X ^ n + 1) +
        PowerSeries.X * (polyQInt ℤ n : ℤ⟦X⟧)) * S - 1 = 0 := by
  intro α S
  obtain ⟨hα1, hirr, hsub⟩ := metallic_irrational_and_gt_one hn
  set w₀ := List.replicate n true ++ List.replicate n false
  have hpath_period : ∀ m : ℕ, sbPath α (2 * n + m) = w₀ ++ sbPath α m := fun m ↦ by
    obtain ⟨hp_t, hs_t⟩ := sbPath_metallic_true hsub hα1 n le_rfl
    obtain ⟨hp_f, hs_f⟩ := sbPath_metallic_false hsub hα1 n le_rfl
    rw [hsub] at hs_t; rw [hsub, inv_inv] at hs_f
    have h2n_step : sbStep^[2 * n] α = α := by
      rw [show 2 * n = n + n by omega, Function.iterate_add_apply, hs_t, hs_f]
    have h2n_path : sbPath α (2 * n) = w₀ := by
      rw [show 2 * n = n + n by omega, sbPath_add, hp_t, hs_t, hp_f]
    rw [sbPath_add, h2n_path, h2n_step]
  have hfix : sbMobius (sbMat w₀) S = S := by
    ext s
    set S₁ := sbMobius (sbMat (sbPath α (s + 1))) 1
    obtain ⟨G, hG⟩ := exists_X_pow_mul_of_coeff_eq_zero (F := S - S₁) fun t ht ↦ by
      rw [map_sub, sub_eq_zero]; exact coeff_qRealSeries_eq_of_lt hα1.le hirr ht
    have hsub_mob := sbMobius_sub (isBottomUnitModX_sbMat w₀) S S₁
    rw [hG] at hsub_mob
    have hdiff0 : PowerSeries.coeff s (sbMobius (sbMat w₀) S - sbMobius (sbMat w₀) S₁) = 0 := by
      rw [show sbMobius (sbMat w₀) S - sbMobius (sbMat w₀) S₁ =
          PowerSeries.X ^ (s + 1) * (((sbMat w₀).det : ℤ⟦X⟧) * G *
            Ring.inverse (sbDen (sbMat w₀) S) * Ring.inverse (sbDen (sbMat w₀) S₁)) by
        rw [hsub_mob]; ring]
      exact coeff_X_pow_mul_eq_zero (Nat.lt_succ_self s) _
    have h1 : PowerSeries.coeff s (sbMobius (sbMat w₀) S) =
        PowerSeries.coeff s (sbMobius (sbMat w₀) S₁) := by rw [map_sub] at hdiff0; linarith
    have h2 : sbMobius (sbMat w₀) S₁ = sbMobius (sbMat (sbPath α (2 * n + (s + 1)))) 1 := by
      dsimp only [S₁]
      rw [← sbMobius_mul (isBottomUnitModX_sbMat w₀) (isBottomUnitModX_sbMat _), ← sbMat_append,
        ← hpath_period]
    rw [h1, h2, ← coeff_qRealSeries_eq_of_lt hα1.le hirr (by omega : s < 2 * n + (s + 1))]
  have hclear : S * sbDen (sbMat w₀) S = sbNum (sbMat w₀) S := by
    nth_rw 1 [← hfix]; rw [sbMobius, mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_sbDen (isBottomUnitModX_sbMat w₀) S), mul_one]
  have hw₀_mat : sbMat w₀ = GenContFract.qMatR ^ n * GenContFract.qMatL ^ n := by
    dsimp only [w₀]; rw [sbMat_append, sbMat_replicate_true, sbMat_replicate_false]
  set P : ℤ⟦X⟧ := (polyQInt ℤ n : ℤ⟦X⟧)
  have hden_w₀ : sbDen (sbMat w₀) S = PowerSeries.X * P * S + 1 := by
    rw [sbDen, hw₀_mat, GenContFract.qMatR_pow, GenContFract.qMatL_pow]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, zero_mul, zero_add, one_mul,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_one, P]
  have hnum_w₀ : sbNum (sbMat w₀) S =
      (PowerSeries.X ^ (2 * n) + PowerSeries.X * P ^ 2) * S + P := by
    rw [sbNum, hw₀_mat, GenContFract.qMatR_pow, GenContFract.qMatL_pow]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, mul_zero, mul_one,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_zero, P]
    rw [show 2 * n = n + n by omega, pow_add]; ring
  rw [hden_w₀, hnum_w₀] at hclear
  have hP_sub : P * (PowerSeries.X - 1) = PowerSeries.X ^ n - 1 := by
    have hp : polyQInt ℤ n * (Polynomial.X - 1) = Polynomial.X ^ n - 1 := by
      simpa [polyQInt_def] using qInt_mul_sub_one (Polynomial.X : ℤ[X]) n
    simpa [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one, P] using congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) hp
  have hP_unit : IsUnit P := by
    have hc : ∀ k : ℕ, (polyQInt ℤ (k + 1)).coeff 0 = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [polyQInt_succ, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]; simp
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
      show n = n - 1 + 1 by omega, hc]
    exact isUnit_one
  set Q := PowerSeries.X * S ^ 2 -
    ((PowerSeries.X - 1) * (PowerSeries.X ^ n + 1) + PowerSeries.X * P) * S - 1
  have hPQ : P * Q = 0 := by
    calc
      P * Q = S * (PowerSeries.X * P * S + 1) -
            ((PowerSeries.X ^ (2 * n) + PowerSeries.X * P ^ 2) * S + P) -
            ((P * (PowerSeries.X - 1) - (PowerSeries.X ^ n - 1)) *
              (PowerSeries.X ^ n + 1) * S) +
            (PowerSeries.X ^ (2 * n) - PowerSeries.X ^ n * PowerSeries.X ^ n) * S := by
        dsimp only [Q]; ring
      _ = 0 := by
        rw [hclear, sub_self, hP_sub, sub_self, zero_mul, zero_mul, sub_zero,
          show 2 * n = n + n by omega, pow_add, sub_self, zero_mul, add_zero]
  rw [← one_mul Q, ← Ring.inverse_mul_cancel _ hP_unit, mul_assoc, hPQ, mul_zero]

end RadiusAndMetallic

/-! ### 4. Domain-authentic witnesses -/

section Witnesses

open scoped Polynomial PowerSeries ENNReal NNReal

/-- Rational specialization witness at $r = 3 / 2$: `qRealSeries (3 / 2) = qRatSeries (3 / 2)` and
`qRealRadius (3 / 2) = 1`. -/
private theorem qRealSeries_three_halves_witness :
    qRealSeries ((3 / 2 : ℚ) : ℝ) = qRatSeries (3 / 2) ∧
      qRealRadius ((3 / 2 : ℚ) : ℝ) = 1 := by
  have hr : (1 : ℚ) ≤ 3 / 2 := by norm_num
  have hr1 : (1 : ℚ) < 3 / 2 := by norm_num
  have hlist : GenContFract.regCFList (3 / 2 : ℚ) = [1, 2] :=
    (GenContFract.regCFList_eq_iff hr1).mpr ⟨by decide, by simp, by decide, by norm_num⟩
  have hneg : GenContFract.regToNeg [1, 2] = [2, 2] := rfl
  have hden : GenContFract.qNegCFDen [2, 2] = 1 + Polynomial.X := by
    simp [polyQInt_def, qInt_succ']
  refine ⟨qRealSeries_rat hr, (qRealRadius_rat hr).trans ?_⟩
  rw [qRatRadius_eq_iInf_roots hr1, hlist, hneg, hden]
  refine le_antisymm ((iInf₂_le (-1 : ℂ) (by simp)).trans (by simp)) (le_iInf₂ fun z hz ↦ ?_)
  have hz1 : z = -1 := by
    simp only [map_add, map_one, Polynomial.aeval_X] at hz
    linear_combination hz
  subst hz1; simp

/-- Golden-ratio formal power series witness for $\varphi = (1 + \sqrt{5}) / 2$:
$[\varphi]_q = 1 + 0 \cdot X + X^2 - X^3 + 2 X^4 + O(X^5)$. -/
private theorem qRealSeries_golden_coeff_witness :
    let φ := (1 + Real.sqrt 5) / 2
    PowerSeries.constantCoeff (qRealSeries φ) = 1 ∧
      PowerSeries.coeff 1 (qRealSeries φ) = 0 ∧
      PowerSeries.coeff 2 (qRealSeries φ) = 1 ∧
      PowerSeries.coeff 3 (qRealSeries φ) = -1 ∧
      PowerSeries.coeff 4 (qRealSeries φ) = 2 := by
  intro φ
  have hφ_eq : (((1 : ℕ) : ℝ) + Real.sqrt (((1 : ℕ) : ℝ) ^ 2 + 4)) / 2 = φ := by
    dsimp only [φ]; norm_num
  have hφ_ge : 1 ≤ φ := by
    have h5 : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [φ]; linarith
  set S := qRealSeries φ
  have hc0 : PowerSeries.constantCoeff S = 1 := constantCoeff_qRealSeries hφ_ge
  have hc0' : PowerSeries.coeff 0 S = 1 := by simpa using hc0
  have hquad := qRealSeries_metallic_quad_eq (n := 1) le_rfl
  dsimp only at hquad
  rw [hφ_eq, show qRealSeries φ = S from rfl, polyQInt_one, Polynomial.coe_one,
    mul_one, pow_one] at hquad
  have hrec : S = 1 + PowerSeries.X * S + PowerSeries.X * (PowerSeries.X * S) -
      PowerSeries.X * (S * S) := by
    calc S = (PowerSeries.X * S ^ 2 -
          ((PowerSeries.X - 1) * (PowerSeries.X + 1) + PowerSeries.X) * S - 1) +
          (1 + PowerSeries.X * S + PowerSeries.X * (PowerSeries.X * S) -
            PowerSeries.X * (S * S)) := by ring
      _ = _ := by rw [hquad, zero_add]
  have hsq0 : PowerSeries.coeff 0 (S * S) = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hc0]
  have hc1 : PowerSeries.coeff 1 S = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hrec
    rw [map_sub, map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide),
      zero_add, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hc0', hsq0,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h
    linarith
  have hstep : ∀ k : ℕ, PowerSeries.coeff (k + 2) S =
      PowerSeries.coeff (k + 1) S + PowerSeries.coeff k S - PowerSeries.coeff (k + 1) (S * S) :=
    fun k ↦ by
      have h := congrArg (PowerSeries.coeff ((k + 1) + 1)) hrec
      rw [map_sub, map_add, map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega),
        zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at h
      exact h
  have hsq1 : PowerSeries.coeff 1 (S * S) = 0 := by
    rw [PowerSeries.coeff_mul]; simp [Finset.Nat.antidiagonal_succ, hc0', hc1]
  have hc2 : PowerSeries.coeff 2 S = 1 := by rw [hstep 0, hc1, hc0', hsq1]; norm_num
  have hsq2 : PowerSeries.coeff 2 (S * S) = 2 := by
    rw [PowerSeries.coeff_mul]; simp [Finset.Nat.antidiagonal_succ, hc0', hc1, hc2]
  have hc3 : PowerSeries.coeff 3 S = -1 := by rw [hstep 1, hc2, hc1, hsq2]; norm_num
  have hsq3 : PowerSeries.coeff 3 (S * S) = -2 := by
    rw [PowerSeries.coeff_mul]; simp [Finset.Nat.antidiagonal_succ, hc0', hc1, hc2, hc3]
  have hc4 : PowerSeries.coeff 4 S = 2 := by rw [hstep 2, hc3, hc2, hsq3]; norm_num
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

end Witnesses

end PaperLib.QAnalogue
