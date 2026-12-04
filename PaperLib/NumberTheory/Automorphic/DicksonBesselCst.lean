module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Bessel-Period Constants and Refined Böcherer Formula for Squarefree Level
This module develops the arithmetic and harmonic-analytic foundations of the explicit refined
Böcherer formula for holomorphic genus-two Siegel cusp eigenforms of scalar weight $k \ge 2$ and
squarefree level $N = \prod_{p \mid N} p$, following M. Dickson, A. Pitale, A. Saha, and
R. Schmidt (2020), *Explicit refinements of Böcherer's conjecture for Siegel modular forms of
squarefree level*, J. Math. Soc. Japan **72**, 251–301, Theorem 1.12 and Section 3 (Theorem 3.5):
1. Half-integral binary quadratic matrices $T$, Sylvester positive-definiteness $4 a c - b^2 = D$,
   $\mathrm{GL}_2(\mathbb{Z})$ congruence $g^t T g$, content, fundamental discriminants, and
   root-of-unity counts $w(-D) \in \{2, 4, 6\}$.
2. Genus-two Bessel subgroup $R_T = T_T N_T \subset \mathrm{GSp}_4$, trace character invariance,
   class-group Bessel periods $R(\Phi, K, \Lambda)$, orthogonality, inversion, and Parseval's law.
3. Archimedean constants $2^{2 k - 4} c_k > 0$, squarefree Iwahori-ramified local factors
   $(1 + p^{-1})^{-1} J_p(D_K, \Lambda_p)$, and local sign obstructions.
4. Closed ground realizations ($k = 10, 12, 20$, $D = 3, 4, 7, 8, 20$, $N = 2, 3, 6$) and
   arithmetic `sharpness_*` counterexamples.
-/

@[expose] public section

namespace NumberTheory.Automorphic.DicksonBesselCst

open scoped BigOperators ComplexConjugate
private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun | 0 => h0 | 1 => h1
private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext (fin2_forall (fin2_forall h00 h01) (fin2_forall h10 h11))
private theorem sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ i : Fin 2, f i) = f 0 + f 1 := Fin.sum_univ_two f

/-! ### 1. Half-Integral Binary Quadratic Matrices, Discriminants, and Roots of Unity -/

section HalfIntegralBinaryQuadratics

/-- Symmetric half-integral $2 \times 2$ matrix with entries $(a, b/2, c)$ over $\mathbb{Z}$. -/
structure BinQuadForm where
  /-- Upper-left diagonal coefficient $a \in \mathbb{Z}$. -/
  a : ℤ
  /-- Doubled off-diagonal coefficient $b \in \mathbb{Z}$ representing entry $b / 2$. -/
  b : ℤ
  /-- Lower-right diagonal coefficient $c \in \mathbb{Z}$. -/
  c : ℤ
/-- Canonical Gaussian identity matrix $I_2$ of discriminant $-4$ on `BinQuadForm`. -/
scoped instance instInhabitedQuad : Inhabited BinQuadForm := ⟨⟨1, 0, 1⟩⟩
private theorem quad_ext {T1 T2 : BinQuadForm} (ha : T1.a = T2.a) (hb : T1.b = T2.b)
    (hc : T1.c = T2.c) : T1 = T2 := by
  cases T1
  cases T2
  simp only [BinQuadForm.mk.injEq]
  exact ⟨ha, hb, hc⟩
/-- Rational symmetric $2 \times 2$ matrix realization in $M_2(\mathbb{Q})$. -/
def toRatMatrix (T : BinQuadForm) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(T.a : ℚ), (T.b : ℚ) / 2], ![(T.b : ℚ) / 2, (T.c : ℚ)]]
/-- Real symmetric $2 \times 2$ matrix realization in $M_2(\mathbb{R})$. -/
noncomputable def toRealMatrix (T : BinQuadForm) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(T.a : ℝ), (T.b : ℝ) / 2], ![(T.b : ℝ) / 2, (T.c : ℝ)]]
/-- Symmetry `(toRatMatrix T)ᵀ = toRatMatrix T` of the rational half-integral matrix. -/
@[scoped simp] theorem toRatMatrix_transpose (T : BinQuadForm) :
    (toRatMatrix T).transpose = toRatMatrix T := mat2_ext rfl rfl rfl rfl
/-- Real symmetry, trace $\mathrm{tr}(T) = a + c$, and determinant $\det T = (4 a c - b^2) / 4$. -/
theorem trace_and_det_toMatrix (T : BinQuadForm) :
    (toRealMatrix T).transpose = toRealMatrix T ∧
      Matrix.trace (toRatMatrix T) = (T.a : ℚ) + (T.c : ℚ) ∧
      (toRatMatrix T).det = ((4 * T.a * T.c - T.b ^ 2 : ℤ) : ℚ) / 4 ∧
      (toRealMatrix T).det = ((4 * T.a * T.c - T.b ^ 2 : ℤ) : ℝ) / 4 := by
  refine ⟨mat2_ext rfl rfl rfl rfl, by simp [Matrix.trace, toRatMatrix], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    dsimp [toRatMatrix]
    push_cast
    ring
  · rw [Matrix.det_fin_two]
    dsimp [toRealMatrix]
    push_cast
    ring
/-- Associated integral binary quadratic form $Q_T(x, y) = a x^2 + b x y + c y^2$. -/
def evalQuad (T : BinQuadForm) (x y : ℤ) : ℤ := T.a * x ^ 2 + T.b * x * y + T.c * y ^ 2
/-- Origin vanishing $Q_T(0, 0) = 0$ of `evalQuad`. -/
@[scoped simp]
theorem evalQuad_zero_zero (T : BinQuadForm) : evalQuad T 0 0 = 0 := by simp [evalQuad]
/-- Sign-inversion evenness $Q_T(-x, -y) = Q_T(x, y)$ and rational bilinear matrix identity. -/
theorem evalQuad_neg_and_bilinear (T : BinQuadForm) (x y : ℤ) :
    evalQuad T (-x) (-y) = evalQuad T x y ∧
      (x : ℚ) * ((x : ℚ) * toRatMatrix T 0 0 + (y : ℚ) * toRatMatrix T 0 1) +
        (y : ℚ) * ((x : ℚ) * toRatMatrix T 1 0 + (y : ℚ) * toRatMatrix T 1 1) =
        (evalQuad T x y : ℚ) := by
  unfold evalQuad toRatMatrix
  refine ⟨by ring, ?_⟩
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
/-- Binary quadratic discriminant $\Delta(T) = b^2 - 4 a c \in \mathbb{Z}$. -/
def quadDisc (T : BinQuadForm) : ℤ := T.b ^ 2 - 4 * T.a * T.c
/-- Negated positive discriminant $D(T) = 4 a c - b^2 = -\Delta(T) \in \mathbb{Z}$. -/
def posDisc (T : BinQuadForm) : ℤ := 4 * T.a * T.c - T.b ^ 2
/-- Opposite sign relation `posDisc T = -quadDisc T`. -/
@[scoped simp] theorem posDisc_eq_neg_quadDisc (T : BinQuadForm) : posDisc T = -quadDisc T := by
  unfold posDisc quadDisc
  ring
/-- Sylvester leading-minor and discriminant positivity condition $a > 0$ and $4 a c - b^2 > 0$. -/
def IsPosQuad (T : BinQuadForm) : Prop := 0 < T.a ∧ 0 < posDisc T
/-- Completing-the-square identity $4 a Q_T(x, y) = (2 a x + b y)^2 + (4 a c - b^2) y^2$. -/
theorem four_a_mul_evalQuad (T : BinQuadForm) (x y : ℤ) :
    4 * T.a * evalQuad T x y = (2 * T.a * x + T.b * y) ^ 2 + posDisc T * y ^ 2 := by
  unfold evalQuad posDisc
  ring
/-- Positive-definiteness implies $0 < c$ and $0 < Q_T(x, y)$ for every $(x, y) \neq (0, 0)$. -/
theorem evalQuad_pos_of_isPosDefQuad {T : BinQuadForm} (hT : IsPosQuad T)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < T.c ∧ 0 < evalQuad T x y := by
  rcases hT with ⟨ha, hD⟩
  have hc : 0 < T.c := by nlinarith [sq_nonneg T.b, show 0 < 4 * T.a * T.c - T.b ^ 2 from hD]
  have hpos4 : 0 < 4 * T.a * evalQuad T x y := by
    rw [four_a_mul_evalQuad]
    by_cases hy : y = 0
    · subst hy
      rcases hxy with hx | hy0
      · have h2ax : 2 * T.a * x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hx
        linarith [sq_pos_of_ne_zero h2ax]
      · exact False.elim (hy0 rfl)
    · linarith [mul_pos hD (sq_pos_of_ne_zero hy), sq_nonneg (2 * T.a * x + T.b * y)]
  exact ⟨hc, by nlinarith⟩
/-- Sylvester equivalence: `IsPosQuad T` holds iff $Q_T(x, y) > 0$ for $(x, y) \neq (0, 0)$. -/
theorem isPosDefQuad_iff_forall_evalQuad_pos (T : BinQuadForm) :
    IsPosQuad T ↔ ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < evalQuad T x y := by
  refine ⟨fun hT x y hxy ↦ (evalQuad_pos_of_isPosDefQuad hT hxy).2, fun hall ↦ ?_⟩
  have ha1 : 0 < evalQuad T 1 0 := hall 1 0 (Or.inl one_ne_zero)
  have ha : 0 < T.a := by linarith [show evalQuad T 1 0 = T.a by simp [evalQuad]]
  have h2a_ne : 2 * T.a ≠ 0 := mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) ha.ne'
  have hmul_pos : 0 < 4 * T.a * evalQuad T (-T.b) (2 * T.a) :=
    mul_pos (by linarith) (hall (-T.b) (2 * T.a) (Or.inr h2a_ne))
  rw [four_a_mul_evalQuad, show 2 * T.a * (-T.b) + T.b * (2 * T.a) = 0 by ring] at hmul_pos
  have ha2 : 0 < (2 * T.a) ^ 2 := sq_pos_of_ne_zero h2a_ne
  exact ⟨ha, by nlinarith⟩
/-- Integral content $\mathrm{cont}(T) = \gcd(|a|, |b|, |c|) \in \mathbb{N}$. -/
def quadContent (T : BinQuadForm) : ℕ := Nat.gcd (Nat.gcd T.a.natAbs T.b.natAbs) T.c.natAbs
/-- Primitivity predicate $\gcd(|a|, |b|, |c|) = 1$ on half-integral binary quadratic matrices. -/
def IsPrimitiveQuad (T : BinQuadForm) : Prop := quadContent T = 1
/-- Scalar multiple $m T$ of a half-integral binary quadratic matrix. -/
def scaleQuad (m : ℤ) (T : BinQuadForm) : BinQuadForm := ⟨m * T.a, m * T.b, m * T.c⟩
/-- Discriminant and content homogeneity under integer scaling `scaleQuad m T`. -/
theorem scaleQuad_disc_and_content (m : ℤ) (T : BinQuadForm) :
    quadDisc (scaleQuad m T) = m ^ 2 * quadDisc T ∧ posDisc (scaleQuad m T) = m ^ 2 * posDisc T ∧
      quadContent (scaleQuad m T) = m.natAbs * quadContent T := by
  unfold quadDisc posDisc quadContent scaleQuad
  refine ⟨by ring, by ring, ?_⟩
  dsimp only
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
/-- Congruence action $g^t T g$ of an integral matrix $g \in M_2(\mathbb{Z})$. -/
def congQuad (g : Matrix (Fin 2) (Fin 2) ℤ) (T : BinQuadForm) : BinQuadForm where
  a := T.a * (g 0 0) ^ 2 + T.b * (g 0 0) * (g 1 0) + T.c * (g 1 0) ^ 2
  b := 2 * T.a * (g 0 0) * (g 0 1) + T.b * ((g 0 0) * (g 1 1) + (g 0 1) * (g 1 0)) +
      2 * T.c * (g 1 0) * (g 1 1)
  c := T.a * (g 0 1) ^ 2 + T.b * (g 0 1) * (g 1 1) + T.c * (g 1 1) ^ 2
private theorem congQuad_scalar_sign {s : ℤ} (hs : s ^ 2 = 1) (g : Matrix (Fin 2) (Fin 2) ℤ)
    (h00 : g 0 0 = s) (h01 : g 0 1 = 0) (h10 : g 1 0 = 0) (h11 : g 1 1 = s)
    (T : BinQuadForm) : congQuad g T = T := by
  dsimp only [congQuad]
  rw [h00, h01, h10, h11]
  exact quad_ext (by linear_combination T.a * hs) (by linear_combination T.b * hs)
    (by linear_combination T.c * hs)
/-- Identity matrix acts trivially under `congQuad`. -/
@[scoped simp] theorem congQuad_one (T : BinQuadForm) :
    congQuad (1 : Matrix (Fin 2) (Fin 2) ℤ) T = T :=
  congQuad_scalar_sign (by norm_num) 1 rfl rfl rfl rfl T
/-- Central $-I_2$ invariance, contravariant composition, and matrix compatibility of `congQuad`. -/
theorem congQuad_mul_and_toRatMatrix (g h : Matrix (Fin 2) (Fin 2) ℤ) (T : BinQuadForm) :
    congQuad (-1 : Matrix (Fin 2) (Fin 2) ℤ) T = T ∧
      congQuad (g * h) T = congQuad h (congQuad g T) ∧ toRatMatrix (congQuad g T) =
        (g.map Int.cast).transpose * toRatMatrix T * g.map Int.cast := by
  refine ⟨congQuad_scalar_sign (by norm_num) (-1) rfl rfl rfl rfl T, ?_, mat2_ext ?_ ?_ ?_ ?_⟩
  · simp only [congQuad, Matrix.mul_apply, sum_fin2]
    exact quad_ext (by ring) (by ring) (by ring)
  all_goals
    simp only [toRatMatrix, congQuad, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.of_apply, sum_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
/-- Change-of-variables and discriminant law $\Delta(g^t T g) = (\det g)^2 \Delta(T)$. -/
theorem evalQuad_and_disc_congQuad (g : Matrix (Fin 2) (Fin 2) ℤ) (T : BinQuadForm) (x y : ℤ) :
    evalQuad (congQuad g T) x y =
        evalQuad T ((g 0 0) * x + (g 0 1) * y) ((g 1 0) * x + (g 1 1) * y) ∧
      quadDisc (congQuad g T) = g.det ^ 2 * quadDisc T ∧
      posDisc (congQuad g T) = g.det ^ 2 * posDisc T := by
  rw [Matrix.det_fin_two]
  unfold evalQuad quadDisc posDisc congQuad
  exact ⟨by ring, by ring, by ring⟩
/-- Non-singular integral congruence ($\det g \neq 0$) preserves `IsPosQuad`. -/
theorem isPosDefQuad_congQuad_of_det_ne_zero {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det ≠ 0)
    {T : BinQuadForm} (hT : IsPosQuad T) : IsPosQuad (congQuad g T) := by
  refine ⟨?_, ?_⟩
  · have hcol : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hg
      rw [Matrix.det_fin_two, hboth.1, hboth.2]
      ring
    exact (evalQuad_pos_of_isPosDefQuad hT hcol).2
  · rw [(evalQuad_and_disc_congQuad g T 0 0).2.2]
    exact mul_pos (sq_pos_of_ne_zero hg) hT.2
private theorem dvd_lin3 {d a b c x y z : ℤ} (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) :
    d ∣ a * x + b * y + c * z :=
  dvd_add (dvd_add (ha.mul_right x) (hb.mul_right y)) (hc.mul_right z)
private theorem content_dvd_congQuad (g : Matrix (Fin 2) (Fin 2) ℤ) (T : BinQuadForm) :
    quadContent T ∣ quadContent (congQuad g T) := by
  set d : ℤ := (quadContent T : ℤ)
  have hda : d ∣ T.a := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hdb : d ∣ T.b := Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hdc : d ∣ T.c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have ha' : d ∣ (congQuad g T).a := by
    dsimp [congQuad]
    rw [mul_assoc T.b]
    exact dvd_lin3 hda hdb hdc
  have hb' : d ∣ (congQuad g T).b := by
    dsimp [congQuad]
    rw [show 2 * T.a * (g 0 0) * (g 0 1) = T.a * (2 * (g 0 0) * (g 0 1)) by ring,
      show 2 * T.c * (g 1 0) * (g 1 1) = T.c * (2 * (g 1 0) * (g 1 1)) by ring]
    exact dvd_lin3 hda hdb hdc
  have hc' : d ∣ (congQuad g T).c := by
    dsimp [congQuad]
    rw [mul_assoc T.b]
    exact dvd_lin3 hda hdb hdc
  exact Nat.dvd_gcd
    (Nat.dvd_gcd (Int.natCast_dvd.mp ha') (Int.natCast_dvd.mp hb')) (Int.natCast_dvd.mp hc')
/-- Exact $\mathrm{GL}_2(\mathbb{Z})$ invariance of `posDisc`, `quadDisc`, and `quadContent`. -/
theorem disc_and_content_congQuad_of_det_unit {g : Matrix (Fin 2) (Fin 2) ℤ}
    (hg : g.det = 1 ∨ g.det = -1) (T : BinQuadForm) :
    posDisc (congQuad g T) = posDisc T ∧ quadDisc (congQuad g T) = quadDisc T ∧
      quadContent (congQuad g T) = quadContent T ∧
      (IsPrimitiveQuad (congQuad g T) ↔ IsPrimitiveQuad T) := by
  have hsq : g.det * g.det = 1 := hg.elim (fun h ↦ by norm_num [h]) (fun h ↦ by norm_num [h])
  have hdisc := (evalQuad_and_disc_congQuad g T 0 0).2
  rw [sq, hsq, one_mul, one_mul] at hdisc
  let ginv : Matrix (Fin 2) (Fin 2) ℤ := g.det • Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]]
  have hdet : g.det = (g 0 0) * (g 1 1) - (g 0 1) * (g 1 0) := Matrix.det_fin_two g
  have hmul : g * ginv = 1 := by
    refine mat2_ext ?_ ?_ ?_ ?_
    all_goals simp only [ginv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, sum_fin2,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true]
    · linear_combination -g.det * hdet + hsq
    · ring
    · ring
    · linear_combination -g.det * hdet + hsq
  have hd2 := content_dvd_congQuad ginv (congQuad g T)
  rw [← (congQuad_mul_and_toRatMatrix g ginv T).2.1, hmul, congQuad_one] at hd2
  have heq : quadContent (congQuad g T) = quadContent T :=
    Nat.dvd_antisymm hd2 (content_dvd_congQuad g T)
  exact ⟨hdisc.2, hdisc.1, heq, by simp only [IsPrimitiveQuad, heq]⟩
/-- Stickelberger condition on $D = |D_K| > 0$ for a fundamental discriminant $-D < 0$. -/
def IsImagDisc (D : ℕ) : Prop := 0 < D ∧ ((D % 4 = 3 ∧ Squarefree D) ∨
    (D % 4 = 0 ∧ Squarefree (D / 4) ∧ (D / 4 % 4 = 1 ∨ D / 4 % 4 = 2)))
/-- Principal half-integral binary quadratic matrix of discriminant $-D$. -/
def principalQuad (D : ℕ) : BinQuadForm :=
  if D % 4 = 3 then ⟨1, 1, ((D : ℤ) + 1) / 4⟩ else ⟨1, 0, (D : ℤ) / 4⟩
/-- Every `IsImagDisc D` has $3 \le D$, realized primitively by `principalQuad D`. -/
theorem principalQuad_realizes_fundImagDisc {D : ℕ} (hD : IsImagDisc D) :
    3 ≤ D ∧ posDisc (principalQuad D) = (D : ℤ) ∧
      IsPosQuad (principalQuad D) ∧ IsPrimitiveQuad (principalQuad D) := by
  have hpos : 0 < (D : ℤ) := Nat.cast_pos.mpr hD.1
  rcases hD.2 with ⟨hm3, _⟩ | ⟨hm0, _, _⟩
  · have hdiv : 4 * (((D : ℤ) + 1) / 4) = (D : ℤ) + 1 := by omega
    have hp : posDisc (principalQuad D) = (D : ℤ) := by
      simp only [principalQuad, hm3, ↓reduceIte, posDisc]
      linarith
    exact ⟨by omega, hp, ⟨by simp [principalQuad, hm3], hp.symm ▸ hpos⟩,
      by simp [IsPrimitiveQuad, quadContent, principalQuad, hm3]⟩
  · have hne3 : D % 4 ≠ 3 := by omega
    have hdiv : 4 * ((D : ℤ) / 4) = (D : ℤ) := by omega
    have hp : posDisc (principalQuad D) = (D : ℤ) := by
      simp only [principalQuad, hne3, ↓reduceIte, posDisc]
      linarith
    exact ⟨by omega, hp, ⟨by simp [principalQuad, hne3], hp.symm ▸ hpos⟩,
      by simp [IsPrimitiveQuad, quadContent, principalQuad, hne3]⟩
/-- Number of roots of unity $w(-D) = |\mathcal{O}_K^\times| \in \{2, 4, 6\}$ in $K$. -/
def unitRootCount (D : ℕ) : ℕ := if D = 3 then 6 else if D = 4 then 4 else 2
/-- Eisenstein root-of-unity count $w(-3) = 6$ for $\mathbb{Q}(\sqrt{-3})$. -/
@[scoped simp] theorem unitRootCount_three : unitRootCount 3 = 6 := rfl
/-- Generic value $w(-D) = 2$ for $D > 4$, $\{2, 4, 6\}$ range, evenness, and positivity. -/
theorem unitRootCount_properties (D : ℕ) :
    (4 < D → unitRootCount D = 2) ∧
      (unitRootCount D = 2 ∨ unitRootCount D = 4 ∨ unitRootCount D = 6) ∧
      2 ∣ unitRootCount D ∧ 0 < unitRootCount D := by
  unfold unitRootCount
  split_ifs
  · exact ⟨fun h ↦ by omega, Or.inr (Or.inr rfl), ⟨3, rfl⟩, by omega⟩
  · exact ⟨fun h ↦ by omega, Or.inr (Or.inl rfl), ⟨2, rfl⟩, by omega⟩
  · exact ⟨fun _ ↦ rfl, Or.inl rfl, ⟨1, rfl⟩, by omega⟩
/-- For `IsImagDisc D` and $4 < D$, $Q_{\mathrm{prin}}(x, y) = 1$ iff $(x, y) = (\pm 1, 0)$. -/
theorem evalQuad_principalQuad_eq_one_iff_of_gt_four {D : ℕ} (hD : IsImagDisc D) (hgt : 4 < D)
    (x y : ℤ) : evalQuad (principalQuad D) x y = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) := by
  have hprin := (principalQuad_realizes_fundImagDisc hD).2
  have ha1 : (principalQuad D).a = 1 := by
    by_cases h3 : D % 4 = 3
    · simp [principalQuad, h3]
    · simp [principalQuad, h3]
  refine ⟨fun heq ↦ ?_, fun hsol ↦ ?_⟩
  · have hid := four_a_mul_evalQuad (principalQuad D) x y
    rw [ha1, heq, hprin.1] at hid
    have hy0 : y = 0 := by
      by_contra hny
      have hy2 : 1 ≤ y ^ 2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hny)
      have hD5 : (5 : ℤ) ≤ (D : ℤ) := by omega
      nlinarith [sq_nonneg (2 * x + (principalQuad D).b * y)]
    subst hy0
    dsimp [evalQuad] at heq
    rw [ha1] at heq
    rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rcases hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [evalQuad, ha1]
    · simp [evalQuad, ha1]

end HalfIntegralBinaryQuadratics

/-! ### 2. Bessel Subgroup $R_T = T_T N_T \subset \mathrm{GSp}_4$ and Class-Group Periods -/

section BesselSubgroupAndClassPeriods

/-- Transposed adjugate (cofactor) matrix $\mathrm{cof}(g)$ of a $2 \times 2$ matrix $g$. -/
def cofactor2 {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![g 1 1, -g 1 0], ![-g 0 1, g 0 0]]
private theorem cofactor2_mul_left {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    g.transpose * cofactor2 g = g.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hdet : g.det = (g 0 0) * (g 1 1) - (g 0 1) * (g 1 0) := Matrix.det_fin_two g
  refine mat2_ext ?_ ?_ ?_ ?_
  all_goals
    simp only [cofactor2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, sum_fin2, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
      not_false_eq_true, mul_zero, mul_one, hdet]
    ring
private theorem cofactor2_mul_diag {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    g.transpose * cofactor2 g = g.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (cofactor2 g).transpose * g = g.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      g * (cofactor2 g).transpose = g.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      cofactor2 g * g.transpose = g.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h1 := cofactor2_mul_left g
  have h2 : (cofactor2 g).transpose * g = g.det • 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h1
  have hct : cofactor2 g.transpose = (cofactor2 g).transpose := mat2_ext rfl rfl rfl rfl
  have h3 : g * (cofactor2 g).transpose = g.det • 1 := by
    simpa [hct, Matrix.det_transpose] using cofactor2_mul_left g.transpose
  have h4 : cofactor2 g * g.transpose = g.det • 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h3
  exact ⟨h1, h2, h3, h4⟩
/-- Cofactor identity $g^t\,\mathrm{cof}(g) = (\det g) I_2$ and multiplicativity of `cofactor2`. -/
theorem cofactor2_identities {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    g.transpose * cofactor2 g = g.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (cofactor2 g).transpose * g = g.det • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      cofactor2 (g * h) = cofactor2 g * cofactor2 h := by
  have hd := cofactor2_mul_diag g
  refine ⟨hd.1, hd.2.1, mat2_ext ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [cofactor2, Matrix.mul_apply, Matrix.of_apply, sum_fin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
/-- Genus-two standard $4 \times 4$ block symplectic matrix $J_2$. -/
def sympJ4 {R : Type*} [CommRing R] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Skew-symmetry $J_2^t = -J_2$ and complex-structure square $J_2^2 = -I_4$ of `sympJ4`. -/
@[scoped simp] theorem sympJ4_transpose_and_sq {R : Type*} [CommRing R] :
    (sympJ4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).transpose = -sympJ4 ∧
      (sympJ4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) * sympJ4 = -1 := by
  refine ⟨by simp [sympJ4, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg], ?_⟩
  unfold sympJ4
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp
/-- Symplectic similitude relation $M^t J_2 M = \mu J_2$ defining $\mathrm{GSp}_4(R)$. -/
def IsSympSimil4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (μ : R) : Prop :=
  M.transpose * sympJ4 * M = μ • sympJ4
/-- Siegel unipotent radical embedding $u(X) \in \mathrm{GSp}_4(R)$ for $X \in M_2(R)$. -/
def siegelUnip {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks 1 X 0 1
/-- Unipotent embedding sends $0$ to the $4 \times 4$ identity matrix. -/
@[scoped simp] theorem siegelUnip_zero {R : Type*} [CommRing R] :
    siegelUnip (0 : Matrix (Fin 2) (Fin 2) R) = 1 := by simp [siegelUnip]
/-- Additive homomorphism law and $\mathrm{Sp}_4$ membership of `siegelUnip` when $X^t = X$. -/
theorem siegelUnip_add_and_symp {R : Type*} [CommRing R]
    {X : Matrix (Fin 2) (Fin 2) R} (hX : X.transpose = X) (Y : Matrix (Fin 2) (Fin 2) R) :
    siegelUnip (X + Y) = siegelUnip X * siegelUnip Y ∧ IsSympSimil4 (siegelUnip X) 1 := by
  refine ⟨by simp [siegelUnip, Matrix.fromBlocks_multiply, add_comm], ?_⟩
  unfold IsSympSimil4 siegelUnip sympJ4
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hX]
/-- Siegel Levi embedding $\iota_{\mathrm{Levi}}(g) = \mathrm{diag}(g, \mathrm{cof}(g))$. -/
def siegelLevi {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks g 0 0 (cofactor2 g)
/-- Identity preservation, multiplicativity, and $\mathrm{GSp}_4$ similitude of `siegelLevi`. -/
theorem siegelLevi_mul_and_symp {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    siegelLevi (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      siegelLevi (g * h) = siegelLevi g * siegelLevi h ∧ IsSympSimil4 (siegelLevi g) g.det := by
  have hc1 : cofactor2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 :=
    mat2_ext rfl (by simp [cofactor2]) (by simp [cofactor2]) rfl
  have hcof := cofactor2_identities g h
  refine ⟨by simp [siegelLevi, hc1], by simp [siegelLevi, Matrix.fromBlocks_multiply, hcof.2.2], ?_⟩
  unfold IsSympSimil4 siegelLevi sympJ4
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul]
  simp [hcof.1, hcof.2.1]
/-- Orthogonal-similitude torus stabilizer predicate $g \in T_T(\mathbb{Q})$. -/
def IsTorusStabilizer (T : BinQuadForm) (g : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  g.det ≠ 0 ∧ g.transpose * toRatMatrix T * g = g.det • toRatMatrix T
/-- Explicit quadratic-field matrix embedding $h_T(x, y) \in M_2(\mathbb{Q})$ generating $T_T$. -/
def torusGenQuad (T : BinQuadForm) (x y : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![x + (T.b : ℚ) / 2 * y, (T.c : ℚ) * y], ![-(T.a : ℚ) * y, x - (T.b : ℚ) / 2 * y]]
/-- Norm-determinant formula, quadratic product, and stabilization of `torusGenQuad`. -/
theorem torusGenQuad_algebra_and_stabilizer (T : BinQuadForm) (x1 y1 x2 y2 : ℚ) :
    (torusGenQuad T x1 y1).det = x1 ^ 2 + (posDisc T : ℚ) / 4 * y1 ^ 2 ∧
      torusGenQuad T x1 y1 * torusGenQuad T x2 y2 =
        torusGenQuad T (x1 * x2 - (posDisc T : ℚ) / 4 * y1 * y2) (x1 * y2 + y1 * x2) ∧
      (torusGenQuad T x1 y1).transpose * toRatMatrix T * torusGenQuad T x1 y1 =
        (torusGenQuad T x1 y1).det • toRatMatrix T := by
  have hd : (torusGenQuad T x1 y1).det = x1 ^ 2 + (posDisc T : ℚ) / 4 * y1 ^ 2 := by
    rw [Matrix.det_fin_two]
    dsimp [torusGenQuad, posDisc]
    push_cast
    ring
  refine ⟨hd, ?_, ?_⟩
  · refine mat2_ext ?_ ?_ ?_ ?_
    all_goals
      simp only [torusGenQuad, posDisc, Matrix.mul_apply, Matrix.of_apply, sum_fin2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      ring
  · rw [hd]
    refine mat2_ext ?_ ?_ ?_ ?_
    all_goals
      simp only [torusGenQuad, toRatMatrix, posDisc, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, sum_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
/-- Nonzero $(x, y) \in \mathbb{Q}^2$ yields $h_T(x, y) \in T_T$ under `IsPosQuad T`. -/
theorem isTorusStabilizer_torusGenQuad {T : BinQuadForm} (hT : IsPosQuad T)
    {x y : ℚ} (hxy : x ≠ 0 ∨ y ≠ 0) : IsTorusStabilizer T (torusGenQuad T x y) := by
  have halg := torusGenQuad_algebra_and_stabilizer T x y 0 0
  refine ⟨?_, halg.2.2⟩
  rw [halg.1]
  have hDpos : (0 : ℚ) < (posDisc T : ℚ) / 4 := div_pos (Int.cast_pos.mpr hT.2) (by norm_num)
  have hpos : 0 < x ^ 2 + (posDisc T : ℚ) / 4 * y ^ 2 := by
    by_cases hy : y = 0
    · subst hy
      rcases hxy with hx | hy0
      · linarith [sq_pos_of_ne_zero hx]
      · exact False.elim (hy0 rfl)
    · linarith [mul_pos hDpos (sq_pos_of_ne_zero hy), sq_nonneg x]
  exact hpos.ne'
/-- Factored element $(t, X)$ of the Bessel subgroup $R_T = T_T \ltimes N_T$. -/
structure BesselGroupElem (R : Type*) where
  /-- Torus component $t \in M_2(R)$ embedded via `siegelLevi`. -/
  torusMat : Matrix (Fin 2) (Fin 2) R
  /-- Unipotent component $X \in M_2(R)$ embedded via `siegelUnip`. -/
  unipMat : Matrix (Fin 2) (Fin 2) R
/-- Canonical identity basepoint $(I_2, 0)$ on `BesselGroupElem ℚ`. -/
scoped instance instInhabitedBessel : Inhabited (BesselGroupElem ℚ) := ⟨⟨1, 0⟩⟩
/-- Concrete $4 \times 4$ matrix $\iota_{\mathrm{Levi}}(t)\, u(X)$ on `Fin 2 ⊕ Fin 2`. -/
def toSympMat {R : Type*} [CommRing R] (r : BesselGroupElem R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := siegelLevi r.torusMat * siegelUnip r.unipMat
/-- Membership predicate $(t, X) \in R_T(\mathbb{Q})$: $t \in T_T(\mathbb{Q})$ and $X^t = X$. -/
def IsBesselMem (T : BinQuadForm) (r : BesselGroupElem ℚ) : Prop :=
  IsTorusStabilizer T r.torusMat ∧ r.unipMat.transpose = r.unipMat
/-- Every $r \in R_T(\mathbb{Q})$ satisfies `IsSympSimil4 (toSympMat r) r.torusMat.det`. -/
theorem isSympSimil4_toBesselGSp4 {T : BinQuadForm} {r : BesselGroupElem ℚ}
    (hr : IsBesselMem T r) : IsSympSimil4 (toSympMat r) r.torusMat.det := by
  have hL := (siegelLevi_mul_and_symp r.torusMat 1).2.2
  have hU := (siegelUnip_add_and_symp hr.2 0).2
  unfold IsSympSimil4 toSympMat at *
  rw [Matrix.transpose_mul]
  calc (siegelUnip r.unipMat).transpose * (siegelLevi r.torusMat).transpose * sympJ4 *
        (siegelLevi r.torusMat * siegelUnip r.unipMat)
      = (siegelUnip r.unipMat).transpose *
          ((siegelLevi r.torusMat).transpose * sympJ4 * siegelLevi r.torusMat) *
          siegelUnip r.unipMat := by simp only [Matrix.mul_assoc]
    _ = r.torusMat.det • ((siegelUnip r.unipMat).transpose * sympJ4 * siegelUnip r.unipMat) := by
          rw [hL, Matrix.mul_smul, Matrix.smul_mul]
    _ = r.torusMat.det • sympJ4 := by rw [hU, one_smul]
/-- Right Levi conjugation action $X \mapsto (\det g)^{-1} \mathrm{cof}(g)^t X \mathrm{cof}(g)$. -/
def conjTorusUnip (g X : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if g.det ≠ 0 then (g.det)⁻¹ • ((cofactor2 g).transpose * X * cofactor2 g) else X
/-- Semidirect product multiplication $(t_1, X_1) \star (t_2, X_2)$ on $R_T = T_T \ltimes N_T$. -/
def besselSemidirectMul (r1 r2 : BesselGroupElem ℚ) : BesselGroupElem ℚ :=
  ⟨r1.torusMat * r2.torusMat, conjTorusUnip r2.torusMat r1.unipMat + r2.unipMat⟩
/-- Matrix homomorphism compatibility of `toSympMat` with `besselSemidirectMul`. -/
theorem toBesselGSp4_semidirectMul (r1 r2 : BesselGroupElem ℚ) (hd2 : r2.torusMat.det ≠ 0) :
    toSympMat (besselSemidirectMul r1 r2) = toSympMat r1 * toSympMat r2 := by
  have hcof12 := (cofactor2_identities r1.torusMat r2.torusMat).2.2
  have hadj2 := (cofactor2_mul_diag r2.torusMat).2.2.1
  have hkey : r2.torusMat * conjTorusUnip r2.torusMat r1.unipMat =
      r1.unipMat * cofactor2 r2.torusMat := by
    simp only [conjTorusUnip, ne_eq, hd2, not_false_eq_true, ↓reduceIte, Matrix.mul_smul]
    rw [← Matrix.mul_assoc r2.torusMat, ← Matrix.mul_assoc r2.torusMat, hadj2,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hd2]
  have hblk : (r1.torusMat * r2.torusMat) * (conjTorusUnip r2.torusMat r1.unipMat + r2.unipMat) =
      r1.torusMat * (r2.torusMat * r2.unipMat) +
        r1.torusMat * r1.unipMat * cofactor2 r2.torusMat := by
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    rw [hkey, add_comm]
  unfold toSympMat besselSemidirectMul siegelLevi siegelUnip
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, hcof12, hblk]
/-- Rational trace pairing $\mathrm{tr}(T X) \in \mathbb{Q}$ on $N_T$. -/
def besselTracePairing (T : BinQuadForm) (X : Matrix (Fin 2) (Fin 2) ℚ) : ℚ :=
  Matrix.trace (toRatMatrix T * X)
/-- Additive character $\theta_T(X) = \psi(\mathrm{tr}(T X))$ on $N_T(\mathbb{Q})$. -/
noncomputable def thetaTraceChar (ψ : AddChar ℚ ℂ) (T : BinQuadForm)
    (X : Matrix (Fin 2) (Fin 2) ℚ) : ℂ := ψ (besselTracePairing T X)
/-- Exact $T_T$-conjugation invariance of $\mathrm{tr}(T X)$ and character $\theta_T$ on $N_T$. -/
theorem besselTracePairing_and_theta_invariant {T : BinQuadForm}
    {g : Matrix (Fin 2) (Fin 2) ℚ} (hg : IsTorusStabilizer T g)
    (ψ : AddChar ℚ ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    besselTracePairing T (conjTorusUnip g X) = besselTracePairing T X ∧
      thetaTraceChar ψ T (X + Y) = thetaTraceChar ψ T X * thetaTraceChar ψ T Y ∧
      thetaTraceChar ψ T (conjTorusUnip g X) = thetaTraceChar ψ T X := by
  rcases hg with ⟨hdet, hstab⟩
  have hadj := (cofactor2_mul_diag g).2.2
  have hmul : g.det • (cofactor2 g * toRatMatrix T * (cofactor2 g).transpose) =
      g.det • (g.det • toRatMatrix T) := by
    calc g.det • (cofactor2 g * toRatMatrix T * (cofactor2 g).transpose)
        = cofactor2 g * (g.det • toRatMatrix T) * (cofactor2 g).transpose := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (cofactor2 g * g.transpose) * toRatMatrix T * (g * (cofactor2 g).transpose) := by
            rw [← hstab]
            simp only [Matrix.mul_assoc]
      _ = g.det • (g.det • toRatMatrix T) := by
            rw [hadj.2, hadj.1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
              Matrix.mul_smul, Matrix.mul_one]
  have hdual : cofactor2 g * toRatMatrix T * (cofactor2 g).transpose = g.det • toRatMatrix T := by
    simpa only [inv_smul_smul₀ hdet] using congrArg (fun M ↦ (g.det)⁻¹ • M) hmul
  have htr_inv : besselTracePairing T (conjTorusUnip g X) = besselTracePairing T X := by
    simp only [besselTracePairing, conjTorusUnip, ne_eq, hdet, not_false_eq_true, ↓reduceIte,
      Matrix.mul_smul, Matrix.trace_smul]
    have hcyc : Matrix.trace (toRatMatrix T * ((cofactor2 g).transpose * X * cofactor2 g)) =
        Matrix.trace ((cofactor2 g * toRatMatrix T * (cofactor2 g).transpose) * X) := by
      rw [← Matrix.mul_assoc (toRatMatrix T), ← Matrix.mul_assoc (toRatMatrix T),
        Matrix.trace_mul_comm _ (cofactor2 g)]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hdual, Matrix.smul_mul, Matrix.trace_smul]
    simp only [smul_eq_mul, inv_mul_cancel_left₀ hdet]
  refine ⟨htr_inv, ?_, by simp only [thetaTraceChar, htr_inv]⟩
  unfold thetaTraceChar besselTracePairing
  rw [Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]
/-- Evaluation $\Lambda(c) \in \mathbb{C}$ of a complex character of $\mathrm{Cl}_K$. -/
noncomputable def classCharEval {Cl : Type*} [CommGroup Cl]
    (Λ : AddChar (Additive Cl) ℂ) (c : Cl) : ℂ := Λ (Additive.ofMul c)
/-- Multiplicativity, unit norm, and inverse conjugation of ideal-class character evaluation. -/
theorem classCharEval_properties {Cl : Type*} [CommGroup Cl] [Finite Cl]
    (Λ : AddChar (Additive Cl) ℂ) (c1 c2 : Cl) :
    classCharEval Λ 1 = 1 ∧ classCharEval Λ (c1 * c2) = classCharEval Λ c1 * classCharEval Λ c2 ∧
      ‖classCharEval Λ c1‖ = 1 ∧
      (c1 * c2 = 1 → conj (classCharEval Λ c1) = classCharEval Λ c2) := by
  have hfin : Finite (Additive Cl) := Finite.of_equiv Cl Additive.ofMul
  have h1 : classCharEval Λ 1 = 1 := Λ.map_zero_eq_one
  have hmul : ∀ a b : Cl, classCharEval Λ (a * b) = classCharEval Λ a * classCharEval Λ b :=
    fun a b ↦ Λ.map_add_eq_mul (Additive.ofMul a) (Additive.ofMul b)
  have hnorm : ‖classCharEval Λ c1‖ = 1 := Λ.norm_apply (Additive.ofMul c1)
  refine ⟨h1, hmul c1 c2, hnorm, fun hprod ↦ ?_⟩
  have hn0 : classCharEval Λ c1 ≠ 0 := norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero)
  apply mul_left_cancel₀ hn0
  rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, ← hmul c1 c2, hprod, h1]
/-- Global finite class-group Bessel period sum $R(\Phi, K, \Lambda)$ (DPSS eq. (4)). -/
noncomputable def globalBesselPeriod {Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (fourierCoeff : Cl → ℂ) (Λ : AddChar (Additive Cl) ℂ) : ℂ :=
  ∑ c : Cl, conj (classCharEval Λ c) * fourierCoeff c
/-- Dual orthogonality of ideal-class characters across $\widehat{\mathrm{Cl}}_K$. -/
theorem classChar_orthogonality {Cl : Type*} [CommGroup Cl] [Fintype Cl] [DecidableEq Cl]
    (c c' : Cl) :
    (∑ Λ : AddChar (Additive Cl) ℂ, classCharEval Λ c * conj (classCharEval Λ c')) =
      if c = c' then (Fintype.card Cl : ℂ) else 0 := by
  have hterm : ∀ Λ : AddChar (Additive Cl) ℂ,
      classCharEval Λ c * conj (classCharEval Λ c') = Λ (Additive.ofMul (c * c'⁻¹)) := fun Λ ↦ by
    rw [(classCharEval_properties Λ c' c'⁻¹).2.2.2 (mul_inv_cancel c'),
      ← (classCharEval_properties Λ c c'⁻¹).2.1]
    rfl
  simp_rw [hterm]
  rw [AddChar.sum_apply_eq_ite]
  have heq : (Additive.ofMul c + -Additive.ofMul c' = 0) ↔ c = c' := @mul_inv_eq_one Cl _ c c'
  simp [heq, Fintype.card_congr Additive.toMul]
/-- Finite Fourier inversion recovering $a(\Phi, T_c)$ from `globalBesselPeriod`. -/
theorem fourierCoeff_inversion {Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (fourierCoeff : Cl → ℂ) (c : Cl) :
    (Fintype.card Cl : ℂ) * fourierCoeff c =
      ∑ Λ : AddChar (Additive Cl) ℂ, classCharEval Λ c * globalBesselPeriod fourierCoeff Λ := by
  classical
  unfold globalBesselPeriod
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hinner : ∀ c' : Cl, (∑ Λ : AddChar (Additive Cl) ℂ,
        classCharEval Λ c * conj (classCharEval Λ c') * fourierCoeff c') =
      (if c = c' then (Fintype.card Cl : ℂ) else 0) * fourierCoeff c' := fun c' ↦ by
    rw [← Finset.sum_mul, classChar_orthogonality]
  simp_rw [hinner, ite_mul, zero_mul]
  simp
/-- Parseval identity for `globalBesselPeriod` across the dual group $\widehat{\mathrm{Cl}}_K$. -/
theorem globalBesselPeriod_parseval {Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (fourierCoeff : Cl → ℂ) :
    (∑ Λ : AddChar (Additive Cl) ℂ, ‖globalBesselPeriod fourierCoeff Λ‖ ^ 2) =
      (Fintype.card Cl : ℝ) * ∑ c : Cl, ‖fourierCoeff c‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [fun z : ℂ ↦ (Complex.mul_conj' z).symm]
  unfold globalBesselPeriod
  simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc (∑ c1 : Cl, ∑ Λ : AddChar (Additive Cl) ℂ, ∑ c2 : Cl,
        conj (classCharEval Λ c1) * fourierCoeff c1 *
          (classCharEval Λ c2 * conj (fourierCoeff c2)))
      = ∑ c1 : Cl, ∑ c2 : Cl, (if c2 = c1 then (Fintype.card Cl : ℂ) else 0) *
          (fourierCoeff c1 * conj (fourierCoeff c2)) := by
          refine Finset.sum_congr rfl fun c1 _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c2 _ ↦ ?_
          have hterm : ∀ Λ : AddChar (Additive Cl) ℂ, conj (classCharEval Λ c1) * fourierCoeff c1 *
                (classCharEval Λ c2 * conj (fourierCoeff c2)) =
              (classCharEval Λ c2 * conj (classCharEval Λ c1)) *
                (fourierCoeff c1 * conj (fourierCoeff c2)) := fun _ ↦ by ring
          simp_rw [hterm, ← Finset.sum_mul, classChar_orthogonality]
    _ = ∑ c : Cl, (Fintype.card Cl : ℂ) * (fourierCoeff c * conj (fourierCoeff c)) := by
          simp [ite_mul, zero_mul]
/-- Nonvanishing equivalence between global Bessel periods and fundamental Fourier coefficients. -/
theorem exists_globalBesselPeriod_ne_zero_iff {Cl : Type*} [CommGroup Cl] [Fintype Cl]
    (fourierCoeff : Cl → ℂ) :
    (∃ Λ : AddChar (Additive Cl) ℂ, globalBesselPeriod fourierCoeff Λ ≠ 0) ↔
      ∃ c : Cl, fourierCoeff c ≠ 0 := by
  have hp := globalBesselPeriod_parseval fourierCoeff
  have hcard_pos : (0 : ℝ) < (Fintype.card Cl : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rintro ⟨Λ₀, hΛ₀⟩
    by_contra hall
    push Not at hall
    have hrhs : (∑ c : Cl, ‖fourierCoeff c‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [hall c]
    rw [hrhs, mul_zero] at hp
    have hle := Finset.single_le_sum
      (f := fun Λ : AddChar (Additive Cl) ℂ ↦ ‖globalBesselPeriod fourierCoeff Λ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ Λ₀)
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΛ₀)]
  · rintro ⟨c₀, hc₀⟩
    by_contra hall
    push Not at hall
    have hlhs : (∑ Λ : AddChar (Additive Cl) ℂ, ‖globalBesselPeriod fourierCoeff Λ‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun Λ _ ↦ by simp [hall Λ]
    have hpos : 0 < ‖fourierCoeff c₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc₀)
    have hle := Finset.single_le_sum (f := fun c : Cl ↦ ‖fourierCoeff c‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c₀)
    linarith [mul_pos hcard_pos (lt_of_lt_of_le hpos hle)]

end BesselSubgroupAndClassPeriods

/-! ### 3. Explicit Archimedean and Squarefree Local Bessel Factors & Refined Böcherer Formula -/

section ExplicitBochererFormula

/-- Archimedean discrete-series weight-$k$ factor $c_k = \pi^{2(k - 1)} / ((k - 1)!(k - 2)!)$. -/
noncomputable def archCk (k : ℕ) : ℝ :=
  if 2 ≤ k then Real.pi ^ (2 * (k - 1)) / (k.pred.factorial : ℝ) / (k.pred.pred.factorial : ℝ)
  else 0
/-- Dyadic-scaled archimedean Bessel constant $2^{2 k - 4} c_k$ for scalar weight $k \ge 2$. -/
noncomputable def archDyadicCk (k : ℕ) : ℝ :=
  if 2 ≤ k then (2 : ℝ) ^ (2 * (k - 2)) * archCk k else 0
/-- Weight-$2$ value $c_2 = \pi^2$, positivity of $c_k$ and $2^{2 k - 4} c_k$, and `zpow` form. -/
theorem archDyadicCk_pos_and_zpow {k : ℕ} (hk : 2 ≤ k) :
    archCk 2 = Real.pi ^ 2 ∧ 0 < archCk k ∧ 0 < archDyadicCk k ∧
      archDyadicCk k = (2 : ℝ) ^ ((2 : ℤ) * (k : ℤ) - 4) * archCk k := by
  have hpi : 0 < Real.pi ^ (2 * (k - 1)) := pow_pos Real.pi_pos _
  have hf1 : 0 < (k.pred.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : 0 < (k.pred.pred.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hck : 0 < archCk k := by
    simp only [archCk, hk, ↓reduceIte]
    exact div_pos (div_pos hpi hf1) hf2
  have hdya : 0 < archDyadicCk k := by
    simp only [archDyadicCk, hk, ↓reduceIte]
    exact mul_pos (pow_pos (by norm_num) _) hck
  refine ⟨by simp [archCk], hck, hdya, ?_⟩
  simp only [archDyadicCk, hk, ↓reduceIte]
  rw [show ((2 : ℤ) * (k : ℤ) - 4) = ((2 * (k - 2) : ℕ) : ℤ) by omega, zpow_natCast]
private theorem gamma_archCk_prod {m : ℕ} (hm : 2 ≤ m) :
    Real.Gamma (m : ℝ) * Real.Gamma ((m : ℝ) - 1) * archCk m = Real.pi ^ (2 * (m - 1)) := by
  have hm1 : (m : ℝ) = (m.pred : ℝ) + 1 :=
    by exact_mod_cast (Nat.succ_pred_eq_of_pos (by omega : 0 < m)).symm
  have hm2 : (m : ℝ) - 1 = (m.pred.pred : ℝ) + 1 := by
    have hp2 : m.pred.pred + 2 = m := by
      simp only [Nat.pred_eq_sub_one]
      omega
    linarith [show (m.pred.pred : ℝ) + 2 = (m : ℝ) by exact_mod_cast hp2]
  have hf1 : (m.pred.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (m.pred.pred.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg1 : Real.Gamma (m : ℝ) = (m.pred.factorial : ℝ) := hm1 ▸ Real.Gamma_nat_eq_factorial m.pred
  have hg2 : Real.Gamma ((m : ℝ) - 1) = (m.pred.pred.factorial : ℝ) :=
    hm2 ▸ Real.Gamma_nat_eq_factorial m.pred.pred
  simp only [archCk, hm, ↓reduceIte, hg1, hg2]
  field_simp [hf1, hf2]
/-- Gamma identity $\Gamma(k)\Gamma(k - 1) c_k = \pi^{2(k - 1)}$ and step recurrence for $c_k$. -/
theorem gamma_mul_archCk_and_recurrence {k : ℕ} (hk : 2 ≤ k) :
    Real.Gamma (k : ℝ) * Real.Gamma ((k : ℝ) - 1) * archCk k = Real.pi ^ (2 * (k - 1)) ∧
      ((k : ℝ) * ((k : ℝ) - 1)) * archCk (k + 1) = Real.pi ^ 2 * archCk k := by
  have h0 := gamma_archCk_prod hk
  have h1 := gamma_archCk_prod (by omega : 2 ≤ k + 1)
  refine ⟨h0, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hgk : Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) := by
    conv_lhs => rw [show (k : ℝ) = ((k : ℝ) - 1) + 1 by ring]
    exact Real.Gamma_add_one hkm1_pos.ne'
  have hg_ne : Real.Gamma (k : ℝ) * Real.Gamma ((k : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos hk_pos).ne' (Real.Gamma_pos_of_pos hkm1_pos).ne'
  have hpow : Real.pi ^ (2 * k) = Real.pi ^ 2 * Real.pi ^ (2 * (k - 1)) := by
    rw [← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, show k + 1 - 1 = k by omega,
    Real.Gamma_add_one hk_pos.ne', hpow, ← h0] at h1
  apply mul_left_cancel₀ hg_ne
  rw [hgk] at h1 ⊢
  linear_combination h1
/-- Discriminant archimedean scaling factor $D^{k - 3/2} \in \mathbb{R}$. -/
noncomputable def discPowerFactor (k D : ℕ) : ℝ := (D : ℝ) ^ ((k : ℝ) - 3 / 2)
/-- Strict positivity $0 < D^{k - 3/2}$ and radical identity $D^{k - 3/2} (\sqrt{D})^3 = D^k$. -/
theorem discPowerFactor_pos_and_sqrt_id (k : ℕ) {D : ℕ} (hD : 0 < D) :
    0 < discPowerFactor k D ∧ discPowerFactor k D * (Real.sqrt (D : ℝ)) ^ 3 = (D : ℝ) ^ k := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨Real.rpow_pos_of_pos hDr _, ?_⟩
  unfold discPowerFactor
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((D : ℝ) ^ ((1 : ℝ) / 2)) 3,
    ← Real.rpow_mul hDr.le, ← Real.rpow_add hDr, ← Real.rpow_natCast (D : ℝ) k]
  congr 1
  norm_num
/-- Guarded inverse-square root-of-unity factor $w_K^{-2} \in \mathbb{R}$ (`0` when $w_K = 0$). -/
noncomputable def invRootSq (wK : ℕ) : ℝ := if 0 < wK then ((wK : ℝ) ^ 2)⁻¹ else 0
/-- Strict positivity $0 < w_K^{-2}$ and cancellation $w_K^2 \cdot w_K^{-2} = 1$ for $w_K > 0$. -/
theorem unitRootInvSq_pos_and_mul {wK : ℕ} (hwK : 0 < wK) :
    0 < invRootSq wK ∧ (wK : ℝ) ^ 2 * invRootSq wK = 1 := by
  have hwr : (0 : ℝ) < (wK : ℝ) := Nat.cast_pos.mpr hwK
  simp only [invRootSq, hwK, ↓reduceIte]
  exact ⟨inv_pos.mpr (sq_pos_of_pos hwr), mul_inv_cancel₀ (pow_ne_zero 2 hwr.ne')⟩
/-- Local ramification parameters $(\kappa_p, \epsilon_p, \Lambda_p(\varpi_p))$ at $p \mid N$. -/
structure LocalRamifiedParam where
  /-- Quadratic Kronecker splitting symbol $\kappa_p \in \{-1, 0, 1\}$. -/
  kronecker : ℤ
  /-- Local Atkin-Lehner involution eigenvalue $\epsilon_p \in \{-1, 1\}$ at $p \mid N$. -/
  atkinLehner : ℤ
  /-- Value $\Lambda_p(\varpi_p) \in \mathbb{C}$ of the local class character above $p$. -/
  unifVal : ℂ
/-- Canonical unobstructed split local basepoint $(1, 1, 1)$ on `LocalRamifiedParam`. -/
scoped instance instInhabitedParam : Inhabited LocalRamifiedParam := ⟨⟨1, 1, 1⟩⟩
/-- Norm-one admissibility predicate on `LocalRamifiedParam`. -/
def IsUnitParam (L : LocalRamifiedParam) : Prop :=
  (L.kronecker = -1 ∨ L.kronecker = 0 ∨ L.kronecker = 1) ∧
    (L.atkinLehner = -1 ∨ L.atkinLehner = 1) ∧ ‖L.unifVal‖ = 1
/-- Local Iwahori index normalization $(1 + p^{-1})^{-1} = p / (p + 1) \in \mathbb{R}$. -/
noncomputable def iwahoriNorm (p : ℕ) : ℝ := (p : ℝ) / (p.succ : ℝ)
/-- Inverse identity $(1 + p^{-1}) \cdot \mathrm{iwahoriNorm}(p) = 1$ and strict positivity. -/
theorem iwahoriNorm_prime_properties {p : ℕ} (hp : p.Prime) :
    (1 + (p : ℝ)⁻¹) * iwahoriNorm p = 1 ∧ 0 < iwahoriNorm p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨?_, div_pos hp_pos (Nat.cast_pos.mpr (Nat.succ_pos p))⟩
  unfold iwahoriNorm
  rw [Nat.cast_succ]
  field_simp [hp_pos.ne', (by linarith : (p : ℝ) + 1 ≠ 0)]
/-- Local quadratic Euler factor $1 - \left(\frac{D_K}{p}\right) p^{-1} \in \mathbb{R}$. -/
noncomputable def eulerSplitFactor (p : ℕ) (κ : ℤ) : ℝ :=
  if 0 < p then 1 - (κ : ℝ) / (p : ℝ) else 1
/-- Strict positivity $0 < 1 - \kappa_p p^{-1}$ across split, ramified, and inert primes $p$. -/
theorem eulerSplitFactor_pos {p : ℕ} (hp : p.Prime) {κ : ℤ}
    (hκ : κ = -1 ∨ κ = 0 ∨ κ = 1) : 0 < eulerSplitFactor p κ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  simp only [eulerSplitFactor, hp.pos, ↓reduceIte]
  rcases hκ with rfl | rfl | rfl
  · rw [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
    linarith [div_pos one_pos hp0]
  · norm_num
  · simp only [Int.cast_one]
    exact sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
/-- Local Atkin-Lehner sign-matching norm factor $\frac{1}{2} \|1 + \epsilon_p \Lambda_p\|^2$. -/
noncomputable def localSignNorm (L : LocalRamifiedParam) : ℝ :=
  ‖(1 : ℂ) + (L.atkinLehner : ℂ) * L.unifVal‖ ^ 2 / 2
/-- Nonnegativity, sign-obstruction criterion $\Lambda_p = -\epsilon_p$, and matching value $2$. -/
theorem localSignNorm_characterization {L : LocalRamifiedParam}
    (hε : L.atkinLehner = -1 ∨ L.atkinLehner = 1) :
    0 ≤ localSignNorm L ∧ (localSignNorm L = 0 ↔ L.unifVal = -(L.atkinLehner : ℂ)) ∧
      (L.unifVal = (L.atkinLehner : ℂ) → localSignNorm L = 2) := by
  have hsq1 : (L.atkinLehner : ℂ) * (L.atkinLehner : ℂ) = 1 :=
    hε.elim (fun h ↦ by norm_num [h]) (fun h ↦ by norm_num [h])
  refine ⟨div_nonneg (sq_nonneg _) (by norm_num), ?_, fun hmatch ↦ ?_⟩
  · unfold localSignNorm
    rw [div_eq_zero_iff]
    simp only [OfNat.ofNat_ne_zero, or_false, sq_eq_zero_iff, norm_eq_zero]
    refine ⟨fun h0 ↦ ?_, fun hneg ↦ by rw [hneg, mul_neg, hsq1, add_neg_cancel]⟩
    have hm := congrArg (fun z : ℂ ↦ (L.atkinLehner : ℂ) * z) h0
    simp only [mul_add, mul_one, ← mul_assoc, hsq1, one_mul, mul_zero] at hm
    exact eq_neg_of_add_eq_zero_right hm
  · simp only [localSignNorm, hmatch, hsq1]
    norm_num
/-- Local Bessel integral factor $J_p(D_K, \Lambda_p)$ (DPSS Section 3.5, Theorem 3.5). -/
noncomputable def localBesselJ (p : ℕ) (L : LocalRamifiedParam) : ℝ :=
  eulerSplitFactor p L.kronecker * localSignNorm L
/-- Iwahori-normalized local prime factor $(1 + p^{-1})^{-1} J_p(D_K, \Lambda_p)$. -/
noncomputable def localRamifiedFactor (p : ℕ) (L : LocalRamifiedParam) : ℝ :=
  iwahoriNorm p * localBesselJ p L
/-- Explicit evaluation of `(1 + p⁻¹)⁻¹ J_p(D_K, Λ_p)` across split, inert, and ramified primes. -/
theorem localRamifiedFactor_split_inert_ramified {p : ℕ} (hp : p.Prime) (L : LocalRamifiedParam) :
    (L.kronecker = 1 → localRamifiedFactor p L = ((p : ℝ) - 1) / (p.succ : ℝ) * localSignNorm L) ∧
      (L.kronecker = -1 → localRamifiedFactor p L = localSignNorm L) ∧
      (L.kronecker = 0 → localRamifiedFactor p L = iwahoriNorm p * localSignNorm L) := by
  have hpr_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hps_ne : (p.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  refine ⟨fun hs ↦ ?_, fun hi ↦ ?_, fun hr ↦ ?_⟩
  · unfold localRamifiedFactor localBesselJ iwahoriNorm eulerSplitFactor
    simp only [hp.pos, ↓reduceIte, hs, Int.cast_one]
    rw [Nat.cast_succ] at hps_ne ⊢
    field_simp [hpr_ne, hps_ne]
  · unfold localRamifiedFactor localBesselJ iwahoriNorm eulerSplitFactor
    simp only [hp.pos, ↓reduceIte, hi, Int.cast_neg, Int.cast_one]
    rw [Nat.cast_succ] at hps_ne ⊢
    field_simp [hpr_ne, hps_ne]
    ring
  · unfold localRamifiedFactor localBesselJ eulerSplitFactor
    simp [hp.pos, hr]
/-- Nonnegativity of `localBesselJ` and `localRamifiedFactor` and local vanishing criterion. -/
theorem localRamifiedFactor_nonneg_and_zero_iff {p : ℕ} (hp : p.Prime)
    {L : LocalRamifiedParam} (hL : IsUnitParam L) :
    0 ≤ localBesselJ p L ∧ 0 ≤ localRamifiedFactor p L ∧
      (localRamifiedFactor p L = 0 ↔ L.unifVal = -(L.atkinLehner : ℂ)) := by
  have hiw := (iwahoriNorm_prime_properties hp).2
  have heu := eulerSplitFactor_pos hp hL.1
  have hsn := localSignNorm_characterization hL.2.1
  have hJnn : 0 ≤ localBesselJ p L := mul_nonneg heu.le hsn.1
  refine ⟨hJnn, mul_nonneg hiw.le hJnn, ?_⟩
  unfold localRamifiedFactor localBesselJ
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hiw.ne', or_iff_right heu.ne']
  exact hsn.2.1
/-- Global squarefree level factor $B_N(K, \Lambda)$ over `N.primeFactors`. -/
noncomputable def globalLevelFactor (N : ℕ) (loc : ℕ → LocalRamifiedParam) : ℝ :=
  ∏ p ∈ N.primeFactors, localRamifiedFactor p (loc p)
/-- Level-$1$ specialization $B_1(K, \Lambda) = 1$. -/
@[scoped simp] theorem globalLevelFactor_one (loc : ℕ → LocalRamifiedParam) :
    globalLevelFactor 1 loc = 1 := by simp [globalLevelFactor]
/-- Prime-level evaluation and coprime multiplicativity $B_{M N} = B_M B_N$. -/
theorem globalLevelFactor_prime_and_coprime_mul {p M N : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime M N) (loc : ℕ → LocalRamifiedParam) :
    globalLevelFactor p loc = localRamifiedFactor p (loc p) ∧
      globalLevelFactor (M * N) loc = globalLevelFactor M loc * globalLevelFactor N loc := by
  refine ⟨by simp [globalLevelFactor, hp.primeFactors], ?_⟩
  unfold globalLevelFactor
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
/-- Global nonnegativity $0 \le B_N(K, \Lambda)$ and exact nonvanishing criterion. -/
theorem globalLevelFactor_nonneg_and_ne_zero_iff {N : ℕ} {loc : ℕ → LocalRamifiedParam}
    (hloc : ∀ p ∈ N.primeFactors, IsUnitParam (loc p)) :
    0 ≤ globalLevelFactor N loc ∧ (globalLevelFactor N loc ≠ 0 ↔
        ∀ p ∈ N.primeFactors, (loc p).unifVal ≠ -((loc p).atkinLehner : ℂ)) := by
  unfold globalLevelFactor
  refine ⟨Finset.prod_nonneg fun p hp ↦ (localRamifiedFactor_nonneg_and_zero_iff
      (Nat.prime_of_mem_primeFactors hp) (hloc p hp)).2.1, ?_⟩
  rw [Finset.prod_ne_zero_iff]
  exact ⟨fun hall p hp hobs ↦ hall p hp ((localRamifiedFactor_nonneg_and_zero_iff
      (Nat.prime_of_mem_primeFactors hp) (hloc p hp)).2.2.mpr hobs),
    fun hall p hp hzero ↦ hall p hp ((localRamifiedFactor_nonneg_and_zero_iff
      (Nat.prime_of_mem_primeFactors hp) (hloc p hp)).2.2.mp hzero)⟩

end ExplicitBochererFormula

/-! ### 4. Closed Arithmetic Ground Realizations and Hypothesis-Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Eisenstein half-integral matrix $T_3$ of fundamental discriminant $-3$ ($w(-3) = 6$). -/
def quadDiscThree : BinQuadForm := ⟨1, 1, 1⟩
/-- Principal class matrix $T_{20, 0}$ ($x^2 + 5 y^2$) of discriminant $-20$ ($h(-20) = 2$). -/
def prinTwentyQuad : BinQuadForm := ⟨1, 0, 5⟩
/-- Non-principal genus matrix $T_{20, 1}$ ($2 x^2 + 2 x y + 3 y^2$) of discriminant $-20$. -/
def genTwentyQuad : BinQuadForm := ⟨2, 2, 3⟩
/-- Degenerate rank-one positive-semidefinite matrix with $\det T = 0$. -/
def degenSingQuad : BinQuadForm := ⟨1, 2, 1⟩
/-- Order-$4$ Gaussian torus element paired with symmetric translation in $R_{T_4}(\mathbb{Q})$. -/
def gaussRotBessel : BesselGroupElem ℚ :=
  ⟨torusGenQuad (principalQuad 4) 0 1, Matrix.of ![![1, 2], ![2, 3]]⟩
/-- Order-$6$ Eisenstein torus generator paired with translation in $R_{T_3}(\mathbb{Q})$. -/
def eisenTorusBessel : BesselGroupElem ℚ :=
  ⟨torusGenQuad quadDiscThree (1 / 2) 1, Matrix.of ![![2, -1], ![-1, 4]]⟩
/-- Two-element ideal class representative map for discriminant $-20$. -/
def twentyClassRep (c : Multiplicative (ZMod 2)) : BinQuadForm :=
  if (Multiplicative.toAdd c).val = 0 then prinTwentyQuad else genTwentyQuad
/-- Non-constant Fourier assignment $(3, -1)$ on $\mathrm{Cl}_{\mathbb{Q}(\sqrt{-5})}$. -/
def twentyCoeffMap (c : Multiplicative (ZMod 2)) : ℂ :=
  if (Multiplicative.toAdd c).val = 0 then 3 else -1
/-- Genus quadratic character $\Lambda_{\mathrm{gen}}(c) = (-1)^c$ on $\mathbb{Z}/2\mathbb{Z}$. -/
def twentyGenusChar : AddChar (Additive (Multiplicative (ZMod 2))) ℂ where
  toFun a := (-1 : ℂ) ^ (Multiplicative.toAdd (Additive.toMul a)).val
  map_zero_eq_one' := rfl
  map_add_eq_mul' x y := by
    let u : ZMod 2 := Multiplicative.toAdd (Additive.toMul x)
    let v : ZMod 2 := Multiplicative.toAdd (Additive.toMul y)
    change (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) 2]
    rw [pow_add, pow_mul]
    norm_num
/-- Unobstructed split prime local parameter $(\kappa_p = 1, \epsilon_p = 1, \Lambda_p = 1)$. -/
def splitPlusParam : LocalRamifiedParam := ⟨1, 1, 1⟩
/-- Unobstructed inert prime local parameter $(\kappa_p = -1, \epsilon_p = 1, \Lambda_p = 1)$. -/
def inertPlusParam : LocalRamifiedParam := ⟨-1, 1, 1⟩
/-- Unobstructed ramified local parameter $(\kappa_p = 0, \epsilon_p = -1, \Lambda_p = -1)$. -/
def ramifiedMinusParam : LocalRamifiedParam := ⟨0, -1, -1⟩
/-- Sign-obstructed split local parameter $(\kappa_p = 1, \epsilon_p = 1, \Lambda_p = -1)$. -/
def splitObstructedParam : LocalRamifiedParam := ⟨1, 1, -1⟩
/-- Level-$1$ weight-$k$ Fourier parity law $a(\Phi, (-I_2)^t T (-I_2)) = (-1)^k a(\Phi, T)$. -/
def IsEvenParity (k : ℕ) (coeff : BinQuadForm → ℂ) : Prop :=
  ∀ T : BinQuadForm, coeff (congQuad (-1) T) = (-1 : ℂ) ^ k * coeff T
private theorem squarefree_of_prime {p : ℕ} (hp : p.Prime) : Squarefree p :=
  (Nat.squarefree_and_prime_pow_iff_prime.mpr hp).1
/-- Verification of `IsImagDisc` across $D = 3, 4, 8, 20$. -/
theorem ground_fund_discriminants_verified :
    IsImagDisc 3 ∧ IsImagDisc 4 ∧ IsImagDisc 8 ∧ IsImagDisc 20 :=
  ⟨⟨by omega, Or.inl ⟨rfl, squarefree_of_prime Nat.prime_three⟩⟩,
    ⟨by omega, Or.inr ⟨rfl, squarefree_one, Or.inl rfl⟩⟩,
    ⟨by omega, Or.inr ⟨rfl, squarefree_of_prime Nat.prime_two, Or.inr rfl⟩⟩,
    ⟨by omega, Or.inr ⟨rfl, squarefree_of_prime Nat.prime_five, Or.inl rfl⟩⟩⟩
/-- Ground verification of `IsImagDisc 7`, `quadDiscThree`, `default`, and `degenSingQuad`. -/
theorem ground_disc_seven_and_matrices :
    IsImagDisc 7 ∧ IsPosQuad quadDiscThree ∧
      ((default : BinQuadForm) = principalQuad 4) ∧ (posDisc degenSingQuad = 0) :=
  ⟨⟨by omega, Or.inl ⟨rfl, squarefree_of_prime (by norm_num)⟩⟩,
    ⟨by norm_num [quadDiscThree], by norm_num [posDisc, quadDiscThree]⟩, rfl, rfl⟩
/-- Explicit $\mathrm{SL}_2(\mathbb{Z})$-inequivalence of the two forms of discriminant $-20$. -/
theorem ground_disc_twenty_inequivalent_classes :
    IsPrimitiveQuad genTwentyQuad ∧ (posDisc prinTwentyQuad = 20) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) ℤ,
        g.det = 1 → congQuad g genTwentyQuad ≠ prinTwentyQuad) := by
  refine ⟨rfl, rfl, fun g _ heq ↦ ?_⟩
  have hev1 : evalQuad (congQuad g genTwentyQuad) 1 0 = 1 := heq.symm ▸ rfl
  rw [(evalQuad_and_disc_congQuad g genTwentyQuad 1 0).1] at hev1
  set u : ℤ := (g 0 0) * 1 + (g 0 1) * 0
  set v : ℤ := (g 1 0) * 1 + (g 1 1) * 0
  have hform : 2 * evalQuad genTwentyQuad u v = (2 * u + v) ^ 2 + 5 * v ^ 2 := by
    dsimp [evalQuad, genTwentyQuad]
    ring
  rw [hev1] at hform
  by_cases hv : v = 0
  · rw [hv] at hform
    have h4 : 4 * u ^ 2 = 2 := by linarith
    omega
  · have hv2 : 1 ≤ v ^ 2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hv)
    linarith [sq_nonneg (2 * u + v)]
/-- Ground verification of `gaussRotBessel`, `eisenTorusBessel`, and `default` in $R_T$. -/
theorem ground_bessel_subgroup_verified :
    IsBesselMem (principalQuad 4) gaussRotBessel ∧
      IsBesselMem quadDiscThree eisenTorusBessel ∧
      ((default : BesselGroupElem ℚ).torusMat.det + gaussRotBessel.torusMat.det +
        besselTracePairing (principalQuad 4) gaussRotBessel.unipMat = 6) := by
  have hd4 := (principalQuad_realizes_fundImagDisc ground_fund_discriminants_verified.2.1).2.2.1
  have hd3 := ground_disc_seven_and_matrices.2.1
  refine ⟨⟨isTorusStabilizer_torusGenQuad hd4 (Or.inr one_ne_zero), mat2_ext rfl rfl rfl rfl⟩,
    ⟨isTorusStabilizer_torusGenQuad hd3 (Or.inr one_ne_zero), mat2_ext rfl rfl rfl rfl⟩, ?_⟩
  change (1 : Matrix (Fin 2) (Fin 2) ℚ).det + gaussRotBessel.torusMat.det +
      besselTracePairing (principalQuad 4) gaussRotBessel.unipMat = 6
  rw [Matrix.det_one, Matrix.det_fin_two]
  simp [besselTracePairing, toRatMatrix, principalQuad, gaussRotBessel, torusGenQuad,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  norm_num
/-- Closed class-group Bessel periods and Parseval evaluation for $D = 20$ ($h(-20) = 2$). -/
theorem ground_disc_twenty_class_periods :
    posDisc (twentyClassRep (Multiplicative.ofAdd 1)) = 20 ∧
      globalBesselPeriod twentyCoeffMap 0 = 2 ∧
      globalBesselPeriod twentyCoeffMap twentyGenusChar = 4 ∧
      (∑ Λ : AddChar (Additive (Multiplicative (ZMod 2))) ℂ,
        ‖globalBesselPeriod twentyCoeffMap Λ‖ ^ 2) = 20 := by
  let e : Fin 2 ≃ Multiplicative (ZMod 2) := Multiplicative.ofAdd
  have hv0 : (Multiplicative.toAdd (e 0)).val = 0 := rfl
  have hv1 : (Multiplicative.toAdd (e 1)).val = 1 := rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold globalBesselPeriod
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [classCharEval, AddChar.zero_apply, map_one, one_mul, twentyCoeffMap, hv0,
      hv1]
    norm_num
  · unfold globalBesselPeriod
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    have hg1 : classCharEval twentyGenusChar (e 1) = -1 := by
      change (-1 : ℂ) ^ 1 = -1
      norm_num
    rw [show classCharEval twentyGenusChar (e 0) = 1 from rfl, hg1, twentyCoeffMap,
      twentyCoeffMap, hv0, hv1]
    norm_num
  · rw [globalBesselPeriod_parseval, show Fintype.card (Multiplicative (ZMod 2)) = 2 by
      rw [← Fintype.card_congr e, Fintype.card_fin], ← Equiv.sum_comp e, Fin.sum_univ_two,
      twentyCoeffMap, twentyCoeffMap, hv0, hv1]
    norm_num
/-- Admissibility of all four ground `LocalRamifiedParam` instances. -/
theorem ground_local_params_unit :
    IsUnitParam splitPlusParam ∧ IsUnitParam inertPlusParam ∧
      IsUnitParam ramifiedMinusParam ∧ IsUnitParam splitObstructedParam :=
  ⟨⟨Or.inr (Or.inr rfl), Or.inr rfl, by norm_num [splitPlusParam]⟩,
    ⟨Or.inl rfl, Or.inr rfl, by norm_num [inertPlusParam]⟩,
    ⟨Or.inr (Or.inl rfl), Or.inl rfl, by norm_num [ramifiedMinusParam]⟩,
    ⟨Or.inr (Or.inr rfl), Or.inr rfl, by norm_num [splitObstructedParam]⟩⟩
/-- Closed evaluations of `globalLevelFactor` across squarefree levels $N = 2, 3, 6$. -/
theorem ground_squarefree_level_factors :
    ((default : LocalRamifiedParam) = splitPlusParam) ∧
      globalLevelFactor 2 (fun _ ↦ ramifiedMinusParam) = 4 / 3 ∧
      globalLevelFactor 3 (fun _ ↦ inertPlusParam) = 2 ∧
      globalLevelFactor 6
        (fun p ↦ if p = 2 then ramifiedMinusParam else splitPlusParam) = 4 / 3 := by
  have hcop1 : Nat.Coprime 1 1 := Nat.coprime_one_left 1
  have hB2 : globalLevelFactor 2 (fun _ ↦ ramifiedMinusParam) = 4 / 3 := by
    rw [(globalLevelFactor_prime_and_coprime_mul Nat.prime_two hcop1
        (fun _ ↦ ramifiedMinusParam)).1,
      (localRamifiedFactor_split_inert_ramified Nat.prime_two ramifiedMinusParam).2.2 rfl,
      (localSignNorm_characterization (Or.inl rfl)).2.2 (by norm_num [ramifiedMinusParam])]
    norm_num [iwahoriNorm]
  have hB3 : globalLevelFactor 3 (fun _ ↦ inertPlusParam) = 2 := by
    rw [(globalLevelFactor_prime_and_coprime_mul Nat.prime_three hcop1 (fun _ ↦ inertPlusParam)).1,
      (localRamifiedFactor_split_inert_ramified Nat.prime_three inertPlusParam).2.1 rfl]
    exact (localSignNorm_characterization (Or.inr rfl)).2.2 (by norm_num [inertPlusParam])
  refine ⟨rfl, hB2, hB3, ?_⟩
  let assignSix : ℕ → LocalRamifiedParam :=
    fun p ↦ if p = 2 then ramifiedMinusParam else splitPlusParam
  change globalLevelFactor 6 assignSix = 4 / 3
  have hcop23 : Nat.Coprime 2 3 := by norm_num
  rw [show (6 : ℕ) = 2 * 3 from rfl, (globalLevelFactor_prime_and_coprime_mul Nat.prime_two hcop23
      assignSix).2,
    (globalLevelFactor_prime_and_coprime_mul Nat.prime_two hcop23 assignSix).1,
    (globalLevelFactor_prime_and_coprime_mul Nat.prime_three hcop23 assignSix).1]
  have h2eq : localRamifiedFactor 2 ramifiedMinusParam = 4 / 3 := by
    simpa [(globalLevelFactor_prime_and_coprime_mul Nat.prime_two hcop1 _).1] using hB2
  dsimp only [assignSix]
  simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by omega]
  rw [h2eq, (localRamifiedFactor_split_inert_ramified Nat.prime_three splitPlusParam).1 rfl,
    (localSignNorm_characterization (Or.inr rfl)).2.2 (by norm_num [splitPlusParam])]
  norm_num
/-- Positivity of `archDyadicCk` at weights $k = 10, 12, 20$ and even-weight parity. -/
theorem ground_weights_and_even_parity :
    IsEvenParity 10 (fun T ↦ (T.a : ℂ) + (T.c : ℂ)) ∧
      (0 < archDyadicCk 10 * archDyadicCk 12 * archDyadicCk 20) := by
  refine ⟨fun T ↦ ?_, mul_pos (mul_pos (archDyadicCk_pos_and_zpow (by omega)).2.2.1
      (archDyadicCk_pos_and_zpow (by omega)).2.2.1)
      (archDyadicCk_pos_and_zpow (by omega)).2.2.1⟩
  rw [(congQuad_mul_and_toRatMatrix (-1) 1 T).1]
  norm_num
/-- **Sharpness 2 (Odd Weight $k$ Parity Vanishing at $N = 1$)** on Fourier and Bessel sums. -/
theorem sharpness_odd_weight_parity_vanishing {k : ℕ} (hk : Odd k)
    {coeff : BinQuadForm → ℂ} (hpar : IsEvenParity k coeff)
    {Cl : Type*} [CommGroup Cl] [Fintype Cl] (rep : Cl → BinQuadForm) :
    (∀ T : BinQuadForm, coeff T = 0) ∧
      (∀ Λ : AddChar (Additive Cl) ℂ, globalBesselPeriod (fun c ↦ coeff (rep c)) Λ = 0) ∧
      ¬ IsEvenParity 11 (fun T ↦ (T.a : ℂ) + (T.c : ℂ)) := by
  have hall0 : ∀ T : BinQuadForm, coeff T = 0 := fun T ↦ by
    have hp := hpar T
    rw [(congQuad_mul_and_toRatMatrix (-1) 1 T).1, hk.neg_one_pow] at hp
    exact (mul_eq_zero.mp (by linear_combination hp : (2 : ℂ) * coeff T = 0)).resolve_left
      two_ne_zero
  refine ⟨hall0, fun Λ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hall0 (rep c)], fun h11 ↦ ?_⟩
  have h3 := h11 quadDiscThree
  rw [(congQuad_mul_and_toRatMatrix (-1) 1 quadDiscThree).1] at h3
  norm_num [quadDiscThree] at h3
/-- **Sharpness 3 (Degenerate $\det T = 0$ Failure)** on `degenSingQuad` and `discPowerFactor`. -/
theorem sharpness_degenerate_det_zero_failure :
    (∀ x y : ℤ, 0 ≤ evalQuad degenSingQuad x y) ∧ (toRatMatrix degenSingQuad).det = 0 ∧
      ¬ IsPosQuad degenSingQuad ∧ discPowerFactor 10 0 = 0 := by
  refine ⟨fun x y ↦ ?_, ?_, fun hpd ↦ ?_, by norm_num [discPowerFactor]⟩
  · have hsq : evalQuad degenSingQuad x y = (x + y) ^ 2 := by
      dsimp [evalQuad, degenSingQuad]
      ring
    exact hsq ▸ sq_nonneg (x + y)
  · rw [(trace_and_det_toMatrix degenSingQuad).2.2.1]
    norm_num [degenSingQuad]
  · have hpos := (evalQuad_pos_of_isPosDefQuad hpd (x := 1) (y := -1) (Or.inl one_ne_zero)).2
    norm_num [evalQuad, degenSingQuad] at hpos
/-- **Sharpness 5 (Non-Fundamental Conductor-$2$ Order & Non-Primitive Scaling)** at $D = 12$. -/
theorem sharpness_nonfundamental_order_discriminant :
    posDisc (principalQuad 12) = 12 ∧ IsPrimitiveQuad (principalQuad 12) ∧
      ¬ IsImagDisc 12 ∧ ¬ IsPrimitiveQuad (scaleQuad 2 quadDiscThree) := by
  refine ⟨rfl, rfl, fun h12 ↦ ?_, ?_⟩
  · dsimp [IsImagDisc] at h12
    omega
  · unfold IsPrimitiveQuad
    rw [(scaleQuad_disc_and_content 2 quadDiscThree).2.2,
      show quadContent quadDiscThree = 1 from rfl]
    norm_num

end GroundRealizationsAndSharpness

end NumberTheory.Automorphic.DicksonBesselCst
