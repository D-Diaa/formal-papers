module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Toroidal Compactification and Cusp Stratification of Genus-Two Siegel Modular Threefolds

Algebraic, polyhedral, stratification, and logarithmic-residue foundations of smooth toroidal
compactifications of genus-two Siegel modular threefolds at neat principal level $N \ge 3$,
following G. Faltings and C.-L. Chai (1990), *Degeneration of Abelian Varieties*, Springer,
Chapters IV and VI, and R. Weissauer (2009), *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology
of Siegel Modular Threefolds*, Lecture Notes in Mathematics, vol. 1980, Springer, Chapter 1.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.SiegelThreeTor

private theorem fin_four_forall {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i :=
  fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
private theorem vec_two_ext {R : Type*} {u v : Fin 2 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := funext fun | 0 => h0 | 1 => h1
private theorem vec_four_ext {R : Type*} {u v : Fin 4 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
private theorem mat_two_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N :=
  funext fun | 0 => (funext fun | 0 => h00 | 1 => h01) | 1 => (funext fun | 0 => h10 | 1 => h11)
private theorem mat_three_ext {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N :=
  funext fun
    | 0 => funext fun | 0 => h00 | 1 => h01 | 2 => h02
    | 1 => funext fun | 0 => h10 | 1 => h11 | 2 => h12
    | 2 => funext fun | 0 => h20 | 1 => h21 | 2 => h22
private theorem mat_four_ext {R : Type*} {M N : Matrix (Fin 4) (Fin 4) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) (h23 : M 2 3 = N 2 3)
    (h30 : M 3 0 = N 3 0) (h31 : M 3 1 = N 3 1) (h32 : M 3 2 = N 3 2) (h33 : M 3 3 = N 3 3) :
    M = N :=
  funext fun
    | 0 => funext fun | 0 => h00 | 1 => h01 | 2 => h02 | 3 => h03
    | 1 => funext fun | 0 => h10 | 1 => h11 | 2 => h12 | 3 => h13
    | 2 => funext fun | 0 => h20 | 1 => h21 | 2 => h22 | 3 => h23
    | 3 => funext fun | 0 => h30 | 1 => h31 | 2 => h32 | 3 => h33

/-! ### 1. Genus-two symplectic similitude group and maximal parabolic subgroups -/

/-- The canonical $4 \times 4$ genus-two symplectic matrix $J_2$ over $R$. -/
def sympForm (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    match i, j with | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0
/-- The alternating symplectic bilinear form $\langle u, v \rangle$ on $R^4$ attached to $J_2$. -/
def sympPair {R : Type*} [CommRing R] (u v : Fin 4 → R) : R :=
  (u 0) * (v 2) + (u 1) * (v 3) - (u 2) * (v 0) - (u 3) * (v 1)
/-- The symplectic adjoint $g^* = -J_2 g^T J_2$ of a $4 \times 4$ matrix $g$ over $R$. -/
def sympAdj {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  -(sympForm R) * g.transpose * sympForm R
/-- Symplectic similitude relation $g^T J_2 g = m J_2$ with multiplier $m \in R$. -/
def IsSympSimil {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) (m : R) : Prop :=
  g.transpose * sympForm R * g = m • sympForm R

/-- Skew-symmetry $J_2^T = -J_2$ of the genus-two symplectic matrix. -/
@[scoped simp] theorem symp_form_transpose (R : Type*) [CommRing R] :
    (sympForm R).transpose = -sympForm R := by
  refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [sympForm, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply]
  all_goals ring
/-- Complex-structure identity $J_2^2 = -I_4$ for the genus-two symplectic matrix. -/
@[scoped simp] theorem symp_form_sq (R : Type*) [CommRing R] : sympForm R * sympForm R = -1 := by
  refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [sympForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.neg_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  all_goals ring
/-- Alternating, skew-symmetric, and Gram-matrix identities for `sympPair`. -/
theorem symp_pair_properties {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    sympPair u u = 0 ∧ sympPair u v = -sympPair v u ∧
      sympPair u v = dotProduct u (Matrix.mulVec (sympForm R) v) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [sympPair]
    ring
  · dsimp [sympPair]
    ring
  · simp only [sympPair, sympForm, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.of_apply, Fin.isValue]
    ring
/-- Symplectic similitude of $I_4$, $J_2$, $-I_4$ (multiplier $1$), and $c I_4$ ($c^2$). -/
theorem is_symp_simil_basic (R : Type*) [CommRing R] (c : R) :
    IsSympSimil (1 : Matrix (Fin 4) (Fin 4) R) 1 ∧ IsSympSimil (sympForm R) 1 ∧
      IsSympSimil (-1 : Matrix (Fin 4) (Fin 4) R) 1 ∧
      IsSympSimil (c • (1 : Matrix (Fin 4) (Fin 4) R)) (c ^ 2) := by
  refine ⟨by simp [IsSympSimil], ?_, by simp [IsSympSimil], ?_⟩
  · rw [IsSympSimil, symp_form_transpose, one_smul, Matrix.neg_mul, symp_form_sq]
    simp
  · rw [IsSympSimil, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
/-- Multiplicativity of the symplectic similitude relation under matrix multiplication. -/
theorem is_symp_simil_mul {R : Type*} [CommRing R] {g h : Matrix (Fin 4) (Fin 4) R} {m n : R}
    (hg : IsSympSimil g m) (hh : IsSympSimil h n) : IsSympSimil (g * h) (m * n) := by
  rw [IsSympSimil, Matrix.transpose_mul]
  calc h.transpose * g.transpose * sympForm R * (g * h)
      = h.transpose * (g.transpose * sympForm R * g) * h := by simp only [Matrix.mul_assoc]
    _ = m • (h.transpose * sympForm R * h) := by rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    _ = (m * n) • sympForm R := by rw [hh, smul_smul]
/-- Adjoint identities and similitude closure of $g^T, g^*$ when $m \cdot m_{\mathrm{inv}} = 1$. -/
theorem symp_adj_and_transpose_simil {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {m minv : R} (hg : IsSympSimil g m) (hm : m * minv = 1) :
    sympAdj g * g = m • 1 ∧ g * sympAdj g = m • 1 ∧
      IsSympSimil g.transpose m ∧ IsSympSimil (sympAdj g) m := by
  have hsg : sympAdj g * g = m • 1 := by
    calc -sympForm R * g.transpose * sympForm R * g
        = -sympForm R * (g.transpose * sympForm R * g) := by simp only [Matrix.mul_assoc]
      _ = m • (-(sympForm R * sympForm R)) := by rw [hg, Matrix.mul_smul, Matrix.neg_mul]
      _ = m • 1 := by rw [symp_form_sq, neg_neg]
  have hleft : (minv • sympAdj g) * g = 1 := by
    rw [Matrix.smul_mul, hsg, smul_smul, mul_comm minv m, hm, one_smul]
  have hgs : g * sympAdj g = m • 1 := by
    calc g * sympAdj g = (m * minv) • (g * sympAdj g) := by rw [hm, one_smul]
      _ = m • (g * (minv • sympAdj g)) := by rw [← smul_smul, ← Matrix.mul_smul]
      _ = m • 1 := by rw [mul_eq_one_comm.mp hleft]
  have hgt_eq : g * sympForm R * g.transpose = m • sympForm R := neg_inj.mp <| by
    calc -(g * sympForm R * g.transpose)
        = g * sympForm R * g.transpose * (sympForm R * sympForm R) := by
          rw [symp_form_sq, Matrix.mul_neg, Matrix.mul_one]
      _ = (g * sympAdj g) * (-sympForm R) := by
          simp only [sympAdj, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      _ = -(m • sympForm R) := by rw [hgs, Matrix.smul_mul, Matrix.one_mul, smul_neg]
  have htr : (sympAdj g).transpose = -sympForm R * g * sympForm R := by
    simp only [sympAdj, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      symp_form_transpose, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine ⟨hsg, hgs, by simpa [IsSympSimil] using hgt_eq, ?_⟩
  rw [IsSympSimil, htr]
  calc -sympForm R * g * sympForm R * sympForm R * (-sympForm R * g.transpose * sympForm R)
      = -sympForm R * g * (sympForm R * sympForm R) * (-sympForm R) * g.transpose * sympForm R := by
        simp only [Matrix.mul_assoc]
    _ = -sympForm R * (g * sympForm R * g.transpose) * sympForm R := by
        rw [symp_form_sq]
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, neg_neg]
    _ = m • (-(sympForm R * sympForm R) * sympForm R) := by
        rw [hgt_eq]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc]
    _ = m • sympForm R := by rw [symp_form_sq, neg_neg, Matrix.one_mul]

/-- A matrix $g$ satisfying $g^T J_2 g = m J_2$ scales `sympPair` on $R^4$ by $m$. -/
theorem symp_pair_mul_vec_of_simil {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} {m : R} (hg : IsSympSimil g m) (u v : Fin 4 → R) :
    sympPair (Matrix.mulVec g u) (Matrix.mulVec g v) = m * sympPair u v := by
  calc sympPair (Matrix.mulVec g u) (Matrix.mulVec g v)
      = dotProduct (Matrix.mulVec g u) (Matrix.mulVec (sympForm R) (Matrix.mulVec g v)) :=
        (symp_pair_properties _ _).2.2
    _ = dotProduct u (Matrix.mulVec (g.transpose * sympForm R * g) v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_four]
        ring
    _ = m * sympPair u v := by
        rw [hg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← (symp_pair_properties u v).2.2]

/-- The standard rank-$2$ maximal isotropic Lagrangian $L_{\mathrm{Si}} = R e_1 \oplus R e_2$. -/
def siegelLag (R : Type*) [CommRing R] : Submodule R (Fin 4 → R) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩
/-- Canonical $R$-linear isomorphism identifying $R^2$ with $L_{\mathrm{Si}} \subset R^4$. -/
def siegelLagEquiv (R : Type*) [CommRing R] : (Fin 2 → R) ≃ₗ[R] siegelLag R where
  toFun x := ⟨![x 0, x 1, 0, 0], ⟨rfl, rfl⟩⟩
  map_add' _ _ := Subtype.ext <| funext fun
    | 0 => rfl | 1 => rfl | 2 => (add_zero 0).symm | 3 => (add_zero 0).symm
  map_smul' c _ := Subtype.ext <| funext fun
    | 0 => rfl | 1 => rfl | 2 => (mul_zero c).symm | 3 => (mul_zero c).symm
  invFun v := ![v.1 0, v.1 1]
  left_inv _ := funext fun | 0 => rfl | 1 => rfl
  right_inv v := Subtype.ext <| funext fun
    | 0 => rfl | 1 => rfl | 2 => v.2.1.symm | 3 => v.2.2.symm

/-- Isotropy and coordinate recovery of `siegelLag` and `siegelLagEquiv`. -/
theorem siegel_lag_isotropic {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    sympPair (siegelLagEquiv R x).1 (siegelLagEquiv R y).1 = 0 ∧
      (siegelLagEquiv R).symm (siegelLagEquiv R x) = x ∧
      (∀ u ∈ siegelLag R, ∀ v ∈ siegelLag R, sympPair u v = 0) := by
  refine ⟨?_, (siegelLagEquiv R).symm_apply_apply x, fun u hu v hv ↦ ?_⟩
  · dsimp [siegelLagEquiv, sympPair]
    ring
  · dsimp [sympPair]
    rw [hu.1, hu.2, hv.1, hv.2]
    ring
/-- Maximal Siegel parabolic block-upper-triangular shape $P_2$ in $M_4(R)$. -/
def IsSiegelPara {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  g 2 0 = 0 ∧ g 2 1 = 0 ∧ g 3 0 = 0 ∧ g 3 1 = 0
/-- Stabilizer characterization of the Siegel parabolic shape $P_2$ via $L_{\mathrm{Si}}$. -/
theorem is_siegel_para_iff_mem_lag {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) :
    IsSiegelPara g ↔ ∀ v ∈ siegelLag R, Matrix.mulVec g v ∈ siegelLag R := by
  refine ⟨fun ⟨h20, h21, h30, h31⟩ v ⟨hv2, hv3⟩ ↦ ⟨?_, ?_⟩, fun hstab ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, h20, h21, hv2, hv3]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, h30, h31, hv2, hv3]
    ring
  · obtain ⟨h0a, h0b⟩ := hstab ![1, 0, 0, 0] ⟨rfl, rfl⟩
    obtain ⟨h1a, h1b⟩ := hstab ![0, 1, 0, 0] ⟨rfl, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0a h0b h1a h1b
    exact ⟨by linear_combination h0a, by linear_combination h1a,
      by linear_combination h0b, by linear_combination h1b⟩
/-- Block-diagonal Siegel Levi matrix $\mathrm{diag}(A, B) \in M_4(R)$ for $A, B \in M_2(R)$. -/
def siegelLevi {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 1, 0 => A 1 0 | 1, 1 => A 1 1
    | 2, 2 => B 0 0 | 2, 3 => B 0 1 | 3, 2 => B 1 0 | 3, 3 => B 1 1 | _, _ => 0
/-- Upper-triangular Siegel unipotent matrix $\begin{pmatrix} I_2 & S \\ 0 & I_2 \end{pmatrix}$. -/
def siegelUnip {R : Type*} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1
    | 0, 2 => S 0 0 | 0, 3 => S 0 1 | 1, 2 => S 1 0 | 1, 3 => S 1 1 | _, _ => 0
/-- Multiplicative homomorphism and Siegel parabolic membership for `siegelLevi`. -/
theorem siegel_levi_mul_and_para {R : Type*} [CommRing R]
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelLevi (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 ∧
      siegelLevi A₁ B₁ * siegelLevi A₂ B₂ = siegelLevi (A₁ * A₂) (B₁ * B₂) ∧
      IsSiegelPara (siegelLevi A₁ B₁) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [siegelLevi]
  · refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [siegelLevi, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue]
    all_goals ring
/-- Symplectic similitude criterion $A^T B = m I_2$ and adjugate construction for `siegelLevi`. -/
theorem is_symp_simil_siegel_levi {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (m c : R) :
    (IsSympSimil (siegelLevi A B) m ↔ A.transpose * B = m • 1) ∧
      IsSympSimil (siegelLevi A (c • A.adjugate.transpose)) (c * A.det) := by
  have hiff : ∀ (X Y : Matrix (Fin 2) (Fin 2) R) (n : R),
      IsSympSimil (siegelLevi X Y) n ↔ X.transpose * Y = n • 1 := by
    refine fun X Y n ↦ ⟨fun h ↦ ?_, fun hXY ↦ ?_⟩
    · have h02 := congr_fun (congr_fun h 0) 2
      have h03 := congr_fun (congr_fun h 0) 3
      have h12 := congr_fun (congr_fun h 1) 2
      have h13 := congr_fun (congr_fun h 1) 3
      simp only [siegelLevi, sympForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue] at h02 h03 h12 h13
      refine mat_two_ext ?_ ?_ ?_ ?_
      all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, Fin.isValue]
      exacts [by linear_combination h02, by linear_combination h03,
        by linear_combination h12, by linear_combination h13]
    · have h00 := congr_fun (congr_fun hXY 0) 0
      have h01 := congr_fun (congr_fun hXY 0) 1
      have h10 := congr_fun (congr_fun hXY 1) 0
      have h11 := congr_fun (congr_fun hXY 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, Fin.isValue] at h00 h01 h10 h11
      rw [IsSympSimil]
      refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp only [siegelLevi, sympForm, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue]
      exacts [by ring, by ring, by linear_combination h00, by linear_combination h01,
        by ring, by ring, by linear_combination h10, by linear_combination h11,
        by linear_combination -h00, by linear_combination -h10, by ring, by ring,
        by linear_combination -h01, by linear_combination -h11, by ring, by ring]
  refine ⟨hiff A B m, (hiff A (c • A.adjugate.transpose) (c * A.det)).mpr ?_⟩
  rw [Matrix.mul_smul, ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
    Matrix.transpose_one, smul_smul]

/-- At $S = 0$, the Siegel unipotent matrix equals $I_4$. -/
@[scoped simp] theorem siegel_unip_zero (R : Type*) [CommRing R] :
    siegelUnip (0 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [siegelUnip]
/-- Additive homomorphism, commutativity, parabolicity, and $S^T = S$ criterion for `siegelUnip`. -/
theorem siegel_unip_group_and_symp {R : Type*} [CommRing R] (S T : Matrix (Fin 2) (Fin 2) R) :
    siegelUnip S * siegelUnip T = siegelUnip (S + T) ∧
      siegelUnip S * siegelUnip T = siegelUnip T * siegelUnip S ∧
      IsSiegelPara (siegelUnip S) ∧ (IsSympSimil (siegelUnip S) 1 ↔ S.transpose = S) := by
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) R,
      siegelUnip X * siegelUnip Y = siegelUnip (X + Y) := fun X Y ↦ by
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [siegelUnip, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.add_apply, Fin.isValue]
    all_goals ring
  refine ⟨hmul S T, by rw [hmul S T, hmul T S, add_comm], ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩⟩
  · intro hsymp
    have h23 := congr_fun (congr_fun hsymp 2) 3
    simp only [siegelUnip, sympForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue] at h23
    refine mat_two_ext rfl ?_ ?_ rfl
    · dsimp [Matrix.transpose_apply]
      linear_combination h23
    · dsimp [Matrix.transpose_apply]
      linear_combination -h23
  · intro hS
    have h01 : S 1 0 = S 0 1 := congr_fun (congr_fun hS 0) 1
    rw [IsSympSimil]
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [siegelUnip, sympForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, h01]
    all_goals ring

/-- Levi conjugation equivariance on `siegelUnip` ($S \mapsto A S A^T$) when $A B^T = I_2$. -/
theorem siegel_levi_conj_unip {R : Type*} [CommRing R]
    (A B S : Matrix (Fin 2) (Fin 2) R) (hAB : A * B.transpose = 1) :
    siegelLevi A B * siegelUnip S * siegelLevi B.transpose A.transpose =
      siegelUnip (A * S * A.transpose) := by
  have hBA : B * A.transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAB
  have hAtB : A.transpose * B = 1 := mul_eq_one_comm.mp hBA
  have hint : siegelLevi A B * siegelUnip S =
      siegelUnip (A * S * A.transpose) * siegelLevi A B := by
    have c00 := congr_fun (congr_fun hAtB 0) 0
    have c01 := congr_fun (congr_fun hAtB 0) 1
    have c10 := congr_fun (congr_fun hAtB 1) 0
    have c11 := congr_fun (congr_fun hAtB 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, Fin.isValue] at c00 c01 c10 c11
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [siegelLevi, siegelUnip, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply, Fin.isValue]
    exacts [by ring, by ring,
      by linear_combination -(((A 0 0) * (S 0 0) + (A 0 1) * (S 1 0)) * c00 +
           ((A 0 0) * (S 0 1) + (A 0 1) * (S 1 1)) * c10),
      by linear_combination -(((A 0 0) * (S 0 0) + (A 0 1) * (S 1 0)) * c01 +
           ((A 0 0) * (S 0 1) + (A 0 1) * (S 1 1)) * c11),
      by ring, by ring,
      by linear_combination -(((A 1 0) * (S 0 0) + (A 1 1) * (S 1 0)) * c00 +
           ((A 1 0) * (S 0 1) + (A 1 1) * (S 1 1)) * c10),
      by linear_combination -(((A 1 0) * (S 0 0) + (A 1 1) * (S 1 0)) * c01 +
           ((A 1 0) * (S 0 1) + (A 1 1) * (S 1 1)) * c11),
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring]
  rw [hint, Matrix.mul_assoc, (siegel_levi_mul_and_para A B B.transpose A.transpose).2.1,
    hAB, hBA, (siegel_levi_mul_and_para 1 1 1 1).1, Matrix.mul_one]

/-- The standard rank-$1$ isotropic Klingen line $L_{\mathrm{Kl}} = R e_1 \subset R^4$. -/
def klingenLine (R : Type*) [CommRing R] : Submodule R (Fin 4 → R) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' _ _ hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩
/-- Inclusion $L_{\mathrm{Kl}} \subseteq L_{\mathrm{Si}}$ forming the standard isotropic flag. -/
theorem klingen_line_le_siegel_lag (R : Type*) [CommRing R] (r : R) :
    klingenLine R ≤ siegelLag R ∧ ![r, 0, 0, 0] ∈ klingenLine R :=
  ⟨fun _ hv ↦ ⟨hv.2.1, hv.2.2⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Maximal Klingen parabolic shape $P_1$ in $M_4(R)$ with vanishing first-column subdiagonals. -/
def IsKlingenPara {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 3 0 = 0

/-- Stabilizer characterization of the Klingen parabolic shape $P_1$ via $L_{\mathrm{Kl}}$. -/
theorem is_klingen_para_iff_mem_line {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) :
    IsKlingenPara g ↔ ∀ v ∈ klingenLine R, Matrix.mulVec g v ∈ klingenLine R := by
  refine ⟨fun ⟨h10, h20, h30⟩ v ⟨hv1, hv2, hv3⟩ ↦ ⟨?_, ?_, ?_⟩, fun hstab ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, h10, hv1, hv2, hv3]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, h20, hv1, hv2, hv3]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, h30, hv1, hv2, hv3]
    ring
  · obtain ⟨h1, h2, h3⟩ := hstab ![1, 0, 0, 0] ⟨rfl, rfl, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Klingen Levi matrix acting by $(t, s)$ on $(e_1, f_1)$ and $h \in M_2(R)$ on $(e_2, f_2)$. -/
def klingenLevi {R : Type*} [CommRing R] (t s : R) (h : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => t | 2, 2 => s
    | 1, 1 => h 0 0 | 1, 3 => h 0 1 | 3, 1 => h 1 0 | 3, 3 => h 1 1 | _, _ => 0
/-- Three-parameter Klingen Heisenberg unipotent element $u(x, y, z) \in \mathrm{Sp}_4(R)$. -/
def klingenUnip {R : Type*} [CommRing R] (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -y | 0, 2 => z | 0, 3 => x
    | 1, 1 => 1 | 1, 2 => x | 2, 2 => 1 | 3, 2 => y | 3, 3 => 1 | _, _ => 0
/-- Membership in the $1$-dimensional center $\{u(0, 0, z) : z \in R\}$ of $U_{P_1}$. -/
def IsHeisCenter {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∃ z : R, g = klingenUnip 0 0 z

/-- Multiplicativity, parabolicity, and similitude criterion for `klingenLevi`. -/
theorem klingen_levi_properties {R : Type*} [CommRing R]
    (t₁ s₁ t₂ s₂ m : R) (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) :
    klingenLevi (1 : R) 1 1 = 1 ∧
      klingenLevi t₁ s₁ h₁ * klingenLevi t₂ s₂ h₂ = klingenLevi (t₁ * t₂) (s₁ * s₂) (h₁ * h₂) ∧
      IsKlingenPara (klingenLevi t₁ s₁ h₁) ∧
      (IsSympSimil (klingenLevi t₁ s₁ h₁) m ↔ t₁ * s₁ = m ∧ h₁.det = m) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩⟩
  · refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [klingenLevi]
  · refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [klingenLevi, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue]
    all_goals ring
  · intro hsymp
    have h02 := congr_fun (congr_fun hsymp 0) 2
    have h13 := congr_fun (congr_fun hsymp 1) 3
    simp only [klingenLevi, sympForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue] at h02 h13
    rw [Matrix.det_fin_two]
    exact ⟨by linear_combination h02, by linear_combination h13⟩
  · rintro ⟨hts, hdet⟩
    rw [Matrix.det_fin_two] at hdet
    rw [IsSympSimil]
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [klingenLevi, sympForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue]
    exacts [by ring, by ring, by linear_combination hts, by ring,
      by ring, by ring, by ring, by linear_combination hdet,
      by linear_combination -hts, by ring, by ring, by ring,
      by ring, by linear_combination -hdet, by ring, by ring]

/-- At $(0, 0, 0)$, the Klingen Heisenberg unipotent element equals $I_4$. -/
@[scoped simp] theorem klingen_unip_zero (R : Type*) [CommRing R] :
    klingenUnip (0 : R) 0 0 = 1 := by
  refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [klingenUnip]
/-- Heisenberg group law, inverse, parabolicity, and $\mathrm{Sp}_4(R)$ membership for
`klingenUnip`. -/
theorem klingen_unip_heisenberg_law {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    klingenUnip x₁ y₁ z₁ * klingenUnip x₂ y₂ z₂ =
      klingenUnip (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂ - x₂ * y₁) ∧
      klingenUnip x₁ y₁ z₁ * klingenUnip (-x₁) (-y₁) (-z₁) = 1 ∧
      IsKlingenPara (klingenUnip x₁ y₁ z₁) ∧ IsSympSimil (klingenUnip x₁ y₁ z₁) 1 := by
  have hmul : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : R, klingenUnip a₁ b₁ c₁ * klingenUnip a₂ b₂ c₂ =
      klingenUnip (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂ - a₂ * b₁) := fun _ _ _ _ _ _ ↦ by
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [klingenUnip, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Fin.isValue]
    all_goals ring
  refine ⟨hmul x₁ y₁ z₁ x₂ y₂ z₂, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · rw [hmul]
    have h2 : z₁ + -z₁ + x₁ * -y₁ - -x₁ * y₁ = 0 := by ring
    rw [add_neg_cancel, add_neg_cancel, h2, klingen_unip_zero]
  · rw [IsSympSimil]
    refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [klingenUnip, sympForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue]
    all_goals ring

/-- Group commutator formula for $U_{P_1}$, landing in $Z(U_{P_1})$ and matching $z \cdot e_1^2$. -/
theorem klingen_unip_commutator_and_center {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ z : R) :
    klingenUnip x₁ y₁ z₁ * klingenUnip x₂ y₂ z₂ *
        klingenUnip (-x₁) (-y₁) (-z₁) * klingenUnip (-x₂) (-y₂) (-z₂) =
      klingenUnip 0 0 (2 * (x₁ * y₂ - x₂ * y₁)) ∧
      IsHeisCenter (klingenUnip x₁ y₁ z₁ * klingenUnip x₂ y₂ z₂ *
        klingenUnip (-x₁) (-y₁) (-z₁) * klingenUnip (-x₂) (-y₂) (-z₂)) ∧
      klingenUnip 0 0 z * klingenUnip x₁ y₁ z₁ = klingenUnip x₁ y₁ z₁ * klingenUnip 0 0 z ∧
      klingenUnip 0 0 z = siegelUnip (Matrix.of ![![z, 0], ![0, 0]]) := by
  have hcomm : klingenUnip x₁ y₁ z₁ * klingenUnip x₂ y₂ z₂ *
      klingenUnip (-x₁) (-y₁) (-z₁) * klingenUnip (-x₂) (-y₂) (-z₂) =
      klingenUnip 0 0 (2 * (x₁ * y₂ - x₂ * y₁)) := by
    rw [(klingen_unip_heisenberg_law x₁ y₁ z₁ x₂ y₂ z₂).1,
      (klingen_unip_heisenberg_law _ _ _ (-x₁) (-y₁) (-z₁)).1,
      (klingen_unip_heisenberg_law _ _ _ (-x₂) (-y₂) (-z₂)).1]
    congr 1
    exacts [by ring, by ring, by ring]
  refine ⟨hcomm, ⟨2 * (x₁ * y₂ - x₂ * y₁), hcomm⟩, ?_, ?_⟩
  · rw [(klingen_unip_heisenberg_law 0 0 z x₁ y₁ z₁).1,
      (klingen_unip_heisenberg_law x₁ y₁ z₁ 0 0 z).1]
    congr 1
    exacts [by ring, by ring, by ring]
  · refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [klingenUnip, siegelUnip]

/-- Equivariance of Klingen Levi conjugation on $U_{P_1}$ when $t s = 1$ and $\det(h) = 1$. -/
theorem klingen_levi_conj_unip {R : Type*} [CommRing R]
    (t s x y z : R) (h : Matrix (Fin 2) (Fin 2) R) (hts : t * s = 1) (hdet : h.det = 1) :
    klingenLevi t s h * klingenUnip x y z * klingenLevi s t h.adjugate =
      klingenUnip (t * ((h 0 0) * x + (h 0 1) * y))
        (t * ((h 1 0) * x + (h 1 1) * y)) (t ^ 2 * z) := by
  rw [Matrix.det_fin_two] at hdet
  refine mat_four_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [klingenLevi, klingenUnip, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.adjugate_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  exacts [by linear_combination hts, by ring, by ring, by ring,
    by ring, by linear_combination hdet, by ring, by ring,
    by ring, by ring, by linear_combination hts, by ring,
    by ring, by ring, by ring, by linear_combination hdet]

/-! ### 2. Binary quadratic forms, principal Voronoi cone, and toric smoothness -/

/-- A symmetric binary quadratic form $Q(x, y) = a x^2 + 2 b x y + c y^2$ over $R$. -/
structure BinQuad (R : Type*) where
  /-- Coefficient $a$ of $x^2$. -/
  lead : R
  /-- Off-diagonal symmetric coefficient $b$ in $2 b x y$. -/
  cross : R
  /-- Coefficient $c$ of $y^2$. -/
  tail : R

/-- Extensionality for `BinQuad R`. -/
theorem bin_quad_ext {R : Type*} {q₁ q₂ : BinQuad R}
    (hlead : q₁.lead = q₂.lead) (hcross : q₁.cross = q₂.cross) (htail : q₁.tail = q₂.tail) :
    q₁ = q₂ := by
  cases q₁
  cases q₂
  congr

/-- Additive commutative group structure on `BinQuad R`. -/
scoped instance instGroupQuad (R : Type*) [CommRing R] : AddCommGroup (BinQuad R) where
  add q₁ q₂ := ⟨q₁.lead + q₂.lead, q₁.cross + q₂.cross, q₁.tail + q₂.tail⟩
  zero := ⟨0, 0, 0⟩
  neg q := ⟨-q.lead, -q.cross, -q.tail⟩
  sub q₁ q₂ := ⟨q₁.lead - q₂.lead, q₁.cross - q₂.cross, q₁.tail - q₂.tail⟩
  nsmul n q := ⟨n • q.lead, n • q.cross, n • q.tail⟩
  zsmul n q := ⟨n • q.lead, n • q.cross, n • q.tail⟩
  add_assoc _ _ _ := bin_quad_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := bin_quad_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := bin_quad_ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := bin_quad_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := bin_quad_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := bin_quad_ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n _ := bin_quad_ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := bin_quad_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := bin_quad_ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := bin_quad_ext (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := bin_quad_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
/-- Scalar multiplication and $R$-module structure on `BinQuad R`. -/
scoped instance instModQuad (R : Type*) [CommRing R] : Module R (BinQuad R) where
  smul c q := ⟨c * q.lead, c * q.cross, c * q.tail⟩
  one_smul _ := bin_quad_ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := bin_quad_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := bin_quad_ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := bin_quad_ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := bin_quad_ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := bin_quad_ext (zero_mul _) (zero_mul _) (zero_mul _)
/-- Canonical $R$-linear coordinate isomorphism $\mathrm{Sym}^2(R^2) \cong R^3$. -/
def quadCoordEquiv (R : Type*) [CommRing R] : BinQuad R ≃ₗ[R] (Fin 3 → R) where
  toFun q := ![q.lead, q.cross, q.tail]
  map_add' _ _ := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  map_smul' _ _ := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := bin_quad_ext rfl rfl rfl
  right_inv _ := funext fun | 0 => rfl | 1 => rfl | 2 => rfl
/-- Symmetric $2 \times 2$ Gram matrix $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$ of $q$. -/
def quadMat {R : Type*} (q : BinQuad R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => q.lead | 0, 1 => q.cross | 1, 0 => q.cross | _, _ => q.tail
/-- Homogeneous evaluation $Q(v_0, v_1) = a v_0^2 + 2 b v_0 v_1 + c v_1^2$ on $v \in R^2$. -/
def quadEval {R : Type*} [CommRing R] (q : BinQuad R) (v : Fin 2 → R) : R :=
  q.lead * (v 0) ^ 2 + 2 * q.cross * (v 0) * (v 1) + q.tail * (v 1) ^ 2
/-- Determinant invariant $a c - b^2 = \det M_q$ of a binary quadratic form $q$. -/
def quadDisc {R : Type*} [CommRing R] (q : BinQuad R) : R := q.lead * q.tail - q.cross ^ 2
/-- Positive semidefiniteness of a binary quadratic form $q$ over an ordered commutative ring. -/
def IsPosSemidef {R : Type*} [CommRing R] [PartialOrder R] (q : BinQuad R) : Prop :=
  ∀ v : Fin 2 → R, 0 ≤ quadEval q v
/-- Positive definiteness via Sylvester's leading principal minors $a > 0$ and $a c - b^2 > 0$. -/
def IsPosDef {R : Type*} [CommRing R] [PartialOrder R] (q : BinQuad R) : Prop :=
  IsPosSemidef q ∧ 0 < q.lead ∧ 0 < quadDisc q

/-- Symmetry of `quadMat q`. -/
@[scoped simp] theorem quad_mat_transpose {R : Type*} (q : BinQuad R) :
    (quadMat q).transpose = quadMat q := by
  refine mat_two_ext ?_ ?_ ?_ ?_
  all_goals simp [quadMat]
/-- Gram-matrix evaluation, determinant identity, coordinate projection, and square completion. -/
theorem quad_gram_and_complete_sq {R : Type*} [CommRing R] (q : BinQuad R) (v : Fin 2 → R) :
    quadDisc q = (quadMat q).det ∧ quadEval q v = dotProduct v (Matrix.mulVec (quadMat q) v) ∧
      quadCoordEquiv R q 0 = q.lead ∧
      q.lead * quadEval q v = (q.lead * v 0 + q.cross * v 1) ^ 2 + quadDisc q * (v 1) ^ 2 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp only [quadDisc, quadMat, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue]
    ring
  · simp only [quadEval, quadMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue]
    ring
  · dsimp [quadEval, quadDisc]
    ring
/-- Strict Sylvester positivity: `IsPosDef q` and $v \neq 0$ imply $Q(v) > 0$. -/
theorem pos_eval_of_is_pos_def {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {q : BinQuad R} (hq : IsPosDef q) {v : Fin 2 → R} (hv : v ≠ 0) : 0 < quadEval q v := by
  obtain ⟨_, hlead, hdisc⟩ := hq
  have hsq := (quad_gram_and_complete_sq q v).2.2.2
  have hpos_prod : 0 < q.lead * quadEval q v := by
    by_cases hv1 : v 1 = 0
    · have hnz : q.lead * v 0 + q.cross * 0 ≠ 0 := by
        rw [mul_zero, add_zero]
        exact mul_ne_zero (ne_of_gt hlead) fun h0 ↦ hv (vec_two_ext h0 hv1)
      rw [hsq, hv1]
      linarith [sq_pos_of_ne_zero hnz]
    · linarith [mul_pos hdisc (sq_pos_of_ne_zero hv1), sq_nonneg (q.lead * v 0 + q.cross * v 1)]
  by_contra hnot
  linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlead) (not_lt.mp hnot)]
/-- Rank-$1$ binary quadratic form $Q_w(x, y) = (w_0 x + w_1 y)^2$ attached to $w \in R^2$. -/
def rankOneQuad {R : Type*} [CommRing R] (w : Fin 2 → R) : BinQuad R :=
  ⟨(w 0) ^ 2, (w 0) * (w 1), (w 1) ^ 2⟩
/-- Congruence action $M_q \mapsto \gamma M_q \gamma^T$ of $\gamma \in M_2(R)$ on `BinQuad R`. -/
def quadCongr {R : Type*} [CommRing R] (γ : Matrix (Fin 2) (Fin 2) R) (q : BinQuad R) :
    BinQuad R :=
  ⟨(γ * quadMat q * γ.transpose) 0 0, (γ * quadMat q * γ.transpose) 0 1,
    (γ * quadMat q * γ.transpose) 1 1⟩
/-- Rank-$1$ forms evaluate as squares, have zero discriminant, and are positive semidefinite. -/
theorem rank_one_quad_properties {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w v : Fin 2 → R) :
    quadEval (rankOneQuad w) v = ((w 0) * (v 0) + w 1 * v 1) ^ 2 ∧
      quadDisc (rankOneQuad w) = 0 ∧ IsPosSemidef (rankOneQuad w) := by
  have hev : ∀ u : Fin 2 → R,
      quadEval (rankOneQuad w) u = ((w 0) * (u 0) + w 1 * u 1) ^ 2 := fun u ↦ by
    dsimp [quadEval, rankOneQuad]
    ring
  refine ⟨hev v, ?_, fun u ↦ ?_⟩
  · dsimp [quadDisc, rankOneQuad]
    ring
  · rw [hev u]
    exact sq_nonneg _
/-- Matrix equivariance, associativity, determinant scaling, and rank-$1$ action of `quadCongr`. -/
theorem quad_congr_properties {R : Type*} [CommRing R]
    (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) R) (q : BinQuad R) (w v : Fin 2 → R) :
    quadMat (quadCongr γ₁ q) = γ₁ * quadMat q * γ₁.transpose ∧
      quadCongr (γ₁ * γ₂) q = quadCongr γ₁ (quadCongr γ₂ q) ∧
      quadDisc (quadCongr γ₁ q) = γ₁.det ^ 2 * quadDisc q ∧
      quadCongr γ₁ (rankOneQuad w) = rankOneQuad (Matrix.mulVec γ₁ w) := by
  have hmat : ∀ γ : Matrix (Fin 2) (Fin 2) R, ∀ r : BinQuad R,
      quadMat (quadCongr γ r) = γ * quadMat r * γ.transpose := fun γ r ↦ by
    refine mat_two_ext ?_ ?_ ?_ ?_
    all_goals simp only [quadCongr, quadMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.transpose_apply, Fin.isValue]
    ring
  have hinj : ∀ r₁ r₂ : BinQuad R, quadMat r₁ = quadMat r₂ → r₁ = r₂ := fun _ _ hm ↦
    bin_quad_ext (congr_fun (congr_fun hm 0) 0)
      (congr_fun (congr_fun hm 0) 1) (congr_fun (congr_fun hm 1) 1)
  refine ⟨hmat γ₁ q, hinj _ _ ?_, ?_, hinj _ _ ?_⟩
  · rw [hmat, hmat, hmat, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  · rw [(quad_gram_and_complete_sq (quadCongr γ₁ q) v).1, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, ← (quad_gram_and_complete_sq q v).1]
    ring
  · rw [hmat]
    refine mat_two_ext ?_ ?_ ?_ ?_
    all_goals simp only [rankOneQuad, quadMat, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply, Fin.isValue]
    all_goals ring

/-- First canonical Voronoi ray $e_1^2$, corresponding to $Q(x, y) = x^2$. -/
def voronoiRayOne (R : Type*) [CommRing R] : BinQuad R := rankOneQuad ![1, 0]
/-- Second canonical Voronoi ray $e_2^2$, corresponding to $Q(x, y) = y^2$. -/
def voronoiRayTwo (R : Type*) [CommRing R] : BinQuad R := rankOneQuad ![0, 1]
/-- Third canonical Voronoi ray $(e_1 + e_2)^2$, corresponding to $Q(x, y) = (x + y)^2$. -/
def voronoiRaySum (R : Type*) [CommRing R] : BinQuad R := rankOneQuad ![1, 1]
/-- Conical combination $t_1 e_1^2 + t_2 e_2^2 + t_3 (e_1 + e_2)^2$ in the Voronoi cone. -/
def voronoiCombo {R : Type*} [CommRing R] (t₁ t₂ t₃ : R) : BinQuad R :=
  t₁ • voronoiRayOne R + t₂ • voronoiRayTwo R + t₃ • voronoiRaySum R
/-- Order-three $\mathrm{SL}_2(\mathbb{Z})$ matrix permuting the three Voronoi rays cyclically. -/
def voronoiRot (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- Cyclic $\mathrm{SL}_2(\mathbb{Z})$ permutation of the three Voronoi rays by `voronoiRot`. -/
theorem voronoi_rot_symmetries (R : Type*) [CommRing R] :
    (voronoiRot R).det = 1 ∧ quadCongr (voronoiRot R) (voronoiRayOne R) = voronoiRayTwo R ∧
      quadCongr (voronoiRot R) (voronoiRayTwo R) = voronoiRaySum R ∧
      quadCongr (voronoiRot R) (voronoiRaySum R) = voronoiRayOne R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [voronoiRot, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue]
    ring
  · rw [voronoiRayOne, (quad_congr_properties (voronoiRot R) 1 0 ![1, 0] 0).2.2.2]
    refine bin_quad_ext ?_ ?_ ?_
    all_goals simp [voronoiRot, voronoiRayTwo, rankOneQuad, Matrix.mulVec, dotProduct]
  · rw [voronoiRayTwo, (quad_congr_properties (voronoiRot R) 1 0 ![0, 1] 0).2.2.2]
    refine bin_quad_ext ?_ ?_ ?_
    all_goals simp only [voronoiRot, voronoiRaySum, rankOneQuad, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    all_goals ring
  · rw [voronoiRaySum, (quad_congr_properties (voronoiRot R) 1 0 ![1, 1] 0).2.2.2]
    refine bin_quad_ext ?_ ?_ ?_
    all_goals simp only [voronoiRot, voronoiRayOne, rankOneQuad, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    all_goals ring
/-- Face-lattice discriminant, closed-cone semidefiniteness, and open-chamber positivity. -/
theorem voronoi_face_lattice {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (t₁ t₂ t₃ : R) :
    quadDisc (voronoiCombo t₁ t₂ t₃) = t₁ * t₂ + t₁ * t₃ + t₂ * t₃ ∧
      (0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ → IsPosSemidef (voronoiCombo t₁ t₂ t₃)) ∧
      (0 < t₁ → 0 < t₂ → 0 < t₃ → IsPosDef (voronoiCombo t₁ t₂ t₃)) ∧
      quadDisc (voronoiCombo t₁ 0 0) = 0 := by
  have hdisc : ∀ a b c : R, quadDisc (voronoiCombo a b c) = a * b + a * c + b * c := fun a b c ↦ by
    change (a * (1 ^ 2) + b * (0 ^ 2) + c * (1 ^ 2)) * (a * (0 ^ 2) + b * (1 ^ 2) + c * (1 ^ 2)) -
      (a * (1 * 0) + b * ((0 : R) * 1) + c * (1 * 1)) ^ 2 = a * b + a * c + b * c
    ring
  have hpsd : 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ → IsPosSemidef (voronoiCombo t₁ t₂ t₃) := fun h1 h2 h3 v ↦ by
    have hev : quadEval (voronoiCombo t₁ t₂ t₃) v =
        t₁ * (v 0) ^ 2 + t₂ * (v 1) ^ 2 + t₃ * (v 0 + v 1) ^ 2 := by
      change (t₁ * (1 ^ 2) + t₂ * (0 ^ 2) + t₃ * (1 ^ 2)) * (v 0) ^ 2 +
        2 * (t₁ * (1 * 0) + t₂ * ((0 : R) * 1) + t₃ * (1 * 1)) * (v 0) * (v 1) +
        (t₁ * (0 ^ 2) + t₂ * (1 ^ 2) + t₃ * (1 ^ 2)) * (v 1) ^ 2 =
        t₁ * (v 0) ^ 2 + t₂ * (v 1) ^ 2 + t₃ * (v 0 + v 1) ^ 2
      ring
    rw [hev]
    exact add_nonneg (add_nonneg (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg h2 (sq_nonneg _)))
      (mul_nonneg h3 (sq_nonneg _))
  refine ⟨hdisc t₁ t₂ t₃, hpsd, fun h1 h2 h3 ↦ ⟨hpsd (le_of_lt h1) (le_of_lt h2) (le_of_lt h3),
    ?_, ?_⟩, by rw [hdisc]
                ring⟩
  · change 0 < t₁ * (1 ^ 2) + t₂ * (0 ^ 2) + t₃ * (1 ^ 2)
    linarith
  · rw [hdisc]
    exact add_pos (add_pos (mul_pos h1 h2) (mul_pos h1 h3)) (mul_pos h2 h3)
/-- A three-ray simplicial cone in $\mathrm{Sym}^2(R^2)$ given by three generator forms. -/
structure SimpCone (R : Type*) where
  /-- First generator ray. -/
  firstRay : BinQuad R
  /-- Second generator ray. -/
  secondRay : BinQuad R
  /-- Third generator ray. -/
  thirdRay : BinQuad R
/-- Extensionality for `SimpCone R`. -/
theorem simp_cone_ext {R : Type*} {C₁ C₂ : SimpCone R}
    (h1 : C₁.firstRay = C₂.firstRay) (h2 : C₁.secondRay = C₂.secondRay)
    (h3 : C₁.thirdRay = C₂.thirdRay) : C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- The $3 \times 3$ ray-coordinate matrix of `SimpCone R` in the basis $(a, b, c)$. -/
def coneMat {R : Type*} (C : SimpCone R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => C.firstRay.lead | 1, 0 => C.firstRay.cross | 2, 0 => C.firstRay.tail
    | 0, 1 => C.secondRay.lead | 1, 1 => C.secondRay.cross | 2, 1 => C.secondRay.tail
    | 0, 2 => C.thirdRay.lead | 1, 2 => C.thirdRay.cross | _, _ => C.thirdRay.tail
/-- Unimodular toric smoothness predicate (`IsUnit det`) for a $3$-ray simplicial cone. -/
def IsSmoothCone {R : Type*} [CommRing R] (C : SimpCone R) : Prop := IsUnit (coneMat C).det
/-- Faltings--Chai's canonical principal $A_2$ second Voronoi cone $(e_1^2, e_2^2, (e_1+e_2)^2)$. -/
def voronoiCone (R : Type*) [CommRing R] : SimpCone R :=
  ⟨voronoiRayOne R, voronoiRayTwo R, voronoiRaySum R⟩

/-- Toric smoothness criterion: `IsSmoothCone C` holds iff `coneMat C` acts bijectively on $R^3$. -/
theorem is_smooth_cone_iff_bijective (R : Type*) [CommRing R] (C : SimpCone R) :
    IsSmoothCone C ↔ Function.Bijective (Matrix.mulVecLin (coneMat C)) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨_, hsurj⟩ ↦ ?_⟩
  · let Minv : Matrix (Fin 3) (Fin 3) R := u.inv • (coneMat C).adjugate
    have hMM : coneMat C * Minv = 1 := by simp [Minv, Matrix.mul_adjugate, ← hu, smul_smul]
    have hMiM : Minv * coneMat C = 1 := by simp [Minv, Matrix.adjugate_mul, ← hu, smul_smul]
    exact ⟨fun _ _ hxy ↦ by
        simpa [Matrix.mulVec_mulVec, hMiM] using congrArg (Matrix.mulVec Minv) hxy,
      fun y ↦ ⟨Matrix.mulVec Minv y, by simp [Matrix.mulVec_mulVec, hMM]⟩⟩
  · obtain ⟨c0, hc0⟩ := hsurj ![1, 0, 0]
    obtain ⟨c1, hc1⟩ := hsurj ![0, 1, 0]
    obtain ⟨c2, hc2⟩ := hsurj ![0, 0, 1]
    let N : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of fun i j ↦ match j with | 0 => c0 i | 1 => c1 i | _ => c2 i
    have hcol : ∀ i : Fin 3, (coneMat C * N) i 0 = (![1, 0, 0] : Fin 3 → R) i ∧
        (coneMat C * N) i 1 = (![0, 1, 0] : Fin 3 → R) i ∧
        (coneMat C * N) i 2 = (![0, 0, 1] : Fin 3 → R) i := fun i ↦
      ⟨by simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congr_fun hc0 i,
       by simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congr_fun hc1 i,
       by simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
            congr_fun hc2 i⟩
    have hMN : coneMat C * N = 1 := mat_three_ext (hcol 0).1 (hcol 0).2.1 (hcol 0).2.2
      (hcol 1).1 (hcol 1).2.1 (hcol 1).2.2 (hcol 2).1 (hcol 2).2.1 (hcol 2).2.2
    exact IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, hMN, Matrix.det_one])

/-- Unimodularity ($\det = -1$) and toric smoothness of `voronoiCone R`. -/
theorem is_smooth_voronoi_cone (R : Type*) [CommRing R] :
    (coneMat (voronoiCone R)).det = -1 ∧ IsSmoothCone (voronoiCone R) := by
  have hvdet : (coneMat (voronoiCone R)).det = -1 := by
    simp only [voronoiCone, voronoiRayOne, voronoiRayTwo, voronoiRaySum, rankOneQuad, coneMat,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  refine ⟨hvdet, ?_⟩
  rw [IsSmoothCone, hvdet]
  exact isUnit_one.neg

/-! ### 3. Neat principal level $N \ge 3$ and boundary cusp stratification -/

/-- Principal level-$N$ congruence condition $g \equiv I_4 \pmod N$ in $M_4(\mathbb{Z})$. -/
def IsPrinCongr (N : ℕ) (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∀ i j : Fin 4, (N : ℤ) ∣ (g i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j)
/-- Neat scalar-involution-free principal level guard: $N \ge 1$ and $-I_4 \notin \Gamma(N)$. -/
def IsNeatLevel (N : ℕ) : Prop :=
  1 ≤ N ∧ ¬ IsPrinCongr N (-1 : Matrix (Fin 4) (Fin 4) ℤ)
private theorem is_prin_congr_two_neg_one : IsPrinCongr 2 (-1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  refine fin_four_forall ?_ ?_ ?_ ?_
  all_goals refine fin_four_forall ?_ ?_ ?_ ?_
  all_goals norm_num [Matrix.one_apply]

/-- Closure of `IsPrinCongr N` under $I_4$, multiplication, and level-$N$ parabolic unipotents. -/
theorem is_prin_congr_closure (N : ℕ) {g h : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : IsPrinCongr N g) (hh : IsPrinCongr N h) (S : Matrix (Fin 2) (Fin 2) ℤ) (x y z : ℤ) :
    IsPrinCongr N 1 ∧ IsPrinCongr N (g * h) ∧ IsPrinCongr N (siegelUnip ((N : ℤ) • S)) ∧
      IsPrinCongr N (klingenUnip ((N : ℤ) * x) ((N : ℤ) * y) ((N : ℤ) * z)) := by
  have hmul_row : ∀ i j : Fin 4, (g * h) i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j =
      Finset.sum Finset.univ (fun k : Fin 4 ↦
        (g i k - (1 : Matrix (Fin 4) (Fin 4) ℤ) i k) * h k j) +
      (h i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) := by
    refine fin_four_forall ?_ ?_ ?_ ?_
    all_goals intro j
    all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte, Fin.isValue]
    all_goals ring
  refine ⟨fun _ _ ↦ by
            rw [sub_self]
            exact dvd_zero _, fun i j ↦ ?_, ?_, ?_⟩
  · rw [hmul_row i j]
    exact dvd_add (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hg i k) (h k j)) (hh i j)
  · refine fin_four_forall ?_ ?_ ?_ ?_
    all_goals refine fin_four_forall ?_ ?_ ?_ ?_
    all_goals simp [siegelUnip]
  · refine fin_four_forall ?_ ?_ ?_ ?_
    all_goals refine fin_four_forall ?_ ?_ ?_ ?_
    all_goals simp [klingenUnip]

/-- Characterization `IsNeatLevel N ↔ 3 ≤ N` (for $N \ge 1$) and diagonal-involution rigidity. -/
theorem is_neat_level_iff_three_le {N : ℕ} (hN : 1 ≤ N) :
    (IsNeatLevel N ↔ 3 ≤ N) ∧ (3 ≤ N → IsNeatLevel N) ∧
      (3 ≤ N → ∀ d : Fin 4 → ℤ, (∀ i, d i ^ 2 = 1) →
        IsPrinCongr N (Matrix.diagonal d) → Matrix.diagonal d = 1) := by
  have hno2 : 3 ≤ N → ¬ ((N : ℤ) ∣ (-1 - (1 : ℤ))) := fun h3 ⟨k, hk⟩ ↦ by
    have hle2 : (N : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) ⟨-k, by linarith⟩
    omega
  have hge3 : 3 ≤ N → IsNeatLevel N := fun h3 ↦ ⟨hN, fun hneg ↦ hno2 h3 (hneg 0 0)⟩
  refine ⟨⟨fun ⟨_, hnot⟩ ↦ ?_, hge3⟩, hge3, fun h3 d hsq hcong ↦ ?_⟩
  · by_contra hlt
    have hcases : N = 1 ∨ N = 2 := by omega
    exact hcases.elim (fun h1 ↦ hnot (h1 ▸ fun _ _ ↦ one_dvd _))
      (fun h2 ↦ hnot (h2 ▸ is_prin_congr_two_neg_one))
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hfac : (d i - 1) * (d i + 1) = 0 := by linear_combination hsq i
      rcases mul_eq_zero.mp hfac with h1 | hneg1
      · linarith
      · have hd_eq : d i = -1 := by linarith
        have hdiv := hcong i i
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hd_eq] at hdiv
        exact False.elim (hno2 h3 hdiv)
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Dimension $\dim \mathcal{A}_g = \sum_{k=0}^{g-1} (k + 1)$ of the genus-$g$ Siegel variety. -/
def siegelDim (g : ℕ) : ℕ := Finset.sum (Finset.range g) (fun k ↦ k + 1)
/-- Values $\dim \mathcal{A}_0 = 0, \dim \mathcal{A}_1 = 1, \dim \mathcal{A}_2 = 3$ and $2 \dim
\mathcal{A}_g = g (g + 1)$. -/
theorem siegel_dim_formula (g : ℕ) :
    siegelDim 0 = 0 ∧ siegelDim 1 = 1 ∧ siegelDim 2 = 3 ∧ 2 * siegelDim g = g * (g + 1) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  induction g with
  | zero => rfl
  | succ m ih =>
    rw [siegelDim, Finset.sum_range_succ, mul_add]
    change 2 * siegelDim m + 2 * (m + 1) = (m + 1) * (m + 1 + 1)
    linarith

/-- Numerical invariants of a normal-crossings boundary stratum for $0 \to \mathbb{G}_m^t \to G \to
A_a \to 0$. -/
structure CuspStratum where
  /-- Ambient genus $g$. -/
  genus : ℕ
  /-- Principal congruence level $N$. -/
  level : ℕ
  /-- Torus rank $t = \dim T$ of $\mathbb{G}_m^t$. -/
  torusRank : ℕ
  /-- Abelian rank $a = \dim A_a$. -/
  abelianRank : ℕ
  /-- Simplicial cone rank $r$ (normal-crossings codimension). -/
  coneRank : ℕ
  /-- Dimension $d$ of the toroidal stratum. -/
  stratumDim : ℕ
  /-- Dimension $\dim \mathcal{A}_a$ of the Satake cusp parameter base. -/
  satakeDim : ℕ
/-- Extensionality for `CuspStratum`. -/
theorem cusp_stratum_ext {S₁ S₂ : CuspStratum}
    (hg : S₁.genus = S₂.genus) (hl : S₁.level = S₂.level) (ht : S₁.torusRank = S₂.torusRank)
    (ha : S₁.abelianRank = S₂.abelianRank) (hc : S₁.coneRank = S₂.coneRank)
    (hsd : S₁.stratumDim = S₂.stratumDim) (hbb : S₁.satakeDim = S₂.satakeDim) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
/-- Satake cusp dimension and simplicial cone-rank bounds $t \le r \le \dim \mathcal{A}_t$. -/
def IsConeBounded (S : CuspStratum) : Prop :=
  S.satakeDim = siegelDim S.abelianRank ∧
    S.torusRank ≤ S.coneRank ∧ S.coneRank ≤ siegelDim S.torusRank
/-- Regularity of a toroidal boundary stratum: neat level, $t + a = g$, $r + d = \dim
\mathcal{A}_g$, and `IsConeBounded`. -/
def IsRegularStrat (S : CuspStratum) : Prop :=
  IsNeatLevel S.level ∧ S.torusRank + S.abelianRank = S.genus ∧
    S.coneRank + S.stratumDim = siegelDim S.genus ∧ IsConeBounded S
/-- Open $3$-dimensional interior stratum $\mathcal{A}_{2, N}$ ($t = 0, a = 2, r = 0$). -/
def interiorStrat (N : ℕ) : CuspStratum := ⟨2, N, 0, 2, 0, 3, 3⟩
/-- Smooth $2$-dimensional Klingen boundary divisor stratum ($t = 1, a = 1, r = 1$). -/
def klingenStrat (N : ℕ) : CuspStratum := ⟨2, N, 1, 1, 1, 2, 1⟩
/-- Codimension-$2$ normal-crossings Siegel curve stratum ($t = 2, a = 0, r = 2, d = 1$). -/
def siegelCornerStrat (N : ℕ) : CuspStratum := ⟨2, N, 2, 0, 2, 1, 0⟩
/-- Codimension-$3$ triple-intersection Siegel apex point ($t = 2, a = 0, r = 3, d = 0$). -/
def siegelApexStrat (N : ℕ) : CuspStratum := ⟨2, N, 2, 0, 3, 0, 0⟩

/-- At every neat level $N \ge 3$, the four canonical genus-$2$ strata satisfy `IsRegularStrat`. -/
theorem genus_two_canonical_strata {N : ℕ} (hN : 3 ≤ N) :
    IsRegularStrat (interiorStrat N) ∧ IsRegularStrat (klingenStrat N) ∧
      IsRegularStrat (siegelCornerStrat N) ∧ IsRegularStrat (siegelApexStrat N) := by
  have hneat : IsNeatLevel N := (is_neat_level_iff_three_le (by omega)).2.1 hN
  have h23 : (2 : ℕ) ≤ 3 := by omega
  exact ⟨⟨hneat, rfl, rfl, rfl, le_rfl, le_rfl⟩, ⟨hneat, rfl, rfl, rfl, le_rfl, le_rfl⟩,
    ⟨hneat, rfl, rfl, rfl, le_rfl, h23⟩, ⟨hneat, rfl, rfl, rfl, h23, le_rfl⟩⟩
/-- Exhaustive trichotomy of regular genus-$2$ toroidal strata into interior, Klingen divisors,
and Siegel strata over $0$-dimensional Satake cusps. -/
theorem genus_two_strat_trichotomy {S : CuspStratum} (hS : IsRegularStrat S) (hg : S.genus = 2) :
    S = interiorStrat S.level ∨ S = klingenStrat S.level ∨
      S = siegelCornerStrat S.level ∨ S = siegelApexStrat S.level := by
  obtain ⟨_, hta, hcd, hbb, htr, hrs⟩ := hS
  rw [hg] at hta hcd
  change S.coneRank + S.stratumDim = 3 at hcd
  have ht_cases : S.torusRank = 0 ∨ S.torusRank = 1 ∨ S.torusRank = 2 := by omega
  rcases ht_cases with ht0 | ht1 | ht2
  · rw [ht0] at hta htr hrs
    change S.coneRank ≤ 0 at hrs
    have hab : S.abelianRank = 2 := by omega
    rw [hab] at hbb
    have hc0 : S.coneRank = 0 := by omega
    have hd3 : S.stratumDim = 3 := by omega
    exact Or.inl (cusp_stratum_ext hg rfl ht0 hab hc0 hd3 hbb)
  · rw [ht1] at hta htr hrs
    change S.coneRank ≤ 1 at hrs
    have hab : S.abelianRank = 1 := by omega
    rw [hab] at hbb
    have hc1 : S.coneRank = 1 := by omega
    have hd2 : S.stratumDim = 2 := by omega
    exact Or.inr (Or.inl (cusp_stratum_ext hg rfl ht1 hab hc1 hd2 hbb))
  · rw [ht2] at hta htr hrs
    change S.coneRank ≤ 3 at hrs
    have hab : S.abelianRank = 0 := by omega
    rw [hab] at hbb
    have hr_cases : S.coneRank = 2 ∨ S.coneRank = 3 := by omega
    refine hr_cases.elim
      (fun hr2 ↦ Or.inr (Or.inr (Or.inl
        (cusp_stratum_ext hg rfl ht2 hab hr2 (show S.stratumDim = 1 by omega) hbb))))
      (fun hr3 ↦ Or.inr (Or.inr (Or.inr
        (cusp_stratum_ext hg rfl ht2 hab hr3 (show S.stratumDim = 0 by omega) hbb))))

/-- Polynomial order $|\mathrm{Sp}_4(\mathbb{F}_p)| = p^4 (p^2 - 1)(p^4 - 1)$ at prime level $p$. -/
def spFourOrder (p : ℤ) : ℤ := p ^ 4 * (p ^ 2 - 1) * (p ^ 4 - 1)
/-- Common order $p^4 (p - 1)(p^2 - 1)$ of $P_1(\mathbb{F}_p)$ and $P_2(\mathbb{F}_p)$. -/
def maxParaOrder (p : ℤ) : ℤ := p ^ 4 * (p - 1) * (p ^ 2 - 1)
/-- Cardinality $(p + 1)(p^2 + 1)$ of isotropic lines and Lagrangian planes over $\mathbb{F}_p$. -/
def isoCuspIndex (p : ℤ) : ℤ := (p + 1) * (p ^ 2 + 1)

/-- Parabolic index identity in $\mathrm{Sp}_4(\mathbb{F}_p)$ and odd-prime $\Gamma(p)$ cusp count
$\frac{p^4 - 1}{2}$. -/
theorem prime_level_cusp_indices (p : ℤ) (hp : 3 ≤ p) (hodd : Odd p) :
    maxParaOrder p * isoCuspIndex p = spFourOrder p ∧ 0 < isoCuspIndex p ∧
      (∃ k : ℤ, 0 < k ∧ 2 * k = (p - 1) * isoCuspIndex p ∧ 2 * k = p ^ 4 - 1) := by
  refine ⟨by dsimp [maxParaOrder, isoCuspIndex, spFourOrder]
             ring,
    by dsimp [isoCuspIndex]
       exact mul_pos (by linarith) (by positivity), ?_⟩
  obtain ⟨m, rfl⟩ := hodd
  refine ⟨m * ((2 * m + 2) * ((2 * m + 1) ^ 2 + 1)),
    mul_pos (by omega) (mul_pos (by omega) (by positivity)), ?_, by ring⟩
  dsimp [isoCuspIndex]
  ring
/-- Coordinate vanishing submodule $\{x \in R^3 : \forall i \in I, x_i = 0\}$ on $\mathbb{A}^3$. -/
def toricVanishMod (R : Type*) [CommRing R] (I : Finset (Fin 3)) : Submodule R (Fin 3 → R) where
  carrier := {x | ∀ i ∈ I, x i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]
/-- Transverse normal-crossings incidence algebra on the toric chart $\mathbb{A}^3$. -/
theorem toric_vanish_incidence (R : Type*) [CommRing R] (I J : Finset (Fin 3)) (a b : R) :
    toricVanishMod R ∅ = ⊤ ∧
      toricVanishMod R (I ∪ J) = toricVanishMod R I ⊓ toricVanishMod R J ∧
      toricVanishMod R Finset.univ = ⊥ ∧ ![0, a, b] ∈ toricVanishMod R {0} := by
  refine ⟨?_, ?_, ?_, fun i hi ↦ ?_⟩
  · ext x
    simp [toricVanishMod]
  · ext x
    simp only [toricVanishMod, Submodule.mem_mk, Finset.mem_union, Submodule.mem_inf]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hj ↦ h i (Or.inr hj)⟩,
      fun ⟨hI, hJ⟩ i hij ↦ hij.elim (hI i) (hJ i)⟩
  · ext x
    simp only [toricVanishMod, Submodule.mem_mk, Finset.mem_univ, forall_true_left,
      Submodule.mem_bot]
    exact ⟨fun h ↦ funext fun | 0 => h 0 | 1 => h 1 | 2 => h 2, fun hx i ↦ congr_fun hx i⟩
  · rw [Finset.mem_singleton.mp hi]
    rfl

/-! ### 4. Deleted-neighborhood logarithmic exterior algebra and Leray residue sequence -/

/-- Unramified degree-$0$ submodule $R \cdot 1 \subset \Lambda^\bullet(R^1)$ along a Klingen
divisor. -/
def klingenLogZero (R : Type*) [CommRing R] : Submodule R (Fin 2 → R) where
  carrier := {w | w 1 = 0}
  add_mem' ha hb := (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
  zero_mem' := rfl
  smul_mem' c _ hx := (congrArg (c * ·) hx).trans (mul_zero c)
/-- Poincaré logarithmic residue map $\mathrm{Res}_{\mathrm{Kl}} : \Lambda^\bullet(R^1) \to R$. -/
def klingenResMap (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] R where
  toFun w := w 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Short exactness of $0 \to R^0 j_* R \to \Lambda^\bullet(R^1) \to R \to 0$ along a Klingen
divisor. -/
theorem klingen_res_short_exact (R : Type*) [CommRing R] (r : R) :
    LinearMap.ker (klingenResMap R) = klingenLogZero R ∧
      Function.Surjective (klingenResMap R) ∧ ![r, 0] ∈ klingenLogZero R := by
  refine ⟨?_, fun c ↦ ⟨![0, c], rfl⟩, rfl⟩
  ext _
  rfl

/-- Graded exterior wedge product on $\Lambda^\bullet(R^2) \cong R^4$ at a Siegel corner. -/
def siegelWedge {R : Type*} [CommRing R] (u v : Fin 4 → R) : Fin 4 → R :=
  ![(u 0) * (v 0), (u 0) * (v 1) + u 1 * v 0, (u 0) * (v 2) + u 2 * v 0,
    (u 0) * (v 3) + u 3 * v 0 + u 1 * v 2 - u 2 * v 1]
/-- Degree-$0$ Leray stalk $R^0 j_* R = \Lambda^0(R^2) \subset R^4$ at a Siegel corner. -/
def extZeroMod (R : Type*) [CommRing R] : Submodule R (Fin 4 → R) where
  carrier := {w | w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' _ _ hw := ⟨by simp [hw.1], by simp [hw.2.1], by simp [hw.2.2]⟩
/-- Degree-$1$ Leray stalk $R^1 j_* R = \Lambda^1(R^2) \subset R^4$ at a Siegel corner. -/
def extOneMod (R : Type*) [CommRing R] : Submodule R (Fin 4 → R) where
  carrier := {w | w 0 = 0 ∧ w 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' _ _ hw := ⟨by simp [hw.1], by simp [hw.2]⟩
/-- Degree-$2$ Leray stalk $R^2 j_* R = \Lambda^2(R^2) \subset R^4$ at a Siegel corner. -/
def extTwoMod (R : Type*) [CommRing R] : Submodule R (Fin 4 → R) where
  carrier := {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' _ _ hw := ⟨by simp [hw.1], by simp [hw.2.1], by simp [hw.2.2]⟩
/-- Rank-$1$ linear identification $\Lambda^0(R^2) \cong R$. -/
def extZeroEquiv (R : Type*) [CommRing R] : extZeroMod R ≃ₗ[R] R where
  toFun w := w.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨![r, 0, 0, 0], ⟨rfl, rfl, rfl⟩⟩
  left_inv w := Subtype.ext <| funext fun
    | 0 => rfl | 1 => w.2.1.symm | 2 => w.2.2.1.symm | 3 => w.2.2.2.symm
  right_inv _ := rfl
/-- Rank-$2$ linear identification $\Lambda^1(R^2) \cong R^2$. -/
def extOneEquiv (R : Type*) [CommRing R] : extOneMod R ≃ₗ[R] (Fin 2 → R) where
  toFun w i := w.1 i.succ.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨![0, x 0, x 1, 0], ⟨rfl, rfl⟩⟩
  left_inv w := Subtype.ext <| funext fun
    | 0 => w.2.1.symm | 1 => rfl | 2 => rfl | 3 => w.2.2.symm
  right_inv _ := funext fun | 0 => rfl | 1 => rfl
/-- Rank-$1$ linear identification $\Lambda^2(R^2) \cong R$. -/
def extTwoEquiv (R : Type*) [CommRing R] : extTwoMod R ≃ₗ[R] R where
  toFun w := w.1 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨![0, 0, 0, r], ⟨rfl, rfl, rfl⟩⟩
  left_inv w := Subtype.ext <| funext fun
    | 0 => w.2.1.symm | 1 => w.2.2.1.symm | 2 => w.2.2.2.symm | 3 => rfl
  right_inv _ := rfl

/-- Associativity, unit, degree-$1$ alternating law, and graded decomposition of `siegelWedge`. -/
theorem siegel_exterior_algebra_properties {R : Type*} [CommRing R]
    (u v w : Fin 4 → R) (x : extOneMod R) :
    siegelWedge (siegelWedge u v) w = siegelWedge u (siegelWedge v w) ∧
      siegelWedge ![1, 0, 0, 0] u = u ∧ siegelWedge x.1 x.1 = 0 ∧
      u = ((extZeroEquiv R).symm (u 0)).1 + ((extOneEquiv R).symm ![u 1, u 2]).1 +
        ((extTwoEquiv R).symm (u 3)).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine vec_four_ext ?_ ?_ ?_ ?_
    all_goals simp only [siegelWedge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    all_goals ring
  · refine vec_four_ext ?_ ?_ ?_ ?_
    all_goals simp [siegelWedge]
  · obtain ⟨hx0, hx3⟩ := x.2
    refine vec_four_ext ?_ ?_ ?_ ?_
    all_goals simp only [siegelWedge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply, Fin.isValue, hx0, hx3]
    all_goals ring
  · change u = ![u 0, 0, 0, 0] + ![0, u 1, u 2, 0] + ![0, 0, 0, u 3]
    refine vec_four_ext ?_ ?_ ?_ ?_
    all_goals simp

/-- First-branch Poincaré residue contraction $\mathrm{Res}_1$ along $D_1$. -/
def resFirstBranch (R : Type*) [CommRing R] : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun w := ![w 1, 0, w 3, 0]
  map_add' _ _ := funext fun | 0 => rfl | 1 => (add_zero 0).symm | 2 => rfl | 3 => (add_zero 0).symm
  map_smul' c _ := funext fun
    | 0 => rfl | 1 => (mul_zero c).symm | 2 => rfl | 3 => (mul_zero c).symm
/-- Second-branch Poincaré residue contraction $\mathrm{Res}_2$ along $D_2$ with Koszul sign. -/
def resSecondBranch (R : Type*) [CommRing R] : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun w := ![w 2, -w 3, 0, 0]
  map_add' x y := funext fun
    | 0 => rfl | 1 => neg_add (x 3) (y 3) | 2 => (add_zero 0).symm | 3 => (add_zero 0).symm
  map_smul' c w := funext fun
    | 0 => rfl | 1 => (mul_neg c (w 3)).symm | 2 => (mul_zero c).symm | 3 => (mul_zero c).symm

/-- Graded anticommutativity $\mathrm{Res}_1 \circ \mathrm{Res}_2 + \mathrm{Res}_2 \circ
\mathrm{Res}_1 = 0$ and nilpotency $\mathrm{Res}_i^2 = 0$. -/
theorem iterated_res_anticomm (R : Type*) [CommRing R] :
    resFirstBranch R ∘ₗ resFirstBranch R = 0 ∧ resSecondBranch R ∘ₗ resSecondBranch R = 0 ∧
      resFirstBranch R ∘ₗ resSecondBranch R + resSecondBranch R ∘ₗ resFirstBranch R = 0 := by
  refine ⟨LinearMap.ext fun _ ↦ vec_four_ext rfl rfl rfl rfl,
    LinearMap.ext fun _ ↦ vec_four_ext rfl neg_zero rfl rfl, ?_⟩
  ext w i
  fin_cases i
  all_goals simp [resFirstBranch, resSecondBranch]
/-- Four-term logarithmic Gysin--Leray residue sequence $0 \to R \to R^4 \to R^4 \to R \to 0$. -/
structure LerayResidueSeq (R : Type*) [CommRing R] where
  /-- Inclusion of unramified interior classes into $\Lambda^\bullet(R^2)$. -/
  holMap : R →ₗ[R] (Fin 4 → R)
  /-- Direct-sum Poincaré residue along the two Klingen divisor branches $D_1$ and $D_2$. -/
  klingenMap : (Fin 4 → R) →ₗ[R] (Fin 4 → R)
  /-- Secondary corner residue sum onto the codimension-$2$ Siegel corner $D_1 \cap D_2$. -/
  siegelMap : (Fin 4 → R) →ₗ[R] R
/-- Extensionality for `LerayResidueSeq R`. -/
theorem leray_residue_seq_ext {R : Type*} [CommRing R] {L₁ L₂ : LerayResidueSeq R}
    (h0 : L₁.holMap = L₂.holMap) (h1 : L₁.klingenMap = L₂.klingenMap)
    (h2 : L₁.siegelMap = L₂.siegelMap) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- Canonical logarithmic Leray--Poincaré residue sequence over a commutative ring $R$. -/
def canonicalLeraySeq (R : Type*) [CommRing R] : LerayResidueSeq R where
  holMap :=
    { toFun := fun c ↦ ![c, 0, 0, 0]
      map_add' := fun _ _ ↦ funext fun
        | 0 => rfl | 1 => (add_zero 0).symm | 2 => (add_zero 0).symm | 3 => (add_zero 0).symm
      map_smul' := fun c _ ↦ funext fun
        | 0 => rfl | 1 => (mul_zero c).symm | 2 => (mul_zero c).symm | 3 => (mul_zero c).symm }
  klingenMap :=
    { toFun := fun w ↦ ![w 1, w 3, w 2, -w 3]
      map_add' := fun x y ↦ funext fun | 0 => rfl | 1 => rfl | 2 => rfl | 3 => neg_add (x 3) (y 3)
      map_smul' := fun c w ↦ funext fun
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => (mul_neg c (w 3)).symm }
  siegelMap :=
    { toFun := fun u ↦ u 1 + u 3
      map_add' := fun x y ↦ add_add_add_comm (x 1) (y 1) (x 3) (y 3)
      map_smul' := fun c u ↦ (mul_add c (u 1) (u 3)).symm }
/-- Exactness predicate for a four-term `LerayResidueSeq R` at all four positions. -/
def IsExactResidue {R : Type*} [CommRing R] (L : LerayResidueSeq R) : Prop :=
  Function.Injective L.holMap ∧ LinearMap.ker L.klingenMap = LinearMap.range L.holMap ∧
    LinearMap.ker L.siegelMap = LinearMap.range L.klingenMap ∧ Function.Surjective L.siegelMap
/-- Unconditional exactness of `canonicalLeraySeq R` over every commutative ring $R$. -/
theorem is_exact_canonical_leray (R : Type*) [CommRing R] :
    IsExactResidue (canonicalLeraySeq R) := by
  refine ⟨fun _ _ hab ↦ congr_fun hab 0, ?_, ?_,
    fun z ↦ ⟨![0, z, 0, 0], by simp [canonicalLeraySeq]⟩⟩
  · ext w
    refine ⟨fun hw ↦ ⟨w 0, vec_four_ext rfl (congr_fun hw 0).symm (congr_fun hw 2).symm
      (congr_fun hw 1).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    rw [← hc]
    exact vec_four_ext rfl rfl rfl neg_zero
  · ext u
    refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · change u 1 + u 3 = 0 at hu
      refine ⟨![0, u 0, u 2, u 1], vec_four_ext rfl rfl rfl ?_⟩
      change -(u 1) = u 3
      linear_combination -hu
    · rw [← hw]
      exact add_neg_cancel (w 3)

/-- Four-term Euler--Poincaré rank additivity $\dim V_0 + \dim V_2 = \dim V_1 + \dim V_3$ for an
exact sequence of $K$-vector spaces with $V_0, V_1, V_2$ finite-dimensional. -/
theorem four_term_exact_finrank_add {K V₀ V₁ V₂ V₃ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃]
    (f₀ : V₀ →ₗ[K] V₁) (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃)
    (hinj : Function.Injective f₀) (hex1 : LinearMap.ker f₁ = LinearMap.range f₀)
    (hex2 : LinearMap.ker f₂ = LinearMap.range f₁) (hsurj : Function.Surjective f₂) :
    Module.finrank K V₀ + Module.finrank K V₂ = Module.finrank K V₁ + Module.finrank K V₃ := by
  have rn0 := LinearMap.finrank_range_add_finrank_ker f₀
  have rn1 := LinearMap.finrank_range_add_finrank_ker f₁
  have rn2 := LinearMap.finrank_range_add_finrank_ker f₂
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at rn0
  rw [hex1] at rn1
  rw [hex2, LinearMap.range_eq_top.mpr hsurj, finrank_top] at rn2
  omega

/-! ### 5. Closed ground realizations ($N = 3, 5, 7$ and $\mathbb{Q}$) and sharpness theorems -/

/-- Toroidal boundary chart bundling level $N$, cone, parabolic elements, and cusp strata. -/
structure ToricCuspChart (R : Type*) where
  /-- Principal congruence level $N$. -/
  level : ℕ
  /-- Simplicial $3$-ray cone in $\mathrm{Sym}^2(R^2)$. -/
  cone : SimpCone R
  /-- Nontrivial level-$N$ Siegel parabolic element. -/
  siegelElem : Matrix (Fin 4) (Fin 4) R
  /-- Nontrivial level-$N$ Klingen Heisenberg element. -/
  klingenElem : Matrix (Fin 4) (Fin 4) R
  /-- Incident Klingen boundary divisor stratum. -/
  klingenDiv : CuspStratum
  /-- Incident codimension-$2$ Siegel corner stratum. -/
  siegelCorner : CuspStratum
/-- Extensionality for `ToricCuspChart R`. -/
theorem toric_cusp_chart_ext {R : Type*} {C₁ C₂ : ToricCuspChart R}
    (hl : C₁.level = C₂.level) (hc : C₁.cone = C₂.cone)
    (hs : C₁.siegelElem = C₂.siegelElem) (hk : C₁.klingenElem = C₂.klingenElem)
    (hkd : C₁.klingenDiv = C₂.klingenDiv) (hsc : C₁.siegelCorner = C₂.siegelCorner) :
    C₁ = C₂ := by
  cases C₁
  cases C₂
  congr
/-- Non-identity Siegel parabolic congruence element predicate at level $N$. -/
def IsSiegelElem (N : ℕ) (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  IsSympSimil g 1 ∧ IsSiegelPara g ∧ IsPrinCongr N g ∧ g ≠ 1
/-- Non-identity Klingen parabolic congruence element predicate at level $N$. -/
def IsKlingenElem (N : ℕ) (g : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  IsSympSimil g 1 ∧ IsKlingenPara g ∧ IsPrinCongr N g ∧ g ≠ 1
/-- Boundary stratum compatibility for a `ToricCuspChart ℤ`. -/
def IsChartStrata (C : ToricCuspChart ℤ) : Prop :=
  IsRegularStrat C.klingenDiv ∧ C.klingenDiv.level = C.level ∧
    IsRegularStrat C.siegelCorner ∧ C.siegelCorner.level = C.level
/-- Joint admissibility predicate for an integral `ToricCuspChart ℤ`. -/
def IsSmoothChart (C : ToricCuspChart ℤ) : Prop :=
  IsNeatLevel C.level ∧ IsSmoothCone C.cone ∧
    IsSiegelElem C.level C.siegelElem ∧
    IsKlingenElem C.level C.klingenElem ∧
    IsChartStrata C

/-- Parametric constructor producing a smooth neat `ToricCuspChart ℤ` for any $N \ge 3$. -/
theorem is_smooth_chart_of_level {N : ℕ} (hN : 3 ≤ N) {C : SimpCone ℤ} (hC : IsSmoothCone C)
    {q : BinQuad ℤ} (hq : q.lead ≠ 0 ∨ q.tail ≠ 0) :
    IsSmoothChart ⟨N, C, siegelUnip ((N : ℤ) • quadMat q),
      klingenUnip ((N : ℤ) * 1) ((N : ℤ) * 2) ((N : ℤ) * 3),
      klingenStrat N, siegelCornerStrat N⟩ := by
  have h1le : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 3) hN
  have hsym : ((N : ℤ) • quadMat q).transpose = (N : ℤ) • quadMat q := by
    rw [Matrix.transpose_smul, quad_mat_transpose]
  have hN_nz : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h1le)
  have hs_ne : siegelUnip ((N : ℤ) • quadMat q) ≠ 1 := fun h ↦
    hq.elim (fun hlead ↦ mul_ne_zero hN_nz hlead <| by
        simpa [siegelUnip, quadMat] using congr_fun (congr_fun h 0) 2)
      (fun htail ↦ mul_ne_zero hN_nz htail <| by
        simpa [siegelUnip, quadMat] using congr_fun (congr_fun h 1) 3)
  have hk_ne : klingenUnip ((N : ℤ) * 1) ((N : ℤ) * 2) ((N : ℤ) * 3) ≠ 1 := fun h ↦
    Nat.ne_of_gt h1le (by simpa [klingenUnip] using congr_fun (congr_fun h 0) 2)
  have hid : IsPrinCongr N 1 := fun _ _ ↦ by
    rw [sub_self]
    exact dvd_zero _
  have hcl := is_prin_congr_closure N hid hid (quadMat q) 1 2 3
  have hst := genus_two_canonical_strata hN
  exact ⟨(is_neat_level_iff_three_le h1le).2.1 hN, hC,
    ⟨(siegel_unip_group_and_symp _ 0).2.2.2.mpr hsym, (siegel_unip_group_and_symp _ 0).2.2.1,
      hcl.2.2.1, hs_ne⟩,
    ⟨(klingen_unip_heisenberg_law ((N : ℤ) * 1) ((N : ℤ) * 2) ((N : ℤ) * 3) 0 0 0).2.2.2,
      (klingen_unip_heisenberg_law ((N : ℤ) * 1) ((N : ℤ) * 2) ((N : ℤ) * 3) 0 0 0).2.2.1,
      hcl.2.2.2, hk_ne⟩,
    ⟨hst.2.1, rfl, hst.2.2.1, rfl⟩⟩

/-- Closed ground realization at the smallest neat odd prime $N = 3$ using `voronoiCone ℤ`. -/
def chartLevelThree : ToricCuspChart ℤ :=
  ⟨3, voronoiCone ℤ, siegelUnip ((3 : ℤ) • quadMat (voronoiRaySum ℤ)),
    klingenUnip (3 * 1) (3 * 2) (3 * 3), klingenStrat 3, siegelCornerStrat 3⟩
/-- Closed ground realization at the neat odd prime $N = 5$ using the rotated Voronoi cone. -/
def chartLevelFive : ToricCuspChart ℤ :=
  ⟨5, ⟨voronoiRayTwo ℤ, voronoiRaySum ℤ, voronoiRayOne ℤ⟩,
    siegelUnip ((5 : ℤ) • quadMat (voronoiRayOne ℤ)),
    klingenUnip (5 * 1) (5 * 2) (5 * 3), klingenStrat 5, siegelCornerStrat 5⟩
/-- Closed ground realization at the neat odd prime $N = 7$ using the transposed Voronoi cone. -/
def chartLevelSeven : ToricCuspChart ℤ :=
  ⟨7, ⟨voronoiRayTwo ℤ, voronoiRayOne ℤ, voronoiRaySum ℤ⟩,
    siegelUnip ((7 : ℤ) • quadMat (voronoiRayTwo ℤ)),
    klingenUnip (7 * 1) (7 * 2) (7 * 3), klingenStrat 7, siegelCornerStrat 7⟩
/-- Closed ground realization of the logarithmic Leray residue sequence over $\mathbb{Q}$. -/
def ratLeraySeq : LerayResidueSeq ℚ := canonicalLeraySeq ℚ

/-- Smoothness and $\mathrm{Sp}_4(\mathbb{F}_3)$ invariants ($51840, 1296, 40$) at $N = 3$. -/
theorem chart_level_three_verified :
    IsSmoothChart chartLevelThree ∧
      spFourOrder 3 = 51840 ∧ maxParaOrder 3 = 1296 ∧ isoCuspIndex 3 = 40 :=
  ⟨is_smooth_chart_of_level (by decide) (is_smooth_voronoi_cone ℤ).2 (Or.inl (by decide)),
    by decide, by decide, by decide⟩
/-- Component parabolic and stratum predicates on `chartLevelThree` at $N = 3$. -/
theorem chart_level_three_components :
    IsConeBounded (klingenStrat 3) ∧
      IsSiegelElem 3 chartLevelThree.siegelElem ∧
      IsKlingenElem 3 chartLevelThree.klingenElem ∧
      IsChartStrata chartLevelThree := by
  have hc3 := chart_level_three_verified.1
  exact ⟨hc3.2.2.2.2.1.2.2.2, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2⟩
/-- Smoothness, cone smoothness, and $\mathrm{Sp}_4(\mathbb{F}_5)$ invariants at $N = 5$. -/
theorem chart_level_five_verified :
    IsSmoothChart chartLevelFive ∧ IsSmoothCone chartLevelFive.cone ∧
      spFourOrder 5 = 9360000 ∧ isoCuspIndex 5 = 156 := by
  have hdet : (coneMat chartLevelFive.cone).det = -1 := by
    simp only [chartLevelFive, voronoiRayOne, voronoiRayTwo, voronoiRaySum, rankOneQuad, coneMat,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hsc : IsSmoothCone chartLevelFive.cone := by
    rw [IsSmoothCone, hdet]
    exact isUnit_one.neg
  exact ⟨is_smooth_chart_of_level (by decide) hsc (Or.inl (by decide)), hsc, by decide, by decide⟩
/-- Smoothness, cone determinant $+1$, and $\mathrm{Sp}_4(\mathbb{F}_7)$ index at $N = 7$. -/
theorem chart_level_seven_verified :
    IsSmoothChart chartLevelSeven ∧ IsSmoothCone chartLevelSeven.cone ∧
      (coneMat chartLevelSeven.cone).det = 1 ∧ isoCuspIndex 7 = 400 := by
  have hdet : (coneMat chartLevelSeven.cone).det = 1 := by
    simp only [chartLevelSeven, voronoiRayOne, voronoiRayTwo, voronoiRaySum, rankOneQuad, coneMat,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hsc : IsSmoothCone chartLevelSeven.cone := by
    rw [IsSmoothCone, hdet]
    exact isUnit_one
  exact ⟨is_smooth_chart_of_level (by decide) hsc (Or.inr (by decide)), hsc, hdet, by decide⟩

/-- Closed exactness and explicit map evaluations on `ratLeraySeq` over $\mathbb{Q}$. -/
theorem ground_rat_leray_verified :
    IsExactResidue ratLeraySeq ∧ ratLeraySeq.holMap 1 0 = 1 ∧
      ratLeraySeq.klingenMap ![2, 3, 5, 7] = ![3, 7, 5, -7] ∧
      ratLeraySeq.siegelMap ![0, 4, 0, -4] = 0 :=
  ⟨is_exact_canonical_leray ℚ, rfl, vec_four_ext rfl rfl rfl rfl, by
    simp [ratLeraySeq, canonicalLeraySeq]⟩
/-- Closed projection check exercising every field of `ToricCuspChart`, `SimpCone`, `BinQuad`,
and `CuspStratum` on `chartLevelThree`. -/
theorem ground_chart_fields_verified :
    chartLevelThree.level + chartLevelThree.klingenDiv.level = 6 ∧
      chartLevelThree.cone.firstRay.lead + chartLevelThree.cone.secondRay.tail +
        chartLevelThree.cone.thirdRay.cross = 3 ∧
      chartLevelThree.siegelElem 0 2 + chartLevelThree.klingenElem 0 2 = 12 ∧
      chartLevelThree.klingenDiv.genus + chartLevelThree.klingenDiv.torusRank +
        chartLevelThree.klingenDiv.abelianRank + chartLevelThree.siegelCorner.coneRank +
        chartLevelThree.siegelCorner.stratumDim + chartLevelThree.siegelCorner.satakeDim = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Non-unimodular index-$2$ simplicial subcone generated by $e_1^2, e_2^2, (e_1 + 2 e_2)^2$. -/
def sublatCone : SimpCone ℤ := ⟨rankOneQuad ![1, 0], rankOneQuad ![0, 1], rankOneQuad ![1, 2]⟩
/-- Determinant $-2$ and ray-field evaluations for `sublatCone`. -/
theorem sublat_cone_det :
    (coneMat sublatCone).det = -2 ∧ sublatCone.firstRay.lead = 1 ∧
      sublatCone.secondRay.tail = 1 ∧ sublatCone.thirdRay.tail = 4 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [sublatCone, rankOneQuad, coneMat, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_num
/-- Sharpness of unimodularity and primitivity: `sublatCone` and the scaled cone
$(2 e_1^2, e_2^2, (e_1 + e_2)^2)$ fail `IsSmoothCone` and ray-matrix surjectivity. -/
theorem sublat_cone_not_smooth :
    ¬ IsSmoothCone sublatCone ∧
      ¬ Function.Surjective (Matrix.mulVecLin (coneMat sublatCone)) ∧
      ¬ IsSmoothCone ⟨(2 : ℤ) • voronoiRayOne ℤ, voronoiRayTwo ℤ, voronoiRaySum ℤ⟩ := by
  have hnot_unit : ¬ IsUnit (-2 : ℤ) := fun hu ↦ by
    have hdvd2 : (2 : ℤ) ∣ 1 := neg_dvd.mp (isUnit_iff_dvd_one.mp hu)
    have hle : (2 : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd2
    omega
  let Cs : SimpCone ℤ := ⟨(2 : ℤ) • voronoiRayOne ℤ, voronoiRayTwo ℤ, voronoiRaySum ℤ⟩
  have hdet2 : (coneMat Cs).det = -2 := by
    rw [Matrix.det_fin_three]
    change (2 * (1 : ℤ)) * (0 : ℤ) * 1 - (2 * 1) * 1 * 1 - (0 : ℤ) * (2 * 0) * 1 +
      (0 : ℤ) * 1 * (2 * 0) + 1 * (2 * 0) * 1 - 1 * (0 : ℤ) * (2 * 0) = -2
    norm_num
  refine ⟨by rw [IsSmoothCone, sublat_cone_det.1]
             exact hnot_unit, fun hsurj ↦ ?_, by rw [IsSmoothCone, hdet2]
                                                 exact hnot_unit⟩
  obtain ⟨c, hc⟩ := hsurj ![0, 1, 0]
  have hc1 := congr_fun hc 1
  simp only [sublatCone, rankOneQuad, coneMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue] at hc1
  omega
/-- Sharpness of neatness threshold $N \ge 3$: $-I_4 \neq I_4$ lies in $\Gamma(1)$ and
$\Gamma(2)$, so neither level $1$ nor level $2$ is neat. -/
theorem low_levels_one_two_not_neat :
    (-1 : Matrix (Fin 4) (Fin 4) ℤ) ≠ 1 ∧ IsPrinCongr 1 (-1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      ¬ IsNeatLevel 1 ∧ ¬ IsNeatLevel 2 := by
  have hne : (-1 : Matrix (Fin 4) (Fin 4) ℤ) ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply, ↓reduceIte] at h00
    omega
  have hc1 : IsPrinCongr 1 (-1 : Matrix (Fin 4) (Fin 4) ℤ) := fun _ _ ↦ one_dvd _
  exact ⟨hne, hc1, fun h ↦ h.2 hc1, fun h ↦ h.2 is_prin_congr_two_neg_one⟩
/-- Sharpness of genus $g \ge 2$ for codimension-$2$ boundary corners and non-commutativity of
the Klingen Heisenberg radical over $\mathbb{Z}$. -/
theorem genus_one_no_corners_and_heis_noncomm :
    (∀ S : CuspStratum, IsRegularStrat S → S.genus = 1 → S.coneRank ≤ 1) ∧
      (¬ ∃ S : CuspStratum, IsRegularStrat S ∧ S.genus = 1 ∧ 2 ≤ S.coneRank) ∧
      (klingenUnip (1 : ℤ) 0 0) * (klingenUnip 0 1 0) ≠
        (klingenUnip 0 1 0) * (klingenUnip 1 0 0) := by
  have hg1 : ∀ S : CuspStratum, IsRegularStrat S → S.genus = 1 → S.coneRank ≤ 1 := fun S hS hg ↦ by
    have hcd := hS.2.2.1
    rw [hg] at hcd
    change S.coneRank + S.stratumDim = 1 at hcd
    omega
  refine ⟨hg1, fun ⟨S, hS, hg, h2⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hle := hg1 S hS hg
    omega
  · rw [(klingen_unip_heisenberg_law (1 : ℤ) 0 0 0 1 0).1,
      (klingen_unip_heisenberg_law (0 : ℤ) 1 0 1 0 0).1] at heq
    have h02 := congr_fun (congr_fun heq 0) 2
    simp only [klingenUnip, Matrix.of_apply, Fin.isValue] at h02
    norm_num at h02

end NumberTheory.ShimuraVarieties.SiegelThreeTor
