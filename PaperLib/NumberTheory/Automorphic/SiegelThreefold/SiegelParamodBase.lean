/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations of $\mathrm{GSp}_4(\mathbb{Q}_p)$ and Local Paramodular Subgroups $K(p^n)$

Formalizes the foundational matrix-group and $p$-adic lattice theory of local paramodular
subgroups $K(p^n) \subset \mathrm{GSp}_4(\mathbb{Q}_p)$ following Roberts and Schmidt, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic Similitude Group $\mathrm{GSp}_4(K)$**: defines the standard skew-symmetric form
   $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ (`paramodSympJ`), the group
   `ParamodGSp4 K` with explicit `Group` instance via $g^{-1} = \mu(g)^{-1}(-J g^T J)$, the
   similitude homomorphism `paramodSimHom`, and the scalar center `paramodCenterMat`.
2. **Local Paramodular Subgroups $K(p^n) \subset \mathrm{GSp}_4(\mathbb{Q}_p)$**: defines the
   Roberts--Schmidt valuation exponent matrix `paramodExp n`, proves that `paramodGroup p n`
   forms a `Subgroup (ParamodGSp4 ℚ_[p])`, and establishes the three-way equivalence between
   subgroup membership, explicit $2 \times 2$ integral block bounds (`ParamodBlockChar`), and
   preservation of the $(1, p^n)$-polarized lattice pair $(L_n, L_n^\vee)$, together with
   $K(1) = \mathrm{GSp}_4(\mathbb{Z}_p)$.
3. **Explicit $\mathrm{Sp}_4(\mathbb{Q}_p)$ Coset Generators and $p$-Adic Reductions**:
   constructs the explicit coset matrices $r_{n+1}(c), s_n, t_n(a, b, c), U_1(a, b),
   w_{\mathrm{swap}}, \mathrm{shear}_{02}(a), w_{02}$, proves their paramodular membership and
   mutual non-nesting of $K(p^n)$ and $K(p^{n+1})$, and provides the $p$-adic column-reduction
   interface lemmas used for exact subgroup index and level-raising computations.

## Main definitions

* `paramodVec4`, `paramodMat4`, `paramodSympJ`, `ParamodIsGSp4`, `ParamodIsSp4`, `ParamodGSp4`,
  `paramodSimHom`, `paramodCenterMat`, `paramodCenterHom`, `paramodCenterSubgroup`.
* `paramodExp`, `paramodSympIdx`, `ParamodMemEntries`, `ParamodBlockChar`, `ParamodInLattice`,
  `ParamodInDualLattice`, `paramodGroup`.
* `paramodCosetR`, `paramodCosetS`, `paramodCosetT`, `paramodCosetU`, `paramodSwapW`,
  `paramodShear02`, `paramodWeyl02`.

## Main results

* `paramod_sympJ_identities`, `paramod_gsp4_center_comm_and_sim`.
* `paramod_exp_triangle_and_symp_symmetry`, `paramod_mem_iff_blockChar_and_lattice`,
  `paramod_level_zero_eq_integral`, `paramod_non_nested`.
* `paramod_mem_Kpn_of_Kpn1_iff`, `paramod_mem_Kpn1_of_Kpn_iff`, `paramod_col1_equiv_scale`,
  `paramod_norm_lt_one_le_inv`, `paramod_reduce_T`, `paramod_reduce_US`.

## References

* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer-Verlag, Berlin, 2007, Ch. 1--3, doi:10.1007/978-3-540-73324-9.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-642-70341-6.

## Tags

paramodular group, GSp(4), symplectic similitude, p-adic lattices, Roberts-Schmidt
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symplectic Form $J$ and $\mathrm{GSp}_4$ over Any Field -/

section GSp4OverFields

/-- Constructor-reducible $4$-tuple lookup on `Fin 4`. -/
@[expose]
def paramodVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- Constructor-reducible $4 \times 4$ matrix builder from four explicit rows. -/
@[expose]
def paramodMat4 {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j ↦ paramodVec4 (r0 j) (r1 j) (r2 j) (r3 j) i

/-- Standard $4 \times 4$ symplectic form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$
over any ring $R$. -/
@[expose]
def paramodSympJ (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  paramodMat4
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 0 0 1)
    (paramodVec4 (-1) 0 0 0)
    (paramodVec4 0 (-1) 0 0)

/-- Symplectic similitude condition $g^T J g = \mu J$ for a $4 \times 4$ matrix $g$ and scalar
similitude $\mu$. -/
@[expose]
def ParamodIsGSp4 {R : Type*} [Ring R] (g : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  gᵀ * paramodSympJ R * g = μ • paramodSympJ R

/-- Symplectic condition $g^T J g = J$ for $g \in \mathrm{Sp}_4(R)$. -/
@[expose]
def ParamodIsSp4 {R : Type*} [Ring R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ParamodIsGSp4 g 1

private lemma sympJ_mul_sympJ (R : Type*) [CommRing R] :
    paramodSympJ R * paramodSympJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Algebraic identities for the standard $4 \times 4$ symplectic form $J$: skew-symmetry
$J^T = -J$, square $J^2 = -I_4$, $(-J) J = I_4$, $J (-J) = I_4$, and $\det J = 1$. -/
theorem paramod_sympJ_identities (R : Type*) [CommRing R] :
    (paramodSympJ R)ᵀ = -paramodSympJ R ∧
      paramodSympJ R * paramodSympJ R = -(1 : Matrix (Fin 4) (Fin 4) R) ∧
      (-paramodSympJ R) * paramodSympJ R = 1 ∧
      paramodSympJ R * (-paramodSympJ R) = 1 ∧
      Matrix.det (paramodSympJ R) = 1 := by
  have hT : (paramodSympJ R)ᵀ = -paramodSympJ R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [paramodSympJ, paramodMat4, paramodVec4]
  have hsq := sympJ_mul_sympJ R
  have hnegL : (-paramodSympJ R) * paramodSympJ R = 1 := by rw [Matrix.neg_mul, hsq, neg_neg]
  have hnegR : paramodSympJ R * (-paramodSympJ R) = 1 := by rw [Matrix.mul_neg, hsq, neg_neg]
  have hdet : Matrix.det (paramodSympJ R) = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h0 : paramodSympJ R 0 0 = 0 := rfl
    have h1 : paramodSympJ R 0 1 = 0 := rfl
    have h2 : paramodSympJ R 0 2 = 1 := rfl
    have h3 : paramodSympJ R 0 3 = 0 := rfl
    have hs0 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
    have hs1 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
    have hs2 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
    have hf2 : Fin.succ (2 : Fin 3) = 3 := by decide
    simp only [Fin.isValue, h0, h1, h2, h3, zero_mul, mul_zero, zero_add, add_zero, mul_one,
      Fin.val_two, even_two, Even.neg_one_pow, one_mul, Matrix.det_fin_three,
      Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2, hs0, hs1, hs2]
    simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.of_apply]
    norm_num
  exact ⟨hT, hsq, hnegL, hnegR, hdet⟩

private lemma sympJ_neg_mul {R : Type*} [CommRing R] :
    (-paramodSympJ R) * paramodSympJ R = 1 :=
  (paramod_sympJ_identities R).2.2.1

/-- The general symplectic group $\mathrm{GSp}_4(K)$ over a field $K$: pairs $(g, \mu)$ with
$g \in M_4(K)$, $\mu \in K^\times$, and $g^T J g = \mu J$. -/
@[ext]
structure ParamodGSp4 (K : Type*) [Field K] where
  /-- Underlying $4 \times 4$ matrix over $K$. -/
  mat : Matrix (Fin 4) (Fin 4) K
  /-- Nonzero symplectic similitude scalar $\mu(g) \in K^\times$. -/
  sim : Kˣ
  /-- Symplectic similitude equation $g^T J g = \mu(g) J$. -/
  is_symp : ParamodIsGSp4 mat (sim : K)

private lemma paramodGSp4_mul_symp {K : Type*} [Field K] (g h : ParamodGSp4 K) :
    ParamodIsGSp4 (g.mat * h.mat) ((g.sim * h.sim : Kˣ) : K) := by
  rw [ParamodIsGSp4]
  calc (g.mat * h.mat)ᵀ * paramodSympJ K * (g.mat * h.mat)
      = h.matᵀ * (g.matᵀ * paramodSympJ K * g.mat) * h.mat := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = h.matᵀ * ((g.sim : K) • paramodSympJ K) * h.mat := by rw [g.is_symp]
    _ = (g.sim : K) • (h.matᵀ * paramodSympJ K * h.mat) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((g.sim * h.sim : Kˣ) : K) • paramodSympJ K := by
        rw [h.is_symp, smul_smul, Units.val_mul]

private lemma paramodGSp4_left_inv_mat {K : Type*} [Field K] (g : ParamodGSp4 K) :
    ((g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K)) * g.mat = 1 := by
  calc ((g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K)) * g.mat
      = (g.sim : K)⁻¹ • ((-paramodSympJ K) * (g.matᵀ * paramodSympJ K * g.mat)) := by
        rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = (g.sim : K)⁻¹ • ((-paramodSympJ K) * ((g.sim : K) • paramodSympJ K)) := by rw [g.is_symp]
    _ = 1 := by
        rw [Matrix.mul_smul, sympJ_neg_mul, smul_smul, inv_mul_cancel₀ g.sim.ne_zero, one_smul]

private lemma paramodGSp4_right_inv_mat {K : Type*} [Field K] (g : ParamodGSp4 K) :
    g.mat * ((g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K)) = 1 := by
  rw [mul_eq_one_comm]
  exact paramodGSp4_left_inv_mat g

private lemma paramodGSp4_inv_symp {K : Type*} [Field K] (g : ParamodGSp4 K) :
    ParamodIsGSp4 ((g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K))
      ((g.sim⁻¹ : Kˣ) : K) := by
  rw [ParamodIsGSp4]
  set invM := (g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K)
  have hR : g.mat * invM = 1 := paramodGSp4_right_inv_mat g
  have h1 : invMᵀ * (g.matᵀ * paramodSympJ K * g.mat) * invM = paramodSympJ K := by
    calc invMᵀ * (g.matᵀ * paramodSympJ K * g.mat) * invM
        = (invMᵀ * g.matᵀ) * paramodSympJ K * (g.mat * invM) := by
          simp only [Matrix.mul_assoc]
      _ = (g.mat * invM)ᵀ * paramodSympJ K * (g.mat * invM) := by rw [Matrix.transpose_mul]
      _ = paramodSympJ K := by rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [g.is_symp] at h1
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
  have h2 : (g.sim : K)⁻¹ • ((g.sim : K) • (invMᵀ * paramodSympJ K * invM)) =
      (g.sim : K)⁻¹ • paramodSympJ K := congrArg ((g.sim : K)⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ g.sim.ne_zero, one_smul] at h2
  simpa [Units.val_inv_eq_inv_val] using h2

/-- Explicit `Group` structure on $\mathrm{GSp}_4(K)$ with inverse
$g^{-1} = \mu(g)^{-1}(-J g^T J)$. -/
instance instGroupParamodGSp4 (K : Type*) [Field K] : Group (ParamodGSp4 K) where
  one :=
    { mat := 1
      sim := 1
      is_symp := by rw [ParamodIsGSp4]; simp }
  mul g h :=
    { mat := g.mat * h.mat
      sim := g.sim * h.sim
      is_symp := by exact paramodGSp4_mul_symp g h }
  inv g :=
    { mat := (g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K)
      sim := g.sim⁻¹
      is_symp := by exact paramodGSp4_inv_symp g }
  mul_assoc a b c := by
    ext : 1
    · exact Matrix.mul_assoc a.mat b.mat c.mat
    · exact mul_assoc a.sim b.sim c.sim
  one_mul a := by
    ext : 1
    · exact Matrix.one_mul a.mat
    · exact one_mul a.sim
  mul_one a := by
    ext : 1
    · exact Matrix.mul_one a.mat
    · exact mul_one a.sim
  inv_mul_cancel a := by
    ext : 1
    · exact paramodGSp4_left_inv_mat a
    · exact inv_mul_cancel a.sim

/-- Underlying matrix of the identity element in $\mathrm{GSp}_4(K)$. -/
@[simp]
theorem paramodGSp4_one_mat (K : Type*) [Field K] :
    (1 : ParamodGSp4 K).mat = 1 :=
  rfl

/-- Similitude scalar of the identity element in $\mathrm{GSp}_4(K)$. -/
@[simp]
theorem paramodGSp4_one_sim (K : Type*) [Field K] :
    (1 : ParamodGSp4 K).sim = 1 :=
  rfl

/-- Underlying matrix of a product in $\mathrm{GSp}_4(K)$. -/
@[simp]
theorem paramodGSp4_mul_mat {K : Type*} [Field K] (g h : ParamodGSp4 K) :
    (g * h).mat = g.mat * h.mat :=
  rfl

/-- Similitude scalar of a product in $\mathrm{GSp}_4(K)$. -/
@[simp]
theorem paramodGSp4_mul_sim {K : Type*} [Field K] (g h : ParamodGSp4 K) :
    (g * h).sim = g.sim * h.sim :=
  rfl

/-- Similitude scalar of an inverse in $\mathrm{GSp}_4(K)$. -/
@[simp]
theorem paramodGSp4_inv_sim {K : Type*} [Field K] (g : ParamodGSp4 K) :
    (g⁻¹).sim = g.sim⁻¹ :=
  rfl

/-- Explicit inverse matrix formula $(g^{-1})_{\mathrm{mat}} = \mu(g)^{-1}(-J g^T J)$. -/
theorem paramodGSp4_inv_mat {K : Type*} [Field K] (g : ParamodGSp4 K) :
    (g⁻¹).mat = (g.sim : K)⁻¹ • ((-paramodSympJ K) * g.matᵀ * paramodSympJ K) :=
  rfl

/-- The symplectic similitude character $\mu : \mathrm{GSp}_4(K) \to K^\times$. -/
@[expose]
def paramodSimHom (K : Type*) [Field K] : ParamodGSp4 K →* Kˣ where
  toFun g := g.sim
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Scalar central element $c I_4 \in Z(\mathrm{GSp}_4(K))$ with similitude $c^2$. -/
@[expose]
def paramodCenterMat {K : Type*} [Field K] (c : Kˣ) : ParamodGSp4 K where
  mat := (c : K) • (1 : Matrix (Fin 4) (Fin 4) K)
  sim := c * c
  is_symp := by
    rw [ParamodIsGSp4]
    simp [smul_smul]

/-- Central embedding $K^\times \to \mathrm{GSp}_4(K)$, $c \mapsto c I_4$. -/
@[expose]
def paramodCenterHom (K : Type*) [Field K] : Kˣ →* ParamodGSp4 K where
  toFun := paramodCenterMat
  map_one' := by
    ext : 1 <;> simp [paramodCenterMat]
  map_mul' a b := by
    ext : 1
    · simp only [paramodCenterMat, paramodGSp4_mul_mat, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Units.val_mul, mul_comm]
    · simp only [paramodCenterMat, paramodGSp4_mul_sim]
      ac_rfl

/-- The scalar center subgroup $Z(\mathrm{GSp}_4(K)) = \{ c I_4 \mid c \in K^\times \}$. -/
@[expose]
def paramodCenterSubgroup (K : Type*) [Field K] : Subgroup (ParamodGSp4 K) :=
  (paramodCenterHom K).range

/-- Scalar elements $c I_4$ lie in the center of $\mathrm{GSp}_4(K)$, have similitude $c^2$, and
satisfy injectivity of $c \mapsto c I_4$. -/
theorem paramod_gsp4_center_comm_and_sim (K : Type*) [Field K] (c : Kˣ) (g : ParamodGSp4 K) :
    paramodCenterMat c * g = g * paramodCenterMat c ∧
      paramodSimHom K (paramodCenterMat c) = c * c ∧
      (∀ d : Kˣ, paramodCenterMat c = paramodCenterMat d → c = d) := by
  refine ⟨?_, rfl, ?_⟩
  · ext : 1
    · simp [paramodCenterMat]
    · simp [paramodCenterMat, mul_comm]
  · intro d hcd
    have h00 := congrFun (congrFun (congrArg ParamodGSp4.mat hcd) 0) 0
    simp only [paramodCenterMat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    exact Units.ext h00

end GSp4OverFields

/-! ### 2. Local Paramodular Subgroups $K(p^n) \subset \mathrm{GSp}_4(\mathbb{Q}_p)$ -/

section ParamodularGroup

/-- The $4 \times 4$ Roberts--Schmidt valuation exponent matrix $E(n)$ defining $K(p^n)$:
entries $(0, 1), (2, 1), (3, 0), (3, 1), (3, 2)$ require $p^n \mathbb{Z}_p$, entry $(1, 3)$
permits $p^{-n} \mathbb{Z}_p$, and all other entries lie in $\mathbb{Z}_p$. -/
@[expose]
def paramodExp (n : ℕ) (i j : Fin 4) : ℤ :=
  paramodVec4
    (paramodVec4 0 (n : ℤ) 0 0 j)
    (paramodVec4 0 0 0 (-(n : ℤ)) j)
    (paramodVec4 0 (n : ℤ) 0 0 j)
    (paramodVec4 (n : ℤ) (n : ℤ) (n : ℤ) 0 j) i

/-- Symplectic index involution $\tau = (0\;2)(1\;3)$ induced by $J = \begin{pmatrix} 0 & I_2 \\
-I_2 & 0 \end{pmatrix}$. -/
@[expose]
def paramodSympIdx (i : Fin 4) : Fin 4 :=
  paramodVec4 2 3 0 1 i

/-- Multiplicative order inequality $E(n)_{ik} + E(n)_{kj} \ge E(n)_{ij}$, symplectic-transpose
invariance $E(n)_{\tau(j), \tau(i)} = E(n)_{ij}$, and diagonal vanishing $E(n)_{ii} = 0$. -/
theorem paramod_exp_triangle_and_symp_symmetry (n : ℕ) :
    (∀ i j k : Fin 4, paramodExp n i j ≤ paramodExp n i k + paramodExp n k j) ∧
      (∀ i j : Fin 4, paramodExp n (paramodSympIdx j) (paramodSympIdx i) = paramodExp n i j) ∧
      (∀ i : Fin 4, paramodExp n i i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [paramodExp, paramodVec4] <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

/-- Entrywise $p$-adic norm membership condition $\|g_{ij}\|_p \le p^{-E(n)_{ij}}$ for
$g \in M_4(\mathbb{Q}_p)$. -/
@[expose]
def ParamodMemEntries (p : ℕ) [Fact p.Prime] (n : ℕ) (g : Matrix (Fin 4) (Fin 4) ℚ_[p]) : Prop :=
  ∀ i j : Fin 4, ‖g i j‖ ≤ (p : ℝ) ^ (-paramodExp n i j)

/-- Explicit $2 \times 2$ block-matrix membership characterization of $K(p^n)$:
block $A$ has $A_{01} \in p^n \mathbb{Z}_p$, block $B$ has $B_{11} \in p^{-n} \mathbb{Z}_p$,
block $C$ has $C_{01}, C_{10}, C_{11} \in p^n \mathbb{Z}_p$, block $D$ has $D_{10} \in p^n
\mathbb{Z}_p$, and all other entries lie in $\mathbb{Z}_p$. -/
@[expose]
def ParamodBlockChar (p : ℕ) [Fact p.Prime] (n : ℕ) (g : Matrix (Fin 4) (Fin 4) ℚ_[p]) : Prop :=
  (‖g 0 0‖ ≤ 1 ∧ ‖g 0 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖g 1 0‖ ≤ 1 ∧ ‖g 1 1‖ ≤ 1) ∧
    (‖g 0 2‖ ≤ 1 ∧ ‖g 0 3‖ ≤ 1 ∧ ‖g 1 2‖ ≤ 1 ∧ ‖g 1 3‖ ≤ (p : ℝ) ^ (n : ℤ)) ∧
    (‖g 2 0‖ ≤ 1 ∧ ‖g 2 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧
      ‖g 3 0‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖g 3 1‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
    (‖g 2 2‖ ≤ 1 ∧ ‖g 2 3‖ ≤ 1 ∧ ‖g 3 2‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ∧ ‖g 3 3‖ ≤ 1)

/-- Membership in the $(1, p^n)$-polarized lattice
$L_n = \mathbb{Z}_p^3 \oplus p^n \mathbb{Z}_p \subset \mathbb{Q}_p^4$. -/
@[expose]
def ParamodInLattice (p : ℕ) [Fact p.Prime] (n : ℕ) (v : Fin 4 → ℚ_[p]) : Prop :=
  ‖v 0‖ ≤ 1 ∧ ‖v 1‖ ≤ 1 ∧ ‖v 2‖ ≤ 1 ∧ ‖v 3‖ ≤ (p : ℝ) ^ (-(n : ℤ))

/-- Membership in the dual lattice
$L_n^\vee = \mathbb{Z}_p \oplus p^{-n} \mathbb{Z}_p \oplus \mathbb{Z}_p^2$. -/
@[expose]
def ParamodInDualLattice (p : ℕ) [Fact p.Prime] (n : ℕ) (v : Fin 4 → ℚ_[p]) : Prop :=
  ‖v 0‖ ≤ 1 ∧ ‖v 1‖ ≤ (p : ℝ) ^ (n : ℤ) ∧ ‖v 2‖ ≤ 1 ∧ ‖v 3‖ ≤ 1

/-- Positivity $(0 : \mathbb{R}) < p$ for a prime $p$. -/
theorem paramod_padic_pos_real (p : ℕ) [hp : Fact p.Prime] : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.pos

/-- Strict inequality $(1 : \mathbb{R}) < p$ for a prime $p$. -/
theorem paramod_padic_one_lt_real (p : ℕ) [hp : Fact p.Prime] : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

/-- Monotonicity of integer powers of a prime $p$ in $\mathbb{R}$. -/
theorem paramod_padic_zpow_mono {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : a ≤ b) :
    (p : ℝ) ^ a ≤ (p : ℝ) ^ b :=
  zpow_le_zpow_right₀ (paramod_padic_one_lt_real p).le h

/-- Nonnegativity of integer powers of a prime $p$ in $\mathbb{R}$. -/
theorem paramod_padic_zpow_nonneg (p : ℕ) [Fact p.Prime] (k : ℤ) : 0 ≤ (p : ℝ) ^ k :=
  zpow_nonneg (paramod_padic_pos_real p).le k

/-- Ultrametric upper bound for a sum of $4$ elements of $\mathbb{Q}_p$. -/
theorem paramod_padic_sum_fin4_le {p : ℕ} [Fact p.Prime] (f : Fin 4 → ℚ_[p]) {B : ℝ}
    (hB : ∀ k : Fin 4, ‖f k‖ ≤ B) : ‖∑ k : Fin 4, f k‖ ≤ B := by
  rw [Fin.sum_univ_four]
  have h01 := (Padic.nonarchimedean (f 0) (f 1)).trans (max_le (hB 0) (hB 1))
  have h012 := (Padic.nonarchimedean _ (f 2)).trans (max_le h01 (hB 2))
  exact (Padic.nonarchimedean _ (f 3)).trans (max_le h012 (hB 3))

/-- Ultrametric upper bound for a sum of $3$ elements of $\mathbb{Q}_p$. -/
theorem paramod_padic_three_le {p : ℕ} [Fact p.Prime] {a b c : ℚ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) : ‖a + b + c‖ ≤ B :=
  (Padic.nonarchimedean _ c).trans (max_le ((Padic.nonarchimedean a b).trans (max_le ha hb)) hc)

/-- Strict ultrametric bound $\|a + b - c - d\|_p < 1$ when each summand has norm $< 1$. -/
theorem paramod_padic_four_lt_one {p : ℕ} [Fact p.Prime] {a b c d : ℚ_[p]}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    ‖a + b - c - d‖ < 1 := by
  have h1 := (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)
  have h2 : ‖a + b + -c‖ < 1 :=
    (Padic.nonarchimedean _ (-c)).trans_lt (max_lt h1 (by simpa [norm_neg] using hc))
  have h3 : ‖a + b + -c + -d‖ < 1 :=
    (Padic.nonarchimedean _ (-d)).trans_lt (max_lt h2 (by simpa [norm_neg] using hd))
  simpa [sub_eq_add_neg] using h3

private lemma paramodMemEntries_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ParamodMemEntries p n (1 : Matrix (Fin 4) (Fin 4) ℚ_[p]) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    have h0 := (paramod_exp_triangle_and_symp_symmetry n).2.2 i
    simp [h0]
  · simp only [Matrix.one_apply_ne hij, norm_zero]
    exact paramod_padic_zpow_nonneg p _

private lemma paramodMemEntries_mul {p : ℕ} [Fact p.Prime] {n : ℕ}
    {g h : Matrix (Fin 4) (Fin 4) ℚ_[p]}
    (hg : ParamodMemEntries p n g) (hh : ParamodMemEntries p n h) :
    ParamodMemEntries p n (g * h) := by
  intro i j
  rw [Matrix.mul_apply]
  apply paramod_padic_sum_fin4_le
  intro k
  rw [norm_mul]
  have hmul := mul_le_mul (hg i k) (hh k j) (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
  have hadd : (p : ℝ) ^ (-paramodExp n i k) * (p : ℝ) ^ (-paramodExp n k j) =
      (p : ℝ) ^ (-(paramodExp n i k + paramodExp n k j)) := by
    rw [← zpow_add₀ (paramod_padic_pos_real p).ne']; congr 1; ring
  have htri : -(paramodExp n i k + paramodExp n k j) ≤ -paramodExp n i j :=
    neg_le_neg ((paramod_exp_triangle_and_symp_symmetry n).1 i j k)
  exact hmul.trans (hadd.le.trans (paramod_padic_zpow_mono htri))

private lemma symp_adj_norm_eq {p : ℕ} [Fact p.Prime] (g : Matrix (Fin 4) (Fin 4) ℚ_[p])
    (i j : Fin 4) :
    ‖((-paramodSympJ ℚ_[p]) * gᵀ * paramodSympJ ℚ_[p]) i j‖ =
      ‖g (paramodSympIdx j) (paramodSympIdx i)‖ := by
  fin_cases i <;> fin_cases j <;>
    simp [paramodSympJ, paramodMat4, paramodVec4, paramodSympIdx, Matrix.mul_apply,
      Fin.sum_univ_four]

private lemma paramodMemEntries_inv {p : ℕ} [Fact p.Prime] {n : ℕ} (g : ParamodGSp4 ℚ_[p])
    (hsim : ‖(g.sim : ℚ_[p])‖ = 1) (hg : ParamodMemEntries p n g.mat) :
    ParamodMemEntries p n (g⁻¹).mat := by
  intro i j
  rw [paramodGSp4_inv_mat, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hsim, inv_one,
    one_mul, symp_adj_norm_eq, ← (paramod_exp_triangle_and_symp_symmetry n).2.1 i j]
  exact hg (paramodSympIdx j) (paramodSympIdx i)

/-- The local paramodular subgroup $K(p^n) \subset \mathrm{GSp}_4(\mathbb{Q}_p)$ for a prime $p$
and level $n \ge 0$: matrices $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$ with unit similitude
$\|\mu(g)\|_p = 1$ and entrywise bounds $\|g_{ij}\|_p \le p^{-E(n)_{ij}}$. -/
@[expose]
def paramodGroup (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (ParamodGSp4 ℚ_[p]) where
  carrier := { g | ‖(g.sim : ℚ_[p])‖ = 1 ∧ ParamodMemEntries p n g.mat }
  one_mem' := by exact ⟨by simp, paramodMemEntries_one p n⟩
  mul_mem' {g h} hg hh := by
    exact ⟨by simp [norm_mul, hg.1, hh.1], paramodMemEntries_mul hg.2 hh.2⟩
  inv_mem' {g} hg := by
    exact ⟨by simp [norm_inv, hg.1], paramodMemEntries_inv g hg.1 hg.2⟩

/-- Membership characterization for `paramodGroup`: $g \in K(p^n)$ iff $\|\mu(g)\|_p = 1$ and
`ParamodMemEntries p n g.mat`. -/
theorem paramodGroup_mem_iff (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ParamodGSp4 ℚ_[p]) :
    g ∈ paramodGroup p n ↔ ‖(g.sim : ℚ_[p])‖ = 1 ∧ ParamodMemEntries p n g.mat :=
  Iff.rfl

private lemma paramodMemEntries_iff_blockChar {p : ℕ} [Fact p.Prime] (n : ℕ)
    (g : Matrix (Fin 4) (Fin 4) ℚ_[p]) :
    ParamodMemEntries p n g ↔ ParamodBlockChar p n g := by
  constructor
  · intro hg
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · simpa [paramodExp, paramodVec4] using hg 0 0
    · simpa [paramodExp, paramodVec4] using hg 0 1
    · simpa [paramodExp, paramodVec4] using hg 1 0
    · simpa [paramodExp, paramodVec4] using hg 1 1
    · simpa [paramodExp, paramodVec4] using hg 0 2
    · simpa [paramodExp, paramodVec4] using hg 0 3
    · simpa [paramodExp, paramodVec4] using hg 1 2
    · simpa [paramodExp, paramodVec4] using hg 1 3
    · simpa [paramodExp, paramodVec4] using hg 2 0
    · simpa [paramodExp, paramodVec4] using hg 2 1
    · simpa [paramodExp, paramodVec4] using hg 3 0
    · simpa [paramodExp, paramodVec4] using hg 3 1
    · simpa [paramodExp, paramodVec4] using hg 2 2
    · simpa [paramodExp, paramodVec4] using hg 2 3
    · simpa [paramodExp, paramodVec4] using hg 3 2
    · simpa [paramodExp, paramodVec4] using hg 3 3
  · rintro ⟨⟨h00, h01, h10, h11⟩, ⟨h02, h03, h12, h13⟩,
      ⟨h20, h21, h30, h31⟩, ⟨h22, h23, h32, h33⟩⟩ i j
    fin_cases i <;> fin_cases j <;> dsimp [paramodExp, paramodVec4]
    all_goals first
      | rwa [zpow_zero]
      | rwa [neg_neg]
      | assumption

private lemma paramod_mulVec_bound {p : ℕ} [Fact p.Prime] {n : ℕ}
    {g : Matrix (Fin 4) (Fin 4) ℚ_[p]} (hg : ParamodMemEntries p n g)
    {v : Fin 4 → ℚ_[p]} {w : Fin 4 → ℤ} (hv : ∀ j, ‖v j‖ ≤ (p : ℝ) ^ (-w j))
    (i : Fin 4) (e : ℤ) (he : ∀ j, e ≤ paramodExp n i j + w j) :
    ‖g.mulVec v i‖ ≤ (p : ℝ) ^ (-e) := by
  rw [Matrix.mulVec, dotProduct]
  apply paramod_padic_sum_fin4_le
  intro j
  rw [norm_mul]
  have hm := mul_le_mul (hg i j) (hv j) (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
  rw [← zpow_add₀ (paramod_padic_pos_real p).ne'] at hm
  exact hm.trans (paramod_padic_zpow_mono (by have := he j; omega))

private lemma paramodMemEntries_iff_lattice {p : ℕ} [Fact p.Prime] (n : ℕ)
    (g : Matrix (Fin 4) (Fin 4) ℚ_[p]) :
    ParamodMemEntries p n g ↔
      (∀ v, ParamodInLattice p n v → ParamodInLattice p n (g.mulVec v)) ∧
        (∀ v, ParamodInDualLattice p n v → ParamodInDualLattice p n (g.mulVec v)) := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  constructor
  · intro hg
    refine ⟨fun v ⟨hv0, hv1, hv2, hv3⟩ ↦ ?_, fun v ⟨hv0, hv1, hv2, hv3⟩ ↦ ?_⟩
    · have hv : ∀ j : Fin 4, ‖v j‖ ≤ (p : ℝ) ^ (-paramodVec4 0 0 0 (n : ℤ) j) := by
        intro j; fin_cases j <;> dsimp [paramodVec4] <;>
          first | rwa [zpow_zero] | assumption
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using paramod_mulVec_bound hg hv 0 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · simpa using paramod_mulVec_bound hg hv 1 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · simpa using paramod_mulVec_bound hg hv 2 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · exact paramod_mulVec_bound hg hv 3 n
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
    · have hv : ∀ j : Fin 4, ‖v j‖ ≤ (p : ℝ) ^ (-paramodVec4 0 (-(n : ℤ)) 0 0 j) := by
        intro j; fin_cases j <;> dsimp [paramodVec4] <;>
          first | rwa [zpow_zero] | rwa [neg_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using paramod_mulVec_bound hg hv 0 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · simpa using paramod_mulVec_bound hg hv 1 (-n)
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · simpa using paramod_mulVec_bound hg hv 2 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
      · simpa using paramod_mulVec_bound hg hv 3 0
          (fun j ↦ by fin_cases j <;> dsimp [paramodExp, paramodVec4] <;> omega)
  · rintro ⟨hlat, hdual⟩
    have h0 := hlat ![1, 0, 0, 0] ⟨by simp, by simp, by simp, by simp⟩
    have h2 := hlat ![0, 0, 1, 0] ⟨by simp, by simp, by simp, by simp⟩
    have h3 := hdual ![0, 0, 0, 1] ⟨by simp, by simp, by simp, by simp⟩
    have h1L := hlat ![0, 1, 0, 0] ⟨by simp, by simp, by simp, by simp⟩
    have h1D := hdual ![0, (p : ℚ_[p]) ^ (-(n : ℤ)), 0, 0]
      ⟨by simp, by simp, by simp, by simp⟩
    simp only [ParamodInLattice, ParamodInDualLattice, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, add_zero, zero_add] at h0 h2 h3 h1L h1D
    have hsc : ∀ x : ℚ_[p], ‖x * (p : ℚ_[p]) ^ (-(n : ℤ))‖ ≤ 1 →
        ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      intro x hx
      rw [norm_mul, Padic.norm_p_zpow, neg_neg] at hx
      calc ‖x‖ = (‖x‖ * (p : ℝ) ^ (n : ℤ)) * (p : ℝ) ^ (-(n : ℤ)) := by
            rw [mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, mul_one]
        _ ≤ 1 * (p : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right hx (paramod_padic_zpow_nonneg p _)
        _ = (p : ℝ) ^ (-(n : ℤ)) := one_mul _
    rw [paramodMemEntries_iff_blockChar]
    exact ⟨⟨h0.1, hsc _ h1D.1, h0.2.1, h1L.2.1⟩,
      ⟨h2.1, h3.1, h2.2.1, h3.2.1⟩,
      ⟨h0.2.2.1, hsc _ h1D.2.2.1, h0.2.2.2, hsc _ h1D.2.2.2⟩,
      ⟨h2.2.2.1, h3.2.2.1, h2.2.2.2, h3.2.2.2⟩⟩

/-- Three-way characterization of local paramodular group membership: $g \in K(p^n)$ holds iff
$\mu(g) \in \mathbb{Z}_p^\times$ and $g$ satisfies `ParamodBlockChar`, iff
$\mu(g) \in \mathbb{Z}_p^\times$ and $g$ preserves both $L_n$ and $L_n^\vee$. -/
theorem paramod_mem_iff_blockChar_and_lattice (p : ℕ) [Fact p.Prime] (n : ℕ)
    (g : ParamodGSp4 ℚ_[p]) :
    (g ∈ paramodGroup p n ↔ ‖(g.sim : ℚ_[p])‖ = 1 ∧ ParamodBlockChar p n g.mat) ∧
      (g ∈ paramodGroup p n ↔
        ‖(g.sim : ℚ_[p])‖ = 1 ∧
          (∀ v, ParamodInLattice p n v → ParamodInLattice p n (g.mat.mulVec v)) ∧
          (∀ v, ParamodInDualLattice p n v → ParamodInDualLattice p n (g.mat.mulVec v))) :=
  ⟨and_congr_right fun _ ↦ paramodMemEntries_iff_blockChar n g.mat,
    and_congr_right fun _ ↦ paramodMemEntries_iff_lattice n g.mat⟩

/-- At level $n = 0$, the paramodular group $K(1)$ coincides with $\mathrm{GSp}_4(\mathbb{Z}_p)$. -/
theorem paramod_level_zero_eq_integral (p : ℕ) [Fact p.Prime] (g : ParamodGSp4 ℚ_[p]) :
    g ∈ paramodGroup p 0 ↔ ‖(g.sim : ℚ_[p])‖ = 1 ∧ ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  have h0 : paramodExp 0 i j = 0 := by fin_cases i <;> fin_cases j <;> rfl
  simp [h0]

end ParamodularGroup

/-! ### 3. Explicit Coset Generators, Non-Nesting, and $p$-Adic Reduction API -/

section CosetGeneratorsAndReductions

/-- Natural integers have $p$-adic norm at most $1$. -/
private lemma paramod_padic_natCast_le_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(k : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (k : ℤ)

/-- Norm bound $\|k \cdot p^e\|_p \le p^{-e}$ for $k \in \mathbb{N}$ and $e \in \mathbb{Z}$. -/
theorem paramod_padic_nat_mul_zpow_le (p : ℕ) [Fact p.Prime] (k : ℕ) (e : ℤ) :
    ‖(k : ℚ_[p]) * (p : ℚ_[p]) ^ e‖ ≤ (p : ℝ) ^ (-e) := by
  rw [norm_mul, Padic.norm_p_zpow]
  simpa using mul_le_mul_of_nonneg_right (paramod_padic_natCast_le_one p k)
    (paramod_padic_zpow_nonneg p (-e))

/-- Unipotent coset matrix $r_{n+1}(c) \in \mathrm{Sp}_4(\mathbb{Q}_p) \cap K(p^{n+1})$ adding
$c p^{-(n+1)}$ in position $(1, 3)$. -/
@[expose]
noncomputable def paramodCosetR (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 1 0 0 0)
    (paramodVec4 0 1 0 ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ))))
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 0 0 1)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- Symplectic Weyl coset matrix $s_n \in \mathrm{Sp}_4(\mathbb{Q}_p) \cap K(p^n)$ swapping
$e_1 \mapsto p^n e_3$ and $e_3 \mapsto -p^{-n} e_1$. -/
@[expose]
noncomputable def paramodCosetS (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 1 0 0 0)
    (paramodVec4 0 0 0 (-((p : ℚ_[p]) ^ (-(n : ℤ)))))
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 ((p : ℚ_[p]) ^ (n : ℤ)) 0 0)
  sim := 1
  is_symp := by
    have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hmul : (p : ℚ_[p]) ^ (n : ℤ) * (p : ℚ_[p]) ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ hpq, add_neg_cancel, zpow_zero]
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]
    all_goals
      simp only [mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_zero,
        mul_one]
    · exact hmul
    · rw [mul_comm]; exact congrArg Neg.neg hmul

/-- Unipotent Heisenberg coset matrix $t_n(a, b, c) \in \mathrm{Sp}_4(\mathbb{Q}_p) \cap K(p^n)$
for $(a, b, c) \in \mathbb{F}_p^3$. -/
@[expose]
noncomputable def paramodCosetT (p : ℕ) [Fact p.Prime] (n : ℕ) (a b c : ZMod p) :
    ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 1 ((a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) 0 0)
    (paramodVec4 0 1 0 0)
    (paramodVec4 0 ((b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) 1 0)
    (paramodVec4 ((b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ))
      ((c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ))
      (-((a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ))) 1)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- Integral unipotent matrix $U_1(a, b) \in \mathrm{Sp}_4(\mathbb{Z}_p) \cap K(p^n)$ (valid
uniformly for all $n \ge 0$). -/
@[expose]
noncomputable def paramodCosetU (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ParamodGSp4 ℚ_[p] where
  mat := paramodMat4
    (paramodVec4 1 0 0 (a.val : ℚ_[p]))
    (paramodVec4 (-(b.val : ℚ_[p])) 1 (a.val : ℚ_[p]) 0)
    (paramodVec4 0 0 1 (b.val : ℚ_[p]))
    (paramodVec4 0 0 0 1)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- Coordinate-pair swap matrix $w_{\mathrm{swap}} \in \mathrm{Sp}_4(K)$ exchanging
$(e_0, e_2) \leftrightarrow (e_1, e_3)$. -/
@[expose]
def paramodSwapW (K : Type*) [Field K] : ParamodGSp4 K where
  mat := paramodMat4
    (paramodVec4 0 1 0 0)
    (paramodVec4 1 0 0 0)
    (paramodVec4 0 0 0 1)
    (paramodVec4 0 0 1 0)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- Unipotent shear in the $(e_0, e_2)$ symplectic plane inside $\mathrm{Sp}_4(K)$. -/
@[expose]
def paramodShear02 (K : Type*) [Field K] (a : K) : ParamodGSp4 K where
  mat := paramodMat4
    (paramodVec4 1 0 a 0)
    (paramodVec4 0 1 0 0)
    (paramodVec4 0 0 1 0)
    (paramodVec4 0 0 0 1)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- Symplectic Weyl reflection in the $(e_0, e_2)$ plane inside $\mathrm{Sp}_4(K)$. -/
@[expose]
def paramodWeyl02 (K : Type*) [Field K] : ParamodGSp4 K where
  mat := paramodMat4
    (paramodVec4 0 0 (-1) 0)
    (paramodVec4 0 1 0 0)
    (paramodVec4 1 0 0 0)
    (paramodVec4 0 0 0 1)
  sim := 1
  is_symp := by
    rw [ParamodIsGSp4]; ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, Units.val_one, one_smul]; ring)

/-- The unipotent coset matrix $r_{n+1}(c)$ belongs to $K(p^{n+1})$. -/
theorem paramodCosetR_mem (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    paramodCosetR p n c ∈ paramodGroup p (n + 1) := by
  refine ⟨by simp [paramodCosetR], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [paramodCosetR, paramodExp, paramodMat4, paramodVec4]
  all_goals first
    | (rw [norm_one, zpow_zero])
    | (rw [norm_zero]; exact paramod_padic_zpow_nonneg p _)
    | simpa [Nat.cast_add, Nat.cast_one] using
        paramod_padic_nat_mul_zpow_le p c.val (-(n + 1 : ℤ))

/-- The symplectic Weyl coset matrix $s_n$ belongs to $K(p^n)$. -/
theorem paramodCosetS_mem (p : ℕ) [Fact p.Prime] (n : ℕ) :
    paramodCosetS p n ∈ paramodGroup p n := by
  refine ⟨by simp [paramodCosetS], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [paramodCosetS, paramodExp, paramodMat4, paramodVec4]
  all_goals first
    | (rw [norm_one, zpow_zero])
    | (rw [norm_zero]; exact paramod_padic_zpow_nonneg p _)
    | (rw [Padic.norm_p_zpow])
    | (rw [norm_neg, Padic.norm_p_zpow, neg_neg])

/-- The Heisenberg coset matrix $t_n(a, b, c)$ belongs to $K(p^n)$. -/
theorem paramodCosetT_mem (p : ℕ) [Fact p.Prime] (n : ℕ) (a b c : ZMod p) :
    paramodCosetT p n a b c ∈ paramodGroup p n := by
  refine ⟨by simp [paramodCosetT], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [paramodCosetT, paramodExp, paramodMat4, paramodVec4]
  all_goals first
    | (rw [norm_one, zpow_zero])
    | (rw [norm_zero]; exact paramod_padic_zpow_nonneg p _)
    | exact paramod_padic_nat_mul_zpow_le p _ _
    | (rw [norm_neg]; exact paramod_padic_nat_mul_zpow_le p _ _)

/-- The integral unipotent matrix $U_1(a, b)$ belongs to $K(p^n)$ for every $n \ge 0$. -/
theorem paramodCosetU_mem (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : ZMod p) :
    paramodCosetU p a b ∈ paramodGroup p n := by
  refine ⟨by simp [paramodCosetU], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [paramodCosetU, paramodExp, paramodMat4, paramodVec4, Matrix.of_apply, neg_zero,
      zpow_zero, norm_zero, norm_one, norm_neg]
  all_goals first
    | exact le_rfl
    | exact zero_le_one
    | exact paramod_padic_zpow_nonneg p _
    | exact paramod_padic_natCast_le_one p _

/-- The coordinate-pair swap matrix $w_{\mathrm{swap}}$ belongs to $K(1)$. -/
theorem paramodSwapW_mem_K1 (p : ℕ) [Fact p.Prime] :
    paramodSwapW ℚ_[p] ∈ paramodGroup p 0 := by
  rw [paramod_level_zero_eq_integral]
  refine ⟨by simp [paramodSwapW], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp [paramodSwapW, paramodMat4, paramodVec4]
  all_goals first | (rw [norm_one]) | (rw [norm_zero]; exact zero_le_one)

/-- The integral $(e_0, e_2)$-shear matrix belongs to $K(1)$. -/
theorem paramodShear02_mem_K1 (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    paramodShear02 ℚ_[p] (a.val : ℚ_[p]) ∈ paramodGroup p 0 := by
  rw [paramod_level_zero_eq_integral]
  refine ⟨by simp [paramodShear02], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp [paramodShear02, paramodMat4, paramodVec4]
  all_goals first
    | (rw [norm_one])
    | (rw [norm_zero]; exact zero_le_one)
    | exact paramod_padic_natCast_le_one p a.val

/-- The $(e_0, e_2)$-Weyl reflection matrix belongs to $K(1)$. -/
theorem paramodWeyl02_mem_K1 (p : ℕ) [Fact p.Prime] :
    paramodWeyl02 ℚ_[p] ∈ paramodGroup p 0 := by
  rw [paramod_level_zero_eq_integral]
  refine ⟨by simp [paramodWeyl02], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp [paramodWeyl02, paramodMat4, paramodVec4]
  all_goals first
    | (rw [norm_one])
    | (rw [norm_neg, norm_one])
    | (rw [norm_zero]; exact zero_le_one)

/-- The local paramodular groups are strictly non-nested: for every prime $p$ and every $n \ge 0$,
neither $K(p^{n+1}) \subseteq K(p^n)$ nor $K(p^n) \subseteq K(p^{n+1})$ holds. -/
theorem paramod_non_nested (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (∃ g, g ∈ paramodGroup p (n + 1) ∧ g ∉ paramodGroup p n) ∧
      (∃ g, g ∈ paramodGroup p n ∧ g ∉ paramodGroup p (n + 1)) := by
  have hp1 := paramod_padic_one_lt_real p
  refine ⟨⟨paramodCosetS p (n + 1), paramodCosetS_mem p (n + 1), ?_⟩,
    ⟨paramodCosetT p n 1 0 0, paramodCosetT_mem p n 1 0 0, ?_⟩⟩
  · intro hmem
    have h13 := hmem.2 1 3
    simp only [paramodCosetS, paramodExp, paramodMat4, paramodVec4, Matrix.of_apply, norm_neg,
      Padic.norm_p_zpow, neg_neg, Nat.cast_add, Nat.cast_one] at h13
    have hlt : (p : ℝ) ^ (n : ℤ) < (p : ℝ) ^ ((n : ℤ) + 1) := zpow_lt_zpow_right₀ hp1 (by omega)
    linarith
  · intro hmem
    have h01 := hmem.2 0 1
    have hval1 : ((1 : ZMod p).val : ℚ_[p]) = 1 := by
      have : NeZero p := ⟨hp.out.ne_zero⟩
      rw [ZMod.val_one, Nat.cast_one]
    simp only [paramodCosetT, paramodExp, paramodMat4, paramodVec4, Matrix.of_apply, hval1,
      one_mul, Padic.norm_p_zpow, Nat.cast_add, Nat.cast_one] at h01
    have hlt : (p : ℝ) ^ (-((n : ℤ) + 1)) < (p : ℝ) ^ (-(n : ℤ)) :=
      zpow_lt_zpow_right₀ hp1 (by omega)
    linarith

/-- Strict $p$-adic norm $< 1$ implies norm $\le p^{-1}$. -/
theorem paramod_norm_lt_one_le_inv {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using hx)

/-- Residue-field approximation: given $\|x\|_p \le p^k$ and $\|y\|_p = p^k$, there exists
$c \in \mathbb{F}_p$ with $\|x - c y\|_p \le p^{k - 1}$. -/
theorem paramod_approx_div {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} {k : ℤ}
    (hx : ‖x‖ ≤ (p : ℝ) ^ k) (hy : ‖y‖ = (p : ℝ) ^ k) :
    ∃ c : ZMod p, ‖x - (c.val : ℚ_[p]) * y‖ ≤ (p : ℝ) ^ (k - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hyne : y ≠ 0 := fun hz ↦ by
    rw [hz, norm_zero] at hy
    linarith [zpow_pos (paramod_padic_pos_real p) k]
  have hzle : ‖x * y⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hy]
    calc ‖x‖ * ((p : ℝ) ^ k)⁻¹ ≤ (p : ℝ) ^ k * ((p : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr (paramod_padic_zpow_nonneg p k))
      _ = 1 := mul_inv_cancel₀ (zpow_ne_zero k hp0)
  let z : ℤ_[p] := ⟨x * y⁻¹, hzle⟩
  have hspec := PadicInt.zmodRepr_spec z
  refine ⟨(PadicInt.zmodRepr z : ZMod p), ?_⟩
  have hmem : ‖z - (PadicInt.zmodRepr z : ℤ_[p])‖ < 1 := by
    have hs := hspec.2
    rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hs
  have hval : ((PadicInt.zmodRepr z : ZMod p).val : ℚ_[p]) = (PadicInt.zmodRepr z : ℚ_[p]) := by
    rw [ZMod.val_natCast_of_lt hspec.1]
  have hlt : ‖x * y⁻¹ - ((PadicInt.zmodRepr z : ZMod p).val : ℚ_[p])‖ < 1 := by
    rw [hval]
    exact hmem
  have hfac : x - ((PadicInt.zmodRepr z : ZMod p).val : ℚ_[p]) * y =
      (x * y⁻¹ - ((PadicInt.zmodRepr z : ZMod p).val : ℚ_[p])) * y := by field_simp [hyne]
  rw [hfac, norm_mul, hy]
  calc ‖x * y⁻¹ - ((PadicInt.zmodRepr z : ZMod p).val : ℚ_[p])‖ * (p : ℝ) ^ k
      ≤ (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (paramod_norm_lt_one_le_inv hlt) (paramod_padic_zpow_nonneg p k)
    _ = (p : ℝ) ^ (k - 1) := by rw [← zpow_add₀ hp0]; congr 1; omega

/-- Residue equality criterion in $\mathbb{F}_p$ under $1$-unit scaling in $\mathbb{Q}_p$. -/
theorem paramod_zmod_scale_eq {p : ℕ} [Fact p.Prime] {u : ℚ_[p]} {k : ℤ} {x y : ZMod p}
    (hu : ‖u - 1‖ < 1)
    (hxy : ‖(y.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-k) -
        u * ((x.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-k))‖ ≤ (p : ℝ) ^ (k - 1)) : x = y := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have h1 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    simpa using zpow_lt_zpow_right₀ (paramod_padic_one_lt_real p) (by norm_num : (-1 : ℤ) < 0)
  have hfac : (y.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-k) -
      u * ((x.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-k)) =
      ((y.val : ℚ_[p]) - u * (x.val : ℚ_[p])) * (p : ℚ_[p]) ^ (-k) := by ring
  rw [hfac, norm_mul, Padic.norm_p_zpow, neg_neg] at hxy
  have hbase : ‖(y.val : ℚ_[p]) - u * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hxy (paramod_padic_zpow_nonneg p (-k))
    rw [mul_assoc, ← zpow_add₀ hp0, ← zpow_add₀ hp0] at hm
    have he1 : k + -k = 0 := by ring
    have he2 : k - 1 + -k = -1 := by ring
    rw [he1, zpow_zero, mul_one, he2] at hm
    exact hm
  have hdiff : (y.val : ℚ_[p]) - (x.val : ℚ_[p]) =
      ((y.val : ℚ_[p]) - u * (x.val : ℚ_[p])) + (u - 1) * (x.val : ℚ_[p]) := by ring
  have hlt : ‖(((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℚ_[p])‖ < 1 := by
    push_cast; rw [hdiff]
    have h2 : ‖(u - 1) * (x.val : ℚ_[p])‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (paramod_padic_natCast_le_one p x.val)
        (norm_nonneg _)).trans_lt (by linarith)
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt (hbase.trans_lt h1) h2)
  rw [Padic.norm_intCast_lt_one_iff] at hlt
  have heq : ((y.val : ℤ) : ZMod p) = ((x.val : ℤ) : ZMod p) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hlt
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at heq
  exact heq.symm

/-- Entry $(1, 3)$ of $g^T J g = \mu(g) J$ expressed in terms of columns $1$ and $3$. -/
theorem paramod_sim_eq_col1 {p : ℕ} [Fact p.Prime] (g : ParamodGSp4 ℚ_[p]) :
    g.mat 0 1 * g.mat 2 3 + g.mat 1 1 * g.mat 3 3 -
      g.mat 2 1 * g.mat 0 3 - g.mat 3 1 * g.mat 1 3 = (g.sim : ℚ_[p]) := by
  have h := congrFun (congrFun g.is_symp 1) 3
  simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four, smul_eq_mul] at h
  linear_combination h

/-- Inside $K(p^{n+1})$, membership in $K(p^n)$ reduces to $\|g_{1, 3}\|_p \le p^n$. -/
theorem paramod_mem_Kpn_of_Kpn1_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {g : ParamodGSp4 ℚ_[p]}
    (hg : g ∈ paramodGroup p (n + 1)) :
    g ∈ paramodGroup p n ↔ ‖g.mat 1 3‖ ≤ (p : ℝ) ^ (n : ℤ) := by
  constructor
  · intro h; simpa [paramodExp, paramodVec4] using h.2 1 3
  · intro h13
    refine ⟨hg.1, fun i j ↦ ?_⟩
    by_cases h13ij : i = 1 ∧ j = 3
    · rcases h13ij with ⟨rfl, rfl⟩; simpa [paramodExp, paramodVec4] using h13
    · refine (hg.2 i j).trans (paramod_padic_zpow_mono ?_)
      fin_cases i <;> fin_cases j <;> dsimp [paramodExp, paramodVec4]
      all_goals first | omega | (exfalso; exact h13ij ⟨rfl, rfl⟩)

private lemma paramod_Kpn_cap_Kpn1_unit11 {p : ℕ} [Fact p.Prime] {n : ℕ} {g : ParamodGSp4 ℚ_[p]}
    (hg : g ∈ paramodGroup p n) (h01 : ‖g.mat 0 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)))
    (h21 : ‖g.mat 2 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)))
    (h31 : ‖g.mat 3 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ))) : ‖g.mat 1 1‖ = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  have hlt1 : (p : ℝ) ^ (-1 : ℤ) < 1 := by
    simpa using zpow_lt_zpow_right₀ (paramod_padic_one_lt_real p) (by norm_num : (-1 : ℤ) < 0)
  have h11le : ‖g.mat 1 1‖ ≤ 1 := by simpa [paramodExp, paramodVec4] using hg.2 1 1
  by_contra hne
  have h11lt : ‖g.mat 1 1‖ < 1 := lt_of_le_of_ne h11le hne
  have hnp : (p : ℝ) ^ (-(n + 1 : ℤ)) < 1 :=
    (paramod_padic_zpow_mono (by omega : -(n + 1 : ℤ) ≤ -1)).trans_lt hlt1
  have ht1 : ‖g.mat 0 1 * g.mat 2 3‖ < 1 := by
    rw [norm_mul]
    have h23 : ‖g.mat 2 3‖ ≤ 1 := by simpa [paramodExp, paramodVec4] using hg.2 2 3
    exact (mul_le_mul h01 h23 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)).trans_lt
      (by rwa [mul_one])
  have ht2 : ‖g.mat 2 1 * g.mat 0 3‖ < 1 := by
    rw [norm_mul]
    have h03 : ‖g.mat 0 3‖ ≤ 1 := by simpa [paramodExp, paramodVec4] using hg.2 0 3
    exact (mul_le_mul h21 h03 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)).trans_lt
      (by rwa [mul_one])
  have ht3 : ‖g.mat 3 1 * g.mat 1 3‖ < 1 := by
    rw [norm_mul]
    have h13 : ‖g.mat 1 3‖ ≤ (p : ℝ) ^ (n : ℤ) := by simpa [paramodExp, paramodVec4] using hg.2 1 3
    calc ‖g.mat 3 1‖ * ‖g.mat 1 3‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) * (p : ℝ) ^ (n : ℤ) :=
          mul_le_mul h31 h13 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
      _ = (p : ℝ) ^ (-1 : ℤ) := by rw [← zpow_add₀ hp0]; congr 1; ring
      _ < 1 := hlt1
  have ht4 : ‖g.mat 1 1 * g.mat 3 3‖ < 1 := by
    rw [norm_mul]
    have h33 : ‖g.mat 3 3‖ ≤ 1 := by simpa [paramodExp, paramodVec4] using hg.2 3 3
    exact (mul_le_mul_of_nonneg_left h33 (norm_nonneg _)).trans_lt (by linarith)
  have hsum := paramod_padic_four_lt_one ht1 ht4 ht2 ht3
  rw [paramod_sim_eq_col1 g] at hsum
  linarith [hg.1]

/-- Inside $K(p^n)$, membership in $K(p^{n+1})$ is equivalent to the three column-$1$ bounds
$\|g_{0, 1}\|_p, \|g_{2, 1}\|_p, \|g_{3, 1}\|_p \le p^{-(n + 1)}$. -/
theorem paramod_mem_Kpn1_of_Kpn_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {g : ParamodGSp4 ℚ_[p]}
    (hg : g ∈ paramodGroup p n) :
    g ∈ paramodGroup p (n + 1) ↔
      ‖g.mat 0 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) ∧
        ‖g.mat 2 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) ∧
        ‖g.mat 3 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
  constructor
  · intro h
    exact ⟨by simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using h.2 0 1,
      by simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using h.2 2 1,
      by simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using h.2 3 1⟩
  · rintro ⟨h01, h21, h31⟩
    have h11 := paramod_Kpn_cap_Kpn1_unit11 hg h01 h21 h31
    have hrow3 : ∀ j : Fin 4, j = 0 ∨ j = 2 → ‖g.mat 3 j‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
      intro j hj
      have hsym := congrFun (congrFun g.is_symp 1) j
      have heq : g.mat 1 1 * g.mat 3 j =
          -(g.mat 0 1 * g.mat 2 j) + g.mat 2 1 * g.mat 0 j + g.mat 3 1 * g.mat 1 j := by
        rcases hj with rfl | rfl <;>
        · simp only [paramodSympJ, paramodMat4, paramodVec4, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_four,
            smul_eq_mul] at hsym
          linear_combination hsym
      have hj0 : ‖g.mat 0 j‖ ≤ 1 := by
        rcases hj with rfl | rfl
        · simpa [paramodExp, paramodVec4] using hg.2 0 0
        · simpa [paramodExp, paramodVec4] using hg.2 0 2
      have hj1 : ‖g.mat 1 j‖ ≤ 1 := by
        rcases hj with rfl | rfl
        · simpa [paramodExp, paramodVec4] using hg.2 1 0
        · simpa [paramodExp, paramodVec4] using hg.2 1 2
      have hj2 : ‖g.mat 2 j‖ ≤ 1 := by
        rcases hj with rfl | rfl
        · simpa [paramodExp, paramodVec4] using hg.2 2 0
        · simpa [paramodExp, paramodVec4] using hg.2 2 2
      have hb : ‖g.mat 1 1 * g.mat 3 j‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
        rw [heq]
        refine paramod_padic_three_le ?_ ?_ ?_
        · rw [norm_neg, norm_mul]
          simpa using mul_le_mul h01 hj2 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
        · rw [norm_mul]
          simpa using mul_le_mul h21 hj0 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
        · rw [norm_mul]
          simpa using mul_le_mul h31 hj1 (norm_nonneg _) (paramod_padic_zpow_nonneg p _)
      rw [norm_mul, h11, one_mul] at hb; exact hb
    refine ⟨hg.1, fun i j ↦ ?_⟩
    have hij := hg.2 i j
    fin_cases i <;> fin_cases j <;> dsimp [paramodExp, paramodVec4] at hij ⊢
    all_goals first
      | exact hij
      | simpa [Nat.cast_add, Nat.cast_one] using h01
      | simpa [Nat.cast_add, Nat.cast_one] using h21
      | simpa [Nat.cast_add, Nat.cast_one] using h31
      | simpa [Nat.cast_add, Nat.cast_one] using hrow3 0 (Or.inl rfl)
      | simpa [Nat.cast_add, Nat.cast_one] using hrow3 2 (Or.inr rfl)
      | (rw [neg_neg] at hij ⊢
         exact hij.trans (paramod_padic_zpow_mono (by omega : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ))))

/-- Projective column-$1$ scaling criterion for coset equivalence in
$K(p^n) / (K(p^n) \cap K(p^{n+1}))$. -/
theorem paramod_col1_equiv_scale {p : ℕ} [Fact p.Prime] {n : ℕ}
    {g₁ g₂ : ParamodGSp4 ℚ_[p]} (hg₁ : g₁ ∈ paramodGroup p n) (hg₂ : g₂ ∈ paramodGroup p n)
    (hmem : g₁⁻¹ * g₂ ∈ paramodGroup p (n + 1)) :
    ∃ u : ℚ_[p], ‖u‖ = 1 ∧
      ‖g₂.mat 0 1 - u * g₁.mat 0 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) ∧
      ‖g₂.mat 1 1 - u * g₁.mat 1 1‖ ≤ (p : ℝ) ^ (-1 : ℤ) ∧
      ‖g₂.mat 2 1 - u * g₁.mat 2 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) ∧
      ‖g₂.mat 3 1 - u * g₁.mat 3 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  set h := g₁⁻¹ * g₂
  have hhK : h ∈ paramodGroup p n := mul_mem (inv_mem hg₁) hg₂
  have h01 : ‖h.mat 0 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
    simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using hmem.2 0 1
  have h21 : ‖h.mat 2 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
    simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using hmem.2 2 1
  have h31 : ‖h.mat 3 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
    simpa [paramodExp, paramodVec4, Nat.cast_add, Nat.cast_one] using hmem.2 3 1
  refine ⟨h.mat 1 1, paramod_Kpn_cap_Kpn1_unit11 hhK h01 h21 h31, ?_, ?_, ?_, ?_⟩
  all_goals
    have hmul : g₂.mat = g₁.mat * h.mat :=
      congrArg ParamodGSp4.mat (mul_inv_cancel_left g₁ g₂).symm
    have hdiff : ∀ i : Fin 4, g₂.mat i 1 - h.mat 1 1 * g₁.mat i 1 =
        g₁.mat i 0 * h.mat 0 1 + g₁.mat i 2 * h.mat 2 1 + g₁.mat i 3 * h.mat 3 1 := by
      intro i; rw [hmul, Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [hdiff]
    refine paramod_padic_three_le ?_ ?_ ?_
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 0 0) h01
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 0 2) h21
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 0 3) h31
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]
    exact (mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 1 0) h01 (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul]; exact paramod_padic_zpow_mono (by omega))
  · rw [norm_mul]
    exact (mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 1 2) h21 (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul]; exact paramod_padic_zpow_mono (by omega))
  · rw [norm_mul]
    calc ‖g₁.mat 1 3‖ * ‖h.mat 3 1‖ ≤ (p : ℝ) ^ (n : ℤ) * (p : ℝ) ^ (-(n + 1 : ℤ)) :=
          mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 1 3) h31 (norm_nonneg _)
            (paramod_padic_zpow_nonneg p _)
      _ = (p : ℝ) ^ (-1 : ℤ) := by rw [← zpow_add₀ hp0]; congr 1; ring
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 2 0) h01
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 2 2) h21
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 2 3) h31
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]
    have h30 : ‖g₁.mat 3 0‖ ≤ 1 :=
      (by simpa [paramodExp, paramodVec4] using hg₁.2 3 0 :
        ‖g₁.mat 3 0‖ ≤ (p : ℝ) ^ (-(n : ℤ))).trans
        (by simpa using paramod_padic_zpow_mono (p := p) (by omega : -(n : ℤ) ≤ 0))
    simpa using mul_le_mul h30 h01 (norm_nonneg _) zero_le_one
  · rw [norm_mul]
    have h32 : ‖g₁.mat 3 2‖ ≤ 1 :=
      (by simpa [paramodExp, paramodVec4] using hg₁.2 3 2 :
        ‖g₁.mat 3 2‖ ≤ (p : ℝ) ^ (-(n : ℤ))).trans
        (by simpa using paramod_padic_zpow_mono (p := p) (by omega : -(n : ℤ) ≤ 0))
    simpa using mul_le_mul h32 h21 (norm_nonneg _) zero_le_one
  · rw [norm_mul]; simpa using mul_le_mul (by simpa [paramodExp, paramodVec4] using hg₁.2 3 3) h31
      (norm_nonneg _) zero_le_one

/-- Unipotent reduction in $K(p^n)$ when $\|g_{1, 1}\|_p = 1$: produces $(a, b, c) \in
\mathbb{F}_p^3$ with $t_n(a, b, c)^{-1} g \in K(p^{n+1})$. -/
theorem paramod_reduce_T {p : ℕ} [Fact p.Prime] {n : ℕ} {g : ParamodGSp4 ℚ_[p]}
    (hg : g ∈ paramodGroup p n) (h11 : ‖g.mat 1 1‖ = 1) :
    ∃ a b c : ZMod p, (paramodCosetT p n a b c)⁻¹ * g ∈ paramodGroup p (n + 1) := by
  have hy : ‖(p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_mul, Padic.norm_p_zpow, h11, mul_one]
  obtain ⟨a, ha⟩ := paramod_approx_div (by simpa [paramodExp, paramodVec4] using hg.2 0 1) hy
  obtain ⟨b, hb⟩ := paramod_approx_div (by simpa [paramodExp, paramodVec4] using hg.2 2 1) hy
  obtain ⟨c, hc⟩ := paramod_approx_div (by simpa [paramodExp, paramodVec4] using hg.2 3 1) hy
  refine ⟨a, b, c, ?_⟩
  rw [paramod_mem_Kpn1_of_Kpn_iff (mul_mem (inv_mem (paramodCosetT_mem p n a b c)) hg)]
  have hcol : ((paramodCosetT p n a b c)⁻¹ * g).mat 0 1 =
        g.mat 0 1 - (a.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1) ∧
      ((paramodCosetT p n a b c)⁻¹ * g).mat 2 1 =
        g.mat 2 1 - (b.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1) ∧
      ((paramodCosetT p n a b c)⁻¹ * g).mat 3 1 =
        (g.mat 3 1 - (c.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1)) +
        -((b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) *
          (g.mat 0 1 - (a.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1))) +
        (a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) *
          (g.mat 2 1 - (b.val : ℚ_[p]) * ((p : ℚ_[p]) ^ (n : ℤ) * g.mat 1 1)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodCosetT, paramodMat4,
        paramodVec4, Units.val_one, inv_one, one_smul, Matrix.mul_apply, paramodSympJ,
        Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  have heq_exp : -(n : ℤ) - 1 = -(n + 1 : ℤ) := by omega
  rw [heq_exp] at ha hb hc
  rw [hcol.1, hcol.2.1, hcol.2.2]
  refine ⟨ha, hb, paramod_padic_three_le hc ?_ ?_⟩
  · rw [norm_neg, norm_mul]
    have hbp : ‖(b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)‖ ≤ 1 :=
      (paramod_padic_nat_mul_zpow_le p b.val (n : ℤ)).trans
        (by simpa using paramod_padic_zpow_mono (p := p) (by omega : -(n : ℤ) ≤ 0))
    simpa using mul_le_mul hbp ha (norm_nonneg _) zero_le_one
  · rw [norm_mul]
    have hap : ‖(a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)‖ ≤ 1 :=
      (paramod_padic_nat_mul_zpow_le p a.val (n : ℤ)).trans
        (by simpa using paramod_padic_zpow_mono (p := p) (by omega : -(n : ℤ) ≤ 0))
    simpa using mul_le_mul hap hb (norm_nonneg _) zero_le_one

/-- Weyl-unipotent reduction in $K(p^n)$ when $\|g_{1, 1}\|_p < 1$ and $\|g_{3, 1}\|_p = p^{-n}$:
produces $(a, b) \in \mathbb{F}_p^2$ with $(U_1(a, b) s_n)^{-1} g \in K(p^{n+1})$. -/
theorem paramod_reduce_US {p : ℕ} [Fact p.Prime] {n : ℕ} {g : ParamodGSp4 ℚ_[p]}
    (hg : g ∈ paramodGroup p n) (h11 : ‖g.mat 1 1‖ < 1)
    (h31 : ‖g.mat 3 1‖ = (p : ℝ) ^ (-(n : ℤ))) :
    ∃ a b : ZMod p, (paramodCosetU p a b * paramodCosetS p n)⁻¹ * g ∈ paramodGroup p (n + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := (paramod_padic_pos_real p).ne'
  obtain ⟨a, ha⟩ := paramod_approx_div (by simpa [paramodExp, paramodVec4] using hg.2 0 1) h31
  obtain ⟨b, hb⟩ := paramod_approx_div (by simpa [paramodExp, paramodVec4] using hg.2 2 1) h31
  refine ⟨a, b, ?_⟩
  rw [paramod_mem_Kpn1_of_Kpn_iff
    (mul_mem (inv_mem (mul_mem (paramodCosetU_mem p n a b) (paramodCosetS_mem p n))) hg)]
  have hcol : ((paramodCosetU p a b * paramodCosetS p n)⁻¹ * g).mat 0 1 =
        g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 3 1 ∧
      ((paramodCosetU p a b * paramodCosetS p n)⁻¹ * g).mat 2 1 =
        g.mat 2 1 - (b.val : ℚ_[p]) * g.mat 3 1 ∧
      ((paramodCosetU p a b * paramodCosetS p n)⁻¹ * g).mat 3 1 =
        -((p : ℚ_[p]) ^ (n : ℤ)) *
          (g.mat 1 1 + (b.val : ℚ_[p]) * (g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 3 1) +
            -((a.val : ℚ_[p]) * (g.mat 2 1 - (b.val : ℚ_[p]) * g.mat 3 1))) := by
    rw [_root_.mul_inv_rev, mul_assoc]
    have hU : ∀ i : Fin 4, ((paramodCosetU p a b)⁻¹ * g).mat i 1 =
        paramodVec4 (g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 3 1)
          (g.mat 1 1 + (b.val : ℚ_[p]) * g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 2 1)
          (g.mat 2 1 - (b.val : ℚ_[p]) * g.mat 3 1) (g.mat 3 1) i := by
      intro i; fin_cases i <;>
      · simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodCosetU, paramodMat4,
          paramodVec4, Units.val_one, inv_one, one_smul, Matrix.mul_apply, paramodSympJ,
          Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [paramodGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, hU 0, hU 1, hU 2, hU 3]
      simp only [paramodGSp4_inv_mat, paramodCosetS, paramodMat4, paramodVec4, Units.val_one,
        inv_one, one_smul, Matrix.mul_apply, paramodSympJ, Matrix.of_apply, Matrix.neg_apply,
        Matrix.transpose_apply, Fin.sum_univ_four]; ring
  have heq_exp : -(n : ℤ) - 1 = -(n + 1 : ℤ) := by omega
  rw [heq_exp] at ha hb
  rw [hcol.1, hcol.2.1, hcol.2.2]
  refine ⟨ha, hb, ?_⟩
  rw [norm_mul, norm_neg, Padic.norm_p_zpow]
  have hmid : ‖g.mat 1 1 + (b.val : ℚ_[p]) * (g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 3 1) +
      -((a.val : ℚ_[p]) * (g.mat 2 1 - (b.val : ℚ_[p]) * g.mat 3 1))‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    refine paramod_padic_three_le (paramod_norm_lt_one_le_inv h11) ?_ ?_
    · rw [norm_mul]
      exact (mul_le_mul (paramod_padic_natCast_le_one p b.val) ha (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul]; exact paramod_padic_zpow_mono (by omega))
    · rw [norm_neg, norm_mul]
      exact (mul_le_mul (paramod_padic_natCast_le_one p a.val) hb (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul]; exact paramod_padic_zpow_mono (by omega))
  calc (p : ℝ) ^ (-(n : ℤ)) * _ ≤ (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ (-1 : ℤ) :=
        mul_le_mul_of_nonneg_left hmid (paramod_padic_zpow_nonneg p _)
    _ = (p : ℝ) ^ (-(n + 1 : ℤ)) := by rw [← zpow_add₀ hp0]; congr 1

/-- Explicit $(1, 3)$-entry formulas for $r_{n+1}(c)^{-1} g$ and $s_{n+1}^{-1} g$, and entries
$(1, 3), (3, 3)$ of $r_{n+1}(c)$ and $s_{n+1}$. -/
theorem paramod_cosetRS_entry13_api (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p)
    (g : ParamodGSp4 ℚ_[p]) :
    ((paramodCosetR p n c)⁻¹ * g).mat 1 3 =
        g.mat 1 3 - (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)) * g.mat 3 3 ∧
      ((paramodCosetS p (n + 1))⁻¹ * g).mat 1 3 =
        (p : ℚ_[p]) ^ (-(n + 1 : ℤ)) * g.mat 3 3 ∧
      (paramodCosetR p n c).mat 1 3 = (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(n + 1 : ℤ)) ∧
      (paramodCosetR p n c).mat 3 3 = 1 ∧
      (paramodCosetS p (n + 1)).mat 1 3 = -((p : ℚ_[p]) ^ (-(n + 1 : ℤ))) ∧
      (paramodCosetS p (n + 1)).mat 3 3 = 0 := by
  refine ⟨?_, ?_, rfl, rfl, by simp [paramodCosetS, paramodMat4, paramodVec4], rfl⟩
  · simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodCosetR, paramodMat4,
      paramodVec4, Units.val_one, inv_one, one_smul, Matrix.mul_apply, paramodSympJ,
      Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  · simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodCosetS, paramodMat4,
      paramodVec4, Units.val_one, inv_one, one_smul, Matrix.mul_apply, paramodSympJ,
      Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Nat.cast_add, Nat.cast_one]; ring

/-- Explicit column-$1$ formulas for the four families of coset representatives in $K(p^n)$ and
the inverse-left-multiplication formulas for $w_{\mathrm{swap}}$ and
$\mathrm{shear}_{02}(a) w_{02} w_{\mathrm{swap}}$. -/
theorem paramod_coset_col1_api (p : ℕ) [Fact p.Prime] (n : ℕ) (a b c : ZMod p)
    (g : ParamodGSp4 ℚ_[p]) :
    ((paramodCosetT p n a b c).mat 0 1 = (a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
      (paramodCosetT p n a b c).mat 1 1 = 1 ∧
      (paramodCosetT p n a b c).mat 2 1 = (b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
      (paramodCosetT p n a b c).mat 3 1 = (c.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ)) ∧
    ((paramodCosetU p a b * paramodCosetS p n).mat 0 1 =
        (a.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
      (paramodCosetU p a b * paramodCosetS p n).mat 1 1 = 0 ∧
      (paramodCosetU p a b * paramodCosetS p n).mat 2 1 =
        (b.val : ℚ_[p]) * (p : ℚ_[p]) ^ (n : ℤ) ∧
      (paramodCosetU p a b * paramodCosetS p n).mat 3 1 = (p : ℚ_[p]) ^ (n : ℤ)) ∧
    ((paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p]).mat 0 1 = (a.val : ℚ_[p]) ∧
      (paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p]).mat 1 1 = 0 ∧
      (paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p]).mat 2 1 = 1 ∧
      (paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p]).mat 3 1 = 0) ∧
    ((paramodSwapW ℚ_[p]).mat 0 1 = 1 ∧ (paramodSwapW ℚ_[p]).mat 1 1 = 0 ∧
      (paramodSwapW ℚ_[p]).mat 2 1 = 0 ∧ (paramodSwapW ℚ_[p]).mat 3 1 = 0) ∧
    (((paramodSwapW ℚ_[p])⁻¹ * g).mat 0 1 = g.mat 1 1 ∧
      ((paramodSwapW ℚ_[p])⁻¹ * g).mat 2 1 = g.mat 3 1 ∧
      ((paramodSwapW ℚ_[p])⁻¹ * g).mat 3 1 = g.mat 2 1) ∧
    (((paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p])⁻¹ * g).mat 0 1 = g.mat 1 1 ∧
      ((paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p])⁻¹ * g).mat 2 1 = g.mat 3 1 ∧
      ((paramodShear02 ℚ_[p] (a.val : ℚ_[p]) * paramodWeyl02 ℚ_[p] *
        paramodSwapW ℚ_[p])⁻¹ * g).mat 3 1 = -(g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 2 1)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [paramodCosetU, paramodCosetS, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodCosetU, paramodCosetS, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodCosetU, paramodCosetS, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodCosetU, paramodCosetS, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodShear02, paramodWeyl02, paramodSwapW, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodShear02, paramodWeyl02, paramodSwapW, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodShear02, paramodWeyl02, paramodSwapW, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodShear02, paramodWeyl02, paramodSwapW, paramodMat4, paramodVec4, Matrix.mul_apply,
      Fin.sum_univ_four]
  · simp [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodSwapW, paramodSympJ, paramodMat4,
      paramodVec4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodSwapW, paramodSympJ, paramodMat4,
      paramodVec4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodSwapW, paramodSympJ, paramodMat4,
      paramodVec4, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_assoc, mul_assoc]
    have h1 : ∀ i : Fin 4, ((paramodShear02 ℚ_[p] (a.val : ℚ_[p]))⁻¹ * g).mat i 1 =
        paramodVec4 (g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 2 1) (g.mat 1 1) (g.mat 2 1)
          (g.mat 3 1) i := by
      intro i; fin_cases i <;>
      · simp only [paramodGSp4_mul_mat, paramodGSp4_inv_mat, paramodShear02, paramodSympJ,
          paramodMat4, paramodVec4, Units.val_one, inv_one, one_smul, Matrix.mul_apply,
          Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
    have h2 : ∀ i : Fin 4, ((paramodWeyl02 ℚ_[p])⁻¹ *
        ((paramodShear02 ℚ_[p] (a.val : ℚ_[p]))⁻¹ * g)).mat i 1 =
        paramodVec4 (g.mat 2 1) (g.mat 1 1) (-(g.mat 0 1 - (a.val : ℚ_[p]) * g.mat 2 1))
          (g.mat 3 1) i := by
      intro i
      rw [paramodGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, h1 0, h1 1, h1 2, h1 3]
      fin_cases i <;>
      · simp only [paramodGSp4_inv_mat, paramodWeyl02, paramodSympJ, paramodMat4, paramodVec4,
          Units.val_one, inv_one, one_smul, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply,
          Matrix.transpose_apply, Fin.sum_univ_four]; ring
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [paramodGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four, h2 0, h2 1, h2 2, h2 3]
      simp only [paramodGSp4_inv_mat, paramodSwapW, paramodSympJ, paramodMat4, paramodVec4,
        Units.val_one, inv_one, one_smul, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply,
        Matrix.transpose_apply, Fin.sum_univ_four]; ring

/-- Coordinate-$0$ evaluation of `paramodVec4`. -/
@[simp] theorem paramodVec4_zero {α : Type*} (a b c d : α) : paramodVec4 a b c d 0 = a := rfl

/-- Coordinate-$1$ evaluation of `paramodVec4`. -/
@[simp] theorem paramodVec4_one {α : Type*} (a b c d : α) : paramodVec4 a b c d 1 = b := rfl

/-- Coordinate-$2$ evaluation of `paramodVec4`. -/
@[simp] theorem paramodVec4_two {α : Type*} (a b c d : α) : paramodVec4 a b c d 2 = c := rfl

/-- Coordinate-$3$ evaluation of `paramodVec4`. -/
@[simp] theorem paramodVec4_three {α : Type*} (a b c d : α) : paramodVec4 a b c d 3 = d := rfl

/-- Entry evaluation of `paramodMat4`. -/
@[simp] theorem paramodMat4_apply {α : Type*} (r0 r1 r2 r3 : Fin 4 → α) (i j : Fin 4) :
    paramodMat4 r0 r1 r2 r3 i j = paramodVec4 (r0 j) (r1 j) (r2 j) (r3 j) i := rfl

/-- Matrix projection of `paramodCenterMat`. -/
@[simp] theorem paramodCenterMat_mat {K : Type*} [Field K] (c : Kˣ) :
    (paramodCenterMat c).mat = (c : K) • (1 : Matrix (Fin 4) (Fin 4) K) := rfl

/-- Similitude projection of `paramodCenterMat`. -/
@[simp] theorem paramodCenterMat_sim {K : Type*} [Field K] (c : Kˣ) :
    (paramodCenterMat c).sim = c * c := rfl

end CosetGeneratorsAndReductions

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
