module

public import TauCeti.QuantumGroups.UqSl2.Casimir.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.QuantumGroups.UqSl2.TensorProduct

import PaperLib.Algebra.QuantumGroup.QuantumInteger.Catalan
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.QuantumGroups.UqSl2.PBW

/-!
# Lusztig's Rank-One Braid Automorphism, Ladder Reflection, and Quasi-$R$-Matrix

For $q \in \mathbb{C}^\times$, this module constructs Lusztig's $\mathbb{C}$-algebra braid
automorphism $T_q : U_q(\mathfrak{sl}_2) \xrightarrow{\sim} U_q(\mathfrak{sl}_2)$
(`PaperLib.UqSl2.lusztigBraid`), the ladder Weyl reflection $T_{m, \varepsilon} : L_m^\varepsilon
\xrightarrow{\sim} L_m^\varepsilon$ (`PaperLib.UqSl2.LadderModule.lusztigBraidEquiv`), and the
truncated quasi-$R$-matrix $\Theta_{m, n}^{\varepsilon, \delta}$ with inverse
$\overline{\Theta}_{m, n}^{\varepsilon, \delta}$ (`PaperLib.UqSl2.quasiRMatrix`,
`PaperLib.UqSl2.quasiRMatrixInv`, `PaperLib.UqSl2.quasiRMatrixEquiv`).

## Main declarations

- `PaperLib.UqSl2.lusztigBraidHom`, `PaperLib.UqSl2.lusztigBraidInvHom`,
  `PaperLib.UqSl2.lusztigBraid`: braid automorphism $T_q$, inverse $T'_q$, Casimir invariance
  (`PaperLib.UqSl2.lusztigBraid_casimir`, `PaperLib.UqSl2.lusztigBraid_symm_casimir`), and PBW
  non-triviality (`PaperLib.UqSl2.lusztigBraid_e_ne_e`, `PaperLib.UqSl2.lusztigBraid_ne_refl`).
- `PaperLib.UqSl2.LadderModule.lusztigBraidMap`, `PaperLib.UqSl2.LadderModule.lusztigBraidInvMap`,
  `PaperLib.UqSl2.LadderModule.lusztigBraidEquiv`,
  `PaperLib.UqSl2.LadderModule.tensorLusztigBraidMap`: ladder reflection $T_{m, \varepsilon}$,
  semilinear intertwining (`PaperLib.UqSl2.LadderModule.lusztigBraidMap_smul`,
  `PaperLib.UqSl2.LadderModule.lusztigBraidInvMap_smul`,
  `PaperLib.UqSl2.LadderModule.lusztigBraidEquiv_symm_smul`), square identity
  (`PaperLib.UqSl2.LadderModule.lusztigBraidMap_lusztigBraidMap_vec`), and weight reversal
  (`PaperLib.UqSl2.LadderModule.map_lusztigBraidMap_weightSpace`).
- `PaperLib.UqSl2.tensorPairEnd`, `PaperLib.UqSl2.quasiRCoeff`, `PaperLib.UqSl2.quasiRInvCoeff`,
  `PaperLib.UqSl2.quasiRMatrix`, `PaperLib.UqSl2.quasiRMatrixInv`,
  `PaperLib.UqSl2.quasiRMatrixEquiv`: factorwise tensor operators, truncated quasi-$R$-matrix,
  cutoff independence (`PaperLib.UqSl2.quasiRMatrix_eq_sum_range_of_le`,
  `PaperLib.UqSl2.quasiRMatrixInv_eq_sum_range_of_le`), generic invertibility
  (`PaperLib.UqSl2.quasiRMatrix_comp_quasiRMatrixInv`,
  `PaperLib.UqSl2.quasiRMatrixInv_comp_quasiRMatrix`), generator commutations
  (`PaperLib.UqSl2.e_comm_quasiRMatrix`, `PaperLib.UqSl2.f_comm_quasiRMatrix`,
  `PaperLib.UqSl2.k_comm_quasiRMatrix`, `PaperLib.UqSl2.kInv_comm_quasiRMatrix`), and coproduct
  braid intertwining (`PaperLib.UqSl2.tensorLusztigBraidMap_comp_quasiRMatrix_smul`).
-/

public noncomputable section
open Finset

namespace PaperLib.UqSl2
open TauCeti TauCeti.UqSl2

section BraidAlgebra
variable (q : ℂ) [Fact (q ≠ 0)]

/-- Lusztig's forward rank-one braid endomorphism $T_q$ sending $E \mapsto -F K$,
$F \mapsto -K^{-1} E$, $K \mapsto K^{-1}$, and $K^{-1} \mapsto K$. -/
def lusztigBraidHom : UqSl2 q →ₐ[ℂ] UqSl2 q :=
  lift { e := -(f q * k q), f := -(kInv q * e q), k := kInv q, kInv := k q
         k_mul_kInv := kInv_mul_k, kInv_mul_k := k_mul_kInv
         k_mul_e := by
           simp only [mul_neg, neg_mul, ← mul_assoc, kInv_mul_f, smul_mul_assoc]; simp [mul_assoc]
         k_mul_f := by simp [mul_assoc, e_mul_kInv, (Fact.out : q ≠ 0)]
         e_mul_f_sub_f_mul_e := by
           have h1 : (f q * k q) * (kInv q * e q) = f q * e q := by
             rw [mul_assoc, ← mul_assoc (k q), k_mul_kInv, one_mul]
           have h2 : (kInv q * e q) * (f q * k q) = e q * f q := by
             rw [kInv_mul_e, smul_mul_assoc, mul_assoc, ← mul_assoc (kInv q), kInv_mul_f,
               smul_mul_assoc, mul_smul_comm, smul_smul]; simp [(Fact.out : q ≠ 0), mul_assoc]
           rw [neg_mul_neg, neg_mul_neg, h1, h2, ← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg,
             neg_sub] }

/-- Lusztig's inverse rank-one braid endomorphism $T'_q$ sending $E \mapsto -K^{-1} F$,
$F \mapsto -E K$, $K \mapsto K^{-1}$, and $K^{-1} \mapsto K$. -/
def lusztigBraidInvHom : UqSl2 q →ₐ[ℂ] UqSl2 q :=
  lift { e := -(kInv q * f q), f := -(e q * k q), k := kInv q, kInv := k q
         k_mul_kInv := kInv_mul_k, kInv_mul_k := k_mul_kInv
         k_mul_e := by simp [mul_assoc, f_mul_kInv, (Fact.out : q ≠ 0)]
         k_mul_f := by
           simp only [mul_neg, neg_mul, ← mul_assoc, kInv_mul_e, smul_mul_assoc]; simp [mul_assoc]
         e_mul_f_sub_f_mul_e := by
           have h1 : (kInv q * f q) * (e q * k q) = f q * e q := by
             rw [kInv_mul_f, smul_mul_assoc, mul_assoc, ← mul_assoc (kInv q), kInv_mul_e,
               smul_mul_assoc, mul_smul_comm, smul_smul]; simp [(Fact.out : q ≠ 0), mul_assoc]
           have h2 : (e q * k q) * (kInv q * f q) = e q * f q := by
             rw [mul_assoc, ← mul_assoc (k q), k_mul_kInv, one_mul]
           rw [neg_mul_neg, neg_mul_neg, h1, h2, ← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg,
             neg_sub] }

/-- Evaluation of `lusztigBraidHom q` on the raising generator $E$. -/
@[simp, grind =] theorem lusztigBraidHom_e :
    lusztigBraidHom q (e q) = -(f q * k q) := by simp [lusztigBraidHom]

/-- Evaluation of `lusztigBraidHom q` on the lowering generator $F$. -/
@[simp, grind =] theorem lusztigBraidHom_f :
    lusztigBraidHom q (f q) = -(kInv q * e q) := by simp [lusztigBraidHom]

/-- Evaluation of `lusztigBraidHom q` on the Cartan generator $K$. -/
@[simp, grind =] theorem lusztigBraidHom_k :
    lusztigBraidHom q (k q) = kInv q := by simp [lusztigBraidHom]

/-- Evaluation of `lusztigBraidHom q` on the inverse Cartan generator $K^{-1}$. -/
@[simp, grind =] theorem lusztigBraidHom_kInv :
    lusztigBraidHom q (kInv q) = k q := by simp [lusztigBraidHom]

/-- Evaluation of `lusztigBraidInvHom q` on the raising generator $E$. -/
@[simp, grind =] theorem lusztigBraidInvHom_e :
    lusztigBraidInvHom q (e q) = -(kInv q * f q) := by simp [lusztigBraidInvHom]

/-- Evaluation of `lusztigBraidInvHom q` on the lowering generator $F$. -/
@[simp, grind =] theorem lusztigBraidInvHom_f :
    lusztigBraidInvHom q (f q) = -(e q * k q) := by simp [lusztigBraidInvHom]

/-- Evaluation of `lusztigBraidInvHom q` on the Cartan generator $K$. -/
@[simp, grind =] theorem lusztigBraidInvHom_k :
    lusztigBraidInvHom q (k q) = kInv q := by simp [lusztigBraidInvHom]

/-- Evaluation of `lusztigBraidInvHom q` on the inverse Cartan generator $K^{-1}$. -/
@[simp, grind =] theorem lusztigBraidInvHom_kInv :
    lusztigBraidInvHom q (kInv q) = k q := by simp [lusztigBraidInvHom]

/-- Right inverse identity $T_q \circ T'_q = \mathrm{id}$. -/
theorem lusztigBraidHom_comp_lusztigBraidInvHom :
    (lusztigBraidHom q).comp (lusztigBraidInvHom q) = AlgHom.id ℂ (UqSl2 q) :=
  hom_ext (by simp) (by simp [mul_assoc]) (by simp)

/-- Left inverse identity $T'_q \circ T_q = \mathrm{id}$. -/
theorem lusztigBraidInvHom_comp_lusztigBraidHom :
    (lusztigBraidInvHom q).comp (lusztigBraidHom q) = AlgHom.id ℂ (UqSl2 q) :=
  hom_ext (by simp [mul_assoc]) (by simp) (by simp)

/-- Lusztig's rank-one braid automorphism $T_q : U_q(\mathfrak{sl}_2) \simeq_{\mathbb{C}}
U_q(\mathfrak{sl}_2)$ for any nonzero complex parameter $q$. -/
@[expose] def lusztigBraid : UqSl2 q ≃ₐ[ℂ] UqSl2 q :=
  AlgEquiv.ofAlgHom (lusztigBraidHom q) (lusztigBraidInvHom q)
    (lusztigBraidHom_comp_lusztigBraidInvHom q) (lusztigBraidInvHom_comp_lusztigBraidHom q)

/-- Definitional unfolding of `PaperLib.UqSl2.lusztigBraid`. -/
theorem lusztigBraid_def : lusztigBraid q = AlgEquiv.ofAlgHom (lusztigBraidHom q)
    (lusztigBraidInvHom q) (lusztigBraidHom_comp_lusztigBraidInvHom q)
    (lusztigBraidInvHom_comp_lusztigBraidHom q) := rfl

/-- Underlying algebra endomorphism of `lusztigBraid q`. -/
@[simp, grind =] theorem lusztigBraid_toAlgHom :
    (lusztigBraid q).toAlgHom = lusztigBraidHom q := rfl

/-- Underlying algebra endomorphism of `(lusztigBraid q).symm`. -/
@[simp, grind =] theorem lusztigBraid_symm_toAlgHom :
    (lusztigBraid q).symm.toAlgHom = lusztigBraidInvHom q := rfl

/-- Action of `lusztigBraid q` on the raising generator $E$. -/
@[simp, grind =] theorem lusztigBraid_e : lusztigBraid q (e q) = -(f q * k q) := lusztigBraidHom_e q

/-- Action of `lusztigBraid q` on the lowering generator $F$. -/
@[simp, grind =] theorem lusztigBraid_f :
    lusztigBraid q (f q) = -(kInv q * e q) := lusztigBraidHom_f q

/-- Action of `lusztigBraid q` on the Cartan generator $K$. -/
@[simp, grind =] theorem lusztigBraid_k : lusztigBraid q (k q) = kInv q := lusztigBraidHom_k q

/-- Action of `lusztigBraid q` on the inverse Cartan generator $K^{-1}$. -/
@[simp, grind =] theorem lusztigBraid_kInv : lusztigBraid q (kInv q) = k q := lusztigBraidHom_kInv q

/-- Action of `(lusztigBraid q).symm` on the raising generator $E$. -/
@[simp, grind =] theorem lusztigBraid_symm_e :
    (lusztigBraid q).symm (e q) = -(kInv q * f q) := lusztigBraidInvHom_e q

/-- Action of `(lusztigBraid q).symm` on the lowering generator $F$. -/
@[simp, grind =] theorem lusztigBraid_symm_f :
    (lusztigBraid q).symm (f q) = -(e q * k q) := lusztigBraidInvHom_f q

/-- Action of `(lusztigBraid q).symm` on the Cartan generator $K$. -/
@[simp, grind =] theorem lusztigBraid_symm_k :
    (lusztigBraid q).symm (k q) = kInv q := lusztigBraidInvHom_k q

/-- Action of `(lusztigBraid q).symm` on the inverse Cartan generator $K^{-1}$. -/
@[simp, grind =] theorem lusztigBraid_symm_kInv :
    (lusztigBraid q).symm (kInv q) = k q := lusztigBraidInvHom_kInv q

/-- Action of `lusztigBraid q` on integer powers of `kUnit q`: $T_q(K^b) = K^{-b}$. -/
@[simp, grind =] theorem lusztigBraid_kUnit_zpow (b : ℤ) :
    lusztigBraid q ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  let φ : UqSl2 q →* UqSl2 q := (lusztigBraid q : UqSl2 q →ₐ[ℂ] UqSl2 q)
  have h : Units.map φ (kUnit q) = (kUnit q)⁻¹ := by ext; simp [φ]
  simpa only [h, inv_zpow', Units.coe_map, φ, AlgHom.coe_toMonoidHom, AlgEquiv.coe_toAlgHom]
    using congrArg (fun u : (UqSl2 q)ˣ ↦ (u : UqSl2 q)) ((Units.map φ).map_zpow (kUnit q) b)

/-- Action of `(lusztigBraid q).symm` on integer powers of `kUnit q`: $T'_q(K^b) = K^{-b}$. -/
@[simp, grind =] theorem lusztigBraid_symm_kUnit_zpow (b : ℤ) :
    (lusztigBraid q).symm ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  rw [AlgEquiv.symm_apply_eq, lusztigBraid_kUnit_zpow, neg_neg]

/-- Lusztig's rank-one braid automorphism fixes the quantum Casimir element $\Omega_q$. -/
@[simp, grind =] theorem lusztigBraid_casimir : lusztigBraid q (casimir q) = casimir q := by
  conv_lhs => rw [casimir_eq_e_mul_f]
  rw [map_add, map_mul, map_smul, map_add, map_smul, map_smul, lusztigBraid_e, lusztigBraid_f,
    lusztigBraid_k, lusztigBraid_kInv, neg_mul_neg, mul_assoc, ← mul_assoc (k q), k_mul_kInv,
    one_mul, casimir_def, add_comm (q⁻¹ • kInv q)]

/-- The inverse Lusztig braid automorphism $T'_q$ fixes the quantum Casimir element $\Omega_q$. -/
@[simp, grind =] theorem lusztigBraid_symm_casimir :
    (lusztigBraid q).symm (casimir q) = casimir q := by
  rw [AlgEquiv.symm_apply_eq, lusztigBraid_casimir]

/-- Non-degeneracy witness on the PBW basis: $T_q(E) \neq E$ for every $q \in \mathbb{C}^\times$. -/
theorem lusztigBraid_e_ne_e : lusztigBraid q (e q) ≠ e q := by
  intro h; have hc := congrArg (fun x ↦ (pbwBasis q).repr x (0, 0, 1)) h
  have he : e q = pbwBasis q (0, 0, 1) := by simp
  have hfk : -(f q * k q) = -pbwBasis q (1, 1, 0) := by simp
  rw [lusztigBraid_e, hfk, he, map_neg, Module.Basis.repr_self, Module.Basis.repr_self] at hc
  exact absurd hc (by simp)

/-- Non-tautology witness: Lusztig's braid automorphism $T_q$ is distinct from `AlgEquiv.refl`. -/
theorem lusztigBraid_ne_refl : lusztigBraid q ≠ AlgEquiv.refl := fun h ↦
  lusztigBraid_e_ne_e q (by simpa using AlgEquiv.congr_fun h (e q))

/-- Non-vacuity witness: $U_q(\mathfrak{sl}_2)$ is nontrivial for every $q \in \mathbb{C}^\times$
(witnessed by $T_q(E) \neq E$). -/
theorem nontrivial_uqSl2 : Nontrivial (UqSl2 q) :=
  ⟨⟨lusztigBraid q (e q), e q, lusztigBraid_e_ne_e q⟩⟩
end BraidAlgebra

namespace LadderModule
open BialgebraModule TauCeti.UqSl2.LadderModule

section BraidLadderDefs
variable (q : ℂ) (m : ℕ) (ε : ℤˣ)

/-- Lusztig's $\mathbb{C}$-linear ladder braid reflection operator $T_{m, \varepsilon} :
L_m^\varepsilon \to L_m^\varepsilon$, sending $v_j \mapsto (-1)^j q^{j(m - j - 1)} v_{m - j}$. -/
@[expose] def lusztigBraidMap : LadderModule q m ε →ₗ[ℂ] LadderModule q m ε :=
  (basis q m ε).constr ℂ fun i ↦
    ((-1 : ℂ) ^ (i : ℤ) * q ^ ((i : ℤ) * ((m : ℤ) - (i : ℤ) - 1))) • vec q m ε ((m : ℤ) - (i : ℤ))

/-- Definitional unfolding of `PaperLib.UqSl2.LadderModule.lusztigBraidMap`. -/
theorem lusztigBraidMap_def : lusztigBraidMap q m ε = (basis q m ε).constr ℂ fun i ↦
    ((-1 : ℂ) ^ (i : ℤ) * q ^ ((i : ℤ) * ((m : ℤ) - (i : ℤ) - 1))) •
      vec q m ε ((m : ℤ) - (i : ℤ)) := rfl

/-- Explicit inverse $\mathbb{C}$-linear ladder braid operator $T_{m, \varepsilon}^{-1} :
L_m^\varepsilon \to L_m^\varepsilon$, sending $v_j \mapsto (-1)^{m - j} q^{-(m - j)(j - 1)}
v_{m - j}$. -/
@[expose] def lusztigBraidInvMap : LadderModule q m ε →ₗ[ℂ] LadderModule q m ε :=
  (basis q m ε).constr ℂ fun i ↦
    ((-1 : ℂ) ^ ((m : ℤ) - (i : ℤ)) * q ^ (-(((m : ℤ) - (i : ℤ)) * ((i : ℤ) - 1)))) •
      vec q m ε ((m : ℤ) - (i : ℤ))

/-- Definitional unfolding of `PaperLib.UqSl2.LadderModule.lusztigBraidInvMap`. -/
theorem lusztigBraidInvMap_def : lusztigBraidInvMap q m ε = (basis q m ε).constr ℂ fun i ↦
    ((-1 : ℂ) ^ ((m : ℤ) - (i : ℤ)) * q ^ (-(((m : ℤ) - (i : ℤ)) * ((i : ℤ) - 1)))) •
      vec q m ε ((m : ℤ) - (i : ℤ)) := rfl

/-- Action of `lusztigBraidMap q m ε` on `vec q m ε j`. -/
@[simp, grind =] theorem lusztigBraidMap_vec (j : ℤ) :
    lusztigBraidMap q m ε (vec q m ε j) =
      ((-1 : ℂ) ^ j * q ^ (j * ((m : ℤ) - j - 1))) • vec q m ε ((m : ℤ) - j) := by
  by_cases hj : 0 ≤ j ∧ j ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), (i : ℤ) = j := ⟨⟨j.toNat, by omega⟩, by simp only; omega⟩
    rw [vec_coe, lusztigBraidMap_def, Module.Basis.constr_basis]
  · rw [vec_eq_zero_iff.mpr (by omega), vec_eq_zero_iff.mpr (by omega), map_zero, smul_zero]

/-- Action of `lusztigBraidMap q m ε` on `basis q m ε i`. -/
@[simp, grind =] theorem lusztigBraidMap_basis (i : Fin (m + 1)) :
    lusztigBraidMap q m ε (basis q m ε i) =
      ((-1 : ℂ) ^ (i : ℤ) * q ^ ((i : ℤ) * ((m : ℤ) - (i : ℤ) - 1))) •
        vec q m ε ((m : ℤ) - (i : ℤ)) := by rw [← vec_coe, lusztigBraidMap_vec]

/-- Action of `lusztigBraidInvMap q m ε` on `vec q m ε j`. -/
@[simp, grind =] theorem lusztigBraidInvMap_vec (j : ℤ) :
    lusztigBraidInvMap q m ε (vec q m ε j) =
      ((-1 : ℂ) ^ ((m : ℤ) - j) * q ^ (-(((m : ℤ) - j) * (j - 1)))) • vec q m ε ((m : ℤ) - j) := by
  by_cases hj : 0 ≤ j ∧ j ≤ m
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), (i : ℤ) = j := ⟨⟨j.toNat, by omega⟩, by simp only; omega⟩
    rw [vec_coe, lusztigBraidInvMap_def, Module.Basis.constr_basis]
  · rw [vec_eq_zero_iff.mpr (by omega), vec_eq_zero_iff.mpr (by omega), map_zero, smul_zero]

/-- Action of `lusztigBraidInvMap q m ε` on `basis q m ε i`. -/
@[simp, grind =] theorem lusztigBraidInvMap_basis (i : Fin (m + 1)) :
    lusztigBraidInvMap q m ε (basis q m ε i) =
      ((-1 : ℂ) ^ ((m : ℤ) - (i : ℤ)) * q ^ (-(((m : ℤ) - (i : ℤ)) * ((i : ℤ) - 1)))) •
        vec q m ε ((m : ℤ) - (i : ℤ)) := by rw [← vec_coe, lusztigBraidInvMap_vec]

/-- Sharpness witness for the negated $q$-exponent in `lusztigBraidInvMap`: omitting the minus sign
in $v_j \mapsto (-1)^{m - j} q^{-(m - j)(j - 1)} v_{m - j}$ fails to invert `lusztigBraidMap`
at $q = 2, m = 1, \varepsilon = 1, j = 0$. -/
theorem unnegated_lusztigBraidInv_not_inverse :
    lusztigBraidMap (2 : ℂ) 1 1
      (((-1 : ℂ) ^ ((1 : ℤ) - 0) * (2 : ℂ) ^ (((1 : ℤ) - 0) * (0 - 1))) •
        vec (2 : ℂ) 1 1 ((1 : ℤ) - 0)) ≠ vec (2 : ℂ) 1 1 0 := by
  rw [map_smul, lusztigBraidMap_vec]; intro h
  have hc := congrArg (fun v ↦ (basis (2 : ℂ) 1 1).repr v 0) h; norm_num [basis_repr_vec] at hc
end BraidLadderDefs

section BraidLadder
variable (q : ℂ) [Fact (q ≠ 0)] (m : ℕ) (ε : ℤˣ)

/-- Diagonal action of $T_{m, \varepsilon}^2$ on ladder vectors:
$T_{m, \varepsilon}(T_{m, \varepsilon}(v_j)) = (-1)^m q^{2 j (m - j) - m} v_j$. -/
theorem lusztigBraidMap_lusztigBraidMap_vec (j : ℤ) :
    lusztigBraidMap q m ε (lusztigBraidMap q m ε (vec q m ε j)) =
      ((-1 : ℂ) ^ m * q ^ (2 * j * ((m : ℤ) - j) - m)) • vec q m ε j := by
  rw [lusztigBraidMap_vec, map_smul, lusztigBraidMap_vec, smul_smul,
    show (m : ℤ) - ((m : ℤ) - j) = j by ring]; congr 1
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ ((m : ℤ) - j) = (-1 : ℂ) ^ m := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), show j + ((m : ℤ) - j) = (m : ℤ) by ring,
      zpow_natCast]
  have hexp : q ^ (j * ((m : ℤ) - j - 1)) * q ^ (((m : ℤ) - j) * (j - 1)) =
      q ^ (2 * j * ((m : ℤ) - j) - m) := by rw [← zpow_add₀ (Fact.out : q ≠ 0)]; congr 1; ring
  linear_combination ((-1 : ℂ) ^ j * (-1 : ℂ) ^ ((m : ℤ) - j)) * hexp +
    q ^ (2 * j * ((m : ℤ) - j) - m) * hsign

private lemma zpow_sign_q_cancel (a e : ℤ) :
    ((-1 : ℂ) ^ a * q ^ e) * ((-1 : ℂ) ^ a * q ^ (-e)) = 1 := by
  have hs : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  have hq : q ^ e * q ^ (-e) = 1 := by
    rw [← zpow_add₀ (Fact.out : q ≠ 0), add_neg_cancel, zpow_zero]
  linear_combination ((-1 : ℂ) ^ a * (-1 : ℂ) ^ a) * hq + hs

/-- Right inverse identity $T_{m, \varepsilon} \circ T_{m, \varepsilon}^{-1} =
\mathrm{id}_{L_m^\varepsilon}$. -/
theorem lusztigBraidMap_comp_lusztigBraidInvMap :
    (lusztigBraidMap q m ε).comp (lusztigBraidInvMap q m ε) = LinearMap.id :=
  (basis q m ε).ext fun i ↦ by
    rw [LinearMap.comp_apply, lusztigBraidInvMap_basis, map_smul, lusztigBraidMap_vec, smul_smul,
      LinearMap.id_apply, ← vec_coe, show (m : ℤ) - ((m : ℤ) - (i : ℤ)) = (i : ℤ) by ring,
      mul_comm, zpow_sign_q_cancel, one_smul]

/-- Left inverse identity $T_{m, \varepsilon}^{-1} \circ T_{m, \varepsilon} =
\mathrm{id}_{L_m^\varepsilon}$. -/
theorem lusztigBraidInvMap_comp_lusztigBraidMap :
    (lusztigBraidInvMap q m ε).comp (lusztigBraidMap q m ε) = LinearMap.id :=
  (basis q m ε).ext fun i ↦ by
    rw [LinearMap.comp_apply, lusztigBraidMap_basis, map_smul, lusztigBraidInvMap_vec, smul_smul,
      LinearMap.id_apply, ← vec_coe, show (m : ℤ) - ((m : ℤ) - (i : ℤ)) = (i : ℤ) by ring,
      zpow_sign_q_cancel, one_smul]

/-- Lusztig's ladder reflection operator bundled as a $\mathbb{C}$-linear automorphism
$T_{m, \varepsilon} : L_m^\varepsilon \simeq_{\mathbb{C}} L_m^\varepsilon$. -/
@[expose] def lusztigBraidEquiv : LadderModule q m ε ≃ₗ[ℂ] LadderModule q m ε :=
  LinearEquiv.ofLinearMap (lusztigBraidMap q m ε) (lusztigBraidInvMap q m ε)
    (lusztigBraidMap_comp_lusztigBraidInvMap q m ε) (lusztigBraidInvMap_comp_lusztigBraidMap q m ε)

/-- Definitional unfolding of `PaperLib.UqSl2.LadderModule.lusztigBraidEquiv`. -/
theorem lusztigBraidEquiv_def : lusztigBraidEquiv q m ε =
    LinearEquiv.ofLinearMap (lusztigBraidMap q m ε) (lusztigBraidInvMap q m ε)
      (lusztigBraidMap_comp_lusztigBraidInvMap q m ε)
      (lusztigBraidInvMap_comp_lusztigBraidMap q m ε) := rfl

/-- Underlying linear map of `lusztigBraidEquiv q m ε`. -/
@[simp, grind =] theorem lusztigBraidEquiv_toLinearMap :
    (lusztigBraidEquiv q m ε).toLinearMap = lusztigBraidMap q m ε := rfl

/-- Underlying linear map of `(lusztigBraidEquiv q m ε).symm`. -/
@[simp, grind =] theorem lusztigBraidEquiv_symm_toLinearMap :
    (lusztigBraidEquiv q m ε).symm.toLinearMap = lusztigBraidInvMap q m ε := rfl

/-- Application of `lusztigBraidEquiv q m ε` agrees with `lusztigBraidMap q m ε`. -/
@[simp, grind =] theorem lusztigBraidEquiv_apply (v : LadderModule q m ε) :
    lusztigBraidEquiv q m ε v = lusztigBraidMap q m ε v := rfl

/-- Application of `(lusztigBraidEquiv q m ε).symm` agrees with `lusztigBraidInvMap q m ε`. -/
@[simp, grind =] theorem lusztigBraidEquiv_symm_apply (v : LadderModule q m ε) :
    (lusztigBraidEquiv q m ε).symm v = lusztigBraidInvMap q m ε v := rfl

private lemma lusztigBraidMap_e_smul_vec (j : ℤ) :
    lusztigBraidMap q m ε (e q • vec q m ε j) =
      lusztigBraid q (e q) • lusztigBraidMap q m ε (vec q m ε j) := by
  by_cases hj : 1 ≤ j ∧ j ≤ m
  · have hlhs : lusztigBraidMap q m ε (e q • vec q m ε j) =
        ((ε : ℂ) * quantumInteger q ((m : ℤ) - j + 1) *
          ((-1 : ℂ) ^ (j - 1) * q ^ ((j - 1) * ((m : ℤ) - (j - 1) - 1)))) •
            vec q m ε ((m : ℤ) - j + 1) := by
      rw [e_smul_vec, LinearMap.map_smul, lusztigBraidMap_vec, smul_smul,
        show (m : ℤ) - (j - 1) = (m : ℤ) - j + 1 by ring]
    have hrhs : lusztigBraid q (e q) • lusztigBraidMap q m ε (vec q m ε j) =
        (-(((-1 : ℂ) ^ j * q ^ (j * ((m : ℤ) - j - 1))) *
          ((ε : ℂ) * q ^ ((m : ℤ) - 2 * ((m : ℤ) - j))) *
          quantumInteger q ((m : ℤ) - j + 1))) • vec q m ε ((m : ℤ) - j + 1) := by
      rw [lusztigBraid_e, lusztigBraidMap_vec, neg_smul, mul_smul, smul_comm (k q), k_smul_vec,
        smul_comm (f q), smul_comm (f q), f_smul_vec, smul_smul, smul_smul, ← neg_smul]
    rw [hlhs, hrhs]; congr 1
    rw [zpow_sub_one₀ (neg_ne_zero.mpr one_ne_zero), inv_neg, inv_one,
      show (j - 1) * ((m : ℤ) - (j - 1) - 1) =
        j * ((m : ℤ) - j - 1) + ((m : ℤ) - 2 * ((m : ℤ) - j)) by ring,
      zpow_add₀ (Fact.out : q ≠ 0)]; ring
  · by_cases hj0 : j = 0
    · subst hj0
      rw [e_smul_vec, show (0 : ℤ) - 1 = -1 by decide, vec_eq_zero_of_neg (by omega), smul_zero,
        map_zero, lusztigBraid_e, lusztigBraidMap_vec, sub_zero, neg_smul, mul_smul,
        smul_comm (k q), k_smul_vec, smul_comm (f q), smul_comm (f q), f_smul_vec,
        vec_eq_zero_of_lt (by omega), smul_zero, smul_zero, smul_zero, neg_zero]
    · rw [vec_eq_zero_iff.mpr (by omega), smul_zero, map_zero, smul_zero]

private lemma lusztigBraidMap_f_smul_vec (j : ℤ) :
    lusztigBraidMap q m ε (f q • vec q m ε j) =
      lusztigBraid q (f q) • lusztigBraidMap q m ε (vec q m ε j) := by
  by_cases hj : 0 ≤ j ∧ j < m
  · have hlhs : lusztigBraidMap q m ε (f q • vec q m ε j) =
        (quantumInteger q (j + 1) *
          ((-1 : ℂ) ^ (j + 1) * q ^ ((j + 1) * ((m : ℤ) - (j + 1) - 1)))) •
            vec q m ε ((m : ℤ) - j - 1) := by
      rw [f_smul_vec, LinearMap.map_smul, lusztigBraidMap_vec, smul_smul,
        show (m : ℤ) - (j + 1) = (m : ℤ) - j - 1 by ring]
    have hrhs : lusztigBraid q (f q) • lusztigBraidMap q m ε (vec q m ε j) =
        (-(((-1 : ℂ) ^ j * q ^ (j * ((m : ℤ) - j - 1))) *
          ((ε : ℤ) * quantumInteger q (j + 1)) *
          ((ε : ℤ) * q ^ (2 * ((m : ℤ) - j - 1) - (m : ℤ))))) • vec q m ε ((m : ℤ) - j - 1) := by
      rw [lusztigBraid_f, lusztigBraidMap_vec, neg_smul, mul_smul, smul_comm (e q), e_smul_vec,
        smul_comm (kInv q), smul_comm (kInv q), kInv_smul_vec, smul_smul, smul_smul, ← neg_smul,
        show (m : ℤ) - ((m : ℤ) - j) + 1 = j + 1 by ring]
    rw [hlhs, hrhs]; congr 1
    have heps : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      simpa [sq] using Int.cast_units_sq (R := ℂ) ε
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero),
      show (j + 1) * ((m : ℤ) - (j + 1) - 1) =
        j * ((m : ℤ) - j - 1) + (2 * ((m : ℤ) - j - 1) - (m : ℤ)) by ring,
      zpow_add₀ (Fact.out : q ≠ 0)]
    linear_combination ((-1 : ℂ) ^ j * q ^ (j * ((m : ℤ) - j - 1)) *
      q ^ (2 * ((m : ℤ) - j - 1) - (m : ℤ)) * quantumInteger q (j + 1)) * heps
  · by_cases hjm : j = m
    · subst hjm
      rw [f_smul_vec, vec_eq_zero_of_lt (by omega), smul_zero, map_zero, lusztigBraid_f,
        lusztigBraidMap_vec, sub_self, neg_smul, mul_smul, smul_comm (e q), e_smul_vec,
        show (0 : ℤ) - 1 = -1 by decide, vec_eq_zero_of_neg (by omega), smul_zero, smul_zero,
        smul_zero, neg_zero]
    · rw [vec_eq_zero_iff.mpr (by omega), smul_zero, map_zero, smul_zero]

/-- Semilinear intertwining law $T_{m, \varepsilon}(x \cdot v) = T_q(x) \cdot T_{m, \varepsilon}(v)$
on $L_m^\varepsilon$. -/
theorem lusztigBraidMap_smul (x : UqSl2 q) (v : LadderModule q m ε) :
    lusztigBraidMap q m ε (x • v) = lusztigBraid q x • lusztigBraidMap q m ε v := by
  induction x using UqSl2.induction generalizing v with
  | algebraMap c => rw [AlgEquiv.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | generator g =>
    have hext : (lusztigBraidMap q m ε).comp
          (Algebra.lsmul ℂ ℂ (LadderModule q m ε) (generator q g)) =
        (Algebra.lsmul ℂ ℂ (LadderModule q m ε) (lusztigBraid q (generator q g))).comp
          (lusztigBraidMap q m ε) := (basis q m ε).ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
        ← vec_coe]
      cases g with
      | e => exact lusztigBraidMap_e_smul_vec q m ε i
      | f => exact lusztigBraidMap_f_smul_vec q m ε i
      | k =>
        change lusztigBraidMap q m ε (k q • vec q m ε i) =
          lusztigBraid q (k q) • lusztigBraidMap q m ε (vec q m ε i)
        rw [k_smul_vec, LinearMap.map_smul, lusztigBraid_k, lusztigBraidMap_vec,
          smul_comm (kInv q), kInv_smul_vec, smul_smul, smul_smul,
          show 2 * ((m : ℤ) - (i : ℤ)) - (m : ℤ) = (m : ℤ) - 2 * (i : ℤ) by ring]; congr 1; ring
      | kInv =>
        change lusztigBraidMap q m ε (kInv q • vec q m ε i) =
          lusztigBraid q (kInv q) • lusztigBraidMap q m ε (vec q m ε i)
        rw [kInv_smul_vec, LinearMap.map_smul, lusztigBraid_kInv, lusztigBraidMap_vec,
          smul_comm (k q), k_smul_vec, smul_smul, smul_smul,
          show (m : ℤ) - 2 * ((m : ℤ) - (i : ℤ)) = 2 * (i : ℤ) - (m : ℤ) by ring]; congr 1; ring
    simpa using LinearMap.congr_fun hext v

/-- Semilinear intertwining law $T_{m, \varepsilon}^{-1}(x \cdot v) = T'_q(x) \cdot
T_{m, \varepsilon}^{-1}(v)$ for the inverse ladder braid operator. -/
theorem lusztigBraidInvMap_smul (x : UqSl2 q) (v : LadderModule q m ε) :
    lusztigBraidInvMap q m ε (x • v) = (lusztigBraid q).symm x • lusztigBraidInvMap q m ε v := by
  apply (lusztigBraidEquiv q m ε).injective
  rw [lusztigBraidEquiv_apply, lusztigBraidEquiv_apply, ← LinearMap.comp_apply,
    lusztigBraidMap_comp_lusztigBraidInvMap, LinearMap.id_apply, lusztigBraidMap_smul,
    AlgEquiv.apply_symm_apply, ← LinearMap.comp_apply,
    lusztigBraidMap_comp_lusztigBraidInvMap, LinearMap.id_apply]

/-- Semilinear intertwining law for `(lusztigBraidEquiv q m ε).symm`. -/
theorem lusztigBraidEquiv_symm_smul (x : UqSl2 q) (v : LadderModule q m ε) :
    (lusztigBraidEquiv q m ε).symm (x • v) =
      (lusztigBraid q).symm x • (lusztigBraidEquiv q m ε).symm v :=
  lusztigBraidInvMap_smul q m ε x v

/-- Weight-space Weyl reflection: $T_{m, \varepsilon}$ maps $(L_m^\varepsilon)_\mu$ onto
$(L_m^\varepsilon)_{\mu^{-1}}$ for every $\mu \in \mathbb{C}$. -/
theorem map_lusztigBraidMap_weightSpace (μ : ℂ) :
    (weightSpace q (LadderModule q m ε) μ).map (lusztigBraidMap q m ε) =
      weightSpace q (LadderModule q m ε) μ⁻¹ := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_weightSpace_iff, ← lusztigBraid_kInv q, ← lusztigBraidMap_smul,
      kInv_smul_of_mem_weightSpace hv, map_smul]
  · intro hw
    refine Submodule.mem_map.mpr ⟨lusztigBraidInvMap q m ε w, ?_,
      LinearMap.congr_fun (lusztigBraidMap_comp_lusztigBraidInvMap q m ε) w⟩
    rw [mem_weightSpace_iff, ← lusztigBraid_symm_kInv q, ← lusztigBraidInvMap_smul,
      kInv_smul_of_mem_weightSpace hw, inv_inv, map_smul]
end BraidLadder

section TensorBraidLadder
variable (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) (ε δ : ℤˣ)

/-- The $\mathbb{C}$-linear tensor product $T_{m, \varepsilon} \otimes T_{n, \delta}$ on
`BialgebraModule.Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)`. -/
@[expose] def tensorLusztigBraidMap :
    Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :=
  (tensorEquiv ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)).symm.toLinearMap.comp
    ((TensorProduct.map (lusztigBraidMap q m ε) (lusztigBraidMap q n δ)).comp
      (tensorEquiv ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)).toLinearMap)

/-- Definitional unfolding of `PaperLib.UqSl2.LadderModule.tensorLusztigBraidMap`. -/
theorem tensorLusztigBraidMap_def : tensorLusztigBraidMap q m n ε δ =
    (tensorEquiv ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)).symm.toLinearMap.comp
      ((TensorProduct.map (lusztigBraidMap q m ε) (lusztigBraidMap q n δ)).comp
        (tensorEquiv ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)).toLinearMap) := rfl

/-- Action of `tensorLusztigBraidMap q m n ε δ` on a pure tensor $v \otimes w$. -/
@[simp, grind =] theorem tensorLusztigBraidMap_tmul (v : LadderModule q m ε)
    (w : LadderModule q n δ) : tensorLusztigBraidMap q m n ε δ (tmul ℂ (UqSl2 q) v w) =
      tmul ℂ (UqSl2 q) (lusztigBraidMap q m ε v) (lusztigBraidMap q n δ w) := by
  simp [tensorLusztigBraidMap_def]
end TensorBraidLadder
end LadderModule

private lemma f_mul_e_pow {q : ℂ} (r : ℕ) :
    f q * e q ^ r = e q ^ r * f q -
      (quantumInteger q r * (q - q⁻¹)⁻¹) • (e q ^ (r - 1) *
        (q ^ (r - 1) • k q - q⁻¹ ^ (r - 1) • kInv q)) := by
  let t : GeneratorTuple q (UqSl2 q) :=
    { e := f q, f := e q, k := kInv q, kInv := k q
      k_mul_kInv := kInv_mul_k, kInv_mul_k := k_mul_kInv, k_mul_e := kInv_mul_f
      k_mul_f := kInv_mul_e
      e_mul_f_sub_f_mul_e := by rw [← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub] }
  have h := congrArg (lift t) (e_mul_f_pow (q := q) r)
  simp only [map_mul, map_pow, map_add, map_sub, map_smul, lift_generator,
    GeneratorTuple.toFun_e, GeneratorTuple.toFun_f, GeneratorTuple.toFun_k,
    GeneratorTuple.toFun_kInv, t] at h
  rw [← neg_sub (q ^ (r - 1) • k q), mul_neg, smul_neg, ← sub_eq_add_neg] at h; exact h

private lemma k_mul_e_pow {q : ℂ} (r : ℕ) : k q * e q ^ r = (q ^ 2) ^ r • (e q ^ r * k q) := by
  have h : SemiconjBy (k q) (e q) (q ^ 2 • e q) := by rw [SemiconjBy, k_mul_e, smul_mul_assoc]
  rw [(h.pow_right r).eq, smul_pow, smul_mul_assoc]

private lemma kInv_mul_e_pow {q : ℂ} (r : ℕ) :
    kInv q * e q ^ r = (q⁻¹ ^ 2) ^ r • (e q ^ r * kInv q) := by
  have h : SemiconjBy (kInv q) (e q) (q⁻¹ ^ 2 • e q) :=
    (kInv_mul_e (q := q)).trans (smul_mul_assoc _ _ _).symm
  rw [(h.pow_right r).eq, smul_pow, smul_mul_assoc]

/-- The $r$-th coefficient $q^{r(r - 1)/2} (q - q^{-1})^r / [r]_q!$ of the quasi-$R$-matrix. -/
@[expose] def quasiRCoeff (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (r * (r - 1) / 2) * (q - q⁻¹) ^ r / quantumFactorial q r

/-- Definitional unfolding of `PaperLib.UqSl2.quasiRCoeff`. -/
theorem quasiRCoeff_def (q : ℂ) (r : ℕ) :
    quasiRCoeff q r = q ^ (r * (r - 1) / 2) * (q - q⁻¹) ^ r / quantumFactorial q r := rfl

/-- The zeroth quasi-$R$-matrix coefficient is $1$. -/
@[simp, grind =] theorem quasiRCoeff_zero (q : ℂ) : quasiRCoeff q 0 = 1 := by simp [quasiRCoeff_def]

/-- The $r$-th coefficient $(-1)^r q^{-r(r - 1)/2} (q - q^{-1})^r / [r]_q!$ of the inverse
quasi-$R$-matrix. -/
@[expose] def quasiRInvCoeff (q : ℂ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1) / 2) * (q - q⁻¹) ^ r / quantumFactorial q r

/-- Definitional unfolding of `PaperLib.UqSl2.quasiRInvCoeff`. -/
theorem quasiRInvCoeff_def (q : ℂ) (r : ℕ) : quasiRInvCoeff q r =
    (-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1) / 2) * (q - q⁻¹) ^ r / quantumFactorial q r := rfl

/-- The zeroth inverse quasi-$R$-matrix coefficient is $1$. -/
@[simp, grind =] theorem quasiRInvCoeff_zero (q : ℂ) :
    quasiRInvCoeff q 0 = 1 := by simp [quasiRInvCoeff_def]

private lemma quasiRCoeff_succ {q : ℂ} (hq : IsGenericQuantumParameter q) (r : ℕ) :
    quasiRCoeff q (r + 1) * quantumInteger q (r + 1) * (q - q⁻¹)⁻¹ = quasiRCoeff q r * q ^ r := by
  have hd : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hqi : quantumInteger q (r + 1) ≠ 0 := quantumInteger_ne_zero hq (by omega)
  have hchoose : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
    rcases r with _ | r; · simp
    rw [Nat.add_sub_cancel, show (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
  rw [quasiRCoeff_def, quasiRCoeff_def, Nat.add_sub_cancel, hchoose, pow_add, pow_succ,
    quantumFactorial_succ]
  generalize q - q⁻¹ = d at hd ⊢; generalize quantumInteger q (r + 1) = qi at hqi ⊢
  generalize quantumFactorial q r = qf; field_simp [hd, hqi]

private lemma two_mul_choose_two_cast (k : ℕ) :
    2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  rcases k with _ | k; · simp
  simpa [Nat.add_sub_cancel, add_sub_cancel_right] using
    (congrArg Nat.cast (Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1))) :
      ((2 * ((k + 1) * k / 2) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ))

private lemma sum_quasiRCoeff_mul_quasiRInvCoeff {q : ℂ} (hq : IsGenericQuantumParameter q)
    (N : ℕ) : ∑ r ∈ Finset.range (N + 1), quasiRCoeff q (N - r) * quasiRInvCoeff q r =
      if N = 0 then 1 else 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hfacN : quantumFactorial q N ≠ 0 := quantumFactorial_ne_zero hq N
  have hterm : ∀ r ∈ Finset.range (N + 1), quasiRCoeff q (N - r) * quasiRInvCoeff q r =
      ((q - q⁻¹) ^ N * q ^ (N * (N - 1) / 2) / quantumFactorial q N) *
        ((-1 : ℂ) ^ r * (q⁻¹) ^ ((r : ℤ) * ((N : ℤ) - 1)) * quantumBinomial q N r) := by
    intro r hr; have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfac_r : quantumFactorial q r ≠ 0 := quantumFactorial_ne_zero hq r
    have hfac_sub : quantumFactorial q (N - r) ≠ 0 := quantumFactorial_ne_zero hq (N - r)
    have hexp : (((N - r) * (N - r - 1) / 2 : ℕ) : ℤ) - ((r * (r - 1) / 2 : ℕ) : ℤ) =
        ((N * (N - 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((N : ℤ) - 1) := by
      have h1 := two_mul_choose_two_cast (N - r)
      have h2 := two_mul_choose_two_cast r; have h3 := two_mul_choose_two_cast N
      rw [Nat.cast_sub hrN] at h1; linarith
    have hqpow : q ^ ((N - r) * (N - r - 1) / 2) * (q⁻¹) ^ (r * (r - 1) / 2) =
        q ^ (N * (N - 1) / 2) * (q⁻¹) ^ ((r : ℤ) * ((N : ℤ) - 1)) := by
      rw [inv_pow, inv_zpow, ← zpow_natCast q ((N - r) * (N - r - 1) / 2),
        ← zpow_natCast q (r * (r - 1) / 2), ← zpow_natCast q (N * (N - 1) / 2), ← zpow_neg,
        ← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← sub_eq_add_neg, ← sub_eq_add_neg, hexp]
    rw [quasiRCoeff_def, quasiRInvCoeff_def, quantumBinomial_eq_div hfacN hrN]
    have hd : (q - q⁻¹) ^ (N - r) * (q - q⁻¹) ^ r = (q - q⁻¹) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hrN]
    calc
      _ = (-1 : ℂ) ^ r * (q ^ ((N - r) * (N - r - 1) / 2) * (q⁻¹) ^ (r * (r - 1) / 2)) *
            ((q - q⁻¹) ^ (N - r) * (q - q⁻¹) ^ r) /
            (quantumFactorial q r * quantumFactorial q (N - r)) := by ring
      _ = _ := by rw [hqpow, hd]; field_simp [hfacN, hfac_r, hfac_sub]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt := sum_alternating_quantumBinomial (inv_ne_zero hq0) N
  simp only [quantumBinomial_inv] at halt; rw [halt]
  rcases eq_or_ne N 0 with rfl | hN <;> simp [*]

private lemma sum_quasiRInvCoeff_mul_quasiRCoeff {q : ℂ} (hq : IsGenericQuantumParameter q)
    (N : ℕ) : ∑ r ∈ Finset.range (N + 1), quasiRInvCoeff q (N - r) * quasiRCoeff q r =
      if N = 0 then 1 else 0 := by
  rw [← sum_quasiRCoeff_mul_quasiRInvCoeff hq N, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [Nat.add_sub_cancel, show N - (N - r) = r by rw [Finset.mem_range] at hr; omega, mul_comm]

open BialgebraModule TauCeti.UqSl2.LadderModule PaperLib.UqSl2.LadderModule
/-- Factorwise $\mathbb{C}$-linear endomorphism $(a \otimes b)$ on
`BialgebraModule.Tensor ℂ (UqSl2 q) M N`, sending $v \otimes w \mapsto (a \cdot v) \otimes
(b \cdot w)$. -/
@[expose] def tensorPairEnd (q : ℂ) [Fact (q ≠ 0)] (M N : Type*)
    [AddCommGroup M] [Module ℂ M] [Module (UqSl2 q) M] [IsScalarTower ℂ (UqSl2 q) M]
    [AddCommGroup N] [Module ℂ N] [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N]
    (a b : UqSl2 q) : Module.End ℂ (Tensor ℂ (UqSl2 q) M N) :=
  (tensorEquiv ℂ (UqSl2 q) M N).symm.toLinearMap.comp
    ((tensorPairAction ℂ M N (a ⊗ₜ[ℂ] b)).comp (tensorEquiv ℂ (UqSl2 q) M N).toLinearMap)

/-- Definitional unfolding of `PaperLib.UqSl2.tensorPairEnd`. -/
theorem tensorPairEnd_def (q : ℂ) [Fact (q ≠ 0)] (M N : Type*)
    [AddCommGroup M] [Module ℂ M] [Module (UqSl2 q) M] [IsScalarTower ℂ (UqSl2 q) M]
    [AddCommGroup N] [Module ℂ N] [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N]
    (a b : UqSl2 q) :
    tensorPairEnd q M N a b = (tensorEquiv ℂ (UqSl2 q) M N).symm.toLinearMap.comp
      ((tensorPairAction ℂ M N (a ⊗ₜ[ℂ] b)).comp (tensorEquiv ℂ (UqSl2 q) M N).toLinearMap) := rfl
section TensorPairEndAPI
variable (q : ℂ) [Fact (q ≠ 0)] {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [Module (UqSl2 q) M] [IsScalarTower ℂ (UqSl2 q) M]
  [AddCommGroup N] [Module ℂ N] [Module (UqSl2 q) N] [IsScalarTower ℂ (UqSl2 q) N]
private lemma ext_on_tensor {f g : Module.End ℂ (Tensor ℂ (UqSl2 q) M N)}
    (h : ∀ v w, f (tmul ℂ (UqSl2 q) v w) = g (tmul ℂ (UqSl2 q) v w)) : f = g := by
  apply LinearMap.ext; intro z; induction z using Tensor.inductionOn with
  | htmul v w => exact h v w
  | hadd x y hx hy => simp only [map_add, hx, hy]

/-- Action of `tensorPairEnd q M N a b` on a pure tensor $v \otimes w$. -/
@[simp, grind =] theorem tensorPairEnd_tmul (a b : UqSl2 q) (v : M) (w : N) :
    tensorPairEnd q M N a b (tmul ℂ (UqSl2 q) v w) =
      tmul ℂ (UqSl2 q) (a • v) (b • w) := by simp [tensorPairEnd_def]

/-- `tensorPairEnd q M N 1 1` is the identity endomorphism. -/
@[simp, grind =] theorem tensorPairEnd_one_one : tensorPairEnd q M N 1 1 = 1 :=
  ext_on_tensor q fun _ _ ↦ by simp

/-- Multiplication of factorwise tensor endomorphisms multiplies each tensor factor. -/
theorem tensorPairEnd_mul (a₁ b₁ a₂ b₂ : UqSl2 q) :
    tensorPairEnd q M N a₁ b₁ * tensorPairEnd q M N a₂ b₂ =
      tensorPairEnd q M N (a₁ * a₂) (b₁ * b₂) := ext_on_tensor q fun _ _ ↦ by simp [mul_smul]

/-- Composition of factorwise tensor endomorphisms multiplies each tensor factor. -/
theorem tensorPairEnd_comp (a₁ b₁ a₂ b₂ : UqSl2 q) :
    (tensorPairEnd q M N a₁ b₁).comp (tensorPairEnd q M N a₂ b₂) =
      tensorPairEnd q M N (a₁ * a₂) (b₁ * b₂) := tensorPairEnd_mul q a₁ b₁ a₂ b₂

/-- Powers of a factorwise tensor endomorphism act by powers on each tensor factor. -/
theorem tensorPairEnd_pow (a b : UqSl2 q) (r : ℕ) :
    (tensorPairEnd q M N a b) ^ r = tensorPairEnd q M N (a ^ r) (b ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [pow_succ, ih, tensorPairEnd_mul]

private lemma tensorPairEnd_add_left (a₁ a₂ b : UqSl2 q) :
    tensorPairEnd q M N (a₁ + a₂) b = tensorPairEnd q M N a₁ b + tensorPairEnd q M N a₂ b :=
  ext_on_tensor q fun _ _ ↦ by simp [add_smul]

private lemma tensorPairEnd_sub_left (a₁ a₂ b : UqSl2 q) :
    tensorPairEnd q M N (a₁ - a₂) b = tensorPairEnd q M N a₁ b - tensorPairEnd q M N a₂ b :=
  ext_on_tensor q fun _ _ ↦ by simp [sub_eq_add_neg, add_smul]

private lemma tensorPairEnd_smul_left (c : ℂ) (a b : UqSl2 q) :
    tensorPairEnd q M N (c • a) b = c • tensorPairEnd q M N a b :=
  ext_on_tensor q fun _ _ ↦ by simp [smul_assoc, smul_tmul']

private lemma tensorPairEnd_sub_right (a b₁ b₂ : UqSl2 q) :
    tensorPairEnd q M N a (b₁ - b₂) = tensorPairEnd q M N a b₁ - tensorPairEnd q M N a b₂ :=
  ext_on_tensor q fun _ _ ↦ by simp [sub_eq_add_neg, add_smul]

private lemma tensorPairEnd_smul_right (c : ℂ) (a b : UqSl2 q) :
    tensorPairEnd q M N a (c • b) = c • tensorPairEnd q M N a b :=
  ext_on_tensor q fun _ _ ↦ by simp [smul_assoc]

/-- Coproduct action of $E$ expressed via `PaperLib.UqSl2.tensorPairEnd`. -/
theorem e_smul_eq_tensorPairEnd (z : Tensor ℂ (UqSl2 q) M N) :
    e q • z = (tensorPairEnd q M N (e q) 1 + tensorPairEnd q M N (k q) (e q)) z :=
  LinearMap.congr_fun (ext_on_tensor (f := Algebra.lsmul ℂ ℂ _ (e q)) q fun _ _ ↦ by simp) z

/-- Coproduct action of $F$ expressed via `PaperLib.UqSl2.tensorPairEnd`. -/
theorem f_smul_eq_tensorPairEnd (z : Tensor ℂ (UqSl2 q) M N) :
    f q • z = (tensorPairEnd q M N (f q) (kInv q) + tensorPairEnd q M N 1 (f q)) z :=
  LinearMap.congr_fun (ext_on_tensor (f := Algebra.lsmul ℂ ℂ _ (f q)) q fun _ _ ↦ by simp) z

/-- Coproduct action of $K$ expressed via `PaperLib.UqSl2.tensorPairEnd`. -/
theorem k_smul_eq_tensorPairEnd (z : Tensor ℂ (UqSl2 q) M N) :
    k q • z = tensorPairEnd q M N (k q) (k q) z :=
  LinearMap.congr_fun (ext_on_tensor (f := Algebra.lsmul ℂ ℂ _ (k q)) q fun _ _ ↦ by simp) z

/-- Coproduct action of $K^{-1}$ expressed via `PaperLib.UqSl2.tensorPairEnd`. -/
theorem kInv_smul_eq_tensorPairEnd (z : Tensor ℂ (UqSl2 q) M N) :
    kInv q • z = tensorPairEnd q M N (kInv q) (kInv q) z :=
  LinearMap.congr_fun (ext_on_tensor (f := Algebra.lsmul ℂ ℂ _ (kInv q)) q fun _ _ ↦ by simp) z
end TensorPairEndAPI

/-- Truncated quasi-$R$-matrix operator $\Theta_{m, n}^{\varepsilon, \delta} =
\sum_{r = 0}^{\min(m, n)} c_r (F^r \otimes E^r)$ on $L_m^\varepsilon \otimes^{U_q}_{\mathbb{C}}
L_n^\delta$. -/
@[expose] def quasiRMatrix (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) (ε δ : ℤˣ) :
    Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :=
  ∑ r ∈ Finset.range (min m n + 1),
    quasiRCoeff q r • tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r)

/-- Definitional unfolding of `PaperLib.UqSl2.quasiRMatrix`. -/
theorem quasiRMatrix_def (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) (ε δ : ℤˣ) :
    quasiRMatrix q m n ε δ = ∑ r ∈ Finset.range (min m n + 1), quasiRCoeff q r •
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r) := rfl

/-- Inverse truncated quasi-$R$-matrix operator $\overline{\Theta}_{m, n}^{\varepsilon, \delta} =
\sum_{r = 0}^{\min(m, n)} \overline{c}_r (F^r \otimes E^r)$ on
$L_m^\varepsilon \otimes^{U_q}_{\mathbb{C}} L_n^\delta$. -/
@[expose] def quasiRMatrixInv (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) (ε δ : ℤˣ) :
    Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :=
  ∑ r ∈ Finset.range (min m n + 1), quasiRInvCoeff q r •
    tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r)

/-- Definitional unfolding of `PaperLib.UqSl2.quasiRMatrixInv`. -/
theorem quasiRMatrixInv_def (q : ℂ) [Fact (q ≠ 0)] (m n : ℕ) (ε δ : ℤˣ) :
    quasiRMatrixInv q m n ε δ = ∑ r ∈ Finset.range (min m n + 1), quasiRInvCoeff q r •
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r) := rfl

private lemma sum_convolve_eq_one_of_orth {A : Type*} [Ring A] [Algebra ℂ A] (X : A) (L : ℕ)
    (hX : ∀ r, L < r → X ^ r = 0) {α β : ℕ → ℂ}
    (horth : ∀ N, ∑ r ∈ Finset.range (N + 1), α (N - r) * β r = if N = 0 then 1 else 0) :
    (∑ a ∈ Finset.range (L + 1), α a • X ^ a) *
      (∑ b ∈ Finset.range (L + 1), β b • X ^ b) = 1 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add, ← Finset.sum_product']
  have hsub : (∑ p ∈ Finset.range (L + 1) ×ˢ Finset.range (L + 1),
        (α p.1 * β p.2) • X ^ (p.1 + p.2)) =
      ∑ p ∈ (Finset.range (L + 1)).biUnion Finset.antidiagonal,
        (α p.1 * β p.2) • X ^ (p.1 + p.2) := by
    symm; refine Finset.sum_subset (fun ⟨a, b⟩ h ↦ ?_) fun ⟨a, b⟩ _ hnot ↦ ?_
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at h
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, not_exists,
        not_and] at hnot
      rw [hX (a + b) (by have := hnot (a + b); omega), smul_zero]
  rw [hsub, Finset.sum_biUnion (fun N _ M _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
    hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2)))]
  have hanti (N : ℕ) : (∑ p ∈ Finset.antidiagonal N, (α p.1 * β p.2) • X ^ (p.1 + p.2)) =
      (∑ r ∈ Finset.range (N + 1), α (N - r) * β r) • X ^ N := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_reflect (fun r ↦ α (N - r) * β r) (N + 1), Finset.sum_smul]
    exact Finset.sum_congr rfl fun r hr ↦ by
      dsimp only; rw [Finset.mem_range] at hr
      rw [Nat.add_sub_cancel, show r + (N - r) = N by omega, show N - (N - r) = r by omega]
  simp_rw [hanti]; rw [Finset.sum_eq_single 0]
  · rw [horth 0]; simp
  · intro N _ hN0; rw [horth N, ite_eq_right hN0, zero_smul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

private lemma sum_pow_comm_telescope {A : Type*} [Ring A] [Algebra ℂ A] {c : ℕ → ℂ}
    {P₁ P₂ Q₁ Q₂ X : A} {T : ℕ → A} (L : ℕ) (hc0 : c 0 = 1) (h0 : P₁ + P₂ - (Q₁ + Q₂) = -T 0)
    (hstep : ∀ r, c (r + 1) • (P₁ * X ^ (r + 1) + P₂ * X ^ (r + 1) -
      (X ^ (r + 1) * Q₁ + X ^ (r + 1) * Q₂)) = T r - T (r + 1)) (hTL : T L = 0) :
    (P₁ + P₂) * (∑ r ∈ Finset.range (L + 1), c r • X ^ r) =
      (∑ r ∈ Finset.range (L + 1), c r • X ^ r) * (Q₁ + Q₂) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm (r : ℕ) : (P₁ + P₂) * (c r • X ^ r) - (c r • X ^ r) * (Q₁ + Q₂) =
      (if r = 0 then 0 else T (r - 1)) - T r := by
    rw [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, ← smul_sub]
    rcases r with _ | r; · simp [hc0, h0]
    simpa using hstep r
  have htel : ∀ K, (∑ r ∈ Finset.range (K + 1), ((if r = 0 then 0 else T (r - 1)) - T r)) =
      -T K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; simp only [Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]; abel
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, htel L, hTL, neg_zero]

section QuasiRMatrixProps
variable {q : ℂ} [Fact (q ≠ 0)]
private lemma tensorPairEnd_f_pow_mul_eq_zero {m n r : ℕ} {ε δ : ℤˣ} (hm : m < r)
    (a b : UqSl2 q) :
    tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r * a) b = 0 :=
  ext_on_tensor q fun v w ↦ by
    have hlin : Algebra.lsmul ℂ ℂ (LadderModule q m ε) (f q ^ r) = 0 := (basis q m ε).ext fun i ↦ by
      change f q ^ r • basis q m ε i = 0
      rw [← vec_coe, f_pow_smul_vec, vec_eq_zero_of_lt (by omega), smul_zero]
    have hv : f q ^ r • (a • v) = 0 := LinearMap.congr_fun hlin (a • v)
    rw [tensorPairEnd_tmul, LinearMap.zero_apply, mul_smul, hv, zero_tmul]

private lemma tensorPairEnd_e_pow_mul_eq_zero {m n r : ℕ} {ε δ : ℤˣ} (hn : n < r)
    (a b : UqSl2 q) :
    tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) a (e q ^ r * b) = 0 :=
  ext_on_tensor q fun v w ↦ by
    have hlin : Algebra.lsmul ℂ ℂ (LadderModule q n δ) (e q ^ r) = 0 := (basis q n δ).ext fun j ↦ by
      change e q ^ r • basis q n δ j = 0
      rw [← vec_coe, e_pow_smul_vec, vec_eq_zero_of_neg (by omega), smul_zero]
    have hw : e q ^ r • (b • w) = 0 := LinearMap.congr_fun hlin (b • w)
    rw [tensorPairEnd_tmul, LinearMap.zero_apply, mul_smul, hw, tmul_zero]

private lemma tensorPairEnd_f_pow_e_pow_eq_zero_of_gt {m n r : ℕ} {ε δ : ℤˣ} (hr : min m n < r) :
    tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r) = 0 := by
  rcases min_lt_iff.mp hr with hm | hn
  · simpa using tensorPairEnd_f_pow_mul_eq_zero (n := n) (ε := ε) (δ := δ) hm 1 (e q ^ r)
  · simpa using tensorPairEnd_e_pow_mul_eq_zero (m := m) (ε := ε) (δ := δ) hn (f q ^ r) 1

/-- Cutoff-independence of `quasiRMatrix`: summing up to any $N \ge \min(m, n)$ gives
$\Theta_{m, n}^{\varepsilon, \delta}$. -/
theorem quasiRMatrix_eq_sum_range_of_le (m n : ℕ) (ε δ : ℤˣ) {N : ℕ} (hN : min m n ≤ N) :
    quasiRMatrix q m n ε δ = ∑ r ∈ Finset.range (N + 1), quasiRCoeff q r •
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r) :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun _ _ hr ↦ by
    rw [tensorPairEnd_f_pow_e_pow_eq_zero_of_gt (by rw [Finset.mem_range] at hr; omega), smul_zero]

/-- Cutoff-independence of `quasiRMatrixInv`: summing up to any $N \ge \min(m, n)$ gives
$\overline{\Theta}_{m, n}^{\varepsilon, \delta}$. -/
theorem quasiRMatrixInv_eq_sum_range_of_le (m n : ℕ) (ε δ : ℤˣ) {N : ℕ} (hN : min m n ≤ N) :
    quasiRMatrixInv q m n ε δ = ∑ r ∈ Finset.range (N + 1), quasiRInvCoeff q r •
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q ^ r) (e q ^ r) :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun _ _ hr ↦ by
    rw [tensorPairEnd_f_pow_e_pow_eq_zero_of_gt (by rw [Finset.mem_range] at hr; omega), smul_zero]

/-- Right inverse identity $\Theta_{m, n}^{\varepsilon, \delta} \circ
\overline{\Theta}_{m, n}^{\varepsilon, \delta} = \mathrm{id}$ at a generic quantum parameter $q$. -/
theorem quasiRMatrix_comp_quasiRMatrixInv (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (ε δ : ℤˣ) :
    (quasiRMatrix q m n ε δ).comp (quasiRMatrixInv q m n ε δ) = LinearMap.id := by
  change quasiRMatrix q m n ε δ * quasiRMatrixInv q m n ε δ = 1
  rw [quasiRMatrix_def, quasiRMatrixInv_def]; simp_rw [← tensorPairEnd_pow q (f q) (e q)]
  exact sum_convolve_eq_one_of_orth _ (min m n)
    (fun r hr ↦ by rw [tensorPairEnd_pow, tensorPairEnd_f_pow_e_pow_eq_zero_of_gt hr])
    (sum_quasiRCoeff_mul_quasiRInvCoeff hq)

/-- Left inverse identity $\overline{\Theta}_{m, n}^{\varepsilon, \delta} \circ
\Theta_{m, n}^{\varepsilon, \delta} = \mathrm{id}$ at a generic quantum parameter $q$. -/
theorem quasiRMatrixInv_comp_quasiRMatrix (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (ε δ : ℤˣ) :
    (quasiRMatrixInv q m n ε δ).comp (quasiRMatrix q m n ε δ) = LinearMap.id := by
  change quasiRMatrixInv q m n ε δ * quasiRMatrix q m n ε δ = 1
  rw [quasiRMatrixInv_def, quasiRMatrix_def]; simp_rw [← tensorPairEnd_pow q (f q) (e q)]
  exact sum_convolve_eq_one_of_orth _ (min m n)
    (fun r hr ↦ by rw [tensorPairEnd_pow, tensorPairEnd_f_pow_e_pow_eq_zero_of_gt hr])
    (sum_quasiRInvCoeff_mul_quasiRCoeff hq)

/-- The truncated quasi-$R$-matrix bundled as a $\mathbb{C}$-linear automorphism of
$L_m^\varepsilon \otimes^{U_q}_{\mathbb{C}} L_n^\delta$ at a generic quantum parameter $q$. -/
@[expose] def quasiRMatrixEquiv (hq : IsGenericQuantumParameter q) (m n : ℕ) (ε δ : ℤˣ) :
    Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) ≃ₗ[ℂ]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) :=
  LinearEquiv.ofLinearMap (quasiRMatrix q m n ε δ) (quasiRMatrixInv q m n ε δ)
    (quasiRMatrix_comp_quasiRMatrixInv hq m n ε δ) (quasiRMatrixInv_comp_quasiRMatrix hq m n ε δ)

/-- Definitional unfolding of `PaperLib.UqSl2.quasiRMatrixEquiv`. -/
theorem quasiRMatrixEquiv_def (hq : IsGenericQuantumParameter q) (m n : ℕ) (ε δ : ℤˣ) :
    quasiRMatrixEquiv hq m n ε δ = LinearEquiv.ofLinearMap (quasiRMatrix q m n ε δ)
      (quasiRMatrixInv q m n ε δ) (quasiRMatrix_comp_quasiRMatrixInv hq m n ε δ)
      (quasiRMatrixInv_comp_quasiRMatrix hq m n ε δ) := rfl

/-- Underlying linear map of `quasiRMatrixEquiv hq m n ε δ`. -/
@[simp, grind =] theorem quasiRMatrixEquiv_toLinearMap (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (ε δ : ℤˣ) :
    (quasiRMatrixEquiv hq m n ε δ).toLinearMap = quasiRMatrix q m n ε δ := rfl

/-- Underlying linear map of `(quasiRMatrixEquiv hq m n ε δ).symm`. -/
@[simp, grind =] theorem quasiRMatrixEquiv_symm_toLinearMap (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (ε δ : ℤˣ) :
    (quasiRMatrixEquiv hq m n ε δ).symm.toLinearMap = quasiRMatrixInv q m n ε δ := rfl

/-- Application of `quasiRMatrixEquiv hq m n ε δ` agrees with `quasiRMatrix q m n ε δ`. -/
@[simp, grind =] theorem quasiRMatrixEquiv_apply (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (ε δ : ℤˣ) (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :
    quasiRMatrixEquiv hq m n ε δ z = quasiRMatrix q m n ε δ z := rfl

/-- Application of `(quasiRMatrixEquiv hq m n ε δ).symm` agrees with `quasiRMatrixInv`. -/
@[simp, grind =] theorem quasiRMatrixEquiv_symm_apply (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (ε δ : ℤˣ) (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :
    (quasiRMatrixEquiv hq m n ε δ).symm z = quasiRMatrixInv q m n ε δ z := rfl

/-- Raising-generator commutation identity for the truncated quasi-$R$-matrix:
$(E \otimes 1 + K^{-1} \otimes E) \circ \Theta_{m, n}^{\varepsilon, \delta} =
\Theta_{m, n}^{\varepsilon, \delta} \circ (E \otimes 1 + K \otimes E)$. -/
theorem e_comm_quasiRMatrix (hq : IsGenericQuantumParameter q) (m n : ℕ) (ε δ : ℤˣ) :
    (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (e q) 1 +
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (kInv q) (e q)).comp
        (quasiRMatrix q m n ε δ) =
    (quasiRMatrix q m n ε δ).comp
      (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (e q) 1 +
        tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (k q) (e q)) := by
  set M := LadderModule q m ε; set N_mod := LadderModule q n δ; set P := max m n + 1
  change (_ + _) * quasiRMatrix q m n ε δ = quasiRMatrix q m n ε δ * (_ + _)
  rw [quasiRMatrix_eq_sum_range_of_le m n ε δ (N := P) (by omega)]
  simp_rw [← tensorPairEnd_pow q (f q) (e q)]
  refine sum_pow_comm_telescope (T := fun r ↦ (quasiRCoeff q r * q ^ r) •
    tensorPairEnd q M N_mod (f q ^ r * (q⁻¹ ^ r • k q - q ^ r • kInv q)) (e q ^ (r + 1))) P
    (quasiRCoeff_zero q) ?_ (fun r ↦ ?_) ?_
  · simp only [zero_add, pow_zero, pow_one, quasiRCoeff_zero, one_mul, one_smul,
      tensorPairEnd_sub_left]; dsimp only [M, N_mod]; abel
  · simp only [tensorPairEnd_pow, tensorPairEnd_mul, mul_one, one_mul, ← pow_succ, ← pow_succ',
      smul_sub, smul_add]
    have hcomm : quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (e q * f q ^ (r + 1))
          (e q ^ (r + 1)) =
        quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (f q ^ (r + 1) * e q) (e q ^ (r + 1)) +
          (quasiRCoeff q r * q ^ r) • tensorPairEnd q M N_mod
            (f q ^ r * (q⁻¹ ^ r • k q - q ^ r • kInv q)) (e q ^ (r + 1)) := by
      rw [e_mul_f_pow (r + 1), Nat.add_sub_cancel, tensorPairEnd_add_left,
        tensorPairEnd_smul_left, smul_add, smul_smul, ← mul_assoc (quasiRCoeff q (r + 1)),
        Nat.cast_add, Nat.cast_one, quasiRCoeff_succ hq r]
    have hrem : quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (kInv q * f q ^ (r + 1))
          (e q ^ (r + 1 + 1)) - quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod
          (f q ^ (r + 1) * k q) (e q ^ (r + 1 + 1)) =
        -((quasiRCoeff q (r + 1) * q ^ (r + 1)) • tensorPairEnd q M N_mod
          (f q ^ (r + 1) * (q⁻¹ ^ (r + 1) • k q - q ^ (r + 1) • kInv q)) (e q ^ (r + 1 + 1))) := by
      have hneg (a b : UqSl2 q) :
          -tensorPairEnd q M N_mod a b = tensorPairEnd q M N_mod (-a) b :=
        ext_on_tensor q fun _ _ ↦ by simp
      rw [← tensorPairEnd_smul_left, ← tensorPairEnd_smul_left, ← tensorPairEnd_sub_left,
        ← tensorPairEnd_smul_left, hneg]; congr 2
      rw [kInv_mul_f_pow, smul_smul, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul,
        smul_smul, mul_assoc (quasiRCoeff q (r + 1)) (q ^ (r + 1)) (q⁻¹ ^ (r + 1)),
        ← mul_pow q q⁻¹, mul_inv_cancel₀ hq.ne_zero, one_pow, mul_one, neg_sub,
        show quasiRCoeff q (r + 1) * (q ^ 2) ^ (r + 1) =
          quasiRCoeff q (r + 1) * q ^ (r + 1) * q ^ (r + 1) by ring]
    linear_combination (norm := abel) hcomm + hrem
  · have hz : tensorPairEnd q M N_mod (f q ^ P * (q⁻¹ ^ P • k q - q ^ P • kInv q))
        (e q ^ (P + 1)) = 0 := by
      simpa using tensorPairEnd_e_pow_mul_eq_zero (m := m) (n := n) (ε := ε) (δ := δ)
        (by omega : n < P + 1) (f q ^ P * (q⁻¹ ^ P • k q - q ^ P • kInv q)) 1
    rw [hz, smul_zero]

/-- Lowering-generator commutation identity for the truncated quasi-$R$-matrix:
$(F \otimes K + 1 \otimes F) \circ \Theta_{m, n}^{\varepsilon, \delta} =
\Theta_{m, n}^{\varepsilon, \delta} \circ (F \otimes K^{-1} + 1 \otimes F)$. -/
theorem f_comm_quasiRMatrix (hq : IsGenericQuantumParameter q) (m n : ℕ) (ε δ : ℤˣ) :
    (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q) (k q) +
      tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) 1 (f q)).comp
        (quasiRMatrix q m n ε δ) =
    (quasiRMatrix q m n ε δ).comp
      (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (f q) (kInv q) +
        tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) 1 (f q)) := by
  set M := LadderModule q m ε; set N_mod := LadderModule q n δ; set P := max m n + 1
  change (_ + _) * quasiRMatrix q m n ε δ = quasiRMatrix q m n ε δ * (_ + _)
  rw [quasiRMatrix_eq_sum_range_of_le m n ε δ (N := P) (by omega)]
  simp_rw [← tensorPairEnd_pow q (f q) (e q)]
  refine sum_pow_comm_telescope (T := fun r ↦ -((quasiRCoeff q r * q ^ r) •
    tensorPairEnd q M N_mod (f q ^ (r + 1)) (e q ^ r * (q ^ r • k q - q⁻¹ ^ r • kInv q)))) P
    (quasiRCoeff_zero q) ?_ (fun r ↦ ?_) ?_
  · simp only [zero_add, pow_zero, pow_one, quasiRCoeff_zero, one_mul, one_smul, neg_neg,
      tensorPairEnd_sub_right]; dsimp only [M, N_mod]; abel
  · simp only [tensorPairEnd_pow, tensorPairEnd_mul, mul_one, one_mul, ← pow_succ, ← pow_succ',
      smul_sub, smul_add, sub_neg_eq_add]
    have hcomm : quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (f q ^ (r + 1))
          (f q * e q ^ (r + 1)) =
        quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (f q ^ (r + 1)) (e q ^ (r + 1) * f q) -
          (quasiRCoeff q r * q ^ r) • tensorPairEnd q M N_mod (f q ^ (r + 1))
            (e q ^ r * (q ^ r • k q - q⁻¹ ^ r • kInv q)) := by
      rw [f_mul_e_pow (r + 1), Nat.add_sub_cancel, tensorPairEnd_sub_right,
        tensorPairEnd_smul_right, smul_sub, smul_smul, ← mul_assoc (quasiRCoeff q (r + 1)),
        Nat.cast_add, Nat.cast_one, quasiRCoeff_succ hq r]
    have hrem : quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod (f q ^ (r + 1 + 1))
          (k q * e q ^ (r + 1)) - quasiRCoeff q (r + 1) • tensorPairEnd q M N_mod
          (f q ^ (r + 1 + 1)) (e q ^ (r + 1) * kInv q) =
        (quasiRCoeff q (r + 1) * q ^ (r + 1)) • tensorPairEnd q M N_mod (f q ^ (r + 1 + 1))
          (e q ^ (r + 1) * (q ^ (r + 1) • k q - q⁻¹ ^ (r + 1) • kInv q)) := by
      rw [← tensorPairEnd_smul_right, ← tensorPairEnd_smul_right, ← tensorPairEnd_sub_right,
        ← tensorPairEnd_smul_right]; congr 1
      rw [k_mul_e_pow, smul_smul, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul,
        smul_smul, mul_assoc (quasiRCoeff q (r + 1)) (q ^ (r + 1)) (q⁻¹ ^ (r + 1)),
        ← mul_pow q q⁻¹, mul_inv_cancel₀ hq.ne_zero, one_pow, mul_one,
        show quasiRCoeff q (r + 1) * (q ^ 2) ^ (r + 1) =
          quasiRCoeff q (r + 1) * q ^ (r + 1) * q ^ (r + 1) by ring]
    linear_combination (norm := abel) hcomm + hrem
  · have hz : tensorPairEnd q M N_mod (f q ^ (P + 1))
        (e q ^ P * (q ^ P • k q - q⁻¹ ^ P • kInv q)) = 0 := by
      simpa using tensorPairEnd_f_pow_mul_eq_zero (m := m) (n := n) (ε := ε) (δ := δ)
        (by omega : m < P + 1) 1 (e q ^ P * (q ^ P • k q - q⁻¹ ^ P • kInv q))
    rw [hz, smul_zero, neg_zero]

/-- Cartan commutation identity $(K \otimes K) \circ \Theta_{m, n}^{\varepsilon, \delta} =
\Theta_{m, n}^{\varepsilon, \delta} \circ (K \otimes K)$. -/
theorem k_comm_quasiRMatrix (m n : ℕ) (ε δ : ℤˣ) :
    (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (k q) (k q)).comp
        (quasiRMatrix q m n ε δ) =
    (quasiRMatrix q m n ε δ).comp
      (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (k q) (k q)) := by
  change _ * quasiRMatrix q m n ε δ = quasiRMatrix q m n ε δ * _
  rw [quasiRMatrix_def, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, tensorPairEnd_mul, tensorPairEnd_mul, k_mul_f_pow, k_mul_e_pow,
    tensorPairEnd_smul_left, tensorPairEnd_smul_right, smul_smul, smul_smul, mul_assoc, ← mul_pow,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (Fact.out : q ≠ 0)), one_pow, mul_one]

/-- Inverse Cartan commutation identity $(K^{-1} \otimes K^{-1}) \circ
\Theta_{m, n}^{\varepsilon, \delta} = \Theta_{m, n}^{\varepsilon, \delta} \circ
(K^{-1} \otimes K^{-1})$. -/
theorem kInv_comm_quasiRMatrix (m n : ℕ) (ε δ : ℤˣ) :
    (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (kInv q) (kInv q)).comp
        (quasiRMatrix q m n ε δ) =
    (quasiRMatrix q m n ε δ).comp
      (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) (kInv q) (kInv q)) := by
  change _ * quasiRMatrix q m n ε δ = quasiRMatrix q m n ε δ * _
  rw [quasiRMatrix_def, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, tensorPairEnd_mul, tensorPairEnd_mul, kInv_mul_f_pow,
    kInv_mul_e_pow, tensorPairEnd_smul_left, tensorPairEnd_smul_right, smul_smul, smul_smul,
    mul_assoc, ← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Fact.out : q ≠ 0)), one_pow,
    mul_one]

private lemma tensorLusztigBraidMap_comp_tensorPairEnd (m n : ℕ) (ε δ : ℤˣ) (a b : UqSl2 q) :
    (tensorLusztigBraidMap q m n ε δ).comp
        (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ) a b) =
      (tensorPairEnd q (LadderModule q m ε) (LadderModule q n δ)
        (lusztigBraid q a) (lusztigBraid q b)).comp (tensorLusztigBraidMap q m n ε δ) :=
  ext_on_tensor q fun v w ↦ by simp [lusztigBraidMap_smul]

/-- Coproduct braid compatibility on $L_m^\varepsilon \otimes^{U_q}_{\mathbb{C}} L_n^\delta$:
at a generic quantum parameter $q$, $(T_{m, \varepsilon} \otimes T_{n, \delta}) \circ
\Theta_{m, n}^{\varepsilon, \delta}$ intertwines the coproduct action of $U_q(\mathfrak{sl}_2)$
with $T_q$. -/
theorem tensorLusztigBraidMap_comp_quasiRMatrix_smul (hq : IsGenericQuantumParameter q)
    (m n : ℕ) (ε δ : ℤˣ) (x : UqSl2 q)
    (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)) :
    ((tensorLusztigBraidMap q m n ε δ).comp (quasiRMatrix q m n ε δ)) (x • z) =
      lusztigBraid q x • ((tensorLusztigBraidMap q m n ε δ).comp (quasiRMatrix q m n ε δ)) z := by
  set Ψ := (tensorLusztigBraidMap q m n ε δ).comp (quasiRMatrix q m n ε δ)
  set M := LadderModule q m ε; set N_mod := LadderModule q n δ
  induction x using UqSl2.induction generalizing z with
  | algebraMap c => rw [AlgEquiv.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | generator g =>
    have hconj (a₁ b₁ a₂ b₂ : UqSl2 q) :
        (tensorLusztigBraidMap q m n ε δ).comp
            (tensorPairEnd q M N_mod a₁ b₁ + tensorPairEnd q M N_mod a₂ b₂) =
          (tensorPairEnd q M N_mod (lusztigBraid q a₁) (lusztigBraid q b₁) +
            tensorPairEnd q M N_mod (lusztigBraid q a₂) (lusztigBraid q b₂)).comp
              (tensorLusztigBraidMap q m n ε δ) := by
      rw [LinearMap.comp_add, LinearMap.add_comp, tensorLusztigBraidMap_comp_tensorPairEnd,
        tensorLusztigBraidMap_comp_tensorPairEnd]
    have hsmul (x a₁ b₁ a₂ b₂ : UqSl2 q)
        (hx : ∀ (v : M) (u : N_mod), x • tmul ℂ (UqSl2 q) v u =
          tmul ℂ (UqSl2 q) (a₁ • v) (b₁ • u) + tmul ℂ (UqSl2 q) (a₂ • v) (b₂ • u))
        (w : Tensor ℂ (UqSl2 q) M N_mod) :
        x • w = (tensorPairEnd q M N_mod a₁ b₁ + tensorPairEnd q M N_mod a₂ b₂) w :=
      LinearMap.congr_fun (ext_on_tensor (f := Algebra.lsmul ℂ ℂ _ x) q fun v u ↦ by
        simpa using hx v u) w
    cases g with
    | e =>
      change Ψ (e q • z) = lusztigBraid q (e q) • Ψ z
      rw [e_smul_eq_tensorPairEnd, ← LinearMap.comp_apply, LinearMap.comp_assoc,
        ← e_comm_quasiRMatrix hq m n ε δ, ← LinearMap.comp_assoc, hconj, lusztigBraid_e,
        lusztigBraid_kInv, map_one, LinearMap.comp_assoc, LinearMap.comp_apply,
        hsmul (-(f q * k q)) (-(f q * k q)) 1 (k q) (-(f q * k q)) fun v u ↦ by
          simp only [neg_smul, mul_smul, one_smul, k_smul_tmul, f_smul_tmul,
            ← mul_smul (kInv q) (k q) u, kInv_mul_k, neg_tmul, tmul_neg]; abel]
    | f =>
      change Ψ (f q • z) = lusztigBraid q (f q) • Ψ z
      rw [f_smul_eq_tensorPairEnd, ← LinearMap.comp_apply, LinearMap.comp_assoc,
        ← f_comm_quasiRMatrix hq m n ε δ, ← LinearMap.comp_assoc, hconj, lusztigBraid_f,
        lusztigBraid_k, map_one, LinearMap.comp_assoc, LinearMap.comp_apply,
        hsmul (-(kInv q * e q)) (-(kInv q * e q)) (kInv q) 1 (-(kInv q * e q)) fun v u ↦ by
          simp only [neg_smul, mul_smul, one_smul, e_smul_tmul, smul_add, kInv_smul_tmul,
            ← mul_smul (kInv q) (k q) v, kInv_mul_k, neg_tmul, tmul_neg]; abel]
    | k =>
      change Ψ (k q • z) = lusztigBraid q (k q) • Ψ z
      rw [lusztigBraid_k, k_smul_eq_tensorPairEnd, kInv_smul_eq_tensorPairEnd,
        ← LinearMap.comp_apply, LinearMap.comp_assoc, ← k_comm_quasiRMatrix,
        ← LinearMap.comp_assoc, tensorLusztigBraidMap_comp_tensorPairEnd, lusztigBraid_k,
        LinearMap.comp_assoc, LinearMap.comp_apply]
    | kInv =>
      change Ψ (kInv q • z) = lusztigBraid q (kInv q) • Ψ z
      rw [lusztigBraid_kInv, kInv_smul_eq_tensorPairEnd, k_smul_eq_tensorPairEnd,
        ← LinearMap.comp_apply, LinearMap.comp_assoc, ← kInv_comm_quasiRMatrix,
        ← LinearMap.comp_assoc, tensorLusztigBraidMap_comp_tensorPairEnd, lusztigBraid_kInv,
        LinearMap.comp_assoc, LinearMap.comp_apply]
end QuasiRMatrixProps
end PaperLib.UqSl2
