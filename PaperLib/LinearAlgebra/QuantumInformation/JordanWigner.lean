module

public import PaperLib.LinearAlgebra.QuantumInformation.MajoranaMonomials
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Data.Finset.NoncommProd

/-!
# Jordan-Wigner Transformation, Majorana Fermions, and Fermion Parity

This module formalizes the Jordan-Wigner transformation on an $L$-qubit computational-basis
register `Fin L → Bool` over `ℂ`, building directly on the sitewise Pauli operators
`pauliSiteX`, `pauliSiteY`, `pauliSiteZ` in `MultiQubitPauli`. It establishes explicit matrix
evaluations and the complete single-site and multi-site Pauli algebra, defines the Jordan-Wigner
parity strings `jordanWignerString`, constructs the $2L$ Majorana fermion operators
`majoranaGamma` satisfying the Clifford anticommutation relations
$\{\gamma_m, \gamma_{m'}\} = 2 \delta_{m,m'} I$ and proves their equality with
`FermionicCAR.majoranaOp`, links the canonical total fermion parity operator `fermionParityOp`
(from `MajoranaMonomials`) to the sitewise Pauli-$Z$ product $\prod_{l=0}^{L-1} Z_l$, proves that
every Majorana operator anticommutes and every Majorana bilinear commutes with `fermionParityOp`,
and supplies concrete $L = 1$ and $L = 2$ non-vacuity and sharpness witnesses. All results are
proved under standard Lean axioms.

## Main declarations

- `QuantumInformation.pauliSiteZ_eq_diagonal`, `QuantumInformation.pauliSiteX_eq_of`,
  `QuantumInformation.pauliSiteY_eq_of`, `QuantumInformation.pauliSiteZ_apply`,
  `QuantumInformation.pauliSiteX_apply`, `QuantumInformation.pauliSiteY_apply`,
  `QuantumInformation.pauliSiteZ_isHermitian`, `QuantumInformation.pauliSiteX_isHermitian`,
  `QuantumInformation.pauliSiteY_isHermitian`, `QuantumInformation.pauliSiteZ_mul_self`,
  `QuantumInformation.pauliSiteX_mul_self`, `QuantumInformation.pauliSiteY_mul_self`,
  `QuantumInformation.pauliSiteZ_mul_pauliSiteX`,
  `QuantumInformation.pauliSiteX_mul_pauliSiteY`,
  `QuantumInformation.pauliSiteY_mul_pauliSiteZ`,
  `QuantumInformation.pauliSiteX_anticomm_pauliSiteZ`,
  `QuantumInformation.pauliSiteX_anticomm_pauliSiteY`,
  `QuantumInformation.pauliSiteY_anticomm_pauliSiteZ`,
  `QuantumInformation.pauliSiteX_comm_of_ne`, `QuantumInformation.pauliSiteZ_comm`,
  `QuantumInformation.pairwise_commute_pauliSiteZ`, `QuantumInformation.pauliSiteY_comm_of_ne`,
  `QuantumInformation.pauliSiteX_comm_pauliSiteZ_of_ne`,
  `QuantumInformation.pauliSiteY_comm_pauliSiteZ_of_ne`,
  `QuantumInformation.pauliSiteX_comm_pauliSiteY_of_ne`: explicit matrix formulas, Hermiticity,
  involution laws, same-site cyclic products and anticommutation, and off-site commutation for the
  sitewise Pauli operators.
- `QuantumInformation.jordanWignerString`, `QuantumInformation.jordanWignerString_def`,
  `QuantumInformation.jordanWignerString_apply`,
  `QuantumInformation.jordanWignerString_eq_prod_pauliSiteZ`,
  `QuantumInformation.jordanWignerString_isHermitian`,
  `QuantumInformation.jordanWignerString_mul_self`,
  `QuantumInformation.jordanWignerString_comm`,
  `QuantumInformation.jordanWignerString_comm_pauliSiteZ`,
  `QuantumInformation.jordanWignerString_comm_pauliSiteX_of_le`,
  `QuantumInformation.jordanWignerString_comm_pauliSiteY_of_le`,
  `QuantumInformation.jordanWignerString_anticomm_pauliSiteX_of_lt`,
  `QuantumInformation.jordanWignerString_anticomm_pauliSiteY_of_lt`: the Jordan-Wigner parity
  string $Z_0 \cdots Z_{l-1}$ and its commutation/anticommutation laws with sitewise Paulis.
- `QuantumInformation.majoranaGamma`, `QuantumInformation.majoranaGamma_def`,
  `QuantumInformation.majoranaGamma_even`, `QuantumInformation.majoranaGamma_odd`,
  `QuantumInformation.majoranaGamma_eq_mul_pauliSite`,
  `QuantumInformation.majoranaGamma_isHermitian`, `QuantumInformation.majoranaGamma_mul_self`,
  `QuantumInformation.majoranaGamma_anticomm`, `QuantumInformation.majoranaGamma_eq_majoranaOp`:
  the $2L$ Majorana fermion operators $\gamma_{2l} = (\prod_{k<l} Z_k) X_l$ and
  $\gamma_{2l+1} = (\prod_{k<l} Z_k) Y_l$, the Clifford algebra relations
  $\gamma_m^\dagger = \gamma_m$ and $\{\gamma_m, \gamma_{m'}\} = 2 \delta_{m,m'} I$, and
  identification with `QuantumInformation.majoranaOp`.
- `QuantumInformation.fermionParityOp_eq_diagonal_prod`,
  `QuantumInformation.fermionParityOp_eq_prod_pauliSiteZ`,
  `QuantumInformation.fermionParityOp_anticomm_majoranaGamma`,
  `QuantumInformation.fermionParityOp_comm_majorana_pair`: factorization of the canonical total
  fermion parity operator $P_F = \prod_{l=0}^{L-1} Z_l$, its odd grading on single Majorana
  operators, and its even commutation with Majorana pairs.
- `QuantumInformation.majoranaGamma_one_zero_mul_one`,
  `QuantumInformation.majoranaGamma_two_zero_anticomm_three`,
  `QuantumInformation.majoranaGamma_two_zero_mul_three_ne_comm`,
  `QuantumInformation.exists_majoranaGamma_ne_comm`,
  `QuantumInformation.fermionParityOp_one_eq_pauliSiteZ`,
  `QuantumInformation.fermionParityOp_one_ne_one`: concrete $L = 1$ and $L = 2$ non-vacuity and
  sharpness witnesses.

## Scope notes

None.
-/

public section

open scoped Matrix

namespace QuantumInformation

section SitewisePauliAlgebra

private lemma pauliNMat_eq_pauliPhase_smul {L : ℕ} (k : ZMod 4) (x z : Fin L → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext σ τ
  simp [pauliNMat_def]

private lemma pauliNMat_singleSite_apply {L : ℕ} (l : Fin L) (x z : Fin L → Bool)
    (hother : ∀ j ≠ l, x j = false ∧ z j = false) (σ τ : Fin L → Bool) :
    pauliNMat 0 x z σ τ =
      if ∀ j ≠ l, σ j = τ j then
        pauliBitMat (x l) (z l) (finTwoEquiv.symm (σ l)) (finTwoEquiv.symm (τ l))
      else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hσ : ∀ j ≠ l, σ j = τ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hrest :
        (∏ j ∈ Finset.univ.erase l,
          pauliBitMat (x j) (z j) (finTwoEquiv.symm (σ j)) (finTwoEquiv.symm (τ j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hjl
      rw [hxj, hzj, hσ j hjl, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [hrest, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσ)]
    push Not at hσ
    obtain ⟨j, hjl, hne⟩ := hσ
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hjl
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hne)]

private lemma pauliBitMat_false_true_eval (a b : Bool) :
    pauliBitMat false true (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = b then (if a then (-1 : ℂ) else 1) else 0 := by
  cases a <;> cases b <;> simp [finTwoEquiv]

private lemma pauliBitMat_true_false_eval (a b : Bool) :
    pauliBitMat true false (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = !b then 1 else 0 := by
  cases a <;> cases b <;> simp [finTwoEquiv]

private lemma pauliBitMat_true_true_eval (a b : Bool) :
    pauliBitMat true true (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = !b then (if a then Complex.I else -Complex.I) else 0 := by
  cases a <;> cases b <;> simp [finTwoEquiv]

private lemma eq_iff_eq_on_and_ne {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    σ = τ ↔ (∀ j ≠ l, σ j = τ j) ∧ σ l = τ l := by
  constructor
  · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  · rintro ⟨hother, hl⟩
    funext j
    by_cases hjl : j = l
    · exact hjl ▸ hl
    · exact hother j hjl

private lemma eq_update_not_iff {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    σ = Function.update τ l (!τ l) ↔ (∀ j ≠ l, σ j = τ j) ∧ σ l = !τ l := by
  constructor
  · intro h
    refine ⟨fun j hjl ↦ ?_, ?_⟩
    · rw [h, Function.update_of_ne hjl]
    · rw [h, Function.update_self]
  · rintro ⟨hother, hl⟩
    funext j
    by_cases hjl : j = l
    · subst hjl; simpa [Function.update_self] using hl
    · simpa [Function.update_of_ne hjl] using hother j hjl

/-- Explicit diagonal matrix formula for the sitewise Pauli-$Z$ operator at site `l`. -/
theorem pauliSiteZ_eq_diagonal {L : ℕ} (l : Fin L) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Matrix.diagonal fun σ ↦ if σ l then (-1 : ℂ) else 1 := by
  ext σ τ
  rw [pauliSiteZ_def, coe_pauliNUnitary,
    pauliNMat_singleSite_apply l _ _ (fun j hj ↦ by simp [hj]),
    Function.update_self, pauliBitMat_false_true_eval, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst hst
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
    by_cases hother : ∀ j ≠ l, σ j = τ j
    · have hl : σ l ≠ τ l := fun h ↦ hst ((eq_iff_eq_on_and_ne l σ τ).mpr ⟨hother, h⟩)
      simp [hl]
    · simp [hother]

/-- Explicit matrix formula for the sitewise Pauli-$X$ operator at site `l`. -/
theorem pauliSiteX_eq_of {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Matrix.of fun σ τ ↦ if σ = Function.update τ l (!τ l) then 1 else 0 := by
  ext σ τ
  rw [pauliSiteX_def, coe_pauliNUnitary,
    pauliNMat_singleSite_apply l _ _ (fun j hj ↦ by simp [hj]),
    Function.update_self, pauliBitMat_true_false_eval, Matrix.of_apply]
  by_cases hst : σ = Function.update τ l (!τ l)
  · subst hst
    have hother : ∀ j ≠ l, Function.update τ l (!τ l) j = τ j :=
      fun j hjl ↦ Function.update_of_ne hjl _ τ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hother h), Function.update_self]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
    by_cases hother : ∀ j ≠ l, σ j = τ j
    · have hl : σ l ≠ !τ l := fun h ↦ hst ((eq_update_not_iff l σ τ).mpr ⟨hother, h⟩)
      simp [hl]
    · simp [hother]

/-- Explicit matrix formula for the sitewise Pauli-$Y$ operator at site `l`. -/
theorem pauliSiteY_eq_of {L : ℕ} (l : Fin L) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Matrix.of fun σ τ ↦
        if σ = Function.update τ l (!τ l) then
          (if σ l then Complex.I else -Complex.I)
        else 0 := by
  ext σ τ
  rw [pauliSiteY_def, coe_pauliNUnitary,
    pauliNMat_singleSite_apply l _ _ (fun j hj ↦ by simp [hj]),
    Function.update_self, pauliBitMat_true_true_eval, Matrix.of_apply]
  by_cases hst : σ = Function.update τ l (!τ l)
  · subst hst
    have hother : ∀ j ≠ l, Function.update τ l (!τ l) j = τ j :=
      fun j hjl ↦ Function.update_of_ne hjl _ τ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hother h), Function.update_self]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
    by_cases hother : ∀ j ≠ l, σ j = τ j
    · have hl : σ l ≠ !τ l := fun h ↦ hst ((eq_update_not_iff l σ τ).mpr ⟨hother, h⟩)
      simp [hl]
    · simp [hother]

/-- Entry evaluation of the sitewise Pauli-$Z$ matrix. -/
@[simp, grind =]
theorem pauliSiteZ_apply {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) σ τ =
      if σ = τ then (if σ l then (-1 : ℂ) else 1) else 0 := by
  rw [pauliSiteZ_eq_diagonal, Matrix.diagonal_apply]

/-- Entry evaluation of the sitewise Pauli-$X$ matrix. -/
@[simp, grind =]
theorem pauliSiteX_apply {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) σ τ =
      if σ = Function.update τ l (!τ l) then 1 else 0 := by
  rw [pauliSiteX_eq_of, Matrix.of_apply]

/-- Entry evaluation of the sitewise Pauli-$Y$ matrix. -/
@[simp, grind =]
theorem pauliSiteY_apply {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) σ τ =
      if σ = Function.update τ l (!τ l) then
        (if σ l then Complex.I else -Complex.I)
      else 0 := by
  rw [pauliSiteY_eq_of, Matrix.of_apply]

/-- Every sitewise Pauli-$Z$ matrix is Hermitian. -/
theorem pauliSiteZ_isHermitian {L : ℕ} (l : Fin L) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_conjTranspose, neg_zero]

/-- Every sitewise Pauli-$X$ matrix is Hermitian. -/
theorem pauliSiteX_isHermitian {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, pauliSiteX_def, coe_pauliNUnitary, pauliNMat_conjTranspose, neg_zero]

/-- Every sitewise Pauli-$Y$ matrix is Hermitian. -/
theorem pauliSiteY_isHermitian {L : ℕ} (l : Fin L) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, pauliSiteY_def, coe_pauliNUnitary, pauliNMat_conjTranspose, neg_zero]

/-- Every sitewise Pauli-$Z$ matrix squares to the identity. -/
@[simp]
theorem pauliSiteZ_mul_self {L : ℕ} (l : Fin L) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 1 := by
  simp [pauliSiteZ_def, pauliNMat_mul]

/-- Every sitewise Pauli-$X$ matrix squares to the identity. -/
@[simp]
theorem pauliSiteX_mul_self {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 1 := by
  simp [pauliSiteX_def, pauliNMat_mul]

/-- Every sitewise Pauli-$Y$ matrix squares to the identity. -/
@[simp]
theorem pauliSiteY_mul_self {L : ℕ} (l : Fin L) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 1 := by
  simp [pauliSiteY_def, pauliNMat_mul]

/-- Same-site cyclic Pauli product: $Z_l X_l = i Y_l$. -/
theorem pauliSiteZ_mul_pauliSiteX {L : ℕ} (l : Fin L) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Complex.I • (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteZ_def, pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary,
    coe_pauliNUnitary, pauliNMat_mul]
  have hsum : (∑ i : Fin L, pauliMulPhase false (Function.update (fun _ ↦ false) l true i)
      (Function.update (fun _ ↦ false) l true i) false) = 1 := by
    rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (by simp)]
    simp
  rw [zero_add, zero_add, hsum, pauliNMat_eq_pauliPhase_smul, pauliPhase_one]
  congr 2 <;> funext j <;> by_cases hjl : j = l <;> simp [hjl]

/-- Same-site cyclic Pauli product: $X_l Y_l = i Z_l$. -/
theorem pauliSiteX_mul_pauliSiteY {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Complex.I • (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteX_def, pauliSiteY_def, pauliSiteZ_def, coe_pauliNUnitary, coe_pauliNUnitary,
    coe_pauliNUnitary, pauliNMat_mul]
  have hsum : (∑ i : Fin L, pauliMulPhase (Function.update (fun _ ↦ false) l true i) false
      (Function.update (fun _ ↦ false) l true i) (Function.update (fun _ ↦ false) l true i)) =
      1 := by
    rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (by simp)]
    simp
  rw [zero_add, zero_add, hsum, pauliNMat_eq_pauliPhase_smul, pauliPhase_one]
  congr 2 <;> funext j <;> by_cases hjl : j = l <;> simp [hjl]

/-- Same-site cyclic Pauli product: $Y_l Z_l = i X_l$. -/
theorem pauliSiteY_mul_pauliSiteZ {L : ℕ} (l : Fin L) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      Complex.I • (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteY_def, pauliSiteZ_def, pauliSiteX_def, coe_pauliNUnitary, coe_pauliNUnitary,
    coe_pauliNUnitary, pauliNMat_mul]
  have hsum : (∑ i : Fin L, pauliMulPhase (Function.update (fun _ ↦ false) l true i)
      (Function.update (fun _ ↦ false) l true i) false
      (Function.update (fun _ ↦ false) l true i)) = 1 := by
    rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (by simp)]
    simp
  rw [zero_add, zero_add, hsum, pauliNMat_eq_pauliPhase_smul, pauliPhase_one]
  congr 2 <;> funext j <;> by_cases hjl : j = l <;> simp [hjl]

/-- On the same site `l`, $X_l$ and $Z_l$ anticommute: $X_l Z_l + Z_l X_l = 0$. -/
theorem pauliSiteX_anticomm_pauliSiteZ {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) +
      (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 0 := by
  rw [pauliSiteZ_mul_pauliSiteX]
  have hXZ : (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
      (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      -(Complex.I • (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
    calc (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
          (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        = (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ *
            (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by
          rw [(pauliSiteX_isHermitian l).eq, (pauliSiteZ_isHermitian l).eq]
      _ = ((pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
            (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ :=
          (Matrix.conjTranspose_mul _ _).symm
      _ = (Complex.I • (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ := by
          rw [pauliSiteZ_mul_pauliSiteX]
      _ = (-Complex.I) • (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by simp
      _ = -(Complex.I • (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
          rw [(pauliSiteY_isHermitian l).eq, neg_smul]
  rw [hXZ, neg_add_cancel]

/-- On the same site `l`, $X_l$ and $Y_l$ anticommute: $X_l Y_l + Y_l X_l = 0$. -/
theorem pauliSiteX_anticomm_pauliSiteY {L : ℕ} (l : Fin L) :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) +
      (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 0 := by
  rw [pauliSiteX_mul_pauliSiteY]
  have hYX : (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
      (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      -(Complex.I • (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
    calc (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
          (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        = (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ *
            (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by
          rw [(pauliSiteY_isHermitian l).eq, (pauliSiteX_isHermitian l).eq]
      _ = ((pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
            (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ :=
          (Matrix.conjTranspose_mul _ _).symm
      _ = (Complex.I • (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ := by
          rw [pauliSiteX_mul_pauliSiteY]
      _ = (-Complex.I) • (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by simp
      _ = -(Complex.I • (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
          rw [(pauliSiteZ_isHermitian l).eq, neg_smul]
  rw [hYX, add_neg_cancel]

/-- On the same site `l`, $Y_l$ and $Z_l$ anticommute: $Y_l Z_l + Z_l Y_l = 0$. -/
theorem pauliSiteY_anticomm_pauliSiteZ {L : ℕ} (l : Fin L) :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) +
      (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 0 := by
  rw [pauliSiteY_mul_pauliSiteZ]
  have hZY : (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
      (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      -(Complex.I • (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
    calc (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
          (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        = (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ *
            (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by
          rw [(pauliSiteZ_isHermitian l).eq, (pauliSiteY_isHermitian l).eq]
      _ = ((pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
            (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ :=
          (Matrix.conjTranspose_mul _ _).symm
      _ = (Complex.I • (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))ᴴ := by
          rw [pauliSiteY_mul_pauliSiteZ]
      _ = (-Complex.I) • (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)ᴴ := by simp
      _ = -(Complex.I • (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
          rw [(pauliSiteX_isHermitian l).eq, neg_smul]
  rw [hZY, add_neg_cancel]

private lemma pauliNMat_comm_of_disjoint {L : ℕ} (x₁ z₁ x₂ z₂ : Fin L → Bool)
    (hdisj : ∀ i : Fin L, (x₁ i = false ∧ z₁ i = false) ∨ (x₂ i = false ∧ z₂ i = false)) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁ := by
  rw [pauliNMat_mul, pauliNMat_mul]
  have hp1 : (∑ i : Fin L, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hdisj i with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> simp [hx, hz]
  have hp2 : (∑ i : Fin L, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hdisj i with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> simp [hx, hz]
  rw [hp1, hp2]
  congr 1 <;> funext i <;> exact Bool.xor_comm _ _

/-- Sitewise Pauli-$X$ operators on distinct sites commute. -/
theorem pauliSiteX_comm_of_ne {L : ℕ} {l l' : Fin L} (h : l ≠ l') :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteX_def, pauliSiteX_def, coe_pauliNUnitary, coe_pauliNUnitary]
  refine pauliNMat_comm_of_disjoint _ _ _ _ fun i ↦ ?_
  by_cases hil : i = l
  · exact Or.inr ⟨by simp [hil, h], rfl⟩
  · exact Or.inl ⟨by simp [hil], rfl⟩

/-- Any two sitewise Pauli-$Z$ operators commute. -/
theorem pauliSiteZ_comm {L : ℕ} (l l' : Fin L) :
    (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  simp only [pauliSiteZ_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ; exact mul_comm _ _

/-- Any subset of sitewise Pauli-$Z$ matrices is pairwise commuting. -/
theorem pairwise_commute_pauliSiteZ {L : ℕ} (s : Set (Fin L)) :
    s.Pairwise (Function.onFun Commute
      fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) :=
  fun k _ k' _ _ ↦ pauliSiteZ_comm k k'

/-- Sitewise Pauli-$Y$ operators on distinct sites commute. -/
theorem pauliSiteY_comm_of_ne {L : ℕ} {l l' : Fin L} (h : l ≠ l') :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteY_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary]
  refine pauliNMat_comm_of_disjoint _ _ _ _ fun i ↦ ?_
  by_cases hil : i = l
  · exact Or.inr ⟨by simp [hil, h], by simp [hil, h]⟩
  · exact Or.inl ⟨by simp [hil], by simp [hil]⟩

/-- Sitewise Pauli-$X$ and Pauli-$Z$ operators on distinct sites commute. -/
theorem pauliSiteX_comm_pauliSiteZ_of_ne {L : ℕ} {l l' : Fin L} (h : l ≠ l') :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteX_def, pauliSiteZ_def, coe_pauliNUnitary, coe_pauliNUnitary]
  refine pauliNMat_comm_of_disjoint _ _ _ _ fun i ↦ ?_
  by_cases hil : i = l
  · exact Or.inr ⟨rfl, by simp [hil, h]⟩
  · exact Or.inl ⟨by simp [hil], rfl⟩

/-- Sitewise Pauli-$Y$ and Pauli-$Z$ operators on distinct sites commute. -/
theorem pauliSiteY_comm_pauliSiteZ_of_ne {L : ℕ} {l l' : Fin L} (h : l ≠ l') :
    (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteY_def, pauliSiteZ_def, coe_pauliNUnitary, coe_pauliNUnitary]
  refine pauliNMat_comm_of_disjoint _ _ _ _ fun i ↦ ?_
  by_cases hil : i = l
  · exact Or.inr ⟨rfl, by simp [hil, h]⟩
  · exact Or.inl ⟨by simp [hil], by simp [hil]⟩

/-- Sitewise Pauli-$X$ and Pauli-$Y$ operators on distinct sites commute. -/
theorem pauliSiteX_comm_pauliSiteY_of_ne {L : ℕ} {l l' : Fin L} (h : l ≠ l') :
    (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) *
        (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary]
  refine pauliNMat_comm_of_disjoint _ _ _ _ fun i ↦ ?_
  by_cases hil : i = l
  · exact Or.inr ⟨by simp [hil, h], by simp [hil, h]⟩
  · exact Or.inl ⟨by simp [hil], rfl⟩

end SitewisePauliAlgebra

section JordanWignerStrings

private lemma noncommProd_pauliSiteZ_eq_diagonal {L : ℕ} (s : Finset (Fin L)) :
    s.noncommProd (fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
        (pairwise_commute_pauliSiteZ _) =
      Matrix.diagonal fun σ ↦ ∏ k ∈ s, if σ k then (-1 : ℂ) else 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp
  | insert a s has ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ (pairwise_commute_pauliSiteZ _) has]
    rw [ih, pauliSiteZ_eq_diagonal a, Matrix.diagonal_mul_diagonal]
    congr 1
    funext σ
    rw [Finset.prod_insert has]

private lemma ring_mul_add_anticomm_assoc {R : Type*} [Ring R] {P Z M : R}
    (hPM : P * M = M * P) (hZM : Z * M + M * Z = 0) :
    (P * Z) * M + M * (P * Z) = 0 := by
  calc (P * Z) * M + M * (P * Z)
      = P * (Z * M) + (M * P) * Z := by simp only [mul_assoc]
    _ = P * (Z * M) + (P * M) * Z := by rw [hPM]
    _ = P * (Z * M + M * Z) := by simp only [mul_add, mul_assoc]
    _ = 0 := by rw [hZM, mul_zero]

private lemma noncommProd_pauliSiteZ_anticomm_of_mem {L : ℕ} {s : Finset (Fin L)} {l : Fin L}
    (hl : l ∈ s) (M : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
    (hcomm : ∀ k ∈ s, k ≠ l → (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * M =
      M * (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
    (hanti : (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * M +
      M * (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 0) :
    s.noncommProd (fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
        (pairwise_commute_pauliSiteZ _) * M +
      M * s.noncommProd (fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
        (pairwise_commute_pauliSiteZ _) = 0 := by
  classical
  rw [← Finset.noncommProd_erase_mul s hl]
  refine ring_mul_add_anticomm_assoc ?_ hanti
  refine (Finset.noncommProd_commute (s.erase l)
    (fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) _ M fun k hk ↦ ?_).symm.eq
  obtain ⟨hkl, hks⟩ := Finset.mem_erase.mp hk
  exact (hcomm k hks hkl).symm

/-- The Jordan-Wigner parity string $\prod_{k < l} Z_k$ at site `l : Fin L` in
`Matrix (Fin L → Bool) (Fin L → Bool) ℂ`. -/
noncomputable def jordanWignerString {L : ℕ} (l : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.diagonal fun σ ↦ ∏ k : Fin L, if k < l ∧ σ k then (-1 : ℂ) else 1

/-- Definitional expansion of `jordanWignerString`. -/
theorem jordanWignerString_def {L : ℕ} (l : Fin L) :
    jordanWignerString l =
      Matrix.diagonal fun σ ↦ ∏ k : Fin L, if k < l ∧ σ k then (-1 : ℂ) else 1 := by
  rfl

/-- Entry evaluation of `jordanWignerString l`. -/
@[simp, grind =]
theorem jordanWignerString_apply {L : ℕ} (l : Fin L) (σ τ : Fin L → Bool) :
    jordanWignerString l σ τ =
      if σ = τ then ∏ k : Fin L, if k < l ∧ σ k then (-1 : ℂ) else 1 else 0 := by
  rw [jordanWignerString_def, Matrix.diagonal_apply]

/-- Product decomposition of `jordanWignerString l` as `∏ k < l, Z_k`. -/
theorem jordanWignerString_eq_prod_pauliSiteZ {L : ℕ} (l : Fin L) :
    jordanWignerString l =
      (Finset.univ.filter (· < l)).noncommProd
        (fun k ↦ (pauliSiteZ k : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
        (pairwise_commute_pauliSiteZ _) := by
  rw [noncommProd_pauliSiteZ_eq_diagonal, jordanWignerString_def]
  congr 1
  funext σ
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkl : k < l <;> by_cases hσ : σ k <;> simp [hkl, hσ]

/-- Every Jordan-Wigner parity string is Hermitian. -/
theorem jordanWignerString_isHermitian {L : ℕ} (l : Fin L) :
    (jordanWignerString l).IsHermitian := by
  rw [jordanWignerString_def, Matrix.isHermitian_diagonal_iff]
  intro σ
  rw [IsSelfAdjoint, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Every Jordan-Wigner parity string squares to the identity. -/
@[simp]
theorem jordanWignerString_mul_self {L : ℕ} (l : Fin L) :
    jordanWignerString l * jordanWignerString l = 1 := by
  rw [jordanWignerString_def, Matrix.diagonal_mul_diagonal]
  convert (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin L → Bool ↦ (1 : ℂ)) = 1) using 2
  funext σ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> norm_num

/-- Two Jordan-Wigner parity strings always commute. -/
theorem jordanWignerString_comm {L : ℕ} (l l' : Fin L) :
    jordanWignerString l * jordanWignerString l' =
      jordanWignerString l' * jordanWignerString l := by
  simp only [jordanWignerString_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ; exact mul_comm _ _

/-- Every Jordan-Wigner parity string commutes with every sitewise Pauli-$Z$ matrix. -/
theorem jordanWignerString_comm_pauliSiteZ {L : ℕ} (l l' : Fin L) :
    jordanWignerString l * (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteZ l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l := by
  simp only [jordanWignerString_def, pauliSiteZ_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ; exact mul_comm _ _

/-- A Jordan-Wigner string at site `l` commutes with `pauliSiteX l'` whenever `l ≤ l'`. -/
theorem jordanWignerString_comm_pauliSiteX_of_le {L : ℕ} {l l' : Fin L} (h : l ≤ l') :
    jordanWignerString l * (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l := by
  rw [jordanWignerString_eq_prod_pauliSiteZ]
  refine (Finset.noncommProd_commute (Finset.univ.filter (· < l)) _ _ _ fun k hk ↦ ?_).symm.eq
  have hkl : k < l := (Finset.mem_filter.mp hk).2
  exact pauliSiteX_comm_pauliSiteZ_of_ne (ne_of_lt (lt_of_lt_of_le hkl h)).symm

/-- A Jordan-Wigner string at site `l` commutes with `pauliSiteY l'` whenever `l ≤ l'`. -/
theorem jordanWignerString_comm_pauliSiteY_of_le {L : ℕ} {l l' : Fin L} (h : l ≤ l') :
    jordanWignerString l * (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l := by
  rw [jordanWignerString_eq_prod_pauliSiteZ]
  refine (Finset.noncommProd_commute (Finset.univ.filter (· < l)) _ _ _ fun k hk ↦ ?_).symm.eq
  have hkl : k < l := (Finset.mem_filter.mp hk).2
  exact pauliSiteY_comm_pauliSiteZ_of_ne (ne_of_lt (lt_of_lt_of_le hkl h)).symm

/-- A Jordan-Wigner string at site `l` anticommutes with `pauliSiteX l'` whenever `l' < l`. -/
theorem jordanWignerString_anticomm_pauliSiteX_of_lt {L : ℕ} {l l' : Fin L} (h : l' < l) :
    jordanWignerString l * (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) +
      (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l = 0 := by
  rw [jordanWignerString_eq_prod_pauliSiteZ]
  refine @noncommProd_pauliSiteZ_anticomm_of_mem L (Finset.univ.filter (· < l)) l'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) _
    (fun k _ hkl ↦ (pauliSiteX_comm_pauliSiteZ_of_ne hkl.symm).symm) ?_
  rw [add_comm]
  exact pauliSiteX_anticomm_pauliSiteZ l'

/-- A Jordan-Wigner string at site `l` anticommutes with `pauliSiteY l'` whenever `l' < l`. -/
theorem jordanWignerString_anticomm_pauliSiteY_of_lt {L : ℕ} {l l' : Fin L} (h : l' < l) :
    jordanWignerString l * (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) +
      (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l = 0 := by
  rw [jordanWignerString_eq_prod_pauliSiteZ]
  refine @noncommProd_pauliSiteZ_anticomm_of_mem L (Finset.univ.filter (· < l)) l'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) _
    (fun k _ hkl ↦ (pauliSiteY_comm_pauliSiteZ_of_ne hkl.symm).symm) ?_
  rw [add_comm]
  exact pauliSiteY_anticomm_pauliSiteZ l'

end JordanWignerStrings

section MajoranaClifford

private lemma ring_mul_self_of_comm {R : Type*} [Monoid R] {S P : R}
    (hS : S * S = 1) (hP : P * P = 1) (hcomm : P * S = S * P) :
    (S * P) * (S * P) = 1 := by
  calc (S * P) * (S * P)
      = S * (P * S) * P := by simp only [mul_assoc]
    _ = S * (S * P) * P := by rw [hcomm]
    _ = (S * S) * (P * P) := by simp only [mul_assoc]
    _ = 1 := by rw [hS, hP, mul_one]

private lemma ring_clifford_anticomm_step {R : Type*} [Ring R] {S S' P P' : R}
    (hSP' : P' * S = S * P') (hS'P' : S' * P' = P' * S') (hPP' : P' * P = P * P')
    (hS'P : S' * P + P * S' = 0) (hSS' : S' * S = S * S') :
    (S * P) * (S' * P') + (S' * P') * (S * P) = 0 := by
  have hS'P_neg : S' * P = -(P * S') := eq_neg_of_add_eq_zero_left hS'P
  calc (S * P) * (S' * P') + (S' * P') * (S * P)
      = S * (P * (S' * P')) + (P' * S') * (S * P) := by rw [hS'P']; simp only [mul_assoc]
    _ = S * (P * (P' * S')) + P' * (S' * S) * P := by rw [hS'P']; simp only [mul_assoc]
    _ = S * (P * (P' * S')) + P' * (S * S') * P := by rw [hSS']
    _ = S * (P * (P' * S')) + (P' * S) * (S' * P) := by simp only [mul_assoc]
    _ = S * (P * (P' * S')) + (S * P') * (S' * P) := by rw [hSP']
    _ = S * (P * P' * S' + P' * (S' * P)) := by simp only [mul_add, mul_assoc]
    _ = S * (P * P' * S' - (P' * P) * S') := by
        rw [hS'P_neg, mul_neg, sub_eq_add_neg, mul_assoc P' P S']
    _ = S * (P * P' * S' - P * P' * S') := by rw [hPP']
    _ = 0 := by rw [sub_self, mul_zero]

private lemma ring_same_site_anticomm_step {R : Type*} [Ring R] {S X Y : R}
    (hXS : X * S = S * X) (hYS : Y * S = S * Y) (hXY : X * Y + Y * X = 0) :
    (S * X) * (S * Y) + (S * Y) * (S * X) = 0 := by
  calc (S * X) * (S * Y) + (S * Y) * (S * X)
      = S * (X * S) * Y + S * (Y * S) * X := by simp only [mul_assoc]
    _ = (S * S) * (X * Y + Y * X) := by rw [hXS, hYS]; simp only [mul_add, mul_assoc]
    _ = 0 := by rw [hXY, mul_zero]

/-- The $2L$ Jordan-Wigner Majorana fermion operators on an $L$-qubit register:
$\gamma_{2l} = (\prod_{k<l} Z_k) X_l$ and $\gamma_{2l+1} = (\prod_{k<l} Z_k) Y_l$. -/
noncomputable def majoranaGamma (L : ℕ) (m : Fin (2 * L)) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
  if m.1 % 2 = 0 then
    jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
  else
    jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)

/-- Definitional formula for `majoranaGamma`. -/
theorem majoranaGamma_def (L : ℕ) (m : Fin (2 * L)) :
    majoranaGamma L m =
      let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
      if m.1 % 2 = 0 then
        jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
      else
        jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rfl

/-- Even-indexed Majorana operator at site `l`: $\gamma_{2l} = (\prod_{k<l} Z_k) X_l$. -/
theorem majoranaGamma_even {L : ℕ} (l : Fin L) :
    majoranaGamma L ⟨2 * l.1, by omega⟩ =
      jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [majoranaGamma_def]
  have hl : (⟨(2 * l.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin L) = l := by
    ext; dsimp; omega
  have hmod : (2 * l.1) % 2 = 0 := by omega
  dsimp only
  rw [hl, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]

/-- Odd-indexed Majorana operator at site `l`: $\gamma_{2l+1} = (\prod_{k<l} Z_k) Y_l$. -/
theorem majoranaGamma_odd {L : ℕ} (l : Fin L) :
    majoranaGamma L ⟨2 * l.1 + 1, by omega⟩ =
      jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  rw [majoranaGamma_def]
  have hl : (⟨(2 * l.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin L) = l := by
    ext; dsimp; omega
  have hmod : (2 * l.1 + 1) % 2 ≠ 0 := by omega
  dsimp only
  rw [hl, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]

/-- Factored representation of `majoranaGamma L m` as `jordanWignerString l * P` where `P` is the
site Pauli-$X$ or Pauli-$Y$ matrix at `l = m / 2`. -/
theorem majoranaGamma_eq_mul_pauliSite (L : ℕ) (m : Fin (2 * L)) :
    majoranaGamma L m =
      jordanWignerString ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ *
        (if m.1 % 2 = 0 then
          (pauliSiteX ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ :
            Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        else
          (pauliSiteY ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ :
            Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) := by
  rw [majoranaGamma_def]
  by_cases hm : m.1 % 2 = 0 <;> simp [hm]

/-- Every Majorana fermion operator is Hermitian: $\gamma_m^\dagger = \gamma_m$. -/
theorem majoranaGamma_isHermitian (L : ℕ) (m : Fin (2 * L)) :
    (majoranaGamma L m).IsHermitian := by
  let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
  let P : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    if m.1 % 2 = 0 then (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
    else (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
  have hP_herm : P.IsHermitian := by
    dsimp only [P]
    split_ifs
    · exact pauliSiteX_isHermitian l
    · exact pauliSiteY_isHermitian l
  have hcomm : jordanWignerString l * P = P * jordanWignerString l := by
    dsimp only [P]
    split_ifs
    · exact jordanWignerString_comm_pauliSiteX_of_le le_rfl
    · exact jordanWignerString_comm_pauliSiteY_of_le le_rfl
  rw [majoranaGamma_eq_mul_pauliSite]
  change (jordanWignerString l * P)ᴴ = jordanWignerString l * P
  rw [Matrix.conjTranspose_mul, hP_herm.eq, (jordanWignerString_isHermitian l).eq, ← hcomm]

/-- Every Majorana fermion operator squares to the identity: $\gamma_m^2 = I$. -/
@[simp]
theorem majoranaGamma_mul_self (L : ℕ) (m : Fin (2 * L)) :
    majoranaGamma L m * majoranaGamma L m = 1 := by
  rw [majoranaGamma_eq_mul_pauliSite]
  refine ring_mul_self_of_comm (jordanWignerString_mul_self _) ?_ ?_
  · split_ifs <;> simp
  · split_ifs
    · exact (jordanWignerString_comm_pauliSiteX_of_le le_rfl).symm
    · exact (jordanWignerString_comm_pauliSiteY_of_le le_rfl).symm

private lemma majoranaGamma_anticomm_of_lt_site {L : ℕ} {m m' : Fin (2 * L)}
    (hlt : (⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ : Fin L) <
      ⟨m'.1 / 2, Nat.div_lt_of_lt_mul m'.2⟩) :
    majoranaGamma L m * majoranaGamma L m' + majoranaGamma L m' * majoranaGamma L m = 0 := by
  let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
  let l' : Fin L := ⟨m'.1 / 2, Nat.div_lt_of_lt_mul m'.2⟩
  have hle : l ≤ l' := le_of_lt hlt
  have hne : l ≠ l' := ne_of_lt hlt
  rw [majoranaGamma_eq_mul_pauliSite L m, majoranaGamma_eq_mul_pauliSite L m']
  refine ring_clifford_anticomm_step ?_ ?_ ?_ ?_ (jordanWignerString_comm l' l)
  · split_ifs
    · exact (jordanWignerString_comm_pauliSiteX_of_le hle).symm
    · exact (jordanWignerString_comm_pauliSiteY_of_le hle).symm
  · split_ifs
    · exact jordanWignerString_comm_pauliSiteX_of_le le_rfl
    · exact jordanWignerString_comm_pauliSiteY_of_le le_rfl
  · split_ifs
    · exact (pauliSiteX_comm_of_ne hne).symm
    · exact pauliSiteX_comm_pauliSiteY_of_ne hne.symm
    · exact (pauliSiteX_comm_pauliSiteY_of_ne hne).symm
    · exact (pauliSiteY_comm_of_ne hne).symm
  · split_ifs
    · exact jordanWignerString_anticomm_pauliSiteX_of_lt hlt
    · exact jordanWignerString_anticomm_pauliSiteY_of_lt hlt

/-- Distinct Majorana fermion operators anticommute:
$\gamma_m \gamma_{m'} + \gamma_{m'} \gamma_m = 0$ for $m \ne m'$. -/
theorem majoranaGamma_anticomm {L : ℕ} {m m' : Fin (2 * L)} (h : m ≠ m') :
    majoranaGamma L m * majoranaGamma L m' + majoranaGamma L m' * majoranaGamma L m = 0 := by
  let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
  let l' : Fin L := ⟨m'.1 / 2, Nat.div_lt_of_lt_mul m'.2⟩
  rcases lt_trichotomy l l' with hlt | heq | hgt
  · exact majoranaGamma_anticomm_of_lt_site hlt
  · have hm_val : m.1 ≠ m'.1 := fun hval ↦ h (Fin.ext hval)
    have hdiv : m.1 / 2 = m'.1 / 2 := congrArg Fin.val heq
    have hmod_ne : m.1 % 2 ≠ m'.1 % 2 := by omega
    have hSX : (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l =
        jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :=
      (jordanWignerString_comm_pauliSiteX_of_le le_rfl).symm
    have hSY : (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) * jordanWignerString l =
        jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :=
      (jordanWignerString_comm_pauliSiteY_of_le le_rfl).symm
    rw [majoranaGamma_def, majoranaGamma_def]
    dsimp only
    have hl' : l' = l := heq.symm
    change (if m.1 % 2 = 0 then
          jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        else jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) *
        (if m'.1 % 2 = 0 then
          jordanWignerString l' * (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        else jordanWignerString l' * (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) +
      (if m'.1 % 2 = 0 then
          jordanWignerString l' * (pauliSiteX l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        else jordanWignerString l' * (pauliSiteY l' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) *
        (if m.1 % 2 = 0 then
          jordanWignerString l * (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
        else jordanWignerString l * (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)) = 0
    rw [hl']
    by_cases hm : m.1 % 2 = 0
    · have hm' : m'.1 % 2 ≠ 0 := by omega
      rw [ite_eq_left_iff.mpr (fun hf ↦ absurd hm hf),
        ite_eq_right_iff.mpr (fun hf ↦ absurd hf hm')]
      exact ring_same_site_anticomm_step hSX hSY (pauliSiteX_anticomm_pauliSiteY l)
    · have hm' : m'.1 % 2 = 0 := by omega
      rw [ite_eq_right_iff.mpr (fun hf ↦ absurd hf hm),
        ite_eq_left_iff.mpr (fun hf ↦ absurd hm' hf)]
      exact ring_same_site_anticomm_step hSY hSX
        (by rw [add_comm]; exact pauliSiteX_anticomm_pauliSiteY l)
  · rw [add_comm]
    exact majoranaGamma_anticomm_of_lt_site hgt

/-- Identification of `majoranaGamma L m` with the canonical Fock-space Jordan--Wigner
operator `majoranaOp L m` from `FermionicCAR`. -/
theorem majoranaGamma_eq_majoranaOp (L : ℕ) (m : Fin (2 * L)) :
    majoranaGamma L m = majoranaOp L m := by
  ext μ ν
  have hl : majoranaMode m = ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ := rfl
  rw [majoranaGamma_eq_mul_pauliSite, majoranaOp_apply, Matrix.mul_apply]
  dsimp only
  rw [hl, Finset.sum_eq_single μ
    (fun σ _ hσ ↦ by simp [jordanWignerString_apply, hσ.symm])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
  simp only [jordanWignerString_apply, ↓reduceIte]
  have hprod :
      (∏ k : Fin L,
        if k < ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ ∧ μ k = true then (-1 : ℂ) else 1) =
        jwSign μ ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ := by
    rw [jwSign_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod]
  have hjw_eq :
      jwSign (Function.update ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
        (!ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩)) ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ =
        jwSign ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ := by
    rw [jwSign_def, jwSign_def]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hkl, hk⟩
    · rw [Function.update_of_ne (ne_of_lt hkl)] at hk; exact ⟨hkl, hk⟩
    · rw [Function.update_of_ne (ne_of_lt hkl)]; exact ⟨hkl, hk⟩
  by_cases hmod : m.1 % 2 = 0
  · simp only [hmod, ↓reduceIte, pauliSiteX_apply]
    by_cases hμ :
        μ = Function.update ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
          (!ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩)
    · simp only [hμ, ↓reduceIte, mul_one]
      exact hjw_eq
    · simp [hμ]
  · simp only [hmod, ↓reduceIte, pauliSiteY_apply]
    by_cases hμ :
        μ = Function.update ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
          (!ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩)
    · simp only [hμ, ↓reduceIte]
      have hbit :
          Function.update ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
            (!ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩)
            ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ =
            !ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ := Function.update_self _ _ _
      rw [hjw_eq, hbit]
      cases ν ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩ <;> simp [mul_comm]
    · simp [hμ]

end MajoranaClifford

section FermionParity

/-- Product-over-sites diagonal formula for the fermion parity operator `fermionParityOp L`. -/
theorem fermionParityOp_eq_diagonal_prod (L : ℕ) :
    fermionParityOp L = Matrix.diagonal fun σ ↦ ∏ l : Fin L, if σ l then (-1 : ℂ) else 1 := by
  rw [fermionParityOp_def]
  congr 1
  funext σ
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Factorization of `fermionParityOp L` as the product of all sitewise Pauli-$Z$ matrices. -/
theorem fermionParityOp_eq_prod_pauliSiteZ (L : ℕ) :
    fermionParityOp L =
      (Finset.univ : Finset (Fin L)).noncommProd
        (fun l ↦ (pauliSiteZ l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ))
        (pairwise_commute_pauliSiteZ _) := by
  rw [noncommProd_pauliSiteZ_eq_diagonal, fermionParityOp_eq_diagonal_prod]

private lemma ring_left_anticomm_of_comm {R : Type*} [Ring R] {F S P : R}
    (hFS : F * S = S * F) (hFP : F * P + P * F = 0) :
    F * (S * P) + (S * P) * F = 0 := by
  calc F * (S * P) + (S * P) * F
      = (F * S) * P + S * (P * F) := by simp only [mul_assoc]
    _ = (S * F) * P + S * (P * F) := by rw [hFS]
    _ = S * (F * P + P * F) := by simp only [mul_add, mul_assoc]
    _ = 0 := by rw [hFP, mul_zero]

/-- Every Majorana fermion operator anticommutes with the total fermion parity operator. -/
theorem fermionParityOp_anticomm_majoranaGamma (L : ℕ) (m : Fin (2 * L)) :
    fermionParityOp L * majoranaGamma L m + majoranaGamma L m * fermionParityOp L = 0 := by
  let l : Fin L := ⟨m.1 / 2, Nat.div_lt_of_lt_mul m.2⟩
  let P : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    if m.1 % 2 = 0 then (pauliSiteX l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
    else (pauliSiteY l : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
  have hFP : fermionParityOp L * P + P * fermionParityOp L = 0 := by
    rw [fermionParityOp_eq_prod_pauliSiteZ]
    refine noncommProd_pauliSiteZ_anticomm_of_mem (Finset.mem_univ l) P (fun k _ hkl ↦ ?_) ?_
    · dsimp only [P]
      split_ifs
      · exact (pauliSiteX_comm_pauliSiteZ_of_ne hkl.symm).symm
      · exact (pauliSiteY_comm_pauliSiteZ_of_ne hkl.symm).symm
    · dsimp only [P]
      split_ifs
      · rw [add_comm]; exact pauliSiteX_anticomm_pauliSiteZ l
      · rw [add_comm]; exact pauliSiteY_anticomm_pauliSiteZ l
  have hFS : fermionParityOp L * jordanWignerString l =
      jordanWignerString l * fermionParityOp L := by
    simp only [fermionParityOp_eq_diagonal_prod, jordanWignerString_def,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext σ; exact mul_comm _ _
  rw [majoranaGamma_eq_mul_pauliSite]
  exact ring_left_anticomm_of_comm hFS hFP

/-- Any product of two Majorana operators commutes with the total fermion parity operator. -/
theorem fermionParityOp_comm_majorana_pair (L : ℕ) (m m' : Fin (2 * L)) :
    fermionParityOp L * (majoranaGamma L m * majoranaGamma L m') =
      (majoranaGamma L m * majoranaGamma L m') * fermionParityOp L := by
  have hm : fermionParityOp L * majoranaGamma L m = -(majoranaGamma L m * fermionParityOp L) :=
    eq_neg_of_add_eq_zero_left (fermionParityOp_anticomm_majoranaGamma L m)
  have hm' : fermionParityOp L * majoranaGamma L m' = -(majoranaGamma L m' * fermionParityOp L) :=
    eq_neg_of_add_eq_zero_left (fermionParityOp_anticomm_majoranaGamma L m')
  calc fermionParityOp L * (majoranaGamma L m * majoranaGamma L m')
      = (fermionParityOp L * majoranaGamma L m) * majoranaGamma L m' := by rw [mul_assoc]
    _ = -(majoranaGamma L m * fermionParityOp L) * majoranaGamma L m' := by rw [hm]
    _ = -(majoranaGamma L m * (fermionParityOp L * majoranaGamma L m')) := by
        rw [neg_mul, mul_assoc]
    _ = -(majoranaGamma L m * -(majoranaGamma L m' * fermionParityOp L)) := by rw [hm']
    _ = (majoranaGamma L m * majoranaGamma L m') * fermionParityOp L := by
        rw [mul_neg, neg_neg, mul_assoc]

end FermionParity

section Witnesses

/-- Concrete `L = 1` witness: $\gamma_0 \gamma_1 = i Z_0$. -/
theorem majoranaGamma_one_zero_mul_one :
    majoranaGamma 1 (0 : Fin (2 * 1)) * majoranaGamma 1 (1 : Fin (2 * 1)) =
      Complex.I • (pauliSiteZ (0 : Fin 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have h0 : (0 : Fin (2 * 1)) = ⟨2 * (0 : Fin 1).1, by omega⟩ := rfl
  have h1 : (1 : Fin (2 * 1)) = ⟨2 * (0 : Fin 1).1 + 1, by omega⟩ := rfl
  rw [h0, h1, majoranaGamma_even, majoranaGamma_odd]
  have hs : jordanWignerString (0 : Fin 1) = 1 := by
    rw [jordanWignerString_eq_prod_pauliSiteZ]
    have hempty : (Finset.univ.filter (· < (0 : Fin 1))) = ∅ := by
      ext k; simp
    rw [hempty, Finset.noncommProd_empty]
  rw [hs, one_mul, one_mul, pauliSiteX_mul_pauliSiteY]

/-- Concrete `L = 2` witness: $\gamma_0$ and $\gamma_3$ anticommute. -/
theorem majoranaGamma_two_zero_anticomm_three :
    majoranaGamma 2 (0 : Fin (2 * 2)) * majoranaGamma 2 (3 : Fin (2 * 2)) +
      majoranaGamma 2 (3 : Fin (2 * 2)) * majoranaGamma 2 (0 : Fin (2 * 2)) = 0 :=
  majoranaGamma_anticomm (by decide)

/-- Non-commutativity separation witness on `L = 2`: $\gamma_0 \gamma_3 \ne \gamma_3 \gamma_0$. -/
theorem majoranaGamma_two_zero_mul_three_ne_comm :
    majoranaGamma 2 (0 : Fin (2 * 2)) * majoranaGamma 2 (3 : Fin (2 * 2)) ≠
      majoranaGamma 2 (3 : Fin (2 * 2)) * majoranaGamma 2 (0 : Fin (2 * 2)) := by
  intro hcomm
  have hanti := majoranaGamma_two_zero_anticomm_three
  rw [← hcomm] at hanti
  have htwo : (2 : ℂ) • (majoranaGamma 2 0 * majoranaGamma 2 3) = 0 := by
    rw [two_smul]; exact hanti
  have hzero : majoranaGamma 2 (0 : Fin (2 * 2)) * majoranaGamma 2 (3 : Fin (2 * 2)) = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hsq :
      (majoranaGamma 2 (0 : Fin (2 * 2)) * majoranaGamma 2 (3 : Fin (2 * 2))) *
        (majoranaGamma 2 (3 : Fin (2 * 2)) * majoranaGamma 2 (0 : Fin (2 * 2))) = 1 := by
    calc (majoranaGamma 2 0 * majoranaGamma 2 3) * (majoranaGamma 2 3 * majoranaGamma 2 0)
        = majoranaGamma 2 0 * (majoranaGamma 2 3 * majoranaGamma 2 3) * majoranaGamma 2 0 := by
          simp only [mul_assoc]
      _ = 1 := by simp
  rw [hzero, zero_mul] at hsq
  have h01 := congrFun (congrFun hsq (fun _ ↦ false)) (fun _ ↦ false)
  simp at h01

/-- Existence witness showing distinct Majorana operators do not commute. -/
theorem exists_majoranaGamma_ne_comm :
    ∃ (L : ℕ) (m m' : Fin (2 * L)), m ≠ m' ∧
      majoranaGamma L m * majoranaGamma L m' ≠ majoranaGamma L m' * majoranaGamma L m :=
  ⟨2, 0, 3, by decide, majoranaGamma_two_zero_mul_three_ne_comm⟩

/-- Concrete `L = 1` fermion parity identity: $P_F = Z_0$. -/
theorem fermionParityOp_one_eq_pauliSiteZ :
    fermionParityOp 1 = (pauliSiteZ (0 : Fin 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  rw [fermionParityOp_eq_prod_pauliSiteZ]
  have huniv : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by
    ext i; fin_cases i; simp
  rw [huniv]
  exact Finset.noncommProd_singleton (0 : Fin 1)
    fun k ↦ (pauliSiteZ k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)

/-- Separation witness showing `fermionParityOp 1` is not the identity matrix. -/
theorem fermionParityOp_one_ne_one : fermionParityOp 1 ≠ 1 := by
  intro h
  have hval := congrFun (congrFun h (fun _ ↦ true)) (fun _ ↦ true)
  rw [fermionParityOp_one_eq_pauliSiteZ] at hval
  simp at hval
  norm_num at hval

end Witnesses

end QuantumInformation
