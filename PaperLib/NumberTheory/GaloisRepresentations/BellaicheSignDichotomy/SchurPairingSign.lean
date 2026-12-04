module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Schur Pairing Uniqueness and Generalized Symplectic vs. Orthogonal Sign Dichotomy

This module develops the representation-theoretic foundation of the polarized disconnected group
$\mathcal{G}_n$ of Clozel, Harris, and Taylor (*Publ. Math. Inst. Hautes Études Sci.* **108**
(2008), §2.1, Lemma 2.1.1) and the generalized sign dichotomy of Barnet-Lamb, Gee, Geraghty, and
Taylor (*Ann. of Math.* (2) **179** (2014), §2.1).

For an index-two subgroup $\Delta = \ker(\varepsilon) \le \Gamma$, coset element $c \in \Gamma$
($\gamma_0 = c^2 \in \Delta$, $\tau_c(\delta) = c\delta c^{-1}$), Schur-irreducible representation
$\rho : \Delta \to \mathrm{GL}_n(K)$, and $\tau_c$-invariant character $\mu : \Delta \to K^\times$,
any invertible $(\tau_c, \mu)$-intertwiner $M \in \mathrm{GL}_n(K)$ is unique up to $K^\times$-scale
and has a unique scalar $\kappa \in K^\times$ satisfying $M^\top = \kappa (M \rho(\gamma_0))$ and
$\kappa^2 \mu(\gamma_0) = 1$. For $c^2 = 1$ and $(2 : K) \neq 0$, either $\kappa = 1$ ($M^\top = M$)
or $\kappa = -1$ ($M^\top = -M$, `Even n`), proved unconditionally under standard Lean axioms.

## Main definitions
* `IsSchurIrreducible`, `glTranspose`, `scaleGL`, `conjRep`, `twistRep`, `conjPairing`.
* `reflGL2`, `rotGL2`, `dihedralSubgroup`, `dihedralTwoRep`, `IsPolarizedIntertwiner`.
* `sqElem`, `conjAut`, `schurPairingConstant`, `symplecticPosGL2`, `zmod4ParityHom`,
  `zmod4GenElem`, `zmod4NonInvolutiveRep`.

## Main theorems
* `isSchurIrreducible_conjRep_iff`, `isSchurIrreducible_twistRep_iff`,
  `isSchurIrreducible_dim_one`, `isSchurIrreducible_dihedralTwoRep`.
* `existsUnique_unit_smul_of_intertwines`, `intertwines_glTranspose_mul_rho_sqElem_inv`,
  `existsUnique_schur_constant`, `schurPairingConstant_sq_mul_mu_sqElem`,
  `schurPairingConstant_eq_inv_or_neg_inv_of_extends`.
* `schurPairingConstant_scaleGL`, `schurPairingConstant_eq_of_intertwines`,
  `schurPairingConstant_conjPairing`, `schurPairingConstant_conjRep_eq`.
* `involution_sign_dichotomy`, `even_dim_of_symplectic_sign`, `odd_dim_forces_orthogonal_sign`.
* `not_unique_sign_of_reducible`, `non_involutive_odd_dim_neg_sign`,
  `char_two_sign_branch_collapse`.
-/

@[expose] public section

namespace GaloisRepresentations.BellaicheSignDichotomy.SchurPairingSign

/-! ### Section 1: GL Operations, Twisting, and Schur-Irreducibility -/

private lemma scalar_eq_smul_one {R : Type*} [Semiring R] (n : ℕ) (c : R) :
    Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma smul_one_entry_zero {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)) ⟨0, hn⟩ ⟨0, hn⟩ = c := by simp

private lemma gl_entry_eq_of_smul_one {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) {c₁ c₂ : R}
    (h : c₁ • (1 : Matrix (Fin n) (Fin n) R) = c₂ • (1 : Matrix (Fin n) (Fin n) R)) : c₁ = c₂ := by
  simpa using congr_fun (congr_fun h ⟨0, hn⟩) ⟨0, hn⟩

private lemma gl_val_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (M : Matrix.GeneralLinearGroup (Fin n) K) : M.1 ≠ 0 := by
  intro hzero
  have hmul : M.1 * M⁻¹.1 = 1 := Units.mul_inv M
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one (congr_fun (congr_fun hmul ⟨0, hn⟩) ⟨0, hn⟩)

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma mul_fin2_eq {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B = Matrix.of ![![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1],
      ![A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]] :=
  matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma transpose_fin2_eq {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose = Matrix.of ![![A 0 0, A 1 0], ![A 0 1, A 1 1]] :=
  matrix_fin2_ext rfl rfl rfl rfl

section GLBasic

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Matrix transpose lifted to an order-reversing involution on `GL_n(K)`. -/
def glTranspose (M : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := M.1.transpose
  inv := M⁻¹.1.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Underlying matrix of `glTranspose M`. -/
theorem glTranspose_val (M : Matrix.GeneralLinearGroup (Fin n) K) :
    (glTranspose M).1 = M.1.transpose := rfl

/-- `glTranspose` fixes `1 ∈ GL_n(K)`. -/
@[simp]
theorem glTranspose_one : glTranspose (1 : Matrix.GeneralLinearGroup (Fin n) K) = 1 :=
  Units.ext Matrix.transpose_one

/-- `glTranspose` is an involution on `GL_n(K)`. -/
@[simp]
theorem glTranspose_glTranspose (M : Matrix.GeneralLinearGroup (Fin n) K) :
    glTranspose (glTranspose M) = M := Units.ext rfl

/-- `glTranspose` reverses multiplication in `GL_n(K)`. -/
theorem glTranspose_mul (A B : Matrix.GeneralLinearGroup (Fin n) K) :
    glTranspose (A * B) = glTranspose B * glTranspose A := Units.ext (Matrix.transpose_mul A.1 B.1)

/-- Scaling an invertible matrix `M ∈ GL_n(K)` by a unit scalar `c₀ : Kˣ`. -/
def scaleGL (c₀ : Kˣ) (M : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) K := Matrix.GeneralLinearGroup.scalar (Fin n) c₀ * M

/-- Underlying matrix of `scaleGL c₀ M` is `(c₀ : K) • M.1`. -/
theorem scaleGL_val (c₀ : Kˣ) (M : Matrix.GeneralLinearGroup (Fin n) K) :
    (scaleGL c₀ M).1 = (c₀ : K) • M.1 := by
  rw [scaleGL, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, scalar_eq_smul_one]
  rw [smul_mul_assoc, one_mul]

/-- Scaling by `1 : Kˣ` acts trivially on `GL_n(K)`. -/
@[simp]
theorem scaleGL_one (M : Matrix.GeneralLinearGroup (Fin n) K) : scaleGL (1 : Kˣ) M = M := by
  simp [scaleGL]

/-- Multiplicativity of `scaleGL` in the unit scalar. -/
theorem scaleGL_mul (c₁ c₂ : Kˣ) (M : Matrix.GeneralLinearGroup (Fin n) K) :
    scaleGL (c₁ * c₂) M = scaleGL c₁ (scaleGL c₂ M) := by simp [scaleGL, map_mul, mul_assoc]

/-- Basis-congruence transport `(P⁻¹)ᵀ * M * P⁻¹` of a pairing matrix `M ∈ GL_n(K)`. -/
def conjPairing (P M : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n) K := glTranspose P⁻¹ * M * P⁻¹

/-- Underlying matrix of `conjPairing P M`. -/
theorem conjPairing_val (P M : Matrix.GeneralLinearGroup (Fin n) K) :
    (conjPairing P M).1 = P⁻¹.1.transpose * M.1 * P⁻¹.1 := rfl

/-- Transporting a pairing by `1 ∈ GL_n(K)` acts as the identity. -/
@[simp]
theorem conjPairing_one (M : Matrix.GeneralLinearGroup (Fin n) K) : conjPairing 1 M = M := by
  simp [conjPairing]

end GLBasic

section SchurBasic

variable {Δ : Type*} [Group Δ] {K : Type*} [Field K] {n : ℕ}

/-- Change-of-basis conjugation `δ ↦ P * ρ δ * P⁻¹` of a matrix representation `ρ`. -/
def conjRep (P : Matrix.GeneralLinearGroup (Fin n) K)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    Δ →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun δ := P * ρ δ * P⁻¹
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    rw [map_mul]
    group

/-- Underlying matrix of `conjRep P ρ δ`. -/
theorem conjRep_val (P : Matrix.GeneralLinearGroup (Fin n) K)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) (δ : Δ) :
    (conjRep P ρ δ).1 = P.1 * (ρ δ).1 * P⁻¹.1 := rfl

/-- Conjugating a representation by `1 ∈ GL_n(K)` leaves it unchanged. -/
@[simp]
theorem conjRep_one (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) : conjRep 1 ρ = ρ := by
  ext δ : 1
  change 1 * ρ δ * 1⁻¹ = ρ δ
  group

/-- Iterated basis conjugation composes via matrix multiplication in `GL_n(K)`. -/
theorem conjRep_mul (P Q : Matrix.GeneralLinearGroup (Fin n) K)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    conjRep (P * Q) ρ = conjRep P (conjRep Q ρ) := by
  ext δ : 1
  change (P * Q) * ρ δ * (P * Q)⁻¹ = P * (Q * ρ δ * Q⁻¹) * P⁻¹
  group

/-- Basis conjugation by `P⁻¹` inverts basis conjugation by `P`. -/
theorem conjRep_inv_cancel (P : Matrix.GeneralLinearGroup (Fin n) K)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) : conjRep P⁻¹ (conjRep P ρ) = ρ := by
  rw [← conjRep_mul, inv_mul_cancel, conjRep_one]

/-- Twisting a matrix representation `ρ : Δ →* GL_n(K)` by a character `χ : Δ →* Kˣ`. -/
def twistRep (χ : Δ →* Kˣ) (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    Δ →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun δ := scaleGL (χ δ) (ρ δ)
  map_one' := by simp [scaleGL]
  map_mul' δ₁ δ₂ := Units.ext (by simp [scaleGL_val, map_mul, smul_smul, mul_comm])

/-- Underlying matrix of `twistRep χ ρ δ` is `(χ δ : K) • (ρ δ).1`. -/
theorem twistRep_val (χ : Δ →* Kˣ) (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) (δ : Δ) :
    (twistRep χ ρ δ).1 = (χ δ : K) • (ρ δ).1 := scaleGL_val (χ δ) (ρ δ)

/-- Twisting by the trivial character `1` acts as the identity. -/
@[simp]
theorem twistRep_one (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) : twistRep 1 ρ = ρ :=
  MonoidHom.ext fun δ => scaleGL_one (ρ δ)

/-- Twisting by a product of characters equals successive twisting. -/
theorem twistRep_mul (χ₁ χ₂ : Δ →* Kˣ) (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    twistRep (χ₁ * χ₂) ρ = twistRep χ₁ (twistRep χ₂ ρ) :=
  MonoidHom.ext fun δ => scaleGL_mul (χ₁ δ) (χ₂ δ) (ρ δ)

/-- A representation `ρ : Δ →* GL_n(K)` is *Schur-irreducible* if `0 < n` and every `n × n`
matrix over `K` commuting with `ρ δ` for all `δ : Δ` is scalar (`Matrix.scalar (Fin n) c`). -/
def IsSchurIrreducible (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  0 < n ∧ ∀ A : Matrix (Fin n) (Fin n) K,
    (∀ δ : Δ, A * (ρ δ).1 = (ρ δ).1 * A) → ∃ c : K, A = Matrix.scalar (Fin n) c

/-- Commutant scalar extraction for a Schur-irreducible representation. -/
theorem IsSchurIrreducible.eq_scalar_of_commute {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    (hρ : IsSchurIrreducible ρ) {A : Matrix (Fin n) (Fin n) K}
    (hA : ∀ δ : Δ, A * (ρ δ).1 = (ρ δ).1 * A) : ∃ c : K, A = Matrix.scalar (Fin n) c :=
  hρ.2 A hA

/-- Any invertible matrix `U ∈ GL_n(K)` commuting with a Schur-irreducible representation `ρ`
is a unique `Kˣ`-multiple of the identity matrix. -/
theorem IsSchurIrreducible.existsUnique_unit_of_gl_commute
    {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K} (hρ : IsSchurIrreducible ρ)
    {U : Matrix.GeneralLinearGroup (Fin n) K} (hU : ∀ δ : Δ, U.1 * (ρ δ).1 = (ρ δ).1 * U.1) :
    ∃! c : Kˣ, U.1 = (c : K) • (1 : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨c₀, hc₀⟩ := hρ.eq_scalar_of_commute hU
  rw [scalar_eq_smul_one] at hc₀
  have hc₀_ne : c₀ ≠ 0 := fun hzero =>
    gl_val_ne_zero hρ.1 U (by rwa [hzero, zero_smul] at hc₀)
  refine ⟨Units.mk0 c₀ hc₀_ne, hc₀, fun c' hc' => Units.ext ?_⟩
  exact gl_entry_eq_of_smul_one hρ.1 (hc'.symm.trans hc₀)

/-- Schur-irreducibility is preserved under change of basis `conjRep P ρ`. -/
theorem IsSchurIrreducible.conjRep {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    (hρ : IsSchurIrreducible ρ) (P : Matrix.GeneralLinearGroup (Fin n) K) :
    IsSchurIrreducible (conjRep P ρ) := by
  refine ⟨hρ.1, fun A hA => ?_⟩
  have hinv_mul : P⁻¹.1 * P.1 = 1 := Units.inv_mul P
  have hmul_inv : P.1 * P⁻¹.1 = 1 := Units.mul_inv P
  have hB : ∀ δ : Δ, (P⁻¹.1 * A * P.1) * (ρ δ).1 = (ρ δ).1 * (P⁻¹.1 * A * P.1) := by
    intro δ
    have hδ := hA δ
    rw [conjRep_val] at hδ
    calc
      (P⁻¹.1 * A * P.1) * (ρ δ).1 = P⁻¹.1 * ((A * (P.1 * (ρ δ).1 * P⁻¹.1)) * P.1) := by
        simp only [Matrix.mul_assoc]
        rw [hinv_mul, mul_one]
      _ = (P⁻¹.1 * P.1) * (ρ δ).1 * P⁻¹.1 * A * P.1 := by
        rw [hδ]
        simp [Matrix.mul_assoc]
      _ = (ρ δ).1 * (P⁻¹.1 * A * P.1) := by
        rw [hinv_mul, one_mul]
        simp [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := hρ.eq_scalar_of_commute hB
  refine ⟨c, ?_⟩
  calc
    A = P.1 * (P⁻¹.1 * A * P.1) * P⁻¹.1 := by
      simp only [← Matrix.mul_assoc, hmul_inv, one_mul]
      rw [Matrix.mul_assoc, hmul_inv, mul_one]
    _ = Matrix.scalar (Fin n) c := by
      rw [hc, scalar_eq_smul_one, Matrix.mul_smul, smul_mul_assoc, mul_one, hmul_inv]

/-- Schur-irreducibility is invariant under change of basis `P * ρ δ * P⁻¹`. -/
theorem isSchurIrreducible_conjRep_iff (P : Matrix.GeneralLinearGroup (Fin n) K)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    IsSchurIrreducible (conjRep P ρ) ↔ IsSchurIrreducible ρ := by
  refine ⟨fun h => ?_, fun h => h.conjRep P⟩
  have h' := h.conjRep P⁻¹
  rwa [conjRep_inv_cancel] at h'

/-- Schur-irreducibility is preserved under character twisting `twistRep χ ρ`. -/
theorem IsSchurIrreducible.twistRep {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    (hρ : IsSchurIrreducible ρ) (χ : Δ →* Kˣ) : IsSchurIrreducible (twistRep χ ρ) := by
  refine ⟨hρ.1, fun A hA => hρ.eq_scalar_of_commute fun δ => ?_⟩
  have hδ := congr_arg (((χ δ)⁻¹ : Kˣ) • ·) (hA δ)
  rw [twistRep_val, Matrix.mul_smul, smul_mul_assoc] at hδ
  simpa [Units.smul_def, smul_smul] using hδ

/-- Schur-irreducibility is invariant under twisting by any character `χ : Δ →* Kˣ`. -/
theorem isSchurIrreducible_twistRep_iff (χ : Δ →* Kˣ)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    IsSchurIrreducible (twistRep χ ρ) ↔ IsSchurIrreducible ρ := by
  refine ⟨fun h => ?_, fun h => h.twistRep χ⟩
  let _ : CommGroup Kˣ := inferInstance
  let _ : CommGroup (Δ →* Kˣ) := inferInstance
  have h' := h.twistRep χ⁻¹
  rwa [← twistRep_mul, inv_mul_cancel, twistRep_one] at h'

/-- Precomposing with a surjective homomorphism preserves `IsSchurIrreducible`. -/
theorem IsSchurIrreducible.comp_of_surjective {Δ' : Type*} [Group Δ']
    {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    (hρ : IsSchurIrreducible ρ) {f : Δ' →* Δ} (hf : Function.Surjective f) :
    IsSchurIrreducible (ρ.comp f) := by
  refine ⟨hρ.1, fun A hA => hρ.eq_scalar_of_commute fun δ => ?_⟩
  obtain ⟨δ', rfl⟩ := hf δ
  exact hA δ'

/-- Precomposing with a group automorphism `τ : MulAut Δ` preserves `IsSchurIrreducible`. -/
theorem isSchurIrreducible_comp_mulAut_iff (τ : MulAut Δ)
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K) :
    IsSchurIrreducible (ρ.comp τ.toMonoidHom) ↔ IsSchurIrreducible ρ := by
  refine ⟨fun h => ?_, fun h =>
    h.comp_of_surjective (f := τ.toMonoidHom) (fun x => ⟨τ.symm x, τ.apply_symm_apply x⟩)⟩
  have h' := h.comp_of_surjective (f := τ.symm.toMonoidHom) (fun x => ⟨τ x, τ.symm_apply_apply x⟩)
  rwa [show (ρ.comp τ.toMonoidHom).comp τ.symm.toMonoidHom = ρ from MonoidHom.ext fun δ => by simp]
    at h'

end SchurBasic

/-- Every one-dimensional representation `ρ : Δ →* GL_1(K)` is Schur-irreducible. -/
theorem isSchurIrreducible_dim_one {Δ : Type*} [Group Δ] {K : Type*} [Field K]
    (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 1) K) : IsSchurIrreducible ρ := by
  refine ⟨Nat.zero_lt_one, fun A _ => ⟨A 0 0, ?_⟩⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.scalar_apply]

/-! ### Section 2: Concrete Two-Dimensional Non-Abelian Dihedral Model -/

/-- The invertible reflection matrix `diag(1, -1)` in `GL_2(K)`. -/
def reflGL2 (K : Type*) [Field K] : Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(1 : K), 0], ![0, -1]])
    (by simp [Matrix.det_fin_two_of])

/-- The invertible quarter-turn / standard symplectic matrix `![![0, -1], ![1, 0]]` in `GL_2(K)`. -/
def rotGL2 (K : Type*) [Field K] : Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : K), -1], ![1, 0]])
    (by simp [Matrix.det_fin_two_of])

private lemma reflGL2_val (K : Type*) [Field K] :
    (reflGL2 K).1 = Matrix.of ![![(1 : K), 0], ![0, -1]] := rfl

private lemma rotGL2_val (K : Type*) [Field K] :
    (rotGL2 K).1 = Matrix.of ![![(0 : K), -1], ![1, 0]] := rfl

/-- `reflGL2 K` is an involution in `GL_2(K)` and is symmetric under `glTranspose`. -/
theorem reflGL2_sq_and_transpose (K : Type*) [Field K] :
    reflGL2 K * reflGL2 K = 1 ∧ glTranspose (reflGL2 K) = reflGL2 K := by
  refine ⟨Units.ext ?_, Units.ext ?_⟩
  · rw [Units.val_mul, reflGL2_val, mul_fin2_eq]
    exact matrix_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [glTranspose_val, reflGL2_val, transpose_fin2_eq]
    exact matrix_fin2_ext rfl rfl rfl rfl

/-- `rotGL2 K` is skew-symmetric of determinant `1`, while `reflGL2 K` has determinant `-1`. -/
theorem rotGL2_transpose_and_dets (K : Type*) [Field K] :
    (rotGL2 K).1.transpose = -(rotGL2 K).1 ∧ (reflGL2 K).1.det = -1 ∧ (rotGL2 K).1.det = 1 := by
  refine ⟨?_, by simp [reflGL2_val, Matrix.det_fin_two_of],
    by simp [rotGL2_val, Matrix.det_fin_two_of]⟩
  rw [rotGL2_val, transpose_fin2_eq]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

/-- Over any field `K` with `(2 : K) ≠ 0`, any `2 × 2` matrix commuting with both
`diag(1, -1)` and `![![0, -1], ![1, 0]]` is scalar. -/
theorem eq_scalar_of_commute_diag_and_rot {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K}
    (hS : A * Matrix.of ![![(1 : K), 0], ![0, -1]] = Matrix.of ![![(1 : K), 0], ![0, -1]] * A)
    (hJ : A * Matrix.of ![![(0 : K), -1], ![1, 0]] = Matrix.of ![![(0 : K), -1], ![1, 0]] * A) :
    A = Matrix.scalar (Fin 2) (A 0 0) := by
  have hS01 : A 0 1 = 0 := by
    have e01 := congr_fun (congr_fun hS 0) 1
    rw [mul_fin2_eq, mul_fin2_eq] at e01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e01
    exact (mul_eq_zero.mp (show (2 : K) * A 0 1 = 0 by linear_combination -e01)).resolve_left h2
  have hS10 : A 1 0 = 0 := by
    have e10 := congr_fun (congr_fun hS 1) 0
    rw [mul_fin2_eq, mul_fin2_eq] at e10
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e10
    exact (mul_eq_zero.mp (show (2 : K) * A 1 0 = 0 by linear_combination e10)).resolve_left h2
  have hJ01 : A 1 1 = A 0 0 := by
    have e01 := congr_fun (congr_fun hJ 0) 1
    rw [mul_fin2_eq, mul_fin2_eq] at e01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e01
    linear_combination e01
  rw [scalar_eq_smul_one]
  exact matrix_fin2_ext (by simp) (by simp [hS01]) (by simp [hS10]) (by simp [hJ01])

/-- Any two-dimensional representation over `K` (`(2 : K) ≠ 0`) whose image contains both
`diag(1, -1)` and `![![0, -1], ![1, 0]]` is Schur-irreducible and non-abelian. -/
theorem isSchurIrreducible_of_diag_and_rot {Δ : Type*} [Group Δ] {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K)
    (h_diag : ∃ δ₁ : Δ, (ρ δ₁).1 = Matrix.of ![![(1 : K), 0], ![0, -1]])
    (h_rot : ∃ δ₂ : Δ, (ρ δ₂).1 = Matrix.of ![![(0 : K), -1], ![1, 0]]) :
    IsSchurIrreducible ρ ∧ ∃ g h : Δ, ρ g * ρ h ≠ ρ h * ρ g := by
  obtain ⟨δ₁, hδ₁⟩ := h_diag
  obtain ⟨δ₂, hδ₂⟩ := h_rot
  refine ⟨⟨by decide, fun A hA => ?_⟩, ⟨δ₁, δ₂, fun hcomm => ?_⟩⟩
  · have hS := hA δ₁
    rw [hδ₁] at hS
    have hJ := hA δ₂
    rw [hδ₂] at hJ
    exact ⟨A 0 0, eq_scalar_of_commute_diag_and_rot h2 hS hJ⟩
  · have hmat : (ρ δ₁).1 * (ρ δ₂).1 = (ρ δ₂).1 * (ρ δ₁).1 := congr_arg Units.val hcomm
    rw [hδ₁, hδ₂, mul_fin2_eq, mul_fin2_eq] at hmat
    have e01 := congr_fun (congr_fun hmat 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e01
    exact h2 (by linear_combination -e01)

/-- The dihedral matrix subgroup of `GL_2(K)` generated by `reflGL2 K` and `rotGL2 K`. -/
def dihedralSubgroup (K : Type*) [Field K] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) :=
  Subgroup.closure {reflGL2 K, rotGL2 K}

/-- Both generators `reflGL2 K` and `rotGL2 K` belong to `dihedralSubgroup K`. -/
theorem gens_mem_dihedralSubgroup (K : Type*) [Field K] :
    reflGL2 K ∈ dihedralSubgroup K ∧ rotGL2 K ∈ dihedralSubgroup K :=
  ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩

/-- Faithful two-dimensional dihedral representation `dihedralSubgroup K →* GL_2(K)`. -/
def dihedralTwoRep (K : Type*) [Field K] :
    dihedralSubgroup K →* Matrix.GeneralLinearGroup (Fin 2) K := (dihedralSubgroup K).subtype

/-- `dihedralTwoRep K` is Schur-irreducible and non-abelian whenever `(2 : K) ≠ 0`. -/
theorem isSchurIrreducible_dihedralTwoRep {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSchurIrreducible (dihedralTwoRep K) ∧
      ∃ g h : dihedralSubgroup K,
        dihedralTwoRep K g * dihedralTwoRep K h ≠ dihedralTwoRep K h * dihedralTwoRep K g := by
  obtain ⟨hS, hJ⟩ := gens_mem_dihedralSubgroup K
  exact isSchurIrreducible_of_diag_and_rot h2 (dihedralTwoRep K) ⟨⟨reflGL2 K, hS⟩, rfl⟩
    ⟨⟨rotGL2 K, hJ⟩, rfl⟩

/-! ### Section 3: Polarized `(τ, μ)`-Intertwiners and Pairing Uniqueness -/

section IntertwinerBasic

variable {Δ : Type*} [Group Δ] {K : Type*} [Field K] {n : ℕ}

/-- An invertible matrix `M ∈ GL_n(K)` is a polarized `(τ, μ)`-intertwiner for `ρ` if
`(ρ δ).1.transpose * M.1 * (ρ (τ δ)).1 = (μ δ : K) • M.1` holds for all `δ : Δ`. -/
def IsPolarizedIntertwiner (ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K)
    (τ : MulAut Δ) (μ : Δ →* Kˣ) (M : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∀ δ : Δ, (ρ δ).1.transpose * M.1 * (ρ (τ δ)).1 = (μ δ : K) • M.1

/-- Rescaling an intertwining matrix `M` by `c₀ : Kˣ` preserves `IsPolarizedIntertwiner`. -/
theorem IsPolarizedIntertwiner.scaleGL {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    {τ : MulAut Δ} {μ : Δ →* Kˣ} {M : Matrix.GeneralLinearGroup (Fin n) K}
    (hM : IsPolarizedIntertwiner ρ τ μ M) (c₀ : Kˣ) :
    IsPolarizedIntertwiner ρ τ μ (scaleGL c₀ M) := fun δ => by
  rw [scaleGL_val, Matrix.mul_smul, smul_mul_assoc, hM δ, smul_comm]

/-- Change of basis `P` carries `(ρ, τ, μ)`-intertwiners `M` to `(conjRep P ρ, τ, μ)`-intertwiners
`conjPairing P M`. -/
theorem intertwines_conjPairing {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    {τ : MulAut Δ} {μ : Δ →* Kˣ} {M : Matrix.GeneralLinearGroup (Fin n) K}
    (hM : IsPolarizedIntertwiner ρ τ μ M) (P : Matrix.GeneralLinearGroup (Fin n) K) :
    IsPolarizedIntertwiner (conjRep P ρ) τ μ (conjPairing P M) := by
  intro δ
  have hP_tr : P.1.transpose * P⁻¹.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  calc
    (conjRep P ρ δ).1.transpose * (conjPairing P M).1 * (conjRep P ρ (τ δ)).1
        = P⁻¹.1.transpose * ((ρ δ).1.transpose * (P.1.transpose * P⁻¹.1.transpose) * M.1 *
            (P⁻¹.1 * P.1) * (ρ (τ δ)).1) * P⁻¹.1 := by
          simp [conjRep_val, conjPairing_val, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P⁻¹.1.transpose * ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1) * P⁻¹.1 := by
          rw [hP_tr, Units.inv_mul]
          simp [Matrix.mul_assoc]
    _ = (μ δ : K) • (conjPairing P M).1 := by
          rw [hM δ, Matrix.mul_smul, smul_mul_assoc, conjPairing_val]

/-- Ratio commutant lemma: if `M₁, M₂ ∈ GL_n(K)` both satisfy the `(τ, μ)`-intertwining
equation for `ρ`, then `(M₁⁻¹ * M₂).1` commutes with `(ρ δ).1` for every `δ : Δ`. -/
theorem inv_mul_commutes_of_intertwines {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    {τ : MulAut Δ} {μ : Δ →* Kˣ} {M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) K}
    (hM₁ : ∀ δ : Δ, (ρ δ).1.transpose * M₁.1 * (ρ (τ δ)).1 = (μ δ : K) • M₁.1)
    (hM₂ : ∀ δ : Δ, (ρ δ).1.transpose * M₂.1 * (ρ (τ δ)).1 = (μ δ : K) • M₂.1) :
    ∀ δ : Δ, (M₁⁻¹ * M₂).1 * (ρ δ).1 = (ρ δ).1 * (M₁⁻¹ * M₂).1 := by
  have h_tau : ∀ δ : Δ, (M₁⁻¹ * M₂).1 * (ρ (τ δ)).1 = (ρ (τ δ)).1 * (M₁⁻¹ * M₂).1 := by
    intro δ
    let L : Matrix.GeneralLinearGroup (Fin n) K := glTranspose (ρ δ) * M₁
    have hL : L.1 * ((M₁⁻¹ * M₂).1 * (ρ (τ δ)).1) = L.1 * ((ρ (τ δ)).1 * (M₁⁻¹ * M₂).1) := by
      calc
        L.1 * ((M₁⁻¹ * M₂).1 * (ρ (τ δ)).1)
            = (ρ δ).1.transpose * (M₁.1 * M₁⁻¹.1) * M₂.1 * (ρ (τ δ)).1 := by
              simp [L, glTranspose_val, Matrix.mul_assoc]
        _ = (μ δ : K) • (M₁.1 * M₁⁻¹.1 * M₂.1) := by
              rw [Units.mul_inv, one_mul, mul_one, hM₂ δ]
        _ = ((μ δ : K) • M₁.1) * (M₁⁻¹ * M₂).1 := by
              rw [Units.val_mul, smul_mul_assoc, Matrix.mul_assoc]
        _ = L.1 * ((ρ (τ δ)).1 * (M₁⁻¹ * M₂).1) := by
              rw [← hM₁ δ]
              simp [L, glTranspose_val, Matrix.mul_assoc]
    calc
      (M₁⁻¹ * M₂).1 * (ρ (τ δ)).1 = L⁻¹.1 * (L.1 * ((M₁⁻¹ * M₂).1 * (ρ (τ δ)).1)) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, one_mul]
      _ = (ρ (τ δ)).1 * (M₁⁻¹ * M₂).1 := by rw [hL, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  exact fun δ => by simpa using h_tau (τ.symm δ)

/-- **Pairing Uniqueness up to Non-Zero Scalar**: if `ρ` is `IsSchurIrreducible` and
`M₁, M₂ ∈ GL_n(K)` both satisfy `∀ δ, (ρ δ).1.transpose * M.1 * (ρ (τ δ)).1 = (μ δ : K) • M.1`,
then there exists a unique non-zero scalar `c : Kˣ` such that `M₂.1 = (c : K) • M₁.1`. -/
theorem existsUnique_unit_smul_of_intertwines {ρ : Δ →* Matrix.GeneralLinearGroup (Fin n) K}
    (hρ : IsSchurIrreducible ρ) (τ : MulAut Δ) (μ : Δ →* Kˣ)
    {M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) K}
    (hM₁ : ∀ δ : Δ, (ρ δ).1.transpose * M₁.1 * (ρ (τ δ)).1 = (μ δ : K) • M₁.1)
    (hM₂ : ∀ δ : Δ, (ρ δ).1.transpose * M₂.1 * (ρ (τ δ)).1 = (μ δ : K) • M₂.1) :
    ∃! c : Kˣ, M₂.1 = (c : K) • M₁.1 := by
  obtain ⟨c, hc, huniq⟩ :=
    hρ.existsUnique_unit_of_gl_commute (inv_mul_commutes_of_intertwines hM₁ hM₂)
  refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
  · calc
      M₂.1 = M₁.1 * (M₁⁻¹ * M₂).1 := by
        rw [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul]
      _ = (c : K) • M₁.1 := by rw [hc, Matrix.mul_smul, mul_one]
  · rw [Units.val_mul, hc', Matrix.mul_smul, Units.inv_mul]

end IntertwinerBasic

/-- Every `2 × 2` matrix `B` satisfies `Bᵀ * rotGL2 K * B = det(B) • rotGL2 K`. -/
theorem transpose_mul_rotGL2_mul {K : Type*} [Field K] (B : Matrix (Fin 2) (Fin 2) K) :
    B.transpose * (rotGL2 K).1 * B = B.det • (rotGL2 K).1 := by
  rw [rotGL2_val, transpose_fin2_eq, mul_fin2_eq, mul_fin2_eq, Matrix.det_fin_two]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp
    ring
  · simp
    ring
  · simp
    ring
  · simp
    ring

/-- Orthogonal and symplectic polarized intertwiners for `dihedralTwoRep K`: `1` intertwines
with trivial multiplier `1`, and `rotGL2 K` intertwines with `det ∘ dihedralTwoRep K`. -/
theorem isPolarizedIntertwiner_dihedralTwoRep (K : Type*) [Field K] :
    IsPolarizedIntertwiner (dihedralTwoRep K) 1 1 1 ∧
      IsPolarizedIntertwiner (dihedralTwoRep K) 1
        (Matrix.GeneralLinearGroup.det.comp (dihedralTwoRep K)) (rotGL2 K) := by
  refine ⟨?_, fun δ => transpose_mul_rotGL2_mul (dihedralTwoRep K δ).1⟩
  let orthSub : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) :=
    { carrier := {g | g.1.transpose * g.1 = 1}
      mul_mem' := fun {a b} ha hb => by
        change (a.1 * b.1).transpose * (a.1 * b.1) = 1
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.1.transpose a.1 b.1]
        rw [ha, one_mul, hb]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        change a⁻¹.1.transpose * a⁻¹.1 = 1
        have htr : a⁻¹.1.transpose * a.1.transpose = 1 := by
          rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        calc
          a⁻¹.1.transpose * a⁻¹.1 = a⁻¹.1.transpose * (a.1.transpose * a.1) * a⁻¹.1 := by
            rw [ha, mul_one]
          _ = 1 := by
            simp only [Matrix.mul_assoc]
            rw [Units.mul_inv, mul_one, htr] }
  have hle : dihedralSubgroup K ≤ orthSub := by
    rw [dihedralSubgroup, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · change (reflGL2 K).1.transpose * (reflGL2 K).1 = 1
      rw [← glTranspose_val, (reflGL2_sq_and_transpose K).2, ← Units.val_mul]
      rw [(reflGL2_sq_and_transpose K).1, Units.val_one]
    · change (rotGL2 K).1.transpose * (rotGL2 K).1 = 1
      rw [rotGL2_val, transpose_fin2_eq, mul_fin2_eq]
      exact matrix_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro δ
  change (δ.1).1.transpose * 1 * (δ.1).1 = (1 : K) • 1
  rw [mul_one, one_smul]
  exact hle δ.2

/-! ### Section 4: Index-Two Extensions `(Γ, ε, c)`, Conjugation `τ_c`, and Schur Constant `κ` -/

private lemma mul_zmod2_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  fin_cases z
  · decide
  · decide

private lemma mul_zmod2_cases (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

section IndexTwoExtension

variable {Γ : Type*} [Group Γ] (ε : Γ →* Multiplicative (ZMod 2))

/-- Given `ε : Γ →* Multiplicative (ZMod 2)` and `c : Γ`, `sqElem ε c := ⟨c ^ 2, ...⟩ ∈ ε.ker`. -/
def sqElem (c : Γ) : ε.ker :=
  ⟨c ^ 2, by
    rw [MonoidHom.mem_ker, map_pow]
    exact mul_zmod2_sq_eq_one (ε c)⟩

/-- Coercion of `sqElem ε c` to `Γ` is `c ^ 2`. -/
theorem sqElem_coe (c : Γ) : ((sqElem ε c : ε.ker) : Γ) = c ^ 2 := rfl

/-- `sqElem ε c = 1` in `ε.ker` if and only if `c ^ 2 = 1` in `Γ`. -/
theorem sqElem_eq_one_iff (c : Γ) : sqElem ε c = 1 ↔ c ^ 2 = 1 :=
  ⟨congr_arg Subtype.val, fun h => Subtype.ext h⟩

/-- Normal subgroup conjugation `τ_c(δ) := ⟨c * δ * c⁻¹, ...⟩` on `Δ := ε.ker`. -/
def conjAut (c : Γ) : MulAut ε.ker where
  toFun δ := ⟨c * (δ : Γ) * c⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp δ.2]
    group⟩
  invFun δ := ⟨c⁻¹ * (δ : Γ) * c, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp δ.2]
    group⟩
  left_inv δ := Subtype.ext (by
    change c⁻¹ * (c * (δ : Γ) * c⁻¹) * c = (δ : Γ)
    group)
  right_inv δ := Subtype.ext (by
    change c * (c⁻¹ * (δ : Γ) * c) * c⁻¹ = (δ : Γ)
    group)
  map_mul' δ₁ δ₂ := Subtype.ext (by
    change c * ((δ₁ : Γ) * (δ₂ : Γ)) * c⁻¹ = (c * (δ₁ : Γ) * c⁻¹) * (c * (δ₂ : Γ) * c⁻¹)
    group)

/-- Underlying element of `conjAut ε c δ` in `Γ` is `c * δ * c⁻¹`. -/
theorem conjAut_coe (c : Γ) (δ : ε.ker) : ((conjAut ε c δ : ε.ker) : Γ) = c * (δ : Γ) * c⁻¹ := rfl

/-- Iterating `conjAut ε c` twice equals inner conjugation in `ε.ker` by `sqElem ε c`. -/
theorem conjAut_conjAut (c : Γ) (δ : ε.ker) :
    conjAut ε c (conjAut ε c δ) = sqElem ε c * δ * (sqElem ε c)⁻¹ := by
  apply Subtype.ext
  simp only [conjAut_coe, Subgroup.coe_mul, Subgroup.coe_inv, sqElem_coe, sq]
  group

/-- `conjAut ε c` fixes `sqElem ε c` (`c * c ^ 2 * c⁻¹ = c ^ 2`). -/
theorem conjAut_sqElem (c : Γ) : conjAut ε c (sqElem ε c) = sqElem ε c := by
  apply Subtype.ext
  simp only [conjAut_coe, sqElem_coe]
  group

/-- When `c ^ 2 = 1`, `conjAut ε c` is an involution on `ε.ker`. -/
theorem conjAut_involutive_of_sq_eq_one {c : Γ} (hc_sq : c ^ 2 = 1) (δ : ε.ker) :
    conjAut ε c (conjAut ε c δ) = δ := by
  rw [conjAut_conjAut, (sqElem_eq_one_iff ε c).mpr hc_sq]
  group

/-- When `ε c = Multiplicative.ofAdd 1`, `c ∉ ε.ker` and `Γ = Δ ⊔ c Δ`. -/
theorem coset_dichotomy_of_eq_ofAdd_one {c : Γ} (hc : ε c = Multiplicative.ofAdd 1) :
    c ∉ ε.ker ∧ ∀ g : Γ, g ∈ ε.ker ∨ c⁻¹ * g ∈ ε.ker := by
  refine ⟨fun hmem => ?_, fun g => ?_⟩
  · rw [MonoidHom.mem_ker, hc] at hmem
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hmem
  · rcases mul_zmod2_cases (ε g) with hg0 | hg1
    · exact Or.inl (MonoidHom.mem_ker.mpr hg0)
    · right
      rw [MonoidHom.mem_ker, map_mul, map_inv, hc, hg1, inv_mul_cancel]

/-- Any character `μ : ε.ker →* Kˣ` extending to `μ_ext : Γ →* Kˣ` is `conjAut ε c`-invariant
and satisfies `μ (sqElem ε c) = (μ_ext c) ^ 2`. -/
theorem mu_conjAut_eq_of_extends (c : Γ) {K : Type*} [Field K] {μ : ε.ker →* Kˣ}
    (μ_ext : Γ →* Kˣ) (hext : ∀ δ : ε.ker, μ δ = μ_ext (δ : Γ)) :
    (∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ) ∧ μ (sqElem ε c) = (μ_ext c) ^ 2 := by
  refine ⟨fun δ => ?_, by rw [hext (sqElem ε c), sqElem_coe, map_pow]⟩
  rw [hext (conjAut ε c δ), hext δ, conjAut_coe, map_mul, map_mul, map_inv]
  rw [mul_comm (μ_ext c) (μ_ext (δ : Γ)), mul_assoc, mul_inv_cancel, mul_one]

end IndexTwoExtension

section PolarizedSchur

variable {Γ : Type*} [Group Γ] (ε : Γ →* Multiplicative (ZMod 2)) (c : Γ)
variable {K : Type*} [Field K] {n : ℕ}

/-- Auxiliary dual intertwiner: `glTranspose (M * ρ (sqElem ε c))` satisfies the `(τ_c, μ)`
intertwining identity whenever `M` does and `μ` is `conjAut ε c`-invariant. -/
theorem intertwines_glTranspose_mul_sqElem
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K} (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    ∀ δ : ε.ker,
      (ρ δ).1.transpose * (glTranspose (M * ρ (sqElem ε c))).1 * (ρ (conjAut ε c δ)).1 =
        (μ δ : K) • (glTranspose (M * ρ (sqElem ε c))).1 := by
  intro δ
  let γ₀ := sqElem ε c
  have htr := congr_arg Matrix.transpose (hM (conjAut ε c δ))
  rw [Matrix.transpose_smul, hμ δ] at htr
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
  rw [conjAut_conjAut, map_mul, map_mul, map_inv] at htr
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc] at htr
  have hcancel : (ρ γ₀).1.transpose * (ρ γ₀)⁻¹.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  calc
    (ρ δ).1.transpose * (glTranspose (M * ρ γ₀)).1 * (ρ (conjAut ε c δ)).1
        = ((ρ γ₀).1.transpose * (ρ γ₀)⁻¹.1.transpose) * ((ρ δ).1.transpose *
            ((ρ γ₀).1.transpose * (M.1.transpose * (ρ (conjAut ε c δ)).1))) := by
          rw [hcancel, one_mul]
          simp [glTranspose_val, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (ρ γ₀).1.transpose * ((ρ γ₀)⁻¹.1.transpose * ((ρ δ).1.transpose *
          ((ρ γ₀).1.transpose * (M.1.transpose * (ρ (conjAut ε c δ)).1)))) := by
          simp [Matrix.mul_assoc]
    _ = (μ δ : K) • (glTranspose (M * ρ γ₀)).1 := by
          rw [htr, Matrix.mul_smul, glTranspose_val, Units.val_mul, Matrix.transpose_mul]

/-- Evaluating `hM` at `(sqElem ε c)⁻¹` relates `glTranspose M * (ρ (sqElem ε c))⁻¹` to
`glTranspose (M * ρ (sqElem ε c))` by the unit scalar `μ ((sqElem ε c)⁻¹)`. -/
theorem glTranspose_mul_sqElem_inv_eq_scaleGL
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K}
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    glTranspose M * (ρ (sqElem ε c))⁻¹ =
      scaleGL (μ (sqElem ε c)⁻¹) (glTranspose (M * ρ (sqElem ε c))) := by
  let γ₀ := sqElem ε c
  have hfix : conjAut ε c γ₀⁻¹ = γ₀⁻¹ := by rw [map_inv, conjAut_sqElem]
  have hγ := congr_arg Matrix.transpose (hM γ₀⁻¹)
  rw [hfix, map_inv, Matrix.transpose_smul] at hγ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at hγ
  have hcancel : (ρ γ₀).1.transpose * (ρ γ₀)⁻¹.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  apply Units.ext
  calc
    (glTranspose M * (ρ γ₀)⁻¹).1
        = ((ρ γ₀).1.transpose * (ρ γ₀)⁻¹.1.transpose) * (M.1.transpose * (ρ γ₀)⁻¹.1) := by
          rw [hcancel, one_mul]
          rfl
    _ = (ρ γ₀).1.transpose * ((ρ γ₀)⁻¹.1.transpose * (M.1.transpose * (ρ γ₀)⁻¹.1)) := by
          simp [Matrix.mul_assoc]
    _ = (scaleGL (μ γ₀⁻¹) (glTranspose (M * ρ γ₀))).1 := by
          rw [hγ, Matrix.mul_smul, scaleGL_val, glTranspose_val, Units.val_mul,
            Matrix.transpose_mul]

/-- **Dual Intertwiner Theorem**: `M' := glTranspose M * (ρ (sqElem ε c))⁻¹` satisfies the
exact same `(conjAut ε c, μ)`-intertwining identity for all `δ : ε.ker`. -/
theorem intertwines_glTranspose_mul_rho_sqElem_inv
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K} (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    ∀ δ : ε.ker,
      (ρ δ).1.transpose * (glTranspose M * (ρ (sqElem ε c))⁻¹).1 * (ρ (conjAut ε c δ)).1 =
        (μ δ : K) • (glTranspose M * (ρ (sqElem ε c))⁻¹).1 := by
  rw [glTranspose_mul_sqElem_inv_eq_scaleGL ε c hM]
  exact IsPolarizedIntertwiner.scaleGL
    (intertwines_glTranspose_mul_sqElem ε c hμ hM) (μ (sqElem ε c)⁻¹)

/-- **Existence and Uniqueness of the Schur Pairing Constant**: there exists a unique scalar
`κ : Kˣ` such that `M.1.transpose = (κ : K) • (M.1 * (ρ (sqElem ε c)).1)`. -/
theorem existsUnique_schur_constant
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K} (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    ∃! κ : Kˣ, M.1.transpose = (κ : K) • (M.1 * (ρ (sqElem ε c)).1) := by
  let γ₀ := sqElem ε c
  obtain ⟨κ, hκ, huniq⟩ := existsUnique_unit_smul_of_intertwines hρ (conjAut ε c) μ hM
    (intertwines_glTranspose_mul_rho_sqElem_inv ε c hμ hM)
  refine ⟨κ, ?_, fun κ' hκ' => huniq κ' ?_⟩
  · calc
      M.1.transpose = (glTranspose M * (ρ γ₀)⁻¹).1 * (ρ γ₀).1 := by
        rw [Units.val_mul, glTranspose_val, Matrix.mul_assoc, Units.inv_mul, mul_one]
      _ = (κ : K) • (M.1 * (ρ γ₀).1) := by rw [hκ, smul_mul_assoc]
  · calc
      (glTranspose M * (ρ γ₀)⁻¹).1 = ((κ' : K) • (M.1 * (ρ γ₀).1)) * (ρ γ₀)⁻¹.1 := by
        change M.1.transpose * (ρ γ₀)⁻¹.1 = _
        rw [hκ']
      _ = (κ' : K) • M.1 := by rw [smul_mul_assoc, Matrix.mul_assoc, Units.mul_inv, mul_one]

/-- Diagonal-entry unit extraction underlying `schurPairingConstant`. -/
theorem schur_entry_identities
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K} (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    let v := ((M * ρ (sqElem ε c)).inv * M.1.transpose) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩
    let w := ((glTranspose M).inv * (M * ρ (sqElem ε c)).val) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩
    (v * w = 1 ∧ w * v = 1) ∧ M.1.transpose = v • (M.1 * (ρ (sqElem ε c)).1) := by
  obtain ⟨κ, hκ, _⟩ := existsUnique_schur_constant ε c hρ hμ hM
  have hκ_val : M.1.transpose = (κ : K) • (M * ρ (sqElem ε c)).val := by rwa [Units.val_mul]
  have hv : ((M * ρ (sqElem ε c)).inv * M.1.transpose) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩ = (κ : K) := by
    rw [hκ_val, Matrix.mul_smul, (M * ρ (sqElem ε c)).inv_val, smul_one_entry_zero hρ.1]
  have hw : ((glTranspose M).inv * (M * ρ (sqElem ε c)).val) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩ =
      ((κ⁻¹ : Kˣ) : K) := by
    have h_inv_smul : (M * ρ (sqElem ε c)).val = ((κ⁻¹ : Kˣ) : K) • (glTranspose M).val := by
      calc
        (M * ρ (sqElem ε c)).val = ((κ⁻¹ : Kˣ) : K) • ((κ : K) • (M * ρ (sqElem ε c)).val) := by
          rw [smul_smul, Units.inv_mul, one_smul]
        _ = ((κ⁻¹ : Kˣ) : K) • (glTranspose M).val := by
          rw [← hκ_val]
          rfl
    rw [h_inv_smul, Matrix.mul_smul, (glTranspose M).inv_val, smul_one_entry_zero hρ.1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hv, hw, Units.mul_inv]
  · rw [hw, hv, Units.inv_mul]
  · rw [hv, ← hκ]

/-- The intrinsic **Schur pairing constant** `κ : Kˣ` satisfying
`M.1.transpose = (κ : K) • (M.1 * (ρ (sqElem ε c)).1)`. -/
def schurPairingConstant (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    Kˣ where
  val := ((M * ρ (sqElem ε c)).inv * M.1.transpose) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩
  inv := ((glTranspose M).inv * (M * ρ (sqElem ε c)).val) ⟨0, hρ.1⟩ ⟨0, hρ.1⟩
  val_inv := (schur_entry_identities ε c hρ hμ hM).1.1
  inv_val := (schur_entry_identities ε c hρ hμ hM).1.2

/-- Defining transpose identity of `schurPairingConstant`. -/
theorem schurPairingConstant_spec (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K)
    (μ : ε.ker →* Kˣ) (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    M.1.transpose =
      (schurPairingConstant ε c ρ μ M hρ hμ hM : K) • (M.1 * (ρ (sqElem ε c)).1) :=
  (schur_entry_identities ε c hρ hμ hM).2

/-- Uniqueness characterization of `schurPairingConstant`. -/
theorem eq_schurPairingConstant_of_transpose_eq
    {ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K} {μ : ε.ker →* Kˣ}
    {M : Matrix.GeneralLinearGroup (Fin n) K} (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1)
    {κ : Kˣ} (hκ : M.1.transpose = (κ : K) • (M.1 * (ρ (sqElem ε c)).1)) :
    κ = schurPairingConstant ε c ρ μ M hρ hμ hM := by
  obtain ⟨_, _, huniq⟩ := existsUnique_schur_constant ε c hρ hμ hM
  exact (huniq κ hκ).trans
    (huniq (schurPairingConstant ε c ρ μ M hρ hμ hM)
      (schurPairingConstant_spec ε c ρ μ M hρ hμ hM)).symm

/-- **Fundamental Quadratic Relation**: `κ ^ 2 * μ (sqElem ε c) = 1` in `Kˣ`. -/
theorem schurPairingConstant_sq_mul_mu_sqElem
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    schurPairingConstant ε c ρ μ M hρ hμ hM ^ 2 * μ (sqElem ε c) = 1 := by
  let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
  let γ₀ := sqElem ε c
  have hκ : M.1.transpose = (κ : K) • (M.1 * (ρ γ₀).1) :=
    schurPairingConstant_spec ε c ρ μ M hρ hμ hM
  have hγ : (ρ γ₀).1.transpose * M.1 * (ρ γ₀).1 = (μ γ₀ : K) • M.1 := by
    have h0 := hM γ₀
    rwa [conjAut_sqElem] at h0
  have h_double : M.1 = ((κ : K) ^ 2 * (μ γ₀ : K)) • M.1 := by
    calc
      M.1 = ((κ : K) • (M.1 * (ρ γ₀).1)).transpose := by rw [← hκ, Matrix.transpose_transpose]
      _ = (κ : K) • ((κ : K) • ((ρ γ₀).1.transpose * M.1 * (ρ γ₀).1)) := by
        rw [Matrix.transpose_smul, Matrix.transpose_mul, hκ, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((κ : K) ^ 2 * (μ γ₀ : K)) • M.1 := by rw [hγ, smul_smul, smul_smul, sq]
  have h_one : (1 : K) • (1 : Matrix (Fin n) (Fin n) K) =
      ((κ : K) ^ 2 * (μ γ₀ : K)) • (1 : Matrix (Fin n) (Fin n) K) := by
    calc
      (1 : K) • (1 : Matrix (Fin n) (Fin n) K) = M.1 * M⁻¹.1 := by rw [one_smul, Units.mul_inv]
      _ = (((κ : K) ^ 2 * (μ γ₀ : K)) • M.1) * M⁻¹.1 := by nth_rw 1 [h_double]
      _ = ((κ : K) ^ 2 * (μ γ₀ : K)) • (1 : Matrix (Fin n) (Fin n) K) := by
        rw [smul_mul_assoc, Units.mul_inv]
  exact Units.ext (by simpa [κ, γ₀] using (gl_entry_eq_of_smul_one hρ.1 h_one).symm)

/-- **Extended Character Sign Dichotomy**: when `μ` extends to `μ_ext : Γ →* Kˣ`, we have
`(κ * μ_ext c) ^ 2 = 1`, hence `κ = (μ_ext c)⁻¹ ∨ κ = -(μ_ext c)⁻¹`. -/
theorem schurPairingConstant_eq_inv_or_neg_inv_of_extends
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ) (μ_ext : Γ →* Kˣ)
    (hext : ∀ δ : ε.ker, μ δ = μ_ext (δ : Γ)) (M : Matrix.GeneralLinearGroup (Fin n) K)
    (hρ : IsSchurIrreducible ρ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    let hμ := (mu_conjAut_eq_of_extends ε c μ_ext hext).1
    let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
    (κ * μ_ext c) ^ 2 = 1 ∧ (κ = (μ_ext c)⁻¹ ∨ κ = -(μ_ext c)⁻¹) := by
  have h_ext_pair := mu_conjAut_eq_of_extends ε c μ_ext hext
  let κ := schurPairingConstant ε c ρ μ M hρ h_ext_pair.1 hM
  have hsq : (κ * μ_ext c) ^ 2 = 1 := by
    rw [mul_pow, ← h_ext_pair.2]
    exact schurPairingConstant_sq_mul_mu_sqElem ε c ρ μ M hρ h_ext_pair.1 hM
  refine ⟨hsq, ?_⟩
  have hsq_val : ((κ * μ_ext c : Kˣ) : K) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  rcases sq_eq_one_iff.mp hsq_val with hpos | hneg
  · exact Or.inl (eq_inv_of_mul_eq_one_left (Units.ext hpos))
  · right
    have hu : κ * μ_ext c = -1 := Units.ext hneg
    calc
      κ = (κ * μ_ext c) * (μ_ext c)⁻¹ := by group
      _ = -(μ_ext c)⁻¹ := by rw [hu, neg_one_mul]

/-- **Scalar Independence of `schurPairingConstant`**: `scaleGL c₀ M` (`c₀ • M`) gives `κ`. -/
@[simp]
theorem schurPairingConstant_scaleGL
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (c₀ : Kˣ) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    schurPairingConstant ε c ρ μ (scaleGL c₀ M) hρ hμ (IsPolarizedIntertwiner.scaleGL hM c₀) =
      schurPairingConstant ε c ρ μ M hρ hμ hM := by
  symm
  apply eq_schurPairingConstant_of_transpose_eq ε c hρ hμ (IsPolarizedIntertwiner.scaleGL hM c₀)
  rw [scaleGL_val, Matrix.transpose_smul, schurPairingConstant_spec ε c ρ μ M hρ hμ hM]
  rw [smul_comm, smul_mul_assoc]

/-- **Complete Intertwiner Independence**: any two intertwining matrices `M₁, M₂ ∈ GL_n(K)` for
the same `(ε, c, ρ, μ)` produce identical `schurPairingConstant` values. -/
theorem schurPairingConstant_eq_of_intertwines
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM₁ : ∀ δ : ε.ker, (ρ δ).1.transpose * M₁.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M₁.1)
    (hM₂ : ∀ δ : ε.ker, (ρ δ).1.transpose * M₂.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M₂.1) :
    schurPairingConstant ε c ρ μ M₁ hρ hμ hM₁ =
      schurPairingConstant ε c ρ μ M₂ hρ hμ hM₂ := by
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_unit_smul_of_intertwines hρ (conjAut ε c) μ hM₁ hM₂
  have hM₂_eq : M₂ = scaleGL c₀ M₁ := Units.ext (by rw [scaleGL_val, hc₀])
  subst hM₂_eq
  exact (schurPairingConstant_scaleGL ε c ρ μ M₁ c₀ hρ hμ hM₁).symm

/-- **Change-of-Basis Invariance of `schurPairingConstant`** along `conjPairing P M`. -/
theorem schurPairingConstant_conjPairing
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M P : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    schurPairingConstant ε c (conjRep P ρ) μ (conjPairing P M)
      (hρ.conjRep P) hμ (intertwines_conjPairing hM P) =
      schurPairingConstant ε c ρ μ M hρ hμ hM := by
  symm
  apply eq_schurPairingConstant_of_transpose_eq ε c (hρ.conjRep P) hμ (intertwines_conjPairing hM P)
  let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
  have hκ : M.1.transpose = (κ : K) • (M.1 * (ρ (sqElem ε c)).1) :=
    schurPairingConstant_spec ε c ρ μ M hρ hμ hM
  calc
    (conjPairing P M).1.transpose
        = P⁻¹.1.transpose * ((κ : K) • (M.1 * (ρ (sqElem ε c)).1)) * P⁻¹.1 := by
          simp [conjPairing_val, Matrix.transpose_mul, Matrix.mul_assoc, hκ]
    _ = (κ : K) • (P⁻¹.1.transpose * M.1 * (P⁻¹.1 * P.1) * (ρ (sqElem ε c)).1 * P⁻¹.1) := by
          rw [Units.inv_mul, Matrix.mul_smul, smul_mul_assoc]
          simp [Matrix.mul_assoc]
    _ = (κ : K) • ((conjPairing P M).1 * (conjRep P ρ (sqElem ε c)).1) := by
          simp [conjPairing_val, conjRep_val, Matrix.mul_assoc]

/-- **Universal Change-of-Basis Invariance**: for any `P ∈ GL_n(K)` and *any* intertwining
matrix `M'` of `conjRep P ρ`, `schurPairingConstant` agrees with that of `ρ` and `M`. -/
theorem schurPairingConstant_conjRep_eq
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (P M M' : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1)
    (hM' : ∀ δ : ε.ker,
      (conjRep P ρ δ).1.transpose * M'.1 * (conjRep P ρ (conjAut ε c δ)).1 = (μ δ : K) • M'.1) :
    schurPairingConstant ε c (conjRep P ρ) μ M' (hρ.conjRep P) hμ hM' =
      schurPairingConstant ε c ρ μ M hρ hμ hM := by
  rw [schurPairingConstant_eq_of_intertwines ε c (conjRep P ρ) μ M' (conjPairing P M)
    (hρ.conjRep P) hμ hM' (intertwines_conjPairing hM P)]
  exact schurPairingConstant_conjPairing ε c ρ μ M P hρ hμ hM

end PolarizedSchur

/-! ### Section 5: The Involution Sign Dichotomy ($c^2 = 1$) and Forced Symplectic Parity -/

section InvolutionDichotomy

variable {Γ : Type*} [Group Γ] (ε : Γ →* Multiplicative (ZMod 2)) {c : Γ}
variable {K : Type*} [Field K] {n : ℕ}

/-- When `c ^ 2 = 1`, `schurPairingConstant` satisfies `κ = 1 ∨ κ = -1` and
`M.1.transpose = (κ : K) • M.1` over an arbitrary field `K`. -/
theorem schurPairingConstant_eq_one_or_neg_one_of_sq_eq_one (hc_sq : c ^ 2 = 1)
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
    (κ = 1 ∨ κ = -1) ∧ M.1.transpose = (κ : K) • M.1 := by
  let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
  have hγ : sqElem ε c = 1 := (sqElem_eq_one_iff ε c).mpr hc_sq
  have hsq : κ ^ 2 = 1 := by
    have hrel := schurPairingConstant_sq_mul_mu_sqElem ε c ρ μ M hρ hμ hM
    rwa [hγ, map_one, mul_one] at hrel
  have htr : M.1.transpose = (κ : K) • M.1 := by
    have hspec := schurPairingConstant_spec ε c ρ μ M hρ hμ hM
    rwa [hγ, map_one, Units.val_one, mul_one] at hspec
  refine ⟨?_, htr⟩
  have hsq_val : (κ : K) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  rcases sq_eq_one_iff.mp hsq_val with hpos | hneg
  · exact Or.inl (Units.ext hpos)
  · exact Or.inr (Units.ext hneg)

/-- Over any field `K` with `(2 : K) ≠ 0`, an invertible skew-symmetric matrix `M ∈ GL_n(K)`
(`M.1.transpose = -M.1`) is alternating (`∀ i, M.1 i i = 0`) and forces `Even n` (`¬ Odd n`). -/
theorem even_dim_of_skewSymmetric_gl (h2 : (2 : K) ≠ 0)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hskew : M.1.transpose = -M.1) :
    (∀ i : Fin n, M.1 i i = 0) ∧ Even n ∧ ¬ Odd n := by
  have halt : ∀ i : Fin n, M.1 i i = 0 := by
    intro i
    have hi := congr_fun (congr_fun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    exact (mul_eq_zero.mp (show (2 : K) * M.1 i i = 0 by linear_combination hi)).resolve_left h2
  have hdet_eq : M.1.det = (-1 : K) ^ n * M.1.det := by
    calc
      M.1.det = ((-1 : K) • M.1).det := by rw [← Matrix.det_transpose, hskew, neg_one_smul]
      _ = (-1 : K) ^ n * M.1.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have hpow : (-1 : K) ^ n = 1 := by
    apply mul_right_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero M)
    rw [one_mul]
    exact hdet_eq.symm
  have hnot_odd : ¬ Odd n := fun hodd => h2 (by
    rw [hodd.neg_one_pow] at hpow
    linear_combination -hpow)
  exact ⟨halt, Nat.not_odd_iff_even.mp hnot_odd, hnot_odd⟩

/-- In the involution case `c ^ 2 = 1` with `(2 : K) ≠ 0`, `schurPairingConstant = -1` forces
`M.1.transpose = -M.1`, `∀ i, M.1 i i = 0`, `Even n`, and `¬ Odd n`. -/
theorem even_dim_of_symplectic_sign (hc_sq : c ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1)
    (hsymp : schurPairingConstant ε c ρ μ M hρ hμ hM = -1) :
    M.1.transpose = -M.1 ∧ (∀ i : Fin n, M.1 i i = 0) ∧ Even n ∧ ¬ Odd n := by
  have htr := (schurPairingConstant_eq_one_or_neg_one_of_sq_eq_one ε hc_sq ρ μ M hρ hμ hM).2
  rw [hsymp, Units.val_neg, Units.val_one, neg_one_smul] at htr
  obtain ⟨halt, heven, hnot_odd⟩ := even_dim_of_skewSymmetric_gl h2 M htr
  exact ⟨htr, halt, heven, hnot_odd⟩

/-- **Exact Exclusive Involution Sign Dichotomy** (BLGGT §2.1 & CHT Lemma 2.1.1): when
`c ^ 2 = 1` and `(2 : K) ≠ 0`, `κ := schurPairingConstant ...` satisfies either:
* **Orthogonal Sign (`κ = 1`)**: `M.1.transpose = M.1` (CHT multiplier `−κ = −1`), or
* **Symplectic Sign (`κ = -1`)**: `M.1.transpose = -M.1` (CHT multiplier `−κ = 1`) and `Even n`. -/
theorem involution_sign_dichotomy (hc_sq : c ^ 2 = 1) (h2 : (2 : K) ≠ 0)
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
    (κ = 1 ∧ M.1.transpose = M.1 ∧ -κ = -1 ∧ κ ≠ -1 ∧ M.1.transpose ≠ -M.1) ∨
      (κ = -1 ∧ M.1.transpose = -M.1 ∧ -κ = 1 ∧ Even n ∧ κ ≠ 1 ∧ M.1.transpose ≠ M.1) := by
  let κ := schurPairingConstant ε c ρ μ M hρ hμ hM
  have h1_ne_neg1 : (1 : Kˣ) ≠ -1 := fun heq => h2 (by
    have hval : (1 : K) = -1 := by simpa using congr_arg Units.val heq
    linear_combination hval)
  have hsym_ne_skew : ¬ (M.1.transpose = M.1 ∧ M.1.transpose = -M.1) := by
    rintro ⟨hsym, hskew⟩
    have heq : M.1 = -M.1 := hsym.symm.trans hskew
    refine gl_val_ne_zero hρ.1 M (Matrix.ext fun i j => ?_)
    have hij := congr_fun (congr_fun heq i) j
    simp only [Matrix.neg_apply] at hij
    exact (mul_eq_zero.mp (show (2 : K) * M.1 i j = 0 by linear_combination hij)).resolve_left h2
  obtain ⟨hor, htr⟩ := schurPairingConstant_eq_one_or_neg_one_of_sq_eq_one ε hc_sq ρ μ M hρ hμ hM
  rcases hor with hpos | hneg
  · left
    have hsym : M.1.transpose = M.1 := by simpa [κ, hpos] using htr
    refine ⟨hpos, hsym, by rw [hpos], ?_, fun hskew => hsym_ne_skew ⟨hsym, hskew⟩⟩
    rw [hpos]
    exact h1_ne_neg1
  · right
    obtain ⟨hskew, _, heven, _⟩ := even_dim_of_symplectic_sign ε hc_sq h2 ρ μ M hρ hμ hM hneg
    refine ⟨hneg, hskew, by rw [hneg, neg_neg], heven, ?_, fun hsym => hsym_ne_skew ⟨hsym, hskew⟩⟩
    rw [hneg]
    exact h1_ne_neg1.symm

/-- **Odd Dimension Forces Orthogonal Sign**: when `c ^ 2 = 1`, `(2 : K) ≠ 0`, and `Odd n`,
every polarized Schur-irreducible representation has orthogonal sign `κ = 1`. -/
theorem odd_dim_forces_orthogonal_sign (hc_sq : c ^ 2 = 1) (h2 : (2 : K) ≠ 0) (hodd : Odd n)
    (ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin n) K) (μ : ε.ker →* Kˣ)
    (M : Matrix.GeneralLinearGroup (Fin n) K) (hρ : IsSchurIrreducible ρ)
    (hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ)
    (hM : ∀ δ : ε.ker, (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 = (μ δ : K) • M.1) :
    schurPairingConstant ε c ρ μ M hρ hμ hM = 1 ∧ M.1.transpose = M.1 := by
  rcases involution_sign_dichotomy ε hc_sq h2 ρ μ M hρ hμ hM with horth | hsymp
  · exact ⟨horth.1, horth.2.1⟩
  · exact False.elim ((Nat.not_even_iff_odd.mpr hodd) hsymp.2.2.2.1)

end InvolutionDichotomy

/-! ### Section 6: Concrete Sign Realizations and Sharpness of All Three Hypotheses -/

private lemma prod_snd_sqElem_eq_one {H : Type*} [Group H] :
    sqElem (MonoidHom.snd H (Multiplicative (ZMod 2))) (1, Multiplicative.ofAdd 1) = 1 :=
  Subtype.ext (Prod.ext (one_pow 2) (mul_zmod2_sq_eq_one (Multiplicative.ofAdd 1)))

/-- Standard skew-symmetric matrix `![![0, 1], ![-1, 0]]` in `GL_2(K)`. -/
def symplecticPosGL2 (K : Type*) [Field K] : Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : K), 1], ![-1, 0]])
    (by simp [Matrix.det_fin_two_of])

/-- `symplecticPosGL2 K` is skew-symmetric and inverse to `rotGL2 K`. -/
theorem symplecticPosGL2_props (K : Type*) [Field K] :
    (symplecticPosGL2 K).1.transpose = -(symplecticPosGL2 K).1 ∧
      symplecticPosGL2 K * rotGL2 K = 1 := by
  refine ⟨?_, Units.ext ?_⟩
  · change (Matrix.of ![![(0 : K), 1], ![-1, 0]]).transpose = -Matrix.of ![![(0 : K), 1], ![-1, 0]]
    rw [transpose_fin2_eq]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  · change Matrix.of ![![(0 : K), 1], ![-1, 0]] * Matrix.of ![![(0 : K), -1], ![1, 0]] = 1
    rw [mul_fin2_eq]
    exact matrix_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `0`-hypothesis producer for `symplecticPosGL2 ℚ`. -/
theorem symplecticPosGL2_rat_mul_eq_one : symplecticPosGL2 ℚ * rotGL2 ℚ = 1 :=
  (symplecticPosGL2_props ℚ).2

/-- Concrete `0`-hypothesis `IsSchurIrreducible` producer for `dihedralTwoRep ℚ`. -/
theorem isSchurIrreducible_dihedralTwoRep_rat : IsSchurIrreducible (dihedralTwoRep ℚ) :=
  (isSchurIrreducible_dihedralTwoRep (by norm_num : (2 : ℚ) ≠ 0)).1

/-- Concrete `0`-hypothesis `IsPolarizedIntertwiner` producer for `dihedralTwoRep ℚ`. -/
theorem isPolarizedIntertwiner_dihedralTwoRep_rat :
    IsPolarizedIntertwiner (dihedralTwoRep ℚ) 1 1 1 ∧
      IsPolarizedIntertwiner (dihedralTwoRep ℚ) 1
        (Matrix.GeneralLinearGroup.det.comp (dihedralTwoRep ℚ)) (rotGL2 ℚ) :=
  isPolarizedIntertwiner_dihedralTwoRep ℚ

/-- First concrete `0`-hypothesis producers for `conjRep`, `twistRep`, `glTranspose`, `scaleGL`,
`conjPairing`, `reflGL2`, `rotGL2`, and `dihedralSubgroup` over `ℚ`. -/
theorem concrete_producers_one_rat :
    IsSchurIrreducible (conjRep (rotGL2 ℚ) (dihedralTwoRep ℚ)) ∧
      IsSchurIrreducible
        (twistRep (Matrix.GeneralLinearGroup.det.comp (dihedralTwoRep ℚ)) (dihedralTwoRep ℚ)) ∧
      glTranspose (rotGL2 ℚ) = scaleGL (-1 : ℚˣ) (rotGL2 ℚ) ∧
      conjPairing (reflGL2 ℚ) (rotGL2 ℚ) = scaleGL (-1 : ℚˣ) (rotGL2 ℚ) ∧
      reflGL2 ℚ ∈ dihedralSubgroup ℚ := by
  refine ⟨isSchurIrreducible_dihedralTwoRep_rat.conjRep _,
    isSchurIrreducible_dihedralTwoRep_rat.twistRep _, Units.ext ?_, Units.ext ?_,
    (gens_mem_dihedralSubgroup ℚ).1⟩
  · rw [glTranspose_val, scaleGL_val, Units.val_neg, Units.val_one, neg_one_smul]
    exact (rotGL2_transpose_and_dets ℚ).1
  · have hinv : (reflGL2 ℚ)⁻¹ = reflGL2 ℚ :=
      inv_eq_of_mul_eq_one_right (reflGL2_sq_and_transpose ℚ).1
    rw [conjPairing_val, hinv, scaleGL_val, Units.val_neg, Units.val_one, neg_one_smul]
    rw [reflGL2_val, rotGL2_val, transpose_fin2_eq, mul_fin2_eq, mul_fin2_eq]
    exact matrix_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Second concrete `0`-hypothesis producers for `conjRep`, `twistRep`, `glTranspose`, `scaleGL`,
`conjPairing`, `reflGL2`, `rotGL2`, and `dihedralSubgroup` over `ℚ`. -/
theorem concrete_producers_two_rat :
    IsSchurIrreducible (conjRep (reflGL2 ℚ) (dihedralTwoRep ℚ)) ∧
      IsSchurIrreducible (twistRep (1 : dihedralSubgroup ℚ →* ℚˣ) (dihedralTwoRep ℚ)) ∧
      glTranspose (reflGL2 ℚ) = scaleGL (1 : ℚˣ) (reflGL2 ℚ) ∧
      conjPairing (rotGL2 ℚ) (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) = 1 ∧
      rotGL2 ℚ ∈ dihedralSubgroup ℚ := by
  refine ⟨isSchurIrreducible_dihedralTwoRep_rat.conjRep _,
    isSchurIrreducible_dihedralTwoRep_rat.twistRep _, ?_, Units.ext ?_,
    (gens_mem_dihedralSubgroup ℚ).2⟩
  · rw [scaleGL_one]
    exact (reflGL2_sq_and_transpose ℚ).2
  · have hinv : (rotGL2 ℚ)⁻¹.1 = Matrix.of ![![(0 : ℚ), 1], ![-1, 0]] :=
      congr_arg Units.val (inv_eq_of_mul_eq_one_left (symplecticPosGL2_props ℚ).2)
    rw [conjPairing_val, Units.val_one, mul_one, hinv, transpose_fin2_eq, mul_fin2_eq]
    exact matrix_fin2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Concrete Orthogonal Sign Realization (`κ = +1`)**: on the product extension
`dihedralSubgroup ℚ × Multiplicative (ZMod 2)` at `c = (1, ofAdd 1)` (`c ^ 2 = 1`), the
irreducible dihedral representation with `M = 1` has `schurPairingConstant = 1`. -/
theorem schurPairingConstant_dihedral_orth_rat :
    let ε := MonoidHom.snd (dihedralSubgroup ℚ) (Multiplicative (ZMod 2))
    let c : dihedralSubgroup ℚ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    let π := (MonoidHom.fst (dihedralSubgroup ℚ) (Multiplicative (ZMod 2))).comp ε.ker.subtype
    let ρ := (dihedralTwoRep ℚ).comp π
    have hρ : IsSchurIrreducible ρ :=
      isSchurIrreducible_dihedralTwoRep_rat.comp_of_surjective (fun h => ⟨⟨(h, 1), rfl⟩, rfl⟩)
    have hM : ∀ δ : ε.ker,
        (ρ δ).1.transpose * (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).1 * (ρ (conjAut ε c δ)).1 =
          ((1 : ε.ker →* ℚˣ) δ : ℚ) • (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).1 := fun δ => by
      have hπ : π (conjAut ε c δ) = π δ := by
        change (1 : dihedralSubgroup ℚ) * δ.1.1 * 1⁻¹ = δ.1.1
        group
      simpa [ρ, hπ] using (isPolarizedIntertwiner_dihedralTwoRep ℚ).1 (π δ)
    schurPairingConstant ε c ρ 1 1 hρ (fun _ => rfl) hM = 1 := by
  dsimp only
  symm
  apply eq_schurPairingConstant_of_transpose_eq
  rw [prod_snd_sqElem_eq_one, map_one]
  simp

/-- **Concrete Symplectic Sign Realization (`κ = -1`, `Even 2`)**: on the product extension
`dihedralSubgroup ℚ × Multiplicative (ZMod 2)` at `c = (1, ofAdd 1)` (`c ^ 2 = 1`), the
irreducible dihedral representation with `M = rotGL2 ℚ` and multiplier `det ∘ ρ` has
`schurPairingConstant = -1`. -/
theorem schurPairingConstant_dihedral_symp_rat :
    let ε := MonoidHom.snd (dihedralSubgroup ℚ) (Multiplicative (ZMod 2))
    let c : dihedralSubgroup ℚ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    let π := (MonoidHom.fst (dihedralSubgroup ℚ) (Multiplicative (ZMod 2))).comp ε.ker.subtype
    let ρ := (dihedralTwoRep ℚ).comp π
    let μ := Matrix.GeneralLinearGroup.det.comp ρ
    have hρ : IsSchurIrreducible ρ :=
      isSchurIrreducible_dihedralTwoRep_rat.comp_of_surjective (fun h => ⟨⟨(h, 1), rfl⟩, rfl⟩)
    have hμ : ∀ δ : ε.ker, μ (conjAut ε c δ) = μ δ := fun δ => by
      have hπ : π (conjAut ε c δ) = π δ := by
        change (1 : dihedralSubgroup ℚ) * δ.1.1 * 1⁻¹ = δ.1.1
        group
      simp [μ, ρ, hπ]
    have hM : ∀ δ : ε.ker,
        (ρ δ).1.transpose * (rotGL2 ℚ).1 * (ρ (conjAut ε c δ)).1 = (μ δ : ℚ) • (rotGL2 ℚ).1 :=
      fun δ => by
        have hπ : π (conjAut ε c δ) = π δ := by
          change (1 : dihedralSubgroup ℚ) * δ.1.1 * 1⁻¹ = δ.1.1
          group
        simpa [ρ, μ, hπ] using (isPolarizedIntertwiner_dihedralTwoRep ℚ).2 (π δ)
    schurPairingConstant ε c ρ μ (rotGL2 ℚ) hρ hμ hM = -1 := by
  dsimp only
  symm
  apply eq_schurPairingConstant_of_transpose_eq
  rw [prod_snd_sqElem_eq_one, map_one, Units.val_one, mul_one, Units.val_neg, Units.val_one]
  rw [neg_one_smul]
  exact (rotGL2_transpose_and_dets ℚ).1

/-- **Irreducibility Sharpness (`not_unique_sign_of_reducible`)**: on the reducible
two-dimensional trivial representation `ρ = 1 : ε.ker →* GL_2(ℚ)` (`c ^ 2 = 1`, `μ = 1`),
*both* symmetric `M_+ = 1` (`M_+ᵀ = +M_+`) and skew-symmetric `M_- = ![![0, 1], ![-1, 0]]`
(`M_-ᵀ = -M_-`) are invertible intertwiners, and no scalar `c₀ : ℚˣ` relates `M_-` to `M_+`. -/
theorem not_unique_sign_of_reducible :
    let ε := MonoidHom.id (Multiplicative (ZMod 2))
    let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    let ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin 2) ℚ := 1
    let M_pos : Matrix.GeneralLinearGroup (Fin 2) ℚ := 1
    let M_neg : Matrix.GeneralLinearGroup (Fin 2) ℚ := symplecticPosGL2 ℚ
    IsPolarizedIntertwiner ρ (conjAut ε c) 1 M_pos ∧ M_pos.1.transpose = M_pos.1 ∧
      IsPolarizedIntertwiner ρ (conjAut ε c) 1 M_neg ∧ M_neg.1.transpose = -M_neg.1 ∧
      M_neg.1 = Matrix.of ![![(0 : ℚ), 1], ![-1, 0]] ∧ ¬ IsSchurIrreducible ρ ∧
      ¬ ∃ c₀ : ℚˣ, M_neg.1 = (c₀ : ℚ) • M_pos.1 := by
  refine ⟨fun _ => ?_, Matrix.transpose_one, fun _ => ?_, (symplecticPosGL2_props ℚ).1, rfl,
    fun h_irr => ?_, ?_⟩
  · change (1 : Matrix (Fin 2) (Fin 2) ℚ).transpose * 1 * 1 = (1 : ℚ) • 1
    rw [Matrix.transpose_one, mul_one, mul_one, one_smul]
  · change (1 : Matrix (Fin 2) (Fin 2) ℚ).transpose * (symplecticPosGL2 ℚ).1 * 1 =
      (1 : ℚ) • (symplecticPosGL2 ℚ).1
    rw [Matrix.transpose_one, one_mul, mul_one, one_smul]
  · let P₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
    have hcomm : ∀ δ : (MonoidHom.id (Multiplicative (ZMod 2))).ker,
        P₀ * ((1 : (MonoidHom.id (Multiplicative (ZMod 2))).ker →*
          Matrix.GeneralLinearGroup (Fin 2) ℚ) δ).1 =
        ((1 : (MonoidHom.id (Multiplicative (ZMod 2))).ker →*
          Matrix.GeneralLinearGroup (Fin 2) ℚ) δ).1 * P₀ := fun _ => by
      change P₀ * 1 = 1 * P₀
      rw [mul_one, one_mul]
    obtain ⟨q, hq⟩ := h_irr.eq_scalar_of_commute hcomm
    have h00 := congr_fun (congr_fun hq 0) 0
    have h11 := congr_fun (congr_fun hq 1) 1
    simp only [P₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00 h11
    linarith
  · rintro ⟨c₀, hc₀⟩
    have h01 := congr_fun (congr_fun hc₀ 0) 1
    have hval : (symplecticPosGL2 ℚ).1 0 1 = 1 := rfl
    have hrhs : ((c₀ : ℚ) • (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).1) 0 1 = 0 := by simp
    rw [hval, hrhs] at h01
    exact one_ne_zero h01

/-- Surjective parity homomorphism `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`. -/
def zmod4ParityHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Odd coset generator `c = ofAdd 1` in `Multiplicative (ZMod 4)` with `c ^ 2 = ofAdd 2 ≠ 1`. -/
def zmod4GenElem : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1

/-- Zero-hypothesis evaluation of `sqElem` and `conjAut` on `(zmod4ParityHom, zmod4GenElem)`. -/
theorem zmod4_sqElem_and_conjAut :
    (sqElem zmod4ParityHom zmod4GenElem : Multiplicative (ZMod 4)) =
      Multiplicative.ofAdd 2 ∧ conjAut zmod4ParityHom zmod4GenElem = 1 := by
  refine ⟨by decide, MulEquiv.ext fun δ => Subtype.ext ?_⟩
  change zmod4GenElem * δ.1 * zmod4GenElem⁻¹ = δ.1
  rw [mul_comm zmod4GenElem δ.1, mul_assoc, mul_inv_cancel, mul_one]

/-- Zero-hypothesis evaluation of `sqElem` and `conjAut` on `Multiplicative (ZMod 2)`. -/
theorem zmod2_sqElem_and_conjAut :
    sqElem (MonoidHom.id (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1) = 1 ∧
      conjAut (MonoidHom.id (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1) = 1 := by
  refine ⟨by decide, MulEquiv.ext fun δ => Subtype.ext ?_⟩
  change Multiplicative.ofAdd (1 : ZMod 2) * δ.1 * (Multiplicative.ofAdd 1)⁻¹ = δ.1
  rw [show δ.1 = 1 from δ.2, mul_one, mul_inv_cancel]

/-- Non-trivial character representation of `Δ = zmod4ParityHom.ker = {0, 2}` over `ℚ`. -/
def zmod4NonInvolutiveRep : zmod4ParityHom.ker →* Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp
    { toFun := fun δ => if Multiplicative.toAdd (δ : Multiplicative (ZMod 4)) == 0 then 1 else -1
      map_one' := rfl
      map_mul' := fun δ₁ δ₂ => by
        let a₁ : ZMod 4 := Multiplicative.toAdd (δ₁ : Multiplicative (ZMod 4))
        let a₂ : ZMod 4 := Multiplicative.toAdd (δ₂ : Multiplicative (ZMod 4))
        have hker : ∀ x y : ZMod 4,
            (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) x = 0 →
            (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) y = 0 →
            (x + y == 0) = ((x == 0) == (y == 0)) := by decide
        have hb := hker a₁ a₂ (congr_arg Multiplicative.toAdd δ₁.2)
          (congr_arg Multiplicative.toAdd δ₂.2)
        change (if (a₁ + a₂ == 0) = true then (1 : ℚˣ) else -1) =
          (if (a₁ == 0) = true then 1 else -1) * (if (a₂ == 0) = true then 1 else -1)
        rw [hb]
        cases a₁ == 0
        · cases a₂ == 0
          · simp
          · simp
        · cases a₂ == 0
          · simp
          · simp }

/-- `zmod4NonInvolutiveRep` is Schur-irreducible. -/
theorem isSchurIrreducible_zmod4NonInvolutiveRep : IsSchurIrreducible zmod4NonInvolutiveRep :=
  isSchurIrreducible_dim_one zmod4NonInvolutiveRep

/-- `M = 1 ∈ GL_1(ℚ)` intertwines `zmod4NonInvolutiveRep` for `(conjAut ..., 1)`. -/
theorem isPolarizedIntertwiner_zmod4NonInvolutiveRep :
    IsPolarizedIntertwiner zmod4NonInvolutiveRep (conjAut zmod4ParityHom zmod4GenElem) 1 1 := by
  intro δ
  rw [zmod4_sqElem_and_conjAut.2, MulAut.one_apply]
  let u : ℚˣ := if Multiplicative.toAdd (δ : Multiplicative (ZMod 4)) == 0 then 1 else -1
  have hu_sq : u ^ 2 = 1 := by
    dsimp only [u]
    cases Multiplicative.toAdd (δ : Multiplicative (ZMod 4)) == 0
    · simp
    · simp
  have hval : (zmod4NonInvolutiveRep δ).1 = (u : ℚ) • 1 := by
    change (Matrix.GeneralLinearGroup.scalar (Fin 1) u).1 = (u : ℚ) • 1
    rw [Matrix.GeneralLinearGroup.coe_scalar, scalar_eq_smul_one]
  change (zmod4NonInvolutiveRep δ).1.transpose * 1 * (zmod4NonInvolutiveRep δ).1 = (1 : ℚ) • 1
  rw [hval, Matrix.transpose_smul, Matrix.transpose_one, mul_one, smul_mul_smul_comm, one_mul]
  rw [← sq, ← Units.val_pow_eq_pow_val, hu_sq, Units.val_one]

/-- **Involution Sharpness (`c ^ 2 ≠ 1`)**: on `Γ = Multiplicative (ZMod 4)`, `c = ofAdd 1`
(`c ^ 2 = ofAdd 2 ≠ 1`), `n = 1` (`Odd 1`), `ρ(ofAdd 2) = -1`, `M = 1` has `κ = -1`. -/
theorem non_involutive_odd_dim_neg_sign :
    zmod4ParityHom zmod4GenElem = Multiplicative.ofAdd 1 ∧ zmod4GenElem ^ 2 ≠ 1 ∧ Odd 1 ∧
      (zmod4NonInvolutiveRep (sqElem zmod4ParityHom zmod4GenElem)).1 = -1 ∧
      schurPairingConstant zmod4ParityHom zmod4GenElem zmod4NonInvolutiveRep 1 1
        isSchurIrreducible_zmod4NonInvolutiveRep (fun _ => rfl)
        isPolarizedIntertwiner_zmod4NonInvolutiveRep = -1 := by
  have hb : (Multiplicative.toAdd ((sqElem zmod4ParityHom zmod4GenElem : zmod4ParityHom.ker) :
      Multiplicative (ZMod 4)) == 0) = false := by decide
  have hmat : (zmod4NonInvolutiveRep (sqElem zmod4ParityHom zmod4GenElem)).1 = -1 := by
    change (Matrix.GeneralLinearGroup.scalar (Fin 1)
      (if (Multiplicative.toAdd ((sqElem zmod4ParityHom zmod4GenElem : zmod4ParityHom.ker) :
        Multiplicative (ZMod 4)) == 0) = true then (1 : ℚˣ) else -1)).1 = -1
    rw [hb, Matrix.GeneralLinearGroup.coe_scalar, scalar_eq_smul_one]
    simp
  refine ⟨rfl, by decide, odd_one, hmat, ?_⟩
  symm
  apply eq_schurPairingConstant_of_transpose_eq
  rw [hmat, Units.val_one, Matrix.transpose_one, one_mul, Units.val_neg, Units.val_one]
  rw [neg_one_smul, neg_neg]

/-- **Characteristic-2 Sharpness**: over `ZMod 2`, `(2 : ZMod 2) = 0` and `(1 : (ZMod 2)ˣ) = -1`,
so the orthogonal and symplectic branches coincide even in odd dimension `n = 1` (`c ^ 2 = 1`). -/
theorem char_two_sign_branch_collapse :
    let ε := MonoidHom.id (Multiplicative (ZMod 2))
    let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    let ρ : ε.ker →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2) := 1
    let M : Matrix.GeneralLinearGroup (Fin 1) (ZMod 2) := 1
    have hρ : IsSchurIrreducible ρ := isSchurIrreducible_dim_one ρ
    have hM : ∀ δ : ε.ker,
        (ρ δ).1.transpose * M.1 * (ρ (conjAut ε c δ)).1 =
          ((1 : ε.ker →* (ZMod 2)ˣ) δ : ZMod 2) • M.1 := fun _ => by
      change (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).transpose * 1 * 1 = (1 : ZMod 2) • 1
      rw [Matrix.transpose_one, mul_one, mul_one, one_smul]
    let κ := schurPairingConstant ε c ρ 1 M hρ (fun _ => rfl) hM
    (2 : ZMod 2) = 0 ∧ (1 : (ZMod 2)ˣ) = -1 ∧ c ^ 2 = 1 ∧ Odd 1 ∧ κ = 1 ∧ κ = -1 ∧
      (M.1.transpose = M.1 ∧ M.1.transpose = -M.1) := by
  dsimp only
  have h1_eq_neg1 : (1 : (ZMod 2)ˣ) = -1 := by decide
  have hκ_one :
      schurPairingConstant (MonoidHom.id (Multiplicative (ZMod 2))) (Multiplicative.ofAdd 1)
        (1 : (MonoidHom.id (Multiplicative (ZMod 2))).ker →*
          Matrix.GeneralLinearGroup (Fin 1) (ZMod 2))
        1 1 (isSchurIrreducible_dim_one _) (fun _ => rfl)
        (fun _ => by
          change (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).transpose * 1 * 1 = (1 : ZMod 2) • 1
          rw [Matrix.transpose_one, mul_one, mul_one, one_smul]) = 1 := by
    symm
    apply eq_schurPairingConstant_of_transpose_eq
    rw [zmod2_sqElem_and_conjAut.1, map_one]
    simp
  refine ⟨by decide, h1_eq_neg1, by decide, odd_one, hκ_one, hκ_one.trans h1_eq_neg1,
    Matrix.transpose_one, Matrix.ext fun i j => ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  decide

end GaloisRepresentations.BellaicheSignDichotomy.SchurPairingSign
