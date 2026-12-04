module

public import PaperLib.RepresentationTheory.Langlands.DualGroup
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.PinnedUnitaryTheta
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Endoscopic Embeddings and Ellipticity for $U_{E/F}(n)$

This module develops the dual-side endoscopic embeddings and ellipticity theory for the
quasi-split unitary group $U_{E/F}(n)$ with dual group $\widehat{G^*} = \mathrm{GL}_n(\mathbb{C})$
under standard Lean axioms:

1. **Endoscopic semisimple element $s_{n_1, n_2}$, dual centralizer, and intertwining twist**:
   constructs `blockDiagGL`, `endoscopicSignMatrix` ($s_{n_1, n_2}$), proves the exact centralizer
   characterization `g * s = s * g ↔ g ∈ (blockDiagGL ℂ n₁ n₂).range`, defines
   `endoscopicTwistingElement` ($u_0 = \mathrm{diag}(\Phi_{n_1}, \Phi_{n_2}) \Phi_n^{-1}$), and
   proves `pinnedTheta`-intertwining on `blockDiagGL`, conjugation invariance of $s_{n_1, n_2}$,
   and the exact parity cocycle law
   $u_0 \theta(u_0) = \mathrm{diag}((-1)^{n_2} I_{n_1}, (-1)^{n_1} I_{n_2})$.
2. **Ellipticity theorem for diagonal semisimple elements in $\mathrm{GL}_n(\mathbb{C})$**:
   characterizes elliptic diagonal matrices up to center, proves every normalized elliptic
   diagonal matrix with eigenvalues in $\{1, -1\}$ is conjugate in $\mathrm{GL}_n(\mathbb{C})$ to
   `endoscopicSignMatrix n₁ n₂` for a unique ordered pair $(n_1, n_2)$ summing to $n$, and relates
   $(n_1, n_2)$ to $(n_2, n_1)$ via `blockSwapGL` and $-1 \in Z(\mathrm{GL}_n(\mathbb{C}))$.
3. **Explicit $L$-embeddings ${}^L(U(n_1) \times U(n_2)) \to {}^L U(n)$ and parity law**:
   constructs `prodUnitaryDualGaloisAction`, `ProdUnitaryLGroup`, `unitaryEndoscopicCocycle`,
   proves necessity and sufficiency (`isCrossedCocycle_unitaryEndoscopicCocycle_iff`) for
   conjugate-inverse-equivariance and $\mu_i(w_0^2) = (-1)^{n - n_i}$, and builds
   `unitaryEndoscopicLHom` and `unitaryEndoscopicEmbedding`.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 0. Matrix, Scalar, and Index Helpers -/

section Helpers

/-- Disjointness of `Fin.castAdd` and `Fin.natAdd` indices in `Fin (m + n)`. -/
theorem fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma gl_smul_mul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * h = u • (g * h) := by
  apply Units.ext; simp [Units.val_smul, smul_mul_assoc]

private lemma gl_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (g h : GL (Fin n) R) :
    g * (u • h) = u • (g * h) := by
  apply Units.ext; simp [Units.val_smul, mul_smul_comm]

private lemma gl_smul_mul_smul {R : Type*} [CommRing R] {n : ℕ} (u v : Rˣ) (g h : GL (Fin n) R) :
    (u • g) * (v • h) = (u * v) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, smul_smul]

/-- Entrywise evaluation of a scalar matrix `u • (1 : GL (Fin n) R)`. -/
theorem gl_smul_one_apply {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) (i j : Fin n) :
    ((u • (1 : GL (Fin n) R) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      if i = j then (u : R) else 0 := by
  rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, Units.val_one, smul_eq_mul,
    Matrix.one_apply]
  split_ifs <;> simp

private lemma gl_smul_one_eq_diagGL {R : Type*} [CommRing R] (n : ℕ) (u : Rˣ) :
    u • (1 : GL (Fin n) R) = TauCeti.diagGL (fun _ : Fin n ↦ u) := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  rw [gl_smul_one_apply, TauCeti.diagGL_coe, Matrix.diagonal_apply]

private lemma reindex_diagGL {R : Type*} [CommRing R] {m n : ℕ} (e : Fin m ≃ Fin n)
    (d : Fin m → Rˣ) :
    Matrix.GeneralLinearGroup.reindex R e (TauCeti.diagGL d) = TauCeti.diagGL (d ∘ e.symm) := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  change (TauCeti.diagGL d : Matrix _ _ R) (e.symm i) (e.symm j) =
    (TauCeti.diagGL (d ∘ e.symm) : Matrix _ _ R) i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.symm.injective.ne hij]

private lemma neg_one_pow_sub_add_sub {R : Type*} [CommRing R] {a b : ℕ} (ha : 1 ≤ a) :
    (-1 : R) ^ (a - 1) * (-1 : R) ^ ((a + b) - 1) = (-1 : R) ^ b := by
  have hpow : (a - 1) + ((a + b) - 1) = 2 * (a - 1) + b := by omega
  rw [← pow_add, hpow, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma units_neg_one_pow_sub_add_sub {R : Type*} [CommRing R] {a b : ℕ} (ha : 1 ≤ a) :
    (-1 : Rˣ) ^ (a - 1) * (-1 : Rˣ) ^ ((a + b) - 1) = (-1 : Rˣ) ^ b := by
  apply Units.ext
  simpa [Units.val_mul, Units.val_pow_eq_pow_val] using neg_one_pow_sub_add_sub (R := R) ha

/-- Elementary unipotent transvection matrix $I_n + E_{i,j} \in \mathrm{GL}_n(R)$ for $i \ne j$,
specialized from `TauCeti.transvectionUnit`. -/
abbrev elemTransvectionGL (R : Type*) [CommRing R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    GL (Fin n) R :=
  TauCeti.transvectionUnit hij (1 : R)

/-- Underlying matrix of `elemTransvectionGL`. -/
@[grind =]
theorem coe_elemTransvectionGL (R : Type*) [CommRing R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (elemTransvectionGL R hij : Matrix (Fin n) (Fin n) R) = 1 + Matrix.single i j 1 :=
  TauCeti.coe_transvectionUnit_eq_one_add_single hij (1 : R)

/-- Underlying matrix of `(elemTransvectionGL R hij)⁻¹`. -/
@[grind =]
theorem coe_elemTransvectionGL_inv (R : Type*) [CommRing R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (((elemTransvectionGL R hij)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      1 - Matrix.single i j 1 := by
  rw [elemTransvectionGL, TauCeti.transvectionUnit_inv,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  ext a b; simp [Matrix.single_apply, sub_eq_add_neg]; split_ifs <;> ring

/-- Trace invariance under conjugation in $\mathrm{GL}_n(\mathbb{C})$. -/
theorem trace_conj_gl {n : ℕ} (g M : GL (Fin n) ℂ) :
    ((g * M * g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).trace =
      (M : Matrix (Fin n) (Fin n) ℂ).trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Trace invariance under `Matrix.GeneralLinearGroup.reindex ℂ (finCongr h)`. -/
theorem trace_reindex_finCongr {m n : ℕ} (h : m = n) (M : GL (Fin m) ℂ) :
    ((Matrix.GeneralLinearGroup.reindex ℂ (finCongr h) M : GL (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).trace = (M : Matrix (Fin m) (Fin m) ℂ).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Equiv.sum_comp (finCongr h).symm (fun k ↦ (M : Matrix (Fin m) (Fin m) ℂ) k k)

/-- Characterization of elements of order dividing $2$ in $\mathbb{C}^\times$. -/
theorem units_sq_eq_one_iff (u : ℂˣ) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    have hc : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by
      have h' := congrArg Units.val h
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h'
      linear_combination h'
    rcases mul_eq_zero.mp hc with h1 | h2
    · left; exact Units.ext (sub_eq_zero.mp h1)
    · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> simp

end Helpers

/-! ### 1. Block-Diagonal Embedding, Sign Matrix, Centralizer, and Twisting Element -/

section BlockDiagAndTwisting

private def blockDiagSumGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    GL (Fin n₁) R × GL (Fin n₂) R →* GL (Fin n₁ ⊕ Fin n₂) R where
  toFun g :=
    { val := Matrix.fromBlocks (g.1 : Matrix (Fin n₁) (Fin n₁) R) 0 0
        (g.2 : Matrix (Fin n₂) (Fin n₂) R)
      inv := Matrix.fromBlocks ((g.1⁻¹ : GL (Fin n₁) R) : Matrix (Fin n₁) (Fin n₁) R) 0 0
        ((g.2⁻¹ : GL (Fin n₂) R) : Matrix (Fin n₂) (Fin n₂) R)
      val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  map_one' := by apply Units.ext; simp [Matrix.fromBlocks_one]
  map_mul' g h := by apply Units.ext; simp [Matrix.fromBlocks_multiply]

/-- Canonical block-diagonal group homomorphism
$\mathrm{GL}_{n_1}(R) \times \mathrm{GL}_{n_2}(R) \to \mathrm{GL}_{n_1 + n_2}(R)$. -/
def blockDiagGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    GL (Fin n₁) R × GL (Fin n₂) R →* GL (Fin (n₁ + n₂)) R :=
  (Matrix.GeneralLinearGroup.reindex R (finSumFinEquiv (m := n₁) (n := n₂))).toMonoidHom.comp
    (blockDiagSumGL R n₁ n₂)

/-- Matrix-level unfolding of `blockDiagGL`. -/
theorem coe_blockDiagGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (g.1 : Matrix (Fin n₁) (Fin n₁) R) 0 0
          (g.2 : Matrix (Fin n₂) (Fin n₂) R)) := by
  unfold blockDiagGL blockDiagSumGL; rfl

/-- Entrywise formula for `blockDiagGL` via `finSumFinEquiv.symm`. -/
theorem blockDiagGL_apply (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) (i j : Fin (n₁ + n₂)) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R) i j =
      Matrix.fromBlocks (g.1 : Matrix (Fin n₁) (Fin n₁) R) 0 0
        (g.2 : Matrix (Fin n₂) (Fin n₂) R)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rw [coe_blockDiagGL]; rfl

/-- Upper-left block entry of `blockDiagGL`. -/
@[simp, grind =]
theorem blockDiagGL_apply_castAdd_castAdd (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) (i j : Fin n₁) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)
        (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = (g.1 : Matrix (Fin n₁) (Fin n₁) R) i j := by
  rw [blockDiagGL_apply]; simp [finSumFinEquiv_symm_apply_castAdd]

/-- Upper-right block entry of `blockDiagGL` vanishes. -/
@[simp, grind =]
theorem blockDiagGL_apply_castAdd_natAdd (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)
        (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  rw [blockDiagGL_apply]
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

/-- Lower-left block entry of `blockDiagGL` vanishes. -/
@[simp, grind =]
theorem blockDiagGL_apply_natAdd_castAdd (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) (i : Fin n₂) (j : Fin n₁) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)
        (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  rw [blockDiagGL_apply]
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

/-- Lower-right block entry of `blockDiagGL`. -/
@[simp, grind =]
theorem blockDiagGL_apply_natAdd_natAdd (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) (i j : Fin n₂) :
    (blockDiagGL R n₁ n₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)
        (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = (g.2 : Matrix (Fin n₂) (Fin n₂) R) i j := by
  rw [blockDiagGL_apply]; simp [finSumFinEquiv_symm_apply_natAdd]

/-- Injectivity of `blockDiagGL`. -/
theorem blockDiagGL_injective (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    Function.Injective (blockDiagGL R n₁ n₂) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  have hm := congrArg
    (fun x : GL (Fin (n₁ + n₂)) R ↦ (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)) heq
  refine Prod.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_)
    (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_)
  · simpa only [blockDiagGL_apply_castAdd_castAdd] using
      congrFun (congrFun hm (Fin.castAdd n₂ i)) (Fin.castAdd n₂ j)
  · simpa only [blockDiagGL_apply_natAdd_natAdd] using
      congrFun (congrFun hm (Fin.natAdd n₁ i)) (Fin.natAdd n₁ j)

/-- `blockDiagGL` maps pairs of diagonal matrices via `Fin.addCases`. -/
theorem blockDiagGL_diagGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (d₁ : Fin n₁ → Rˣ) (d₂ : Fin n₂ → Rˣ) :
    blockDiagGL R n₁ n₂ (TauCeti.diagGL d₁, TauCeti.diagGL d₂) =
      TauCeti.diagGL (Fin.addCases d₁ d₂) := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ =>
      by_cases hij : i₁ = j₁
      · subst hij; simp
      · simp [hij, (Fin.castAdd_injective n₁ n₂).ne hij]
    | right j₂ => simp [fin_castAdd_ne_natAdd]
  | right i₂ =>
    induction j using Fin.addCases with
    | left j₁ => simp [(fin_castAdd_ne_natAdd _ _).symm]
    | right j₂ =>
      by_cases hij : i₂ = j₂
      · subst hij; simp
      · simp [hij, (Fin.natAdd_injective n₂ n₁).ne hij]

/-- Scaling by a common central scalar commutes with `blockDiagGL`. -/
theorem blockDiagGL_smul (R : Type*) [CommRing R] (n₁ n₂ : ℕ) (c : Rˣ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) :
    blockDiagGL R n₁ n₂ (c • g.1, c • g.2) = c • blockDiagGL R n₁ n₂ g := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul]
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ => simp [Units.val_smul, Units.smul_def, smul_eq_mul]
    | right j₂ => simp
  | right i₂ =>
    induction j using Fin.addCases with
    | left j₁ => simp
    | right j₂ => simp [Units.val_smul, Units.smul_def, smul_eq_mul]

/-- Block-diagonal central scalars `(a • 1, b • 1)` commute with `blockDiagGL`. -/
theorem blockDiagGL_central_comm (R : Type*) [CommRing R] (n₁ n₂ : ℕ) (a b : Rˣ)
    (g : GL (Fin n₁) R × GL (Fin n₂) R) :
    blockDiagGL R n₁ n₂ (a • 1, b • 1) * blockDiagGL R n₁ n₂ g =
      blockDiagGL R n₁ n₂ g * blockDiagGL R n₁ n₂ (a • 1, b • 1) := by
  rw [← map_mul, ← map_mul]; congr 1
  refine Prod.ext ?_ ?_ <;> simp [gl_smul_mul, gl_mul_smul]

/-- `BruhatTits.sigmaTransposeGL` commutes with `blockDiagGL`. -/
@[simp, grind =]
theorem sigmaTransposeGL_blockDiagGL {E : Type*} [CommRing E] (σ : E →+* E) (n₁ n₂ : ℕ)
    (g : GL (Fin n₁) E × GL (Fin n₂) E) :
    BruhatTits.sigmaTransposeGL σ (blockDiagGL E n₁ n₂ g) =
      blockDiagGL E n₁ n₂
        (BruhatTits.sigmaTransposeGL σ g.1, BruhatTits.sigmaTransposeGL σ g.2) := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  rw [BruhatTits.coe_sigmaTransposeGL, Matrix.transpose_apply, Matrix.map_apply]
  induction i using Fin.addCases with
  | left i₁ =>
    induction j using Fin.addCases with
    | left j₁ => simp [BruhatTits.coe_sigmaTransposeGL]
    | right j₂ => simp
  | right i₂ =>
    induction j using Fin.addCases with
    | left j₁ => simp
    | right j₂ => simp [BruhatTits.coe_sigmaTransposeGL]

/-- `BruhatTits.sigmaTransposeGL` sends `blockDiagGL (Φ_{n₁}, Φ_{n₂})` to its inverse. -/
theorem sigmaTransposeGL_blockDiagGL_pinnedAntidiagGL {E : Type*} [CommRing E] (σ : E →+* E)
    (n₁ n₂ : ℕ) :
    BruhatTits.sigmaTransposeGL σ
        (blockDiagGL E n₁ n₂ (pinnedAntidiagGL E n₁, pinnedAntidiagGL E n₂)) =
      (blockDiagGL E n₁ n₂ (pinnedAntidiagGL E n₁, pinnedAntidiagGL E n₂))⁻¹ := by
  rw [sigmaTransposeGL_blockDiagGL]
  have hinv : ∀ m : ℕ,
      BruhatTits.sigmaTransposeGL σ (pinnedAntidiagGL E m) = (pinnedAntidiagGL E m)⁻¹ := fun m ↦ by
    apply Units.ext
    rw [BruhatTits.coe_sigmaTransposeGL, coe_pinnedAntidiagGL, pinnedAntidiagMatrix_map,
      pinnedAntidiagMatrix_transpose, coe_pinnedAntidiagGL_inv]
  rw [hinv n₁, hinv n₂, ← map_inv]; rfl

/-- Transpose-inverse and square laws for `blockDiagGL` evaluated on
`(pinnedAntidiagGL R n₁, pinnedAntidiagGL R n₂)`. -/
theorem blockDiagGL_pinnedAntidiagGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    ((blockDiagGL R n₁ n₂ (pinnedAntidiagGL R n₁, pinnedAntidiagGL R n₂) :
        Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)ᵀ =
      (((blockDiagGL R n₁ n₂ (pinnedAntidiagGL R n₁, pinnedAntidiagGL R n₂))⁻¹ :
          GL (Fin (n₁ + n₂)) R) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)) ∧
    blockDiagGL R n₁ n₂ (pinnedAntidiagGL R n₁, pinnedAntidiagGL R n₂) *
      blockDiagGL R n₁ n₂ (pinnedAntidiagGL R n₁, pinnedAntidiagGL R n₂) =
      blockDiagGL R n₁ n₂
        ((-1 : Rˣ) ^ (n₁ - 1) • (1 : GL (Fin n₁) R),
         (-1 : Rˣ) ^ (n₂ - 1) • (1 : GL (Fin n₂) R)) := by
  constructor
  · have hσ := congrArg
      (fun x : GL (Fin (n₁ + n₂)) R ↦ (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R))
      (sigmaTransposeGL_blockDiagGL_pinnedAntidiagGL (RingHom.id R) n₁ n₂)
    rw [BruhatTits.coe_sigmaTransposeGL] at hσ
    convert hσ using 2
    ext i j; simp
  · rw [← map_mul]; congr 1
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
      simp [Units.val_mul, Units.val_smul, Units.smul_def]

/-- Canonical endoscopic semisimple element $s_{n_1, n_2} \in \mathrm{GL}_{n_1 + n_2}(\mathbb{C})$
with diagonal $+1$ on the first $n_1$ coordinates and $-1$ on the last $n_2$ coordinates. -/
def endoscopicSignMatrix (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  TauCeti.diagGL (Fin.addCases (fun _ : Fin n₁ ↦ (1 : ℂˣ)) (fun _ : Fin n₂ ↦ -1))

/-- Unfolding formula for `endoscopicSignMatrix`. -/
theorem endoscopicSignMatrix_def (n₁ n₂ : ℕ) :
    endoscopicSignMatrix n₁ n₂ =
      TauCeti.diagGL (Fin.addCases (fun _ : Fin n₁ ↦ (1 : ℂˣ)) (fun _ : Fin n₂ ↦ -1)) := by
  unfold endoscopicSignMatrix; rfl

/-- Expression of `endoscopicSignMatrix` as a block-diagonal matrix `(1, -1)`. -/
theorem endoscopicSignMatrix_eq_blockDiagGL (n₁ n₂ : ℕ) :
    endoscopicSignMatrix n₁ n₂ =
      blockDiagGL ℂ n₁ n₂ (1, (-1 : ℂˣ) • (1 : GL (Fin n₂) ℂ)) := by
  rw [endoscopicSignMatrix_def, ← blockDiagGL_diagGL]; congr 1
  refine Prod.ext ?_ (gl_smul_one_eq_diagGL n₂ (-1)).symm
  apply Matrix.GeneralLinearGroup.ext; intro i j
  by_cases hij : i = j <;> simp [hij]

/-- Involution identity $s_{n_1, n_2}^2 = I_{n_1 + n_2}$. -/
@[simp, grind =]
theorem endoscopicSignMatrix_mul_self (n₁ n₂ : ℕ) :
    endoscopicSignMatrix n₁ n₂ * endoscopicSignMatrix n₁ n₂ = 1 := by
  rw [endoscopicSignMatrix_eq_blockDiagGL, ← map_mul]
  convert (blockDiagGL ℂ n₁ n₂).map_one
  refine Prod.ext (mul_one _) ?_
  rw [Prod.snd_mul, gl_smul_mul_smul, mul_one]; simp

/-- Inverse of `endoscopicSignMatrix` is itself. -/
@[simp, grind =]
theorem endoscopicSignMatrix_inv (n₁ n₂ : ℕ) :
    (endoscopicSignMatrix n₁ n₂)⁻¹ = endoscopicSignMatrix n₁ n₂ :=
  inv_eq_of_mul_eq_one_left (endoscopicSignMatrix_mul_self n₁ n₂)

/-- Entrywise evaluation of `endoscopicSignMatrix` on the first $n_1$ coordinates. -/
@[simp, grind =]
theorem endoscopicSignMatrix_apply_castAdd (n₁ n₂ : ℕ) (i j : Fin n₁) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
        (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = if i = j then 1 else 0 := by
  rw [endoscopicSignMatrix_eq_blockDiagGL, blockDiagGL_apply_castAdd_castAdd, Units.val_one,
    Matrix.one_apply]

/-- Entrywise evaluation of `endoscopicSignMatrix` on the last $n_2$ coordinates. -/
@[simp, grind =]
theorem endoscopicSignMatrix_apply_natAdd (n₁ n₂ : ℕ) (i j : Fin n₂) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
        (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = if i = j then -1 else 0 := by
  rw [endoscopicSignMatrix_eq_blockDiagGL, blockDiagGL_apply_natAdd_natAdd, gl_smul_one_apply]
  simp

/-- Trace of `endoscopicSignMatrix n₁ n₂` equals $(n_1 : \mathbb{C}) - (n_2 : \mathbb{C})$. -/
@[simp, grind =]
theorem trace_endoscopicSignMatrix (n₁ n₂ : ℕ) :
    (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ).trace =
      (n₁ : ℂ) - (n₂ : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_add]; simp [Matrix.diag, sub_eq_add_neg]

private lemma offdiag_zero_of_comm_sign {n₁ n₂ : ℕ} {x : GL (Fin (n₁ + n₂)) ℂ}
    (hx : x * endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ * x) :
    (∀ (i : Fin n₁) (j : Fin n₂),
      (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
        (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0) ∧
    (∀ (i : Fin n₂) (j : Fin n₁),
      (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
        (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0) := by
  have hmat :
      (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) *
          (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
        (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) *
          (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) := by
    simpa only [Matrix.GeneralLinearGroup.coe_mul] using
      congrArg (fun y : GL (Fin (n₁ + n₂)) ℂ ↦
        (y : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)) hx
  have hs : (endoscopicSignMatrix n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
      Matrix.diagonal (Fin.addCases (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1)) := by
    rw [endoscopicSignMatrix_def, TauCeti.diagGL_coe]
    congr 1; funext k; induction k using Fin.addCases <;> simp
  rw [hs] at hmat
  constructor <;> intro i j
  · have h := congrFun (congrFun hmat (Fin.castAdd n₂ i)) (Fin.natAdd n₁ j)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.addCases_left, Fin.addCases_right] at h
    norm_num at h
    have h2 :
        2 * (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
          (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have h := congrFun (congrFun hmat (Fin.natAdd n₁ i)) (Fin.castAdd n₂ j)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.addCases_left, Fin.addCases_right] at h
    norm_num at h
    have h2 :
        2 * (x : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
          (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma block1_mul_eq_one {n₁ n₂ : ℕ}
    (G Gi : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) (hGGi : G * Gi = 1)
    (h12 : ∀ (i : Fin n₁) (j : Fin n₂), G (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0) :
    (Matrix.of fun i j : Fin n₁ ↦ G (Fin.castAdd n₂ i) (Fin.castAdd n₂ j)) *
      (Matrix.of fun i j : Fin n₁ ↦ Gi (Fin.castAdd n₂ i) (Fin.castAdd n₂ j)) = 1 := by
  ext i j
  have h := congrFun (congrFun hGGi (Fin.castAdd n₂ i)) (Fin.castAdd n₂ j)
  rw [Matrix.mul_apply, Fin.sum_univ_add] at h
  have h0 : ∑ k : Fin n₂, G (Fin.castAdd n₂ i) (Fin.natAdd n₁ k) *
      Gi (Fin.natAdd n₁ k) (Fin.castAdd n₂ j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h12 i k, zero_mul]
  simp only [h0, add_zero, Matrix.one_apply, Fin.castAdd_inj] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans h

private lemma block2_mul_eq_one {n₁ n₂ : ℕ}
    (G Gi : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) (hGGi : G * Gi = 1)
    (h21 : ∀ (i : Fin n₂) (j : Fin n₁), G (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0) :
    (Matrix.of fun i j : Fin n₂ ↦ G (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)) *
      (Matrix.of fun i j : Fin n₂ ↦ Gi (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)) = 1 := by
  ext i j
  have h := congrFun (congrFun hGGi (Fin.natAdd n₁ i)) (Fin.natAdd n₁ j)
  rw [Matrix.mul_apply, Fin.sum_univ_add] at h
  have h0 : ∑ k : Fin n₁, G (Fin.natAdd n₁ i) (Fin.castAdd n₂ k) *
      Gi (Fin.castAdd n₂ k) (Fin.natAdd n₁ j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h21 i k, zero_mul]
  simp only [h0, zero_add, Matrix.one_apply, Fin.natAdd_inj] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans h

/-- **Exact centralizer characterization**: an element $g \in \mathrm{GL}_{n_1 + n_2}(\mathbb{C})$
commutes with $s_{n_1, n_2}$ if and only if $g$ lies in the image of `blockDiagGL ℂ n₁ n₂`. -/
theorem commute_endoscopicSignMatrix_iff_mem_range (n₁ n₂ : ℕ) (g : GL (Fin (n₁ + n₂)) ℂ) :
    g * endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ * g ↔
      g ∈ (blockDiagGL ℂ n₁ n₂).range := by
  constructor
  · intro hcomm
    have hcomm_inv : g⁻¹ * endoscopicSignMatrix n₁ n₂ = endoscopicSignMatrix n₁ n₂ * g⁻¹ := by
      calc g⁻¹ * endoscopicSignMatrix n₁ n₂
          = g⁻¹ * (endoscopicSignMatrix n₁ n₂ * g) * g⁻¹ := by group
        _ = g⁻¹ * (g * endoscopicSignMatrix n₁ n₂) * g⁻¹ := by rw [← hcomm]
        _ = endoscopicSignMatrix n₁ n₂ * g⁻¹ := by group
    obtain ⟨hg12, hg21⟩ := offdiag_zero_of_comm_sign hcomm
    obtain ⟨hginv12, hginv21⟩ := offdiag_zero_of_comm_sign hcomm_inv
    let G := (g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
    let Gi := ((g⁻¹ : GL (Fin (n₁ + n₂)) ℂ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ)
    refine ⟨(⟨_, _, block1_mul_eq_one G Gi g.val_inv hg12,
        block1_mul_eq_one Gi G g.inv_val hginv12⟩,
      ⟨_, _, block2_mul_eq_one G Gi g.val_inv hg21,
        block2_mul_eq_one Gi G g.inv_val hginv21⟩), ?_⟩
    apply Matrix.GeneralLinearGroup.ext; intro i j
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ => simp [G]
      | right j₂ => simp [hg12 i₁ j₂]
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ => simp [hg21 i₂ j₁]
      | right j₂ => simp [G]
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    rw [endoscopicSignMatrix_eq_blockDiagGL, ← one_smul ℂˣ (1 : GL (Fin n₁) ℂ)]
    exact (blockDiagGL_central_comm ℂ n₁ n₂ 1 (-1) (g₁, g₂)).symm

/-- Canonical intertwining element
$u_0 = \mathrm{diag}(\Phi_{n_1}, \Phi_{n_2}) \Phi_{n_1 + n_2}^{-1} \in
\mathrm{GL}_{n_1 + n_2}(\mathbb{C})$. -/
def endoscopicTwistingElement (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  blockDiagGL ℂ n₁ n₂ (pinnedAntidiagGL ℂ n₁, pinnedAntidiagGL ℂ n₂) *
    (pinnedAntidiagGL ℂ (n₁ + n₂))⁻¹

/-- Defining formula for `endoscopicTwistingElement`. -/
theorem endoscopicTwistingElement_def (n₁ n₂ : ℕ) :
    endoscopicTwistingElement n₁ n₂ =
      blockDiagGL ℂ n₁ n₂ (pinnedAntidiagGL ℂ n₁, pinnedAntidiagGL ℂ n₂) *
        (pinnedAntidiagGL ℂ (n₁ + n₂))⁻¹ := by
  unfold endoscopicTwistingElement; rfl

/-- **Intertwining law on the endoscopic group**: conjugating `pinnedTheta (RingHom.id ℂ)` by
$u_0$ restricts on `blockDiagGL ℂ n₁ n₂` to `(pinnedTheta (RingHom.id ℂ) n₁, pinnedTheta _ n₂)`. -/
theorem endoscopicTwistingElement_intertwine_blockDiagGL (n₁ n₂ : ℕ)
    (g₁ : GL (Fin n₁) ℂ) (g₂ : GL (Fin n₂) ℂ) :
    endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂ (g₁, g₂)) *
        (endoscopicTwistingElement n₁ n₂)⁻¹ =
      blockDiagGL ℂ n₁ n₂
        (pinnedTheta (RingHom.id ℂ) n₁ g₁, pinnedTheta (RingHom.id ℂ) n₂ g₂) := by
  let B := blockDiagGL ℂ n₁ n₂ (pinnedAntidiagGL ℂ n₁, pinnedAntidiagGL ℂ n₂)
  let Φ := pinnedAntidiagGL ℂ (n₁ + n₂)
  rw [endoscopicTwistingElement_def, pinnedTheta_def, _root_.mul_inv_rev, inv_inv]
  change (B * Φ⁻¹) * (Φ * (BruhatTits.sigmaTransposeGL (RingHom.id ℂ)
        (blockDiagGL ℂ n₁ n₂ (g₁, g₂)))⁻¹ * Φ⁻¹) * (Φ * B⁻¹) = _
  have hcancel : (B * Φ⁻¹) * (Φ * (BruhatTits.sigmaTransposeGL (RingHom.id ℂ)
        (blockDiagGL ℂ n₁ n₂ (g₁, g₂)))⁻¹ * Φ⁻¹) * (Φ * B⁻¹) =
      B * (BruhatTits.sigmaTransposeGL (RingHom.id ℂ)
        (blockDiagGL ℂ n₁ n₂ (g₁, g₂)))⁻¹ * B⁻¹ := by group
  rw [hcancel, sigmaTransposeGL_blockDiagGL]
  have hinv : (blockDiagGL ℂ n₁ n₂
      (BruhatTits.sigmaTransposeGL (RingHom.id ℂ) g₁,
       BruhatTits.sigmaTransposeGL (RingHom.id ℂ) g₂))⁻¹ =
      blockDiagGL ℂ n₁ n₂
        ((BruhatTits.sigmaTransposeGL (RingHom.id ℂ) g₁)⁻¹,
         (BruhatTits.sigmaTransposeGL (RingHom.id ℂ) g₂)⁻¹) := by
    rw [← map_inv]; rfl
  rw [hinv]
  dsimp only [B]
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1

/-- **Conjugation invariance of the endoscopic sign matrix**:
$u_0 \theta(s_{n_1, n_2}) u_0^{-1} = s_{n_1, n_2}$. -/
theorem endoscopicTwistingElement_intertwine_sign (n₁ n₂ : ℕ) :
    endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicSignMatrix n₁ n₂) *
        (endoscopicTwistingElement n₁ n₂)⁻¹ =
      endoscopicSignMatrix n₁ n₂ := by
  rw [endoscopicSignMatrix_eq_blockDiagGL, endoscopicTwistingElement_intertwine_blockDiagGL]
  congr 1; refine Prod.ext (map_one _) ?_
  rw [gl_smul_one_eq_diagGL, pinnedTheta_diagGL]; simp

/-- **Exact parity cocycle law**:
$u_0 \theta(u_0) = \mathrm{diag}\bigl((-1)^{n_2} I_{n_1},\, (-1)^{n_1} I_{n_2}\bigr)$. -/
theorem endoscopicTwistingElement_parity (n₁ n₂ : ℕ) :
    endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) =
      blockDiagGL ℂ n₁ n₂
        ((-1 : ℂˣ) ^ n₂ • (1 : GL (Fin n₁) ℂ), (-1 : ℂˣ) ^ n₁ • (1 : GL (Fin n₂) ℂ)) := by
  let B := blockDiagGL ℂ n₁ n₂ (pinnedAntidiagGL ℂ n₁, pinnedAntidiagGL ℂ n₂)
  let Φ := pinnedAntidiagGL ℂ (n₁ + n₂)
  have hsB : BruhatTits.sigmaTransposeGL (RingHom.id ℂ) B = B⁻¹ :=
    sigmaTransposeGL_blockDiagGL_pinnedAntidiagGL (RingHom.id ℂ) n₁ n₂
  have hsΦ : BruhatTits.sigmaTransposeGL (RingHom.id ℂ) Φ = Φ⁻¹ := by
    apply Units.ext
    rw [BruhatTits.coe_sigmaTransposeGL, coe_pinnedAntidiagGL, pinnedAntidiagMatrix_map,
      pinnedAntidiagMatrix_transpose, coe_pinnedAntidiagGL_inv]
  have hsu : (BruhatTits.sigmaTransposeGL (RingHom.id ℂ)
      (endoscopicTwistingElement n₁ n₂))⁻¹ = endoscopicTwistingElement n₁ n₂ := by
    rw [endoscopicTwistingElement_def]
    change (BruhatTits.sigmaTransposeGL (RingHom.id ℂ) (B * Φ⁻¹))⁻¹ = B * Φ⁻¹
    rw [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv, hsB, hsΦ,
      _root_.mul_inv_rev, inv_inv, inv_inv]
  have htheta_u : pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂) =
      Φ * (B * Φ⁻¹) * Φ⁻¹ := by
    rw [pinnedTheta_def, hsu, endoscopicTwistingElement_def]
  have hBB : B * B = blockDiagGL ℂ n₁ n₂
      ((-1 : ℂˣ) ^ (n₁ - 1) • (1 : GL (Fin n₁) ℂ),
       (-1 : ℂˣ) ^ (n₂ - 1) • (1 : GL (Fin n₂) ℂ)) :=
    (blockDiagGL_pinnedAntidiagGL ℂ n₁ n₂).2
  have hΦΦ : Φ * Φ = (-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin (n₁ + n₂)) ℂ) := by
    apply Units.ext
    rw [Units.val_mul, coe_pinnedAntidiagGL, pinnedAntidiagMatrix_mul_self, Units.val_smul,
      Units.smul_def, Units.val_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hΦinv_sq : Φ⁻¹ * Φ⁻¹ = (-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin (n₁ + n₂)) ℂ) := by
    have hmul : (Φ * Φ) * ((-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin (n₁ + n₂)) ℂ)) = 1 := by
      rw [hΦΦ, gl_smul_mul_smul, mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_smul]
    calc Φ⁻¹ * Φ⁻¹ = (Φ * Φ)⁻¹ := (_root_.mul_inv_rev Φ Φ).symm
      _ = (-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin (n₁ + n₂)) ℂ) :=
          (eq_inv_of_mul_eq_one_right hmul).symm
  have hdiag_smul : ((-1 : ℂˣ) ^ ((n₁ + n₂) - 1)) • (1 : GL (Fin (n₁ + n₂)) ℂ) =
      blockDiagGL ℂ n₁ n₂
        ((-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin n₁) ℂ),
         (-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin n₂) ℂ)) := by
    symm
    exact (blockDiagGL_smul ℂ n₁ n₂ _ (1, 1)).trans
      (by rw [show ((1 : GL (Fin n₁) ℂ), (1 : GL (Fin n₂) ℂ)) = 1 from rfl, map_one])
  calc endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂)
      = (B * Φ⁻¹) * (Φ * (B * Φ⁻¹) * Φ⁻¹) := by rw [htheta_u, endoscopicTwistingElement_def]
    _ = (B * B) * (Φ⁻¹ * Φ⁻¹) := by group
    _ = blockDiagGL ℂ n₁ n₂
          ((-1 : ℂˣ) ^ (n₁ - 1) • (1 : GL (Fin n₁) ℂ),
           (-1 : ℂˣ) ^ (n₂ - 1) • (1 : GL (Fin n₂) ℂ)) *
          blockDiagGL ℂ n₁ n₂
            ((-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin n₁) ℂ),
             (-1 : ℂˣ) ^ ((n₁ + n₂) - 1) • (1 : GL (Fin n₂) ℂ)) := by
        rw [hBB, hΦinv_sq, hdiag_smul]
    _ = blockDiagGL ℂ n₁ n₂
          ((-1 : ℂˣ) ^ n₂ • (1 : GL (Fin n₁) ℂ),
           (-1 : ℂˣ) ^ n₁ • (1 : GL (Fin n₂) ℂ)) := by
        rw [← map_mul]; congr 1; refine Prod.ext ?_ ?_
        · rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
          · apply Subsingleton.elim
          · rw [Prod.fst_mul, gl_smul_mul_smul, mul_one,
              units_neg_one_pow_sub_add_sub (R := ℂ) hn₁]
        · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
          · apply Subsingleton.elim
          · rw [Prod.snd_mul, gl_smul_mul_smul, mul_one, add_comm n₁ n₂,
              units_neg_one_pow_sub_add_sub (R := ℂ) hn₂]

end BlockDiagAndTwisting

/-! ### 2. Ellipticity Theorem for Diagonal Semisimple Elements -/

section Ellipticity

/-- Permutation matrix $\sigma \in S_n$ realized in $\mathrm{GL}_n(R)$ via $(P_\sigma)_{i,j} =
\delta_{j, \sigma(i)}$, specialized from `TauCeti.permutationGL`. -/
abbrev permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  TauCeti.permutationGL (k := R) σ⁻¹

/-- Entrywise evaluation of `permGL`. -/
@[grind =]
theorem permGL_apply (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permGL R σ : Matrix (Fin n) (Fin n) R) i j = if j = σ i then 1 else 0 := by
  have h := TauCeti.coe_mul_permutationGL_apply (k := R) 1 σ⁻¹ i j
  rw [one_mul, Units.val_one, Matrix.one_apply] at h
  rw [permGL, h]
  by_cases hji : j = σ i
  · subst hji; simp
  · have hij : i ≠ σ.symm j := fun e ↦ hji (by simp [e])
    simp [hji, hij]

/-- Entrywise evaluation of `(permGL R σ)⁻¹`. -/
@[grind =]
theorem permGL_inv_apply (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (((permGL R σ)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      if j = σ.symm i then 1 else 0 := by
  have hinv : (permGL R σ)⁻¹ = permGL R σ⁻¹ := by
    rw [permGL, permGL, ← map_inv, inv_inv]
  rw [hinv, permGL_apply]; rfl

/-- Conjugating `TauCeti.diagGL d` by `permGL R σ` permutes entries to `TauCeti.diagGL (d ∘ σ)`. -/
@[grind =]
theorem permGL_mul_diagGL_mul_inv (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    permGL R σ * TauCeti.diagGL d * (permGL R σ)⁻¹ = TauCeti.diagGL (d ∘ σ) := by
  rw [permGL, TauCeti.permutationGL_mul_diagGL_mul_inv, inv_inv]; rfl

/-- Block-swapping equivalence $\mathrm{Fin}(n_2 + n_1) \simeq \mathrm{Fin}(n_1 + n_2)$. -/
def blockSwapEquiv (n₁ n₂ : ℕ) : Fin (n₂ + n₁) ≃ Fin (n₁ + n₂) :=
  (finSumFinEquiv (m := n₂) (n := n₁)).symm.trans
    ((Equiv.sumComm (Fin n₂) (Fin n₁)).trans (finSumFinEquiv (m := n₁) (n := n₂)))

/-- Unfolding formula for `blockSwapEquiv`. -/
theorem blockSwapEquiv_def (n₁ n₂ : ℕ) :
    blockSwapEquiv n₁ n₂ =
      (finSumFinEquiv (m := n₂) (n := n₁)).symm.trans
        ((Equiv.sumComm (Fin n₂) (Fin n₁)).trans (finSumFinEquiv (m := n₁) (n := n₂))) := by
  unfold blockSwapEquiv; rfl

/-- Block-swapping permutation on $\mathrm{Fin}(n_1 + n_2)$ induced by `blockSwapEquiv`. -/
def blockSwapPerm (n₁ n₂ : ℕ) : Equiv.Perm (Fin (n₁ + n₂)) :=
  (finCongr (add_comm n₂ n₁)).symm.trans (blockSwapEquiv n₁ n₂)

/-- Unfolding formula for `blockSwapPerm`. -/
theorem blockSwapPerm_def (n₁ n₂ : ℕ) :
    blockSwapPerm n₁ n₂ = (finCongr (add_comm n₂ n₁)).symm.trans (blockSwapEquiv n₁ n₂) := by
  unfold blockSwapPerm; rfl

/-- Weyl block-swap permutation matrix in $\mathrm{GL}_{n_1 + n_2}(R)$. -/
def blockSwapGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) R :=
  permGL R (blockSwapPerm n₁ n₂)

/-- Unfolding formula for `blockSwapGL`. -/
theorem blockSwapGL_def (R : Type*) [CommRing R] (n₁ n₂ : ℕ) :
    blockSwapGL R n₁ n₂ = permGL R (blockSwapPerm n₁ n₂) := by
  unfold blockSwapGL; rfl

/-- Entrywise evaluation of `blockSwapGL`. -/
@[simp, grind =]
theorem coe_blockSwapGL (R : Type*) [CommRing R] (n₁ n₂ : ℕ) (i j : Fin (n₁ + n₂)) :
    (blockSwapGL R n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R) i j =
      if j = blockSwapPerm n₁ n₂ i then 1 else 0 := by
  rw [blockSwapGL_def, permGL_apply]

/-- `blockSwapGL` conjugates `endoscopicSignMatrix n₁ n₂` into `-1` times
`endoscopicSignMatrix n₂ n₁` (transported along `add_comm n₂ n₁`). -/
theorem blockSwapGL_conj_endoscopicSignMatrix (n₁ n₂ : ℕ) :
    blockSwapGL ℂ n₁ n₂ * endoscopicSignMatrix n₁ n₂ * (blockSwapGL ℂ n₁ n₂)⁻¹ =
      (-1 : ℂˣ) • Matrix.GeneralLinearGroup.reindex ℂ (finCongr (add_comm n₂ n₁))
        (endoscopicSignMatrix n₂ n₁) := by
  rw [blockSwapGL_def, endoscopicSignMatrix_def, endoscopicSignMatrix_def,
    permGL_mul_diagGL_mul_inv, reindex_diagGL]
  conv_rhs => rw [← one_mul (TauCeti.diagGL _), ← gl_smul_mul, gl_smul_one_eq_diagGL]
  let d₂₁ : Fin (n₂ + n₁) → ℂˣ := Fin.addCases (fun _ ↦ 1) (fun _ ↦ -1)
  have hmul : TauCeti.diagGL (fun _ : Fin (n₁ + n₂) ↦ (-1 : ℂˣ)) *
        TauCeti.diagGL (d₂₁ ∘ (finCongr (add_comm n₂ n₁)).symm) =
      TauCeti.diagGL (fun i ↦ (-1 : ℂˣ) * d₂₁ ((finCongr (add_comm n₂ n₁)).symm i)) := by
    apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [Units.val_mul, TauCeti.diagGL_coe, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
      Matrix.diagonal_mul_diagonal]
    rfl
  change _ = TauCeti.diagGL (fun _ : Fin (n₁ + n₂) ↦ (-1 : ℂˣ)) *
      TauCeti.diagGL (d₂₁ ∘ (finCongr (add_comm n₂ n₁)).symm)
  rw [hmul]
  congr 1; funext i
  let i' := (finCongr (add_comm n₂ n₁)).symm i
  have hi : i = finCongr (add_comm n₂ n₁) i' := by simp [i']
  rw [hi]
  change Fin.addCases (fun _ ↦ (1 : ℂˣ)) (fun _ ↦ -1)
      (blockSwapPerm n₁ n₂ (finCongr (add_comm n₂ n₁) i')) =
    (-1 : ℂˣ) * Fin.addCases (fun _ ↦ (1 : ℂˣ)) (fun _ ↦ -1) i'
  induction i' using Fin.addCases with
  | left a =>
    simp [blockSwapPerm, blockSwapEquiv, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_apply_right]
  | right b =>
    simp [blockSwapPerm, blockSwapEquiv, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_apply_left]

/-- Self-swap specialization of `blockSwapGL_conj_endoscopicSignMatrix` when $n_1 = n_2$. -/
@[simp, grind =]
theorem blockSwapGL_conj_endoscopicSignMatrix_self (m : ℕ) :
    blockSwapGL ℂ m m * endoscopicSignMatrix m m * (blockSwapGL ℂ m m)⁻¹ =
      (-1 : ℂˣ) • endoscopicSignMatrix m m := by
  have h := blockSwapGL_conj_endoscopicSignMatrix m m
  have hrefl : finCongr (add_comm m m) = Equiv.refl (Fin (m + m)) := by ext i; rfl
  rwa [hrefl, Matrix.GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply] at h

/-- **Elliptic diagonal condition**: $s = \mathrm{diag}(d_0, \dots, d_{n-1})$ is *elliptic*
when there exists $c \in \mathbb{C}^\times$ with $d_i^2 = c$ for all $i$. -/
def IsEllipticDiagonal (n : ℕ) (d : Fin n → ℂˣ) : Prop :=
  ∃ c : ℂˣ, ∀ i : Fin n, d i ^ 2 = c

/-- Definitional formula for `IsEllipticDiagonal`. -/
theorem isEllipticDiagonal_def (n : ℕ) (d : Fin n → ℂˣ) :
    IsEllipticDiagonal n d = (∃ c : ℂˣ, ∀ i : Fin n, d i ^ 2 = c) := by
  unfold IsEllipticDiagonal; rfl

/-- Characterization of `IsEllipticDiagonal`. -/
@[simp, grind =]
theorem isEllipticDiagonal_iff (n : ℕ) (d : Fin n → ℂˣ) :
    IsEllipticDiagonal n d ↔ ∃ c : ℂˣ, ∀ i : Fin n, d i ^ 2 = c := by
  unfold IsEllipticDiagonal; rfl

/-- **Normalized elliptic diagonal condition**: $d_i \in \{1, -1\}$ for all $i$. -/
def IsNormalizedEllipticDiagonal (n : ℕ) (d : Fin n → ℂˣ) : Prop :=
  ∀ i : Fin n, d i = 1 ∨ d i = -1

/-- Definitional formula for `IsNormalizedEllipticDiagonal`. -/
theorem isNormalizedEllipticDiagonal_def (n : ℕ) (d : Fin n → ℂˣ) :
    IsNormalizedEllipticDiagonal n d = ∀ i : Fin n, d i = 1 ∨ d i = -1 := by
  unfold IsNormalizedEllipticDiagonal; rfl

/-- Characterization of `IsNormalizedEllipticDiagonal`. -/
@[simp, grind =]
theorem isNormalizedEllipticDiagonal_iff (n : ℕ) (d : Fin n → ℂˣ) :
    IsNormalizedEllipticDiagonal n d ↔ ∀ i : Fin n, d i = 1 ∨ d i = -1 := by
  unfold IsNormalizedEllipticDiagonal; rfl

/-- Equivalence between `IsNormalizedEllipticDiagonal n d` and `∀ i, d i ^ 2 = 1`. -/
theorem isNormalizedEllipticDiagonal_iff_sq_eq_one (n : ℕ) (d : Fin n → ℂˣ) :
    IsNormalizedEllipticDiagonal n d ↔ ∀ i : Fin n, d i ^ 2 = 1 :=
  forall_congr' fun i ↦ (units_sq_eq_one_iff (d i)).symm

/-- Every normalized elliptic diagonal tuple is elliptic (with $c = 1$). -/
theorem IsNormalizedEllipticDiagonal.isEllipticDiagonal {n : ℕ} {d : Fin n → ℂˣ}
    (hd : IsNormalizedEllipticDiagonal n d) : IsEllipticDiagonal n d :=
  ⟨1, (isNormalizedEllipticDiagonal_iff_sq_eq_one n d).mp hd⟩

/-- The diagonal tuple defining `endoscopicSignMatrix n₁ n₂` is normalized elliptic. -/
theorem isNormalizedEllipticDiagonal_endoscopicSignMatrix (n₁ n₂ : ℕ) :
    IsNormalizedEllipticDiagonal (n₁ + n₂) (Fin.addCases (fun _ ↦ 1) (fun _ ↦ -1)) := by
  intro i; induction i using Fin.addCases <;> simp

/-- Non-degenerate witness: `i • endoscopicSignMatrix 1 1` is elliptic with $c = -1$ and not
normalized elliptic. -/
theorem exists_ellipticDiagonal_nonNormalized_witness :
    ∃ d : Fin 2 → ℂˣ,
      IsEllipticDiagonal 2 d ∧ ¬ IsNormalizedEllipticDiagonal 2 d ∧
      Units.mk0 Complex.I Complex.I_ne_zero • endoscopicSignMatrix 1 1 = TauCeti.diagGL d := by
  let iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let d : Fin 2 → ℂˣ := ![iu, -iu]
  have hi2 : iu ^ 2 = -1 := Units.ext (by simp [iu, Complex.I_sq])
  refine ⟨d, ⟨-1, fun i ↦ by fin_cases i <;> simp [d, hi2]⟩, fun h ↦ ?_, ?_⟩
  · have h0 : iu = 1 ∨ iu = -1 := h 0
    have hre : ((iu : ℂ)) = 1 ∨ ((iu : ℂ)) = -1 := by rcases h0 with e | e <;> simp [e]
    have him := hre.imp (congrArg Complex.im) (congrArg Complex.im)
    simp [iu] at him
  · apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul, endoscopicSignMatrix_def,
      TauCeti.diagGL_coe, TauCeti.diagGL_coe]
    fin_cases i <;> fin_cases j <;> simp [d, iu, Fin.addCases]

/-- Every elliptic diagonal element `TauCeti.diagGL d` with $d_i^2 = c$ has
`pinnedTheta (RingHom.id ℂ) n (TauCeti.diagGL d)` conjugate via $w_n$ to $c^{-1} \cdot s$. -/
theorem IsEllipticDiagonal.pinnedTheta_conj {n : ℕ} {d : Fin n → ℂˣ} {c : ℂˣ}
    (hc : ∀ i : Fin n, d i ^ 2 = c) :
    longestWeylGL ℂ n * pinnedTheta (RingHom.id ℂ) n (TauCeti.diagGL d) *
        (longestWeylGL ℂ n)⁻¹ =
      c⁻¹ • TauCeti.diagGL d := by
  rw [pinnedTheta_diagGL]
  apply Matrix.GeneralLinearGroup.ext; intro i j
  rw [Units.val_mul, Units.val_mul, coe_longestWeylGL, coe_longestWeylGL_inv,
    Units.val_smul, Units.smul_def, Matrix.smul_apply, smul_eq_mul, TauCeti.diagGL_coe]
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · by_cases hij : i = j
      · subst hij
        simp only [longestWeylMatrix_apply, ↓reduceIte, Fin.rev_rev, TauCeti.diagGL_coe,
          Matrix.diagonal_apply_eq, Units.coe_map, Units.val_inv_eq_inv_val, mul_one, one_mul]
        have hsq : (d i : ℂ) ^ 2 = (c : ℂ) := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hc i)
        have hdi : (d i : ℂ) ≠ 0 := (d i).ne_zero
        have hc0 : (c : ℂ) ≠ 0 := c.ne_zero
        change (d i : ℂ)⁻¹ = (c : ℂ)⁻¹ * (d i : ℂ)
        field_simp [hdi, hc0]
        exact hsq.symm
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ (Fin.rev i)) hmem
  · intro k _ hk
    rw [Matrix.mul_apply]
    have hsum : ∑ x : Fin n, longestWeylMatrix ℂ n i x *
        Matrix.diagonal (fun y : Fin n ↦
          ((Units.map (RingHom.id ℂ).toMonoidHom (d (Fin.rev y))⁻¹ : ℂˣ) : ℂ)) x k = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hx : x = Fin.rev i
        · subst hx; simp [Matrix.diagonal_apply_ne _ (Ne.symm hk)]
        · simp [longestWeylMatrix_apply, hx]
    rw [hsum, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (Fin.rev i)) hmem

/-- Every elliptic diagonal matrix `TauCeti.diagGL d` can be normalized by
$a^{-1} \in \mathbb{C}^\times$ (with $a^2 = c$) so that $(a^{-1} \cdot d)_i \in \{1, -1\}$. -/
theorem IsEllipticDiagonal.exists_normalized {n : ℕ} {d : Fin n → ℂˣ}
    (hd : IsEllipticDiagonal n d) :
    ∃ a : ℂˣ, IsNormalizedEllipticDiagonal n (fun i ↦ a⁻¹ * d i) := by
  obtain ⟨c, hc⟩ := hd
  let a0 : ℂ := Complex.sqrt (c : ℂ)
  have ha0_sq : a0 ^ 2 = (c : ℂ) := Complex.sq_sqrt (c : ℂ)
  have ha0_ne : a0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at ha0_sq; exact c.ne_zero ha0_sq.symm
  let a : ℂˣ := Units.mk0 a0 ha0_ne
  refine ⟨a, (isNormalizedEllipticDiagonal_iff_sq_eq_one n _).mpr fun i ↦ ?_⟩
  rw [mul_pow, inv_pow, hc i]
  have ha_sq : a ^ 2 = c := Units.ext (by simpa [a, Units.val_pow_eq_pow_val] using ha0_sq)
  rw [ha_sq, inv_mul_cancel]

/-- **Ellipticity classification theorem**: every normalized elliptic diagonal element
$s = \mathrm{diag}(d_0, \dots, d_{n-1})$ with $d_i \in \{1, -1\}$ is conjugate in
$\mathrm{GL}_n(\mathbb{C})$ to `endoscopicSignMatrix n₁ n₂` for a unique pair $(n_1, n_2)$
with $n_1 + n_2 = n$. -/
theorem exists_unique_conj_endoscopicSignMatrix {n : ℕ} {d : Fin n → ℂˣ}
    (hd : IsNormalizedEllipticDiagonal n d) :
    ∃! p : ℕ × ℕ, ∃ h : p.1 + p.2 = n, ∃ g : GL (Fin n) ℂ,
      g * TauCeti.diagGL d * g⁻¹ =
        Matrix.GeneralLinearGroup.reindex ℂ (finCongr h) (endoscopicSignMatrix p.1 p.2) := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = 1)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = -1)
  have h1m1 : (1 : ℂˣ) ≠ -1 := fun h ↦ by have h' := congrArg Units.val h; norm_num at h'
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; exact h1m1 (h1.2.symm.trans h2.2)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hd i
  have hsum : S₁.card + S₂.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  refine ⟨(S₁.card, S₂.card), ⟨hsum, ?_⟩, ?_⟩
  · let e₁ : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (by simp)).symm
    let e₂ : Fin S₂.card ≃ S₂ := (Fintype.equivFinOfCardEq (by simp)).symm
    let fsum : S₁ ⊕ S₂ → Fin n := Sum.elim Subtype.val Subtype.val
    have hfsum_bij : Function.Bijective fsum := by
      refine ⟨?_, fun i ↦ ?_⟩
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;>
          simp only [fsum, Sum.elim_inl, Sum.elim_inr] at hab <;> subst hab
        · rfl
        · rw [Finset.mem_filter] at ha hb; exact absurd (ha.2.symm.trans hb.2) h1m1
        · rw [Finset.mem_filter] at ha hb; exact absurd (hb.2.symm.trans ha.2) h1m1
        · rfl
      · rcases hd i with hi | hi
        · exact ⟨Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
        · exact ⟨Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
    let e_fin : Fin (S₁.card + S₂.card) ≃ Fin n :=
      (finSumFinEquiv (m := S₁.card) (n := S₂.card)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.ofBijective fsum hfsum_bij))
    let σ : Equiv.Perm (Fin n) := (finCongr hsum).symm.trans e_fin
    refine ⟨permGL ℂ σ, ?_⟩
    rw [permGL_mul_diagGL_mul_inv, endoscopicSignMatrix_def, reindex_diagGL]
    congr 1; funext i
    let i' := (finCongr hsum).symm i
    have hi : i = finCongr hsum i' := by simp [i']
    rw [hi]
    change d (σ (finCongr hsum i')) = Fin.addCases (fun _ ↦ 1) (fun _ ↦ -1) i'
    induction i' using Fin.addCases with
    | left k =>
      have hk := Finset.mem_filter.mp (e₁ k).2
      have hσ : σ (finCongr hsum (Fin.castAdd S₂.card k)) = (e₁ k : Fin n) := by
        simp [σ, e_fin, finSumFinEquiv_symm_apply_castAdd, fsum]
      rw [hσ, hk.2, Fin.addCases_left]
    | right k =>
      have hk := Finset.mem_filter.mp (e₂ k).2
      have hσ : σ (finCongr hsum (Fin.natAdd S₁.card k)) = (e₂ k : Fin n) := by
        simp [σ, e_fin, finSumFinEquiv_symm_apply_natAdd, fsum]
      rw [hσ, hk.2, Fin.addCases_right]
  · rintro ⟨m₁, m₂⟩ ⟨hm, g', hg'⟩
    have htr_d : (TauCeti.diagGL d : Matrix (Fin n) (Fin n) ℂ).trace =
        (S₁.card : ℂ) - (S₂.card : ℂ) := by
      rw [Matrix.trace]; simp only [Matrix.diag, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
      rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg]
      have hs1 : ∑ i ∈ S₁, (d i : ℂ) = (S₁.card : ℂ) := (Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, Units.val_one]).trans (by simp)
      have hs2 : ∑ i ∈ S₂, (d i : ℂ) = -(S₂.card : ℂ) := (Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, Units.val_neg, Units.val_one]).trans (by simp)
      rw [hs1, hs2]
    have htr_conj : (TauCeti.diagGL d : Matrix (Fin n) (Fin n) ℂ).trace = (m₁ : ℂ) - (m₂ : ℂ) := by
      have hconj := congrArg (fun M : GL (Fin n) ℂ ↦ (M : Matrix (Fin n) (Fin n) ℂ).trace) hg'
      rwa [trace_conj_gl, trace_reindex_finCongr, trace_endoscopicSignMatrix] at hconj
    have heq_sub : (S₁.card : ℂ) - (S₂.card : ℂ) = (m₁ : ℂ) - (m₂ : ℂ) := htr_d.symm.trans htr_conj
    have heq_sum : (S₁.card : ℂ) + (S₂.card : ℂ) = (m₁ : ℂ) + (m₂ : ℂ) := by
      exact_mod_cast hsum.trans hm.symm
    have h1c : (S₁.card : ℂ) = m₁ := by linear_combination (heq_sum + heq_sub) / 2
    have h2c : (S₂.card : ℂ) = m₂ := by linear_combination (heq_sum - heq_sub) / 2
    exact Prod.ext (Nat.cast_injective h1c).symm (Nat.cast_injective h2c).symm

end Ellipticity

/-! ### 3. Explicit $L$-Embeddings and Parity Characterization -/

section LEmbeddings

/-- Product dual Galois action of $\Gamma$ (via $\chi : \Gamma \to \mathbb{Z}^\times$) on
$\mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})$. -/
noncomputable def prodUnitaryDualGaloisAction (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ)
    (n₁ n₂ : ℕ) : Γ →* MulAut (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) where
  toFun γ :=
    { toFun := fun g ↦ (unitaryDualGaloisAction Γ χ n₁ γ g.1, unitaryDualGaloisAction Γ χ n₂ γ g.2)
      invFun := fun g ↦
        ((unitaryDualGaloisAction Γ χ n₁ γ).symm g.1,
         (unitaryDualGaloisAction Γ χ n₂ γ).symm g.2)
      left_inv := fun g ↦ Prod.ext (MulEquiv.symm_apply_apply _ _) (MulEquiv.symm_apply_apply _ _)
      right_inv := fun g ↦ Prod.ext (MulEquiv.apply_symm_apply _ _) (MulEquiv.apply_symm_apply _ _)
      map_mul' := fun a b ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _) }
  map_one' := MulEquiv.ext fun g ↦ Prod.ext (by simp) (by simp)
  map_mul' _ _ :=
    MulEquiv.ext fun g ↦ Prod.ext (by simp [MulAut.mul_apply]) (by simp [MulAut.mul_apply])

/-- Evaluation of `prodUnitaryDualGaloisAction`. -/
@[simp, grind =]
theorem prodUnitaryDualGaloisAction_apply (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ)
    (γ : Γ) (g : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    prodUnitaryDualGaloisAction Γ χ n₁ n₂ γ g =
      (unitaryDualGaloisAction Γ χ n₁ γ g.1, unitaryDualGaloisAction Γ χ n₂ γ g.2) := by
  unfold prodUnitaryDualGaloisAction; rfl

/-- Langlands dual group ${}^L(U_{E/F}(n_1) \times U_{E/F}(n_2)) =
(\mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})) \rtimes \Gamma$. -/
abbrev ProdUnitaryLGroup (Γ : Type*) [Group Γ] (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) : Type _ :=
  (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[prodUnitaryDualGaloisAction Γ χ n₁ n₂] Γ

private lemma ker_mem_of_not_mem_mul_inv {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1) {w : W}
    (hw : w ∉ (χ.comp π).ker) : w * w₀⁻¹ ∈ (χ.comp π).ker := by
  have h1 : χ (π w₀) = -1 := (Int.units_eq_one_or (χ (π w₀))).resolve_left hw₀
  have hw' : χ (π w) ≠ 1 := by simpa [MonoidHom.mem_ker] using hw
  have h2 : χ (π w) = -1 := (Int.units_eq_one_or (χ (π w))).resolve_left hw'
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_inv, map_mul, map_inv, h2, h1]
  decide

/-- Membership of $w_0^2$ in $W_E = \ker(\chi \circ \pi)$. -/
theorem w0_sq_mem_ker {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (w₀ : W) : w₀ ^ 2 ∈ (χ.comp π).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_pow, map_pow]
  rcases Int.units_eq_one_or (χ (π w₀)) with h | h <;> simp [h]

/-- Conjugation stability of $W_E = \ker(\chi \circ \pi)$ under $w_0$. -/
theorem w0_conj_mem_ker {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (w₀ : W) (v : (χ.comp π).ker) :
    w₀ * (v : W) * w₀⁻¹ ∈ (χ.comp π).ker := by
  have hv : χ (π (v : W)) = 1 := v.2
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul, map_inv,
    map_mul, map_mul, map_inv, hv, mul_one, mul_inv_cancel]

/-- Injectivity criterion for block-diagonal scalar matrices `(a₁ • 1, a₂ • 1)`. -/
theorem scalar_blockDiagGL_inj_iff (n₁ n₂ : ℕ) (a₁ a₂ b₁ b₂ : ℂˣ) :
    blockDiagGL ℂ n₁ n₂ (a₁ • (1 : GL (Fin n₁) ℂ), a₂ • (1 : GL (Fin n₂) ℂ)) =
      blockDiagGL ℂ n₁ n₂ (b₁ • (1 : GL (Fin n₁) ℂ), b₂ • (1 : GL (Fin n₂) ℂ)) ↔
      (1 ≤ n₁ → a₁ = b₁) ∧ (1 ≤ n₂ → a₂ = b₂) := by
  constructor
  · intro heq; have hpair := blockDiagGL_injective ℂ n₁ n₂ heq
    refine ⟨fun hn₁ ↦ ?_, fun hn₂ ↦ ?_⟩
    · have hfst := congrArg (fun x : GL (Fin n₁) ℂ ↦ (x : Matrix (Fin n₁) (Fin n₁) ℂ))
        (congrArg Prod.fst hpair)
      have he := congrFun (congrFun hfst ⟨0, hn₁⟩) ⟨0, hn₁⟩
      rw [gl_smul_one_apply, gl_smul_one_apply, ite_eq_left rfl, ite_eq_left rfl] at he
      exact Units.ext he
    · have hsnd := congrArg (fun x : GL (Fin n₂) ℂ ↦ (x : Matrix (Fin n₂) (Fin n₂) ℂ))
        (congrArg Prod.snd hpair)
      have he := congrFun (congrFun hsnd ⟨0, hn₂⟩) ⟨0, hn₂⟩
      rw [gl_smul_one_apply, gl_smul_one_apply, ite_eq_left rfl, ite_eq_left rfl] at he
      exact Units.ext he
  · rintro ⟨h1, h2⟩; congr 1; refine Prod.ext ?_ ?_
    · refine (Nat.eq_zero_or_pos n₁).elim (fun h ↦ by subst h; apply Subsingleton.elim) ?_
      intro hn₁; dsimp only; rw [h1 hn₁]
    · refine (Nat.eq_zero_or_pos n₂).elim (fun h ↦ by subst h; apply Subsingleton.elim) ?_
      intro hn₂; dsimp only; rw [h2 hn₂]

/-- Action of `pinnedTheta (RingHom.id ℂ)` on a central scalar matrix `a • 1`. -/
theorem pinnedTheta_scalar_one (n : ℕ) (a : ℂˣ) :
    pinnedTheta (RingHom.id ℂ) n (a • (1 : GL (Fin n) ℂ)) = a⁻¹ • (1 : GL (Fin n) ℂ) := by
  rw [gl_smul_one_eq_diagGL, gl_smul_one_eq_diagGL, pinnedTheta_diagGL]; simp

private lemma twisting_mul_pinnedTheta_blockDiag_scalar (n₁ n₂ : ℕ) (a b : ℂˣ) :
    endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂)
          (blockDiagGL ℂ n₁ n₂ (a • (1 : GL (Fin n₁) ℂ), b • (1 : GL (Fin n₂) ℂ))) =
      blockDiagGL ℂ n₁ n₂ (a⁻¹ • (1 : GL (Fin n₁) ℂ), b⁻¹ • (1 : GL (Fin n₂) ℂ)) *
        endoscopicTwistingElement n₁ n₂ := by
  have h := endoscopicTwistingElement_intertwine_blockDiagGL n₁ n₂
    (a • (1 : GL (Fin n₁) ℂ)) (b • (1 : GL (Fin n₂) ℂ))
  rw [pinnedTheta_scalar_one, pinnedTheta_scalar_one] at h
  calc endoscopicTwistingElement n₁ n₂ *
        pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂ (a • 1, b • 1))
      = (endoscopicTwistingElement n₁ n₂ *
          pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂ (a • 1, b • 1)) *
          (endoscopicTwistingElement n₁ n₂)⁻¹) * endoscopicTwistingElement n₁ n₂ := by group
    _ = blockDiagGL ℂ n₁ n₂ (a⁻¹ • 1, b⁻¹ • 1) * endoscopicTwistingElement n₁ n₂ := by rw [h]

/-- Explicit endoscopic splitting cocycle
$c_{\mu_1, \mu_2} : W \to \mathrm{GL}_{n_1+n_2}(\mathbb{C})$ sending $v \in W_E$ to
$\mathrm{diag}(\mu_1(v) I_{n_1}, \mu_2(v) I_{n_2})$ and $v w_0$ to
$\mathrm{diag}(\mu_1(v) I_{n_1}, \mu_2(v) I_{n_2}) u_0$. -/
noncomputable def unitaryEndoscopicCocycle {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (w : W) : GL (Fin (n₁ + n₂)) ℂ := by
  classical
  exact if hw : w ∈ (χ.comp π).ker then
    blockDiagGL ℂ n₁ n₂ (μ₁ ⟨w, hw⟩ • 1, μ₂ ⟨w, hw⟩ • 1)
  else
    let v : (χ.comp π).ker := ⟨w * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hw⟩
    blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1) * endoscopicTwistingElement n₁ n₂

/-- Evaluation of `unitaryEndoscopicCocycle` on $W_E = \ker(\chi \circ \pi)$. -/
@[simp, grind =]
theorem unitaryEndoscopicCocycle_mem {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ (v : W) =
      blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1) := by
  classical
  simp [unitaryEndoscopicCocycle, v.2]

/-- Evaluation of `unitaryEndoscopicCocycle` on the nontrivial coset $v w_0$. -/
@[simp, grind =]
theorem unitaryEndoscopicCocycle_mul_w0 {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) (v : (χ.comp π).ker) :
    unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ ((v : W) * w₀) =
      blockDiagGL ℂ n₁ n₂ (μ₁ v • 1, μ₂ v • 1) * endoscopicTwistingElement n₁ n₂ := by
  classical
  have hv_mem : (v : W) * w₀ ∉ (χ.comp π).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul]
    have hv1 : χ (π (v : W)) = 1 := v.2
    rw [hv1, one_mul]; exact hw₀
  simp [unitaryEndoscopicCocycle, hv_mem]

/-- **Exact necessity and sufficiency parity characterization**:
`unitaryEndoscopicCocycle` is a crossed $1$-cocycle for `(unitaryDualGaloisAction Γ χ (n₁ + n₂), π)`
if and only if (whenever $n_i \ge 1$) each $\mu_i$ satisfies $\mu_i(w_0 v w_0^{-1}) =
\mu_i(v)^{-1}$ and $\mu_i(w_0^2) = (-1)^{n - n_i}$. -/
theorem isCrossedCocycle_unitaryEndoscopicCocycle_iff {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ) :
    SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction Γ χ (n₁ + n₂)) π
        (unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂) ↔
      (1 ≤ n₁ →
        (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
        μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂) ∧
      (1 ≤ n₂ →
        (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
        μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) := by
  let c := unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂
  let φ := unitaryDualGaloisAction Γ χ (n₁ + n₂)
  let B : ℂˣ → ℂˣ → GL (Fin (n₁ + n₂)) ℂ := fun a b ↦ blockDiagGL ℂ n₁ n₂ (a • 1, b • 1)
  have hB_mul : ∀ a₁ a₂ b₁ b₂, B a₁ a₂ * B b₁ b₂ = B (a₁ * b₁) (a₂ * b₂) := fun a₁ a₂ b₁ b₂ ↦ by
    dsimp only [B]; rw [← map_mul]; congr 1; refine Prod.ext ?_ ?_ <;> simp [gl_smul_mul_smul]
  have hc_w0 : c w₀ = endoscopicTwistingElement n₁ n₂ := by
    have h := unitaryEndoscopicCocycle_mul_w0 π χ n₁ n₂ hw₀ μ₁ μ₂ 1
    rw [OneMemClass.coe_one, one_mul, map_one, map_one, one_smul, one_smul,
      show ((1 : GL (Fin n₁) ℂ), (1 : GL (Fin n₂) ℂ)) = 1 from rfl,
      (blockDiagGL ℂ n₁ n₂).map_one, one_mul] at h
    exact h
  constructor
  · intro hc
    have hall : ∀ v : (χ.comp π).ker,
        B (μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩)
          (μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩) =
        B (μ₁ v)⁻¹ (μ₂ v)⁻¹ := fun v ↦ by
      let v' : (χ.comp π).ker := ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩
      have hstep : c (w₀ * (v : W)) = c w₀ * φ (π w₀) (c (v : W)) := hc.map_mul w₀ (v : W)
      have hlhs : c (w₀ * (v : W)) = B (μ₁ v') (μ₂ v') * endoscopicTwistingElement n₁ n₂ := by
        rw [show w₀ * (v : W) = (v' : W) * w₀ from by simp [v', mul_assoc]]
        exact unitaryEndoscopicCocycle_mul_w0 π χ n₁ n₂ hw₀ μ₁ μ₂ v'
      have hrhs : c w₀ * φ (π w₀) (c (v : W)) =
          B (μ₁ v)⁻¹ (μ₂ v)⁻¹ * endoscopicTwistingElement n₁ n₂ := by
        dsimp only [φ, c] at hc_w0 ⊢
        rw [hc_w0, unitaryEndoscopicCocycle_mem, unitaryDualGaloisAction_apply_of_ne_one _ hw₀,
          twisting_mul_pinnedTheta_blockDiag_scalar]
      rw [hlhs, hrhs] at hstep
      exact mul_right_cancel hstep
    have hsq : B (μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) (μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) =
        B ((-1 : ℂˣ) ^ n₂) ((-1 : ℂˣ) ^ n₁) := by
      have hstep : c (w₀ * w₀) = c w₀ * φ (π w₀) (c w₀) := hc.map_mul w₀ w₀
      have hlhs : c (w₀ * w₀) =
          B (μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) (μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) := by
        rw [show w₀ * w₀ = ((⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ : (χ.comp π).ker) : W) from by
          simp [sq]]
        exact unitaryEndoscopicCocycle_mem π χ n₁ n₂ hw₀ μ₁ μ₂ _
      have hrhs : c w₀ * φ (π w₀) (c w₀) = B ((-1 : ℂˣ) ^ n₂) ((-1 : ℂˣ) ^ n₁) := by
        dsimp only [φ, c] at hc_w0 ⊢
        rw [hc_w0, unitaryDualGaloisAction_apply_of_ne_one _ hw₀]
        exact endoscopicTwistingElement_parity n₁ n₂
      rw [← hlhs, ← hrhs]
      exact hstep
    have hsq' := (scalar_blockDiagGL_inj_iff n₁ n₂ _ _ _ _).mp hsq
    exact ⟨fun hn₁ ↦ ⟨fun v ↦ ((scalar_blockDiagGL_inj_iff n₁ n₂ _ _ _ _).mp (hall v)).1 hn₁,
        hsq'.1 hn₁⟩,
      fun hn₂ ↦ ⟨fun v ↦ ((scalar_blockDiagGL_inj_iff n₁ n₂ _ _ _ _).mp (hall v)).2 hn₂,
        hsq'.2 hn₂⟩⟩
  · rintro ⟨h1, h2⟩
    rw [SemidirectProduct.isCrossedCocycle_iff]
    intro x y
    have hconjB : ∀ v : (χ.comp π).ker,
        B (μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩)
          (μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩) =
        B (μ₁ v)⁻¹ (μ₂ v)⁻¹ := fun v ↦
      (scalar_blockDiagGL_inj_iff n₁ n₂ _ _ _ _).mpr
        ⟨fun hn₁ ↦ (h1 hn₁).1 v, fun hn₂ ↦ (h2 hn₂).1 v⟩
    have hsqB : B (μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) (μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩) =
        B ((-1 : ℂˣ) ^ n₂) ((-1 : ℂˣ) ^ n₁) :=
      (scalar_blockDiagGL_inj_iff n₁ n₂ _ _ _ _).mpr
        ⟨fun hn₁ ↦ (h1 hn₁).2, fun hn₂ ↦ (h2 hn₂).2⟩
    by_cases hx : x ∈ (χ.comp π).ker <;> by_cases hy : y ∈ (χ.comp π).ker
    · let vx : (χ.comp π).ker := ⟨x, hx⟩; let vy : (χ.comp π).ker := ⟨y, hy⟩
      have hπx : χ (π x) = 1 := hx
      rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) from rfl, unitaryEndoscopicCocycle_mem]
      change B (μ₁ (vx * vy)) (μ₂ (vx * vy)) = _
      conv_rhs => rw [show x = (vx : W) from rfl, show y = (vy : W) from rfl,
        unitaryEndoscopicCocycle_mem, unitaryEndoscopicCocycle_mem,
        unitaryDualGaloisAction_apply_of_eq_one _ hπx]
      rw [map_mul, map_mul]; exact (hB_mul _ _ _ _).symm
    · let vx : (χ.comp π).ker := ⟨x, hx⟩
      let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
      have hπx : χ (π x) = 1 := hx
      rw [show x * y = ((vx * vy : (χ.comp π).ker) : W) * w₀ from by simp [vx, vy, mul_assoc],
        unitaryEndoscopicCocycle_mul_w0]
      conv_rhs => rw [show x = (vx : W) from rfl, unitaryEndoscopicCocycle_mem,
        show y = (vy : W) * w₀ from by simp [vy], unitaryEndoscopicCocycle_mul_w0,
        unitaryDualGaloisAction_apply_of_eq_one _ hπx]
      rw [map_mul, map_mul]
      change B (μ₁ vx * μ₁ vy) (μ₂ vx * μ₂ vy) * _ = B (μ₁ vx) (μ₂ vx) * (B (μ₁ vy) (μ₂ vy) * _)
      rw [← hB_mul, mul_assoc]
    · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
      let vy : (χ.comp π).ker := ⟨y, hy⟩
      let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
      have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
      rw [show x * y = ((vx * vy' : (χ.comp π).ker) : W) * w₀ from by
          simp [vx, vy, vy', mul_assoc], unitaryEndoscopicCocycle_mul_w0]
      conv_rhs => lhs; rw [show x =
        (vx : W) * w₀ from by simp [vx], unitaryEndoscopicCocycle_mul_w0]
      conv_rhs => rhs; rw [show y = (vy : W) from rfl, unitaryEndoscopicCocycle_mem,
        unitaryDualGaloisAction_apply_of_ne_one _ hπx]
      rw [map_mul, map_mul]
      change B (μ₁ vx * μ₁ vy') (μ₂ vx * μ₂ vy') * _ = B (μ₁ vx) (μ₂ vx) *
        endoscopicTwistingElement n₁ n₂ * pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (B (μ₁ vy) (μ₂ vy))
      rw [mul_assoc (B (μ₁ vx) (μ₂ vx)), twisting_mul_pinnedTheta_blockDiag_scalar,
        ← mul_assoc (B (μ₁ vx) (μ₂ vx)), ← hB_mul, hconjB vy]
    · let vx : (χ.comp π).ker := ⟨x * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
      let vy : (χ.comp π).ker := ⟨y * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hy⟩
      let vy' : (χ.comp π).ker := ⟨w₀ * (vy : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ vy⟩
      let w0sq : (χ.comp π).ker := ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩
      have hπx : χ (π x) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
      rw [show x * y = ((vx * vy' * w0sq : (χ.comp π).ker) : W) from by
          simp [vx, vy, vy', w0sq, sq, mul_assoc],
        unitaryEndoscopicCocycle_mem, map_mul, map_mul, map_mul, map_mul]
      change B (μ₁ vx * μ₁ vy' * μ₁ w0sq) (μ₂ vx * μ₂ vy' * μ₂ w0sq) = _
      rw [← hB_mul, ← hB_mul, hconjB vy, hsqB, hB_mul, hB_mul]
      conv_rhs => lhs; rw [show x =
        (vx : W) * w₀ from by simp [vx], unitaryEndoscopicCocycle_mul_w0]
      conv_rhs => rhs; rw [show y =
        (vy : W) * w₀ from by simp [vy], unitaryEndoscopicCocycle_mul_w0,
        unitaryDualGaloisAction_apply_of_ne_one _ hπx]
      rw [map_mul]
      change _ = (B (μ₁ vx) (μ₂ vx) * endoscopicTwistingElement n₁ n₂) *
        (pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (B (μ₁ vy) (μ₂ vy)) *
          pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (endoscopicTwistingElement n₁ n₂))
      rw [mul_assoc (B (μ₁ vx) (μ₂ vx)) (endoscopicTwistingElement n₁ n₂),
        ← mul_assoc (endoscopicTwistingElement n₁ n₂), twisting_mul_pinnedTheta_blockDiag_scalar,
        mul_assoc (B (μ₁ vy)⁻¹ (μ₂ vy)⁻¹), endoscopicTwistingElement_parity]
      change B ((μ₁ vx * (μ₁ vy)⁻¹) * (-1) ^ n₂) ((μ₂ vx * (μ₂ vy)⁻¹) * (-1) ^ n₁) =
        B (μ₁ vx) (μ₂ vx) * (B (μ₁ vy)⁻¹ (μ₂ vy)⁻¹ * B ((-1) ^ n₂) ((-1) ^ n₁))
      rw [← hB_mul, ← hB_mul]; exact mul_assoc _ _ _

/-- Explicit $L$-homomorphism $\xi_{\mu_1, \mu_2} : W \to {}^L U_{E/F}(n_1 + n_2)$ over $\pi$
induced by `unitaryEndoscopicCocycle`. -/
noncomputable def unitaryEndoscopicLHom {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) :
    W →* UnitaryLGroup Γ χ (n₁ + n₂) :=
  SemidirectProduct.lHomOfCocycle
    ((isCrossedCocycle_unitaryEndoscopicCocycle_iff π χ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩)

/-- Unfolding formula for `unitaryEndoscopicLHom`. -/
theorem unitaryEndoscopicLHom_def {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) :
    unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 = SemidirectProduct.lHomOfCocycle
      ((isCrossedCocycle_unitaryEndoscopicCocycle_iff π χ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩) := by
  unfold unitaryEndoscopicLHom; rfl

/-- Left component of `unitaryEndoscopicLHom` equals `unitaryEndoscopicCocycle`. -/
@[simp, grind =]
theorem left_unitaryEndoscopicLHom {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) (w : W) :
    (unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w).left =
      unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ w := by
  rw [unitaryEndoscopicLHom_def, SemidirectProduct.left_lHomOfCocycle]

/-- Right projection of `unitaryEndoscopicLHom` equals `π w`. -/
@[simp, grind =]
theorem right_unitaryEndoscopicLHom {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) (w : W) :
    (unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w).right = π w := by
  rw [unitaryEndoscopicLHom_def, SemidirectProduct.right_lHomOfCocycle]

/-- Semidirect decomposition of `unitaryEndoscopicLHom` into `inl (c w) * inr (π w)`. -/
theorem unitaryEndoscopicLHom_apply {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) (w : W) :
    unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w =
      SemidirectProduct.inl (unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ w) *
        SemidirectProduct.inr (π w) := by
  rw [unitaryEndoscopicLHom_def, SemidirectProduct.lHomOfCocycle_apply]

/-- `unitaryEndoscopicLHom` satisfies `SemidirectProduct.IsLHom π`. -/
theorem isLHom_unitaryEndoscopicLHom {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) :
    SemidirectProduct.IsLHom π (unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2) :=
  SemidirectProduct.isLHom_lHomOfCocycle _

/-- Full product $L$-embedding
$(\mathrm{GL}_{n_1}(\mathbb{C}) \times \mathrm{GL}_{n_2}(\mathbb{C})) \rtimes W \to
{}^L U_{E/F}(n_1 + n_2)$ extending `blockDiagGL` and restricting to `unitaryEndoscopicLHom`
on $1 \rtimes w$. -/
noncomputable def unitaryEndoscopicEmbedding {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) :
    (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W →*
      UnitaryLGroup Γ χ (n₁ + n₂) where
  toFun x :=
    ⟨blockDiagGL ℂ n₁ n₂ x.left * unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ x.right,
      π x.right⟩
  map_one' := by
    have hc := (isCrossedCocycle_unitaryEndoscopicCocycle_iff π χ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
    apply SemidirectProduct.ext <;> simp [hc.map_one]
  map_mul' x y := by
    have hc := (isCrossedCocycle_unitaryEndoscopicCocycle_iff π χ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, MonoidHom.comp_apply,
        map_mul]
      rw [hc.map_mul x.right y.right]
      have hinter :
          blockDiagGL ℂ n₁ n₂ (prodUnitaryDualGaloisAction Γ χ n₁ n₂ (π x.right) y.left) *
              unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ x.right =
            unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ x.right *
              unitaryDualGaloisAction Γ χ (n₁ + n₂) (π x.right) (blockDiagGL ℂ n₁ n₂ y.left) := by
        by_cases hx : x.right ∈ (χ.comp π).ker
        · have hπx : χ (π x.right) = 1 := hx
          rw [show x.right = ((⟨x.right, hx⟩ : (χ.comp π).ker) : W) from rfl,
            unitaryEndoscopicCocycle_mem, prodUnitaryDualGaloisAction_apply,
            unitaryDualGaloisAction_apply_of_eq_one n₁ hπx,
            unitaryDualGaloisAction_apply_of_eq_one n₂ hπx,
            unitaryDualGaloisAction_apply_of_eq_one (n₁ + n₂) hπx]
          exact (blockDiagGL_central_comm ℂ n₁ n₂ _ _ y.left).symm
        · have hπ : χ (π x.right) ≠ 1 := by simpa [MonoidHom.mem_ker] using hx
          let vx : (χ.comp π).ker := ⟨x.right * w₀⁻¹, ker_mem_of_not_mem_mul_inv π χ hw₀ hx⟩
          have hx_val : unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ x.right =
              blockDiagGL ℂ n₁ n₂ (μ₁ vx • 1, μ₂ vx • 1) * endoscopicTwistingElement n₁ n₂ := by
            conv_lhs => rw [show x.right = (vx : W) * w₀ from by simp [vx],
              unitaryEndoscopicCocycle_mul_w0]
          rw [hx_val, prodUnitaryDualGaloisAction_apply,
            unitaryDualGaloisAction_apply_of_ne_one n₁ hπ,
            unitaryDualGaloisAction_apply_of_ne_one n₂ hπ,
            unitaryDualGaloisAction_apply_of_ne_one (n₁ + n₂) hπ]
          have hinter' : endoscopicTwistingElement n₁ n₂ *
                pinnedTheta (RingHom.id ℂ) (n₁ + n₂) (blockDiagGL ℂ n₁ n₂ y.left) =
              blockDiagGL ℂ n₁ n₂
                (pinnedTheta (RingHom.id ℂ) n₁ y.left.1,
                 pinnedTheta (RingHom.id ℂ) n₂ y.left.2) *
                endoscopicTwistingElement n₁ n₂ := by
            rw [← endoscopicTwistingElement_intertwine_blockDiagGL n₁ n₂ y.left.1 y.left.2]; group
          rw [← mul_assoc (blockDiagGL ℂ n₁ n₂ _), ← blockDiagGL_central_comm, mul_assoc,
            ← hinter', ← mul_assoc]
      rw [mul_assoc (blockDiagGL ℂ n₁ n₂ x.left),
        ← mul_assoc (blockDiagGL ℂ n₁ n₂
          (prodUnitaryDualGaloisAction Γ χ n₁ n₂ (π x.right) y.left)),
        hinter]
      group
    · simp

/-- Left component of `unitaryEndoscopicEmbedding`. -/
@[simp, grind =]
theorem left_unitaryEndoscopicEmbedding {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁)
    (x : (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W) :
    (unitaryEndoscopicEmbedding π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 x).left =
      blockDiagGL ℂ n₁ n₂ x.left * unitaryEndoscopicCocycle π χ n₁ n₂ hw₀ μ₁ μ₂ x.right := by
  unfold unitaryEndoscopicEmbedding; rfl

/-- Right projection of `unitaryEndoscopicEmbedding`. -/
@[simp, grind =]
theorem right_unitaryEndoscopicEmbedding {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁)
    (x : (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ⋊[(prodUnitaryDualGaloisAction Γ χ n₁ n₂).comp π] W) :
    (unitaryEndoscopicEmbedding π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 x).right = π x.right := by
  unfold unitaryEndoscopicEmbedding; rfl

/-- Restriction of `unitaryEndoscopicEmbedding` to the dual identity component `inl`. -/
@[simp, grind =]
theorem unitaryEndoscopicEmbedding_inl {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) (h : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :
    unitaryEndoscopicEmbedding π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 (SemidirectProduct.inl h) =
      SemidirectProduct.inl (blockDiagGL ℂ n₁ n₂ h) := by
  have hc := (isCrossedCocycle_unitaryEndoscopicCocycle_iff π χ n₁ n₂ hw₀ μ₁ μ₂).mpr ⟨h1, h2⟩
  apply SemidirectProduct.ext <;> simp [hc.map_one]

/-- Restriction of `unitaryEndoscopicEmbedding` to the Weil section `inr`. -/
@[simp, grind =]
theorem unitaryEndoscopicEmbedding_inr {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) (w : W) :
    unitaryEndoscopicEmbedding π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 (SemidirectProduct.inr w) =
      unitaryEndoscopicLHom π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2 w := by
  apply SemidirectProduct.ext <;> simp

/-- `unitaryEndoscopicEmbedding` is an `L`-homomorphism over `π.comp SemidirectProduct.rightHom`. -/
theorem isLHom_unitaryEndoscopicEmbedding {W Γ : Type*} [Group W] [Group Γ]
    (π : W →* Γ) (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {w₀ : W} (hw₀ : χ (π w₀) ≠ 1)
    (μ₁ μ₂ : (χ.comp π).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp π).ker, μ₁ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp π).ker, μ₂ ⟨w₀ * (v : W) * w₀⁻¹, w0_conj_mem_ker π χ w₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = (-1 : ℂˣ) ^ n₁) :
    SemidirectProduct.IsLHom (π.comp SemidirectProduct.rightHom)
      (unitaryEndoscopicEmbedding π χ n₁ n₂ hw₀ μ₁ μ₂ h1 h2) := by
  rw [SemidirectProduct.isLHom_iff]; intro x; simp

/-- Functoriality of `L`-parameters along `unitaryEndoscopicEmbedding` when $W = \Gamma$ and
$\pi = \mathrm{id}_\Gamma$. -/
theorem isLHom_comp_unitaryEndoscopicEmbedding {W' Γ : Type*} [Group W'] [Group Γ]
    (χ : Γ →* ℤˣ) (n₁ n₂ : ℕ) {γ₀ : Γ} (hγ₀ : χ γ₀ ≠ 1)
    (μ₁ μ₂ : (χ.comp (MonoidHom.id Γ)).ker →* ℂˣ)
    (h1 : 1 ≤ n₁ →
      (∀ v : (χ.comp (MonoidHom.id Γ)).ker,
        μ₁ ⟨γ₀ * (v : Γ) * γ₀⁻¹, w0_conj_mem_ker (MonoidHom.id Γ) χ γ₀ v⟩ = (μ₁ v)⁻¹) ∧
      μ₁ ⟨γ₀ ^ 2, w0_sq_mem_ker (MonoidHom.id Γ) χ γ₀⟩ = (-1 : ℂˣ) ^ n₂)
    (h2 : 1 ≤ n₂ →
      (∀ v : (χ.comp (MonoidHom.id Γ)).ker,
        μ₂ ⟨γ₀ * (v : Γ) * γ₀⁻¹, w0_conj_mem_ker (MonoidHom.id Γ) χ γ₀ v⟩ = (μ₂ v)⁻¹) ∧
      μ₂ ⟨γ₀ ^ 2, w0_sq_mem_ker (MonoidHom.id Γ) χ γ₀⟩ = (-1 : ℂˣ) ^ n₁)
    {π' : W' →* Γ} {η : W' →* ProdUnitaryLGroup Γ χ n₁ n₂}
    (hη : SemidirectProduct.IsLHom π' η) :
    SemidirectProduct.IsLHom π'
      ((unitaryEndoscopicEmbedding (MonoidHom.id Γ) χ n₁ n₂ hγ₀ μ₁ μ₂ h1 h2).comp η) :=
  SemidirectProduct.IsLHom.comp_of_lMorphism
    (isLHom_unitaryEndoscopicEmbedding (MonoidHom.id Γ) χ n₁ n₂ hγ₀ μ₁ μ₂ h1 h2) hη

end LEmbeddings

end UnitaryEndoscopy
