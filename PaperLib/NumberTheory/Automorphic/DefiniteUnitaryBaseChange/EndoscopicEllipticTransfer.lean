/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Endoscopic Unitary Product Groups, Kottwitz–Shelstad Signs, and Stable Packet Inversion

For a definite unitary group $G = \mathrm{U}(J)$ of rank $n = n_1 + n_2$ over a CM extension
$E / E^+$, the elliptic endoscopic groups are unitary products
$H = \mathrm{U}(J_1) \times \mathrm{U}(J_2)$ with $n_1 + n_2 = n$. Stabilization of the geometric
trace formula and endoscopic transfer of $L$-packets from $H$ to $G$ and onward to
$\mathrm{GL}_n(\mathbb{A}_E)$ rest on three structural pillars:

1. **Block-diagonal Hermitian forms and endoscopic unitary product embeddings**:
   `blockHermitianSum` preserves conjugate transposition, multiplies determinants, and
   characterizes `IsTotallyDefiniteHermitianMatrix` blockwise;
   `endoscopicUnitaryProdHom` is injective and intertwines
   `uOfAdicCompletion` and `uOfCompletion`.
2. **Rogawski–Labesse parity signs and Kottwitz–Shelstad Weyl cross-discriminants**:
   `endoscopicParitySign` matches `archimedeanWeilWeightChar` at $-1 \in \mathbb{C}^\times$
   and `endoscopicInertSatakeTuple`; `unitaryTorusWeylDisc` factors into
   $\Delta_{n_1} \Delta_{n_2} \Delta_{\mathrm{cross}}$, invariant under
   $W_H = S_{n_1} \times S_{n_2}$ and characterizing $G$-regularity by $H$-regularity plus
   disjoint factor eigenvalues.
3. **Finite abelian Kottwitz duality and stable conjugacy packet inversion**: character
   orthogonality on $A = \mathfrak{K}(T / F)$ inverts
   $O^\kappa(f) = \sum_{a \in A} \kappa(a) O_a(f)$ to isolate each rational class $O_{a_0}$
   and decompose $O_1$ into stable plus $\kappa \ne 1$ terms.

## Main definitions

- `blockHermitianSum`, `blockDiagGLHom`, `unitarySimilitudeProdHom`, `endoscopicUnitaryProdHom`:
  block-diagonal Hermitian direct sum and injective product homomorphisms on $\mathrm{GL}$,
  `UnitarySimilitude.U`, and `cmUnitaryGroup` (in
  `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange`).
- `endoscopicParitySign`: Rogawski–Labesse parity defect $(-1)^{n - m} \in \mathbb{Z}^\times$.
- `unitaryTorusWeylDisc`, `endoscopicCrossResultant`, `endoscopicDiscriminantRatio`:
  unitary maximal-torus Weyl discriminant, endoscopic cross-resultant, and Kottwitz–Shelstad ratio.
- `kappaOrbitalIntegral`, `stableOrbitalIntegral`, `kottwitzDualFinset`, `zmodTwoSignChar`:
  $\kappa$-orbital and stable orbital combinations and dual character structures on $A$.

## Main results

- `conjTranspose_blockHermitianSum`, `det_blockHermitianSum`, `posDef_blockHermitianSum_iff`,
  `isTotallyDefiniteHermitianMatrix_blockHermitianSum_iff`, `endoscopicUnitaryProdHom_injective`,
  `uOfAdicCompletion_endoscopicUnitaryProdHom`, `uOfCompletion_endoscopicUnitaryProdHom`.
- `endoscopicParitySign_trans`, `neg_one_zpow_endoscopic_shift`,
  `archimedeanWeilWeightChar_neg_one_mul_endoscopicParitySign`, `unitaryTorusWeylDisc_comp_perm`,
  `endoscopicCrossResultant_comp_perm`, `unitaryTorusWeylDisc_append`,
  `unitaryTorusWeylDisc_append_ne_zero_iff`.
- `card_monoidHom_complexUnits`, `sum_dual_char_inv_mul_eq_ite`, `sum_univ_char_inv_mul_eq_ite`,
  `kappaOrbitalIntegral_inversion`, `kappaOrbitalIntegral_inversion_univ`,
  `kappaOrbitalIntegral_inversion_finsum`, `baseOrbitalIntegral_eq_stable_add_endoscopic`,
  `kappaOrbitalIntegral_parseval`.
- `endoscopicUnitary_one_two_three`, `exists_regular_u1_u2_u3_torus_discriminant`,
  `zmodTwo_packet_inversion`, `exists_regularFactors_unitaryTorusWeylDisc_append_eq_zero`,
  `exists_ne_orbital_same_stableOrbitalIntegral`, `exists_hermitian_blockSum_not_totallyDefinite`.

## References

- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), ISBN 978-0-691-08587-6.
- R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque **255**, Société
  Mathématique de France (1999).
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), §2.6–3.3 and
  §5.1.
- B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publications Mathématiques de l'IHÉS
  **111** (2010), 1–169.

## Tags

endoscopic transfer, definite unitary group, Kottwitz-Shelstad transfer factor, Weyl discriminant,
orbital integral, stable conjugacy
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Block-Diagonal Hermitian Forms and Endoscopic Unitary Product Embedding -/

section BlockHermitianAndEndoscopicGroup

/-- Block-diagonal direct sum $J_1 \oplus J_2 \in M_{n_1 + n_2}(R)$ obtained by reindexing
`Matrix.fromBlocks J₁ 0 0 J₂` along `finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)`. -/
def blockHermitianSum {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂)

/-- Upper-left `(Fin.castAdd, Fin.castAdd)` block entry of `blockHermitianSum J₁ J₂`. -/
@[simp] theorem blockHermitianSum_castAdd_castAdd {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) (i₁ j₁ : Fin n₁) :
    blockHermitianSum J₁ J₂ (Fin.castAdd n₂ i₁) (Fin.castAdd n₂ j₁) = J₁ i₁ j₁ := by
  simp [blockHermitianSum]

/-- Lower-right `(Fin.natAdd, Fin.natAdd)` block entry of `blockHermitianSum J₁ J₂`. -/
@[simp] theorem blockHermitianSum_natAdd_natAdd {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) (i₂ j₂ : Fin n₂) :
    blockHermitianSum J₁ J₂ (Fin.natAdd n₁ i₂) (Fin.natAdd n₁ j₂) = J₂ i₂ j₂ := by
  simp [blockHermitianSum]

/-- Upper-right `(Fin.castAdd, Fin.natAdd)` off-diagonal zero block of `blockHermitianSum J₁ J₂`. -/
@[simp] theorem blockHermitianSum_castAdd_natAdd {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R)
    (i₁ : Fin n₁) (j₂ : Fin n₂) :
    blockHermitianSum J₁ J₂ (Fin.castAdd n₂ i₁) (Fin.natAdd n₁ j₂) = 0 := by
  simp [blockHermitianSum]

/-- Lower-left `(Fin.natAdd, Fin.castAdd)` off-diagonal zero block of `blockHermitianSum J₁ J₂`. -/
@[simp] theorem blockHermitianSum_natAdd_castAdd {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R)
    (i₂ : Fin n₂) (j₁ : Fin n₁) :
    blockHermitianSum J₁ J₂ (Fin.natAdd n₁ i₂) (Fin.castAdd n₂ j₁) = 0 := by
  simp [blockHermitianSum]

/-- `blockHermitianSum 0 0` is the zero $(n_1 + n_2) \times (n_1 + n_2)$ matrix. -/
@[simp] theorem blockHermitianSum_zero (n₁ n₂ : ℕ) (R : Type*) [Zero R] :
    blockHermitianSum (0 : Matrix (Fin n₁) (Fin n₁) R) (0 : Matrix (Fin n₂) (Fin n₂) R) = 0 := by
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockHermitianSum]

/-- `blockHermitianSum 1 1` is the $(n_1 + n_2) \times (n_1 + n_2)$ identity matrix. -/
@[simp] theorem blockHermitianSum_one (n₁ n₂ : ℕ) (R : Type*) [Zero R] [One R] :
    blockHermitianSum (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₂) (Fin n₂) R) = 1 := by
  rw [blockHermitianSum, Matrix.fromBlocks_one]
  ext i j; simp [Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff]

/-- Injectivity of `blockHermitianSum` in both matrix arguments. -/
theorem blockHermitianSum_inj {n₁ n₂ : ℕ} {R : Type*} [Zero R]
    {A₁ B₁ : Matrix (Fin n₁) (Fin n₁) R} {A₂ B₂ : Matrix (Fin n₂) (Fin n₂) R} :
    blockHermitianSum A₁ A₂ = blockHermitianSum B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ :=
  ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ by
      simpa using congrFun (congrFun h (Fin.castAdd n₂ i)) (Fin.castAdd n₂ j),
    Matrix.ext fun i j ↦ by
      simpa using congrFun (congrFun h (Fin.natAdd n₁ i)) (Fin.natAdd n₁ j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- Functoriality of `blockHermitianSum` under any zero-preserving map $f : R \to S$. -/
theorem blockHermitianSum_map {n₁ n₂ : ℕ} {R S : Type*} [Zero R] [Zero S]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R)
    (f : R → S) (hf : f 0 = 0) :
    (blockHermitianSum J₁ J₂).map f = blockHermitianSum (J₁.map f) (J₂.map f) := by
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockHermitianSum, hf]

/-- Blockwise multiplication formula for `blockHermitianSum`. -/
theorem blockHermitianSum_mul {n₁ n₂ : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) R) :
    blockHermitianSum A₁ A₂ * blockHermitianSum B₁ B₂ =
      blockHermitianSum (A₁ * B₁) (A₂ * B₂) := by
  dsimp only [blockHermitianSum]
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _, Matrix.fromBlocks_multiply]; simp

/-- Conjugate-transpose compatibility `(blockHermitianSum J₁ J₂)ᴴ = blockHermitianSum J₁ᴴ J₂ᴴ`. -/
@[simp] theorem conjTranspose_blockHermitianSum {n₁ n₂ : ℕ} {R : Type*}
    [AddMonoid R] [StarAddMonoid R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (blockHermitianSum J₁ J₂)ᴴ = blockHermitianSum (J₁ᴴ) (J₂ᴴ) := by
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [blockHermitianSum, Matrix.conjTranspose_apply]

/-- `blockHermitianSum J₁ J₂` is Hermitian if and only if both `J₁` and `J₂` are Hermitian. -/
theorem isHermitian_blockHermitianSum_iff {n₁ n₂ : ℕ} {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (blockHermitianSum J₁ J₂).IsHermitian ↔ J₁.IsHermitian ∧ J₂.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian, Matrix.IsHermitian, conjTranspose_blockHermitianSum,
    blockHermitianSum_inj]

/-- Multiplicativity of the determinant `(blockHermitianSum J₁ J₂).det = J₁.det * J₂.det`. -/
@[simp] theorem det_blockHermitianSum {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (blockHermitianSum J₁ J₂).det = J₁.det * J₂.det := by
  rw [blockHermitianSum, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- Invertibility of `(blockHermitianSum J₁ J₂).det` iff both `J₁.det` and `J₂.det` are units. -/
theorem isUnit_det_blockHermitianSum_iff {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    IsUnit (blockHermitianSum J₁ J₂).det ↔ IsUnit J₁.det ∧ IsUnit J₂.det := by
  rw [det_blockHermitianSum, IsUnit.mul_iff]

/-- Orthogonal splitting of the Hermitian form $x^{\mathsf{H}} (A \oplus B) x$ along
`finSumFinEquiv : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)`. -/
theorem dotProduct_mulVec_blockHermitianSum {n₁ n₂ : ℕ} {R : Type*} [Ring R] [StarRing R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (x : Fin (n₁ + n₂) → R) :
    star x ⬝ᵥ (blockHermitianSum A B).mulVec x =
      star (fun i ↦ x (finSumFinEquiv (Sum.inl i))) ⬝ᵥ
        A.mulVec (fun i ↦ x (finSumFinEquiv (Sum.inl i))) +
      star (fun j ↦ x (finSumFinEquiv (Sum.inr j))) ⬝ᵥ
        B.mulVec (fun j ↦ x (finSumFinEquiv (Sum.inr j))) := by
  simp only [dotProduct, mulVec, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
    blockHermitianSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Pi.star_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp

/-- **Block-diagonal positive-definiteness equivalence**: `blockHermitianSum A B` is positive
definite if and only if both blocks `A` and `B` are positive definite. -/
theorem posDef_blockHermitianSum_iff {n₁ n₂ : ℕ} {R : Type*}
    [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (blockHermitianSum A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have hA_sub : A = (blockHermitianSum A B).submatrix
        (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) := by
      ext i j; simp [blockHermitianSum]
    have hB_sub : B = (blockHermitianSum A B).submatrix
        (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) := by
      ext i j; simp [blockHermitianSum]
    exact ⟨hA_sub ▸ h.submatrix (finSumFinEquiv.injective.comp Sum.inl_injective),
      hB_sub ▸ h.submatrix (finSumFinEquiv.injective.comp Sum.inr_injective)⟩
  · rintro ⟨hA, hB⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_blockHermitianSum_iff A B).mpr ⟨hA.isHermitian, hB.isHermitian⟩,
      fun x hx ↦ ?_⟩
    rw [dotProduct_mulVec_blockHermitianSum]
    let x₁ : Fin n₁ → R := fun i ↦ x (finSumFinEquiv (Sum.inl i))
    let x₂ : Fin n₂ → R := fun j ↦ x (finSumFinEquiv (Sum.inr j))
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun hx₂ ↦ hx <| funext fun k ↦ by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
        · exact congrFun hx₁ i
        · exact congrFun hx₂ j
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx₂)
        (hA.posSemidef.dotProduct_mulVec_nonneg x₁)
    · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx₁)
        (hB.posSemidef.dotProduct_mulVec_nonneg x₂)

/-- Embedding-wise complex positive-definiteness equivalence for `blockHermitianSum J₁ J₂` along
any ring homomorphism $\tau : E \to+* \mathbb{C}$. -/
theorem posDef_map_blockHermitianSum_iff {E : Type*} [Field E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E) (τ : E →+* ℂ) :
    Matrix.PosDef ((blockHermitianSum J₁ J₂).map τ) ↔
      Matrix.PosDef (J₁.map τ) ∧ Matrix.PosDef (J₂.map τ) := by
  rw [blockHermitianSum_map J₁ J₂ τ (map_zero τ), posDef_blockHermitianSum_iff]

/-- **Block-diagonal characterization of totally definite Hermitian forms**: over any CM number
field $E$ and positive ranks $1 \le n_1$, $1 \le n_2$, both `J₁` and `J₂` satisfy
`IsTotallyDefiniteHermitianMatrix` if and only if `blockHermitianSum J₁ J₂`
satisfies `IsTotallyDefiniteHermitianMatrix`. -/
theorem isTotallyDefiniteHermitianMatrix_blockHermitianSum_iff
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E) :
    (IsTotallyDefiniteHermitianMatrix J₁ ∧
      IsTotallyDefiniteHermitianMatrix J₂) ↔
      IsTotallyDefiniteHermitianMatrix (blockHermitianSum J₁ J₂) := by
  simp only [isTotallyDefiniteHermitianMatrix_iff]
  have hn₁₂ : 1 ≤ n₁ + n₂ := by omega
  have hherm : (blockHermitianSum J₁ J₂)ᴴ = blockHermitianSum J₁ J₂ ↔ J₁ᴴ = J₁ ∧ J₂ᴴ = J₂ := by
    rw [conjTranspose_blockHermitianSum, blockHermitianSum_inj]
  have hpos : (∀ τ : E →+* ℂ, Matrix.PosDef ((blockHermitianSum J₁ J₂).map τ)) ↔
      (∀ τ : E →+* ℂ, Matrix.PosDef (J₁.map τ)) ∧
        (∀ τ : E →+* ℂ, Matrix.PosDef (J₂.map τ)) := by
    simp only [posDef_map_blockHermitianSum_iff, forall_and]
  rw [hherm, isUnit_det_blockHermitianSum_iff, hpos]
  exact ⟨fun ⟨⟨_, h1a, h1b, h1c⟩, ⟨_, h2a, h2b, h2c⟩⟩ ↦
      ⟨hn₁₂, ⟨h1a, h2a⟩, ⟨h1b, h2b⟩, ⟨h1c, h2c⟩⟩,
    fun ⟨_, ⟨h1a, h2a⟩, ⟨h1b, h2b⟩, ⟨h1c, h2c⟩⟩ ↦
      ⟨⟨hn₁, h1a, h1b, h1c⟩, ⟨hn₂, h2a, h2b, h2c⟩⟩⟩

/-- For every CM field $E$ and rank $n \ge 1$, the identity matrix $I_n \in M_n(E)$ satisfies
`IsTotallyDefiniteHermitianMatrix`. -/
theorem isTotallyDefiniteHermitianMatrix_one {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (hn : 1 ≤ n) :
    IsTotallyDefiniteHermitianMatrix (1 : Matrix (Fin n) (Fin n) E) := by
  rw [isTotallyDefiniteHermitianMatrix_iff]
  refine ⟨hn, Matrix.conjTranspose_one, by simp, fun τ ↦ ?_⟩
  rw [Matrix.map_one τ (map_zero τ) (map_one τ)]
  exact Matrix.PosDef.one

/-- Block-diagonal product group homomorphism
$\mathrm{GL}_{n_1}(R) \times \mathrm{GL}_{n_2}(R) \to \mathrm{GL}_{n_1 + n_2}(R)$. -/
def blockDiagGLHom (n₁ n₂ : ℕ) (R : Type*) [CommRing R] :
    GL (Fin n₁) R × GL (Fin n₂) R →* GL (Fin (n₁ + n₂)) R where
  toFun p :=
    { val := blockHermitianSum p.1.val p.2.val
      inv := blockHermitianSum (p.1⁻¹ : GL (Fin n₁) R).val (p.2⁻¹ : GL (Fin n₂) R).val
      val_inv := by
        rw [blockHermitianSum_mul, Units.mul_inv, Units.mul_inv, blockHermitianSum_one]
      inv_val := by
        rw [blockHermitianSum_mul, Units.inv_mul, Units.inv_mul, blockHermitianSum_one] }
  map_one' := Units.ext (blockHermitianSum_one n₁ n₂ R)
  map_mul' p q := Units.ext (blockHermitianSum_mul p.1.val q.1.val p.2.val q.2.val).symm

/-- Underlying matrix of `blockDiagGLHom n₁ n₂ R p`. -/
theorem coe_blockDiagGLHom {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (p : GL (Fin n₁) R × GL (Fin n₂) R) :
    (blockDiagGLHom n₁ n₂ R p : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R) =
      blockHermitianSum p.1.val p.2.val := by rfl

/-- `blockDiagGLHom n₁ n₂ R` is injective for every commutative ring $R$. -/
theorem blockDiagGLHom_injective (n₁ n₂ : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (blockDiagGLHom n₁ n₂ R) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hEq
  obtain ⟨h₁_val, h₂_val⟩ := blockHermitianSum_inj.mp (congrArg Units.val hEq)
  exact Prod.ext (Units.ext h₁_val) (Units.ext h₂_val)

/-- Block-diagonal unitary product embedding
$\mathrm{U}(J_1) \times \mathrm{U}(J_2) \to \mathrm{U}(J_1 \oplus J_2)$ over any commutative
`StarRing`. -/
def unitarySimilitudeProdHom {n₁ n₂ : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    UnitarySimilitude.U J₁ × UnitarySimilitude.U J₂ →*
      UnitarySimilitude.U (blockHermitianSum J₁ J₂) where
  toFun p :=
    ⟨blockDiagGLHom n₁ n₂ R (p.1.1, p.2.1), by
      rw [UnitarySimilitude.mem_U_iff, coe_blockDiagGLHom, conjTranspose_blockHermitianSum,
        blockHermitianSum_mul, blockHermitianSum_mul,
        UnitarySimilitude.mem_U_iff.mp p.1.2, UnitarySimilitude.mem_U_iff.mp p.2.2]⟩
  map_one' := Subtype.ext (map_one (blockDiagGLHom n₁ n₂ R))
  map_mul' p q := Subtype.ext (map_mul (blockDiagGLHom n₁ n₂ R) (p.1.1, p.2.1) (q.1.1, q.2.1))

/-- `unitarySimilitudeProdHom J₁ J₂` is injective over every commutative `StarRing`. -/
theorem unitarySimilitudeProdHom_injective {n₁ n₂ : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (J₁ : Matrix (Fin n₁) (Fin n₁) R) (J₂ : Matrix (Fin n₂) (Fin n₂) R) :
    Function.Injective (unitarySimilitudeProdHom J₁ J₂) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hEq
  have hGL := blockDiagGLHom_injective n₁ n₂ R (congrArg Subtype.val hEq)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hGL)) (Subtype.ext (congrArg Prod.snd hGL))

/-- **Endoscopic unitary product group embedding**: for any CM field $E$, matrices
$J_1 \in M_{n_1}(E)$ and $J_2 \in M_{n_2}(E)$, and commutative $E^+$-algebra $A$, embeds
$\mathrm{U}(J_1)(E \otimes_{E^+} A) \times \mathrm{U}(J_2)(E \otimes_{E^+} A)$ block-diagonally
into $\mathrm{U}(J_1 \oplus J_2)(E \otimes_{E^+} A)$. -/
def endoscopicUnitaryProdHom {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n₁ n₂ : ℕ} (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    cmUnitaryGroup E J₁ A × cmUnitaryGroup E J₂ A →*
      cmUnitaryGroup E (blockHermitianSum J₁ J₂) A where
  toFun p :=
    ⟨blockDiagGLHom n₁ n₂ (TensorProduct (maximalRealSubfield E) E A) (p.1.1, p.2.1), by
      let _ : StarRing (TensorProduct (maximalRealSubfield E) E A) :=
        cmTensorStarRing E A
      let inc : E →+* TensorProduct (maximalRealSubfield E) E A :=
        (Algebra.TensorProduct.includeLeft :
          E →ₐ[maximalRealSubfield E] TensorProduct (maximalRealSubfield E) E A).toRingHom
      change blockDiagGLHom n₁ n₂ _ (p.1.1, p.2.1) ∈
        UnitarySimilitude.U ((blockHermitianSum J₁ J₂).map inc)
      rw [UnitarySimilitude.mem_U_iff, coe_blockDiagGLHom,
        blockHermitianSum_map J₁ J₂ inc (map_zero inc), conjTranspose_blockHermitianSum,
        blockHermitianSum_mul, blockHermitianSum_mul,
        UnitarySimilitude.mem_U_iff.mp p.1.2, UnitarySimilitude.mem_U_iff.mp p.2.2]⟩
  map_one' := Subtype.ext (map_one (blockDiagGLHom n₁ n₂ _))
  map_mul' p q := Subtype.ext (map_mul (blockDiagGLHom n₁ n₂ _) (p.1.1, p.2.1) (q.1.1, q.2.1))

/-- Underlying matrix formula for `endoscopicUnitaryProdHom J₁ J₂ A p`. -/
theorem coe_endoscopicUnitaryProdHom {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n₁ n₂ : ℕ} (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A]
    (p : cmUnitaryGroup E J₁ A × cmUnitaryGroup E J₂ A) :
    ((endoscopicUnitaryProdHom J₁ J₂ A p).1 :
      Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (TensorProduct (maximalRealSubfield E) E A)) =
      blockHermitianSum p.1.1.val p.2.1.val := by rfl

/-- **Injectivity of `endoscopicUnitaryProdHom`** over every commutative $E^+$-algebra $A$. -/
theorem endoscopicUnitaryProdHom_injective {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n₁ n₂ : ℕ} (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    Function.Injective (endoscopicUnitaryProdHom J₁ J₂ A) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hEq
  have hGL := blockDiagGLHom_injective n₁ n₂
    (TensorProduct (maximalRealSubfield E) E A) (congrArg Subtype.val hEq)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hGL)) (Subtype.ext (congrArg Prod.snd hGL))

private lemma matLiftOfNonUnitalU_blockHermitianSum {n₁ n₂ : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (e : R →ₙ+* S)
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R) :
    matLiftOfNonUnitalU (n₁ + n₂) e (blockHermitianSum A₁ A₂) =
      blockHermitianSum (matLiftOfNonUnitalU n₁ e A₁)
        (matLiftOfNonUnitalU n₂ e A₂) := by
  have hlift : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (a b : Fin m),
      matLiftOfNonUnitalU m e M a b =
        (1 : Matrix (Fin m) (Fin m) S) a b + e (M a b - (1 : Matrix (Fin m) (Fin m) R) a b) :=
    fun _ _ _ ↦ rfl
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j
  · simp [blockHermitianSum, hlift, Matrix.one_apply]
  · have hne : Fin.castAdd n₂ i₁ ≠ Fin.natAdd n₁ j₂ := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp [blockHermitianSum, hlift, hne]
  · have hne : Fin.natAdd n₁ i₂ ≠ Fin.castAdd n₂ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp [blockHermitianSum, hlift, hne]
  · simp [blockHermitianSum, hlift, Matrix.one_apply]

private lemma unitaryLiftOfCMLinear_endoscopicUnitaryProdHom
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    {B₁ B₂ : Type*} [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂] (e : B₁ →ₙ+* B₂)
    (he_lin : ∀ (r : maximalRealSubfield E) (b : B₁),
      e (algebraMap (maximalRealSubfield E) B₁ r * b) =
        algebraMap (maximalRealSubfield E) B₂ r * e b)
    (p : cmUnitaryGroup E J₁ B₁ × cmUnitaryGroup E J₂ B₁) :
    unitaryLiftOfCMLinear E (blockHermitianSum J₁ J₂) e he_lin
        (endoscopicUnitaryProdHom J₁ J₂ B₁ p) =
      endoscopicUnitaryProdHom J₁ J₂ B₂
        (unitaryLiftOfCMLinear E J₁ e he_lin p.1,
         unitaryLiftOfCMLinear E J₂ e he_lin p.2) := by
  apply Subtype.ext; apply Units.ext
  exact matLiftOfNonUnitalU_blockHermitianSum
    (tensorNonUnitalLiftAux (E₀ := E) e he_lin) p.1.1.val p.2.1.val

/-- **Compatibility of `endoscopicUnitaryProdHom` with `uOfAdicCompletion`**. -/
theorem uOfAdicCompletion_endoscopicUnitaryProdHom
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (p : cmUnitaryGroup E J₁ (v.adicCompletion (maximalRealSubfield E)) ×
      cmUnitaryGroup E J₂ (v.adicCompletion (maximalRealSubfield E))) :
    uOfAdicCompletion E (blockHermitianSum J₁ J₂) v
        (endoscopicUnitaryProdHom J₁ J₂ (v.adicCompletion (maximalRealSubfield E)) p) =
      endoscopicUnitaryProdHom J₁ J₂
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
        (uOfAdicCompletion E J₁ v p.1,
         uOfAdicCompletion E J₂ v p.2) :=
  unitaryLiftOfCMLinear_endoscopicUnitaryProdHom J₁ J₂ _ _ p

/-- Homomorphism-level compatibility between `uOfAdicCompletion` and `endoscopicUnitaryProdHom`. -/
theorem uOfAdicCompletion_comp_endoscopicUnitaryProdHom
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    (uOfAdicCompletion E (blockHermitianSum J₁ J₂) v).comp
        (endoscopicUnitaryProdHom J₁ J₂ (v.adicCompletion (maximalRealSubfield E))) =
      (endoscopicUnitaryProdHom J₁ J₂
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).comp
        ((uOfAdicCompletion E J₁ v).prodMap
          (uOfAdicCompletion E J₂ v)) :=
  MonoidHom.ext (uOfAdicCompletion_endoscopicUnitaryProdHom J₁ J₂ v)

/-- **Compatibility of `endoscopicUnitaryProdHom` with `uOfCompletion`**. -/
theorem uOfCompletion_endoscopicUnitaryProdHom
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (v : InfinitePlace (maximalRealSubfield E))
    (p : cmUnitaryGroup E J₁ v.Completion ×
      cmUnitaryGroup E J₂ v.Completion) :
    uOfCompletion E (blockHermitianSum J₁ J₂) v
        (endoscopicUnitaryProdHom J₁ J₂ v.Completion p) =
      endoscopicUnitaryProdHom J₁ J₂
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))
        (uOfCompletion E J₁ v p.1,
         uOfCompletion E J₂ v p.2) :=
  unitaryLiftOfCMLinear_endoscopicUnitaryProdHom J₁ J₂ _ _ p

/-- Homomorphism-level compatibility between `uOfCompletion` and `endoscopicUnitaryProdHom`. -/
theorem uOfCompletion_comp_endoscopicUnitaryProdHom
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin n₁) (Fin n₁) E) (J₂ : Matrix (Fin n₂) (Fin n₂) E)
    (v : InfinitePlace (maximalRealSubfield E)) :
    (uOfCompletion E (blockHermitianSum J₁ J₂) v).comp
        (endoscopicUnitaryProdHom J₁ J₂ v.Completion) =
      (endoscopicUnitaryProdHom J₁ J₂
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).comp
        ((uOfCompletion E J₁ v).prodMap
          (uOfCompletion E J₂ v)) :=
  MonoidHom.ext (uOfCompletion_endoscopicUnitaryProdHom J₁ J₂ v)

end BlockHermitianAndEndoscopicGroup

/-! ### 2. Rogawski–Labesse Endoscopic Parity Sign and Weil/Satake Twisting -/

section EndoscopicParitySign

/-- **Rogawski–Labesse endoscopic parity defect** $(-1)^{n - m} \in \mathbb{Z}^\times$ controlling
whether endoscopic transfer of $\mathrm{U}(m)$ into rank $n$ uses standard ($+1$) or
conjugate-symplectic $\mu_E$-twisted ($-1$) base change (Rogawski 1990, §4.6; Labesse 2011, §2.6).
-/
@[expose] def endoscopicParitySign (n m : ℕ) : ℤˣ := (-1 : ℤˣ) ^ ((n : ℤ) - (m : ℤ))

/-- When $m \le n$, `endoscopicParitySign n m` agrees with `(-1 : ℤˣ) ^ (n - m)`. -/
theorem endoscopicParitySign_of_le {n m : ℕ} (hmn : m ≤ n) :
    endoscopicParitySign n m = (-1 : ℤˣ) ^ (n - m) := by
  rw [endoscopicParitySign, ← Int.ofNat_sub hmn, zpow_natCast]

/-- Trivial parity defect at equal rank $m = n$. -/
@[simp] theorem endoscopicParitySign_self (n : ℕ) : endoscopicParitySign n n = 1 := by
  simp [endoscopicParitySign]

/-- Involutivity `endoscopicParitySign n m ^ 2 = 1` in $\mathbb{Z}^\times$. -/
theorem endoscopicParitySign_sq (n m : ℕ) : endoscopicParitySign n m ^ 2 = 1 := by
  rw [endoscopicParitySign, ← zpow_natCast, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  have h1 : (-1 : ℤˣ) ^ ((2 : ℕ) : ℤ) = 1 := by apply Units.ext; norm_num
  rw [h1, _root_.one_zpow]

/-- Self-inversion `(endoscopicParitySign n m)⁻¹ = endoscopicParitySign n m`. -/
theorem endoscopicParitySign_inv (n m : ℕ) :
    (endoscopicParitySign n m)⁻¹ = endoscopicParitySign n m :=
  inv_eq_of_mul_eq_one_left (by rw [← sq]; exact endoscopicParitySign_sq n m)

/-- Symmetry `endoscopicParitySign n m = endoscopicParitySign m n`. -/
theorem endoscopicParitySign_symm (n m : ℕ) :
    endoscopicParitySign n m = endoscopicParitySign m n := by
  have hneg : (m : ℤ) - (n : ℤ) = -((n : ℤ) - (m : ℤ)) := by ring
  rw [endoscopicParitySign, endoscopicParitySign, hneg, _root_.zpow_neg]
  exact (endoscopicParitySign_inv n m).symm

/-- Transitive cocycle law across arbitrary ranks $n, m, k \in \mathbb{N}$. -/
theorem endoscopicParitySign_trans (n m k : ℕ) :
    endoscopicParitySign n m * endoscopicParitySign m k = endoscopicParitySign n k := by
  rw [endoscopicParitySign, endoscopicParitySign, endoscopicParitySign, ← _root_.zpow_add]
  congr 1; ring

/-- First-factor parity defect `endoscopicParitySign (n₁ + n₂) n₁ = (-1) ^ n₂`. -/
@[simp] theorem endoscopicParitySign_add_left (n₁ n₂ : ℕ) :
    endoscopicParitySign (n₁ + n₂) n₁ = (-1 : ℤˣ) ^ n₂ := by
  rw [endoscopicParitySign]
  have hexp : ((n₁ + n₂ : ℕ) : ℤ) - (n₁ : ℤ) = (n₂ : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast]

/-- Second-factor parity defect `endoscopicParitySign (n₁ + n₂) n₂ = (-1) ^ n₁`. -/
@[simp] theorem endoscopicParitySign_add_right (n₁ n₂ : ℕ) :
    endoscopicParitySign (n₁ + n₂) n₂ = (-1 : ℤˣ) ^ n₁ := by
  rw [endoscopicParitySign]
  have hexp : ((n₁ + n₂ : ℕ) : ℤ) - (n₂ : ℤ) = (n₁ : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast]

/-- Complex cast formula `(((endoscopicParitySign n m : ℤˣ) : ℤ) : ℂ) = (-1) ^ (n - m)`. -/
theorem coe_complex_endoscopicParitySign (n m : ℕ) :
    (((endoscopicParitySign n m : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ)) := by
  let φ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
  change (φ ((-1 : ℤˣ) ^ ((n : ℤ) - (m : ℤ))) : ℂ) = (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ))
  have hφ : φ (-1 : ℤˣ) = (-1 : ℂˣ) := by ext; simp [φ]
  rw [map_zpow, hφ]
  rcases (n : ℤ) - (m : ℤ) with k | k
  · simp [Units.val_pow_eq_pow_val]
  · simp [zpow_negSucc, Units.val_pow_eq_pow_val]

/-- Parity criterion: `endoscopicParitySign n m = 1` iff $n - m \in \mathbb{Z}$ is even. -/
theorem endoscopicParitySign_eq_one_iff (n m : ℕ) :
    endoscopicParitySign n m = 1 ↔ Even ((n : ℤ) - (m : ℤ)) := by
  have hcast : endoscopicParitySign n m = 1 ↔
      (((endoscopicParitySign n m : ℤˣ) : ℤ) : ℂ) = 1 := by
    rw [Units.ext_iff, Units.val_one]
    exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by exact_mod_cast h⟩
  rw [hcast, coe_complex_endoscopicParitySign]
  rcases Int.even_or_odd ((n : ℤ) - (m : ℤ)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpow : (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ)) = 1 := by
      rw [show (n : ℤ) - (m : ℤ) = 2 * k by omega, _root_.zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]
    exact ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ hpow⟩
  · have hpow : (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ)) = -1 := by
      rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, zpow_one, one_mul]
    exact ⟨fun h1 ↦ False.elim (by rw [hpow] at h1; norm_num at h1),
      fun hev ↦ absurd hev (Int.not_even_iff_odd.mpr ⟨k, hk⟩)⟩

/-- **Central parity shift identity**: multiplying the rank-$m$ Weil central sign $(-1)^{m - 1}$ by
the endoscopic parity defect $(-1)^{n - m}$ produces the rank-$n$ Weil central sign
$(-1)^{n - 1}$. -/
theorem neg_one_zpow_endoscopic_shift (n m : ℕ) :
    (-1 : ℂ) ^ ((m : ℤ) - 1) * (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ)) = (-1 : ℂ) ^ ((n : ℤ) - 1) := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring

/-- **Archimedean Weil parity compatibility**: twisting `archimedeanWeilWeightChar` at $-1 \in
\mathbb{C}^\times$ on a rank-$m$ factor by `endoscopicParitySign n m` matches the central sign of
`archimedeanWeilWeightChar` at $-1 \in \mathbb{C}^\times$ in ambient rank $n$. -/
theorem archimedeanWeilWeightChar_neg_one_mul_endoscopicParitySign
    {E : Type*} [Field E] {n m : ℕ}
    (a_m : (E →+* ℂ) → Fin m → ℤ) (a_n : (E →+* ℂ) → Fin n → ℤ)
    (τ : E →+* ℂ) (k₁ : Fin m) (k₂ : Fin n) :
    (archimedeanWeilWeightChar a_m τ k₁ (-1 : ℂˣ) : ℂ) *
        (((endoscopicParitySign n m : ℤˣ) : ℤ) : ℂ) =
      (archimedeanWeilWeightChar a_n τ k₂ (-1 : ℂˣ) : ℂ) := by
  rw [archimedeanWeilWeightChar_neg_one, archimedeanWeilWeightChar_neg_one,
    coe_complex_endoscopicParitySign]
  exact neg_one_zpow_endoscopic_shift n m

/-- Compatibility of `endoscopicInertSatakeTuple` inverse Satake polynomials with
`endoscopicParitySign`. -/
theorem unramifiedSatakeInvPoly_endoscopicInert_paritySign {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (endoscopicInertSatakeTuple z₁ z₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (inertTwistedSatakeTuple
          (Units.map (Int.castRingHom ℂ).toMonoidHom (endoscopicParitySign (n₁ + n₂) n₁))
          z₁ j : ℂ)) *
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (inertTwistedSatakeTuple
          (Units.map (Int.castRingHom ℂ).toMonoidHom (endoscopicParitySign (n₁ + n₂) n₂))
          z₂ j : ℂ)) := by
  have h₁ : Units.map (Int.castRingHom ℂ).toMonoidHom (endoscopicParitySign (n₁ + n₂) n₁) =
      (-1 : ℂˣ) ^ n₂ := by rw [endoscopicParitySign_add_left, map_pow]; congr 1; ext; simp
  have h₂ : Units.map (Int.castRingHom ℂ).toMonoidHom (endoscopicParitySign (n₁ + n₂) n₂) =
      (-1 : ℂˣ) ^ n₁ := by rw [endoscopicParitySign_add_right, map_pow]; congr 1; ext; simp
  rw [h₁, h₂, unramifiedSatakeInvPoly_endoscopicInertSatakeTuple]

end EndoscopicParitySign

/-! ### 3. Unitary Torus Weyl Discriminant and Endoscopic Cross-Resultant -/

section WeylDiscriminantAndCrossResultant

/-- **Unitary maximal-torus Weyl discriminant**
$\Delta_n(z) = \prod_{0 \le i < j < n} (z_i - z_j)(\overline{z_i} - \overline{z_j})$ on
$(\mathbb{C}^\times)^n$, equal on $\mathrm{U}(1)^n$ to $|D_{\mathrm{U}(n)}(z)|^2$. -/
def unitaryTorusWeylDisc {n : ℕ} (z : Fin n → ℂˣ) : ℂ :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
    ((z p.1 : ℂ) - (z p.2 : ℂ)) * (star (z p.1 : ℂ) - star (z p.2 : ℂ))

/-- **Endoscopic cross-resultant**
$\Delta_{\mathrm{cross}}(z_1, z_2) = \prod_{i, j} (z_{1, i} - z_{2, j})(\overline{z_{1, i}} -
\overline{z_{2, j}})$ between the two blocks of $H = \mathrm{U}(n_1) \times \mathrm{U}(n_2)$ inside
$G = \mathrm{U}(n_1 + n_2)$. -/
def endoscopicCrossResultant {n₁ n₂ : ℕ} (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂,
    ((z₁ i : ℂ) - (z₂ j : ℂ)) * (star (z₁ i : ℂ) - star (z₂ j : ℂ))

/-- Nonnegative real **Kottwitz–Shelstad discriminant ratio**
$|D_G(\gamma_G) / D_H(\gamma_H)|^{1/2} = \prod_{i, j} \|z_{1, i} - z_{2, j}\|$ for
$\gamma_H = (z_1, z_2)$ (Kottwitz–Shelstad 1999, §2.1; Labesse 2011, §2.6). -/
def endoscopicDiscriminantRatio {n₁ n₂ : ℕ} (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) : ℝ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, ‖(z₁ i : ℂ) - (z₂ j : ℂ)‖

private lemma diff_mul_star_diff_eq_norm_sq (w₁ w₂ : ℂ) :
    (w₁ - w₂) * (star w₁ - star w₂) = ((‖w₁ - w₂‖ ^ 2 : ℝ) : ℂ) := by
  have hst : star w₁ - star w₂ = (starRingEnd ℂ) (w₁ - w₂) := (star_sub w₁ w₂).symm
  rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma diff_mul_star_diff_comm (w₁ w₂ : ℂ) :
    (w₁ - w₂) * (star w₁ - star w₂) = (w₂ - w₁) * (star w₂ - star w₁) := by ring

private lemma diff_mul_star_diff_ne_zero_iff {u₁ u₂ : ℂˣ} :
    ((u₁ : ℂ) - (u₂ : ℂ)) * (star (u₁ : ℂ) - star (u₂ : ℂ)) ≠ 0 ↔ u₁ ≠ u₂ := by
  rw [mul_ne_zero_iff, ← star_sub, star_ne_zero, and_self, sub_ne_zero, ne_eq, Units.val_inj]

/-- At rank $n = 0$, `unitaryTorusWeylDisc` equals $1$. -/
@[simp] theorem unitaryTorusWeylDisc_zero (z : Fin 0 → ℂˣ) : unitaryTorusWeylDisc z = 1 := by
  simp [unitaryTorusWeylDisc]

/-- At rank $n = 1$, `unitaryTorusWeylDisc` equals $1$ (no root pairs $i < j$). -/
@[simp] theorem unitaryTorusWeylDisc_one (z : Fin 1 → ℂˣ) : unitaryTorusWeylDisc z = 1 := by
  have hemp : (Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2) = ∅ := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j; simp
  simp [unitaryTorusWeylDisc, hemp]

/-- Explicit rank-$2$ formula for `unitaryTorusWeylDisc`. -/
theorem unitaryTorusWeylDisc_two (z : Fin 2 → ℂˣ) :
    unitaryTorusWeylDisc z = ((z 0 : ℂ) - (z 1 : ℂ)) * (star (z 0 : ℂ) - star (z 1 : ℂ)) := by
  have hsing : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [unitaryTorusWeylDisc, hsing, Finset.prod_singleton]

/-- Norm-squared positive real representation of `unitaryTorusWeylDisc`. -/
theorem unitaryTorusWeylDisc_eq_prod_norm_sq {n : ℕ} (z : Fin n → ℂˣ) :
    unitaryTorusWeylDisc z =
      ((∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        ‖(z p.1 : ℂ) - (z p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [unitaryTorusWeylDisc, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ diff_mul_star_diff_eq_norm_sq (z p.1) (z p.2)

/-- `endoscopicDiscriminantRatio z₁ z₂` is always nonnegative. -/
theorem endoscopicDiscriminantRatio_nonneg {n₁ n₂ : ℕ} (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    0 ≤ endoscopicDiscriminantRatio z₁ z₂ :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- Exact relation `endoscopicCrossResultant z₁ z₂ = (endoscopicDiscriminantRatio z₁ z₂) ^ 2`. -/
theorem endoscopicCrossResultant_eq_discriminantRatio_sq {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    endoscopicCrossResultant z₁ z₂ = ((endoscopicDiscriminantRatio z₁ z₂ ^ 2 : ℝ) : ℂ) := by
  rw [endoscopicCrossResultant, endoscopicDiscriminantRatio, ← Finset.prod_pow]
  simp only [← Finset.prod_pow, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ diff_mul_star_diff_eq_norm_sq (z₁ i) (z₂ j)

private lemma star_eq_inv_of_norm_eq_one {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    star (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := by
  have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
    change (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ u.ne_zero (hmul.trans (Units.mul_inv u).symm)

private lemma unit_diff_mul_inv_diff {u₁ u₂ : ℂˣ} (hu₁ : ‖(u₁ : ℂ)‖ = 1)
    (hu₂ : ‖(u₂ : ℂ)‖ = 1) :
    ((u₁ : ℂ) - (u₂ : ℂ)) * (star (u₁ : ℂ) - star (u₂ : ℂ)) =
      (1 - (u₁ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ)) * (1 - (u₂ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ)) := by
  rw [star_eq_inv_of_norm_eq_one hu₁, star_eq_inv_of_norm_eq_one hu₂]
  have h1 : (u₁ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv u₁
  have h2 : (u₂ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv u₂
  calc
    ((u₁ : ℂ) - (u₂ : ℂ)) * (((u₁⁻¹ : ℂˣ) : ℂ) - ((u₂⁻¹ : ℂˣ) : ℂ))
        = (u₁ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ) + (u₂ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ) -
            (u₁ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ) - (u₂ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ) := by ring
    _ = 1 - (u₁ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ) - (u₂ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ) +
          ((u₁ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ)) * ((u₂ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ)) := by rw [h1, h2]; ring
    _ = (1 - (u₁ : ℂ) * ((u₂⁻¹ : ℂˣ) : ℂ)) * (1 - (u₂ : ℂ) * ((u₁⁻¹ : ℂˣ) : ℂ)) := by ring

/-- **Compact-torus root-product formula for `endoscopicCrossResultant`**: on
$\mathrm{U}(1)^{n_1} \times \mathrm{U}(1)^{n_2}$, `endoscopicCrossResultant z₁ z₂` equals
$\prod_{i, j} (1 - z_{1, i} z_{2, j}^{-1})(1 - z_{2, j} z_{1, i}^{-1})$. -/
theorem endoscopicCrossResultant_of_norm_eq_one {n₁ n₂ : ℕ}
    {z₁ : Fin n₁ → ℂˣ} {z₂ : Fin n₂ → ℂˣ}
    (hz₁ : ∀ i : Fin n₁, ‖(z₁ i : ℂ)‖ = 1) (hz₂ : ∀ j : Fin n₂, ‖(z₂ j : ℂ)‖ = 1) :
    endoscopicCrossResultant z₁ z₂ =
      ∏ i : Fin n₁, ∏ j : Fin n₂,
        (1 - (z₁ i : ℂ) * (((z₂ j)⁻¹ : ℂˣ) : ℂ)) *
          (1 - (z₂ j : ℂ) * (((z₁ i)⁻¹ : ℂˣ) : ℂ)) := by
  rw [endoscopicCrossResultant]
  exact Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ unit_diff_mul_inv_diff (hz₁ i) (hz₂ j)

/-- **Compact-torus root-product formula for `unitaryTorusWeylDisc`**: on $\mathrm{U}(1)^n$,
`unitaryTorusWeylDisc z` equals $\prod_{i < j} (1 - z_i z_j^{-1})(1 - z_j z_i^{-1})$. -/
theorem unitaryTorusWeylDisc_of_norm_eq_one {n : ℕ} {z : Fin n → ℂˣ}
    (hz : ∀ k : Fin n, ‖(z k : ℂ)‖ = 1) :
    unitaryTorusWeylDisc z =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (1 - (z p.1 : ℂ) * (((z p.2)⁻¹ : ℂˣ) : ℂ)) *
          (1 - (z p.2 : ℂ) * (((z p.1)⁻¹ : ℂˣ) : ℂ)) := by
  rw [unitaryTorusWeylDisc]
  exact Finset.prod_congr rfl fun p _ ↦ unit_diff_mul_inv_diff (hz p.1) (hz p.2)

private def orderFinPair {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

private lemma orderFinPair_fst_lt_snd {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (orderFinPair a b).1 < (orderFinPair a b).2 := by
  unfold orderFinPair; split_ifs with hlt
  · exact hlt
  · exact (lt_or_gt_of_ne hab).resolve_left hlt

private lemma orderFinPair_perm_involutive {n : ℕ} (σ : Equiv.Perm (Fin n))
    {p : Fin n × Fin n} (hp : p.1 < p.2) :
    orderFinPair (σ.symm (orderFinPair (σ p.1) (σ p.2)).1)
      (σ.symm (orderFinPair (σ p.1) (σ p.2)).2) = p := by
  rcases p with ⟨i, j⟩
  dsimp only at hp
  unfold orderFinPair; split_ifs with h1 h2 h3
  · simp
  · exfalso; simp only [Equiv.symm_apply_apply] at h2; exact h2 hp
  · exfalso; simp only [Equiv.symm_apply_apply] at h3; exact lt_asymm hp h3
  · simp

/-- **Full Weyl group $S_n$-invariance of `unitaryTorusWeylDisc`**: permuting torus coordinates by
any $\sigma \in S_n$ leaves `unitaryTorusWeylDisc` unchanged. -/
theorem unitaryTorusWeylDisc_comp_perm {n : ℕ} (z : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n)) :
    unitaryTorusWeylDisc (z ∘ σ) = unitaryTorusWeylDisc z := by
  let U : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)
  change ∏ p ∈ U, ((z (σ p.1) : ℂ) - (z (σ p.2) : ℂ)) *
      (star (z (σ p.1) : ℂ) - star (z (σ p.2) : ℂ)) =
    ∏ q ∈ U, ((z q.1 : ℂ) - (z q.2 : ℂ)) * (star (z q.1 : ℂ) - star (z q.2 : ℂ))
  refine Finset.prod_bij (fun p _ ↦ orderFinPair (σ p.1) (σ p.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      orderFinPair_fst_lt_snd (σ.injective.ne (Finset.mem_filter.mp hp).2.ne)⟩
  · have hinv := congrArg (fun r : Fin n × Fin n ↦ orderFinPair (σ.symm r.1) (σ.symm r.2)) hEq
    rwa [orderFinPair_perm_involutive σ (Finset.mem_filter.mp hp₁).2,
      orderFinPair_perm_involutive σ (Finset.mem_filter.mp hp₂).2] at hinv
  · have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    let p₀ := orderFinPair (σ.symm q.1) (σ.symm q.2)
    refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      orderFinPair_fst_lt_snd (σ.symm.injective.ne hlt.ne)⟩, ?_⟩
    simpa [p₀] using orderFinPair_perm_involutive σ.symm hlt
  · unfold orderFinPair; split_ifs
    · rfl
    · exact diff_mul_star_diff_comm (z (σ p.1)) (z (σ p.2))

/-- **Endoscopic Weyl group $W_H = S_{n_1} \times S_{n_2}$-invariance of
`endoscopicCrossResultant`**. -/
theorem endoscopicCrossResultant_comp_perm {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    endoscopicCrossResultant (z₁ ∘ σ₁) (z₂ ∘ σ₂) = endoscopicCrossResultant z₁ z₂ := by
  dsimp only [endoscopicCrossResultant, Function.comp_apply]
  rw [Equiv.prod_comp σ₁ (fun i ↦ ∏ j : Fin n₂,
    ((z₁ i : ℂ) - (z₂ (σ₂ j) : ℂ)) * (star (z₁ i : ℂ) - star (z₂ (σ₂ j) : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦ Equiv.prod_comp σ₂
    (fun j ↦ ((z₁ i : ℂ) - (z₂ j : ℂ)) * (star (z₁ i : ℂ) - star (z₂ j : ℂ)))

/-- Factor-swap symmetry `endoscopicCrossResultant z₂ z₁ = endoscopicCrossResultant z₁ z₂`. -/
theorem endoscopicCrossResultant_comm {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    endoscopicCrossResultant z₂ z₁ = endoscopicCrossResultant z₁ z₂ := by
  dsimp only [endoscopicCrossResultant]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ diff_mul_star_diff_comm (z₂ j) (z₁ i)

/-- $W_H = S_{n_1} \times S_{n_2}$-invariance of `endoscopicDiscriminantRatio`. -/
theorem endoscopicDiscriminantRatio_comp_perm {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    endoscopicDiscriminantRatio (z₁ ∘ σ₁) (z₂ ∘ σ₂) = endoscopicDiscriminantRatio z₁ z₂ := by
  dsimp only [endoscopicDiscriminantRatio, Function.comp_apply]
  rw [Equiv.prod_comp σ₁ (fun i ↦ ∏ j : Fin n₂, ‖(z₁ i : ℂ) - (z₂ (σ₂ j) : ℂ)‖)]
  exact Finset.prod_congr rfl fun i _ ↦
    Equiv.prod_comp σ₂ (fun j ↦ ‖(z₁ i : ℂ) - (z₂ j : ℂ)‖)

/-- **Multiplicative block decomposition of the unitary Weyl discriminant**:
$\Delta_{n_1 + n_2}(\mathrm{append}(z_1, z_2)) = \Delta_{n_1}(z_1) \cdot \Delta_{n_2}(z_2) \cdot
\Delta_{\mathrm{cross}}(z_1, z_2)$. -/
theorem unitaryTorusWeylDisc_append {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    unitaryTorusWeylDisc (Fin.append z₁ z₂) =
      unitaryTorusWeylDisc z₁ * unitaryTorusWeylDisc z₂ * endoscopicCrossResultant z₁ z₂ := by
  let z := Fin.append z₁ z₂
  let g : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℂ := fun p ↦
    ((z p.1 : ℂ) - (z p.2 : ℂ)) * (star (z p.1 : ℂ) - star (z p.2 : ℂ))
  let U : Finset (Fin (n₁ + n₂) × Fin (n₁ + n₂)) :=
    (Finset.univ : Finset (Fin (n₁ + n₂) × Fin (n₁ + n₂))).filter (fun p ↦ p.1 < p.2)
  let U₁ := U.filter (fun p ↦ p.1.1 < n₁ ∧ p.2.1 < n₁)
  let U₂ := U.filter (fun p ↦ n₁ ≤ p.1.1 ∧ n₁ ≤ p.2.1)
  let Uc := U.filter (fun p ↦ p.1.1 < n₁ ∧ n₁ ≤ p.2.1)
  have hdisj₁₂ : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2; omega
  have hdisj₁₂c : Disjoint (U₁ ∪ U₂) Uc := Finset.disjoint_left.mpr fun p hp₁₂ hpc ↦ by
    have := (Finset.mem_filter.mp hpc).2
    rcases Finset.mem_union.mp hp₁₂ with hp₁ | hp₂
    · have := (Finset.mem_filter.mp hp₁).2; omega
    · have := (Finset.mem_filter.mp hp₂).2; omega
  have huniv : U₁ ∪ U₂ ∪ Uc = U := by
    ext p
    simp only [U₁, U₂, Uc, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ((⟨hlt, _⟩ | ⟨hlt, _⟩) | ⟨hlt, _⟩) <;> exact hlt, fun hlt ↦ ?_⟩
    have _hp : p.1.1 < p.2.1 := hlt
    by_cases h1 : p.1.1 < n₁
    · by_cases h2 : p.2.1 < n₁
      · exact Or.inl (Or.inl ⟨hlt, h1, h2⟩)
      · exact Or.inr ⟨hlt, h1, Nat.le_of_not_lt h2⟩
    · exact Or.inl (Or.inr ⟨hlt, Nat.le_of_not_lt h1, by omega⟩)
  change ∏ p ∈ U, g p = _
  rw [← huniv, Finset.prod_union hdisj₁₂c, Finset.prod_union hdisj₁₂]
  have hprod₁ : ∏ p ∈ U₁, g p = unitaryTorusWeylDisc z₁ := by
    rw [unitaryTorusWeylDisc]
    refine (Finset.prod_bij
      (fun (q : Fin n₁ × Fin n₁) _ ↦ (Fin.castAdd n₂ q.1, Fin.castAdd n₂ q.2))
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, q.1.2, q.2.2⟩)
      (fun _ _ _ _ hEq ↦ Prod.ext (Fin.castAdd_injective n₁ n₂ (congrArg Prod.fst hEq))
        (Fin.castAdd_injective n₁ n₂ (congrArg Prod.snd hEq)))
      (fun p hp ↦ ?_) (fun _ _ ↦ by simp [g, z, Fin.append_left])).symm
    obtain ⟨hpU, h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨(⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpU).2⟩, by ext <;> rfl⟩
  have hprod₂ : ∏ p ∈ U₂, g p = unitaryTorusWeylDisc z₂ := by
    rw [unitaryTorusWeylDisc]
    refine (Finset.prod_bij
      (fun (q : Fin n₂ × Fin n₂) _ ↦ (Fin.natAdd n₁ q.1, Fin.natAdd n₁ q.2))
      (fun q hq ↦ ?_)
      (fun _ _ _ _ hEq ↦ Prod.ext (Fin.natAdd_injective n₂ n₁ (congrArg Prod.fst hEq))
        (Fin.natAdd_injective n₂ n₁ (congrArg Prod.snd hEq)))
      (fun p hp ↦ ?_) (fun _ _ ↦ by simp [g, z, Fin.append_right])).symm
    · have hnlt : Fin.natAdd n₁ q.1 < Fin.natAdd n₁ q.2 :=
        Nat.add_lt_add_left (Finset.mem_filter.mp hq).2 n₁
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnlt⟩, ?_, ?_⟩ <;>
        simp
    · obtain ⟨hpU, h1, h2⟩ := Finset.mem_filter.mp hp
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hpU).2
      have := p.1.2; have := p.2.2
      let q₀ : Fin n₂ × Fin n₂ := (⟨p.1.1 - n₁, by omega⟩, ⟨p.2.1 - n₁, by omega⟩)
      have hq₀ : q₀.1 < q₀.2 := by change p.1.1 - n₁ < p.2.1 - n₁; omega
      refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀⟩, ?_⟩
      ext <;> dsimp only [q₀, Fin.val_natAdd] <;> omega
  have hprodc : ∏ p ∈ Uc, g p = endoscopicCrossResultant z₁ z₂ := by
    rw [endoscopicCrossResultant,
      ← Fintype.prod_prod_type (fun q : Fin n₁ × Fin n₂ ↦
        ((z₁ q.1 : ℂ) - (z₂ q.2 : ℂ)) * (star (z₁ q.1 : ℂ) - star (z₂ q.2 : ℂ)))]
    refine (Finset.prod_bij
      (fun (q : Fin n₁ × Fin n₂) _ ↦ (Fin.castAdd n₂ q.1, Fin.natAdd n₁ q.2))
      (fun q _ ↦ ?_)
      (fun _ _ _ _ hEq ↦ Prod.ext (Fin.castAdd_injective n₁ n₂ (congrArg Prod.fst hEq))
        (Fin.natAdd_injective n₂ n₁ (congrArg Prod.snd hEq)))
      (fun p hp ↦ ?_) (fun _ _ ↦ by simp [g, z, Fin.append_left, Fin.append_right])).symm
    · have hlt : Fin.castAdd n₂ q.1 < Fin.natAdd n₁ q.2 := by
        change q.1.1 < n₁ + q.2.1; have := q.1.2; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, q.1.2, by simp⟩
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      have := p.2.2
      refine ⟨(⟨p.1.1, h1⟩, ⟨p.2.1 - n₁, by omega⟩), Finset.mem_univ _, ?_⟩
      ext
      · rfl
      · dsimp only [Fin.val_natAdd]; omega
  rw [hprod₁, hprod₂, hprodc]

/-- Quotient formula for the Kottwitz–Shelstad Weyl discriminant ratio on $H$-regular elements:
$\Delta_{n_1 + n_2}(\mathrm{append}(z_1, z_2)) / (\Delta_{n_1}(z_1) \Delta_{n_2}(z_2)) =
\Delta_{\mathrm{cross}}(z_1, z_2)$. -/
theorem unitaryTorusWeylDisc_append_div {n₁ n₂ : ℕ}
    {z₁ : Fin n₁ → ℂˣ} {z₂ : Fin n₂ → ℂˣ}
    (hz₁ : unitaryTorusWeylDisc z₁ ≠ 0) (hz₂ : unitaryTorusWeylDisc z₂ ≠ 0) :
    unitaryTorusWeylDisc (Fin.append z₁ z₂) /
        (unitaryTorusWeylDisc z₁ * unitaryTorusWeylDisc z₂) =
      endoscopicCrossResultant z₁ z₂ := by
  rw [unitaryTorusWeylDisc_append, mul_div_cancel_left₀ _ (mul_ne_zero hz₁ hz₂)]

/-- **Regularity criterion for `unitaryTorusWeylDisc`**: $\Delta_n(z) \ne 0$ if and only if
`Function.Injective z`. -/
theorem unitaryTorusWeylDisc_ne_zero_iff {n : ℕ} (z : Fin n → ℂˣ) :
    unitaryTorusWeylDisc z ≠ 0 ↔ Function.Injective z := by
  rw [unitaryTorusWeylDisc, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj p hp ↦
    diff_mul_star_diff_ne_zero_iff.mpr (hinj.ne (Finset.mem_filter.mp hp).2.ne)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (diff_mul_star_diff_ne_zero_iff.mp
      (h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))) hij
  · exact (diff_mul_star_diff_ne_zero_iff.mp
      (h (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))) hij.symm

/-- **Nonvanishing criterion for `endoscopicCrossResultant`**: $\Delta_{\mathrm{cross}}(z_1, z_2)
\ne 0$ if and only if `∀ i j, z₁ i ≠ z₂ j`. -/
theorem endoscopicCrossResultant_ne_zero_iff {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    endoscopicCrossResultant z₁ z₂ ≠ 0 ↔ ∀ (i : Fin n₁) (j : Fin n₂), z₁ i ≠ z₂ j := by
  simp only [endoscopicCrossResultant, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    diff_mul_star_diff_ne_zero_iff]

/-- Nonvanishing criterion for `endoscopicDiscriminantRatio`. -/
theorem endoscopicDiscriminantRatio_ne_zero_iff {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    endoscopicDiscriminantRatio z₁ z₂ ≠ 0 ↔ ∀ (i : Fin n₁) (j : Fin n₂), z₁ i ≠ z₂ j := by
  simp only [endoscopicDiscriminantRatio, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, norm_ne_zero_iff, sub_ne_zero, ne_eq, Units.val_inj]

/-- **$(G, H)$-regularity characterization**: `Fin.append z₁ z₂` is $G$-regular if and only if
$(z_1, z_2)$ is $H$-regular and has disjoint eigenvalues (`∀ i j, z₁ i ≠ z₂ j`). -/
theorem unitaryTorusWeylDisc_append_ne_zero_iff {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    unitaryTorusWeylDisc (Fin.append z₁ z₂) ≠ 0 ↔
      (unitaryTorusWeylDisc z₁ ≠ 0 ∧ unitaryTorusWeylDisc z₂ ≠ 0) ∧
        ∀ (i : Fin n₁) (j : Fin n₂), z₁ i ≠ z₂ j := by
  rw [unitaryTorusWeylDisc_append, mul_ne_zero_iff, mul_ne_zero_iff,
    endoscopicCrossResultant_ne_zero_iff]

/-- Injectivity form of $(G, H)$-regularity: `unitaryTorusWeylDisc (Fin.append z₁ z₂) ≠ 0` holds if
and only if `z₁` is injective, `z₂` is injective, and `∀ i j, z₁ i ≠ z₂ j`. -/
theorem injective_append_iff_weylDisc {n₁ n₂ : ℕ}
    (z₁ : Fin n₁ → ℂˣ) (z₂ : Fin n₂ → ℂˣ) :
    unitaryTorusWeylDisc (Fin.append z₁ z₂) ≠ 0 ↔
      (Function.Injective z₁ ∧ Function.Injective z₂) ∧
        ∀ (i : Fin n₁) (j : Fin n₂), z₁ i ≠ z₂ j := by
  rw [unitaryTorusWeylDisc_append_ne_zero_iff, unitaryTorusWeylDisc_ne_zero_iff,
    unitaryTorusWeylDisc_ne_zero_iff]

end WeylDiscriminantAndCrossResultant

/-! ### 4. Finite Abelian Kottwitz Cohomology Groups and $\kappa$-Orbital Packet Inversion -/

section KottwitzPacketInversion

/-- **$\kappa$-orbital integral** $O^\kappa(f) = \sum_{a \in A} \kappa(a)\,O_a(f)$ over a stable
conjugacy packet parametrized by a finite abelian Kottwitz group $A = \mathfrak{K}(T / F)$
(Kottwitz–Shelstad 1999, §2; Labesse 2011, §3.1–3.3). -/
def kappaOrbitalIntegral {A : Type*} [CommGroup A] [Fintype A]
    (O : A → ℂ) (κ : A →* ℂˣ) : ℂ :=
  ∑ a : A, (κ a : ℂ) * O a

/-- **Stable orbital integral** $SO(f) = \sum_{a \in A} O_a(f)$ across a stable conjugacy packet. -/
def stableOrbitalIntegral {A : Type*} [Fintype A] (O : A → ℂ) : ℂ :=
  ∑ a : A, O a

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity n).ge

/-- Canonical `Finset` of all endoscopic complex characters $\kappa : A \to_* \mathbb{C}^\times$ on
a finite abelian Kottwitz group $A = \mathfrak{K}(T / F)$. -/
def kottwitzDualFinset (A : Type*) [CommGroup A] [Fintype A] : Finset (A →* ℂˣ) := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  let fA : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
  exact @Finset.univ (A →* ℂˣ) fA

/-- Every homomorphism $\kappa : A \to_* \mathbb{C}^\times$ belongs to `kottwitzDualFinset A`. -/
@[simp] theorem mem_kottwitzDualFinset {A : Type*} [CommGroup A] [Fintype A] (κ : A →* ℂˣ) :
    κ ∈ kottwitzDualFinset A := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  let fA : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
  exact @Finset.mem_univ (A →* ℂˣ) fA κ

/-- The number of complex characters $A \to_* \mathbb{C}^\times$ equals $|A|$. -/
theorem natCard_monoidHom_complexUnits (A : Type*) [CommGroup A] [Fintype A] :
    Nat.card (A →* ℂˣ) = Fintype.card A := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ, Nat.card_eq_fintype_card]

/-- `kottwitzDualFinset A` has cardinality `Fintype.card A`. -/
@[simp] theorem card_kottwitzDualFinset (A : Type*) [CommGroup A] [Fintype A] :
    (kottwitzDualFinset A).card = Fintype.card A := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  let fA : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
  change (@Finset.univ (A →* ℂˣ) fA).card = Fintype.card A
  rw [@Finset.card_univ (A →* ℂˣ) fA, ← @Nat.card_eq_fintype_card (A →* ℂˣ) fA,
    natCard_monoidHom_complexUnits]

/-- Under any `Fintype (A →* ℂˣ)` instance, `Fintype.card (A →* ℂˣ) = Fintype.card A`. -/
theorem card_monoidHom_complexUnits (A : Type*) [CommGroup A] [Fintype A] [Fintype (A →* ℂˣ)] :
    Fintype.card (A →* ℂˣ) = Fintype.card A := by
  rw [← Nat.card_eq_fintype_card, natCard_monoidHom_complexUnits]

private lemma sum_kottwitzDualFinset_eq_univ {A : Type*} [CommGroup A] [Fintype A]
    [Fintype (A →* ℂˣ)] (g : (A →* ℂˣ) → ℂ) :
    (∑ κ ∈ kottwitzDualFinset A, g κ) = ∑ κ : A →* ℂˣ, g κ := by
  rw [show kottwitzDualFinset A = Finset.univ by ext κ; simp]

/-- **Separation of Kottwitz classes by complex characters**: for every $a \ne 1$ in $A$, there
exists $\kappa : A \to_* \mathbb{C}^\times$ with $\kappa(a) \ne 1$. -/
theorem exists_char_apply_ne_one {A : Type*} [CommGroup A] [Finite A] {a : A} (ha : a ≠ 1) :
    ∃ κ : A →* ℂˣ, κ a ≠ 1 := by
  have := Fintype.ofFinite A
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha

/-- Every character value $\kappa(a)$ of a finite abelian group has complex norm $1$. -/
@[simp] theorem norm_char_apply {A : Type*} [CommGroup A] [Finite A] (κ : A →* ℂˣ) (a : A) :
    ‖(κ a : ℂ)‖ = 1 := by
  have := Fintype.ofFinite A
  have hexp : κ a ^ Fintype.card A = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, hexp, Units.val_one]) Fintype.card_ne_zero

/-- Complex conjugation inverts every character value: $\overline{\kappa(a)} = \kappa(a)^{-1}$. -/
theorem star_char_apply {A : Type*} [CommGroup A] [Finite A] (κ : A →* ℂˣ) (a : A) :
    star (κ a : ℂ) = (((κ a)⁻¹ : ℂˣ) : ℂ) :=
  star_eq_inv_of_norm_eq_one (norm_char_apply κ a)

/-- **First character orthogonality relation on $A$**: summing $\kappa(a)$ over $a \in A$ yields
$|A|$ when $\kappa = 1$ and $0$ when $\kappa \ne 1$. -/
theorem sum_char_eq_ite {A : Type*} [CommGroup A] [Fintype A]
    [DecidableEq (A →* ℂˣ)] (κ : A →* ℂˣ) :
    (∑ a : A, (κ a : ℂ)) = if κ = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with hκ
  · subst hκ; simp
  · obtain ⟨b, hb⟩ : ∃ b : A, κ b ≠ 1 := by
      by_contra hall
      exact hκ (MonoidHom.ext fun b ↦ Classical.not_not.mp (not_exists.mp hall b))
    have hshift : ∑ a : A, (κ a : ℂ) = (κ b : ℂ) * ∑ a : A, (κ a : ℂ) :=
      ((Equiv.sum_comp (Equiv.mulLeft b) (fun a ↦ (κ a : ℂ))).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ by
          change (κ (b * a) : ℂ) = _; rw [map_mul, Units.val_mul])).trans
        (Finset.mul_sum _ _ _).symm
    have hzero : ((κ b : ℂ) - 1) * ∑ a : A, (κ a : ℂ) = 0 := by linear_combination hshift.symm
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun h ↦ hb (Units.ext h))

/-- Orthogonality of distinct complex characters $\kappa_1, \kappa_2$ summed over $a \in A$. -/
theorem sum_char_inv_mul_eq_ite {A : Type*} [CommGroup A] [Fintype A]
    [DecidableEq (A →* ℂˣ)] (κ₁ κ₂ : A →* ℂˣ) :
    (∑ a : A, (((κ₁ a)⁻¹ : ℂˣ) : ℂ) * (κ₂ a : ℂ)) =
      if κ₁ = κ₂ then (Fintype.card A : ℂ) else 0 := by
  let δ : A →* ℂˣ :=
    { toFun := fun a ↦ (κ₁ a)⁻¹ * κ₂ a, map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul, map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
  have hsum : (∑ a : A, (((κ₁ a)⁻¹ : ℂˣ) : ℂ) * (κ₂ a : ℂ)) = ∑ a : A, (δ a : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦ (Units.val_mul (κ₁ a)⁻¹ (κ₂ a)).symm
  have heq : δ = 1 ↔ κ₁ = κ₂ :=
    ⟨fun h ↦ MonoidHom.ext fun a ↦ _root_.inv_mul_eq_one.mp (DFunLike.congr_fun h a),
      fun h ↦ MonoidHom.ext fun a ↦ by change (κ₁ a)⁻¹ * κ₂ a = 1; rw [h, inv_mul_cancel]⟩
  rw [hsum, sum_char_eq_ite]; split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · rfl

/-- **Second character orthogonality relation**: summing $\kappa(a)$ over `kottwitzDualFinset A`
yields $|A|$ when $a = 1$ and $0$ when $a \ne 1$. -/
theorem sum_dual_char_eq_ite {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A] (a : A) :
    (∑ κ ∈ kottwitzDualFinset A, (κ a : ℂ)) =
      if a = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨φ, hφ⟩ := exists_char_apply_ne_one ha
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
      hasEnoughRootsOfUnity_complex (Monoid.exponent A)
    let _ : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
    rw [sum_kottwitzDualFinset_eq_univ]
    let hmulEquiv : (A →* ℂˣ) ≃ (A →* ℂˣ) :=
      { toFun := fun κ ↦ φ * κ, invFun := fun κ ↦ φ⁻¹ * κ
        left_inv := fun κ ↦ MonoidHom.ext fun x ↦ inv_mul_cancel_left (φ x) (κ x)
        right_inv := fun κ ↦ MonoidHom.ext fun x ↦ mul_inv_cancel_left (φ x) (κ x) }
    have hshift : (∑ κ : A →* ℂˣ, (κ a : ℂ)) = (φ a : ℂ) * ∑ κ : A →* ℂˣ, (κ a : ℂ) :=
      ((Equiv.sum_comp hmulEquiv (fun κ : A →* ℂˣ ↦ (κ a : ℂ))).symm.trans
        (Finset.sum_congr rfl fun κ _ ↦ by
          change ((φ * κ) a : ℂ) = _; rw [MonoidHom.mul_apply, Units.val_mul])).trans
        (Finset.mul_sum _ _ _).symm
    have hzero : ((φ a : ℂ) - 1) * ∑ κ : A →* ℂˣ, (κ a : ℂ) = 0 := by linear_combination hshift.symm
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun h ↦ hφ (Units.ext h))

/-- Dual character orthogonality separating arbitrary elements $a, a_0 \in A$. -/
theorem sum_dual_char_inv_mul_eq_ite {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (a₀ a : A) :
    (∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * (κ a : ℂ)) =
      if a = a₀ then (Fintype.card A : ℂ) else 0 := by
  have hsum : (∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * (κ a : ℂ)) =
      ∑ κ ∈ kottwitzDualFinset A, (κ (a₀⁻¹ * a) : ℂ) :=
    Finset.sum_congr rfl fun κ _ ↦ by rw [map_mul, map_inv, Units.val_mul]
  have heq : a₀⁻¹ * a = 1 ↔ a = a₀ := by rw [_root_.inv_mul_eq_one, eq_comm]
  rw [hsum, sum_dual_char_eq_ite]; split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · rfl

/-- `Finset.univ` form of dual character orthogonality on `A →* ℂˣ`. -/
theorem sum_univ_char_inv_mul_eq_ite {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    [Fintype (A →* ℂˣ)] (a₀ a : A) :
    (∑ κ : A →* ℂˣ, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * (κ a : ℂ)) =
      if a = a₀ then (Fintype.card A : ℂ) else 0 := by
  rw [← sum_kottwitzDualFinset_eq_univ, sum_dual_char_inv_mul_eq_ite]

/-- At $\kappa = 1$, `kappaOrbitalIntegral O 1 = stableOrbitalIntegral O`. -/
@[simp] theorem kappaOrbitalIntegral_one {A : Type*} [CommGroup A] [Fintype A] (O : A → ℂ) :
    kappaOrbitalIntegral O 1 = stableOrbitalIntegral O := by
  simp [kappaOrbitalIntegral, stableOrbitalIntegral]

/-- Translation equivariance of `kappaOrbitalIntegral` under multiplication by $b \in A$. -/
theorem kappaOrbitalIntegral_mul_left {A : Type*} [CommGroup A] [Fintype A]
    (O : A → ℂ) (b : A) (κ : A →* ℂˣ) :
    kappaOrbitalIntegral (fun a ↦ O (b * a)) κ =
      (((κ b)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ := by
  rw [kappaOrbitalIntegral, kappaOrbitalIntegral, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft b) (fun x ↦ (((κ b)⁻¹ : ℂˣ) : ℂ) * ((κ x : ℂ) * O x))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (κ a : ℂ) * O (b * a) = (((κ b)⁻¹ : ℂˣ) : ℂ) * ((κ (b * a) : ℂ) * O (b * a))
  rw [map_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Kottwitz $\kappa$-orbital Fourier inversion (`kottwitzDualFinset` form)**: averaging
$\kappa(a_0)^{-1} O^\kappa(f)$ over $\kappa : A \to_* \mathbb{C}^\times$ recovers $O_{a_0}(f)$. -/
theorem kappaOrbitalIntegral_inversion {A : Type*} [CommGroup A] [Fintype A] (O : A → ℂ) (a₀ : A) :
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ = O a₀ := by
  classical
  have hcard_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hswap : (∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ) =
      (Fintype.card A : ℂ) * O a₀ := by
    calc
      (∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ)
          = ∑ κ ∈ kottwitzDualFinset A, ∑ a : A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * ((κ a : ℂ) * O a) :=
            Finset.sum_congr rfl fun κ _ ↦ by rw [kappaOrbitalIntegral, Finset.mul_sum]
      _ = ∑ a : A, (∑ κ ∈ kottwitzDualFinset A, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * (κ a : ℂ)) * O a := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun κ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ a : A, (if a = a₀ then (Fintype.card A : ℂ) else 0) * O a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [sum_dual_char_inv_mul_eq_ite]
      _ = (Fintype.card A : ℂ) * O a₀ := by
            rw [Finset.sum_eq_single a₀]; · simp
            · exact fun a _ ha ↦ by simp [ha]
            · exact fun hmem ↦ absurd (Finset.mem_univ a₀) hmem
  rw [hswap, inv_mul_cancel_left₀ hcard_ne]

/-- **Kottwitz $\kappa$-orbital Fourier inversion (`Finset.univ` form)** over `A →* ℂˣ`. -/
theorem kappaOrbitalIntegral_inversion_univ {A : Type*} [CommGroup A] [Fintype A]
    [Fintype (A →* ℂˣ)] (O : A → ℂ) (a₀ : A) :
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ : A →* ℂˣ, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ = O a₀ := by
  rw [← sum_kottwitzDualFinset_eq_univ, kappaOrbitalIntegral_inversion]

/-- **Kottwitz $\kappa$-orbital Fourier inversion (`finsum` form)** via `∑ᶠ κ : A →* ℂˣ`. -/
theorem kappaOrbitalIntegral_inversion_finsum {A : Type*} [CommGroup A] [Fintype A]
    (O : A → ℂ) (a₀ : A) :
    (Fintype.card A : ℂ)⁻¹ *
      (∑ᶠ κ : A →* ℂˣ, (((κ a₀)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O κ) = O a₀ := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent A)
  let _ : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
  rw [finsum_eq_sum_of_fintype]; exact kappaOrbitalIntegral_inversion_univ O a₀

/-- **Pre-stabilization decomposition of $O_1(f)$** (Labesse 2011, §3.2–3.3):
$O_1(f) = \frac{1}{|A|} SO(f) + \frac{1}{|A|} \sum_{\kappa \ne 1} O^\kappa(f)$. -/
theorem baseOrbitalIntegral_eq_stable_add_endoscopic {A : Type*} [CommGroup A] [Fintype A]
    [DecidableEq (A →* ℂˣ)] (O : A → ℂ) :
    O 1 = (Fintype.card A : ℂ)⁻¹ * stableOrbitalIntegral O + (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ (kottwitzDualFinset A).erase 1, kappaOrbitalIntegral O κ := by
  have hinv := (kappaOrbitalIntegral_inversion O 1).symm
  simp only [map_one, inv_one, Units.val_one, one_mul] at hinv
  rw [hinv, ← Finset.add_sum_erase (kottwitzDualFinset A) (kappaOrbitalIntegral O)
    (mem_kottwitzDualFinset 1), kappaOrbitalIntegral_one, mul_add]

/-- **Completeness of $\kappa$-orbital integrals**: `O₁ = O₂` iff all $O^\kappa$ agree. -/
theorem kappaOrbitalIntegral_ext_iff {A : Type*} [CommGroup A] [Fintype A] {O₁ O₂ : A → ℂ} :
    (∀ κ : A →* ℂˣ, kappaOrbitalIntegral O₁ κ = kappaOrbitalIntegral O₂ κ) ↔ O₁ = O₂ := by
  refine ⟨fun h ↦ funext fun a₀ ↦ ?_, fun h _ ↦ by rw [h]⟩
  rw [← kappaOrbitalIntegral_inversion O₁ a₀, ← kappaOrbitalIntegral_inversion O₂ a₀]
  congr 1; exact Finset.sum_congr rfl fun κ _ ↦ by rw [h κ]

/-- **Parseval–Plancherel identity for Kottwitz $\kappa$-orbital integrals**:
$\frac{1}{|A|} \sum_{\kappa} \overline{O^\kappa(O_1)}\,O^\kappa(O_2) =
\sum_{a \in A} \overline{O_1(a)}\,O_2(a)$. -/
theorem kappaOrbitalIntegral_parseval {A : Type*} [CommGroup A] [Fintype A] (O₁ O₂ : A → ℂ) :
    (Fintype.card A : ℂ)⁻¹ *
      ∑ κ ∈ kottwitzDualFinset A,
        star (kappaOrbitalIntegral O₁ κ) * kappaOrbitalIntegral O₂ κ =
      ∑ a : A, star (O₁ a) * O₂ a := by
  have hstar_O : ∀ κ : A →* ℂˣ,
      star (kappaOrbitalIntegral O₁ κ) = ∑ a : A, (((κ a)⁻¹ : ℂˣ) : ℂ) * star (O₁ a) := fun κ ↦ by
    rw [kappaOrbitalIntegral, star_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul', star_char_apply]
  calc
    (Fintype.card A : ℂ)⁻¹ *
        ∑ κ ∈ kottwitzDualFinset A,
          star (kappaOrbitalIntegral O₁ κ) * kappaOrbitalIntegral O₂ κ
        = (Fintype.card A : ℂ)⁻¹ *
            ∑ a : A, star (O₁ a) *
              ∑ κ ∈ kottwitzDualFinset A, (((κ a)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O₂ κ := by
            congr 1
            trans ∑ κ ∈ kottwitzDualFinset A,
              (∑ a : A, (((κ a)⁻¹ : ℂˣ) : ℂ) * star (O₁ a)) * kappaOrbitalIntegral O₂ κ
            · exact Finset.sum_congr rfl fun κ _ ↦ by rw [hstar_O κ]
            · simp only [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun κ _ ↦ by ring
    _ = ∑ a : A, star (O₁ a) *
          ((Fintype.card A : ℂ)⁻¹ *
            ∑ κ ∈ kottwitzDualFinset A, (((κ a)⁻¹ : ℂˣ) : ℂ) * kappaOrbitalIntegral O₂ κ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a : A, star (O₁ a) * O₂ a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [kappaOrbitalIntegral_inversion O₂ a]

end KottwitzPacketInversion

/-! ### 5. Concrete $\mathrm{U}(1) \times \mathrm{U}(2) \hookrightarrow \mathrm{U}(3)$ Realizations
and Hypothesis-Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- **Concrete $\mathrm{U}(1) \times \mathrm{U}(2) \hookrightarrow \mathrm{U}(3)$ elliptic
endoscopic realization** (Rogawski 1990, Ch. 4): over any CM field $E$ and commutative
$E^+$-algebra $A$, $I_1 \oplus I_2 = I_3$, all three identity forms satisfy
`IsTotallyDefiniteHermitianMatrix`, `endoscopicUnitaryProdHom` embeds
$\mathrm{U}(1) \times \mathrm{U}(2)$ injectively into $\mathrm{U}(3)$, with
`endoscopicParitySign 3 1 = 1` and `endoscopicParitySign 3 2 = -1`. -/
theorem endoscopicUnitary_one_two_three
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    blockHermitianSum (1 : Matrix (Fin 1) (Fin 1) E) (1 : Matrix (Fin 2) (Fin 2) E) =
      (1 : Matrix (Fin 3) (Fin 3) E) ∧
    IsTotallyDefiniteHermitianMatrix (1 : Matrix (Fin 1) (Fin 1) E) ∧
    IsTotallyDefiniteHermitianMatrix (1 : Matrix (Fin 2) (Fin 2) E) ∧
    IsTotallyDefiniteHermitianMatrix (1 : Matrix (Fin 3) (Fin 3) E) ∧
    Function.Injective
      (endoscopicUnitaryProdHom (1 : Matrix (Fin 1) (Fin 1) E)
        (1 : Matrix (Fin 2) (Fin 2) E) A) ∧
    endoscopicParitySign 3 1 = 1 ∧ endoscopicParitySign 3 2 = -1 := by
  refine ⟨blockHermitianSum_one 1 2 E, isTotallyDefiniteHermitianMatrix_one (by omega),
    isTotallyDefiniteHermitianMatrix_one (by omega),
    isTotallyDefiniteHermitianMatrix_one (by omega),
    endoscopicUnitaryProdHom_injective _ _ A, ?_, ?_⟩ <;>
  · apply Units.ext; norm_num [endoscopicParitySign]

/-- **Concrete $(G, H)$-regular compact-torus evaluation in $\mathrm{U}(1) \times \mathrm{U}(2)
\hookrightarrow \mathrm{U}(3)$**: at $z_1 = (1)$ and $z_2 = (i, -i)$ in $\mathrm{U}(1)$ and
$\mathrm{U}(2)$, $\Delta_1(z_1) = 1$, $\Delta_2(z_2) = 4$, $\Delta_{\mathrm{cross}}(z_1, z_2) = 4$,
and $\Delta_3(\mathrm{append}(z_1, z_2)) = 16 \ne 0$. -/
theorem exists_regular_u1_u2_u3_torus_discriminant :
    ∃ (z₁ : Fin 1 → ℂˣ) (z₂ : Fin 2 → ℂˣ),
      (∀ i : Fin 1, ‖(z₁ i : ℂ)‖ = 1) ∧ (∀ j : Fin 2, ‖(z₂ j : ℂ)‖ = 1) ∧
      unitaryTorusWeylDisc z₁ = 1 ∧ unitaryTorusWeylDisc z₂ = 4 ∧
      endoscopicCrossResultant z₁ z₂ = 4 ∧ unitaryTorusWeylDisc (Fin.append z₁ z₂) = 16 := by
  let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
  let z₁ : Fin 1 → ℂˣ := fun _ ↦ 1
  let z₂ : Fin 2 → ℂˣ := ![uI, uI⁻¹]
  have huI_val : (uI : ℂ) = Complex.I := rfl
  have huI_inv_val : ((uI⁻¹ : ℂˣ) : ℂ) = -Complex.I := rfl
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hstar_negI : star (-Complex.I : ℂ) = Complex.I := by rw [star_neg, hstar_I, neg_neg]
  have hd₁ : unitaryTorusWeylDisc z₁ = 1 := unitaryTorusWeylDisc_one z₁
  have hd₂ : unitaryTorusWeylDisc z₂ = 4 := by
    rw [unitaryTorusWeylDisc_two]
    change ((uI : ℂ) - ((uI⁻¹ : ℂˣ) : ℂ)) * (star (uI : ℂ) - star ((uI⁻¹ : ℂˣ) : ℂ)) = 4
    rw [huI_val, huI_inv_val, hstar_I, hstar_negI]; ring_nf; rw [Complex.I_sq]; norm_num
  have hcr : endoscopicCrossResultant z₁ z₂ = 4 := by
    rw [endoscopicCrossResultant, Fin.prod_univ_one, Fin.prod_univ_two]
    change ((1 : ℂ) - (uI : ℂ)) * (star (1 : ℂ) - star (uI : ℂ)) *
      (((1 : ℂ) - ((uI⁻¹ : ℂˣ) : ℂ)) * (star (1 : ℂ) - star ((uI⁻¹ : ℂˣ) : ℂ))) = 4
    rw [huI_val, huI_inv_val, star_one, hstar_I, hstar_negI]; ring_nf; rw [Complex.I_sq]; norm_num
  refine ⟨z₁, z₂, fun _ ↦ by simp [z₁], fun j ↦ ?_, hd₁, hd₂, hcr, ?_⟩
  · fin_cases j
    · exact Complex.norm_I
    · change ‖-Complex.I‖ = 1; rw [norm_neg]; exact Complex.norm_I
  · rw [unitaryTorusWeylDisc_append, hd₁, hd₂, hcr]; norm_num

/-- Canonical nontrivial quadratic endoscopic character
$\kappa_- : \mathrm{Multiplicative}(\mathrm{ZMod}\,2) \to_* \mathbb{C}^\times$. -/
def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ : ∃ a : Fin 2, Multiplicative.ofAdd (a : ZMod 2) = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, Multiplicative.ofAdd (b : ZMod 2) = y :=
      ⟨Multiplicative.toAdd y, rfl⟩
    change (if ((a : ZMod 2) + (b : ZMod 2)) = 0 then (1 : ℂˣ) else -1) =
      (if (a : ZMod 2) = 0 then 1 else -1) * (if (b : ZMod 2) = 0 then 1 else -1)
    fin_cases a <;> fin_cases b <;> (ext; norm_num)

private lemma zmodTwo_univ_eq :
    (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
  ext x
  obtain ⟨a, rfl⟩ : ∃ a : Fin 2, Multiplicative.ofAdd (a : ZMod 2) = x :=
    ⟨Multiplicative.toAdd x, rfl⟩
  fin_cases a
  · change (1 : Multiplicative (ZMod 2)) ∈ Finset.univ ↔
      (1 : Multiplicative (ZMod 2)) ∈ {1, Multiplicative.ofAdd 1}; simp
  · change Multiplicative.ofAdd (1 : ZMod 2) ∈ Finset.univ ↔
      Multiplicative.ofAdd (1 : ZMod 2) ∈ {1, Multiplicative.ofAdd 1}; simp

/-- **Explicit two-element Kottwitz packet stabilization (`A = Multiplicative (ZMod 2)`)**: on a
two-element elliptic packet $\{1, \gamma\}$, $O(1) = \frac{1}{2}(SO(O) + O^{\kappa_-}(O))$ and
$O(\gamma) = \frac{1}{2}(SO(O) - O^{\kappa_-}(O))$. -/
theorem zmodTwo_packet_inversion (O : Multiplicative (ZMod 2) → ℂ) :
    let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    zmodTwoSignChar ≠ 1 ∧
    O 1 = (2 : ℂ)⁻¹ * (stableOrbitalIntegral O + kappaOrbitalIntegral O zmodTwoSignChar) ∧
    O γ = (2 : ℂ)⁻¹ * (stableOrbitalIntegral O - kappaOrbitalIntegral O zmodTwoSignChar) := by
  intro γ
  have hne_1γ : (1 : Multiplicative (ZMod 2)) ≠ γ := fun h ↦
    zero_ne_one (congrArg Multiplicative.toAdd h : (0 : ZMod 2) = 1)
  have hSO : stableOrbitalIntegral O = O 1 + O γ := by
    rw [stableOrbitalIntegral, zmodTwo_univ_eq, Finset.sum_pair hne_1γ]
  have hcγ : (zmodTwoSignChar γ : ℂ) = -1 := by change ((-1 : ℂˣ) : ℂ) = -1; simp
  have hKO : kappaOrbitalIntegral O zmodTwoSignChar = O 1 - O γ := by
    rw [kappaOrbitalIntegral, zmodTwo_univ_eq, Finset.sum_pair hne_1γ]
    have hc1 : (zmodTwoSignChar 1 : ℂ) = 1 := rfl
    rw [hc1, hcγ]; ring
  refine ⟨fun h1 ↦ ?_, by rw [hSO, hKO]; ring, by rw [hSO, hKO]; ring⟩
  have hv : (zmodTwoSignChar γ : ℂ) = ((1 : Multiplicative (ZMod 2) →* ℂˣ) γ : ℂ) :=
    congrArg (fun f : Multiplicative (ZMod 2) →* ℂˣ ↦ (f γ : ℂ)) h1
  rw [hcγ] at hv; norm_num at hv

/-- **Sharpness of eigenvalue disjointness in `unitaryTorusWeylDisc_append_ne_zero_iff`**: in
$\mathrm{U}(1) \times \mathrm{U}(2) \hookrightarrow \mathrm{U}(3)$, $z_1 = (1)$ and
$z_2 = (1, -1)$ are individually regular yet share eigenvalue $1$, causing
$\Delta_{\mathrm{cross}}(z_1, z_2) = 0$ and $\Delta_3(\mathrm{append}(z_1, z_2)) = 0$. -/
theorem exists_regularFactors_unitaryTorusWeylDisc_append_eq_zero :
    ∃ (z₁ : Fin 1 → ℂˣ) (z₂ : Fin 2 → ℂˣ),
      (∀ i : Fin 1, ‖(z₁ i : ℂ)‖ = 1) ∧ (∀ j : Fin 2, ‖(z₂ j : ℂ)‖ = 1) ∧
      Function.Injective z₁ ∧ Function.Injective z₂ ∧
      unitaryTorusWeylDisc z₁ ≠ 0 ∧ unitaryTorusWeylDisc z₂ ≠ 0 ∧
      endoscopicCrossResultant z₁ z₂ = 0 ∧ unitaryTorusWeylDisc (Fin.append z₁ z₂) = 0 := by
  let z₁ : Fin 1 → ℂˣ := fun _ ↦ 1
  let z₂ : Fin 2 → ℂˣ := ![1, -1]
  have hinj₁ : Function.Injective z₁ := fun i j _ ↦ Subsingleton.elim i j
  have hinj₂ : Function.Injective z₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have hv : (1 : ℂ) = -1 := congrArg Units.val hij; norm_num at hv
    · exfalso; have hv : (-1 : ℂ) = 1 := congrArg Units.val hij; norm_num at hv
    · rfl
  have hcr : endoscopicCrossResultant z₁ z₂ = 0 := by
    rw [endoscopicCrossResultant, Fin.prod_univ_one, Fin.prod_univ_two]; simp [z₁, z₂]
  refine ⟨z₁, z₂, fun _ ↦ by simp [z₁], fun j ↦ by fin_cases j <;> simp [z₂], hinj₁, hinj₂,
    (unitaryTorusWeylDisc_ne_zero_iff z₁).mpr hinj₁,
    (unitaryTorusWeylDisc_ne_zero_iff z₂).mpr hinj₂, hcr, ?_⟩
  rw [unitaryTorusWeylDisc_append, hcr, mul_zero]

/-- **Sharpness of nontrivial endoscopic $\kappa$-orbital terms**: on
$A = \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$, distinct orbital functions $O_1 \ne O_2$ share
equal `stableOrbitalIntegral` ($= 0$), separated strictly by `zmodTwoSignChar`. -/
theorem exists_ne_orbital_same_stableOrbitalIntegral :
    ∃ O₁ O₂ : Multiplicative (ZMod 2) → ℂ,
      O₁ ≠ O₂ ∧ stableOrbitalIntegral O₁ = stableOrbitalIntegral O₂ ∧
      kappaOrbitalIntegral O₁ zmodTwoSignChar ≠ kappaOrbitalIntegral O₂ zmodTwoSignChar := by
  let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let O₁ : Multiplicative (ZMod 2) → ℂ := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
  let O₂ : Multiplicative (ZMod 2) → ℂ := fun _ ↦ 0
  have hne : O₁ ≠ O₂ := fun h ↦ one_ne_zero (congrFun h 1 : (1 : ℂ) = 0)
  have hne_1γ : (1 : Multiplicative (ZMod 2)) ≠ γ := fun h ↦
    zero_ne_one (congrArg Multiplicative.toAdd h : (0 : ZMod 2) = 1)
  have hO₁_γ : O₁ γ = -1 := rfl
  have hSO₁ : stableOrbitalIntegral O₁ = 0 := by
    rw [stableOrbitalIntegral, zmodTwo_univ_eq, Finset.sum_pair hne_1γ]
    change (1 : ℂ) + O₁ γ = 0; rw [hO₁_γ]; ring
  have hSO₂ : stableOrbitalIntegral O₂ = 0 := by simp [O₂, stableOrbitalIntegral]
  refine ⟨O₁, O₂, hne, hSO₁.trans hSO₂.symm, fun hK ↦ ?_⟩
  have hKO₂ : kappaOrbitalIntegral O₂ zmodTwoSignChar = 0 := by simp [O₂, kappaOrbitalIntegral]
  have hO1_val := (zmodTwo_packet_inversion O₁).2.1
  rw [hSO₁, hK, hKO₂] at hO1_val
  change (1 : ℂ) = (2 : ℂ)⁻¹ * (0 + 0) at hO1_val; norm_num at hO1_val

/-- **Sharpness of total definiteness on both endoscopic blocks**: over any CM field $E$,
$J_1 = I_1$ is totally definite Hermitian and $J_2 = -I_1$ satisfies $J_2^{\mathsf{H}} = J_2$ with
$\det(J_1 \oplus J_2) = -1 \in E^\times$, yet `blockHermitianSum J₁ J₂` is not totally definite. -/
theorem exists_hermitian_blockSum_not_totallyDefinite
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ (J₁ J₂ : Matrix (Fin 1) (Fin 1) E),
      IsTotallyDefiniteHermitianMatrix J₁ ∧ J₂ᴴ = J₂ ∧
      IsUnit (blockHermitianSum J₁ J₂).det ∧
      ¬ IsTotallyDefiniteHermitianMatrix (blockHermitianSum J₁ J₂) := by
  let J₁ : Matrix (Fin 1) (Fin 1) E := 1
  let J₂ : Matrix (Fin 1) (Fin 1) E := -1
  have hdet : (blockHermitianSum J₁ J₂).det = -1 := by rw [det_blockHermitianSum]; simp [J₁, J₂]
  refine ⟨J₁, J₂, isTotallyDefiniteHermitianMatrix_one (le_refl 1), by simp [J₂],
    hdet ▸ isUnit_one.neg, fun hsum ↦ ?_⟩
  have hJ₂ := ((isTotallyDefiniteHermitianMatrix_blockHermitianSum_iff
    (le_refl 1) (le_refl 1) J₁ J₂).mpr hsum).2
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  have hdiag : (0 : ℂ) < (J₂.map w₀.embedding) 0 0 :=
    (((isTotallyDefiniteHermitianMatrix_iff J₂).mp hJ₂).2.2.2 w₀.embedding).diag_pos
  rw [show (J₂.map w₀.embedding) 0 0 = -1 by simp [J₂]] at hdiag
  obtain ⟨r, _hr_pos, hr_eq⟩ := RCLike.pos_iff_exists_ofReal.mp hdiag
  have _ : r = -1 := by simpa using congrArg Complex.re hr_eq
  linarith

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

end
