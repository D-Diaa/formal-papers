module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Unipotent Bessel Modules and Odd-Corank Parabolic Multiplicity Reduction
Algebraic and finite-dimensional representation-theoretic core of the unipotent Bessel module
reduction for odd-corank Hermitian pairs `(V, W)` following W. T. Gan, B. H. Gross, and D. Prasad
(2012), *Asterisque* 346, Section 12 and Theorem 15.1.
-/
@[expose] public section
namespace RepresentationTheory.PAdicGroups.UnipotentBesselMod
open scoped Matrix
/-! ### Anisotropic-hyperbolic Hermitian flags of odd corank -/
/-- Algebraic parameters for an odd-corank Hermitian decomposition `V = X ⊕ (K e₀ ⊕ W) ⊕ X^∨`. -/
structure BesselFlag (K : Type*) (d k : ℕ) where
  /-- Gram matrix `H_W` on `W`. -/
  gramW : Matrix (Fin d) (Fin d) K
  /-- Hermitian norm `c₀ = ⟨e₀, e₀⟩` of the anisotropic line vector `e₀`. -/
  anisoNorm : K
/-- Extensionality for `BesselFlag`. -/
@[scoped ext] theorem besselFlag_ext {K : Type*} {d k : ℕ} {F₁ F₂ : BesselFlag K d k}
    (hW : F₁.gramW = F₂.gramW) (hc : F₁.anisoNorm = F₂.anisoNorm) : F₁ = F₂ :=
  match F₁, F₂, hW, hc with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Default zero `BesselFlag` structure over any type with zero. -/
scoped instance instInhabitedBesselFlag {K : Type*} [Zero K] {d k : ℕ} :
    Inhabited (BesselFlag K d k) := ⟨⟨0, 0⟩⟩
/-- Nondegeneracy and Hermitian self-adjointness conditions on `F : BesselFlag K d k`. -/
def IsBesselFlag {K : Type*} [Field K] [StarRing K] {d k : ℕ} (F : BesselFlag K d k) : Prop :=
  F.gramW.IsHermitian ∧ star F.anisoNorm = F.anisoNorm ∧ F.anisoNorm ≠ 0 ∧ F.gramW.det ≠ 0
/-- Three-by-three block matrix constructor along `(Fin k ⊕ Fin (d + 1)) ⊕ Fin k`. -/
def flagBlockMatrix {K : Type*} {d k : ℕ}
    (A₁₁ A₁₃ : Matrix (Fin k) (Fin k) K) (A₁₂ : Matrix (Fin k) (Fin (d + 1)) K)
    (A₂₁ A₂₃ : Matrix (Fin (d + 1)) (Fin k) K) (A₂₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (A₃₁ A₃₃ : Matrix (Fin k) (Fin k) K) (A₃₂ : Matrix (Fin k) (Fin (d + 1)) K) :
    Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K :=
  Matrix.fromBlocks (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
    (Matrix.of fun idx b => match idx with | Sum.inl a => A₁₃ a b | Sum.inr r => A₂₃ r b)
    (Matrix.of fun a idx => match idx with | Sum.inl b => A₃₁ a b | Sum.inr s => A₃₂ a s) A₃₃
private theorem flagBlockMatrix_mul {K : Type*} [Semiring K] {d k : ℕ}
    (A₁₁ A₁₃ A₃₁ A₃₃ B₁₁ B₁₃ B₃₁ B₃₃ : Matrix (Fin k) (Fin k) K)
    (A₁₂ A₃₂ B₁₂ B₃₂ : Matrix (Fin k) (Fin (d + 1)) K)
    (A₂₁ A₂₃ B₂₁ B₂₃ : Matrix (Fin (d + 1)) (Fin k) K)
    (A₂₂ B₂₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    flagBlockMatrix A₁₁ A₁₃ A₁₂ A₂₁ A₂₃ A₂₂ A₃₁ A₃₃ A₃₂ *
        flagBlockMatrix B₁₁ B₁₃ B₁₂ B₂₁ B₂₃ B₂₂ B₃₁ B₃₃ B₃₂ =
      flagBlockMatrix (A₁₁ * B₁₁ + A₁₂ * B₂₁ + A₁₃ * B₃₁) (A₁₁ * B₁₃ + A₁₂ * B₂₃ + A₁₃ * B₃₃)
        (A₁₁ * B₁₂ + A₁₂ * B₂₂ + A₁₃ * B₃₂) (A₂₁ * B₁₁ + A₂₂ * B₂₁ + A₂₃ * B₃₁)
        (A₂₁ * B₁₃ + A₂₂ * B₂₃ + A₂₃ * B₃₃) (A₂₁ * B₁₂ + A₂₂ * B₂₂ + A₂₃ * B₃₂)
        (A₃₁ * B₁₁ + A₃₂ * B₂₁ + A₃₃ * B₃₁) (A₃₁ * B₁₃ + A₃₂ * B₂₃ + A₃₃ * B₃₃)
        (A₃₁ * B₁₂ + A₃₂ * B₂₂ + A₃₃ * B₃₂) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact Sum.rec (fun u => Sum.rec
    (fun _ => Sum.rec (fun s => Sum.rec
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc])
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) s)
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) y)
    (fun _ => Sum.rec (fun s => Sum.rec
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc])
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) s)
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) y) u)
    (fun _ => Sum.rec (fun s => Sum.rec
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc])
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) s)
      (fun _ => by simp [flagBlockMatrix, Matrix.mul_apply, add_assoc]) y) x
/-- Conjugate transpose of `flagBlockMatrix` along `V = X ⊕ V₀ ⊕ X^∨`. -/
theorem flagBlockMatrix_conjTranspose {K : Type*} [Star K] {d k : ℕ}
    (A₁₁ A₁₃ A₃₁ A₃₃ : Matrix (Fin k) (Fin k) K) (A₁₂ A₃₂ : Matrix (Fin k) (Fin (d + 1)) K)
    (A₂₁ A₂₃ : Matrix (Fin (d + 1)) (Fin k) K) (A₂₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    (flagBlockMatrix A₁₁ A₁₃ A₁₂ A₂₁ A₂₃ A₂₂ A₃₁ A₃₃ A₃₂)ᴴ =
      flagBlockMatrix A₁₁ᴴ A₃₁ᴴ A₂₁ᴴ A₁₂ᴴ A₃₂ᴴ A₂₂ᴴ A₁₃ᴴ A₃₃ᴴ A₂₃ᴴ := Matrix.ext fun x y =>
  Sum.rec (fun u => Sum.rec (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s)
    (fun _ => rfl) y) (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s)
    (fun _ => rfl) y) u) (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s)
    (fun _ => rfl) y) x
private theorem flagBlockMatrix_one {K : Type*} [Zero K] [One K] {d k : ℕ} :
    flagBlockMatrix (1 : Matrix (Fin k) (Fin k) K) 0 0 0 0
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) 0 (1 : Matrix (Fin k) (Fin k) K) 0 = 1 :=
  Matrix.ext fun x y => Sum.rec (fun u => Sum.rec
    (fun _ => Sum.rec (fun s => Sum.rec (fun _ => by simp [flagBlockMatrix, Matrix.one_apply])
      (fun _ => by simp [flagBlockMatrix]) s) (fun _ => by simp [flagBlockMatrix]) y)
    (fun _ => Sum.rec (fun s => Sum.rec (fun _ => by simp [flagBlockMatrix])
      (fun _ => by simp [flagBlockMatrix, Matrix.one_apply]) s)
      (fun _ => by simp [flagBlockMatrix]) y) u)
    (fun _ => Sum.rec (fun s => Sum.rec (fun _ => by simp [flagBlockMatrix])
      (fun _ => by simp [flagBlockMatrix]) s)
      (fun _ => by simp [flagBlockMatrix, Matrix.one_apply]) y) x
section FlagForms
variable {K : Type*} {d k : ℕ}
/-- The corank-one Gram matrix `H₀ = ⟨c₀⟩ ⊕ H_W` on `Fin (d + 1)`. -/
def coreGramMatrix [Zero K] (F : BesselFlag K d k) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j => Fin.cases (Fin.cases F.anisoNorm (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => F.gramW i' j') j) i
/-- The ambient odd-corank Gram matrix `H_V` on `(Fin k ⊕ Fin (d + 1)) ⊕ Fin k`. -/
def ambientGramMatrix [Zero K] [One K] (F : BesselFlag K d k) :
    Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K :=
  flagBlockMatrix 0 1 0 0 0 (coreGramMatrix F) 1 0 0
/-- Hermitian sesquilinear pairing `⟨x, y⟩_H = ∑ᵢ ∑ⱼ star (x i) * H i j * y j`. -/
def hermitianPairing [Semiring K] [StarRing K] {n : Type*} [Fintype n] (H : Matrix n n K)
    (x y : n → K) : K := ∑ i : n, ∑ j : n, star (x i) * H i j * y j
/-- The `a`-th isotropic flag basis vector `v_a` in `X ⊂ V`. -/
def isotropicPosVec (K : Type*) [Zero K] [One K] (d : ℕ) {k : ℕ} (a : Fin k) :
    (Fin k ⊕ Fin (d + 1)) ⊕ Fin k → K := Pi.single (Sum.inl (Sum.inl a)) 1
/-- The `a`-th dual isotropic basis vector `v_{-a}` in `X^∨ ⊂ V`. -/
def isotropicNegVec (K : Type*) [Zero K] [One K] (d : ℕ) {k : ℕ} (a : Fin k) :
    (Fin k ⊕ Fin (d + 1)) ⊕ Fin k → K := Pi.single (Sum.inr a) 1
/-- The anisotropic line basis vector `e₀` in `V₀ ⊂ V`. -/
def anisoLineVec (K : Type*) [Zero K] [One K] (d k : ℕ) :
    (Fin k ⊕ Fin (d + 1)) ⊕ Fin k → K := Pi.single (Sum.inl (Sum.inr 0)) 1
/-- Predicate that a square matrix `g` preserves `H` via `gᴴ * H * g = H`. -/
def IsHermitianIsometry [Semiring K] [StarRing K] {n : Type*} [Fintype n]
    (H g : Matrix n n K) : Prop := gᴴ * H * g = H
/-- Embedding of `gW ∈ End(W)` into `End(V)` acting trivially on `X`, `K e₀`, and `X^∨`. -/
def stabilizerEmbedAmbient [Zero K] [One K] (k : ℕ) (gW : Matrix (Fin d) (Fin d) K) :
    Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K :=
  flagBlockMatrix 1 0 0 0 0 (coreGramMatrix (⟨gW, 1⟩ : BesselFlag K d 0)) 0 1 0
private theorem coreGramMatrix_mul [Semiring K] {k₁ k₂ k₃ : ℕ}
    (F₁ : BesselFlag K d k₁) (F₂ : BesselFlag K d k₂) : coreGramMatrix F₁ * coreGramMatrix F₂ =
      coreGramMatrix (⟨F₁.gramW * F₂.gramW, F₁.anisoNorm * F₂.anisoNorm⟩ : BesselFlag K d k₃) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  exact Fin.cases (Fin.cases (by simp [coreGramMatrix]) (fun _ => by simp [coreGramMatrix]) j)
    (fun _ => Fin.cases (by simp [coreGramMatrix])
      (fun _ => by simp [coreGramMatrix, Matrix.mul_apply]) j) i
private theorem coreGramMatrix_conjTranspose [Semiring K] [StarRing K] (F : BesselFlag K d k) :
    (coreGramMatrix F)ᴴ = coreGramMatrix (⟨F.gramWᴴ, star F.anisoNorm⟩ : BesselFlag K d k) :=
  Matrix.ext fun i j => Fin.cases
    (Fin.cases rfl (fun _ => by simp [coreGramMatrix, Matrix.conjTranspose_apply]) j)
    (fun _ => Fin.cases (by simp [coreGramMatrix, Matrix.conjTranspose_apply]) (fun _ => rfl) j) i
/-- Both `coreGramMatrix F` and `ambientGramMatrix F` are Hermitian when `H_W` and `c₀` are. -/
theorem isHermitian_ambientGramMatrix [Semiring K] [StarRing K] {F : BesselFlag K d k}
    (hW : F.gramW.IsHermitian) (hc : star F.anisoNorm = F.anisoNorm) :
    (coreGramMatrix F).IsHermitian ∧ (ambientGramMatrix F).IsHermitian := by
  have hCore : (coreGramMatrix F)ᴴ = coreGramMatrix F := by
    rw [coreGramMatrix_conjTranspose, hW, hc]
  refine ⟨hCore, ?_⟩
  unfold Matrix.IsHermitian ambientGramMatrix
  rw [flagBlockMatrix_conjTranspose, hCore]
  simp [Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
private theorem det_coreGramMatrix [CommRing K] (F : BesselFlag K d k) :
    (coreGramMatrix F).det = F.anisoNorm * F.gramW.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun _ _ => by
    simp [coreGramMatrix]), add_zero, Fin.succAbove_zero,
    show (coreGramMatrix F).submatrix Fin.succ Fin.succ = F.gramW from Matrix.ext fun _ _ => rfl]
  simp [coreGramMatrix]
private theorem det_splitHyperbolicBlock [CommRing K] (k : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) K) 1 1
      (0 : Matrix (Fin k) (Fin k) K)).det = (-1 : K) ^ k := by
  let U : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := Matrix.fromBlocks 1 (-1) 0 1
  let L₁ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := Matrix.fromBlocks 1 0 1 1
  let D : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := Matrix.fromBlocks 1 0 0 (-1)
  have hfact : U * L₁ * U * D = Matrix.fromBlocks 0 1 1 0 := by
    simp [U, L₁, D, Matrix.fromBlocks_multiply]
  rw [← hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  simp [U, L₁, D, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg]
/-- Exact determinant formula `det H_V = (-1)^k * (c₀ * det H_W)` for `ambientGramMatrix`. -/
theorem det_ambientGramMatrix [CommRing K] (F : BesselFlag K d k) :
    (ambientGramMatrix F).det = (-1 : K) ^ k * (F.anisoNorm * F.gramW.det) := by
  let e := (Equiv.sumAssoc (Fin (d + 1)) (Fin k) (Fin k)).symm.trans
    ((Equiv.sumComm (Fin (d + 1)) (Fin k)).sumCongr (Equiv.refl (Fin k)))
  have hsub : (ambientGramMatrix F).submatrix e e = Matrix.fromBlocks (coreGramMatrix F) 0 0
      (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) K) 1 1 0) := Matrix.ext fun x y =>
    Sum.rec (fun _ => Sum.rec (fun _ => rfl) (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s) y)
      (fun u => Sum.rec (fun _ => Sum.rec (fun _ => rfl) (fun s => Sum.rec (fun _ => rfl)
        (fun _ => rfl) s) y) (fun _ => Sum.rec (fun _ => rfl)
        (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s) y) u) x
  rw [(Matrix.det_submatrix_equiv_self e (ambientGramMatrix F)).symm, hsub,
    Matrix.det_fromBlocks_zero₂₁, det_coreGramMatrix, det_splitHyperbolicBlock, mul_comm]
/-- Nonvanishing of `det H_V` for any valid `BesselFlag`. -/
theorem det_ambientGramMatrix_ne_zero [Field K] [StarRing K] {F : BesselFlag K d k}
    (hF : IsBesselFlag F) : (ambientGramMatrix F).det ≠ 0 :=
  (det_ambientGramMatrix F).symm ▸ mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero hF.2.2.1 hF.2.2.2)
/-- Witt-normalized discriminant stability `(-1)^k * det H_V = det H₀` across `k` planes. -/
theorem wittSignedDet_ambientGramMatrix [CommRing K] (F : BesselFlag K d k) :
    (-1 : K) ^ k * (ambientGramMatrix F).det = (coreGramMatrix F).det := by
  rw [det_ambientGramMatrix, det_coreGramMatrix, ← mul_assoc, ← mul_pow]
  simp
private theorem hermitianPairing_single_single [Semiring K] [StarRing K]
    {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n K) (i j : n) :
    hermitianPairing H (Pi.single i 1) (Pi.single j 1) = H i j := by
  unfold hermitianPairing
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun a _ hai => Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hai]),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun b _ hbj => by simp [Pi.single_eq_of_ne hbj])]
  simp
/-- Self-pairing `⟨e₀, e₀⟩ = c₀` of the anisotropic line vector. -/
@[scoped simp] theorem pairing_anisoLineVec_self [Semiring K] [StarRing K] (F : BesselFlag K d k) :
    hermitianPairing (ambientGramMatrix F) (anisoLineVec K d k) (anisoLineVec K d k) =
      F.anisoNorm := hermitianPairing_single_single (ambientGramMatrix F) _ _
/-- Hyperbolic duality and isotropy identities on the flag basis vectors `v_a` and `v_{-b}`. -/
theorem pairing_isotropic_hyperbolic [Semiring K] [StarRing K] (F : BesselFlag K d k)
    (a b : Fin k) :
    hermitianPairing (ambientGramMatrix F) (isotropicPosVec K d a) (isotropicPosVec K d b) = 0 ∧
      hermitianPairing (ambientGramMatrix F) (isotropicNegVec K d a) (isotropicNegVec K d b) = 0 ∧
      hermitianPairing (ambientGramMatrix F) (isotropicPosVec K d a) (isotropicNegVec K d b) =
        (if a = b then 1 else 0) ∧
      hermitianPairing (ambientGramMatrix F) (isotropicPosVec K d a) (anisoLineVec K d k) = 0 := by
  refine ⟨hermitianPairing_single_single _ _ _, hermitianPairing_single_single _ _ _, ?_,
    hermitianPairing_single_single _ _ _⟩
  unfold isotropicPosVec isotropicNegVec
  rw [hermitianPairing_single_single]
  simp [ambientGramMatrix, flagBlockMatrix, Matrix.one_apply]
/-- Multiplicativity and identity preservation for `stabilizerEmbedAmbient` on `End(W)`. -/
theorem stabilizerEmbedAmbient_mul [Semiring K] (k : ℕ) (g₁ g₂ : Matrix (Fin d) (Fin d) K) :
    stabilizerEmbedAmbient k (g₁ * g₂) = stabilizerEmbedAmbient k g₁ * stabilizerEmbedAmbient k g₂ ∧
      stabilizerEmbedAmbient k (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  refine ⟨?_, ?_⟩
  · have hCore : coreGramMatrix (⟨g₁ * g₂, 1⟩ : BesselFlag K d 0) =
        coreGramMatrix (⟨g₁, 1⟩ : BesselFlag K d 0) *
          coreGramMatrix (⟨g₂, 1⟩ : BesselFlag K d 0) := by
      rw [coreGramMatrix_mul (k₃ := 0)]
      simp
    unfold stabilizerEmbedAmbient
    rw [flagBlockMatrix_mul]
    simp [hCore]
  · have hCore : coreGramMatrix (⟨(1 : Matrix (Fin d) (Fin d) K), 1⟩ : BesselFlag K d 0) = 1 :=
      Matrix.ext fun i j => Fin.cases
        (Fin.cases rfl (fun j' => by simp [coreGramMatrix, (Fin.succ_ne_zero j').symm]) j)
        (fun _ => Fin.cases (by simp [coreGramMatrix])
          (fun _ => by simp [coreGramMatrix, Matrix.one_apply]) j) i
    unfold stabilizerEmbedAmbient
    rw [hCore, flagBlockMatrix_one]
/-- Every Hermitian isometry `gW ∈ U(W)` embeds into `P_k ⊂ U(V)` fixing `e₀` and `v_a`. -/
theorem isHermitianIsometry_stabilizerEmbed [Semiring K] [StarRing K] (F : BesselFlag K d k)
    {gW : Matrix (Fin d) (Fin d) K} (hgW : IsHermitianIsometry F.gramW gW) :
    (stabilizerEmbedAmbient k gW).mulVec (anisoLineVec K d k) = anisoLineVec K d k ∧ (∀ a : Fin k,
        (stabilizerEmbedAmbient k gW).mulVec (isotropicPosVec K d a) = isotropicPosVec K d a) ∧
      IsHermitianIsometry (ambientGramMatrix F) (stabilizerEmbedAmbient k gW) := by
  have hCoreIso : (coreGramMatrix (⟨gW, 1⟩ : BesselFlag K d 0))ᴴ * coreGramMatrix F *
      coreGramMatrix (⟨gW, 1⟩ : BesselFlag K d 0) = coreGramMatrix F := by
    rw [coreGramMatrix_conjTranspose, coreGramMatrix_mul (k₃ := 0), coreGramMatrix_mul (k₃ := k)]
    have hW_eq : gWᴴ * F.gramW * gW = F.gramW := hgW
    simp [hW_eq]
  refine ⟨funext fun idx => ?_, fun a => funext fun idx => ?_, ?_⟩
  · unfold anisoLineVec stabilizerEmbedAmbient
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (Sum.inl (Sum.inr 0))
      (Finset.mem_univ _) (fun y _ hy => by simp [Pi.single_eq_of_ne hy])]
    exact Sum.rec (fun s => Sum.rec (fun _ => by simp [flagBlockMatrix])
      (fun r => Fin.cases (by simp [flagBlockMatrix, coreGramMatrix])
        (fun _ => by simp [flagBlockMatrix, coreGramMatrix]) r) s)
      (fun _ => by simp [flagBlockMatrix]) idx
  · unfold isotropicPosVec stabilizerEmbedAmbient
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (Sum.inl (Sum.inl a))
      (Finset.mem_univ _) (fun y _ hy => by simp [Pi.single_eq_of_ne hy])]
    exact Sum.rec (fun s => Sum.rec
      (fun _ => by simp [flagBlockMatrix, Matrix.one_apply, Pi.single_apply, eq_comm])
      (fun _ => by simp [flagBlockMatrix]) s) (fun _ => by simp [flagBlockMatrix]) idx
  · unfold IsHermitianIsometry ambientGramMatrix stabilizerEmbedAmbient
    rw [flagBlockMatrix_conjTranspose, flagBlockMatrix_mul, flagBlockMatrix_mul]
    simp [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, hCoreIso]
end FlagForms
/-! ### Bessel unipotent radical filtration and generic character -/
/-- Parameterization of the Heisenberg-Jacobi unipotent radical `U(P_X)` by `(D, Z)`. -/
structure HeisenbergShell (K : Type*) (d k : ℕ) where
  /-- Core shift matrix `D : X^∨ → V₀`. -/
  coreShift : Matrix (Fin (d + 1)) (Fin k) K
  /-- Central matrix `Z : X^∨ → X`. -/
  centerSkew : Matrix (Fin k) (Fin k) K
/-- Extensionality for `HeisenbergShell`. -/
@[scoped ext] theorem heisenbergShell_ext {K : Type*} {d k : ℕ} {u₁ u₂ : HeisenbergShell K d k}
    (hD : u₁.coreShift = u₂.coreShift) (hZ : u₁.centerSkew = u₂.centerSkew) : u₁ = u₂ :=
  match u₁, u₂, hD, hZ with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Default zero `HeisenbergShell` structure. -/
scoped instance instInhabitedHeisenbergShell {K : Type*} [Zero K] {d k : ℕ} :
    Inhabited (HeisenbergShell K d k) := ⟨⟨0, 0⟩⟩
/-- Skew-Hermitian predicate `Z + Zᴴ = 0` characterizing central Heisenberg matrices. -/
def IsSkewHermitian {K : Type*} [Ring K] [StarRing K] {n : Type*} (Z : Matrix n n K) : Prop :=
  Z + Zᴴ = 0
section HeisenbergSection
variable {K : Type*} [Field K] [StarRing K] {d k : ℕ}
/-- Heisenberg group multiplication law incorporating the skew-Hermitian `H₀`-cocycle. -/
def heisenbergMul (F : BesselFlag K d k) (u₁ u₂ : HeisenbergShell K d k) :
    HeisenbergShell K d k where
  coreShift := u₁.coreShift + u₂.coreShift
  centerSkew := u₁.centerSkew + u₂.centerSkew +
    (2 : K)⁻¹ • (u₂.coreShiftᴴ * coreGramMatrix F * u₁.coreShift -
      u₁.coreShiftᴴ * coreGramMatrix F * u₂.coreShift)
/-- Explicit upper-block unipotent matrix in `End(V)` attached to `u : HeisenbergShell K d k`. -/
def heisenbergMatrix (F : BesselFlag K d k) (u : HeisenbergShell K d k) :
    Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K :=
  flagBlockMatrix 1 (u.centerSkew - (2 : K)⁻¹ • (u.coreShiftᴴ * coreGramMatrix F * u.coreShift))
    (-(u.coreShiftᴴ * coreGramMatrix F)) 0 u.coreShift 1 0 1 0
/-- Matrix multiplication, identity, and inversion laws for `heisenbergMatrix`. -/
theorem heisenbergMatrix_mul [CharZero K] (F : BesselFlag K d k) (u₁ u₂ : HeisenbergShell K d k) :
    heisenbergMatrix F u₁ * heisenbergMatrix F u₂ = heisenbergMatrix F (heisenbergMul F u₁ u₂) ∧
      heisenbergMatrix F u₁ * heisenbergMatrix F ⟨-u₁.coreShift, -u₁.centerSkew⟩ = 1 ∧
      heisenbergMatrix F (⟨0, 0⟩ : HeisenbergShell K d k) = 1 := by
  have hz : heisenbergMatrix F (⟨0, 0⟩ : HeisenbergShell K d k) = 1 := by
    unfold heisenbergMatrix
    simp [flagBlockMatrix_one]
  have hmul (v₁ v₂ : HeisenbergShell K d k) : heisenbergMatrix F v₁ * heisenbergMatrix F v₂ =
      heisenbergMatrix F (heisenbergMul F v₁ v₂) := by
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    unfold heisenbergMatrix
    rw [flagBlockMatrix_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · simp only [Matrix.neg_mul, heisenbergMul, Matrix.conjTranspose_add, Matrix.add_mul,
        Matrix.mul_add]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      field_simp [htwo]
      ring
    · simp [heisenbergMul, Matrix.conjTranspose_add, Matrix.add_mul, add_comm]
    · exact add_comm v₂.coreShift v₁.coreShift
  refine ⟨hmul u₁ u₂, ?_, hz⟩
  rw [hmul, show heisenbergMul F u₁ ⟨-u₁.coreShift, -u₁.centerSkew⟩ = ⟨0, 0⟩ from
    heisenbergShell_ext (by simp [heisenbergMul])
      (by simp [heisenbergMul, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg]), hz]
/-- Group commutator of pure core-shift Heisenberg elements lands in the skew-Hermitian center. -/
theorem heisenbergCommutator_eq_center [CharZero K] (F : BesselFlag K d k)
    (D₁ D₂ : Matrix (Fin (d + 1)) (Fin k) K) :
    heisenbergMatrix F ⟨D₁, 0⟩ * heisenbergMatrix F ⟨D₂, 0⟩ *
        heisenbergMatrix F ⟨-D₁, 0⟩ * heisenbergMatrix F ⟨-D₂, 0⟩ =
      heisenbergMatrix F ⟨0, D₂ᴴ * coreGramMatrix F * D₁ - D₁ᴴ * coreGramMatrix F * D₂⟩ := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  rw [(heisenbergMatrix_mul F _ _).1, (heisenbergMatrix_mul F _ _).1,
    (heisenbergMatrix_mul F _ _).1]
  refine congrArg (heisenbergMatrix F) (heisenbergShell_ext (by simp [heisenbergMul]) ?_)
  simp only [heisenbergMul, zero_add, add_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_neg,
    Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [htwo]
  ring
/-- Every `heisenbergMatrix F u` with skew-Hermitian `u.centerSkew` preserves `H_V`. -/
theorem isHermitianIsometry_heisenbergMatrix [CharZero K] {F : BesselFlag K d k}
    (hW : F.gramW.IsHermitian) (hc : star F.anisoNorm = F.anisoNorm)
    {u : HeisenbergShell K d k} (hZ : IsSkewHermitian u.centerSkew) :
    IsHermitianIsometry (ambientGramMatrix F) (heisenbergMatrix F u) := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hH₀ : (coreGramMatrix F)ᴴ = coreGramMatrix F := (isHermitian_ambientGramMatrix hW hc).1
  let H₀ := coreGramMatrix F
  have hZ_neg : u.centerSkewᴴ = -u.centerSkew :=
    Matrix.ext fun a b => eq_neg_of_add_eq_zero_right (by simpa using congr_fun (congr_fun hZ a) b)
  have hQ_herm : (u.coreShiftᴴ * H₀ * u.coreShift)ᴴ = u.coreShiftᴴ * H₀ * u.coreShift := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH₀, Matrix.mul_assoc]
  unfold IsHermitianIsometry ambientGramMatrix heisenbergMatrix
  rw [flagBlockMatrix_conjTranspose, flagBlockMatrix_mul, flagBlockMatrix_mul]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  congr 1
  · rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH₀]
    abel
  · have htwo_star : star (2 : K) = 2 := by simp
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_inv₀, htwo_star, hQ_herm, hZ_neg]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply]
    field_simp [htwo]
    ring
  · abel
end HeisenbergSection
section UnipotentRadical
variable {K L : Type*} {d k : ℕ}
/-- Strict partial order on basis indices induced by the self-dual isotropic flag on `V`. -/
def IsFlagStrictUpper (x y : (Fin k ⊕ Fin (d + 1)) ⊕ Fin k) : Prop :=
  match x, y with
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl b) => a < b
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => True
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr a, Sum.inr b => b < a
  | _, _ => False
private theorem flagStrictUpper_irrefl (x : (Fin k ⊕ Fin (d + 1)) ⊕ Fin k) :
    ¬ IsFlagStrictUpper x x :=
  Sum.rec (fun u => Sum.rec (fun a => lt_irrefl a) (fun _ => id) u) (fun a => lt_irrefl a) x
private theorem flagStrictUpper_trans {x y z : (Fin k ⊕ Fin (d + 1)) ⊕ Fin k}
    (hxy : IsFlagStrictUpper x y) (hyz : IsFlagStrictUpper y z) : IsFlagStrictUpper x z :=
  match x, y, z, hxy, hyz with
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _), Sum.inl (Sum.inl _), h₁, h₂ => lt_trans h₁ h₂
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _), Sum.inl (Sum.inl _), _, h₂ => False.elim h₂
  | Sum.inl (Sum.inl _), Sum.inr _, Sum.inl (Sum.inl _), _, h₂ => False.elim h₂
  | Sum.inl (Sum.inl _), _, Sum.inl (Sum.inr _), _, _ => trivial
  | Sum.inl (Sum.inl _), _, Sum.inr _, _, _ => trivial
  | Sum.inl (Sum.inr _), _, Sum.inr _, _, _ => trivial
  | Sum.inl (Sum.inr _), Sum.inl _, _, h₁, _ => False.elim h₁
  | Sum.inl (Sum.inr _), Sum.inr _, Sum.inl _, _, h₂ => False.elim h₂
  | Sum.inr _, Sum.inl _, _, h₁, _ => False.elim h₁
  | Sum.inr _, Sum.inr _, Sum.inl _, _, h₂ => False.elim h₂
  | Sum.inr _, Sum.inr _, Sum.inr _, h₁, h₂ => lt_trans h₂ h₁
/-- Upper block-triangular unipotent condition on `End(V)` along `IsFlagStrictUpper`. -/
def IsFlagUnipotent [Zero K] [One K]
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) : Prop :=
  (∀ x, M x x = 1) ∧ ∀ x y, x ≠ y → ¬ IsFlagStrictUpper x y → M x y = 0
private theorem isFlagUnipotent_mul [Semiring K]
    {M₁ M₂ : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K}
    (h₁ : IsFlagUnipotent M₁) (h₂ : IsFlagUnipotent M₂) : IsFlagUnipotent (M₁ * M₂) := by
  refine ⟨fun x => ?_, fun x y hxy hnot => ?_⟩
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun z _ hzx => by
      by_cases hxz : IsFlagStrictUpper x z
      · rw [h₂.2 z x hzx (fun hzx' => flagStrictUpper_irrefl x (flagStrictUpper_trans hxz hzx')),
          mul_zero]
      · rw [h₁.2 x z hzx.symm hxz, zero_mul]]
    rw [h₁.1 x, h₂.1 x, mul_one]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by
      rcases eq_or_ne x z with rfl | hxz
      · rw [h₁.1 x, one_mul, h₂.2 x y hxy hnot]
      · rcases eq_or_ne z y with rfl | hzy
        · rw [h₁.2 x z hxz hnot, zero_mul]
        · by_cases hlt : IsFlagStrictUpper x z
          · rw [h₂.2 z y hzy (fun hzy' => hnot (flagStrictUpper_trans hlt hzy')), mul_zero]
          · rw [h₁.2 x z hxz hlt, zero_mul]
/-- Membership in the full Bessel unipotent radical `U_k ⊂ P_k ⊂ U(V)`. -/
def IsInBesselRadical [Semiring K] [StarRing K] (F : BesselFlag K d k)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) : Prop :=
  IsFlagUnipotent M ∧ IsHermitianIsometry (ambientGramMatrix F) M
/-- Ascending `k`-step shell filtration `U^{(m)} ⊂ U_k` supported on the first `m` flag steps. -/
def IsInBesselShell [Semiring K] [StarRing K] (m : ℕ) (F : BesselFlag K d k)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) : Prop :=
  IsInBesselRadical F M ∧
    (∀ a b : Fin k, m ≤ (b : ℕ) → a ≠ b → M (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) = 0) ∧
    ∀ r : Fin (d + 1), ∀ a : Fin k, m ≤ (a : ℕ) → M (Sum.inl (Sum.inr r)) (Sum.inr a) = 0
/-- Simple flag-root transvection matrix `n_{a,b}(t) ∈ N_k ⊂ U_k` for `a < b` in `Fin k`. -/
def flagRootMatrix [Ring K] [StarRing K] (d : ℕ) {k : ℕ} (a b : Fin k) (t : K) :
    Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K :=
  flagBlockMatrix (1 + Matrix.single a b t) 0 0 0 0 1 0 (1 + Matrix.single b a (-star t)) 0
private theorem one_add_single_mul [Ring K] {p q : Fin k} (hpq : p ≠ q) (c d : K) :
    (1 + Matrix.single p q c) * (1 + Matrix.single p q d) = 1 + Matrix.single p q (c + d) := by
  have hsingle : Matrix.single p q c * Matrix.single p q d = (0 : Matrix (Fin k) (Fin k) K) :=
    Matrix.ext fun _ _ => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by
        rcases eq_or_ne q x with rfl | hqx
        · simp [Matrix.single, hpq]
        · simp [Matrix.single, hqx]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hsingle, add_zero]
  exact Matrix.ext fun i j =>
    if h : p = i ∧ q = j then by simp [Matrix.single, h, add_assoc, add_comm]
    else by simp [Matrix.single, h]
/-- Additive root law and Bessel unipotent membership for `flagRootMatrix d a b t` when `a < b`. -/
theorem isInBesselRadical_flagRootMatrix [Ring K] [StarRing K] (F : BesselFlag K d k)
    {a b : Fin k} (hab : a < b) (t₁ t₂ : K) :
    flagRootMatrix d a b t₁ * flagRootMatrix d a b t₂ = flagRootMatrix d a b (t₁ + t₂) ∧
      IsFlagStrictUpper (Sum.inl (Sum.inl a) : (Fin k ⊕ Fin (d + 1)) ⊕ Fin k)
        (Sum.inl (Sum.inl b)) ∧ IsFlagUnipotent (flagRootMatrix d a b t₁) ∧
      IsInBesselRadical F (flagRootMatrix d a b t₁) := by
  have hne : a ≠ b := ne_of_lt hab
  have hba : b ≠ a := Ne.symm hne
  have hUnip : IsFlagUnipotent (flagRootMatrix d a b t₁) :=
    ⟨fun x => Sum.rec (fun u => Sum.rec (fun c => by simp [flagRootMatrix, flagBlockMatrix,
          Matrix.single, show ¬ (a = c ∧ b = c) from fun ⟨h₁, h₂⟩ => hne (h₁.trans h₂.symm)])
        Matrix.one_apply_eq u) (fun c => by simp [flagRootMatrix, flagBlockMatrix, Matrix.single,
          show ¬ (b = c ∧ a = c) from fun ⟨h₁, h₂⟩ => hba (h₁.trans h₂.symm)]) x,
      fun x y hxy hnot => match x, y, hxy, hnot with
      | Sum.inl (Sum.inl c₁), Sum.inl (Sum.inl c₂), h, hn => by
          simp [flagRootMatrix, flagBlockMatrix,
            Matrix.one_apply_ne (fun e => h (congrArg (Sum.inl ∘ Sum.inl) e)), Matrix.single,
            show ¬ (a = c₁ ∧ b = c₂) from fun ⟨h₁, h₂⟩ => hn (h₁ ▸ h₂ ▸ hab)]
      | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _), _, hn => False.elim (hn trivial)
      | Sum.inl (Sum.inl _), Sum.inr _, _, hn => False.elim (hn trivial)
      | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _), _, _ => rfl
      | Sum.inl (Sum.inr _), Sum.inl (Sum.inr _), h, _ =>
          Matrix.one_apply_ne fun e => h (congrArg (Sum.inl ∘ Sum.inr) e)
      | Sum.inl (Sum.inr _), Sum.inr _, _, hn => False.elim (hn trivial)
      | Sum.inr _, Sum.inl (Sum.inl _), _, _ => rfl
      | Sum.inr _, Sum.inl (Sum.inr _), _, _ => rfl
      | Sum.inr c₁, Sum.inr c₂, h, hn => by
          simp [flagRootMatrix, flagBlockMatrix,
            Matrix.one_apply_ne (fun e => h (congrArg Sum.inr e)), Matrix.single,
            show ¬ (b = c₁ ∧ a = c₂) from fun ⟨h₁, h₂⟩ => hn (h₁ ▸ h₂ ▸ hab)]⟩
  have hIso : IsHermitianIsometry (ambientGramMatrix F) (flagRootMatrix d a b t₁) := by
    unfold IsHermitianIsometry ambientGramMatrix flagRootMatrix
    rw [flagBlockMatrix_conjTranspose, flagBlockMatrix_mul, flagBlockMatrix_mul]
    have hconj (p q : Fin k) (c : K) : (Matrix.single p q c)ᴴ = Matrix.single q p (star c) :=
      Matrix.ext fun _ _ => by simp [Matrix.conjTranspose_apply, Matrix.single, apply_ite star,
        and_comm]
    have hdual1 : (1 + Matrix.single a b t₁)ᴴ * (1 + Matrix.single b a (-star t₁)) = 1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hconj, one_add_single_mul hba]
      simp
    have hdual2 : (1 + Matrix.single b a (-star t₁))ᴴ * (1 + Matrix.single a b t₁) = 1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hconj, star_neg, star_star,
        one_add_single_mul hne]
      simp
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, hdual1, hdual2]
  refine ⟨?_, hab, hUnip, ⟨hUnip, hIso⟩⟩
  unfold flagRootMatrix
  rw [flagBlockMatrix_mul]
  have hbot : (-star t₁) + (-star t₂) = -star (t₁ + t₂) := by
    rw [star_add]
    abel
  simp [one_add_single_mul hne, one_add_single_mul hba, hbot]
/-- Monotonicity and multiplicative closure of the shell filtration `IsInBesselShell`. -/
theorem isInBesselShell_mono_and_mul [Semiring K] [StarRing K] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (F : BesselFlag K d k)
    {M₁ M₂ : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K}
    (h₁ : IsInBesselShell m₁ F M₁) (h₂ : IsInBesselShell m₁ F M₂) :
    IsInBesselShell m₂ F M₁ ∧ IsInBesselShell m₁ F (M₁ * M₂) := by
  refine ⟨⟨h₁.1, fun a b hb hne => h₁.2.1 a b (le_trans hm hb) hne,
    fun r a ha => h₁.2.2 r a (le_trans hm ha)⟩, ?_⟩
  rcases h₁ with ⟨⟨hU₁, hIso₁⟩, hA₁, hD₁⟩
  rcases h₂ with ⟨⟨hU₂, hIso₂⟩, hA₂, hD₂⟩
  have hIsoM : IsHermitianIsometry (ambientGramMatrix F) (M₁ * M₂) := by
    unfold IsHermitianIsometry at hIso₁ hIso₂ ⊢
    calc (M₁ * M₂)ᴴ * ambientGramMatrix F * (M₁ * M₂)
        = M₂ᴴ * (M₁ᴴ * ambientGramMatrix F * M₁) * M₂ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ambientGramMatrix F := by rw [hIso₁, hIso₂]
  refine ⟨⟨isFlagUnipotent_mul hU₁ hU₂, hIsoM⟩, fun a b hb hne => ?_, fun r a ha => ?_⟩
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hmid : (∑ x : Fin (d + 1), M₁ (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr x)) *
        M₂ (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl b))) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hU₂.2 (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl b)) (by simp) id, mul_zero]
    have hbot : (∑ x : Fin k, M₁ (Sum.inl (Sum.inl a)) (Sum.inr x) *
        M₂ (Sum.inr x) (Sum.inl (Sum.inl b))) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hU₂.2 (Sum.inr x) (Sum.inl (Sum.inl b)) (by simp) id, mul_zero]
    rw [hmid, hbot, add_zero, add_zero]
    exact Finset.sum_eq_zero fun x _ => by
      rcases eq_or_ne x b with rfl | hxb
      · rw [hA₁ a x hb hne, zero_mul]
      · rw [hA₂ x b hb hxb, mul_zero]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have htop : (∑ x : Fin k, M₁ (Sum.inl (Sum.inr r)) (Sum.inl (Sum.inl x)) *
        M₂ (Sum.inl (Sum.inl x)) (Sum.inr a)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [hU₁.2 (Sum.inl (Sum.inr r)) (Sum.inl (Sum.inl x)) (by simp) id, zero_mul]
    have hmid : (∑ x : Fin (d + 1), M₁ (Sum.inl (Sum.inr r)) (Sum.inl (Sum.inr x)) *
        M₂ (Sum.inl (Sum.inr x)) (Sum.inr a)) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hD₂ x a ha, mul_zero]
    rw [htop, hmid, zero_add, zero_add]
    exact Finset.sum_eq_zero fun x _ =>
      if hxm : m₁ ≤ (x : ℕ) then by rw [hD₁ r x hxm, zero_mul]
      else by
        have hlt : x < a := Fin.lt_def.mpr (lt_of_lt_of_le (not_le.mp hxm) ha)
        rw [hU₂.2 (Sum.inr x) (Sum.inr a) (fun h => ne_of_lt hlt (Sum.inr.inj h))
          (not_lt.mpr (le_of_lt hlt)), mul_zero]
/-- The generic Bessel linear functional `λ_k(M)` on `End(V)`. -/
def besselLinearForm [Semiring K] [StarRing K] (F : BesselFlag K d k)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) : K :=
  (∑ p : Fin k × Fin k,
      if (p.1 : ℕ) + 1 = (p.2 : ℕ) then M (Sum.inl (Sum.inl p.1)) (Sum.inl (Sum.inl p.2)) else 0) +
    ∑ a : Fin k, if (a : ℕ) + 1 = k then
      hermitianPairing (ambientGramMatrix F) (anisoLineVec K d k)
        (M.mulVec (isotropicNegVec K d a)) else 0
/-- The multiplicative generic Bessel character `ν_k = ψ ∘ λ_k` attached to `ψ : AddChar K L`. -/
def besselChar [Semiring K] [StarRing K] [CommMonoid L] (F : BesselFlag K d k) (ψ : AddChar K L)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) : L :=
  ψ (besselLinearForm F M)
/-- Predicate that an additive character `ψ : AddChar S L` is nontrivial. -/
def IsNontrivialAddChar {S L : Type*} [AddMonoid S] [Monoid L] (ψ : AddChar S L) : Prop :=
  ∃ x : S, ψ x ≠ 1
private theorem pairing_aniso_mulVec_neg [Semiring K] [StarRing K] (F : BesselFlag K d k)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) (a : Fin k) :
    hermitianPairing (ambientGramMatrix F) (anisoLineVec K d k)
        (M.mulVec (isotropicNegVec K d a)) = F.anisoNorm * M (Sum.inl (Sum.inr 0)) (Sum.inr a) := by
  unfold hermitianPairing anisoLineVec isotropicNegVec
  rw [Finset.sum_eq_single_of_mem (Sum.inl (Sum.inr 0)) (Finset.mem_univ _)
      (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hi]),
    Finset.sum_eq_single_of_mem (Sum.inl (Sum.inr 0)) (Finset.mem_univ _) (fun j _ hj => by
      rcases j with (b | s) | b
      · simp [ambientGramMatrix, flagBlockMatrix]
      · cases s using Fin.cases
        · exact False.elim (hj rfl)
        · simp [ambientGramMatrix, flagBlockMatrix, coreGramMatrix]
      · simp [ambientGramMatrix, flagBlockMatrix]),
    show M.mulVec (Pi.single (Sum.inr a) 1) (Sum.inl (Sum.inr 0)) =
        M (Sum.inl (Sum.inr 0)) (Sum.inr a) by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (Sum.inr a) (Finset.mem_univ _)
        (fun y _ hy => by simp [Pi.single_eq_of_ne hy])]
      simp]
  simp [ambientGramMatrix, flagBlockMatrix, coreGramMatrix]
private theorem besselLinearForm_mul [Semiring K] [StarRing K] (F : BesselFlag K d k)
    {M₁ M₂ : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K}
    (h₁ : IsFlagUnipotent M₁) (h₂ : IsFlagUnipotent M₂) :
    besselLinearForm F (M₁ * M₂) = besselLinearForm F M₁ + besselLinearForm F M₂ := by
  unfold besselLinearForm
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · split_ifs with hp
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hmid : (∑ x : Fin (d + 1), M₁ (Sum.inl (Sum.inl p.1)) (Sum.inl (Sum.inr x)) *
          M₂ (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl p.2))) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [h₂.2 (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl p.2)) (by simp) id, mul_zero]
      have hbot : (∑ x : Fin k, M₁ (Sum.inl (Sum.inl p.1)) (Sum.inr x) *
          M₂ (Sum.inr x) (Sum.inl (Sum.inl p.2))) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [h₂.2 (Sum.inr x) (Sum.inl (Sum.inl p.2)) (by simp) id, mul_zero]
      rw [hmid, hbot, add_zero, add_zero]
      have hne : p.1 ≠ p.2 := fun h => by
        have hv : (p.1 : ℕ) = (p.2 : ℕ) := congr_arg Fin.val h
        omega
      rw [← Finset.sum_subset (s₁ := {p.1, p.2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne, h₁.1 _, h₂.1 _, one_mul, mul_one, add_comm]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hx1v : (x : ℕ) ≠ (p.1 : ℕ) := fun h => hx.1 (Fin.ext h)
        have hx2v : (x : ℕ) ≠ (p.2 : ℕ) := fun h => hx.2 (Fin.ext h)
        exact if hlt : (x : ℕ) < (p.1 : ℕ) then by
          rw [h₁.2 (Sum.inl (Sum.inl p.1)) (Sum.inl (Sum.inl x)) (by simp [Ne.symm hx.1])
            (not_lt.mpr (le_of_lt (Fin.lt_def.mpr hlt))), zero_mul]
        else by
          rw [h₂.2 (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl p.2)) (by simp [hx.2])
            (not_lt.mpr (le_of_lt (Fin.lt_def.mpr (by omega)))), mul_zero]
    · simp
  · split_ifs with ha
    · rw [pairing_aniso_mulVec_neg, pairing_aniso_mulVec_neg, pairing_aniso_mulVec_neg, ← mul_add]
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have htop : (∑ x : Fin k, M₁ (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl x)) *
          M₂ (Sum.inl (Sum.inl x)) (Sum.inr a)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [h₁.2 (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl x)) (by simp) id, zero_mul]
      rw [htop, zero_add,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun x _ hx0 => by
          rw [h₁.2 (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr x)) (by simp [hx0.symm]) id, zero_mul]),
        Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun x _ hxa => by
          have hxv : (x : ℕ) ≠ (a : ℕ) := fun h => hxa (Fin.ext h)
          have hxk : (x : ℕ) < k := x.isLt
          rw [h₂.2 (Sum.inr x) (Sum.inr a) (by simp [hxa])
            (not_lt.mpr (le_of_lt (Fin.lt_def.mpr (by omega)))), mul_zero]),
        h₁.1 _, one_mul, h₂.1 _, mul_one, add_comm]
    · simp
/-- Multiplicativity and identity preservation of `besselChar` on flag-unipotent matrices. -/
theorem besselChar_mul [Semiring K] [StarRing K] [CommMonoid L] (F : BesselFlag K d k)
    (ψ : AddChar K L)
    {M₁ M₂ : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K}
    (h₁ : IsFlagUnipotent M₁) (h₂ : IsFlagUnipotent M₂) :
    besselChar F ψ (M₁ * M₂) = besselChar F ψ M₁ * besselChar F ψ M₂ ∧ besselChar F ψ 1 = 1 := by
  refine ⟨by
    unfold besselChar
    rw [besselLinearForm_mul F h₁ h₂, ψ.map_add_eq_mul], ?_⟩
  unfold besselChar besselLinearForm
  rw [Finset.sum_eq_zero (fun p _ => by
      split_ifs with hp
      · exact Matrix.one_apply_ne fun h => by
          have hv := congr_arg Fin.val (Sum.inl.inj (Sum.inl.inj h))
          omega
      · rfl),
    Finset.sum_eq_zero (fun a _ => by
      split_ifs with ha
      · rw [pairing_aniso_mulVec_neg, Matrix.one_apply_ne (by simp), mul_zero]
      · rfl), add_zero, ψ.map_zero_eq_one]
/-- Conjugation invariance `ν_k(ι_W(g₁) * M * ι_W(g₂)) = ν_k(M)` of `besselChar` under `U(W)`. -/
theorem besselChar_conj_stabilizer [Semiring K] [StarRing K] [CommMonoid L] (F : BesselFlag K d k)
    (ψ : AddChar K L) (g₁ g₂ : Matrix (Fin d) (Fin d) K)
    (M : Matrix ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) ((Fin k ⊕ Fin (d + 1)) ⊕ Fin k) K) :
    besselChar F ψ (stabilizerEmbedAmbient k g₁ * M * stabilizerEmbedAmbient k g₂) =
      besselChar F ψ M := by
  have hM : M = flagBlockMatrix (M.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
    (M.submatrix (Sum.inl ∘ Sum.inl) Sum.inr) (M.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
    (M.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)) (M.submatrix (Sum.inl ∘ Sum.inr) Sum.inr)
    (M.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) (M.submatrix Sum.inr (Sum.inl ∘ Sum.inl))
    (M.submatrix Sum.inr Sum.inr) (M.submatrix Sum.inr (Sum.inl ∘ Sum.inr)) :=
    Matrix.ext fun x y => Sum.rec (fun u => Sum.rec
      (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s) (fun _ => rfl) y)
      (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s) (fun _ => rfl) y) u)
      (fun _ => Sum.rec (fun s => Sum.rec (fun _ => rfl) (fun _ => rfl) s) (fun _ => rfl) y) x
  unfold besselChar stabilizerEmbedAmbient
  congr 1
  rw [hM, flagBlockMatrix_mul, flagBlockMatrix_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  unfold besselLinearForm
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
  split_ifs with ha
  · rw [pairing_aniso_mulVec_neg, pairing_aniso_mulVec_neg]
    congr 1
    change (coreGramMatrix (⟨g₁, 1⟩ : BesselFlag K d 0) * M.submatrix (Sum.inl ∘ Sum.inr) Sum.inr)
        0 a = M (Sum.inl (Sum.inr 0)) (Sum.inr a)
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [coreGramMatrix]
  · rfl
/-- Evaluation and nondegeneracy of `besselLinearForm` on the top anisotropic root subgroup. -/
theorem besselLinearForm_anisoRoot [Field K] [StarRing K] (F : BesselFlag K d k)
    {a : Fin k} (ha : (a : ℕ) + 1 = k) (t : K) :
    besselLinearForm F (heisenbergMatrix F ⟨Matrix.single 0 a t, 0⟩) = F.anisoNorm * t ∧
      (F.anisoNorm ≠ 0 → Function.Bijective fun s : K =>
        besselLinearForm F (heisenbergMatrix F ⟨Matrix.single 0 a s, 0⟩)) := by
  have heval (s : K) :
      besselLinearForm F (heisenbergMatrix F ⟨Matrix.single 0 a s, 0⟩) = F.anisoNorm * s := by
    unfold besselLinearForm
    rw [Finset.sum_eq_zero (fun p _ => by
        split_ifs with hp
        · exact Matrix.one_apply_ne fun h => by
            have hv := congr_arg Fin.val h
            omega
        · rfl), zero_add,
      Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hba => by
        simp [show ¬ ((b : ℕ) + 1 = k) from fun hbk => hba (Fin.ext (by omega))]]
    simp only [ha, ↓reduceIte]
    rw [pairing_aniso_mulVec_neg]
    simp [heisenbergMatrix, flagBlockMatrix]
  refine ⟨heval t, fun hc0 => ?_⟩
  simp_rw [heval]
  exact ⟨fun _ _ => mul_left_cancel₀ hc0, fun y => ⟨F.anisoNorm⁻¹ * y, mul_inv_cancel_left₀ hc0 y⟩⟩
/-- Evaluation of `besselLinearForm` on a simple superdiagonal flag-root transvection. -/
theorem besselLinearForm_flagRoot [Ring K] [StarRing K] (F : BesselFlag K d k) {a b : Fin k}
    (hab : (a : ℕ) + 1 = (b : ℕ)) (t : K) : besselLinearForm F (flagRootMatrix d a b t) = t := by
  unfold besselLinearForm
  rw [Finset.sum_eq_single_of_mem (a, b) (Finset.mem_univ _) (fun p _ hp => by
      split_ifs with hp_adj
      · have hp_ne : p.1 ≠ p.2 := fun h => by
          have hv := congr_arg Fin.val h
          omega
        simp [flagRootMatrix, flagBlockMatrix, Matrix.one_apply_ne hp_ne, Matrix.single,
          show ¬ (a = p.1 ∧ b = p.2) from fun ⟨h₁, h₂⟩ => hp (Prod.ext h₁.symm h₂.symm)]
      · rfl),
    Finset.sum_eq_zero (fun c _ => by
      split_ifs with hc
      · rw [pairing_aniso_mulVec_neg]
        simp [flagRootMatrix, flagBlockMatrix]
      · rfl), add_zero]
  simp [hab, flagRootMatrix, flagBlockMatrix,
    Matrix.one_apply_ne (fun h => Nat.succ_ne_self (a : ℕ) (hab.trans (congr_arg Fin.val h.symm))),
    Matrix.single]
end UnipotentRadical
/-! ### Mackey orbit vanishing and one-step Jacquet-Bessel reduction -/
section MackeyReduction
variable {L R EV EW : Type*} [Field L] [Monoid R] [AddCommGroup EV] [Module L EV]
  [AddCommGroup EW] [Module L EW]
/-- Submodule of `(R, ν)`-equivariant `L`-bilinear pairings realizing `Hom_R(π_V ⊗ π_W, ν)`. -/
def besselHomSubmodule (ρV : Representation L R EV) (ρW : Representation L R EW)
    (ν : R →* L) : Submodule L (EV →ₗ[L] EW →ₗ[L] L) where
  carrier := {B | ∀ (r : R) (v : EV) (w : EW), B (ρV r v) (ρW r w) = ν r * B v w}
  add_mem' h₁ h₂ r v w := by simp [h₁ r v w, h₂ r v w, mul_add]
  zero_mem' _ _ _ := by simp
  smul_mem' _ _ hB r v w := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hB r v w]
    ring
/-- Membership characterization for `besselHomSubmodule`. -/
@[scoped simp] theorem mem_besselHomSubmodule {ρV : Representation L R EV}
    {ρW : Representation L R EW} {ν : R →* L} {B : EV →ₗ[L] EW →ₗ[L] L} :
    B ∈ besselHomSubmodule ρV ρW ν ↔
      ∀ (r : R) (v : EV) (w : EW), B (ρV r v) (ρW r w) = ν r * B v w := Iff.rfl
/-- Finite-dimensional Bessel multiplicity `dim_L Hom_R(π_V ⊗ π_W, ν)`. -/
noncomputable def besselMultiplicity [FiniteDimensional L EV] [FiniteDimensional L EW]
    (ρV : Representation L R EV) (ρW : Representation L R EW) (ν : R →* L) : ℕ :=
  have : FiniteDimensional L (EV →ₗ[L] EW →ₗ[L] L) := inferInstance
  Module.finrank L (besselHomSubmodule ρV ρW ν)
/-- Non-open Mackey stratum obstruction: `u ∈ R` acts on `EV` by `χ`, fixes `EW`, and `χ ≠ ν(u)`. -/
def HasNonOpenOrbitMismatch (ρV : Representation L R EV) (ρW : Representation L R EW)
    (ν : R →* L) : Prop :=
  ∃ u : R, ∃ χ : L, (∀ v : EV, ρV u v = χ • v) ∧ (∀ w : EW, ρW u w = w) ∧ χ ≠ ν u
/-- Non-open Mackey orbit vanishing under `HasNonOpenOrbitMismatch`. -/
theorem besselMultiplicity_eq_zero_of_mismatch [FiniteDimensional L EV] [FiniteDimensional L EW]
    {ρV : Representation L R EV} {ρW : Representation L R EW} {ν : R →* L}
    (h : HasNonOpenOrbitMismatch ρV ρW ν) :
    besselHomSubmodule ρV ρW ν = ⊥ ∧ besselMultiplicity ρV ρW ν = 0 := by
  have hbot : besselHomSubmodule ρV ρW ν = ⊥ := by
    rcases h with ⟨u, χ, hV, hW, hne⟩
    rw [eq_bot_iff]
    intro B hB
    rw [Submodule.mem_bot]
    ext v w
    have heq : χ * B v w = ν u * B v w := by
      calc χ * B v w = B (χ • v) w := by simp
        _ = B (ρV u v) (ρW u w) := by rw [hV v, hW w]
        _ = ν u * B v w := hB u v w
    exact (mul_eq_zero.mp (by rw [sub_mul, heq, sub_self] : (χ - ν u) * B v w = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  refine ⟨hbot, ?_⟩
  unfold besselMultiplicity
  rw [hbot]
  exact finrank_bot L (EV →ₗ[L] EW →ₗ[L] L)
end MackeyReduction
/-- Monoid character on `Multiplicative K` induced by the anisotropic root pairing `t ↦ ψ(c₀ t)`. -/
def anisoRootMonoidChar {K L : Type*} [Semiring K] [CommMonoid L] {d k : ℕ}
    (F : BesselFlag K d k) (ψ : AddChar K L) : Multiplicative K →* L where
  toFun t := ψ (F.anisoNorm * Multiplicative.toAdd t)
  map_one' := by simp [toAdd_one, ψ.map_zero_eq_one]
  map_mul' _ _ := by simp [toAdd_mul, mul_add, ψ.map_add_eq_mul]
/-- Non-open strata fixed by the anisotropic root subgroup satisfy `HasNonOpenOrbitMismatch`. -/
theorem hasMismatch_of_anisoRoot {K L EV EW : Type*} [Field K] [StarRing K] [Field L] {d k : ℕ}
    {F : BesselFlag K d k} (hF : IsBesselFlag F) {ψ : AddChar K L} (hψ : IsNontrivialAddChar ψ)
    [AddCommGroup EV] [Module L EV] [AddCommGroup EW] [Module L EW]
    {ρV : Representation L (Multiplicative K) EV} {ρW : Representation L (Multiplicative K) EW}
    (hV : ∀ (t : Multiplicative K) (v : EV), ρV t v = v)
    (hW : ∀ (t : Multiplicative K) (w : EW), ρW t w = w) :
    HasNonOpenOrbitMismatch ρV ρW (anisoRootMonoidChar F ψ) := by
  rcases hψ with ⟨x, hx⟩
  exact ⟨Multiplicative.ofAdd (F.anisoNorm⁻¹ * x), 1,
    fun v => by simpa using hV (Multiplicative.ofAdd (F.anisoNorm⁻¹ * x)) v, hW _,
    by simp [anisoRootMonoidChar, mul_inv_cancel_left₀ hF.2.2.1, hx.symm]⟩
section ParabolicShell
variable {L R₀ E₀ EW : Type*} [Field L] [Group R₀] [AddCommGroup E₀] [Module L E₀]
  [AddCommGroup EW] [Module L EW]
/-- Induced representation of `Multiplicative S × R₀` on the open unipotent shell orbit `S → E₀`. -/
def openShellIndRep (S : Type*) [AddCommGroup S] (ρ₀ : Representation L R₀ E₀) :
    Representation L (Multiplicative S × R₀) (S → E₀) where
  toFun g := { toFun := fun f x => ρ₀ g.2 (f (x + Multiplicative.toAdd g.1))
               map_add' := fun _ _ => funext fun _ => map_add (ρ₀ g.2) _ _
               map_smul' := fun c _ => funext fun _ => map_smul (ρ₀ g.2) c _ }
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [toAdd_mul, add_assoc]
/-- Inflation of an `R₀`-representation `EW` to `Multiplicative S × R₀` trivial on `S`. -/
def shellInflatedRep (S : Type*) [AddCommGroup S] (ρW : Representation L R₀ EW) :
    Representation L (Multiplicative S × R₀) EW :=
  { toFun := fun g => ρW g.2, map_one' := by simp, map_mul' := fun _ _ => by simp }
/-- Extended Bessel character `(s, r₀) ↦ ψ_S(s) * ν₀(r₀)` on `Multiplicative S × R₀`. -/
def shellExtendedChar {S : Type*} [AddCommGroup S] (ψS : AddChar S L) (ν₀ : R₀ →* L) :
    Multiplicative S × R₀ →* L where
  toFun g := ψS (Multiplicative.toAdd g.1) * ν₀ g.2
  map_one' := by simp [toAdd_one, ψS.map_zero_eq_one]
  map_mul' _ _ := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ψS.map_add_eq_mul, map_mul]
    ring
/-- Canonical Shapiro-Bessel linear equivalence on the open orbit. -/
def openOrbitBesselEquiv (S : Type*) [AddCommGroup S] [Fintype S] [DecidableEq S]
    (ρ₀ : Representation L R₀ E₀) (ρW : Representation L R₀ EW) (ψS : AddChar S L) (ν₀ : R₀ →* L) :
    besselHomSubmodule (openShellIndRep S ρ₀) (shellInflatedRep S ρW) (shellExtendedChar ψS ν₀)
      ≃ₗ[L] besselHomSubmodule ρ₀ ρW ν₀ where
  toFun B :=
    ⟨{ toFun := fun v => B.1 (Pi.single 0 v)
       map_add' := fun _ _ => by rw [Pi.single_add, map_add]
       map_smul' := fun _ _ => by rw [Pi.single_smul, map_smul, RingHom.id_apply] },
     fun r₀ v w => by
       have hact : openShellIndRep S ρ₀ (1, r₀) (Pi.single 0 v) = Pi.single 0 (ρ₀ r₀ v) :=
         funext fun x => by
           rcases eq_or_ne x 0 with rfl | hx
           · simp [openShellIndRep]
           · simp [openShellIndRep, Pi.single_eq_of_ne hx]
       simpa [hact, shellInflatedRep, shellExtendedChar, ψS.map_zero_eq_one] using
         B.2 (1, r₀) (Pi.single 0 v) w⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
  invFun B₀ :=
    ⟨∑ s : S, ψS (-s) • B₀.1.comp (LinearMap.proj s), fun g f w => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, smul_eq_mul, openShellIndRep, shellInflatedRep, shellExtendedChar,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_congr rfl fun s _ => show
          _ = (ψS (Multiplicative.toAdd g.1) * ν₀ g.2) * (ψS (-(s + Multiplicative.toAdd g.1)) *
            B₀.1 (f (s + Multiplicative.toAdd g.1)) w) by
        rw [B₀.2 g.2 (f (s + Multiplicative.toAdd g.1)) w,
          ← (ψS.map_add_eq_mul (Multiplicative.toAdd g.1)
            (-(s + Multiplicative.toAdd g.1))).symm.trans (congrArg ψS (by abel))]
        ring, ← Finset.mul_sum]
      exact congrArg _
        (Fintype.sum_equiv (Equiv.addRight (Multiplicative.toAdd g.1)) _ _ fun _ => rfl)⟩
  left_inv B := Subtype.ext <| LinearMap.ext fun f => LinearMap.ext fun w => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun s _ => show _ = B.1 (Pi.single s (f s)) w by
      have hshift : openShellIndRep S ρ₀ (Multiplicative.ofAdd s, 1) (Pi.single s (f s)) =
          Pi.single 0 (f s) := funext fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp [openShellIndRep]
        · simp [openShellIndRep, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne
            (show x + s ≠ s from fun h => hx (add_right_cancel (h.trans (zero_add s).symm)))]
      have hB := B.2 (Multiplicative.ofAdd s, 1) (Pi.single s (f s)) w
      simp only [hshift, shellInflatedRep, map_one, one_apply_eq_self, shellExtendedChar,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one] at hB
      rw [hB, ← mul_assoc, show ψS (-s) * ψS s = 1 by
        rw [← ψS.map_add_eq_mul, neg_add_cancel, ψS.map_zero_eq_one], one_mul],
      ← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single f]
  right_inv B₀ := Subtype.ext <| LinearMap.ext fun v => LinearMap.ext fun w => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)
      (fun s _ hs => by simp [Pi.single_eq_of_ne hs])]
    simp [ψS.map_zero_eq_one]
end ParabolicShell
/-- Algebraic maps for a one-step Mackey filtration `0 → (S → E₀) → EPar → EClosed → 0`. -/
structure MackeyFiltrationStep (L S R₀ E₀ EPar EClosed : Type*) [Field L] [AddCommGroup S]
    [Group R₀] [AddCommGroup E₀] [Module L E₀] [AddCommGroup EPar] [Module L EPar]
    [AddCommGroup EClosed] [Module L EClosed] where
  /-- Core representation `π₀` of `R₀` on `E₀`. -/
  coreRep : Representation L R₀ E₀
  /-- Induced representation restricted to `Multiplicative S × R₀` on `EPar`. -/
  parRep : Representation L (Multiplicative S × R₀) EPar
  /-- Non-open Bruhat quotient representation on `EClosed`. -/
  closedRep : Representation L (Multiplicative S × R₀) EClosed
  /-- Injection `ι : (S → E₀) →ₗ[L] EPar` of the open cell. -/
  openEmbed : (S → E₀) →ₗ[L] EPar
  /-- Quotient map `p : EPar →ₗ[L] EClosed` onto the closed stratum. -/
  closedProj : EPar →ₗ[L] EClosed
section MackeyStep
variable {L S R₀ E₀ EPar EClosed EW : Type*} [Field L] [AddCommGroup S] [Group R₀]
  [AddCommGroup E₀] [Module L E₀] [AddCommGroup EPar] [Module L EPar]
  [AddCommGroup EClosed] [Module L EClosed] [AddCommGroup EW] [Module L EW]
/-- Extensionality for `MackeyFiltrationStep`. -/
@[scoped ext] theorem mackeyFiltrationStep_ext {M₁ M₂ : MackeyFiltrationStep L S R₀ E₀ EPar EClosed}
    (hc : M₁.coreRep = M₂.coreRep) (hp : M₁.parRep = M₂.parRep) (hcl : M₁.closedRep = M₂.closedRep)
    (ho : M₁.openEmbed = M₂.openEmbed) (hpr : M₁.closedProj = M₂.closedProj) : M₁ = M₂ :=
  match M₁, M₂, hc, hp, hcl, ho, hpr with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Default `MackeyFiltrationStep` with trivial actions and zero maps. -/
scoped instance instInhabitedMackeyFiltrationStep :
    Inhabited (MackeyFiltrationStep L S R₀ E₀ EPar EClosed) := ⟨⟨1, 1, 1, 0, 0⟩⟩
/-- Short-exactness predicate `0 → (S → E₀) → EPar → EClosed → 0` for `MackeyFiltrationStep`. -/
def IsIntertwiningExact (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed) : Prop :=
  Function.Injective M.openEmbed ∧ Function.Surjective M.closedProj ∧
    LinearMap.range M.openEmbed = LinearMap.ker M.closedProj
/-- `(S × R₀)`-equivariance and trivial unipotent action on `EClosed` for `MackeyFiltrationStep`. -/
def IsMackeyEquivariant (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed) : Prop :=
  (∀ g x, M.parRep g (M.openEmbed x) = M.openEmbed (openShellIndRep S M.coreRep g x)) ∧
    (∀ g y, M.closedProj (M.parRep g y) = M.closedRep g (M.closedProj y)) ∧
    ∀ (s : Multiplicative S) (z : EClosed), M.closedRep (s, 1) z = z
/-- Canonical direct-sum Mackey filtration on `(T → E₀) × EClosed`. -/
def canonicalMackeyStep (T : Type*) [AddCommGroup T] (ρ₀ : Representation L R₀ E₀)
    (ρClosed : Representation L R₀ EClosed) :
    MackeyFiltrationStep L T R₀ E₀ ((T → E₀) × EClosed) EClosed where
  coreRep := ρ₀
  parRep := { toFun := fun g => .prodMap (openShellIndRep T ρ₀ g) (shellInflatedRep T ρClosed g)
              map_one' := LinearMap.ext fun _ => Prod.ext (by simp) (by simp)
              map_mul' := fun _ _ => LinearMap.ext fun _ => Prod.ext (by simp) (by simp) }
  closedRep := shellInflatedRep T ρClosed
  openEmbed := LinearMap.inl L (T → E₀) EClosed
  closedProj := LinearMap.snd L (T → E₀) EClosed
/-- Exactness and `(T × R₀)`-equivariance of `canonicalMackeyStep`. -/
theorem isExact_canonicalMackeyStep (T : Type*) [AddCommGroup T] (ρ₀ : Representation L R₀ E₀)
    (ρClosed : Representation L R₀ EClosed) :
    IsIntertwiningExact (canonicalMackeyStep T ρ₀ ρClosed) ∧
      IsMackeyEquivariant (canonicalMackeyStep T ρ₀ ρClosed) := by
  refine ⟨⟨LinearMap.inl_injective, LinearMap.snd_surjective, ?_⟩,
    ⟨fun _ _ => Prod.ext rfl (by simp [canonicalMackeyStep, shellInflatedRep]), fun _ _ => rfl,
      fun _ _ => by simp [canonicalMackeyStep, shellInflatedRep]⟩⟩
  ext ⟨f, z⟩
  exact ⟨fun ⟨_, hg⟩ => by simpa [canonicalMackeyStep] using (Prod.ext_iff.mp hg).2.symm,
    fun hz => ⟨f, Prod.ext rfl (by simpa [canonicalMackeyStep] using hz.symm)⟩⟩
/-- Open-cell restriction composed with `openOrbitBesselEquiv` on `MackeyFiltrationStep`. -/
def mackeyOpenPullback [Fintype S] [DecidableEq S] (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed)
    (ρW : Representation L R₀ EW) (ψS : AddChar S L) (ν₀ : R₀ →* L)
    (hEquiv : IsMackeyEquivariant M) :
    besselHomSubmodule M.parRep (shellInflatedRep S ρW) (shellExtendedChar ψS ν₀) →ₗ[L]
      besselHomSubmodule M.coreRep ρW ν₀ :=
  (openOrbitBesselEquiv S M.coreRep ρW ψS ν₀).toLinearMap.comp
    ({ toFun := fun B => ⟨B.1.comp M.openEmbed, fun g f w => by
         simpa [hEquiv.1 g f] using B.2 g (M.openEmbed f) w⟩
       map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
       map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl) } :
      _ →ₗ[L] besselHomSubmodule (openShellIndRep S M.coreRep) (shellInflatedRep S ρW)
        (shellExtendedChar ψS ν₀))
/-- Bijectivity of `mackeyOpenPullback` on any exact `MackeyFiltrationStep` when `ψS ≠ 1`. -/
theorem bijective_mackeyOpenPullback [CharZero L] [Fintype S] [DecidableEq S]
    (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed) (ρW : Representation L R₀ EW)
    (ψS : AddChar S L) (ν₀ : R₀ →* L) (hExact : IsIntertwiningExact M)
    (hEquiv : IsMackeyEquivariant M) (hψ : IsNontrivialAddChar ψS) :
    Function.Bijective (mackeyOpenPullback M ρW ψS ν₀ hEquiv) := by
  rcases hψ with ⟨s₀, hs₀⟩
  have hsub_ne : ψS s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀
  have hdiff_range (y : EPar) :
      M.parRep (Multiplicative.ofAdd s₀, 1) y - y ∈ LinearMap.range M.openEmbed := by
    rw [hExact.2.2, LinearMap.mem_ker, map_sub, hEquiv.2.1, hEquiv.2.2, sub_self]
  refine ⟨fun B₁ B₂ hEq => ?_, fun B₀ => ?_⟩
  · have hcomp : B₁.1.comp M.openEmbed = B₂.1.comp M.openEmbed := congrArg Subtype.val
      ((openOrbitBesselEquiv S M.coreRep ρW ψS ν₀).injective
        (by simpa [mackeyOpenPullback] using hEq))
    refine Subtype.ext <| LinearMap.ext fun y => LinearMap.ext fun w => ?_
    rcases hdiff_range y with ⟨f, hf⟩
    have hopen_eq : B₁.1 (M.parRep (Multiplicative.ofAdd s₀, 1) y - y) w =
        B₂.1 (M.parRep (Multiplicative.ofAdd s₀, 1) y - y) w :=
      hf ▸ LinearMap.congr_fun (LinearMap.congr_fun hcomp f) w
    have heq1 := B₁.2 (Multiplicative.ofAdd s₀, 1) y w
    have heq2 := B₂.2 (Multiplicative.ofAdd s₀, 1) y w
    simp only [shellInflatedRep, map_one, one_apply_eq_self, shellExtendedChar,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one] at heq1 heq2
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, heq1, heq2,
      ← sub_one_mul, ← sub_one_mul] at hopen_eq
    exact mul_left_cancel₀ hsub_ne hopen_eq
  · rcases M.openEmbed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hExact.1) with
      ⟨σ, hσ⟩
    let Bopen := (openOrbitBesselEquiv S M.coreRep ρW ψS ν₀).symm B₀
    let Braw : EPar →ₗ[L] EW →ₗ[L] L := Bopen.1.comp σ
    have hcard_ne : (Fintype.card S : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let Bavg : EPar →ₗ[L] EW →ₗ[L] L :=
      (Fintype.card S : L)⁻¹ • ∑ s : S, ψS (-s) • Braw.comp (M.parRep (Multiplicative.ofAdd s, 1))
    have hBavg_open (f : S → E₀) : Bavg (M.openEmbed f) = Bopen.1 f := LinearMap.ext fun w => by
      simp only [Bavg, Braw, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        smul_eq_mul]
      rw [Finset.sum_congr rfl fun s _ => show _ = Bopen.1 f w by
          have hσ_app := LinearMap.congr_fun hσ (openShellIndRep S M.coreRep
            (Multiplicative.ofAdd s, 1) f)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at hσ_app
          rw [hEquiv.1 (Multiplicative.ofAdd s, 1) f, hσ_app]
          have hb := Bopen.2 (Multiplicative.ofAdd s, 1) f w
          simp only [shellInflatedRep, map_one, one_apply_eq_self, shellExtendedChar,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one] at hb
          rw [hb, ← mul_assoc, show ψS (-s) * ψS s = 1 by
            rw [← ψS.map_add_eq_mul, neg_add_cancel, ψS.map_zero_eq_one], one_mul],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hcard_ne (Bopen.1 f w)
    have hBavg_S (s₁ : S) (y : EPar) (w : EW) :
        Bavg (M.parRep (Multiplicative.ofAdd s₁, 1) y) w = ψS s₁ * Bavg y w := by
      simp only [Bavg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun s _ => show
          _ = ψS s₁ * (ψS (-(s + s₁)) * Braw (M.parRep (Multiplicative.ofAdd (s + s₁), 1) y) w) by
        have hp : (Multiplicative.ofAdd s, (1 : R₀)) * (Multiplicative.ofAdd s₁, 1) =
            (Multiplicative.ofAdd (s + s₁), 1) := Prod.ext (ofAdd_add s s₁).symm (mul_one 1)
        rw [← mul_apply_eq_comp, ← map_mul, congrArg (fun p => M.parRep p y) hp, ← mul_assoc,
          (ψS.map_add_eq_mul s₁ (-(s + s₁))).symm.trans
            (congrArg ψS (by abel : s₁ + -(s + s₁) = -s))],
        ← Finset.mul_sum, show (∑ i : S, ψS (-(i + s₁)) *
          Braw (M.parRep (Multiplicative.ofAdd (i + s₁), 1) y) w) =
          ∑ x : S, ψS (-x) * Braw (M.parRep (Multiplicative.ofAdd x, 1) y) w from
        Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun _ => rfl]
      ring
    have hBavg_R (r₀ : R₀) (y : EPar) (w : EW) :
        Bavg (M.parRep (1, r₀) y) (ρW r₀ w) = ν₀ r₀ * Bavg y w := by
      rcases hdiff_range y with ⟨f, hf⟩
      have hcomm : M.parRep (1, r₀) (M.parRep (Multiplicative.ofAdd s₀, 1) y) =
          M.parRep (Multiplicative.ofAdd s₀, 1) (M.parRep (1, r₀) y) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        exact congrArg (fun p => M.parRep p y) (Prod.ext (by simp) (by simp))
      have hvan : Bavg (M.parRep (1, r₀) (M.parRep (Multiplicative.ofAdd s₀, 1) y - y)) (ρW r₀ w) -
          ν₀ r₀ * Bavg (M.parRep (Multiplicative.ofAdd s₀, 1) y - y) w = 0 := by
        rw [← hf, hEquiv.1 (1, r₀) f, hBavg_open, hBavg_open]
        simpa [shellInflatedRep, shellExtendedChar, ψS.map_zero_eq_one, sub_eq_zero] using
          Bopen.2 (1, r₀) f w
      rw [map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hcomm,
        hBavg_S s₀ (M.parRep (1, r₀) y) (ρW r₀ w), hBavg_S s₀ y w] at hvan
      have hfac : (ψS s₀ - 1) * (Bavg (M.parRep (1, r₀) y) (ρW r₀ w) - ν₀ r₀ * Bavg y w) = 0 := by
        linear_combination hvan
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hsub_ne)
    refine ⟨⟨Bavg, fun g y w => ?_⟩, ?_⟩
    · have hact : M.parRep g y = M.parRep (g.1, 1) (M.parRep (1, g.2) y) := by
        rw [← mul_apply_eq_comp, ← map_mul,
          ← (Prod.ext (mul_one g.1).symm (one_mul g.2).symm : g = (g.1, 1) * (1, g.2))]
      change Bavg (M.parRep g y) (ρW g.2 w) = (ψS (Multiplicative.toAdd g.1) * ν₀ g.2) * Bavg y w
      rw [hact]
      have h1 := hBavg_S (Multiplicative.toAdd g.1) (M.parRep (1, g.2) y) (ρW g.2 w)
      have h2 := hBavg_R g.2 y w
      change Bavg (M.parRep (Multiplicative.ofAdd (Multiplicative.toAdd g.1), 1)
          (M.parRep (1, g.2) y)) (ρW g.2 w) = (ψS (Multiplicative.toAdd g.1) * ν₀ g.2) * Bavg y w
      rw [h1, h2, mul_assoc]
    · rw [← (openOrbitBesselEquiv S M.coreRep ρW ψS ν₀).apply_symm_apply B₀]
      change openOrbitBesselEquiv S M.coreRep ρW ψS ν₀ _ =
        openOrbitBesselEquiv S M.coreRep ρW ψS ν₀ Bopen
      exact congrArg _ (Subtype.ext (LinearMap.ext fun f => hBavg_open f))
/-- One-step Gan-Gross-Prasad unipotent Bessel linear equivalence across `MackeyFiltrationStep`. -/
noncomputable def oneStepBesselHomEquiv [CharZero L] [Fintype S] [DecidableEq S]
    (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed) (ρW : Representation L R₀ EW)
    (ψS : AddChar S L) (ν₀ : R₀ →* L) (hExact : IsIntertwiningExact M)
    (hEquiv : IsMackeyEquivariant M) (hψ : IsNontrivialAddChar ψS) :
    besselHomSubmodule M.parRep (shellInflatedRep S ρW) (shellExtendedChar ψS ν₀) ≃ₗ[L]
      besselHomSubmodule M.coreRep ρW ν₀ :=
  LinearEquiv.ofBijective (mackeyOpenPullback M ρW ψS ν₀ hEquiv)
    (bijective_mackeyOpenPullback M ρW ψS ν₀ hExact hEquiv hψ)
/-- One-step Bessel multiplicity equality and open-orbit pullback compatibility. -/
theorem oneStep_besselMultiplicity_eq [CharZero L] [Fintype S] [DecidableEq S]
    [FiniteDimensional L E₀] [FiniteDimensional L EPar] [FiniteDimensional L EW]
    (M : MackeyFiltrationStep L S R₀ E₀ EPar EClosed) (ρW : Representation L R₀ EW)
    (ψS : AddChar S L) (ν₀ : R₀ →* L) (hExact : IsIntertwiningExact M)
    (hEquiv : IsMackeyEquivariant M) (hψ : IsNontrivialAddChar ψS) :
    besselMultiplicity M.parRep (shellInflatedRep S ρW) (shellExtendedChar ψS ν₀) =
      besselMultiplicity M.coreRep ρW ν₀ ∧
      LinearEquiv.toLinearMap (oneStepBesselHomEquiv M ρW ψS ν₀ hExact hEquiv hψ) =
        mackeyOpenPullback M ρW ψS ν₀ hEquiv ∧
      (openOrbitBesselEquiv S M.coreRep ρW ψS ν₀ 0).1 = 0 :=
  ⟨LinearEquiv.finrank_eq (oneStepBesselHomEquiv M ρW ψS ν₀ hExact hEquiv hψ), rfl, rfl⟩
private def degenerateMackeySplitEquiv (T : Type*) [AddCommGroup T] (ρ₀ : Representation L R₀ E₀)
    (ρClosed : Representation L R₀ EClosed) (ρW : Representation L R₀ EW) (ν₀ : R₀ →* L) :
    besselHomSubmodule (canonicalMackeyStep T ρ₀ ρClosed).parRep (shellInflatedRep T ρW)
        (shellExtendedChar (1 : AddChar T L) ν₀) ≃ₗ[L]
      (besselHomSubmodule (openShellIndRep T ρ₀) (shellInflatedRep T ρW)
        (shellExtendedChar (1 : AddChar T L) ν₀) × besselHomSubmodule ρClosed ρW ν₀) where
  toFun B := (⟨B.1.comp (.inl L (T → E₀) EClosed), fun g f w => by
      simpa [canonicalMackeyStep, shellInflatedRep] using B.2 g (f, 0) w⟩,
    ⟨B.1.comp (.inr L (T → E₀) EClosed), fun r₀ z w => by
      simpa [canonicalMackeyStep, shellInflatedRep, shellExtendedChar] using B.2 (1, r₀) (0, z) w⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun P := ⟨P.1.1.comp (.fst L (T → E₀) EClosed) + P.2.1.comp (.snd L (T → E₀) EClosed),
    fun g p w => by
      have h1 := P.1.2 g p.1 w
      have h2 := P.2.2 g.2 p.2 w
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, canonicalMackeyStep, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.prodMap_apply, h1]
      simp only [shellInflatedRep, shellExtendedChar, MonoidHom.coe_mk, OneHom.coe_mk,
        one_apply, one_mul] at h2 ⊢
      rw [h2, mul_add]⟩
  left_inv B := Subtype.ext <| LinearMap.ext fun ⟨f, z⟩ => LinearMap.ext fun w => by
    change B.1 (f, 0) w + B.1 (0, z) w = B.1 (f, z) w
    rw [← LinearMap.add_apply, ← map_add, show (f, (0 : EClosed)) + (0, z) = (f, z) by simp]
  right_inv P := Prod.ext (Subtype.ext <| LinearMap.ext fun _ => LinearMap.ext fun _ => by simp)
    (Subtype.ext <| LinearMap.ext fun _ => LinearMap.ext fun _ => by simp)
end MackeyStep
/-! ### Inductive hyperbolic tower reduction and root-number stability -/
/-- Iterated `k`-step additive Bessel shell character `s ↦ ∏ᵢ ψ_S(s i)` on `Fin k → S`. -/
def towerShellAddChar {S L : Type*} [AddCommGroup S] [CommMonoid L] (k : ℕ)
    (ψS : AddChar S L) : AddChar (Fin k → S) L where
  toFun s := ∏ i : Fin k, ψS (s i)
  map_zero_eq_one' := by simp [ψS.map_zero_eq_one]
  map_add_eq_mul' _ _ := by simp [ψS.map_add_eq_mul, Finset.prod_mul_distrib]
/-- Nontriviality of `towerShellAddChar k ψS` for every `k ≥ 1` when `IsNontrivialAddChar ψS`. -/
theorem isNontrivial_towerShellAddChar {S L : Type*} [AddCommGroup S] [CommMonoid L]
    {k : ℕ} (hk : 1 ≤ k) {ψS : AddChar S L} (hψ : IsNontrivialAddChar ψS) :
    IsNontrivialAddChar (towerShellAddChar k ψS) := by
  rcases hψ with ⟨x₀, hx₀⟩
  refine ⟨Pi.single ⟨0, hk⟩ x₀, ?_⟩
  unfold towerShellAddChar
  simp only [AddChar.coe_mk]
  rw [Finset.prod_eq_single_of_mem (⟨0, hk⟩ : Fin k) (Finset.mem_univ _)
    (fun i _ hi => by simp [Pi.single_eq_of_ne hi, ψS.map_zero_eq_one])]
  simpa using hx₀
section TowerStep
variable {L S R₀ E₀ EPar EClosed EW : Type*} [Field L] [AddCommGroup S] [Group R₀]
  [AddCommGroup E₀] [Module L E₀] [AddCommGroup EPar] [Module L EPar]
  [AddCommGroup EClosed] [Module L EClosed] [AddCommGroup EW] [Module L EW]
/-- Corank-`(2k + 1)` to corank-`1` Gan-Gross-Prasad unipotent Bessel linear equivalence. -/
noncomputable def ggpUnipotentBesselEquiv [CharZero L] [Fintype S] [DecidableEq S]
    {k : ℕ} (hk : 1 ≤ k) (M : MackeyFiltrationStep L (Fin k → S) R₀ E₀ EPar EClosed)
    (ρW : Representation L R₀ EW) (ψS : AddChar S L) (ν₀ : R₀ →* L)
    (hExact : IsIntertwiningExact M) (hEquiv : IsMackeyEquivariant M)
    (hψ : IsNontrivialAddChar ψS) : besselHomSubmodule M.parRep (shellInflatedRep (Fin k → S) ρW)
        (shellExtendedChar (towerShellAddChar k ψS) ν₀) ≃ₗ[L] besselHomSubmodule M.coreRep ρW ν₀ :=
  oneStepBesselHomEquiv M ρW (towerShellAddChar k ψS) ν₀ hExact hEquiv
    (isNontrivial_towerShellAddChar hk hψ)
/-- Corank-`(2k + 1)` Bessel multiplicity reduction and multiplicity-one transfer. -/
theorem ggpUnipotentBessel_multiplicity_eq [CharZero L] [Fintype S] [DecidableEq S]
    [FiniteDimensional L E₀] [FiniteDimensional L EPar] [FiniteDimensional L EW]
    {k : ℕ} (hk : 1 ≤ k) (M : MackeyFiltrationStep L (Fin k → S) R₀ E₀ EPar EClosed)
    (ρW : Representation L R₀ EW) (ψS : AddChar S L) (ν₀ : R₀ →* L)
    (hExact : IsIntertwiningExact M) (hEquiv : IsMackeyEquivariant M)
    (hψ : IsNontrivialAddChar ψS) : besselMultiplicity M.parRep (shellInflatedRep (Fin k → S) ρW)
        (shellExtendedChar (towerShellAddChar k ψS) ν₀) = besselMultiplicity M.coreRep ρW ν₀ ∧
    LinearEquiv.toLinearMap (ggpUnipotentBesselEquiv hk M ρW ψS ν₀ hExact hEquiv hψ) =
      mackeyOpenPullback M ρW (towerShellAddChar k ψS) ν₀ hEquiv ∧
    (besselMultiplicity M.coreRep ρW ν₀ ≤ 1 →
      besselMultiplicity M.parRep (shellInflatedRep (Fin k → S) ρW)
        (shellExtendedChar (towerShellAddChar k ψS) ν₀) ≤ 1) := by
  have heq : besselMultiplicity M.parRep (shellInflatedRep (Fin k → S) ρW)
      (shellExtendedChar (towerShellAddChar k ψS) ν₀) = besselMultiplicity M.coreRep ρW ν₀ :=
    LinearEquiv.finrank_eq (ggpUnipotentBesselEquiv hk M ρW ψS ν₀ hExact hEquiv hψ)
  exact ⟨heq, rfl, fun hle => heq.symm ▸ hle⟩
end TowerStep
/-- Root-number tower across `k` hyperbolic planes storing `ε₀` and Levi pairs `(ε_i, ε_i^∨)`. -/
structure HyperbolicEpsilonTower (L : Type*) (k : ℕ) where
  /-- Core corank-`1` local root number `ε₀`. -/
  coreEpsilon : L
  /-- Positive isotropic Levi epsilon factors `ε_i`. -/
  leviEpsilon : Fin k → L
  /-- Dual isotropic Levi epsilon factors `ε_i^∨`. -/
  dualEpsilon : Fin k → L
/-- Extensionality for `HyperbolicEpsilonTower`. -/
@[scoped ext] theorem hyperbolicEpsilonTower_ext {L : Type*} {k : ℕ}
    {T₁ T₂ : HyperbolicEpsilonTower L k} (hc : T₁.coreEpsilon = T₂.coreEpsilon)
    (hl : T₁.leviEpsilon = T₂.leviEpsilon) (hd : T₁.dualEpsilon = T₂.dualEpsilon) : T₁ = T₂ :=
  match T₁, T₂, hc, hl, hd with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Default zero `HyperbolicEpsilonTower`. -/
scoped instance instInhabitedHyperbolicEpsilonTower {L : Type*} [Zero L] {k : ℕ} :
    Inhabited (HyperbolicEpsilonTower L k) := ⟨⟨0, 0, 0⟩⟩
/-- Dual functional-equation balance `ε_i * ε_i^∨ = -1` and involutive core sign `ε₀^2 = 1`. -/
def IsHyperbolicRootBalanced {L : Type*} [CommRing L] {k : ℕ}
    (T : HyperbolicEpsilonTower L k) : Prop :=
  T.coreEpsilon ^ 2 = 1 ∧ ∀ i : Fin k, T.leviEpsilon i * T.dualEpsilon i = -1
/-- Total discriminant-normalized Gan-Gross-Prasad root sign `(-1)^k * (∏ᵢ ε_i ε_i^∨) * ε₀`. -/
def ambientRootSign {L : Type*} [CommRing L] {k : ℕ} (T : HyperbolicEpsilonTower L k) : L :=
  (-1 : L) ^ k * (∏ i : Fin k, (T.leviEpsilon i * T.dualEpsilon i)) * T.coreEpsilon
/-- Hyperbolic plane invariance of the discriminant-normalized local root sign. -/
theorem ambientRootSign_eq_core {L : Type*} [CommRing L] {k : ℕ}
    {T : HyperbolicEpsilonTower L k} (hT : IsHyperbolicRootBalanced T) :
    ambientRootSign T = T.coreEpsilon ∧ ambientRootSign T ^ 2 = 1 := by
  have hsign : (-1 : L) ^ k * (-1 : L) ^ k = 1 := by
    rw [← mul_pow]
    simp
  have heq : ambientRootSign T = T.coreEpsilon := by
    unfold ambientRootSign
    rw [show (∏ i : Fin k, (T.leviEpsilon i * T.dualEpsilon i)) = (-1 : L) ^ k by simp [hT.2],
      hsign, one_mul]
  exact ⟨heq, heq.symm ▸ hT.1⟩
/-! ### Closed ground realizations in coranks three and five -/
private theorem finTwoMat_ext {K : Type*} {A B : Matrix (Fin 2) (Fin 2) K}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext fun i j =>
  Fin.cases (Fin.cases h00 (fun m => Fin.cases h01 (fun z => nomatch z) m) j)
    (fun k => Fin.cases (Fin.cases h10 (fun m => Fin.cases h11 (fun z => nomatch z) m) j)
      (fun z => nomatch z) k) i
/-- Non-diagonal `2 × 2` rational Gram matrix `[[2, 1], [1, 2]]` of determinant `3`. -/
def ratSubspaceGram : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then 2 else 1
/-- Non-scalar involutive coordinate-swap reflection `[[0, 1], [1, 0]] ∈ U(W)` over `ℚ`. -/
def ratSwapIsometry : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then 0 else 1
/-- Closed corank-`3` (`d = 2`, `k = 1`, ambient rank `5`) rational `BesselFlag` with `c₀ = 7`. -/
def ratCorankThreeFlag : BesselFlag ℚ 2 1 := ⟨ratSubspaceGram, 7⟩
/-- Closed ground verification of `det H_W = 3`, `det H_V = -21`, and `IsBesselFlag` over `ℚ`. -/
theorem isBesselFlag_ratCorankThree :
    Matrix.det ratSubspaceGram = 3 ∧ (ambientGramMatrix ratCorankThreeFlag).det = -21 ∧
      IsHermitianIsometry ratCorankThreeFlag.gramW ratSwapIsometry ∧
      IsBesselFlag ratCorankThreeFlag := by
  have hdetW : Matrix.det ratSubspaceGram = 3 := by
    rw [Matrix.det_fin_two]
    norm_num [ratSubspaceGram]
  have hIso : IsHermitianIsometry ratCorankThreeFlag.gramW ratSwapIsometry := by
    unfold IsHermitianIsometry ratCorankThreeFlag
    exact finTwoMat_ext
      (by simp [ratSubspaceGram, ratSwapIsometry, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [ratSubspaceGram, ratSwapIsometry, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [ratSubspaceGram, ratSwapIsometry, Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [ratSubspaceGram, ratSwapIsometry, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨hdetW, ?_, hIso, ⟨finTwoMat_ext rfl rfl rfl rfl, rfl,
    by norm_num [ratCorankThreeFlag], by simp [ratCorankThreeFlag, hdetW]⟩⟩
  rw [det_ambientGramMatrix]
  simp [ratCorankThreeFlag, hdetW]
  norm_num
/-- Non-scalar complex `2 × 2` Hermitian matrix `[[3, 1 + i], [1 - i, 2]]` of determinant `4`. -/
noncomputable def complexSubspaceGram : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then 3 else 1 + Complex.I) else (if j = 0 then 1 - Complex.I else 2)
/-- Closed corank-`5` (`d = 2`, `k = 2`, ambient rank `7`) complex `BesselFlag` with `c₀ = 5`. -/
noncomputable def complexCorankFiveFlag : BesselFlag ℂ 2 2 := ⟨complexSubspaceGram, 5⟩
/-- Non-zero complex Heisenberg shell in corank `5` with skew-Hermitian `2 × 2` center. -/
noncomputable def complexCorankFiveShell : HeisenbergShell ℂ 2 2 where
  coreShift := Matrix.single 0 1 2
  centerSkew := Matrix.of fun a b =>
    if a = 0 then (if b = 0 then Complex.I else 1) else (if b = 0 then -1 else -Complex.I)
/-- Ground verification of `det H_W = 4`, `det H_V = 20`, and `IsInBesselShell 2` over `ℂ`. -/
theorem isBesselFlag_complexCorankFive :
    Matrix.det complexSubspaceGram = 4 ∧ (ambientGramMatrix complexCorankFiveFlag).det = 20 ∧
      IsSkewHermitian complexCorankFiveShell.centerSkew ∧ IsInBesselShell 2 complexCorankFiveFlag
        (heisenbergMatrix complexCorankFiveFlag complexCorankFiveShell) := by
  have hHermW : complexSubspaceGram.IsHermitian := finTwoMat_ext (by simp [complexSubspaceGram])
    (by simp [complexSubspaceGram]) (by
      simp [complexSubspaceGram]
      ring) (by simp [complexSubspaceGram])
  have hdetW : Matrix.det complexSubspaceGram = 4 := by
    rw [Matrix.det_fin_two]
    change (3 : ℂ) * 2 - (1 + Complex.I) * (1 - Complex.I) = 4
    rw [show (3 : ℂ) * 2 - (1 + Complex.I) * (1 - Complex.I) = 5 + Complex.I ^ 2 by ring,
      Complex.I_sq]
    norm_num
  have hSkew : IsSkewHermitian complexCorankFiveShell.centerSkew := finTwoMat_ext
    (by simp [complexCorankFiveShell]) (by simp [complexCorankFiveShell])
    (by simp [complexCorankFiveShell]) (by simp [complexCorankFiveShell])
  have hdetV : (ambientGramMatrix complexCorankFiveFlag).det = 20 := by
    rw [det_ambientGramMatrix]
    simp [complexCorankFiveFlag, hdetW]
    norm_num
  refine ⟨hdetW, hdetV, hSkew, ⟨⟨?_, isHermitianIsometry_heisenbergMatrix hHermW
      (by simp [complexCorankFiveFlag]) hSkew⟩,
    fun _ b hb _ => absurd hb (not_le_of_gt b.isLt),
    fun _ a ha => absurd ha (not_le_of_gt a.isLt)⟩⟩
  exact ⟨fun x => Sum.rec (fun u => Sum.rec Matrix.one_apply_eq Matrix.one_apply_eq u)
      Matrix.one_apply_eq x,
    fun x y hxy hnot => match x, y, hxy, hnot with
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _), h, _ =>
        Matrix.one_apply_ne fun e => h (congrArg (Sum.inl ∘ Sum.inl) e)
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _), _, hn => False.elim (hn trivial)
    | Sum.inl (Sum.inl _), Sum.inr _, _, hn => False.elim (hn trivial)
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _), _, _ => rfl
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inr _), h, _ =>
        Matrix.one_apply_ne fun e => h (congrArg (Sum.inl ∘ Sum.inr) e)
    | Sum.inl (Sum.inr _), Sum.inr _, _, hn => False.elim (hn trivial)
    | Sum.inr _, Sum.inl (Sum.inl _), _, _ => rfl
    | Sum.inr _, Sum.inl (Sum.inr _), _, _ => rfl
    | Sum.inr _, Sum.inr _, h, _ => Matrix.one_apply_ne fun e => h (congrArg Sum.inr e)⟩
/-- Closed complex epsilon tower of rank `2` with `ε₀ = -1`, `ε_0 = i`, `ε_0^∨ = i`, `ε_1 = 2`. -/
noncomputable def complexEpsilonTower : HyperbolicEpsilonTower ℂ 2 where
  coreEpsilon := -1
  leviEpsilon := fun i => if i = 0 then Complex.I else 2
  dualEpsilon := fun i => if i = 0 then Complex.I else -(2 : ℂ)⁻¹
/-- Ground verification of `ambientRootSign = -1` and `IsHyperbolicRootBalanced`. -/
theorem isHyperbolicRootBalanced_complexTower :
    ambientRootSign complexEpsilonTower = -1 ∧ IsHyperbolicRootBalanced complexEpsilonTower := by
  have hbal : IsHyperbolicRootBalanced complexEpsilonTower :=
    ⟨by norm_num [complexEpsilonTower], fun i => Fin.cases (by simp [complexEpsilonTower])
      (fun j => Fin.cases (by norm_num [complexEpsilonTower]) (fun z => nomatch z) j) i⟩
  exact ⟨(ambientRootSign_eq_core hbal).1, hbal⟩
/-- Nontrivial order-two additive sign character `0 ↦ 1`, `1 ↦ -1` on `ZMod 2`. -/
def zmodTwoSignChar : AddChar (ZMod 2) ℚ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl
    · simp
    · rcases h2 b with rfl | rfl
      · simp
      · have h11 : ((1 : ZMod 2) + 1 = 0) ↔ True := by decide
        have h10 : ((1 : ZMod 2) = 0) ↔ False := by decide
        simp [h11, h10]
/-- Diagonal `ℚ`-linear reflection scaling `(v₀, v₁)` by `zmodTwoSignChar`. -/
def diagSignOperator (s₀ s₁ : ZMod 2) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v i := if i = 0 then zmodTwoSignChar s₀ * v 0 else zmodTwoSignChar s₁ * v 1
  map_add' _ _ := funext fun i => Fin.cases (by simp [mul_add])
    (fun m => Fin.cases (by simp [mul_add]) (fun z => nomatch z) m) i
  map_smul' _ _ := funext fun i => Fin.cases (by simp [mul_left_comm])
    (fun m => Fin.cases (by simp [mul_left_comm]) (fun z => nomatch z) m) i
/-- Multiplicativity and identity evaluation for `diagSignOperator` on `ZMod 2`. -/
theorem diagSignOperator_mul (a₀ a₁ b₀ b₁ : ZMod 2) :
    diagSignOperator (a₀ + b₀) (a₁ + b₁) = diagSignOperator a₀ a₁ * diagSignOperator b₀ b₁ ∧
      diagSignOperator 0 0 = 1 :=
  ⟨LinearMap.ext fun _ => funext fun i =>
      Fin.cases (by simp [diagSignOperator, zmodTwoSignChar.map_add_eq_mul, mul_assoc])
        (fun m => Fin.cases (by simp [diagSignOperator, zmodTwoSignChar.map_add_eq_mul, mul_assoc])
          (fun z => nomatch z) m) i,
    LinearMap.ext fun _ => funext fun i =>
      Fin.cases (by simp [diagSignOperator, zmodTwoSignChar])
        (fun m => Fin.cases (by simp [diagSignOperator, zmodTwoSignChar])
          (fun z => nomatch z) m) i⟩
/-- Non-scalar Klein-four representation on `Fin 2 → ℚ` where `(1, 0)` reflects coordinate `1`. -/
def kleinCoreRep : Representation ℚ (Multiplicative (ZMod 2 × ZMod 2)) (Fin 2 → ℚ) where
  toFun g := diagSignOperator 0 (Multiplicative.toAdd g).1
  map_one' := (diagSignOperator_mul 0 0 0 0).2
  map_mul' g₁ g₂ := by
    simpa [toAdd_mul] using (diagSignOperator_mul 0 (Multiplicative.toAdd g₁).1 0
      (Multiplicative.toAdd g₂).1).1
/-- Non-scalar Klein-four representation on `Fin 2 → ℚ` where `(0, 1)` reflects coordinate `1`. -/
def kleinSubspaceRep : Representation ℚ (Multiplicative (ZMod 2 × ZMod 2)) (Fin 2 → ℚ) where
  toFun g := diagSignOperator 0 (Multiplicative.toAdd g).2
  map_one' := (diagSignOperator_mul 0 0 0 0).2
  map_mul' g₁ g₂ := by
    simpa [toAdd_mul] using (diagSignOperator_mul 0 (Multiplicative.toAdd g₁).2 0
      (Multiplicative.toAdd g₂).2).1
/-- Concrete `6`-dimensional parabolic Mackey filtration over `ZMod 2 × Klein₄`. -/
def kleinMackeyStep : MackeyFiltrationStep ℚ (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2))
      (Fin 2 → ℚ) ((ZMod 2 → (Fin 2 → ℚ)) × (Fin 2 → ℚ)) (Fin 2 → ℚ) :=
  canonicalMackeyStep (ZMod 2) kleinCoreRep kleinCoreRep
/-- Explicit linear equivalence `Hom_{Klein₄}(kleinCoreRep ⊗ kleinSubspaceRep, 1) ≃ₗ[ℚ] ℚ`. -/
def kleinCoreBesselEquiv : besselHomSubmodule kleinCoreRep kleinSubspaceRep 1 ≃ₗ[ℚ] ℚ where
  toFun B := B.1 (Pi.single 0 1) (Pi.single 0 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨(LinearMap.proj (0 : Fin 2)).smulRight (c • LinearMap.proj (0 : Fin 2)),
    fun _ _ _ => by simp [kleinCoreRep, kleinSubspaceRep, diagSignOperator, mul_left_comm]⟩
  left_inv B := by
    apply Subtype.ext
    ext i j
    have hz1 : zmodTwoSignChar 1 = -1 := rfl
    have vec2 {u v : Fin 2 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
      funext fun k => Fin.cases h0 (fun m => Fin.cases h1 (fun z => nomatch z) m) k
    fin_cases i
    · fin_cases j
      · simp [mul_comm]
      · have hb := B.2 (Multiplicative.ofAdd (0, 1)) (Pi.single 0 1) (Pi.single 1 1)
        rw [vec2 (u := kleinCoreRep (Multiplicative.ofAdd (0, 1)) (Pi.single 0 1))
            (v := Pi.single 0 1) (by simp [kleinCoreRep, diagSignOperator])
            (by simp [kleinCoreRep, diagSignOperator]),
          vec2 (u := kleinSubspaceRep (Multiplicative.ofAdd (0, 1)) (Pi.single 1 1))
            (v := -Pi.single 1 1) (by simp [kleinSubspaceRep, diagSignOperator])
            (by simp [kleinSubspaceRep, diagSignOperator, hz1]),
          map_neg, MonoidHom.one_apply, one_mul] at hb
        simp [show B.1 (Pi.single 0 1) (Pi.single 1 1) = 0 by linarith]
    · have hb := B.2 (Multiplicative.ofAdd (1, 0)) (Pi.single 1 1) (Pi.single j 1)
      rw [vec2 (u := kleinCoreRep (Multiplicative.ofAdd (1, 0)) (Pi.single 1 1))
          (v := -Pi.single 1 1) (by simp [kleinCoreRep, diagSignOperator])
          (by simp [kleinCoreRep, diagSignOperator, hz1]),
        vec2 (u := kleinSubspaceRep (Multiplicative.ofAdd (1, 0)) (Pi.single j 1))
          (v := Pi.single j 1) (by simp [kleinSubspaceRep, diagSignOperator])
          (by simp [kleinSubspaceRep, diagSignOperator]),
        map_neg, LinearMap.neg_apply, MonoidHom.one_apply, one_mul] at hb
      simp [show B.1 (Pi.single 1 1) (Pi.single j 1) = 0 by linarith]
  right_inv _ := by simp
private theorem kleinCore_besselMultiplicity_eq_one :
    besselMultiplicity kleinCoreRep kleinSubspaceRep 1 = 1 := by
  unfold besselMultiplicity
  rw [LinearEquiv.finrank_eq kleinCoreBesselEquiv, Module.finrank_self]
/-- Ground verification that `kleinCoreRep` and `kleinMackeyStep` have Bessel multiplicity `1`. -/
theorem besselMultiplicity_kleinMackeyStep :
    besselMultiplicity kleinCoreRep kleinSubspaceRep 1 = 1 ∧ kleinCoreBesselEquiv 0 = 0 ∧
      besselMultiplicity (MackeyFiltrationStep.parRep kleinMackeyStep)
        (shellInflatedRep (ZMod 2) kleinSubspaceRep) (shellExtendedChar zmodTwoSignChar 1) = 1 ∧
      IsNontrivialAddChar zmodTwoSignChar := by
  have hψ : IsNontrivialAddChar zmodTwoSignChar := ⟨1, by decide⟩
  have hex := isExact_canonicalMackeyStep (ZMod 2) kleinCoreRep kleinCoreRep
  exact ⟨kleinCore_besselMultiplicity_eq_one, rfl, (oneStep_besselMultiplicity_eq kleinMackeyStep
    kleinSubspaceRep zmodTwoSignChar 1 hex.1 hex.2 hψ).1.trans kleinCore_besselMultiplicity_eq_one,
    hψ⟩
/-! ### Sharpness counterexamples for degenerate data and character mismatch -/
/-- Degenerate trivial additive character `x ↦ 1` on `ZMod 2` violating `IsNontrivialAddChar`. -/
def degenerateTrivialShellChar : AddChar (ZMod 2) ℚ := 1
/-- Sharpness counterexample (i): trivial shell character raises Bessel multiplicity to `2 > 1`. -/
theorem besselMultiplicity_degenerateChar :
    besselMultiplicity (MackeyFiltrationStep.parRep kleinMackeyStep)
        (shellInflatedRep (ZMod 2) kleinSubspaceRep)
        (shellExtendedChar degenerateTrivialShellChar 1) = 2 ∧
      1 < besselMultiplicity (MackeyFiltrationStep.parRep kleinMackeyStep)
        (shellInflatedRep (ZMod 2) kleinSubspaceRep)
        (shellExtendedChar degenerateTrivialShellChar 1) := by
  have h2 : besselMultiplicity (MackeyFiltrationStep.parRep kleinMackeyStep)
      (shellInflatedRep (ZMod 2) kleinSubspaceRep)
      (shellExtendedChar degenerateTrivialShellChar 1) = 2 := by
    let eqv : besselHomSubmodule (MackeyFiltrationStep.parRep kleinMackeyStep)
        (shellInflatedRep (ZMod 2) kleinSubspaceRep)
        (shellExtendedChar degenerateTrivialShellChar 1) ≃ₗ[ℚ] (ℚ × ℚ) :=
      (degenerateMackeySplitEquiv (ZMod 2) kleinCoreRep kleinCoreRep kleinSubspaceRep 1).trans
        (((openOrbitBesselEquiv (ZMod 2) kleinCoreRep kleinSubspaceRep 1 1).trans
          kleinCoreBesselEquiv).prodCongr kleinCoreBesselEquiv)
    unfold besselMultiplicity
    rw [LinearEquiv.finrank_eq eqv, Module.finrank_prod, Module.finrank_self]
  exact ⟨h2, by omega⟩
/-- Degenerate `BesselFlag` in corank `5` (`d = 2`, `k = 2`) with isotropic line scalar `c₀ = 0`. -/
def degenerateZeroLineFlag : BesselFlag ℚ 2 2 := ⟨ratSubspaceGram, 0⟩
/-- Sharpness counterexample (ii): `c₀ = 0` forces `det H_V = 0` and zeroes the root pairing. -/
theorem det_anisoRoot_degenerateZeroFlag (t : ℚ) :
    (ambientGramMatrix degenerateZeroLineFlag).det = 0 ∧ besselLinearForm degenerateZeroLineFlag
        (heisenbergMatrix degenerateZeroLineFlag ⟨Matrix.single 0 (1 : Fin 2) t, 0⟩) = 0 :=
  ⟨by rw [det_ambientGramMatrix, show degenerateZeroLineFlag.anisoNorm = 0 from rfl, zero_mul,
    mul_zero], by
    rw [(besselLinearForm_anisoRoot degenerateZeroLineFlag (rfl : ((1 : Fin 2) : ℕ) + 1 = 2) t).1]
    simp [degenerateZeroLineFlag]⟩
/-- Mismatched character `(a, b) ↦ (-1)^b` on `Multiplicative (ZMod 2 × ZMod 2)`. -/
def mismatchedCentralChar : Multiplicative (ZMod 2 × ZMod 2) →* ℚ where
  toFun g := zmodTwoSignChar (Multiplicative.toAdd g).2
  map_one' := rfl
  map_mul' _ _ := by simp [toAdd_mul, zmodTwoSignChar.map_add_eq_mul]
/-- Sharpness counterexample (iii): central character mismatch annihilates Bessel multiplicity. -/
theorem besselMultiplicity_mismatchedChar :
    mismatchedCentralChar (Multiplicative.ofAdd (0, 1)) = -1 ∧
      besselMultiplicity kleinCoreRep kleinCoreRep mismatchedCentralChar = 0 ∧
      besselMultiplicity (MackeyFiltrationStep.parRep kleinMackeyStep)
        (shellInflatedRep (ZMod 2) kleinCoreRep)
        (shellExtendedChar zmodTwoSignChar mismatchedCentralChar) = 0 := by
  have hm : HasNonOpenOrbitMismatch kleinCoreRep kleinCoreRep mismatchedCentralChar :=
    ⟨Multiplicative.ofAdd (0, 1), 1,
      fun _ => by simp [kleinCoreRep, (diagSignOperator_mul 0 0 0 0).2],
      fun _ => by simp [kleinCoreRep, (diagSignOperator_mul 0 0 0 0).2], by decide⟩
  have hcore := (besselMultiplicity_eq_zero_of_mismatch hm).2
  have hex := isExact_canonicalMackeyStep (ZMod 2) kleinCoreRep kleinCoreRep
  exact ⟨rfl, hcore, (oneStep_besselMultiplicity_eq kleinMackeyStep kleinCoreRep zmodTwoSignChar
    mismatchedCentralChar hex.1 hex.2 ⟨1, by decide⟩).1.trans hcore⟩
end RepresentationTheory.PAdicGroups.UnipotentBesselMod
