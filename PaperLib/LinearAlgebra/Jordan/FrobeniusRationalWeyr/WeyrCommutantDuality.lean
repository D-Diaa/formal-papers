module

public import PaperLib.LinearAlgebra.Jordan.FrobeniusRationalWeyr.FrobeniusRationalForm
public import PaperLib.LinearAlgebra.JordanNormalForm.Canonical
public import PaperLib.LinearAlgebra.Matrix.KroneckerPencil
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

import PaperLib.FieldTheory.Minpoly.Charpoly
import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Block
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.Similarity.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.End.JordanChain.Partition

/-!
# Field-Extension Invariance, Cyclic Commutants, and Weyr–Ferrers Duality

Extends `FrobeniusRationalForm` with field-extension invariance of similarity, Frobenius's
commutant dimension formula and cyclic-commutant theorem, and Ferrers conjugation duality between
Jordan-Segre and Weyr characteristics (under standard Lean axioms):

1. **Field-extension invariance**: `matrixInvariantFactors_map` and `isSimilar_map_algebraMap_iff`.
2. **Cyclic-commutant theorem & dimension**: `finrank_centralizer_eq_sum_natDegree_gcd`,
   `finrank_centralizer_eq_sum_mul_natDegree`, and `matrix_centralizer_eq_adjoin_iff`.
3. **Weyr–Ferrers conjugation duality**: `weyrCharacteristic`, `jordanSegrePartition`,
   `weyrPartition`, `weyrCharacteristic_eq_weyrChar`, and
   `weyrCharacteristic_conjugatePartition_jordan`, plus rational separation witnesses.
-/

public section

open Polynomial
open scoped Matrix

namespace LinearAlgebra.CohnWeyrRegularization

/-! ### 1. Field-Extension Invariance of Matrix Similarity -/

section FieldExtensionInvariance

/-- Invariant-factor chains are preserved under any field homomorphism `φ : K →+* L`. -/
theorem isInvariantFactorChain_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {d : List K[X]} (hd : IsInvariantFactorChain d) :
    IsInvariantFactorChain (d.map (Polynomial.map φ)) := by
  rw [isInvariantFactorChain_iff] at hd ⊢
  refine ⟨fun q hq ↦ ?_, List.isChain_map_of_isChain (Polynomial.map φ)
    (fun _ _ h ↦ Polynomial.map_dvd φ h) hd.2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨(hd.1 p hp).1.map φ, (Polynomial.natDegree_map_eq_of_injective φ.injective p).symm ▸
    (hd.1 p hp).2⟩

private lemma map_sigmaBlockDiag {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (Matrix.sigmaBlockDiag r hsum B).map φ =
      Matrix.sigmaBlockDiag r hsum fun i ↦ (B i).map φ := by
  ext a b
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective b
  rw [Matrix.map_apply]
  change φ (Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩))) =
    Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i).map φ)
      (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩))
  by_cases hi : i₁ = i₂
  · subst hi; rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same]; rfl
  · rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ hi, Matrix.sigmaBlockDiag_apply_ne _ _ _ hi, map_zero]

/-- Pushing forward a matrix `A` along a field homomorphism `φ : K →+* L` pushes forward its
canonical invariant factors entrywise: `matrixInvariantFactors (A.map φ) =
(matrixInvariantFactors A).map (Polynomial.map φ)`. -/
theorem matrixInvariantFactors_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    matrixInvariantFactors (A.map φ) = (matrixInvariantFactors A).map (Polynomial.map φ) := by
  let d := matrixInvariantFactors A
  let dL := d.map (Polynomial.map φ)
  have hd : IsInvariantFactorChain d := isInvariantFactorChain_matrixInvariantFactors A
  have hdL : IsInvariantFactorChain dL := isInvariantFactorChain_map φ hd
  have hdeg_map : dL.map Polynomial.natDegree = d.map Polynomial.natDegree := by
    dsimp only [dL]; rw [List.map_map]
    exact List.map_congr_left fun p _ ↦ Polynomial.natDegree_map_eq_of_injective φ.injective p
  have hsumA : (d.map Polynomial.natDegree).sum = n := sum_natDegree_matrixInvariantFactors A
  have hsumL : (dL.map Polynomial.natDegree).sum = n := hdeg_map.symm ▸ hsumA
  refine (matrixInvariantFactors_eq_iff (A.map φ) dL).mpr ⟨hdL, hsumL, ?_⟩
  have hsimA : (A.map φ).IsSimilar
      (((frobeniusCompanionMatrix d).map φ).reindex (finCongr hsumA) (finCongr hsumA)) := by
    have h1 := PaperLib.Matrix.IsSimilar.map (isSimilar_frobeniusCompanionMatrix A) φ
    have h2 : ((frobeniusCompanionMatrix d).reindex (finCongr hsumA) (finCongr hsumA)).map φ =
        ((frobeniusCompanionMatrix d).map φ).reindex (finCongr hsumA) (finCongr hsumA) := by
      ext i j; rfl
    rwa [h2] at h1
  have hFmap : (frobeniusCompanionMatrix d).map φ =
      Matrix.sigmaBlockDiag (fun i : Fin d.length ↦ d[i].natDegree)
        (sum_fin_natDegree_eq_sum_map d)
        (fun i : Fin d.length ↦ companionMatrix d[i].natDegree (d[i].map φ)) := by
    rw [frobeniusCompanionMatrix_def, map_sigmaBlockDiag]
    congr 1; funext i; exact companionMatrix_map φ d[i].natDegree d[i]
  have hsimF : ((frobeniusCompanionMatrix d).map φ).IsSimilar
      (Matrix.sigmaBlockDiag (fun i : Fin d.length ↦ d[i].natDegree)
        (sum_fin_natDegree_eq_sum_map d)
        (fun i : Fin d.length ↦ companionMatrix d[i].natDegree (d[i].map φ))) := by
    rw [hFmap]
  obtain ⟨ΦA⟩ := aevalEquiv_of_isSimilar hsimA
  obtain ⟨ΦF⟩ := aevalEquiv_of_isSimilar hsimF
  let eBlocks :
      Module.AEval' (Matrix.sigmaBlockDiag (fun i : Fin d.length ↦ d[i].natDegree)
          (sum_fin_natDegree_eq_sum_map d)
          (fun i : Fin d.length ↦ companionMatrix d[i].natDegree (d[i].map φ))).mulVecLin ≃ₗ[L[X]]
        ∀ i : Fin d.length, L[X] ⧸ Ideal.span {d[i].map φ} :=
    (sigmaBlockDiagAEvalEquiv (fun i : Fin d.length ↦ d[i].natDegree)
      (sum_fin_natDegree_eq_sum_map d)
      (fun i : Fin d.length ↦ companionMatrix d[i].natDegree (d[i].map φ))).trans
      (LinearEquiv.piCongrRight fun i ↦
        (companionMatrixAEvalQuotientEquivOfEq ((hd.monic (List.getElem_mem i.2)).map φ)
          (Polynomial.natDegree_map_eq_of_injective φ.injective d[i])
          (hd.one_le_natDegree (List.getElem_mem i.2))).symm)
  let eLen : (∀ i : Fin d.length, L[X] ⧸ Ideal.span {d[i].map φ}) ≃ₗ[L[X]]
      (∀ j : Fin dL.length, L[X] ⧸ Ideal.span {dL[j]}) :=
    quotSpanPiCongr (finCongr (show d.length = dL.length from (List.length_map _).symm))
      fun _ ↦ by simp only [dL, Fin.getElem_fin, finCongr_apply_coe, List.getElem_map]
  let Φ : Module.AEval' (A.map φ).mulVecLin ≃ₗ[L[X]]
      Module.AEval' (frobeniusCompanionMatrix dL).mulVecLin :=
    ΦA.trans ((aevalReindexEquiv ((frobeniusCompanionMatrix d).map φ) hsumA).trans
      (ΦF.trans (eBlocks.trans (eLen.trans
        (frobeniusCompanionMatrixAEvalEquiv (isInvariantFactorChain_iff.mp hdL).1).symm))))
  exact isSimilar_of_aevalEquiv hsumL Φ

/-- **Field-Extension Invariance of Matrix Similarity** (general embedding form): two matrices over
a field `K` are similar over a field `L` via any ring homomorphism `φ : K →+* L` if and only if
they are already similar over `K`. -/
theorem isSimilar_map_iff {K L : Type*} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    (A.map φ).IsSimilar (B.map φ) ↔ A.IsSimilar B := by
  rw [frobeniusRationalCanonical_similarity_iff, frobeniusRationalCanonical_similarity_iff,
    matrixInvariantFactors_map, matrixInvariantFactors_map,
    (List.map_injective_iff.mpr (Polynomial.map_injective φ φ.injective)).eq_iff]

/-- **Field-Extension Invariance of Matrix Similarity**: for any field extension `L / K`
(`[Algebra K L]`) and `A B : Matrix (Fin n) (Fin n) K`, `A.map (algebraMap K L)` is similar to
`B.map (algebraMap K L)` over `L` if and only if `A` is similar to `B` over `K`. -/
theorem isSimilar_map_algebraMap_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    (A.map (algebraMap K L)).IsSimilar (B.map (algebraMap K L)) ↔ A.IsSimilar B :=
  isSimilar_map_iff (algebraMap K L) A B

end FieldExtensionInvariance

/-! ### 2. Cyclic-Commutant Theorem and Frobenius Commutant Dimension Formula -/

section CentralizerAndCommutant

private lemma commute_aeval_of_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f g : Module.End K V} (h : f * g = g * f) (p : K[X]) :
    Polynomial.aeval f p * g = g * Polynomial.aeval f p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, mul_smul_comm]
    congr 1; exact (Commute.pow_left h n).eq

private noncomputable def centralizerAEvalEndEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (f : Module.End K V) :
    Subalgebra.centralizer K ({f} : Set (Module.End K V)) ≃ₗ[K]
      Module.End K[X] (Module.AEval' f) where
  toFun g :=
    { toFun := fun x ↦ Module.AEval'.of f (g.1 ((Module.AEval'.of f).symm x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun p x ↦ by
        obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective x
        rw [(Module.AEval'.of f).symm_apply_apply, RingHom.id_apply,
          ← Module.AEval.of_aeval_smul, (Module.AEval'.of f).symm_apply_apply,
          ← Module.AEval.of_aeval_smul]
        congr 1
        have hcomm : f * g.1 = g.1 * f := by
          have hg := g.2; rw [Subalgebra.mem_centralizer_iff] at hg; exact hg f rfl
        exact LinearMap.congr_fun (commute_aeval_of_comm hcomm p).symm v }
  invFun Φ :=
    ⟨(Module.AEval'.of f).symm.toLinearMap ∘ₗ
        (Φ.restrictScalars K) ∘ₗ (Module.AEval'.of f).toLinearMap, by
      rw [Subalgebra.mem_centralizer_iff]; intro h hh
      rw [Set.mem_singleton_iff.mp hh]; ext v
      change f ((Module.AEval'.of f).symm (Φ (Module.AEval'.of f v))) =
        (Module.AEval'.of f).symm (Φ (Module.AEval'.of f (f v)))
      rw [← Module.AEval'.X_smul_of, Φ.map_smul, Module.AEval'.of_symm_X_smul]⟩
  left_inv g := Subtype.ext <| LinearMap.ext fun v ↦ by simp [LinearMap.comp_apply]
  right_inv Φ := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective x; simp [LinearMap.comp_apply]
  map_add' _ _ := LinearMap.ext fun x ↦ by simp
  map_smul' c g := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective x
    change Module.AEval'.of f ((c • g.1) v) = c • Module.AEval'.of f (g.1 v)
    rw [LinearMap.smul_apply, map_smul]

private noncomputable def piEndEquiv {K R : Type*} [Field K] [CommSemiring R] [Algebra K R]
    {r : ℕ} (M : Fin r → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, Module R (M i)] [∀ i, IsScalarTower K R (M i)] :
    Module.End R (∀ i, M i) ≃ₗ[K] ∀ i : Fin r, ∀ j : Fin r, (M j →ₗ[R] M i) where
  toFun Φ i j := (LinearMap.proj i).comp (Φ.comp (LinearMap.single R M j))
  invFun F := ∑ i : Fin r, ∑ j : Fin r,
    (LinearMap.single R M i).comp ((F i j).comp (LinearMap.proj j))
  left_inv Φ := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rw [Finset.sum_eq_single i]
    · simp_rw [Pi.single_eq_same]
      rw [← Finset.sum_apply i Finset.univ fun j ↦ Φ (Pi.single j (x j)), ← map_sum]
      have hsum_x : ∑ j : Fin r, Pi.single j (x j) = x := funext fun k ↦ by simp
      rw [hsum_x]
    · intro a _ ha; exact Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne (Ne.symm ha) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv F := by
    refine funext fun i ↦ funext fun j ↦ LinearMap.ext fun m ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      LinearMap.sum_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp_rw [Pi.single_eq_same]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro k _ hk; rw [Pi.single_eq_of_ne hk, map_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ ha; exact Finset.sum_eq_zero fun k _ ↦ Pi.single_eq_of_ne (Ne.symm ha) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private noncomputable def homQuotientSpanEquivKer {K : Type*} [Field K] (a b : K[X]) :
    ((K[X] ⧸ Ideal.span {a}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {b})) ≃ₗ[K]
      LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {b}) a) where
  toFun ψ := ⟨ψ (Submodule.Quotient.mk 1), by
    rw [LinearMap.mem_ker, Algebra.lsmul_apply, ← ψ.map_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, show (Submodule.Quotient.mk a : K[X] ⧸ Ideal.span {a}) = 0 by
        rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mem_span_singleton_self a, map_zero]⟩
  invFun y := (Ideal.span {a}).liftQ (LinearMap.toSpanSingleton K[X] _ y.1) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.toSpanSingleton_apply]
    exact LinearMap.mem_ker.mp y.2)
  left_inv ψ := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk z) = ψ (Submodule.Quotient.mk z)
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, ← ψ.map_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  right_inv y := Subtype.ext <| by
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk 1) = y.1
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private noncomputable def quotientGcdKerMap {K : Type*} [Field K] [DecidableEq K]
    (a b b' : K[X]) (hb : b = EuclideanDomain.gcd a b * b') :
    (K[X] ⧸ Ideal.span {EuclideanDomain.gcd a b}) →ₗ[K]
      LinearMap.ker (Algebra.lsmul K K (K[X] ⧸ Ideal.span {b}) a) :=
  let g := EuclideanDomain.gcd a b
  let φ : (K[X] ⧸ Ideal.span {g}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {b}) :=
    (Ideal.span {g}).liftQ ((Ideal.span {b}).mkQ ∘ₗ Algebra.lsmul K[X] K[X] K[X] b') (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      change Submodule.Quotient.mk (b' * g) = (0 : K[X] ⧸ Ideal.span {b})
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hb]; exact ⟨1, by ring⟩)
  (φ.restrictScalars K).codRestrict _ fun x ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, Algebra.lsmul_apply]
    change a • Submodule.Quotient.mk (b' * z) = (0 : K[X] ⧸ Ideal.span {b})
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton]
    obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
    exact ⟨a' * z, by calc a * (b' * z) = (g * a') * (b' * z) := by rw [ha']
      _ = (g * b') * (a' * z) := by ring
      _ = b * (a' * z) := by rw [hb]⟩

private lemma finrank_hom_quotientSpan_eq_natDegree_gcd {K : Type*} [Field K] [DecidableEq K]
    {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.finrank K ((K[X] ⧸ Ideal.span {a}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {b})) =
      (EuclideanDomain.gcd a b).natDegree := by
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := fun h0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [hb', h0, mul_zero])
  have hcop : IsCoprime a' b' := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    apply mul_left_cancel₀ hg
    calc g * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
        = (g * a') * EuclideanDomain.gcdA a b + (g * b') * EuclideanDomain.gcdB a b := by ring
      _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha', ← hb']
      _ = g * 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab, mul_one]
  have hbij : Function.Bijective (quotientGcdKerMap a b b' hb') := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨ybar, hy⟩ ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have heq := congrArg Subtype.val hxy
      change Submodule.Quotient.mk (b' * z₁) =
        (Submodule.Quotient.mk (b' * z₂) : K[X] ⧸ Ideal.span {b}) at heq
      rw [Submodule.Quotient.eq, Ideal.mem_span_singleton, hb', ← mul_sub, mul_comm g b'] at heq
      rw [Submodule.Quotient.eq, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left hb'_ne).mp heq
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
      rw [LinearMap.mem_ker, Algebra.lsmul_apply] at hy
      change a • (Submodule.Quotient.mk y : K[X] ⧸ Ideal.span {b}) = 0 at hy
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton] at hy
      conv_lhs at hy => rw [hb']
      conv_rhs at hy => rw [ha']
      have hdiv : b' ∣ a' * y := (mul_dvd_mul_iff_left hg).mp <| by
        calc g * b' ∣ g * a' * y := hy
          _ = g * (a' * y) := by ring
      obtain ⟨z, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left hdiv
      exact ⟨Submodule.Quotient.mk z, Subtype.ext rfl⟩
  have heq := ((homQuotientSpanEquivKer a b).trans
    (LinearEquiv.ofBijective (quotientGcdKerMap a b b' hb') hbij).symm).finrank_eq
  rwa [finrank_quotient_span_eq_natDegree] at heq

private noncomputable def matrixCentralizerEquivPiHom {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K)) ≃ₗ[K]
      ∀ i j : Fin (matrixInvariantFactors A).length,
        (K[X] ⧸ Ideal.span {(matrixInvariantFactors A)[j]}) →ₗ[K[X]]
          (K[X] ⧸ Ideal.span {(matrixInvariantFactors A)[i]}) := by
  let d := matrixInvariantFactors A
  have hd := isInvariantFactorChain_matrixInvariantFactors A
  have hsum := sum_natDegree_matrixInvariantFactors A
  let eMat : Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K)) ≃ₗ[K]
      Subalgebra.centralizer K ({A.mulVecLin} : Set (Module.End K (Fin n → K))) :=
    { toFun := fun ⟨B, hB⟩ ↦ ⟨B.mulVecLin, by
        rw [Subalgebra.mem_centralizer_iff] at hB ⊢; intro g hg
        rw [Set.mem_singleton_iff.mp hg]; have hBA := hB A rfl
        change Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' B =
          Matrix.toLinAlgEquiv' B * Matrix.toLinAlgEquiv' A
        rw [← map_mul, ← map_mul, hBA]⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g.toMatrix', by
        rw [Subalgebra.mem_centralizer_iff] at hg ⊢; intro B hB
        rw [Set.mem_singleton_iff.mp hB]; have hgf := hg A.mulVecLin rfl
        apply Matrix.toLinAlgEquiv'.injective
        change Matrix.toLinAlgEquiv' (A * g.toMatrix') = Matrix.toLinAlgEquiv' (g.toMatrix' * A)
        rw [map_mul, map_mul,
          show Matrix.toLinAlgEquiv' g.toMatrix' = g from Matrix.toLinAlgEquiv'.apply_symm_apply g]
        exact hgf⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Matrix.toLinAlgEquiv'.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Matrix.toLinAlgEquiv'.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let ΦA := Classical.choice (aevalEquiv_of_isSimilar (isSimilar_frobeniusCompanionMatrix A))
  let Ψ : Module.AEval' A.mulVecLin ≃ₗ[K[X]]
      ∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]} :=
    ΦA.trans ((aevalReindexEquiv (frobeniusCompanionMatrix d) hsum).trans
      (frobeniusCompanionMatrixAEvalEquiv (isInvariantFactorChain_iff.mp hd).1))
  let eConj : Module.End K[X] (Module.AEval' A.mulVecLin) ≃ₗ[K]
      Module.End K[X] (∀ i : Fin d.length, K[X] ⧸ Ideal.span {d[i]}) :=
    { toFun := fun T ↦ Ψ.toLinearMap ∘ₗ T ∘ₗ Ψ.symm.toLinearMap
      invFun := fun T ↦ Ψ.symm.toLinearMap ∘ₗ T ∘ₗ Ψ.toLinearMap
      left_inv := fun T ↦ by ext x; simp
      right_inv := fun T ↦ by ext x; simp
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun c T ↦ LinearMap.ext fun x ↦ by
        change Ψ (c • T (Ψ.symm x)) = c • Ψ (T (Ψ.symm x))
        exact (Ψ.restrictScalars K).map_smul c (T (Ψ.symm x)) }
  exact eMat.trans ((centralizerAEvalEndEquiv A.mulVecLin).trans (eConj.trans
    (piEndEquiv (K := K) (R := K[X]) fun i ↦ K[X] ⧸ Ideal.span {d[i]})))

/-- **Frobenius Commutant Dimension Formula**: the dimension of the centralizer of `A` equals
`∑ i, ∑ j, (gcd dᵢ dⱼ).natDegree` where `d = matrixInvariantFactors A`. -/
theorem finrank_centralizer_eq_sum_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))) =
      ∑ i : Fin (matrixInvariantFactors A).length, ∑ j : Fin (matrixInvariantFactors A).length,
        (EuclideanDomain.gcd (matrixInvariantFactors A)[i]
          (matrixInvariantFactors A)[j]).natDegree := by
  let d := matrixInvariantFactors A
  have hd := isInvariantFactorChain_matrixInvariantFactors A
  have hfin : ∀ i j : Fin d.length, FiniteDimensional K
      ((K[X] ⧸ Ideal.span {d[j]}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {d[i]})) := fun i j ↦
    have := (hd.monic (List.getElem_mem i.2)).finite_quotient
    have := (hd.monic (List.getElem_mem j.2)).finite_quotient
    Module.Finite.of_injective
      (LinearMap.restrictScalarsₗ K K[X] (K[X] ⧸ Ideal.span {d[j]})
        (K[X] ⧸ Ideal.span {d[i]}) K)
      fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  rw [(matrixCentralizerEquivPiHom A).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact finrank_hom_quotientSpan_eq_natDegree_gcd
    (hd.monic (List.getElem_mem j.2)).ne_zero (hd.monic (List.getElem_mem i.2)).ne_zero

/-- Simplified Frobenius commutant dimension formula along an invariant-factor chain
`d = d₁ ∣ … ∣ dᵣ`: `finrank K (centralizer K {A}) = ∑ i, ∑ j, d[min i j].natDegree`. -/
theorem finrank_centralizer_eq_sum_mul_natDegree {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))) =
      ∑ i : Fin (matrixInvariantFactors A).length, ∑ j : Fin (matrixInvariantFactors A).length,
        (if i ≤ j then (matrixInvariantFactors A)[i].natDegree
          else (matrixInvariantFactors A)[j].natDegree) := by
  classical
  let d := matrixInvariantFactors A
  have hd := isInvariantFactorChain_matrixInvariantFactors A
  rw [finrank_centralizer_eq_sum_natDegree_gcd A]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hgcd_deg : ∀ {a b : K[X]}, a ≠ 0 → a ∣ b →
      (EuclideanDomain.gcd a b).natDegree = a.natDegree := fun {a b} ha hab ↦
    le_antisymm (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a b) ha)
      (Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd dvd_rfl hab)
        fun h0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have hgcd_deg' : ∀ {a b : K[X]}, b ≠ 0 → b ∣ a →
      (EuclideanDomain.gcd a b).natDegree = b.natDegree := fun {a b} hb hba ↦
    le_antisymm (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a b) hb)
      (Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hba dvd_rfl)
        fun h0 ↦ hb (EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  split_ifs with hij
  · exact hgcd_deg (hd.monic (List.getElem_mem i.2)).ne_zero (hd.dvd_of_le hij)
  · exact hgcd_deg' (hd.monic (List.getElem_mem j.2)).ne_zero (hd.dvd_of_le (le_of_not_ge hij))

private lemma map_centralizer_singleton {K A B : Type*} [CommRing K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (x : A) :
    (Subalgebra.centralizer K ({x} : Set A)).map e.toAlgHom =
      Subalgebra.centralizer K ({e x} : Set B) := by
  ext y; rw [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨a, ha, rfl⟩ g hg
    rw [Set.mem_singleton_iff.mp hg]; change e x * e a = e a * e x
    rw [← map_mul, ← map_mul]
    congr 1; rw [Subalgebra.mem_centralizer_iff] at ha; exact ha x rfl
  · rw [Subalgebra.mem_centralizer_iff]; intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply]
    exact hy (e x) rfl

/-- **Cyclic-Commutant Theorem for Matrices**: the centralizer of `A` in `Mₙ(K)` equals `K[A]`
if and only if `minpoly K A = A.charpoly`. -/
theorem matrix_centralizer_eq_adjoin_iff {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K)) =
        Algebra.adjoin K ({A} : Set (Matrix (Fin n) (Fin n) K)) ↔
      minpoly K A = A.charpoly := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  have heA : e A = A.mulVecLin := rfl
  refine ⟨fun hcent ↦ ?_, fun hmin ↦ ?_⟩
  · have hdim : Module.finrank K (Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))) =
        (minpoly K A).natDegree := by
      rw [hcent]
      have hadj : (Algebra.adjoin K ({A} : Set (Matrix (Fin n) (Fin n) K))).map e.toAlgHom =
          Algebra.adjoin K ({A.mulVecLin} : Set (Module.End K (Fin n → K))) :=
        AlgHom.map_adjoin_singleton e.toAlgHom A
      have heqv := Subalgebra.equivMapOfInjective (Algebra.adjoin K ({A} : Set _))
        e.toAlgHom e.injective
      rw [heqv.toLinearEquiv.finrank_eq, hadj, Module.End.finrank_adjoin_eq_natDegree_minpoly,
        ← heA, minpoly.algEquiv_eq e A]
    rw [finrank_centralizer_eq_sum_mul_natDegree A] at hdim
    let d := matrixInvariantFactors A
    have hd := isInvariantFactorChain_matrixInvariantFactors A
    cases hlen : d.length with
    | zero =>
      have hn : n = 0 := by
        have hs := sum_natDegree_matrixInvariantFactors A
        change (d.map Polynomial.natDegree).sum = n at hs
        rw [List.length_eq_zero_iff.mp hlen, List.map_nil, List.sum_nil] at hs; exact hs.symm
      subst hn; exact (minpoly.subsingleton K A).trans Matrix.charpoly_isEmpty.symm
    | succ k =>
      cases k with
      | zero =>
        obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
        have hne : d ≠ [] := List.length_pos_iff.mp (by omega)
        have hch := prod_matrixInvariantFactors_eq_charpoly A
        have hmin := getLast_matrixInvariantFactors_eq_minpoly (A := A) hne
        change d.prod = A.charpoly at hch; change d.getLast hne = minpoly K A at hmin
        have hlp : d.getLast hne = d.prod := by simp [hp]
        rw [← hch, ← hmin, hlp]
      | succ m =>
        have hne : d ≠ [] := List.length_pos_iff.mp (by omega)
        let i₀ : Fin d.length := ⟨0, by omega⟩; let i₁ : Fin d.length := ⟨m + 1, by omega⟩
        have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        have hlast : d[i₁] = d.getLast hne := by
          rw [List.getLast_eq_getElem hne, Fin.getElem_fin]; congr 1; simp [i₁, hlen]
        have hdeg_last : d[i₁].natDegree = (minpoly K A).natDegree := by
          rw [hlast, getLast_matrixInvariantFactors_eq_minpoly hne]
        have hdeg_pos : 1 ≤ d[i₀].natDegree := hd.one_le_natDegree (List.getElem_mem i₀.2)
        have hge : d[i₀].natDegree + d[i₁].natDegree ≤
            ∑ i : Fin d.length, ∑ j : Fin d.length,
              if i ≤ j then d[i].natDegree else d[j].natDegree := by
          let f : Fin d.length → Fin d.length → ℕ :=
            fun i j ↦ if i ≤ j then d[i].natDegree else d[j].natDegree
          have hpair : ∀ i : Fin d.length, f i i ≤ ∑ j : Fin d.length, f i j := fun i ↦
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h0 : d[i₀].natDegree ≤ ∑ j : Fin d.length, f i₀ j := by simpa [f] using hpair i₀
          have h1 : d[i₁].natDegree ≤ ∑ j : Fin d.length, f i₁ j := by simpa [f] using hpair i₁
          have hsum2 : (∑ j : Fin d.length, f i₀ j) + (∑ j : Fin d.length, f i₁ j) ≤
              ∑ i : Fin d.length, ∑ j : Fin d.length, f i j := by
            have hle := (Finset.sum_pair
              (f := fun i : Fin d.length ↦ ∑ j : Fin d.length, f i j) hne_idx).symm
            rw [hle, ← Finset.sum_add_sum_compl {i₀, i₁}]
            exact Nat.le_add_right _ _
          exact (Nat.add_le_add h0 h1).trans hsum2
        have hsum_eq : (∑ i : Fin d.length, ∑ j : Fin d.length,
            if i ≤ j then d[i].natDegree else d[j].natDegree) = (minpoly K A).natDegree := hdim
        have hle' : d[i₀].natDegree + d[i₁].natDegree ≤ (minpoly K A).natDegree :=
          hge.trans hsum_eq.le
        have hlt : (minpoly K A).natDegree + 1 ≤ (minpoly K A).natDegree := by
          calc (minpoly K A).natDegree + 1
              = d[i₁].natDegree + 1 := by rw [hdeg_last]
            _ ≤ d[i₁].natDegree + d[i₀].natDegree := Nat.add_le_add_left hdeg_pos _
            _ = d[i₀].natDegree + d[i₁].natDegree := Nat.add_comm _ _
            _ ≤ (minpoly K A).natDegree := hle'
        exact absurd hlt (Nat.not_succ_le_self _)
  · have hcyc : Module.End.IsCyclicEnd A.mulVecLin := by
      rw [Module.End.isCyclicEnd_iff_minpoly_eq_charpoly, ← heA, minpoly.algEquiv_eq e A, heA,
        show A.mulVecLin.charpoly = A.charpoly from Matrix.charpoly_toLin' A, hmin]
    have hce := hcyc.centralizer_eq_adjoin
    rw [← (Subalgebra.map_injective (f := e.toAlgHom) e.injective).eq_iff,
      map_centralizer_singleton e A, AlgHom.map_adjoin_singleton]
    change Subalgebra.centralizer K {e A} = Algebra.adjoin K {e A}
    rw [heA]; exact hce

/-- **Cyclic-Commutant Theorem for Endomorphisms**: for a finite-dimensional `K`-vector space `V`
and `f : Module.End K V`, `centralizer K {f} = adjoin K {f} ↔ minpoly K f = f.charpoly`. -/
theorem endomorphism_centralizer_eq_adjoin_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    Subalgebra.centralizer K ({f} : Set (Module.End K V)) =
        Algebra.adjoin K ({f} : Set (Module.End K V)) ↔
      minpoly K f = f.charpoly := by
  let b := Module.finBasis K V
  let e : Module.End K V ≃ₐ[K] Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
    LinearMap.toMatrixAlgEquiv b
  rw [← (Subalgebra.map_injective (f := e.toAlgHom) e.injective).eq_iff,
    map_centralizer_singleton e f, AlgHom.map_adjoin_singleton]
  change Subalgebra.centralizer K {e f} = Algebra.adjoin K {e f} ↔ minpoly K f = f.charpoly
  rw [matrix_centralizer_eq_adjoin_iff, minpoly.algEquiv_eq e f]
  have hmat : e f = LinearMap.toMatrix b b f := rfl
  rw [hmat, LinearMap.charpoly_toMatrix]

end CentralizerAndCommutant

/-! ### 3. Weyr Characteristics, Jordan-Segre Partitions, and Ferrers Conjugation Duality -/

section WeyrFerrersDuality

/-- The `k`-th Weyr characteristic `wₖ(A, μ)` of `A : Matrix (Fin n) (Fin n) K` at eigenvalue `μ`:
`0` for `k = 0`, and `nullity((A - μI)^k) - nullity((A - μI)^{k-1})` for `k ≥ 1`. -/
noncomputable def weyrCharacteristic {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | m + 1 =>
    Module.finrank K (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n →
      K))) ^ (m + 1))) -
      Module.finrank K (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ m))

/-- Definitional expansion of `weyrCharacteristic`. -/
theorem weyrCharacteristic_def {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) (k : ℕ) :
    weyrCharacteristic A μ k =
      match k with
      | 0 => 0
      | m + 1 =>
        Module.finrank K
            (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ (m + 1))) -
          Module.finrank K
            (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ m)) := by
  unfold weyrCharacteristic; rfl

/-- The `0`-th Weyr characteristic vanishes identically. -/
@[simp] theorem weyrCharacteristic_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) : weyrCharacteristic A μ 0 = 0 := by unfold weyrCharacteristic; rfl

/-- Successor formula for `weyrCharacteristic`. -/
theorem weyrCharacteristic_succ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) (m : ℕ) :
    weyrCharacteristic A μ (m + 1) =
      Module.finrank K
          (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ (m + 1))) -
        Module.finrank K
          (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ m)) := by
  unfold weyrCharacteristic; rfl

/-- Similarity preserves all Weyr characteristics `weyrCharacteristic A μ k`. -/
theorem weyrCharacteristic_isSimilar {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (h : A.IsSimilar B) (μ : K) (k : ℕ) :
    weyrCharacteristic A μ k = weyrCharacteristic B μ k := by
  cases k with
  | zero => simp
  | succ m =>
    have hker : ∀ j : ℕ,
        Module.finrank K (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ j)) =
          Module.finrank K
            (LinearMap.ker ((B.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ j)) := by
      intro j
      have hmul : ∀ M : Matrix (Fin n) (Fin n) K,
          ((M - algebraMap K (Matrix (Fin n) (Fin n) K) μ) ^ j).mulVecLin =
            (M.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ j := fun M ↦ by
        change Matrix.toLinAlgEquiv' ((M - algebraMap K _ μ) ^ j) =
          (Matrix.toLinAlgEquiv' M - μ • (1 : Module.End K (Fin n → K))) ^ j
        rw [map_pow, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      rw [← hmul A, ← hmul B]; exact h.finrank_ker_sub_pow_eq μ j
    rw [weyrCharacteristic_succ, weyrCharacteristic_succ, hker (m + 1), hker m]

/-- The Jordan-Segre partition of `A` at `μ` (sizes of Jordan blocks for `μ`). -/
noncomputable def jordanSegrePartition {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) :
    Nat.Partition (Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin μ)) where
  parts := Module.End.jordanPartitionAt A.mulVecLin μ
  parts_pos hm := Module.End.jordanPartitionAt_pos hm
  parts_sum := Module.End.sum_jordanPartitionAt A.mulVecLin μ

/-- The parts multiset of `jordanSegrePartition A μ` equals
`Module.End.jordanPartitionAt A.mulVecLin μ`. -/
@[simp] theorem jordanSegrePartition_parts {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (jordanSegrePartition A μ).parts = Module.End.jordanPartitionAt A.mulVecLin μ := by
  unfold jordanSegrePartition; rfl

/-- The Weyr partition of `A` at `μ`, defined as the Ferrers conjugate of
`jordanSegrePartition A μ`. -/
noncomputable def weyrPartition {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) :
    Nat.Partition (Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin μ)) :=
  (jordanSegrePartition A μ).conjugate

/-- Definitional expansion of `weyrPartition`. -/
theorem weyrPartition_def {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (μ : K) : weyrPartition A μ = (jordanSegrePartition A μ).conjugate := by
  unfold weyrPartition; rfl

private lemma restrict_pow_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {W : Submodule K V} (hf : ∀ x ∈ W, f x ∈ W) (j : ℕ) (x : W) :
    ((f.restrict hf ^ j) x).1 = (f ^ j) x.1 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (LinearMap.coe_restrict_apply hf _).trans (congrArg f (ih x))

/-- For every `1 ≤ k`, `weyrCharacteristic A μ k` coincides with the Kronecker-pencil Weyr
characteristic `(Module.End.jordanPartitionAt A.mulVecLin μ).weyrChar k`. -/
theorem weyrCharacteristic_eq_weyrChar {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ} (hk : 1 ≤ k) :
    weyrCharacteristic A μ k = (Module.End.jordanPartitionAt A.mulVecLin μ).weyrChar k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  let T : Module.End K (Fin n → K) := A.mulVecLin - algebraMap K (Module.End K (Fin n → K)) μ
  have hT : T = A.mulVecLin - μ • (1 : Module.End K (Fin n → K)) := by
    simp [T, Algebra.algebraMap_eq_smul_one]
  let hmaps : ∀ x ∈ Module.End.maxGenEigenspace A.mulVecLin μ,
      T x ∈ Module.End.maxGenEigenspace A.mulVecLin μ :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes A.mulVecLin μ) μ
  let Tres := T.restrict hmaps
  have hnilp : IsNilpotent Tres :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap A.mulVecLin μ hmaps
  have hker : ∀ j : ℕ,
      Module.finrank K (LinearMap.ker (T ^ j)) = Module.finrank K (LinearMap.ker (Tres ^ j)) := by
    intro j
    have hle : LinearMap.ker (T ^ j) ≤ Module.End.maxGenEigenspace A.mulVecLin μ := by
      rw [hT, ← Module.End.genEigenspace_nat]
      exact Module.End.genEigenspace_le_maximal A.mulVecLin μ j
    let eKer : LinearMap.ker (T ^ j) ≃ₗ[K] LinearMap.ker (Tres ^ j) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, hle hv⟩, by
          rw [LinearMap.mem_ker]; apply Subtype.ext; rw [restrict_pow_apply]
          exact LinearMap.mem_ker.mp hv⟩
        invFun := fun ⟨⟨v, _⟩, hv⟩ ↦ ⟨v, by
          rw [LinearMap.mem_ker, ← restrict_pow_apply hmaps j ⟨v, _⟩]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact eKer.finrank_eq
  rw [weyrCharacteristic_succ, ← hT, hker (m + 1), hker m,
    ← Module.End.card_filter_jordanPartition_parts Tres hnilp m,
    ← Module.End.jordanPartitionAt_eq_parts A.mulVecLin μ, Multiset.weyrChar_def]
  congr 1

/-- **Ferrers Partition Conjugation Duality (Jordan-Segre vs. Weyr)**: the `k`-th part (in
decreasing order, `0`-indexed) of the conjugate of the Jordan-Segre partition equals the
`(k + 1)`-st Weyr characteristic `weyrCharacteristic A μ (k + 1)`. -/
theorem weyrCharacteristic_conjugatePartition_jordan {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) :
    ((jordanSegrePartition A μ).conjugate.parts.sort (· ≥ ·)).getD k 0 =
      weyrCharacteristic A μ (k + 1) := by
  rw [← YoungDiagram.rowLen_ofPartition, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition, jordanSegrePartition_parts,
    weyrCharacteristic_eq_weyrChar A μ (Nat.succ_pos k), Multiset.weyrChar_def]
  congr 1

/-- Sorted decreasing parts of `weyrPartition A μ` at index `k` equal
`weyrCharacteristic A μ (k + 1)`. -/
theorem weyrPartition_parts_sort_getD {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) :
    ((weyrPartition A μ).parts.sort (· ≥ ·)).getD k 0 = weyrCharacteristic A μ (k + 1) := by
  rw [weyrPartition_def]; exact weyrCharacteristic_conjugatePartition_jordan A μ k

end WeyrFerrersDuality

/-! ### 4. Rational Separation Witnesses and Field-Extension Examples -/

section RationalWitnesses

private lemma finrank_centralizer_eq_of_invariantFactors {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {d : List K[X]} (hd : matrixInvariantFactors A = d) :
    Module.finrank K (Subalgebra.centralizer K ({A} : Set (Matrix (Fin n) (Fin n) K))) =
      ∑ i : Fin d.length, ∑ j : Fin d.length,
        if i ≤ j then d[i].natDegree else d[j].natDegree := by
  rw [finrank_centralizer_eq_sum_mul_natDegree A]; cases hd; rfl

private lemma getLast_eq_of_matrixInvariantFactors {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {d : List K[X]} (hd : matrixInvariantFactors A = d)
    (hne : d ≠ []) : d.getLast hne = minpoly K A := by
  have hneA : matrixInvariantFactors A ≠ [] := hd ▸ hne
  have h := getLast_matrixInvariantFactors_eq_minpoly (A := A) hneA
  cases hd; exact h

private lemma finrank_ker_sub_pow_eq_of_invariantFactors {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {d : List K[X]} (hd : matrixInvariantFactors A = d)
    (μ : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((A.mulVecLin - μ • (1 : Module.End K (Fin n → K))) ^ k)) =
      ∑ i : Fin d.length, min k (d[i].rootMultiplicity μ) := by
  rw [finrank_ker_sub_pow_eq_sum_min_rootMultiplicity A μ k]; cases hd; rfl

/-- Rational `2 × 2` rotation companion `companionMatrix 2 (X ^ 2 + 1 : ℚ[X])`: cyclic with
invariant factors `[X ^ 2 + 1]` and `2`-dimensional centralizer equal to `ℚ[R₂]`. -/
theorem witness_rational_rotation_cyclic :
    let R₂ : Matrix (Fin 2) (Fin 2) ℚ := companionMatrix 2 (X ^ 2 + 1 : ℚ[X])
    R₂.charpoly = minpoly ℚ R₂ ∧
      minpoly ℚ R₂ = X ^ 2 + 1 ∧
      matrixInvariantFactors R₂ = [X ^ 2 + 1] ∧
      Subalgebra.centralizer ℚ ({R₂} : Set (Matrix (Fin 2) (Fin 2) ℚ)) =
        Algebra.adjoin ℚ ({R₂} : Set (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      Module.finrank ℚ (Subalgebra.centralizer ℚ ({R₂} : Set (Matrix (Fin 2) (Fin 2) ℚ))) = 2 := by
  let p : ℚ[X] := X ^ 2 + 1
  have hp_eq : p = X ^ 2 + C (1 : ℚ) := by simp [p]
  have hp_mon : p.Monic := hp_eq ▸ monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  have hp_deg : p.natDegree = 2 := hp_eq ▸ natDegree_X_pow_add_C
  have hchain : IsInvariantFactorChain [p] :=
    isInvariantFactorChain_singleton_iff.mpr ⟨hp_mon, by omega⟩
  let R₂ : Matrix (Fin 2) (Fin 2) ℚ := companionMatrix 2 p
  have hcm := companionMatrix_charpoly_eq_minpoly_of_eq hp_mon hp_deg (by norm_num)
  have hinv : matrixInvariantFactors R₂ = [p] := by
    refine (matrixInvariantFactors_eq_iff R₂ [p]).mpr ⟨hchain, by simp [hp_deg], ?_⟩
    have h1 : (frobeniusCompanionMatrix [p]).reindex (finCongr (by simp [hp_deg]))
        (finCongr (by simp [hp_deg])) = R₂ := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, frobeniusCompanionMatrix_def]
      have hdeg0 : ([p] : List ℚ[X])[(0 : Fin ([p] : List ℚ[X]).length)].natDegree = 2 := hp_deg
      have hij : ∀ a : Fin 2, (finCongr (by simp [hp_deg])).symm a =
          Fin.cast (sum_fin_natDegree_eq_sum_map [p])
            (finSigmaFinEquiv ⟨0, Fin.cast hdeg0.symm a⟩) := fun a ↦ by
        apply Fin.ext
        rw [finCongr_symm, finCongr_apply_coe, Fin.val_cast, finSigmaFinEquiv_apply]
        have hzero : (∑ i : Fin (0 : Fin ([p] : List ℚ[X]).length).1,
            ([p] : List ℚ[X])[Fin.castLE (Fin.is_lt 0).le i].natDegree) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (Fin.cast rfl x)
        rw [hzero, zero_add]; rfl
      rw [hij i, hij j, Matrix.sigmaBlockDiag_apply_same, companionMatrix_apply]
      dsimp only [R₂]
      rw [companionMatrix_apply, Fin.val_cast, Fin.val_cast, hdeg0]
      rfl
    rw [h1]; exact Matrix.IsSimilar.refl _
  have hcent := (matrix_centralizer_eq_adjoin_iff R₂).mpr hcm.1.symm
  have hdim : Module.finrank ℚ (Subalgebra.centralizer ℚ ({R₂} : Set _)) = 2 := by
    rw [finrank_centralizer_eq_of_invariantFactors hinv]; simp [hp_deg]
  exact ⟨hcm.1, hcm.2, hinv, hcent, hdim⟩

/-- Non-cyclic `3 × 3` nilpotent `N₃ = frobeniusCompanionMatrix [X, X ^ 2]` vs. cyclic `C₃ =
companionMatrix 3 (X ^ 3)` over `ℚ`: identical characteristic polynomial `X ^ 3`, distinct invariant
factors, distinct centralizer dimensions (`5` vs. `3`), and non-similarity even over `ℂ`. -/
theorem witness_nilpotent_three_noncyclic_vs_cyclic :
    let dN : List ℚ[X] := [X, X ^ 2]
    let N₃ : Matrix (Fin (dN.map Polynomial.natDegree).sum)
        (Fin (dN.map Polynomial.natDegree).sum) ℚ := frobeniusCompanionMatrix dN
    let C₃ : Matrix (Fin 3) (Fin 3) ℚ := companionMatrix 3 (X ^ 3 : ℚ[X])
    let N₃' : Matrix (Fin 3) (Fin 3) ℚ :=
      N₃.reindex (finCongr (by simp [dN])) (finCongr (by simp [dN]))
    N₃'.charpoly = C₃.charpoly ∧
      minpoly ℚ N₃' = X ^ 2 ∧
      minpoly ℚ C₃ = X ^ 3 ∧
      matrixInvariantFactors N₃' = [X, X ^ 2] ∧
      matrixInvariantFactors C₃ = [X ^ 3] ∧
      ¬ N₃'.IsSimilar C₃ ∧
      ¬ (N₃'.map (algebraMap ℚ ℂ)).IsSimilar (C₃.map (algebraMap ℚ ℂ)) ∧
      Subalgebra.centralizer ℚ ({N₃'} : Set _) ≠ Algebra.adjoin ℚ ({N₃'} : Set _) ∧
      Module.finrank ℚ (Subalgebra.centralizer ℚ ({N₃'} : Set _)) = 5 ∧
      Module.finrank ℚ (Subalgebra.centralizer ℚ ({C₃} : Set _)) = 3 := by
  let dN : List ℚ[X] := [X, X ^ 2]
  have hdN : IsInvariantFactorChain dN :=
    isInvariantFactorChain_cons_cons_iff.mpr ⟨monic_X, by simp, ⟨X, by ring⟩,
      isInvariantFactorChain_singleton_iff.mpr ⟨monic_X_pow 2, by simp⟩⟩
  have hsumN : (dN.map Polynomial.natDegree).sum = 3 := by simp [dN]
  let N₃ := frobeniusCompanionMatrix dN
  let N₃' : Matrix (Fin 3) (Fin 3) ℚ := N₃.reindex (finCongr hsumN) (finCongr hsumN)
  let C₃ : Matrix (Fin 3) (Fin 3) ℚ := companionMatrix 3 (X ^ 3 : ℚ[X])
  have hC₃_cm := companionMatrix_charpoly_eq_minpoly_of_eq (monic_X_pow (R := ℚ) 3)
    (natDegree_X_pow 3) (by norm_num)
  have hinvN : matrixInvariantFactors N₃' = dN :=
    (matrixInvariantFactors_eq_iff N₃' dN).mpr ⟨hdN, hsumN, Matrix.IsSimilar.refl _⟩
  have hinvC : matrixInvariantFactors C₃ = [X ^ 3] := by
    refine (matrixInvariantFactors_eq_iff C₃ [X ^ 3]).mpr
      ⟨isInvariantFactorChain_singleton_iff.mpr ⟨monic_X_pow 3, by simp⟩, by simp, ?_⟩
    have h1 : (frobeniusCompanionMatrix [(X ^ 3 : ℚ[X])]).reindex
        (finCongr (by simp)) (finCongr (by simp)) = C₃ := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, frobeniusCompanionMatrix_def]
      have hij : ∀ a : Fin 3, (finCongr (by simp)).symm a =
          Fin.cast (sum_fin_natDegree_eq_sum_map [(X ^ 3 : ℚ[X])])
            (finSigmaFinEquiv ⟨0, Fin.cast (by simp) a⟩) := fun a ↦ by
        apply Fin.ext
        rw [finCongr_symm, finCongr_apply_coe, Fin.val_cast, finSigmaFinEquiv_apply]
        have hzero : (∑ i : Fin (0 : Fin ([(X ^ 3 : ℚ[X])] : List ℚ[X]).length).1,
            ([(X ^ 3 : ℚ[X])] : List ℚ[X])[Fin.castLE (Fin.is_lt 0).le i].natDegree) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (Fin.cast rfl x)
        rw [hzero, zero_add]; rfl
      rw [hij i, hij j, Matrix.sigmaBlockDiag_apply_same]
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, natDegree_X_pow,
        companionMatrix_apply, C₃, Fin.val_cast]
    rw [h1]; exact Matrix.IsSimilar.refl _
  have hchN : N₃'.charpoly = X ^ 3 := by
    rw [← prod_matrixInvariantFactors_eq_charpoly N₃', hinvN]; simp [dN]; ring
  have hminN : minpoly ℚ N₃' = X ^ 2 := by
    simpa [dN] using (getLast_eq_of_matrixInvariantFactors hinvN (by simp [dN])).symm
  have hnsim : ¬ N₃'.IsSimilar C₃ := fun h ↦ by
    rw [frobeniusRationalCanonical_similarity_iff, hinvN, hinvC] at h; simp [dN] at h
  have hnsimC : ¬ (N₃'.map (algebraMap ℚ ℂ)).IsSimilar (C₃.map (algebraMap ℚ ℂ)) := by
    rwa [isSimilar_map_algebraMap_iff]
  have hncent : Subalgebra.centralizer ℚ ({N₃'} : Set _) ≠ Algebra.adjoin ℚ ({N₃'} : Set _) := by
    rw [ne_eq, matrix_centralizer_eq_adjoin_iff, hminN, hchN]
    intro h; have hd2 := congrArg Polynomial.natDegree h; simp at hd2
  have hdimN : Module.finrank ℚ (Subalgebra.centralizer ℚ ({N₃'} : Set _)) = 5 := by
    rw [finrank_centralizer_eq_of_invariantFactors hinvN]; simp [dN, Fin.sum_univ_two]
  have hdimC : Module.finrank ℚ (Subalgebra.centralizer ℚ ({C₃} : Set _)) = 3 := by
    rw [finrank_centralizer_eq_of_invariantFactors hinvC]; simp
  exact ⟨hchN.trans (hC₃_cm.1.trans hC₃_cm.2).symm, hminN, hC₃_cm.2, hinvN, hinvC, hnsim, hnsimC,
    hncent, hdimN, hdimC⟩

/-- `4 × 4` nilpotent Weyr-Ferrers witness: `[X, X ^ 3]` has Jordan-Segre partition `(3, 1)` and
Weyr characteristic `(2, 1, 1)` at `μ = 0`, separating it from `[X ^ 2, X ^ 2]` (`(2, 2)`). -/
theorem witness_four_by_four_jordan_weyr_duality :
    let d₁ : List ℚ[X] := [X, X ^ 3]
    let d₂ : List ℚ[X] := [X ^ 2, X ^ 2]
    let J₄ : Matrix (Fin 4) (Fin 4) ℚ :=
      (frobeniusCompanionMatrix d₁).reindex (finCongr (by simp [d₁])) (finCongr (by simp [d₁]))
    let B₄ : Matrix (Fin 4) (Fin 4) ℚ :=
      (frobeniusCompanionMatrix d₂).reindex (finCongr (by simp [d₂])) (finCongr (by simp [d₂]))
    J₄.charpoly = X ^ 4 ∧
      B₄.charpoly = X ^ 4 ∧
      ¬ J₄.IsSimilar B₄ ∧
      weyrCharacteristic J₄ 0 1 = 2 ∧
      weyrCharacteristic J₄ 0 2 = 1 ∧
      weyrCharacteristic J₄ 0 3 = 1 ∧
      weyrCharacteristic J₄ 0 4 = 0 ∧
      ((jordanSegrePartition J₄ 0).conjugate.parts.sort (· ≥ ·)).getD 0 0 = 2 ∧
      ((jordanSegrePartition J₄ 0).conjugate.parts.sort (· ≥ ·)).getD 1 0 = 1 ∧
      ((jordanSegrePartition J₄ 0).conjugate.parts.sort (· ≥ ·)).getD 2 0 = 1 := by
  let d₁ : List ℚ[X] := [X, X ^ 3]
  let d₂ : List ℚ[X] := [X ^ 2, X ^ 2]
  have hd₁ : IsInvariantFactorChain d₁ :=
    isInvariantFactorChain_cons_cons_iff.mpr ⟨monic_X, by simp, ⟨X ^ 2, by ring⟩,
      isInvariantFactorChain_singleton_iff.mpr ⟨monic_X_pow 3, by simp⟩⟩
  have hd₂ : IsInvariantFactorChain d₂ :=
    isInvariantFactorChain_cons_cons_iff.mpr ⟨monic_X_pow 2, by simp, dvd_rfl,
      isInvariantFactorChain_singleton_iff.mpr ⟨monic_X_pow 2, by simp⟩⟩
  let J₄ : Matrix (Fin 4) (Fin 4) ℚ :=
    (frobeniusCompanionMatrix d₁).reindex (finCongr (by simp [d₁])) (finCongr (by simp [d₁]))
  let B₄ : Matrix (Fin 4) (Fin 4) ℚ :=
    (frobeniusCompanionMatrix d₂).reindex (finCongr (by simp [d₂])) (finCongr (by simp [d₂]))
  have hinv₁ : matrixInvariantFactors J₄ = d₁ :=
    (matrixInvariantFactors_eq_iff J₄ d₁).mpr ⟨hd₁, by simp [d₁], Matrix.IsSimilar.refl _⟩
  have hinv₂ : matrixInvariantFactors B₄ = d₂ :=
    (matrixInvariantFactors_eq_iff B₄ d₂).mpr ⟨hd₂, by simp [d₂], Matrix.IsSimilar.refl _⟩
  have hch₁ : J₄.charpoly = X ^ 4 := by
    rw [← prod_matrixInvariantFactors_eq_charpoly J₄, hinv₁]; simp [d₁]; ring
  have hch₂ : B₄.charpoly = X ^ 4 := by
    rw [← prod_matrixInvariantFactors_eq_charpoly B₄, hinv₂]; simp [d₂]; ring
  have hnsim : ¬ J₄.IsSimilar B₄ := fun h ↦ by
    rw [frobeniusRationalCanonical_similarity_iff, hinv₁, hinv₂] at h
    simp only [d₁, d₂, List.cons.injEq] at h
    have hdeg := congrArg Polynomial.natDegree h.1; simp at hdeg
  have hker_J : ∀ k : ℕ,
      Module.finrank ℚ (LinearMap.ker ((J₄.mulVecLin - (0 : ℚ) • 1) ^ k)) =
        min k 1 + min k 3 := fun k ↦ by
    rw [finrank_ker_sub_pow_eq_of_invariantFactors hinv₁ 0 k]
    simp only [d₁, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    have hrm1 : (X : ℚ[X]).rootMultiplicity 0 = 1 := by
      rw [show (X : ℚ[X]) = (X - C 0) ^ 1 by simp, rootMultiplicity_X_sub_C_pow]
    have hrm3 : (X ^ 3 : ℚ[X]).rootMultiplicity 0 = 3 := by
      rw [show (X ^ 3 : ℚ[X]) = (X - C 0) ^ 3 by simp, rootMultiplicity_X_sub_C_pow]
    simp only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, hrm1, hrm3]
  have hw1 : weyrCharacteristic J₄ 0 1 = 2 := by
    rw [weyrCharacteristic_succ, hker_J 1, hker_J 0]; decide
  have hw2 : weyrCharacteristic J₄ 0 2 = 1 := by
    rw [weyrCharacteristic_succ, hker_J 2, hker_J 1]; decide
  have hw3 : weyrCharacteristic J₄ 0 3 = 1 := by
    rw [weyrCharacteristic_succ, hker_J 3, hker_J 2]; decide
  have hw4 : weyrCharacteristic J₄ 0 4 = 0 := by
    rw [weyrCharacteristic_succ, hker_J 4, hker_J 3]; decide
  exact ⟨hch₁, hch₂, hnsim, hw1, hw2, hw3, hw4,
    (weyrCharacteristic_conjugatePartition_jordan J₄ 0 0).trans hw1,
    (weyrCharacteristic_conjugatePartition_jordan J₄ 0 1).trans hw2,
    (weyrCharacteristic_conjugatePartition_jordan J₄ 0 2).trans hw3⟩

end RationalWitnesses

end LinearAlgebra.CohnWeyrRegularization
