module

public import PaperLib.NumberTheory.GaloisRepresentations.WeilDeligneRep
public import PaperLib.NumberTheory.GaloisRepresentations.FrobeniusSemisimp
public import PaperLib.NumberTheory.GaloisRepresentations.CaraianiWeightPurity
public import PaperLib.NumberTheory.GaloisRepresentations.LocalLanglandsParam
public import PaperLib.NumberTheory.GaloisRepresentations.CrystallineHodgeTate
public import PaperLib.NumberTheory.GaloisRepresentations.PolarizedEigenvarietyLift

/-!
# Local-Global Weil-Deligne, Caraiani Purity, and p-Adic Hodge Compatibility

This module synthesizes local-global compatibility for regular algebraic conjugate self-dual and
polarized eigenvariety Galois representations across `ℓ ≠ p` (Frobenius-semisimplified Weil-Deligne
restrictions and Caraiani monodromy-weight purity) and `ℓ = p` (crystalline and semistable Fontaine
`(φ, N)`-modules and `ρ`-shifted Hodge-Tate jumps), following A. Caraiani (2012, Duke Math. J. 161,
2311--2413), S. W. Shin (2011, Ann. of Math. 173, 1645--1741), M. Harris and R. Taylor (2001,
Ann. of Math. Stud. 151), and G. Chenevier and M. Harris (2013, Cambridge J. Math. 1, 53--73).
-/

@[expose] public section

namespace GaloisRepresentations.LocalWeilMatch

open Polynomial GaloisRepresentations
open GaloisRepresentations.WeilDeligneRep GaloisRepresentations.FrobeniusSemisimp
open GaloisRepresentations.CaraianiWeightPurity GaloisRepresentations.LocalLanglandsParam
open GaloisRepresentations.CrystallineHodgeTate GaloisRepresentations.PolarizedEigenvarietyLift
open GaloisRepresentations.PolarizedDualTrace
open PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
open GaloisRepresentations.SemisimpleMatrixLift GaloisRepresentations.TaylorWilesTrace
open GaloisRepresentations.ZariskiDenseLocus

/-! ### 1. Weil-Deligne Realization of Multisegments and Frobenius Semisimplification Match -/
section WeilDeligneMultisegmentMatch

private lemma linearEquiv_pow_comp_monodromy {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q : Kˣ} {Φ : V ≃ₗ[K] V} {N : V →ₗ[K] V}
    (hcomm : Φ.toLinearMap.comp N = (q : K) • (N.comp Φ.toLinearMap)) :
    ∀ k : ℕ, ((Φ ^ k).toLinearMap).comp N = ((q ^ k : Kˣ) : K) • (N.comp (Φ ^ k).toLinearMap)
  | 0 => LinearMap.ext fun _ ↦ by
    simp only [pow_zero, Units.val_one, one_smul]
    rfl
  | k + 1 => LinearMap.ext fun v ↦ by
    have hih := LinearMap.congr_fun (linearEquiv_pow_comp_monodromy hcomm k) v
    have hc := LinearMap.congr_fun hcomm ((Φ ^ k) v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hih hc ⊢
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hih, map_smul, hc, smul_smul, pow_succ',
        Units.val_mul, mul_comm]
private lemma linearEquiv_inv_comp_monodromy {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q : Kˣ} {Φ : V ≃ₗ[K] V} {N : V →ₗ[K] V}
    (hcomm : Φ.toLinearMap.comp N = (q : K) • (N.comp Φ.toLinearMap)) :
    ((Φ⁻¹ : V ≃ₗ[K] V).toLinearMap).comp N =
      ((q⁻¹ : Kˣ) : K) • (N.comp (Φ⁻¹ : V ≃ₗ[K] V).toLinearMap) :=
  LinearMap.ext fun v ↦ by
    have hc := LinearMap.congr_fun hcomm (Φ.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
        LinearEquiv.apply_symm_apply] at hc
    have hsymm := congrArg Φ.symm hc
    rw [LinearEquiv.symm_apply_apply, map_smul] at hsymm
    change Φ.symm (N v) = ((q⁻¹ : Kˣ) : K) • N (Φ.symm v)
    calc
      Φ.symm (N v) = (((q⁻¹ : Kˣ) : K) * (q : K)) • Φ.symm (N v) := by rw [Units.inv_mul, one_smul]
      _ = ((q⁻¹ : Kˣ) : K) • ((q : K) • Φ.symm (N v)) := mul_smul _ _ _
      _ = ((q⁻¹ : Kˣ) : K) • N (Φ.symm v) := by rw [← hsymm]
/-- Canonical `WeilDeligneRep` over `Multiplicative ℤ` built from `(q, Φ, N)` with `Φ N = q N Φ`. -/
noncomputable def weilDeligneOfFrobPair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : Kˣ) (Φ : V ≃ₗ[K] V) (N : V →ₗ[K] V) (hN : IsNilpotent N)
    (hcomm : Φ.toLinearMap.comp N = (q : K) • (N.comp Φ.toLinearMap)) :
    WeilDeligneRep (Multiplicative ℤ) K V :=
  ⟨zpowersHom Kˣ q, zpowersHom (V ≃ₗ[K] V) Φ, N, hN, fun w ↦ by
    change ((Φ ^ Multiplicative.toAdd w).toLinearMap).comp N =
      ((q ^ Multiplicative.toAdd w : Kˣ) : K) • (N.comp (Φ ^ Multiplicative.toAdd w).toLinearMap)
    cases Multiplicative.toAdd w with
    | ofNat k =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using linearEquiv_pow_comp_monodromy hcomm k
    | negSucc k =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact linearEquiv_pow_comp_monodromy (linearEquiv_inv_comp_monodromy hcomm) (k + 1)⟩
@[scoped simp]
theorem weilDeligneOfFrobPair_monodromy {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : Kˣ) (Φ : V ≃ₗ[K] V) (N : V →ₗ[K] V) (hN : IsNilpotent N)
    (hcomm : Φ.toLinearMap.comp N = (q : K) • (N.comp Φ.toLinearMap)) :
    (weilDeligneOfFrobPair q Φ N hN hcomm).monodromy = N := rfl
/-- At `Multiplicative.ofAdd 1`, `weilDeligneOfFrobPair` acts by `Φ` with norm scalar `q`. -/
theorem weilDeligneOfFrobPair_frobGen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : Kˣ) (Φ : V ≃ₗ[K] V) (N : V →ₗ[K] V) (hN : IsNilpotent N)
    (hcomm : Φ.toLinearMap.comp N = (q : K) • (N.comp Φ.toLinearMap)) :
    (weilDeligneOfFrobPair q Φ N hN hcomm).normChar (Multiplicative.ofAdd 1) = q ∧
      (weilDeligneOfFrobPair q Φ N hN hcomm).weilRep (Multiplicative.ofAdd 1) = Φ := by
  unfold weilDeligneOfFrobPair
  change zpowersHom Kˣ q (Multiplicative.ofAdd 1) = q ∧
    zpowersHom (V ≃ₗ[K] V) Φ (Multiplicative.ofAdd 1) = Φ
  rw [zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one]
  exact ⟨rfl, rfl⟩
private lemma segFrobMat_eq {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    Δ.segmentFrobMatrix =
      Matrix.diagonal fun i : Fin Δ.segLen ↦ ((Δ.baseEigen * Δ.qNorm ^ (i : ℕ) : Kˣ) : K) := rfl
private lemma blockDiagMat_eq {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    blockDiagMat A D =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D) := rfl
/-- Diagonal Frobenius automorphism on `Fin Δ.segLen → K` attached to a `ZelevinskySegment K`. -/
def segmentFrobEquiv {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (Fin Δ.segLen → K) ≃ₗ[K] (Fin Δ.segLen → K) :=
  diagUnitsEquiv K (fun i : Fin Δ.segLen ↦ Δ.baseEigen * Δ.qNorm ^ (i : ℕ))
private lemma segmentFrobEquiv_toLinearMap_eq {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentFrobEquiv Δ).toLinearMap = Matrix.toLin' Δ.segmentFrobMatrix :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    change ((Δ.baseEigen * Δ.qNorm ^ (i : ℕ) : Kˣ) : K) * v i = (Δ.segmentFrobMatrix.mulVec v) i
    rw [segFrobMat_eq, Matrix.mulVec_diagonal]
/-- Canonical `WeilDeligneRep` on `Fin Δ.segLen → K` attached to `Δ : ZelevinskySegment K`. -/
noncomputable def segmentWeilDeligneRep {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    WeilDeligneRep (Multiplicative ℤ) K (Fin Δ.segLen → K) :=
  weilDeligneOfFrobPair Δ.qNorm (segmentFrobEquiv Δ) (Matrix.toLin' Δ.segmentMonodromyMatrix)
    ⟨Δ.segLen, by
      change (Matrix.toLinAlgEquiv' Δ.segmentMonodromyMatrix) ^ Δ.segLen = 0
      rw [← map_pow, Δ.segmentMonodromyMatrix_pow_segLen, map_zero]⟩
    (by rw [segmentFrobEquiv_toLinearMap_eq, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
        Δ.segmentFrobMatrix_mul_segmentMonodromyMatrix, map_smul])
@[scoped simp]
theorem segmentWeilDeligneRep_monodromy {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentWeilDeligneRep Δ).monodromy = Matrix.toLin' Δ.segmentMonodromyMatrix := rfl
/-- Exact nilpotency index and monodromy range dimensions of `segmentWeilDeligneRep Δ`. -/
theorem segmentWeilDeligneRep_invariants {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentWeilDeligneRep Δ).monodromyNilpotencyIndex = Δ.segLen ∧
      ((segmentWeilDeligneRep Δ).weilRep (Multiplicative.ofAdd 1)).toLinearMap =
        Matrix.toLin' Δ.segmentFrobMatrix ∧
      ∀ k : ℕ, Module.finrank K (LinearMap.range ((segmentWeilDeligneRep Δ).monodromy ^ k)) =
        Δ.segLen - k := by
  have hpow (k : ℕ) :
      (segmentWeilDeligneRep Δ).monodromy ^ k = Matrix.toLin' (Δ.segmentMonodromyMatrix ^ k) :=
    (map_pow Matrix.toLinAlgEquiv' Δ.segmentMonodromyMatrix k).symm
  have hnilp : (segmentWeilDeligneRep Δ).monodromyNilpotencyIndex = Δ.segLen := by
    refine le_antisymm ?_ (by
      by_contra hlt
      have hz := ((segmentWeilDeligneRep Δ).monodromyNilpotencyIndex_le_iff (Δ.segLen - 1)).mp
        (by omega)
      rw [hpow] at hz
      exact Δ.segmentMonodromyMatrix_pow_pred_ne_zero
        (Matrix.toLin'.injective (hz.trans (map_zero Matrix.toLin').symm)))
    rw [monodromyNilpotencyIndex_le_iff, hpow Δ.segLen, Δ.segmentMonodromyMatrix_pow_segLen,
        map_zero]
  have hfrob : (segmentWeilDeligneRep Δ).weilRep (Multiplicative.ofAdd 1) = segmentFrobEquiv Δ :=
    (weilDeligneOfFrobPair_frobGen Δ.qNorm _ _ _ _).2
  refine ⟨hnilp, by rw [hfrob, segmentFrobEquiv_toLinearMap_eq], fun k ↦ ?_⟩
  rw [hpow k]
  exact Δ.rank_segmentMonodromyMatrix_pow k
/-- Upper-triangular Frobenius-monodromy realization `TriangularFrobWD Δ.segLen K` of `Δ`. -/
def segmentTriangularWD {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    TriangularFrobWD Δ.segLen K :=
  ⟨Δ.segmentFrobMatrix, Δ.segmentMonodromyMatrix, (Δ.qNorm : K), fun _ _ hji ↦ by
      rw [segFrobMat_eq]
      exact Matrix.diagonal_apply_ne _ (ne_of_gt hji),
    (Matrix.isUnit_iff_isUnit_det _).mpr Δ.isUnit_det_segmentFrobMatrix, by
      have hd : frobDiagPart Δ.segmentFrobMatrix = Δ.segmentFrobMatrix := Matrix.ext fun i j ↦
        if hij : i = j then hij ▸ diagPart_apply_self _ _ else by
          rw [diagPart_apply_of_ne _ hij, segFrobMat_eq, Matrix.diagonal_apply_ne _ hij]
      rw [hd], ⟨Δ.segLen, Δ.segmentMonodromyMatrix_pow_segLen⟩,
    Δ.segmentFrobMatrix_mul_segmentMonodromyMatrix⟩
@[scoped simp]
theorem segmentTriangularWD_frobMat {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentTriangularWD Δ).frobMat = Δ.segmentFrobMatrix := rfl
@[scoped simp]
theorem segmentTriangularWD_monodromyMat {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentTriangularWD Δ).monodromyMat = Δ.segmentMonodromyMatrix := rfl
@[scoped simp]
theorem segmentTriangularWD_normScalar {K : Type*} [Field K] (Δ : ZelevinskySegment K) :
    (segmentTriangularWD Δ).normScalar = (Δ.qNorm : K) := rfl
private lemma blockDiagMat_zero {m n : ℕ} {R : Type*} [CommRing R] :
    blockDiagMat (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  rw [blockDiagMat_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  exact (finSumFinEquiv.symm i).casesOn
    (fun _ ↦ (finSumFinEquiv.symm j).casesOn (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun _ ↦ (finSumFinEquiv.symm j).casesOn (fun _ ↦ rfl) (fun _ ↦ rfl))
private lemma blockDiagMat_one_eq {m n : ℕ} {R : Type*} [CommRing R] :
    blockDiagMat (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [blockDiagMat_eq, Matrix.fromBlocks_one]
  exact map_one (Matrix.reindexAlgEquiv R R finSumFinEquiv)
private lemma blockDiagMat_mul_eq {m n : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (D₁ D₂ : Matrix (Fin n) (Fin n) R) :
    blockDiagMat (A₁ * A₂) (D₁ * D₂) = blockDiagMat A₁ D₁ * blockDiagMat A₂ D₂ := by
  rw [blockDiagMat_eq, blockDiagMat_eq, blockDiagMat_eq]
  have hfb :
      Matrix.fromBlocks A₁ (0 : Matrix (Fin m) (Fin n) R) (0 : Matrix (Fin n) (Fin m) R) D₁ *
        Matrix.fromBlocks A₂ (0 : Matrix (Fin m) (Fin n) R) (0 : Matrix (Fin n) (Fin m) R) D₂ =
      Matrix.fromBlocks (A₁ * A₂) 0 0 (D₁ * D₂) := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [← hfb]
  exact map_mul (Matrix.reindexAlgEquiv R R finSumFinEquiv) _ _
/-- Block-diagonal matrix powers distribute across the two diagonal blocks. -/
theorem blockDiagMat_pow {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ, (blockDiagMat A D) ^ k = blockDiagMat (A ^ k) (D ^ k)
  | 0 => by rw [pow_zero, pow_zero, pow_zero, blockDiagMat_one_eq]
  | k + 1 => by rw [pow_succ, pow_succ, pow_succ, blockDiagMat_pow A D k, blockDiagMat_mul_eq]
private lemma blockDiagMat_smul_eq {m n : ℕ} {R : Type*} [CommRing R]
    (c : R) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    c • blockDiagMat A D = blockDiagMat (c • A) (c • D) := by
  ext i j
  rw [blockDiagMat_eq, blockDiagMat_eq]
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (finSumFinEquiv.symm i).casesOn
    (fun _ ↦ (finSumFinEquiv.symm j).casesOn (fun _ ↦ rfl) (fun _ ↦ smul_zero c))
    (fun _ ↦ (finSumFinEquiv.symm j).casesOn (fun _ ↦ smul_zero c) (fun _ ↦ rfl))
private lemma blockDiagMat_isUpperTriangular {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin m) R} {D : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hD : D.IsUpperTriangular) :
    (blockDiagMat A D).IsUpperTriangular := by
  intro i j hji
  have hji_nat : (j : ℕ) < (i : ℕ) := hji
  rw [blockDiagMat_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi := finSumFinEquiv.apply_symm_apply i
  have hj := finSumFinEquiv.apply_symm_apply j
  rcases hsx : finSumFinEquiv.symm i with a | a
  · rcases hsy : finSumFinEquiv.symm j with b | b
    · have hlt : (Fin.castAdd n b : ℕ) < (Fin.castAdd n a : ℕ) := by
        rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left, ← hsx, ← hsy, hi, hj]
        exact hji_nat
      simp only [Fin.val_castAdd] at hlt
      exact hA (Fin.lt_def.mpr hlt)
    · exfalso
      have hlt : (Fin.natAdd m b : ℕ) < (Fin.castAdd n a : ℕ) := by
        rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_left, ← hsx, ← hsy, hi, hj]
        exact hji_nat
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
      have ha := a.isLt
      omega
  · rcases hsy : finSumFinEquiv.symm j with b | b
    · rfl
    · have hlt : (Fin.natAdd m b : ℕ) < (Fin.natAdd m a : ℕ) := by
        rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right, ← hsx, ← hsy, hi, hj]
        exact hji_nat
      simp only [Fin.val_natAdd] at hlt
      exact hD (Fin.lt_def.mpr (Nat.add_lt_add_iff_left.mp hlt))
private lemma frobDiagPart_blockDiagMat {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    frobDiagPart (blockDiagMat A D) = blockDiagMat (frobDiagPart A) (frobDiagPart D) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [diagPart_apply_self, blockDiagMat_eq, blockDiagMat_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (finSumFinEquiv.symm i).casesOn
      (fun _ ↦ by simp only [Matrix.fromBlocks_apply₁₁, diagPart_apply_self])
      (fun _ ↦ by simp only [Matrix.fromBlocks_apply₂₂, diagPart_apply_self])
  · rw [diagPart_apply_of_ne _ hij]
    have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
      fun heq ↦ hij (finSumFinEquiv.symm.injective heq)
    rw [blockDiagMat_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hi : finSumFinEquiv.symm i with a | a
    · rcases hj : finSumFinEquiv.symm j with b | b
      · exact (diagPart_apply_of_ne A fun h ↦ hne (by rw [hi, hj, h])).symm
      · rfl
    · rcases hj : finSumFinEquiv.symm j with b | b
      · rfl
      · exact (diagPart_apply_of_ne D fun h ↦ hne (by rw [hi, hj, h])).symm
/-- Characteristic polynomial, determinant, and matrix rank of `blockDiagMat A D` over a field. -/
theorem blockDiagMat_charpoly_det_rank {m n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (D : Matrix (Fin n) (Fin n) K) :
    (blockDiagMat A D).charpoly = A.charpoly * D.charpoly ∧ (blockDiagMat A D).det = A.det * D.det ∧
      (blockDiagMat A D).rank = A.rank + D.rank := by
  have hcp : (blockDiagMat A D).charpoly = A.charpoly * D.charpoly := by
    rw [blockDiagMat_eq, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hdet : (blockDiagMat A D).det = A.det * D.det := by
    rw [blockDiagMat_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  refine ⟨hcp, hdet, ?_⟩
  let e : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) := LinearEquiv.mk
    (LinearMap.mk ⟨fun p k ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm k), fun p q ↦ funext fun k ↦ by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      exact (finSumFinEquiv.symm k).casesOn (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
      fun c p ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        exact (finSumFinEquiv.symm k).casesOn (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun v ↦ (fun i ↦ v (finSumFinEquiv (Sum.inl i)), fun j ↦ v (finSumFinEquiv (Sum.inr j))))
    (fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
    (fun v ↦ funext fun k ↦ by
      have h : ∀ s : Fin m ⊕ Fin n, Sum.elim (fun i ↦ v (finSumFinEquiv (Sum.inl i)))
          (fun j ↦ v (finSumFinEquiv (Sum.inr j))) s = v (finSumFinEquiv s) :=
        fun s ↦ s.casesOn (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact (h _).trans (congrArg v (finSumFinEquiv.apply_symm_apply k)))
  have hmul (p : (Fin m → K) × (Fin n → K)) :
      Matrix.toLin' (blockDiagMat A D) (e p) = e (Matrix.toLin' A p.1, Matrix.toLin' D p.2) := by
    ext k
    rw [blockDiagMat_eq]
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type]
    rcases hs : finSumFinEquiv.symm k with _ | _
    · simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs, Sum.elim_inl,
          Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
      rfl
    · simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs, Sum.elim_inr,
          Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add]
      rfl
  have hpre {y : Fin (m + n) → K} (hy : y ∈ LinearMap.range (Matrix.toLin' (blockDiagMat A D))) :
      (e.symm y).1 ∈ LinearMap.range (Matrix.toLin' A) ∧
        (e.symm y).2 ∈ LinearMap.range (Matrix.toLin' D) := by
    rcases hy with ⟨v, hv⟩
    have h1 : (Matrix.toLin' A (e.symm v).1, Matrix.toLin' D (e.symm v).2) = e.symm y :=
      e.injective (by rw [← hmul (e.symm v), e.apply_symm_apply, hv, e.apply_symm_apply])
    exact ⟨⟨(e.symm v).1, congrArg Prod.fst h1⟩, ⟨(e.symm v).2, congrArg Prod.snd h1⟩⟩
  let rangeEquiv : (LinearMap.range (Matrix.toLin' A) × LinearMap.range (Matrix.toLin' D)) ≃ₗ[K]
      LinearMap.range (Matrix.toLin' (blockDiagMat A D)) := LinearEquiv.mk
    (LinearMap.mk ⟨fun q ↦ ⟨e (q.1.1, q.2.1), by
        rcases q.1.2, q.2.2 with ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
        exact ⟨e (u, w), by rw [hmul, hu, hw]⟩⟩,
      fun q₁ q₂ ↦ Subtype.ext (map_add e (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1))⟩
      fun c q ↦ Subtype.ext (map_smul e c (q.1.1, q.2.1)))
    (fun y ↦ (⟨(e.symm y.1).1, (hpre y.2).1⟩, ⟨(e.symm y.1).2, (hpre y.2).2⟩))
    (fun _ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
    (fun _ ↦ Subtype.ext (by simp))
  change Module.finrank K (LinearMap.range (Matrix.toLin' (blockDiagMat A D))) = _
  rw [← rangeEquiv.finrank_eq, Module.finrank_prod]
  rfl
/-- Direct-sum block combination of two `TriangularFrobWD` models sharing `normScalar`. -/
noncomputable def blockSumTriangularWD {m n : ℕ} {K : Type*} [Field K]
    (T₁ : TriangularFrobWD m K) (T₂ : TriangularFrobWD n K)
    (hq : T₁.normScalar = T₂.normScalar) : TriangularFrobWD (m + n) K :=
  ⟨blockDiagMat T₁.frobMat T₂.frobMat, blockDiagMat T₁.monodromyMat T₂.monodromyMat, T₁.normScalar,
    by exact blockDiagMat_isUpperTriangular T₁.isUpperTriangular_frob T₂.isUpperTriangular_frob, by
      rw [Matrix.isUnit_iff_isUnit_det, (blockDiagMat_charpoly_det_rank _ _).2.1]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp T₁.isUnit_frob).mul
        ((Matrix.isUnit_iff_isUnit_det _).mp T₂.isUnit_frob), by
      change frobDiagPart (blockDiagMat _ _) * _ = _ * frobDiagPart (blockDiagMat _ _)
      rw [frobDiagPart_blockDiagMat, ← blockDiagMat_mul_eq, ← blockDiagMat_mul_eq,
        T₁.commute_diagPart.eq, T₂.commute_diagPart.eq], by
      rcases T₁.isNilpotent_monodromy, T₂.isNilpotent_monodromy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a + b, by rw [blockDiagMat_pow, pow_add, ha, zero_mul, add_comm a b, pow_add, hb,
        zero_mul, blockDiagMat_zero]⟩, by
      rw [← blockDiagMat_mul_eq, ← blockDiagMat_mul_eq, blockDiagMat_smul_eq,
        T₁.frob_monodromy_comm, hq, T₂.frob_monodromy_comm]⟩
/-- Zero-dimensional `TriangularFrobWD 0 K` at norm scalar `q : K`. -/
def emptyTriangularWD {K : Type*} [Field K] (q : K) : TriangularFrobWD 0 K :=
  ⟨1, 0, q, fun i ↦ Fin.elim0 i, isUnit_one, Commute.one_right _, IsNilpotent.zero, by simp⟩
/-- Direct-sum segment dimension `∑ Δ, Δ.segLen` defined by explicit structural recursion. -/
def segListDim {K : Type*} [Field K] : List (ZelevinskySegment K) → ℕ
  | [] => 0
  | Δ :: tail => Δ.segLen + segListDim tail
/-- Total segment-length dimension of a `LanglandsMultisegment`. -/
def multisegmentSegDim {K : Type*} [Field K] (M : LanglandsMultisegment K) : ℕ :=
  segListDim M.segments
/-- Recursive `TriangularFrobWD` realization of a segment list sharing norm `q`. -/
noncomputable def listSegmentWDAux {K : Type*} [Field K] (q : Kˣ) :
    (l : List (ZelevinskySegment K)) → (∀ Δ ∈ l, Δ.qNorm = q) →
      {T : TriangularFrobWD (segListDim l) K // T.normScalar = (q : K)}
  | [], _ => ⟨emptyTriangularWD (q : K), rfl⟩
  | Δ :: tail, hq =>
    let sub := listSegmentWDAux q tail fun Δ' hΔ' ↦ hq Δ' (List.mem_cons_of_mem Δ hΔ')
    have hhead : (segmentTriangularWD Δ).normScalar = (q : K) :=
      congrArg Units.val (hq Δ List.mem_cons_self)
    ⟨blockSumTriangularWD (segmentTriangularWD Δ) sub.1 (hhead.trans sub.2.symm), hhead⟩
/-- Canonical `multisegmentSegDim M`-dimensional `TriangularFrobWD` attached to `M`. -/
noncomputable def multisegmentMatrixWD {K : Type*} [Field K] (M : LanglandsMultisegment K) :
    TriangularFrobWD (multisegmentSegDim M) K :=
  (listSegmentWDAux M.qNorm M.segments M.same_qNorm).1
private lemma det_eq_of_charpoly_eq {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) {M : LanglandsMultisegment K}
    (hrank : M.rankN = n) (hcp : A.charpoly = M.satakeCharPoly) :
    A.det = (M.centralDet : K) := by
  have heval := congrArg (fun p : K[X] ↦ p.eval 0) hcp
  rw [← Polynomial.coeff_zero_eq_eval_zero, M.eval_zero_satakeCharPoly, hrank] at heval
  have hdet := Matrix.det_eq_sign_charpoly_coeff A
  rw [Fintype.card_fin, heval, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul] at hdet
  exact hdet
private lemma listSegmentWDAux_invariants {K : Type*} [Field K] (q : Kˣ) :
    ∀ (l : List (ZelevinskySegment K)) (hq : ∀ Δ ∈ l, Δ.qNorm = q) (_ : ∀ Δ ∈ l, Δ.cuspDim = 1),
      (l.map ZelevinskySegment.totalDim).sum = segListDim l ∧
        (listSegmentWDAux q l hq).1.frobMat.charpoly =
          (l.map ZelevinskySegment.segmentCharPoly).prod ∧
        ∀ k : ℕ, ((listSegmentWDAux q l hq).1.monodromyMat ^ k).rank =
          (l.map fun Δ ↦ Δ.monodromyPowerRank k).sum
  | [], _, _ =>
    ⟨rfl, by
      change (1 : Matrix (Fin 0) (Fin 0) K).charpoly = 1
      rw [Matrix.charpoly_one, Fintype.card_fin, pow_zero], fun k ↦ by
      change ((0 : Matrix (Fin 0) (Fin 0) K) ^ k).rank = 0
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [pow_zero, Matrix.rank_one, Fintype.card_fin]
      · rw [zero_pow (Nat.ne_of_gt hk), Matrix.rank_zero]⟩
  | Δ :: tail, hq, hc => by
    rcases listSegmentWDAux_invariants q tail (fun Δ' hΔ' ↦ hq Δ' (List.mem_cons_of_mem Δ hΔ'))
      (fun Δ' hΔ' ↦ hc Δ' (List.mem_cons_of_mem Δ hΔ')) with ⟨ih_d, ih_cp, ih_rk⟩
    have hc1 : Δ.cuspDim = 1 := hc Δ List.mem_cons_self
    let sub := listSegmentWDAux q tail fun Δ' hΔ' ↦ hq Δ' (List.mem_cons_of_mem Δ hΔ')
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · have htd : Δ.totalDim = Δ.cuspDim * Δ.segLen := rfl
      rw [List.map_cons, List.sum_cons, segListDim, htd, hc1, Nat.one_mul, ih_d]
    · change (blockDiagMat Δ.segmentFrobMatrix sub.1.frobMat).charpoly = _
      rw [(blockDiagMat_charpoly_det_rank _ _).1, Δ.charpoly_segmentFrobMatrix hc1, ih_cp,
          List.map_cons, List.prod_cons]
    · change ((blockDiagMat Δ.segmentMonodromyMatrix sub.1.monodromyMat) ^ k).rank = _
      rw [blockDiagMat_pow, (blockDiagMat_charpoly_det_rank _ _).2.2,
          Δ.rank_segmentMonodromyMatrix_pow_eq_monodromyPowerRank hc1 k, ih_rk k, List.map_cons,
          List.sum_cons]
/-- For any `cuspDim = 1` multisegment `M`, `multisegmentMatrixWD M` has dimension `M.rankN` and
realizes `M.satakeCharPoly`, `M.centralDet`, and `M.monodromyRank k` for every `k : ℕ`. -/
theorem multisegmentMatrixWD_invariants {K : Type*} [Field K] (M : LanglandsMultisegment K)
    (hcusp : ∀ Δ ∈ M.segments, Δ.cuspDim = 1) :
    M.rankN = multisegmentSegDim M ∧ (multisegmentMatrixWD M).normScalar = (M.qNorm : K) ∧
      (multisegmentMatrixWD M).frobMat.charpoly = M.satakeCharPoly ∧
      (multisegmentMatrixWD M).frobMat.det = (M.centralDet : K) ∧
      ∀ k : ℕ, ((multisegmentMatrixWD M).monodromyMat ^ k).rank = M.monodromyRank k := by
  rcases listSegmentWDAux_invariants M.qNorm M.segments M.same_qNorm hcusp with ⟨hdim, hcp, hrk⟩
  have hnorm : (multisegmentMatrixWD M).normScalar = (M.qNorm : K) :=
    (listSegmentWDAux M.qNorm M.segments M.same_qNorm).2
  have hcp' : (multisegmentMatrixWD M).frobMat.charpoly = M.satakeCharPoly := hcp
  exact ⟨hdim, hnorm, hcp', det_eq_of_charpoly_eq _ hdim hcp', hrk⟩
/-- Canonical `WeilDeligneRep` on `Fin n → K` attached to `TriangularFrobWD n K` with `q : Kˣ`. -/
noncomputable def triangularToWeilDeligneRep {n : ℕ} {K : Type*} [Field K]
    (T : TriangularFrobWD n K) (q : Kˣ) (hq : T.normScalar = (q : K)) :
    WeilDeligneRep (Multiplicative ℤ) K (Fin n → K) :=
  let uMat : (Matrix (Fin n) (Fin n) K)ˣ := T.isUnit_frob.unit
  let Φ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    linearEquivOfMatrixInv (uMat : Matrix (Fin n) (Fin n) K)
      ((uMat⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)
      (Units.inv_mul uMat) (Units.mul_inv uMat)
  weilDeligneOfFrobPair q Φ (Matrix.toLin' T.monodromyMat)
    (by
      rcases T.isNilpotent_monodromy with ⟨k, hk⟩
      exact ⟨k, by
        change (Matrix.toLinAlgEquiv' T.monodromyMat) ^ k = 0
        rw [← map_pow, hk, map_zero]⟩)
    (by
      have hu : (uMat : Matrix (Fin n) (Fin n) K) = T.frobMat := IsUnit.unit_spec T.isUnit_frob
      change (Matrix.toLin' (uMat : Matrix (Fin n) (Fin n) K)).comp
          (Matrix.toLin' T.monodromyMat) =
        (q : K) • ((Matrix.toLin' T.monodromyMat).comp
          (Matrix.toLin' (uMat : Matrix (Fin n) (Fin n) K)))
      rw [hu, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, T.frob_monodromy_comm, hq, map_smul])
/-- Canonical `WeilDeligneRep` realizing any `cuspDim = 1` `LanglandsMultisegment K`. -/
noncomputable def multisegmentWeilDeligneRep {K : Type*} [Field K] (M : LanglandsMultisegment K)
    (hcusp : ∀ Δ ∈ M.segments, Δ.cuspDim = 1) :
    WeilDeligneRep (Multiplicative ℤ) K (Fin (multisegmentSegDim M) → K) :=
  triangularToWeilDeligneRep (multisegmentMatrixWD M) M.qNorm
    (multisegmentMatrixWD_invariants M hcusp).2.1
/-- Local `ℓ ≠ p` Weil-Deligne invariant match between the Frobenius semisimplification of a
rank-`n` restriction `wdRestriction : TriangularFrobWD n K` and a `LanglandsMultisegment K`,
equating ambient rank, norm scalar, Satake characteristic polynomial, and all monodromy power ranks
(note that for `n ≥ 4`, these decoupled invariants do not by themselves fix the Weil-Deligne
isomorphism class). -/
structure LocalWeilDeligneMatch (n : ℕ) (K : Type*) [Field K] where
  /-- Underlying `n × n` local Frobenius-monodromy restriction `(Φ, N)` prior to F-semisimp. -/
  wdRestriction : TriangularFrobWD n K
  /-- Matched Bernstein-Zelevinsky local Langlands multisegment parameter. -/
  param : LanglandsMultisegment K
  /-- Ambient rank compatibility `param.rankN = n`. -/
  rank_eq : param.rankN = n
  /-- Local norm compatibility `wdRestriction.normScalar = param.qNorm`. -/
  norm_eq : wdRestriction.normScalar = (param.qNorm : K)
  /-- Satake characteristic polynomial match on the Frobenius semisimplification. -/
  satake_eq : wdRestriction.frobSemisimp.frobMat.charpoly = param.satakeCharPoly
  /-- Exact match of nilpotent monodromy power ranks `rank(N^k)` for all `k : ℕ`. -/
  monodromy_rank_eq :
    ∀ k : ℕ, (wdRestriction.frobSemisimp.monodromyMat ^ k).rank = param.monodromyRank k
/-- Frobenius-semisimplified `WeilDeligneRep` extracted from a `LocalWeilDeligneMatch`. -/
noncomputable def LocalWeilDeligneMatch.semisimpWeilDeligne {n : ℕ} {K : Type*} [Field K]
    (L : LocalWeilDeligneMatch n K) : WeilDeligneRep (Multiplicative ℤ) K (Fin n → K) :=
  triangularToWeilDeligneRep L.wdRestriction.frobSemisimp L.param.qNorm L.norm_eq
/-- Passing from `(Φ, N)` to its Frobenius semisimplification `(Φ^{ss}, N)` kills `frobUnip` while
preserving `satakeCharPoly`, `centralDet`, Frobenius trace, and every monodromy power rank
`rank(N^k)`. -/
theorem frobSemisimp_preserves_monodromy_and_satake {n : ℕ} {K : Type*} [Field K]
    (L : LocalWeilDeligneMatch n K) :
    L.wdRestriction.toJordanFrobeniusPair.frobSemisimp.frobUnip = 0 ∧
      L.wdRestriction.frobMat.charpoly = L.param.satakeCharPoly ∧
      L.wdRestriction.frobMat.det = (L.param.centralDet : K) ∧
      L.wdRestriction.frobSemisimp.frobMat.trace = L.wdRestriction.frobMat.trace ∧
      ∀ k : ℕ, (L.wdRestriction.monodromyMat ^ k).rank = L.param.monodromyRank k := by
  rcases L.wdRestriction.frobSemisimp_invariants with ⟨htr, _, hcp, hmon, _⟩
  have hraw_cp : L.wdRestriction.frobMat.charpoly = L.param.satakeCharPoly :=
    hcp.symm.trans L.satake_eq
  refine ⟨rfl, hraw_cp, det_eq_of_charpoly_eq L.wdRestriction.frobMat L.rank_eq hraw_cp, htr,
    fun k ↦ ?_⟩
  rw [← hmon]
  exact L.monodromy_rank_eq k
/-- Canonical `LocalWeilDeligneMatch` realized by a `cuspDim = 1` multisegment `M`. -/
noncomputable def multisegmentLocalWeilMatch {K : Type*} [Field K] (M : LanglandsMultisegment K)
    (hcusp : ∀ Δ ∈ M.segments, Δ.cuspDim = 1) : LocalWeilDeligneMatch (multisegmentSegDim M) K :=
  ⟨multisegmentMatrixWD M, M, (multisegmentMatrixWD_invariants M hcusp).1,
    (multisegmentMatrixWD_invariants M hcusp).2.1,
    (multisegmentMatrixWD M).frobSemisimp_invariants.2.2.1.trans
      (multisegmentMatrixWD_invariants M hcusp).2.2.1, fun k ↦ by
      rw [(multisegmentMatrixWD M).frobSemisimp_invariants.2.2.2.1]
      exact (multisegmentMatrixWD_invariants M hcusp).2.2.2.2 k⟩
/-- Rank-2 unipotent Frobenius shear family packaged as a `LocalWeilDeligneMatch`. -/
def unipotentShearLocalMatch (K : Type*) [Field K] (q : Kˣ) (u : K) :
    LocalWeilDeligneMatch 2 K :=
  ⟨unipotentShearTriangular K (q : K) u, principalSeries q [1, 1], rfl, rfl, by
    rw [(unipotentShearTriangular K (q : K) u).frobSemisimp_invariants.2.2.1]
    change (Matrix.of ![![(1 : K), u], ![0, 1]]).charpoly =
      (principalSeries q [1, 1]).satakeCharPoly
    rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_fin_two 1 u 1), Fin.prod_univ_two,
        (invariants_principalSeries q [1, 1]).2.2.2.1]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, List.map, List.prod_cons,
        List.prod_nil, Units.val_one, mul_one], fun k ↦ by
    rw [(unipotentShearTriangular K (q : K) u).frobSemisimp_invariants.2.2.2.1]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, Matrix.rank_one, Fintype.card_fin,
          LanglandsMultisegment.monodromyRank_zero]
      rfl
    · rw [show (unipotentShearTriangular K (q : K) u).monodromyMat ^ k = 0 from
          zero_pow (Nat.ne_of_gt hk), Matrix.rank_zero,
        ((principalSeries q [1, 1]).isUnramified_iff_forall_monodromyRank_eq_zero.mp
          (invariants_principalSeries q [1, 1]).2.1) k hk]⟩
private lemma steinbergTriangular_monodromy_rank_one (K : Type*) [Field K] (q : Kˣ) :
    (steinbergTriangular K q).monodromyMat.rank = 1 := by
  let N := (steinbergTriangular K q).monodromyMat
  let e₁ : Fin 2 → K := Pi.single 1 (1 : K)
  have hr0 : N.row 0 = e₁ := funext (Fin.cases rfl (Fin.cases rfl (fun k ↦ k.elim0)))
  have hr1 : N.row 1 = 0 := funext (Fin.cases rfl (Fin.cases rfl (fun k ↦ k.elim0)))
  rw [Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span K (Set.range N.row) = Submodule.span K {e₁} :=
    le_antisymm
      (Submodule.span_le.mpr fun _ ⟨i, hEq⟩ ↦ by
        subst hEq
        exact Fin.cases (hr0.symm ▸ Submodule.subset_span rfl)
          (Fin.cases (hr1.symm ▸ zero_mem _) (fun k ↦ k.elim0)) i)
      (Submodule.span_le.mpr fun _ hEq ↦ by
        rw [Set.mem_singleton_iff.mp hEq, ← hr0]
        exact Submodule.subset_span ⟨0, rfl⟩)
  rw [hspan]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 := congrFun h0 1
  simp only [e₁, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1
private lemma generalizedSteinberg_two_satake {K : Type*} [Field K] (q α : Kˣ) :
    (generalizedSteinberg q α 2 (by decide)).satakeCharPoly =
      (Polynomial.X - Polynomial.C (α : K)) *
        (Polynomial.X - Polynomial.C ((α * q : Kˣ) : K)) := by
  let Δ := steinbergSegment q α 2 (by decide)
  have h1 : (generalizedSteinberg q α 2 (by decide)).satakeCharPoly = Δ.segmentCharPoly * 1 := rfl
  have hc : Δ.cuspDim = 1 := rfl
  have hs : Δ.segLen = 2 := rfl
  have hb : Δ.baseEigen = α := rfl
  have hq : Δ.qNorm = q := rfl
  rw [h1, mul_one, ZelevinskySegment.segmentCharPoly_eq_prod_range, hc, hs, hb, hq]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, mul_one]
/-- Classical rank-2 Steinberg representation packaged as a `LocalWeilDeligneMatch`. -/
noncomputable def steinbergRankTwoLocalMatch (K : Type*) [Field K] (q : Kˣ) :
    LocalWeilDeligneMatch 2 K :=
  ⟨steinbergTriangular K q, generalizedSteinberg q 1 2 (by decide), rfl, rfl, by
    rw [(steinbergTriangular K q).frobSemisimp_invariants.2.2.1]
    change (Matrix.of ![![(q : K), 0], ![0, 1]]).charpoly =
      (generalizedSteinberg q 1 2 (by decide)).satakeCharPoly
    rw [Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_fin_two (q : K) 0 1),
        Fin.prod_univ_two, generalizedSteinberg_two_satake]
    simp only [one_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]
    ring, fun k ↦ by
    rw [(steinbergTriangular K q).frobSemisimp_invariants.2.2.2.1,
        (monodromyRank_generalizedSteinberg q 1 2 (by decide) k).2]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Matrix.rank_one, Fintype.card_fin, Nat.sub_zero]
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [pow_one]
        exact steinbergTriangular_monodromy_rank_one K q
      · have hk2 : 2 ≤ k := by omega
        have hsq : (steinbergTriangular K q).monodromyMat ^ 2 = 0 :=
          pow_eq_zero_of_isUpperTriangular_diag_zero (isUpperTriangular_fin_two 0 1 0)
            (Fin.cases rfl (Fin.cases rfl fun m ↦ m.elim0))
        rw [Nat.sub_eq_zero_of_le hk2, (Nat.sub_add_cancel hk2).symm, pow_add, hsq, mul_zero,
          Matrix.rank_zero]⟩

end WeilDeligneMultisegmentMatch

/-! ### 2. Caraiani Monodromy-Weight Purity Rigidity and Multisegment Recovery -/
section CaraianiPurityMatch

/-- Frobenius characteristic polynomials and power traces leave unramified `[1] ⊞ [q]` and
Steinberg `[1, q]` indistinguishable, while their monodromy ranks (`0` vs `1`) and multisegments
disagree. -/
theorem frob_trace_alone_ambiguous_at_ramified_place (K : Type*) [Field K] (q : Kˣ) :
    (unramifiedPrincipalTriangular K q).frobMat.charpoly =
        (steinbergTriangular K q).frobMat.charpoly ∧
      (∀ m : ℕ, Matrix.trace ((unramifiedPrincipalTriangular K q).frobMat ^ m) =
        Matrix.trace ((steinbergTriangular K q).frobMat ^ m)) ∧
      (principalSeries q [1, q]).satakeCharPoly =
        (generalizedSteinberg q 1 2 (by decide)).satakeCharPoly ∧
      (unramifiedPrincipalTriangular K q).monodromyMat.rank = 0 ∧
      (steinbergTriangular K q).monodromyMat.rank = 1 ∧
      ¬ LanglandsMultisegment.ParamEquiv (principalSeries q [1, q])
        (generalizedSteinberg q 1 2 (by decide)) := by
  have hsat := same_satake_poly_distinct_multisegments q 1
  rw [one_mul] at hsat
  exact ⟨rfl, fun _ ↦ rfl, hsat.1, Matrix.rank_zero,
    steinbergTriangular_monodromy_rank_one K q, hsat.2.2.2.2⟩
/-- Every `PureJordanDecomposition` satisfies `IsFrobeniusMonodromyPair S Φ N` and has ambient
dimension `∑ b, D.blockLen b`. -/
theorem isFrobeniusMonodromyPair_and_finrank_of_pure
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) :
    IsFrobeniusMonodromyPair S Φ N ∧
      Module.finrank K V = ∑ b : Fin D.numBlocks, D.blockLen b := by
  have hdim : Module.finrank K V = ∑ b : Fin D.numBlocks, D.blockLen b := by
    have h0 := D.finrank_range_pow 0
    have hr0 : LinearMap.range (N ^ 0) = ⊤ := LinearMap.range_id
    rw [hr0, finrank_top] at h0
    simpa only [Nat.sub_zero] using h0
  refine ⟨LinearMap.ext fun v ↦ D.basisEquiv.symm.injective (funext fun b ↦ funext fun j ↦ ?_),
    hdim⟩
  let f := D.basisEquiv.symm v
  have hv : v = D.basisEquiv f := (D.basisEquiv.apply_symm_apply v).symm
  change D.basisEquiv.symm (Φ (N v)) b j = D.basisEquiv.symm ((S.qUnit : K) • N (Φ v)) b j
  rw [(D.basisEquiv.apply_symm_apply (N v)).symm, D.intertwine_frobenius _ b j]
  have hNv_coord : D.basisEquiv.symm (N v) b = monodromyJordanShift K (D.blockLen b) (f b) := by
    conv_lhs => rw [hv]
    exact D.intertwine_monodromy f b
  rw [hNv_coord, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hΦv_coord : D.basisEquiv.symm (N (Φ v)) b =
      monodromyJordanShift K (D.blockLen b) (D.basisEquiv.symm (Φ v) b) := by
    conv_lhs => rw [(D.basisEquiv.apply_symm_apply (Φ v)).symm]
    exact D.intertwine_monodromy (D.basisEquiv.symm (Φ v)) b
  rw [hΦv_coord]
  change ((S.qUnit ^ (D.blockLen b - 1 - (j : ℕ)) * D.topEigenvalue b : Kˣ) : K) *
      (if h : (j : ℕ) + 1 < D.blockLen b then f b ⟨(j : ℕ) + 1, h⟩ else 0) =
    (S.qUnit : K) * (if h : (j : ℕ) + 1 < D.blockLen b then
      D.basisEquiv.symm (Φ v) b ⟨(j : ℕ) + 1, h⟩ else 0)
  by_cases h : (j : ℕ) + 1 < D.blockLen b
  · simp only [h, ↓reduceDIte]
    have hΦ_step : D.basisEquiv.symm (Φ v) b ⟨(j : ℕ) + 1, h⟩ =
        ((S.qUnit ^ (D.blockLen b - 1 - ((j : ℕ) + 1)) * D.topEigenvalue b : Kˣ) : K) *
          f b ⟨(j : ℕ) + 1, h⟩ := by
      conv_lhs => rw [hv]
      exact D.intertwine_frobenius f b ⟨(j : ℕ) + 1, h⟩
    have hexp : D.blockLen b - 1 - (j : ℕ) = (D.blockLen b - 1 - ((j : ℕ) + 1)) + 1 := by omega
    rw [hΦ_step, hexp, pow_succ']
    push_cast
    ring
  · simp only [h, ↓reduceDIte, mul_zero]
/-- Canonical rank-1 cuspidal `LanglandsMultisegment K` extracted from `D`. -/
def toLanglandsMultisegment {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ}
    (D : PureJordanDecomposition K V S Φ N w) : LanglandsMultisegment K :=
  ⟨S.qUnit, (List.finRange D.numBlocks).map fun b ↦
    steinbergSegment S.qUnit (D.topEigenvalue b) (D.blockLen b) (D.blockLen_pos b), fun _ hΔ ↦ by
    rcases List.mem_map.mp hΔ with ⟨_, _, rfl⟩
    rfl⟩
@[scoped simp]
theorem toLanglandsMultisegment_qNorm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) :
    (toLanglandsMultisegment D).qNorm = S.qUnit := rfl
/-- `toLanglandsMultisegment D` has `cuspDim = 1` on every segment, matches `Module.finrank K V`,
matches `finrank (range (N^k))` at every power `k`, and counts blocks of length `m` via `countP`. -/
theorem toLanglandsMultisegment_invariants {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) :
    (∀ Δ ∈ (toLanglandsMultisegment D).segments, Δ.cuspDim = 1) ∧
      (toLanglandsMultisegment D).rankN = Module.finrank K V ∧
      (∀ k : ℕ, (toLanglandsMultisegment D).monodromyRank k =
        Module.finrank K (LinearMap.range (N ^ k))) ∧
      ∀ m : ℕ, (toLanglandsMultisegment D).segments.countP (fun Δ ↦ Δ.segLen == m) =
        Fintype.card {b : Fin D.numBlocks // D.blockLen b = m} := by
  have hcusp : ∀ Δ ∈ (toLanglandsMultisegment D).segments, Δ.cuspDim = 1 := by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨_, _, rfl⟩
    rfl
  have hsum_finRange (g : Fin D.numBlocks → ℕ) :
      ((List.finRange D.numBlocks).map g).sum = ∑ b : Fin D.numBlocks, g b := by
    rw [← Fin.sum_univ_def]
  have hrankN : (toLanglandsMultisegment D).rankN = Module.finrank K V := by
    change (((List.finRange D.numBlocks).map fun b ↦
      steinbergSegment S.qUnit (D.topEigenvalue b) (D.blockLen b) (D.blockLen_pos b)).map
      ZelevinskySegment.totalDim).sum = Module.finrank K V
    rw [List.map_map, (isFrobeniusMonodromyPair_and_finrank_of_pure D).2,
      show (ZelevinskySegment.totalDim ∘ fun b : Fin D.numBlocks ↦
        steinbergSegment S.qUnit (D.topEigenvalue b) (D.blockLen b) (D.blockLen_pos b)) =
        D.blockLen from funext fun b ↦ Nat.one_mul (D.blockLen b)]
    exact hsum_finRange D.blockLen
  have hmon (k : ℕ) : (toLanglandsMultisegment D).monodromyRank k =
      Module.finrank K (LinearMap.range (N ^ k)) := by
    change (((List.finRange D.numBlocks).map fun b ↦
      steinbergSegment S.qUnit (D.topEigenvalue b) (D.blockLen b) (D.blockLen_pos b)).map
      fun Δ ↦ Δ.monodromyPowerRank k).sum = Module.finrank K (LinearMap.range (N ^ k))
    rw [List.map_map, D.finrank_range_pow k,
      show ((fun Δ : ZelevinskySegment K ↦ Δ.monodromyPowerRank k) ∘ fun b : Fin D.numBlocks ↦
          steinbergSegment S.qUnit (D.topEigenvalue b) (D.blockLen b) (D.blockLen_pos b)) =
        fun b ↦ D.blockLen b - k from funext fun b ↦ Nat.one_mul (D.blockLen b - k)]
    exact hsum_finRange fun b ↦ D.blockLen b - k
  refine ⟨hcusp, hrankN, hmon, fun m ↦ ?_⟩
  unfold toLanglandsMultisegment
  rw [List.countP_map]
  change (List.finRange D.numBlocks).countP (fun b ↦ D.blockLen b == m) =
    Fintype.card {b : Fin D.numBlocks // D.blockLen b = m}
  rw [Fintype.card_subtype, List.countP_eq_length_filter]
  have hval : ((Finset.univ : Finset (Fin D.numBlocks)).filter (fun b ↦ D.blockLen b = m)).val =
      Multiset.ofList ((List.finRange D.numBlocks).filter (fun b ↦ D.blockLen b == m)) :=
    (Multiset.Nodup.ext (Finset.nodup _)
      (Multiset.coe_nodup.mpr ((List.nodup_finRange D.numBlocks).filter _))).mpr fun b ↦ by
      simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_coe,
          List.mem_filter, List.mem_finRange, beq_iff_eq]
  exact (congrArg Multiset.card hval).symm
/-- Under weight-`w` Caraiani purity, equal Frobenius weight-space dimensions force identical
monodromy power ranks and compute every segment multiplicity `countP (segLen == r + 1)`. -/
theorem caraiani_purity_forces_exact_monodromy_ranks
    {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {S : WeilWeightScale K} {Φ₁ N₁ : V₁ →ₗ[K] V₁} {Φ₂ N₂ : V₂ →ₗ[K] V₂} {w : ℤ}
    (D₁ : PureJordanDecomposition K V₁ S Φ₁ N₁ w) (D₂ : PureJordanDecomposition K V₂ S Φ₂ N₂ w)
    (hsame : ∀ u : ℤ,
      Module.finrank K (weightSubspace S Φ₁ u) = Module.finrank K (weightSubspace S Φ₂ u)) :
    (∀ k : ℕ, Module.finrank K (LinearMap.range (N₁ ^ k)) =
        Module.finrank K (LinearMap.range (N₂ ^ k))) ∧
      (∀ k : ℕ, (toLanglandsMultisegment D₁).monodromyRank k =
        (toLanglandsMultisegment D₂).monodromyRank k) ∧
      ∀ r : ℕ, (toLanglandsMultisegment D₁).segments.countP (fun Δ ↦ Δ.segLen == r + 1) =
        Module.finrank K (weightSubspace S Φ₁ (w + (r : ℤ))) -
          Module.finrank K (weightSubspace S Φ₁ (w + (r : ℤ) + 2)) := by
  rcases caraiani_monodromy_rank_from_weights D₁ D₂ hsame with ⟨hstep, _, hrk⟩
  refine ⟨hrk, fun k ↦ ?_, fun r ↦ ?_⟩
  · rw [(toLanglandsMultisegment_invariants D₁).2.2.1 k,
        (toLanglandsMultisegment_invariants D₂).2.2.1 k, hrk k]
  · rw [(toLanglandsMultisegment_invariants D₁).2.2.2 (r + 1), ← hstep r]
/-- When `(Φ, N)` carries a weight-`w` `PureJordanDecomposition`, any two `cuspDim = 1`
`LanglandsMultisegment` parameters matching ambient rank and nilpotent monodromy power ranks have
identical segment-length multiplicities pinned by Frobenius weights (following Caraiani 2012). -/
theorem caraiani_purity_uniquely_pins_multisegment
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w)
    {M₁ M₂ : LanglandsMultisegment K} (hc₁ : ∀ Δ ∈ M₁.segments, Δ.cuspDim = 1)
    (hc₂ : ∀ Δ ∈ M₂.segments, Δ.cuspDim = 1) (hr₁ : M₁.rankN = Module.finrank K V)
    (hr₂ : M₂.rankN = Module.finrank K V)
    (hm₁ : ∀ k : ℕ, 1 ≤ k → M₁.monodromyRank k = Module.finrank K (LinearMap.range (N ^ k)))
    (hm₂ : ∀ k : ℕ, 1 ≤ k → M₂.monodromyRank k = Module.finrank K (LinearMap.range (N ^ k))) :
    (∀ m : ℕ, M₁.segments.countP (fun Δ ↦ Δ.segLen == m) =
        M₂.segments.countP (fun Δ ↦ Δ.segLen == m)) ∧
      ∀ r : ℕ, M₁.segments.countP (fun Δ ↦ Δ.segLen == r + 1) =
        Module.finrank K (weightSubspace S Φ (w + (r : ℤ))) -
          Module.finrank K (weightSubspace S Φ (w + (r : ℤ) + 2)) := by
  have hfull₁₂ (j : ℕ) : M₁.monodromyRank j = M₂.monodromyRank j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [M₁.monodromyRank_zero, M₂.monodromyRank_zero, hr₁, hr₂]
    · exact (hm₁ j hj).trans (hm₂ j hj).symm
  refine ⟨LanglandsMultisegment.countP_segLen_eq_of_monodromyRank_eq hc₁ hc₂ hfull₁₂, fun r ↦ ?_⟩
  rcases toLanglandsMultisegment_invariants D with ⟨hcD, hrD, hmD, hcntD⟩
  have hfull₁D (j : ℕ) : M₁.monodromyRank j = (toLanglandsMultisegment D).monodromyRank j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [M₁.monodromyRank_zero, (toLanglandsMultisegment D).monodromyRank_zero, hr₁, hrD]
    · exact (hm₁ j hj).trans (hmD j).symm
  rw [LanglandsMultisegment.countP_segLen_eq_of_monodromyRank_eq hc₁ hcD hfull₁D (r + 1),
      hcntD (r + 1), ← D.finrank_weightSubspace_sub_step_two r]
/-- Under weight-`w` Caraiani purity, `(toLanglandsMultisegment D).IsUnramifiedParam` holds iff
`weightSubspace S Φ w = ⊤`, iff `N = 0`. -/
theorem unramified_langlands_iff_zero_monodromy_under_purity
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : WeilWeightScale K} {Φ N : V →ₗ[K] V} {w : ℤ} (D : PureJordanDecomposition K V S Φ N w) :
    ((toLanglandsMultisegment D).IsUnramifiedParam ↔ weightSubspace S Φ w = ⊤) ∧
      (weightSubspace S Φ w = ⊤ ↔ N = 0) := by
  have : FiniteDimensional K V := Module.Finite.equiv D.basisEquiv
  have hw_iff_N : weightSubspace S Φ w = ⊤ ↔ N = 0 := by
    refine ⟨fun hspan ↦ equal_eigenweights_force_zero_monodromy S w hspan
        (isFrobeniusMonodromyPair_and_finrank_of_pure D).1, fun hN0 ↦ ?_⟩
    have hpow1 := D.finrank_range_pow 1
    have hr0 : LinearMap.range (N ^ 1) = ⊥ := by rw [pow_one, hN0, LinearMap.range_zero]
    rw [hr0, finrank_bot] at hpow1
    have hbl1 (b : Fin D.numBlocks) : D.blockLen b = 1 := by
      have hb0 := (Finset.sum_eq_zero_iff.mp hpow1.symm) b (Finset.mem_univ b)
      have hpos := D.blockLen_pos b
      omega
    apply Submodule.eq_top_of_finrank_eq
    rw [D.finrank_weightSubspace w, (isFrobeniusMonodromyPair_and_finrank_of_pure D).2]
    let eAll : {p : (b : Fin D.numBlocks) × Fin (D.blockLen b) //
        w + ((D.blockLen p.1 : ℤ) - 1) - 2 * (p.2 : ℤ) = w} ≃
        ((b : Fin D.numBlocks) × Fin (D.blockLen b)) :=
      ⟨Subtype.val, fun p ↦ ⟨p, by
        let jn : ℕ := p.2.val
        have hj : jn < D.blockLen p.1 := p.2.isLt
        rw [hbl1 p.1] at hj
        have hj0 : jn = 0 := by omega
        change w + ((D.blockLen p.1 : ℤ) - 1) - 2 * (jn : ℤ) = w
        rw [hbl1 p.1, hj0]
        omega⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eAll, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  refine ⟨?_, hw_iff_N⟩
  rw [LanglandsMultisegment.isUnramified_iff_monodromyRank_one_eq_zero,
      (toLanglandsMultisegment_invariants D).2.2.1 1, pow_one, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot, hw_iff_N]
/-- When the Frobenius semisimplification of `L : LocalWeilDeligneMatch n K` carries a weight-`w`
`PureJordanDecomposition` and `L.param` has `cuspDim = 1`, the raw local Satake polynomial, every
segment-length multiplicity, and the unramified criterion `monodromyMat = 0` are determined. -/
theorem caraiani_monodromy_purity_determines_langlands {n : ℕ} {K : Type*} [Field K]
    (L : LocalWeilDeligneMatch n K) (hcusp : ∀ Δ ∈ L.param.segments, Δ.cuspDim = 1)
    {S : WeilWeightScale K} {w : ℤ} (D : PureJordanDecomposition K (Fin n → K) S
      (Matrix.toLin' L.wdRestriction.frobSemisimp.frobMat)
      (Matrix.toLin' L.wdRestriction.frobSemisimp.monodromyMat) w) :
    L.wdRestriction.frobMat.charpoly = L.param.satakeCharPoly ∧
      (∀ r : ℕ, L.param.segments.countP (fun Δ ↦ Δ.segLen == r + 1) =
        Module.finrank K (weightSubspace S
            (Matrix.toLin' L.wdRestriction.frobSemisimp.frobMat) (w + (r : ℤ))) -
          Module.finrank K (weightSubspace S
            (Matrix.toLin' L.wdRestriction.frobSemisimp.frobMat) (w + (r : ℤ) + 2))) ∧
      (L.param.IsUnramifiedParam ↔ L.wdRestriction.monodromyMat = 0) := by
  have hfin : Module.finrank K (Fin n → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hpow_rk (k : ℕ) (_ : 1 ≤ k) : L.param.monodromyRank k = Module.finrank K (LinearMap.range
        ((Matrix.toLin' L.wdRestriction.frobSemisimp.monodromyMat) ^ k)) := by
    rw [← L.monodromy_rank_eq k,
      show (Matrix.toLin' L.wdRestriction.frobSemisimp.monodromyMat) ^ k =
        Matrix.toLin' (L.wdRestriction.frobSemisimp.monodromyMat ^ k) from
        (map_pow Matrix.toLinAlgEquiv' L.wdRestriction.frobSemisimp.monodromyMat k).symm]
    rfl
  have hpin := (caraiani_purity_uniquely_pins_multisegment D hcusp hcusp
    (L.rank_eq.trans hfin.symm) (L.rank_eq.trans hfin.symm) hpow_rk hpow_rk).2
  refine ⟨(frobSemisimp_preserves_monodromy_and_satake L).2.1, hpin, ?_⟩
  rw [LanglandsMultisegment.isUnramified_iff_monodromyRank_one_eq_zero,
      ← (frobSemisimp_preserves_monodromy_and_satake L).2.2.2.2 1, pow_one]
  change Module.finrank K (LinearMap.range (Matrix.toLin' L.wdRestriction.monodromyMat)) = 0 ↔
    L.wdRestriction.monodromyMat = 0
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h0 ↦ Matrix.toLin'.injective (h0.trans (map_zero Matrix.toLin').symm),
    fun h0 ↦ by rw [h0, map_zero]⟩

end CaraianiPurityMatch

/-! ### 3. Crystalline and Semistable Fontaine Compatibility at `ℓ = p` -/
section LocalPAdicHodgeCompatibility

/-- Canonical dominant algebraic `CohomologicalWeight n` induced by `W : PolarizedWeights n`. -/
def toCohomologicalWeight {n : ℕ} (W : PolarizedWeights n) : CohomologicalWeight n :=
  ⟨W.weight, W.antitone⟩
@[scoped simp]
theorem toCohomologicalWeight_highest {n : ℕ} (W : PolarizedWeights n) :
    (toCohomologicalWeight W).highest = W.weight := rfl
@[scoped simp]
theorem rhoShiftedHT_toCohomologicalWeight {n : ℕ} (W : PolarizedWeights n) :
    rhoShiftedHT (toCohomologicalWeight W) = W.htWeight := funext fun _ ↦ rfl
/-- Canonical weakly admissible crystalline `FontainePhiNModule K (Fin n → K)` for `W`. -/
noncomputable def polarizedOrdinaryCrystalline (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (W : PolarizedWeights n) :
    FontainePhiNModule K (Fin n → K) :=
  canonicalOrdinaryCrystalline K pScalar hp (toCohomologicalWeight W)
@[scoped simp]
theorem polarizedOrdinaryCrystalline_monodromy (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (W : PolarizedWeights n) :
    (polarizedOrdinaryCrystalline K pScalar hp W).monodromy = 0 :=
  (canonicalOrdinaryCrystalline_isCrystallineModule K pScalar hp (toCohomologicalWeight W)).1
/-- Every `W : PolarizedWeights n` induces a `CohomologicalWeight n` whose `ρ`-shifted Hodge-Tate
jumps are strictly decreasing (`card = n`, `jumpDim = 1`), satisfy the purity reflection
`W.purity + (n - 1)`, and are realized crystallinely. -/
theorem crystalline_infinitesimal_character_compatibility (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (W : PolarizedWeights n) :
    StrictAnti (rhoShiftedHT (toCohomologicalWeight W)) ∧
      ((Finset.univ.image (rhoShiftedHT (toCohomologicalWeight W))).card = n ∧ ∀ i : Fin n,
          (polarizedOrdinaryCrystalline K pScalar hp W).hodge.jumpDim (W.htWeight i) = 1) ∧
      ∑ i : Fin n, rhoShiftedHT (toCohomologicalWeight W) i =
        (∑ i : Fin n, W.weight i) + ((n * (n - 1) / 2 : ℕ) : ℤ) ∧
      (∀ i : Fin n, rhoShiftedHT (toCohomologicalWeight W) i +
        rhoShiftedHT (toCohomologicalWeight W) (Fin.rev i) = W.purity + ((n : ℤ) - 1)) ∧
      (polarizedOrdinaryCrystalline K pScalar hp W).IsCrystallineModule ∧
      (polarizedOrdinaryCrystalline K pScalar hp W).hodge.tH =
        (polarizedOrdinaryCrystalline K pScalar hp W).newtonSlope ⊤ := by
  have hcrys :=
    canonicalOrdinaryCrystalline_isCrystallineModule K pScalar hp (toCohomologicalWeight W)
  refine ⟨rhoShiftedHT_strictAnti (toCohomologicalWeight W),
    ⟨card_image_rhoShiftedHT (toCohomologicalWeight W), fun i ↦ ?_⟩,
    sum_rhoShiftedHT (toCohomologicalWeight W),
    (conjugateSelfDual_iff_rhoShiftedHT (toCohomologicalWeight W) W.purity).mp W.conj_sum,
    hcrys, hcrys.2.1⟩
  simpa only [polarizedOrdinaryCrystalline, rhoShiftedHT_toCohomologicalWeight] using
    canonicalOrdinaryCrystalline_jumpDim_at_weight K pScalar hp (toCohomologicalWeight W) i
private lemma mem_e0_of_monodromy_inv {K : Type*} [Field K] {W : Submodule K (Fin 2 → K)}
    (hN : Submodule.map (monodromyJordanShift K 2) W ≤ W)
    (hne : W ≠ ⊥) : (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) ∈ W := by
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hvW, hv0⟩
  by_cases hv1 : v 1 = 0
  · have hv0_ne : v 0 ≠ 0 :=
      fun h0 ↦ hv0 (funext (Fin.cases h0 (Fin.cases hv1 fun k ↦ k.elim0)))
    have hveq : (v 0)⁻¹ • v = Pi.single (0 : Fin 2) (1 : K) := funext
      (Fin.cases (by simp [inv_mul_cancel₀ hv0_ne]) (Fin.cases (by simp [hv1]) fun k ↦ k.elim0))
    exact hveq ▸ W.smul_mem (v 0)⁻¹ hvW
  · have hNv_mem : monodromyJordanShift K 2 v ∈ W := hN (Submodule.mem_map_of_mem hvW)
    have hNv_eq : (v 1)⁻¹ • monodromyJordanShift K 2 v = Pi.single (0 : Fin 2) (1 : K) :=
      funext (Fin.cases (inv_mul_cancel₀ hv1) (Fin.cases (mul_zero _) fun k ↦ k.elim0))
    exact hNv_eq ▸ W.smul_mem (v 1)⁻¹ hNv_mem
private lemma monodromy_inv_fin2_trichotomy {K : Type*} [Field K] {W : Submodule K (Fin 2 → K)}
    (hN : Submodule.map (monodromyJordanShift K 2) W ≤ W) :
    W = ⊥ ∨ W = Submodule.span K {Pi.single (0 : Fin 2) (1 : K)} ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · have he0 : (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) ∈ W := mem_e0_of_monodromy_inv hN hbot
    by_cases hall1 : ∀ w ∈ W, w 1 = 0
    · refine Or.inr (Or.inl (le_antisymm (fun w hw ↦ Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0))))
      exact funext (Fin.cases (by simp) (Fin.cases (by simp [hall1 w hw]) fun k ↦ k.elim0))
    · rcases Classical.not_forall.mp hall1 with ⟨w, hw_not⟩
      have hwW : w ∈ W := (Classical.not_imp.mp hw_not).1
      have hw1 : w 1 ≠ 0 := (Classical.not_imp.mp hw_not).2
      have hsub : w - w 0 • (Pi.single (0 : Fin 2) (1 : K)) ∈ W :=
        W.sub_mem hwW (W.smul_mem (w 0) he0)
      have he1 : (Pi.single (1 : Fin 2) (1 : K) : Fin 2 → K) ∈ W := by
        have h1eq : (w 1)⁻¹ • (w - w 0 • (Pi.single (0 : Fin 2) (1 : K))) =
            Pi.single (1 : Fin 2) (1 : K) :=
          funext (Fin.cases (by simp) (Fin.cases (by simp [inv_mul_cancel₀ hw1]) fun k ↦ k.elim0))
        exact h1eq ▸ W.smul_mem (w 1)⁻¹ hsub
      refine Or.inr (Or.inr (eq_top_iff.mpr fun u _ ↦ ?_))
      have hueq : u = u 0 • Pi.single (0 : Fin 2) (1 : K) + u 1 • Pi.single (1 : Fin 2) (1 : K) :=
        funext (Fin.cases (by simp) (Fin.cases (by simp) fun k ↦ k.elim0))
      exact hueq ▸ W.add_mem (W.smul_mem (u 0) he0) (W.smul_mem (u 1) he1)
private lemma twoStepLine_jump_and_tH {K : Type*} [Field K] (a b : ℤ) (hab : a < b)
    {v : Fin 2 → K} (hv : v ≠ 0) : (twoStepLineFiltration K a b hab v).jumpDim a = 1 ∧
      (twoStepLineFiltration K a b hab v).jumpDim b = 1 ∧
      (twoStepLineFiltration K a b hab v).tH = a + b := by
  have hfila : (twoStepLineFiltration K a b hab v).fil a = ⊤ :=
    (twoStepLineFiltration K a b hab v).fil_low_eq_top
  have hfil_mid {m : ℤ} (h1 : ¬ m ≤ a) (h2 : m ≤ b) :
      (twoStepLineFiltration K a b hab v).fil m = Submodule.span K {v} := by
    change (if m ≤ a then _ else if m ≤ b then _ else _) = _
    simp only [h1, h2, ↓reduceIte]
  have hfil_hi : (twoStepLineFiltration K a b hab v).fil (b + 1) = ⊥ :=
    (twoStepLineFiltration K a b hab v).fil_high_eq_bot
  have hja : (twoStepLineFiltration K a b hab v).jumpDim a = 1 := by
    change Module.finrank K ((twoStepLineFiltration K a b hab v).fil a) -
      Module.finrank K ((twoStepLineFiltration K a b hab v).fil (a + 1)) = 1
    rw [hfila, hfil_mid (by omega) (by omega), finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, finrank_span_singleton hv]
  have hjb : (twoStepLineFiltration K a b hab v).jumpDim b = 1 := by
    change Module.finrank K ((twoStepLineFiltration K a b hab v).fil b) -
      Module.finrank K ((twoStepLineFiltration K a b hab v).fil (b + 1)) = 1
    rw [hfil_mid (by omega) le_rfl, hfil_hi, finrank_span_singleton hv, finrank_bot]
  have hsub : ({a, b} : Finset ℤ) ⊆ Finset.Ico a (b + 1) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨le_of_lt hab, lt_add_one b⟩)⟩
  have htot := (twoStepLineFiltration K a b hab v).sum_jumpDim_eq_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    show (twoStepLineFiltration K a b hab v).low = a from rfl,
    show (twoStepLineFiltration K a b hab v).high = b + 1 from rfl,
    ← Finset.sum_sdiff hsub, Finset.sum_pair (ne_of_lt hab), hja, hjb] at htot
  have hs0 : ∑ m ∈ Finset.Ico a (b + 1) \ {a, b},
      (twoStepLineFiltration K a b hab v).jumpDim m = 0 := by omega
  refine ⟨hja, hjb, ?_⟩
  change ∑ m ∈ Finset.Ico a (b + 1), m * ((twoStepLineFiltration K a b hab v).jumpDim m : ℤ) = a + b
  rw [← Finset.sum_subset hsub fun m hm hnm ↦ by
    have hz := (Finset.sum_eq_zero_iff.mp hs0) m (Finset.mem_sdiff.mpr ⟨hm, hnm⟩)
    rw [hz, Nat.cast_zero, mul_zero],
    Finset.sum_pair (ne_of_lt hab), hja, hjb, Nat.cast_one, mul_one, mul_one]
private lemma twoStepLine_induce_transverse_tH {K : Type*} [Field K] (a b : ℤ) (hab : a < b)
    {v u : Fin 2 → K} (hu : u ≠ 0)
    (hdisj : Submodule.span K ({u} : Set (Fin 2 → K)) ⊓ Submodule.span K {v} = ⊥) :
    ((twoStepLineFiltration K a b hab v).induce (Submodule.span K {u})).tH = a := by
  let W := Submodule.span K ({u} : Set (Fin 2 → K))
  let F := twoStepLineFiltration K a b hab v
  have hbot_ge {m : ℤ} (hm : ¬ m ≤ a) : (F.induce W).fil m = ⊥ := by
    ext ⟨x, hxW⟩
    rw [F.mem_induce_fil, Submodule.mem_bot, Subtype.ext_iff]
    change x ∈ (if m ≤ a then ⊤ else if m ≤ b then Submodule.span K {v} else ⊥) ↔ x = 0
    simp only [hm, ↓reduceIte]
    split_ifs with hmb
    · exact ⟨fun hxv ↦ (Submodule.mem_bot K).mp (hdisj ▸ ⟨hxW, hxv⟩), fun hx0 ↦ hx0 ▸ zero_mem _⟩
    · exact Submodule.mem_bot K
  have hja : (F.induce W).jumpDim a = 1 := by
    change Module.finrank K ((F.induce W).fil a) - Module.finrank K ((F.induce W).fil (a + 1)) = 1
    have htop_a : (F.induce W).fil a = ⊤ := (F.induce W).fil_low_eq_top
    rw [htop_a, hbot_ge (by omega), finrank_top, finrank_span_singleton hu, finrank_bot]
  have hsub : ({a} : Finset ℤ) ⊆ Finset.Ico a (b + 1) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have htot := (F.induce W).sum_jumpDim_eq_finrank
  rw [finrank_span_singleton hu, show (F.induce W).low = a from rfl,
    show (F.induce W).high = b + 1 from rfl, ← Finset.sum_sdiff hsub, Finset.sum_singleton,
    hja] at htot
  have hs0 : ∑ m ∈ Finset.Ico a (b + 1) \ {a}, (F.induce W).jumpDim m = 0 := by omega
  change ∑ m ∈ Finset.Ico a (b + 1), m * ((F.induce W).jumpDim m : ℤ) = a
  rw [← Finset.sum_subset hsub fun m hm hnm ↦ by
    have hz := (Finset.sum_eq_zero_iff.mp hs0) m (Finset.mem_sdiff.mpr ⟨hm, hnm⟩)
    rw [hz, Nat.cast_zero, mul_zero], Finset.sum_singleton, hja, Nat.cast_one, mul_one]
/-- Concrete rank-2 semistable non-crystalline `FontainePhiNModule` on `Fin 2 → K` with transverse
filtration line `Fil^b = span{(1, 1)}`, Frobenius slopes `(s, s + 1)`, and nonzero monodromy. -/
noncomputable def semistableSteinbergRankTwo (K : Type*) [Field K] (pScalar : Kˣ) (s a b : ℤ)
    (hab : a < b) : FontainePhiNModule K (Fin 2 → K) :=
  ⟨twoStepLineFiltration K a b hab ![1, 1], diagUnitsEquiv K ![pScalar ^ s, pScalar ^ (s + 1)],
    monodromyJordanShift K 2,
    ⟨2, LinearMap.ext fun _ ↦ funext (Fin.cases rfl (Fin.cases rfl fun k ↦ k.elim0))⟩, pScalar,
    LinearMap.ext fun x ↦ funext (Fin.cases (by
        change ((pScalar ^ (s + 1) : Kˣ) : K) * x 1 =
          (pScalar : K) * (((pScalar ^ s : Kˣ) : K) * x 1)
        rw [zpow_add_one, Units.val_mul]
        ring)
      (Fin.cases (by
          change (0 : K) = (pScalar : K) * (((pScalar ^ (s + 1) : Kˣ) : K) * 0)
          ring) fun k ↦ k.elim0)),
    fun W ↦ s * (Module.finrank K W : ℤ) + if Module.finrank K W = 2 then 1 else 0,
    by simp only [finrank_bot, Nat.cast_zero, mul_zero, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero],
    by
    intro W₁ W₂ _ hN₁ _ hN₂ hdisj
    by_cases hb₁ : W₁ = ⊥
    · rw [hb₁, bot_sup_eq, finrank_bot]
      simp
    · by_cases hb₂ : W₂ = ⊥
      · rw [hb₂, sup_bot_eq, finrank_bot]
        simp
      · exfalso
        have hmem : (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) ∈ W₁ ⊓ W₂ :=
          ⟨mem_e0_of_monodromy_inv hN₁ hb₁, mem_e0_of_monodromy_inv hN₂ hb₂⟩
        rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
        exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun hmem 0)⟩
/-- **Semistable Rank-Two Realization (`semistableSteinbergRankTwo_properties`)**: when `a + b = 2 *
s + 1` (`a < b`), `semistableSteinbergRankTwo K pScalar s a b hab` has `N ≠ 0`, `N^2 = 0`, is weakly
admissible yet NOT crystalline, and carries a `phi`-invariant `twoStepMonodromyFiltration`. -/
theorem semistableSteinbergRankTwo_properties (K : Type*) [Field K] (pScalar : Kˣ) (s a b : ℤ)
    (hab : a < b) (htot : a + b = 2 * s + 1) :
    let D := semistableSteinbergRankTwo K pScalar s a b hab
    D.monodromy ≠ 0 ∧ D.monodromy.comp D.monodromy = 0 ∧ D.IsWeaklyAdmissible ∧
      ¬ D.IsCrystallineModule ∧ ∃ hsq : D.monodromy.comp D.monodromy = 0,
        ∀ i : ℤ, Submodule.map D.phi.toLinearMap
          ((twoStepMonodromyFiltration D.monodromy hsq).step i) ≤
          (twoStepMonodromyFiltration D.monodromy hsq).step i := by
  dsimp only
  let D := semistableSteinbergRankTwo K pScalar s a b hab
  have hN_ne : D.monodromy ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun (LinearMap.congr_fun h0 ![0, 1]) 0)
  have hsq : D.monodromy.comp D.monodromy = 0 :=
    LinearMap.ext fun _ ↦ funext (Fin.cases rfl (Fin.cases rfl fun k ↦ k.elim0))
  have hones_ne : (![1, 1] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have he0_ne : (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) ≠ 0 := fun h ↦
    one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h 0)
  have htH_top : D.hodge.tH = 2 * s + 1 :=
    (twoStepLine_jump_and_tH a b hab hones_ne).2.2.trans htot
  have hN_top : D.newtonSlope ⊤ = 2 * s + 1 := by
    unfold D semistableSteinbergRankTwo
    dsimp only
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simp only [↓reduceIte]
    ring
  have hwa : D.IsWeaklyAdmissible := by
    refine ⟨htH_top.trans hN_top.symm, fun W ⟨_, hNW⟩ ↦ ?_⟩
    rcases monodromy_inv_fin2_trichotomy hNW with rfl | rfl | rfl
    · rw [D.hodge.tH_induce_zero, D.newtonSlope_bot]
    · have hdisj_e0 : Submodule.span K ({Pi.single (0 : Fin 2) (1 : K)} : Set (Fin 2 → K)) ⊓
          Submodule.span K {![1, 1]} = ⊥ :=
        (inf_comm _ _).trans (genericLine_transverse_coord_eigenlines K).1
      have htH_e0 : (D.hodge.induce (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)})).tH = a :=
        twoStepLine_induce_transverse_tH a b hab he0_ne hdisj_e0
      have hN_e0 : D.newtonSlope (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)}) = s := by
        unfold D semistableSteinbergRankTwo
        dsimp only
        rw [finrank_span_singleton he0_ne]
        omega
      rw [htH_e0, hN_e0]
      omega
    · rw [D.hodge.tH_induce_top, htH_top, hN_top]
  refine ⟨hN_ne, hsq, hwa, fun ⟨h0, _⟩ ↦ hN_ne h0, hsq, fun i ↦ ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  by_cases hi1 : i ≤ -2
  · rw [(twoStepMonodromyFiltration D.monodromy hsq).step_eq_bot_of_le hi1] at hv ⊢
    rw [(Submodule.mem_bot K).mp hv, map_zero]
    exact zero_mem _
  · by_cases hi0 : i = -1
    · subst hi0
      change D.phi v ∈ LinearMap.range D.monodromy
      rcases hv with ⟨u, rfl⟩
      refine ⟨((D.pScalar⁻¹ : Kˣ) : K) • D.phi u, ?_⟩
      have hc := LinearMap.congr_fun D.monodromy_comp_phi u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hc
      rw [map_smul, hc, smul_smul, Units.inv_mul, one_smul]
    · by_cases hi_z : i = 0
      · subst hi_z
        change v ∈ LinearMap.ker D.monodromy at hv
        change D.phi v ∈ LinearMap.ker D.monodromy
        rw [LinearMap.mem_ker] at hv ⊢
        have hc := LinearMap.congr_fun D.monodromy_comp_phi v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hc
        rw [hc, hv, map_zero, smul_zero]
      · have hge1 : (twoStepMonodromyFiltration D.monodromy hsq).bound ≤ i := by
          change (1 : ℤ) ≤ i
          omega
        rw [(twoStepMonodromyFiltration D.monodromy hsq).step_eq_top_of_ge hge1]
        exact Submodule.mem_top
/-- Local `ℓ = p` Hodge-Tate compatibility matching a regular conjugate self-dual `PolarizedWeights
n` with a weakly admissible `FontainePhiNModule K (Fin n → K)` having unit Hodge filtration jumps at
all `n` `ρ`-shifted Hodge-Tate weights. -/
structure LocalPAdicHodgeMatch (n : ℕ) (K : Type*) [Field K] where
  /-- Regular algebraic conjugate self-dual cohomological weight vector. -/
  weights : PolarizedWeights n
  /-- Realizing Fontaine filtered `(φ, N)`-module on `Fin n → K`. -/
  module : FontainePhiNModule K (Fin n → K)
  /-- Colmez-Fontaine weak admissibility of `module`. -/
  weakly_admissible : module.IsWeaklyAdmissible
  /-- Unit filtration jump multiplicity at each `ρ`-shifted weight `weights.htWeight i`. -/
  jump_eq_one : ∀ i : Fin n, module.hodge.jumpDim (weights.htWeight i) = 1
/-- Every `LocalPAdicHodgeMatch` determines `module.hodge.hodgeTateMultiset`, forces
`module.newtonSlope ⊤ = ∑ i, weights.htWeight i`, and satisfies doubled purity slope reciprocity. -/
theorem LocalPAdicHodgeMatch.hodgeTateMultiset_and_slope {n : ℕ} {K : Type*} [Field K]
    (P : LocalPAdicHodgeMatch n K) :
    P.module.hodge.hodgeTateMultiset = (Finset.univ : Finset (Fin n)).val.map P.weights.htWeight ∧
      P.module.newtonSlope ⊤ = ∑ i : Fin n, P.weights.htWeight i ∧
      2 * P.module.newtonSlope ⊤ = (n : ℤ) * (P.weights.purity + ((n : ℤ) - 1)) := by
  let rhs : Multiset ℤ := (Finset.univ : Finset (Fin n)).val.map P.weights.htWeight
  have hnodup : rhs.Nodup := (Finset.nodup _).map (htWeight_injective P.weights)
  have hle : rhs ≤ P.module.hodge.hodgeTateMultiset := Multiset.le_iff_count.mpr fun m ↦ by
    by_cases hm : m ∈ rhs
    · rcases Multiset.mem_map.mp hm with ⟨i, _, rfl⟩
      rw [Multiset.count_eq_one_of_mem hnodup hm, P.module.hodge.count_hodgeTateMultiset,
          P.jump_eq_one i]
    · rw [Multiset.count_eq_zero_of_notMem hm]
      exact Nat.zero_le _
  have hcard : P.module.hodge.hodgeTateMultiset.card = rhs.card := by
    rw [P.module.hodge.card_hodgeTateMultiset, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simp only [rhs, Multiset.card_map, Finset.card_val, Finset.card_fin]
  have hms : P.module.hodge.hodgeTateMultiset = rhs := by
    rcases Multiset.le_iff_exists_add.mp hle with ⟨t, ht⟩
    have ht0 : t = 0 := Multiset.card_eq_zero.mp (by
      have hc := congrArg Multiset.card ht
      rw [Multiset.card_add, hcard] at hc
      omega)
    rw [ht, ht0, add_zero]
  have hsum : P.module.newtonSlope ⊤ = ∑ i : Fin n, P.weights.htWeight i := by
    rw [← P.weakly_admissible.1, ← P.module.hodge.sum_hodgeTateMultiset, hms]
    rfl
  exact ⟨hms, hsum, hsum ▸ two_mul_sum_htWeight P.weights⟩
/-- Tate twist compatibility for `LocalPAdicHodgeMatch`. -/
noncomputable def LocalPAdicHodgeMatch.tateTwist {n : ℕ} {K : Type*} [Field K]
    (P : LocalPAdicHodgeMatch n K) (t : ℤ) : LocalPAdicHodgeMatch n K :=
  ⟨P.weights.tateTwist t, P.module.twistBy t,
    (P.module.twistBy_isWeaklyAdmissible_iff t).mpr P.weakly_admissible, fun i ↦ by
      rw [htWeight_tateTwist, ← (P.module.twistBy t).hodge.count_hodgeTateMultiset,
          P.module.twistBy_hodgeTateMultiset t,
          Multiset.count_map_eq_count' (· + t) _ (add_left_injective t) (P.weights.htWeight i),
          P.module.hodge.count_hodgeTateMultiset]
      exact P.jump_eq_one i⟩
/-- Ground producer 1 for `LocalPAdicHodgeMatch`: arbitrary-rank crystalline ordinary match. -/
noncomputable def polarizedCrystallineMatch (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (W : PolarizedWeights n) :
    LocalPAdicHodgeMatch n K :=
  ⟨W, polarizedOrdinaryCrystalline K pScalar hp W,
    (crystalline_infinitesimal_character_compatibility K pScalar hp W).2.2.2.2.1.2,
    (crystalline_infinitesimal_character_compatibility K pScalar hp W).2.1.2⟩
/-- Ground producer 2 for `LocalPAdicHodgeMatch`: ramified semistable (`monodromy ≠ 0`) rank-2 match
pairing `rankTwoEllipticWeight (2 * s + 1)` (`1 ≤ s`) with `semistableSteinbergRankTwo`. -/
noncomputable def semistableSteinbergRankTwoMatch (K : Type*) [Field K] (pScalar : Kˣ) (s : ℤ)
    (hs : 1 ≤ s) : LocalPAdicHodgeMatch 2 K :=
  have hlt : (0 : ℤ) < 2 * s + 1 := by omega
  have hk : (2 : ℤ) ≤ 2 * s + 1 := by omega
  ⟨rankTwoEllipticWeight (2 * s + 1) hk,
    semistableSteinbergRankTwo K pScalar s 0 (2 * s + 1) hlt,
    (semistableSteinbergRankTwo_properties K pScalar s 0 (2 * s + 1) hlt (zero_add _)).2.2.1,
    fun i ↦ by
      have hj := twoStepLine_jump_and_tH (K := K) 0 (2 * s + 1) hlt (v := ![1, 1])
        (fun h ↦ one_ne_zero (congrFun h 0))
      change (twoStepLineFiltration K 0 (2 * s + 1) hlt ![1, 1]).jumpDim
        ((rankTwoEllipticWeight (2 * s + 1) hk).htWeight i) = 1
      refine Fin.cases ?_ (Fin.cases ?_ (fun k ↦ k.elim0)) i
      · rw [show (rankTwoEllipticWeight (2 * s + 1) hk).htWeight 0 = 2 * s + 1 by
          change (2 * s + 1 - 1) + ((2 : ℤ) - 1 - 0) = 2 * s + 1
          omega]
        exact hj.2.1
      · rw [Fin.succ_zero_eq_one, show (rankTwoEllipticWeight (2 * s + 1) hk).htWeight 1 = 0 by
          change (0 : ℤ) + ((2 : ℤ) - 1 - 1) = 0
          omega]
        exact hj.1⟩

end LocalPAdicHodgeCompatibility

/-! ### 4. Global-to-Local Synthesis with Chenevier-Harris Eigenvariety Lifts -/
section GlobalLocalEigenvarietySynthesis

private lemma splitAttach_toCharPolyLaw_eq {n : ℕ} {G K : Type*} [Group G] [Field K]
    (A : PolarizedSplitAttachment n G K) :
    A.toCharPolyLaw = ofSplitChars (fun i ↦ (Units.coeHom K).comp (A.chars i)) := rfl

/-- Canonical unramified principal-series `LanglandsMultisegment` attached to `A` at `(q, g)`. -/
def unramifiedSplitLanglands {n : ℕ} {G K : Type*} [Group G] [Field K]
    (A : PolarizedSplitAttachment n G K) (q : Kˣ) (g : G) : LanglandsMultisegment K :=
  principalSeries q ((List.finRange n).map fun i ↦ A.chars i g)
@[scoped simp]
theorem unramifiedSplitLanglands_qNorm {n : ℕ} {G K : Type*} [Group G] [Field K]
    (A : PolarizedSplitAttachment n G K) (q : Kˣ) (g : G) :
    (unramifiedSplitLanglands A q g).qNorm = q := rfl
/-- Unramified Satake polynomial match and conjugate-self-dual contragredient reciprocity for
`PolarizedSplitAttachment`. -/
theorem splitAttachment_unramified_langlands_reciprocity {n : ℕ} {G K : Type*} [Group G] [Field K]
    (A : PolarizedSplitAttachment n G K) (q : Kˣ) (g : G) :
    (unramifiedSplitLanglands A q g).rankN = n ∧
      (unramifiedSplitLanglands A q g).IsUnramifiedParam ∧
      (unramifiedSplitLanglands A q g).monodromyRank 1 = 0 ∧
      (unramifiedSplitLanglands A q g).satakeCharPoly = A.toCharPolyLaw.charPoly g ∧
      LanglandsMultisegment.ParamEquiv (unramifiedSplitLanglands A q (A.involution.conj g))
        ((unramifiedSplitLanglands A q g).contragredient.charTwist (A.multiplier g)) := by
  rcases invariants_principalSeries q ((List.finRange n).map fun i ↦ A.chars i g) with
    ⟨hrk, hunr, hmon, hsat, _⟩
  rw [List.length_map, List.length_finRange] at hrk
  have hcp : (unramifiedSplitLanglands A q g).satakeCharPoly = A.toCharPolyLaw.charPoly g := by
    change (principalSeries q ((List.finRange n).map fun i ↦ A.chars i g)).satakeCharPoly = _
    rw [hsat, List.map_map, splitAttach_toCharPolyLaw_eq, ofSplitChars_charPoly,
        ← Fin.prod_univ_def]
    rfl
  refine ⟨hrk, hunr, hmon, hcp, rfl, ?_⟩
  have hperm_idx : List.Perm (List.finRange n) ((List.finRange n).map A.pairingPerm) :=
    Multiset.coe_eq_coe.mp ((Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange n))
      (Multiset.coe_nodup.mpr ((List.nodup_finRange n).map A.pairingPerm.injective))).mpr fun i ↦ by
        simp only [Multiset.mem_coe, List.mem_finRange, List.mem_map, true_and, true_iff]
        exact ⟨A.pairingPerm.symm i, A.pairingPerm.apply_symm_apply i⟩)
  have hperm_seg := hperm_idx.map fun j : Fin n ↦
    unramifiedCharSegment q (A.chars j (A.involution.conj g))
  rw [List.map_map] at hperm_seg
  change List.Perm
    (((List.finRange n).map fun i ↦ A.chars i (A.involution.conj g)).map (unramifiedCharSegment q))
    (((((List.finRange n).map fun i ↦ A.chars i g).map (unramifiedCharSegment q)).map
      ZelevinskySegment.contragredient).map fun Δ ↦ Δ.charTwist (A.multiplier g))
  simp only [List.map_map]
  refine hperm_seg.trans (List.Perm.of_eq (List.map_congr_left fun i _ ↦
    ZelevinskySegment.ext rfl rfl (by
      change A.chars (A.pairingPerm i) (A.involution.conj g) =
        (A.chars i g * q ^ (1 - 1))⁻¹ * A.multiplier g
      rw [Nat.sub_self, pow_zero, mul_one, A.chars_conj_eq i g, mul_comm]) rfl))
/-- **Eigenvariety Boundary Unramified Local Langlands Reciprocity
(`eigenvariety_unramified_langlands_reciprocity`)**: over `[CharZero K]`, if `A` matches
`(E.boundaryCharPolyLaw y).traceOf`, then its unramified `principalSeries` parameter matches
`(E.boundaryCharPolyLaw y).charPoly g` with `monodromyRank 1 = 0` and twisted contragredient. -/
theorem eigenvariety_unramified_langlands_reciprocity {n : ℕ} {ι G R K : Type*} {S : ι → Type*}
    [Group G] [CommRing R] [Field K] [CharZero K] [∀ z, CommRing (S z)]
    (E : UnitaryEigenvarietyFamily n ι G R S) (y : R →+* K)
    (A : PolarizedSplitAttachment n G K) (q : Kˣ)
    (htrace : ∀ g : G, Matrix.trace (A.toGLRep g : Matrix (Fin n) (Fin n) K) =
      (E.boundaryCharPolyLaw y).traceOf g) (g : G) :
    (unramifiedSplitLanglands A q g).satakeCharPoly = (E.boundaryCharPolyLaw y).charPoly g ∧
      (unramifiedSplitLanglands A q g).monodromyRank 1 = 0 ∧ LanglandsMultisegment.ParamEquiv
        (unramifiedSplitLanglands A q (A.involution.conj g))
        ((unramifiedSplitLanglands A q g).contragredient.charTwist (A.multiplier g)) ∧
      (E.boundaryCharPolyLaw y).traceOf (E.involution.conj g) =
        (E.boundaryMultiplier y g : K) * (E.boundaryCharPolyLaw y).traceOf g⁻¹ := by
  rcases splitAttachment_unramified_langlands_reciprocity A q g with ⟨_, _, hmon, hsat, hperm⟩
  have hbd_cp := splitLift_charpoly_eq_boundaryCharPoly E y A.toSplitSemisimpleLift htrace g
  have hlaw_cp : A.toCharPolyLaw.charPoly g = (E.boundaryCharPolyLaw y).charPoly g :=
    (A.charpoly_mat_eq_toCharPolyLaw g).symm.trans hbd_cp
  exact ⟨hsat.trans hlaw_cp, hmon, hperm,
    (boundary_point_polarized_determinant_specialization E y).2.2.2.2.1 g⟩
/-- Unified global-to-local compatibility pairing a Chenevier-Harris `PolarizedGaloisAttachment` on
`G` with a local `ℓ ≠ p` `LocalWeilDeligneMatch` and a local `ℓ = p` `LocalPAdicHodgeMatch`. -/
structure GlobalLocalCompatibility (n : ℕ) (G K : Type*) [Group G] [Field K] where
  /-- Global polarized Galois representation and determinant-law attachment. -/
  globalAttachment : PolarizedGaloisAttachment n G K
  /-- Distinguished Frobenius element comparing the global determinant law with `localWeil`. -/
  frobElem : G
  /-- Local `ℓ ≠ p` Frobenius-semisimplified Weil-Deligne and multisegment match. -/
  localWeil : LocalWeilDeligneMatch n K
  /-- Local `ℓ = p` Fontaine `(φ, N)`-module and polarized Hodge-Tate weight match. -/
  localPAdic : LocalPAdicHodgeMatch n K
  /-- Global-to-local Frobenius characteristic polynomial agreement at `frobElem`. -/
  frob_charpoly_eq : globalAttachment.detLaw.charPoly frobElem = localWeil.param.satakeCharPoly
  /-- Self-duality of `localWeil.param` up to the global polarization multiplier at `frobElem`. -/
  local_self_dual :
    localWeil.param.IsSelfDualUpTo (globalAttachment.polarizedRep.multiplier frobElem)
/-- Injectivity of `m ↦ (2 : ℚˣ) ^ m` for explicit rational `p`-adic Hodge instantiations. -/
theorem two_zpow_injective_rat :
    Function.Injective fun m : ℤ ↦ (Units.mk0 (2 : ℚ) (by norm_num)) ^ m := fun _ _ h ↦ by
  have hv := congrArg Units.val h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at hv
  exact zpow_right_injective₀ (by norm_num) (by norm_num) hv
/-- Ground producer 1 for `GlobalLocalCompatibility`: orthogonal (`sign = +1`) abelian hyperbolic
attachment on `Multiplicative ℤ` over `ℚ`, Steinberg `[1/2, 2]` at `ℓ ≠ p`, and crystalline ordinary
Hodge-Tate weights `![2, 0]` (`monodromy = 0`) at `ℓ = p`. -/
noncomputable def hyperbolicSteinbergGlobalLocal :
    GlobalLocalCompatibility 2 (Multiplicative ℤ) ℚ :=
  let M_hyp := generalizedSteinberg (Units.mk0 (4 : ℚ) (by norm_num))
    (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 2 (by decide)
  let hcusp_hyp : ∀ Δ ∈ M_hyp.segments, Δ.cuspDim = 1 :=
    fun _ hΔ ↦ List.mem_singleton.mp hΔ ▸ rfl
  let L_hyp := multisegmentLocalWeilMatch M_hyp hcusp_hyp
  ⟨doublingSplitGaloisAttachment, Multiplicative.ofAdd 1,
    ⟨L_hyp.wdRestriction, M_hyp, rfl, L_hyp.norm_eq, L_hyp.satake_eq, L_hyp.monodromy_rank_eq⟩,
    polarizedCrystallineMatch ℚ (Units.mk0 (2 : ℚ) (by norm_num))
      two_zpow_injective_rat (rankTwoEllipticWeight 2 (by decide)), by
      change doublingHyperbolicSplitAttachment.toCharPolyLaw.charPoly (Multiplicative.ofAdd 1) = _
      rw [splitAttach_toCharPolyLaw_eq, ofSplitChars_charPoly, Fin.prod_univ_two,
        generalizedSteinberg_two_satake]
      have hd : doublingChar (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) (by norm_num) := by
        change zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num)) (Multiplicative.ofAdd 1) = _
        rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
      have hc0 : ((Units.coeHom ℚ).comp (doublingHyperbolicSplitAttachment.chars 0))
          (Multiplicative.ofAdd 1) = (2 : ℚ) := by
        change (doublingChar (Multiplicative.ofAdd 1) : ℚ) = 2
        rw [hd]
        rfl
      have hc1 : ((Units.coeHom ℚ).comp (doublingHyperbolicSplitAttachment.chars 1))
          (Multiplicative.ofAdd 1) = (1 / 2 : ℚ) := by
        change ((1 : ℚˣ) * (doublingChar (Multiplicative.ofAdd 1))⁻¹ : ℚˣ).val = 1 / 2
        rw [one_mul, hd]
        norm_num
      rw [hc0, hc1]
      norm_num
      ring, by
      dsimp only [M_hyp]
      rw [isSelfDualUpTo_generalizedSteinberg_iff]
      ext
      change ((1 / 2 : ℚ) ^ 2) * ((4 : ℚ) ^ (2 - 1)) = (1 : ℚ)
      norm_num⟩
/-- Ground producer 2 for `GlobalLocalCompatibility`: non-abelian symplectic (`sign = -1`) dihedral
attachment on `DihedralGroup 4` over `ℚ`, Steinberg `[1, -1]` at `ℓ ≠ p`, and semistable
non-crystalline `(φ, N)`-module (`monodromy ≠ 0`, weights `![3, 0]`) at `ℓ = p`. -/
noncomputable def dihedralSemistableGlobalLocal :
    GlobalLocalCompatibility 2 (DihedralGroup 4) ℚ :=
  have hmat : ((dihedralFourGL ℚ (DihedralGroup.sr 0) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![![(1 : ℚ), 0], ![0, -1]] := by
    have hsr : dihedralFourGL ℚ (DihedralGroup.sr 0) = reflTwoUnit ℚ := by
      change dihedralLift (rotFourUnit ℚ) (reflTwoUnit ℚ) _ _ _ (DihedralGroup.sr 0) = _
      rw [dihedralLift_sr, ZMod.val_zero, pow_zero, mul_one]
    rw [hsr]
    rfl
  ⟨dihedralSymplecticGaloisAttachment ℚ, DihedralGroup.sr 0, steinbergRankTwoLocalMatch ℚ (-1 : ℚˣ),
    semistableSteinbergRankTwoMatch ℚ (Units.mk0 (2 : ℚ) (by norm_num)) 1 (by decide), by
      rw [← (dihedralSymplecticGaloisAttachment ℚ).charpoly_eq (DihedralGroup.sr 0)]
      change (dihedralFourGL ℚ (DihedralGroup.sr 0) : Matrix (Fin 2) (Fin 2) ℚ).charpoly =
        (generalizedSteinberg (-1 : ℚˣ) 1 2 (by decide)).satakeCharPoly
      rw [hmat, Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_fin_two (1 : ℚ) 0 (-1)),
          Fin.prod_univ_two, generalizedSteinberg_two_satake]
      simp only [one_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_one, Units.val_neg], by
      unfold steinbergRankTwoLocalMatch
      dsimp only
      rw [isSelfDualUpTo_generalizedSteinberg_iff]
      ext
      change ((1 : ℚ) ^ 2) * ((-1 : ℚ) ^ (2 - 1)) =
        Matrix.det (dihedralFourGL ℚ (DihedralGroup.sr 0) : Matrix (Fin 2) (Fin 2) ℚ)
      rw [hmat, Matrix.det_fin_two]
      norm_num⟩
/-- **Main Synthesis (`chenevier_harris_caraiani_local_global_synthesis`)**: in any
`GlobalLocalCompatibility n G K`, global polarized trace reciprocity coexists with `ℓ ≠ p` Frobenius
semisimplification Satake/monodromy/contragredient compatibility and `ℓ = p` Hodge-Tate multiset,
Newton endpoint, and opposite-index purity reflection `purity + (n - 1)`. -/
theorem chenevier_harris_caraiani_local_global_synthesis {n : ℕ} {G K : Type*} [Group G] [Field K]
    (C : GlobalLocalCompatibility n G K) : (∀ g : G,
        C.globalAttachment.detLaw.traceOf (C.globalAttachment.polarizedRep.involution.conj g) =
          (C.globalAttachment.polarizedRep.multiplier g : K) *
            C.globalAttachment.detLaw.traceOf g⁻¹) ∧
      C.localWeil.wdRestriction.frobMat.charpoly = C.globalAttachment.detLaw.charPoly C.frobElem ∧
      (∀ k : ℕ,
        (C.localWeil.wdRestriction.monodromyMat ^ k).rank = C.localWeil.param.monodromyRank k) ∧
      LanglandsMultisegment.ParamEquiv C.localWeil.param (C.localWeil.param.contragredient.charTwist
          (C.globalAttachment.polarizedRep.multiplier C.frobElem)) ∧
      C.localPAdic.module.hodge.hodgeTateMultiset =
        (Finset.univ : Finset (Fin n)).val.map C.localPAdic.weights.htWeight ∧
      (C.localPAdic.module.newtonSlope ⊤ = ∑ i : Fin n, C.localPAdic.weights.htWeight i ∧
        ∀ i : Fin n, C.localPAdic.weights.htWeight i + C.localPAdic.weights.htWeight (Fin.rev i) =
            C.localPAdic.weights.purity + ((n : ℤ) - 1)) := by
  rcases frobSemisimp_preserves_monodromy_and_satake C.localWeil with ⟨_, hcp, _, _, hmon⟩
  rcases C.localPAdic.hodgeTateMultiset_and_slope with ⟨hms, hslp, _⟩
  exact ⟨C.globalAttachment.traceOf_conj_reciprocity,
    hcp.trans C.frob_charpoly_eq.symm, hmon, C.local_self_dual,
    hms, hslp, C.localPAdic.weights.htWeight_conj_sum⟩

end GlobalLocalEigenvarietySynthesis

/-! ### 5. Sharpness Counterexamples -/
section SharpnessCounterexamples

/-- **Sharpness Counterexample 1 (`naive_wd_semisimp_breaks_steinberg_compatibility`)**: on
`steinbergTriangular K q`, Frobenius semisimplification preserves `monodromyMat.rank = 1` matching
`generalizedSteinberg q 1 2`, whereas naive Weil-Deligne semisimplification erases `monodromy` to
`0` and collapses Steinberg onto `unramifiedPrincipalPair K q`. -/
theorem naive_wd_semisimp_breaks_steinberg_compatibility (K : Type*) [Field K] (q : Kˣ) :
    (steinbergTriangular K q).frobSemisimp.monodromyMat.rank =
        (generalizedSteinberg q 1 2 (by decide)).monodromyRank 1 ∧
      (steinbergTriangular K q).naiveSemisimp.monodromyMat = 0 ∧
      (steinbergTriangular K q).naiveSemisimp.monodromyMat.rank ≠
        (generalizedSteinberg q 1 2 (by decide)).monodromyRank 1 ∧
      IsEmpty (WDPairEquiv (steinbergPair K q).frobSemisimp
        (unramifiedPrincipalPair K q).frobSemisimp) ∧
      (steinbergPair K q).naiveSemisimp = (unramifiedPrincipalPair K q).naiveSemisimp := by
  have hmatch := (steinbergRankTwoLocalMatch K q).monodromy_rank_eq 1
  rw [pow_one] at hmatch
  have hgen1 : (generalizedSteinberg q 1 2 (by decide)).monodromyRank 1 = 1 :=
    (monodromyRank_generalizedSteinberg q 1 2 (by decide) 1).2
  have hnaive0 : (steinbergTriangular K q).naiveSemisimp.monodromyMat = 0 := rfl
  rcases naive_semisimp_loses_steinberg_monodromy K q with ⟨hemp, _, hcoll⟩
  refine ⟨hmatch, hnaive0, ?_, hemp, hcoll⟩
  rw [hnaive0, Matrix.rank_zero, hgen1]
  exact zero_ne_one
/-- **Sharpness Counterexample 2 (`impure_wd_violates_caraiani_monodromy_match`)**: dropping
Caraiani weight-`w` purity allows `(steinbergFrobenius, 0)` on `Fin 2 → ℚ` to share the exact
Frobenius operator with `(steinbergFrobenius, N_std)` while having monodromy rank `0 ≠ 1`, violating
`IsPureOfWeight` for every `w : ℤ`, and admitting no `PureJordanDecomposition`. -/
theorem impure_wd_violates_caraiani_monodromy_match :
    IsFrobeniusMonodromyPair twoPowerScale steinbergFrobenius 0 ∧
      Module.finrank ℚ (LinearMap.range (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))) = 0 ∧
      Module.finrank ℚ (LinearMap.range steinbergMonodromyOperator) = 1 ∧
      (∀ w : ℤ, ¬ IsPureOfWeight twoPowerScale steinbergFrobenius
        (zeroMonodromyFiltration ℚ (Fin 2 → ℚ))
        (zeroMonodromyFiltration_invariant steinbergFrobenius) w) ∧
      ∀ w : ℤ, IsEmpty
        (PureJordanDecomposition ℚ (Fin 2 → ℚ) twoPowerScale steinbergFrobenius 0 w) := by
  have hrk1 : Module.finrank ℚ (LinearMap.range steinbergMonodromyOperator) = 1 := by
    have h1 := steinbergPureJordanDecomposition.finrank_range_pow 1
    rwa [pow_one] at h1
  refine ⟨steinberg_eigenvalues_impure_with_zero_monodromy.1,
    by rw [LinearMap.range_zero, finrank_bot], hrk1,
    steinberg_eigenvalues_impure_with_zero_monodromy.2.1, fun w ↦ ⟨fun D₀ ↦ ?_⟩⟩
  have htop : weightSubspace twoPowerScale steinbergFrobenius w = ⊤ :=
    (unramified_langlands_iff_zero_monodromy_under_purity D₀).2.mpr rfl
  have hdim2 : Module.finrank ℚ (weightSubspace twoPowerScale steinbergFrobenius w) = 2 := by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hdim_le : Module.finrank ℚ (weightSubspace twoPowerScale steinbergFrobenius w) ≤ 1 := by
    rw [steinbergPureJordanDecomposition.finrank_weightSubspace w]
    refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ Subtype.ext ?_⟩
    rcases x with ⟨⟨b₁, j₁⟩, hx⟩
    rcases y with ⟨⟨b₂, j₂⟩, hy⟩
    have hb : b₁ = b₂ := Fin.ext (by
      have hb₁ : (b₁ : ℕ) < 1 := b₁.isLt
      have hb₂ : (b₂ : ℕ) < 1 := b₂.isLt
      omega)
    cases hb
    have hEq := hx.trans hy.symm
    change 1 + ((2 : ℤ) - 1) - 2 * (j₁ : ℤ) = 1 + ((2 : ℤ) - 1) - 2 * (j₂ : ℤ) at hEq
    have hj : j₁ = j₂ := Fin.ext (by omega)
    cases hj
    rfl
  omega
/-- **Sharpness Counterexample 3 (`non_admissible_or_irregular_weight_obstruction`)**: at `ℓ = p`,
(1) `oppositeOrderRankTwo` satisfies `t_H(⊤) = t_N(⊤)` yet fails `IsWeaklyAdmissible` so admits no
`LocalPAdicHodgeMatch`, and (2) collided Hodge-Tate jumps `h_0 = h_1` admit neither a dominant
`CohomologicalWeight 2` nor any regular conjugate self-dual `PolarizedWeights 2`. -/
theorem non_admissible_or_irregular_weight_obstruction (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    (oppositeOrderRankTwo K pScalar hp a b hab).hodge.tH =
        (oppositeOrderRankTwo K pScalar hp a b hab).newtonSlope ⊤ ∧
      ¬ (oppositeOrderRankTwo K pScalar hp a b hab).IsWeaklyAdmissible ∧
      (¬ ∃ P : LocalPAdicHodgeMatch 2 K, P.module = oppositeOrderRankTwo K pScalar hp a b hab) ∧
      (¬ ∃ w : CohomologicalWeight 2, rhoShiftedHT w 0 = rhoShiftedHT w 1) ∧
      (¬ ∃ W : PolarizedWeights 2, W.htWeight 0 = W.htWeight 1) := by
  rcases newton_below_hodge_not_weakly_admissible K pScalar hp a b hab with ⟨hend, _, hnwa⟩
  refine ⟨hend, hnwa, fun ⟨P, hP⟩ ↦ hnwa (hP ▸ P.weakly_admissible),
    no_cohomologicalWeight_of_repeated_ht_two, fun ⟨W, hW⟩ ↦ ?_⟩
  exact no_cohomologicalWeight_of_repeated_ht_two ⟨toCohomologicalWeight W, hW⟩

end SharpnessCounterexamples

/-- Concrete rational rank-two unipotent Frobenius shear `LocalWeilDeligneMatch` at `q = 2`. -/
def ratShearLocalMatch : LocalWeilDeligneMatch 2 ℚ :=
  unipotentShearLocalMatch ℚ (Units.mk0 2 (by norm_num)) 1
/-- Concrete rational rank-two Steinberg `LocalWeilDeligneMatch` at `q = 2`. -/
noncomputable def ratSteinbergLocalMatch : LocalWeilDeligneMatch 2 ℚ :=
  steinbergRankTwoLocalMatch ℚ (Units.mk0 2 (by norm_num))
/-- Concrete rational rank-two crystalline elliptic `LocalPAdicHodgeMatch` (`![2, 0]`). -/
noncomputable def ratEllipticCrystallineMatch : LocalPAdicHodgeMatch 2 ℚ :=
  hyperbolicSteinbergGlobalLocal.localPAdic
/-- Concrete rational rank-two semistable Steinberg `LocalPAdicHodgeMatch` (`![3, 0]`). -/
noncomputable def ratSemistableSteinbergMatch : LocalPAdicHodgeMatch 2 ℚ :=
  dihedralSemistableGlobalLocal.localPAdic

end GaloisRepresentations.LocalWeilMatch
