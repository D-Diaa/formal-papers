module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.KnotTheory.TristramLevine.Jump

import PaperLib.KnotTheory.TristramLevine.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# Metabolic Seifert Matrices, Levine's Algebraic Concordance Group, and Signature Homomorphisms

Develops Levine's algebraic knot concordance group `AlgebraicConcordanceGroup`, metabolicity
criteria over fields and `ℤ` (saturation and Levine cancellation), `S`-equivalence invariance,
the Fox–Milnor factorization theorem, and the Tristram–Levine averaged signature and jump group
homomorphisms `tristramLevineSignatureHom` and `tristramLevineJumpHom`, together with order-`2`
(`4₁`, `negAmphicheiral a` for `a ≠ 0`), slice (`6₁`), and infinite-order (`3₁`) witnesses under
standard Lean axioms.
-/

public section

open Filter Topology Function Matrix LaurentPolynomial
open scoped ComplexConjugate

namespace KnotTheory.ConcordanceTorusVassiliev

/-! ### 1. Metabolic Seifert matrices, half-rank subspaces, saturation, and cancellation -/

section MetabolicAPI

/-- A square matrix `V` over `R` is *metabolic* if `V.submatrix e.symm e.symm` is congruent via
some `P` with `IsUnit P.det` to a block matrix with `toBlocks₁₁ = 0`. -/
abbrev IsMetabolicSeifertMatrix {R ι : Type*} [CommRing R] (V : Matrix ι ι R) : Prop :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix V
/-- Defining formula for `IsMetabolicSeifertMatrix`. -/
theorem isMetabolicSeifertMatrix_def {R ι : Type*} [CommRing R] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V = TauCeti.KnotTheory.IsMetabolicSeifertMatrix V := rfl
/-- Characterization of `IsMetabolicSeifertMatrix` via block-triangularizing congruence. -/
@[grind =]
theorem isMetabolicSeifertMatrix_iff {R ι : Type*} [CommRing R] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔
      ∃ (g : ℕ) (e : ι ≃ Fin g ⊕ Fin g) (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R),
        IsUnit P.det ∧ (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0 :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_iff V
/-- Every metabolic Seifert matrix on a finite index type has even size `2 * g`. -/
theorem IsMetabolicSeifertMatrix.exists_card_eq_two_mul {R ι : Type*} [CommRing R] [Fintype ι]
    {V : Matrix ι ι R} (hV : IsMetabolicSeifertMatrix V) : ∃ g : ℕ, Fintype.card ι = 2 * g :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.exists_card_eq_two_mul hV
/-- Every metabolic Seifert matrix on a finite index type has even cardinality. -/
theorem IsMetabolicSeifertMatrix.card_even {R ι : Type*} [CommRing R] [Fintype ι]
    {V : Matrix ι ι R} (hV : IsMetabolicSeifertMatrix V) : Even (Fintype.card ι) :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.card_even hV
/-- Over a PID `R`, `V` is metabolic iff `ι → R` splits as `L ⊕ K` of equal rank with `L`
isotropic for `V`. -/
theorem isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer {R ι : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [Fintype ι] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix V ↔ ∃ L K : Submodule R (ι → R),
      IsCompl L K ∧ Module.finrank R L = Module.finrank R K ∧ ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ V *ᵥ y = 0 :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer V

private lemma finrank_pi_eq_of_isCompl {R ι : Type*} [CommRing R] [StrongRankCondition R]
    [Fintype ι] {L K : Submodule R (ι → R)} [Module.Finite R L] [Module.Free R L]
    [Module.Finite R K] [Module.Free R K] (hLK : IsCompl L K) :
    Module.finrank R L + Module.finrank R K = Fintype.card ι := by
  have h := (Submodule.prodEquivOfIsCompl L K hLK).symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi] at h; exact h.symm

/-- Over a field `K`, `V` is metabolic iff `ι → K` admits a half-dimensional isotropic subspace. -/
theorem isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic {K ι : Type*} [Field K]
    [Fintype ι] (V : Matrix ι ι K) :
    IsMetabolicSeifertMatrix V ↔
      ∃ L : Submodule K (ι → K),
        Fintype.card ι = 2 * Module.finrank K L ∧ ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ V *ᵥ y = 0 := by
  rw [isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer]; constructor
  · rintro ⟨L, M, hLM, _, hiso⟩; have := finrank_pi_eq_of_isCompl hLM; exact ⟨L, by omega, hiso⟩
  · rintro ⟨L, _, hiso⟩; obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
    have := finrank_pi_eq_of_isCompl hLM; exact ⟨L, M, hLM, by omega, hiso⟩
/-- Every matrix on an empty index type is metabolic. -/
theorem isMetabolicSeifertMatrix_of_isEmpty {R ι : Type*} [CommRing R] [IsEmpty ι]
    (V : Matrix ι ι R) : IsMetabolicSeifertMatrix V :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty V
/-- The zero matrix on an even-sized finite index type is metabolic. -/
theorem isMetabolicSeifertMatrix_zero_of_even {R ι : Type*} [CommRing R] [Fintype ι]
    (heven : Even (Fintype.card ι)) : IsMetabolicSeifertMatrix (0 : Matrix ι ι R) :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_zero_of_even heven
/-- Simultaneous bijective reindexing preserves and reflects metabolicity. -/
theorem isMetabolicSeifertMatrix_submatrix_equiv_iff {R ι κ : Type*} [CommRing R]
    (e : κ ≃ ι) (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (V.submatrix e e) ↔ IsMetabolicSeifertMatrix V :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_submatrix_equiv_iff e V
/-- Congruence `V ↦ Q * V * Qᵀ` by an invertible matrix `Q` preserves metabolicity. -/
theorem isMetabolicSeifertMatrix_congr {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {Q V : Matrix ι ι R} (hQ : IsUnit Q.det) (hV : IsMetabolicSeifertMatrix V) :
    IsMetabolicSeifertMatrix (Q * V * Qᵀ) :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.congr hQ hV
/-- Congruence by an invertible matrix preserves and reflects metabolicity. -/
theorem isMetabolicSeifertMatrix_congr_iff {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {Q : Matrix ι ι R} (hQ : IsUnit Q.det) (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (Q * V * Qᵀ) ↔ IsMetabolicSeifertMatrix V :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_congr_iff hQ V
/-- Ring homomorphisms preserve metabolic Seifert matrices. -/
theorem isMetabolicSeifertMatrix_map {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {V : Matrix ι ι R} (hV : IsMetabolicSeifertMatrix V) : IsMetabolicSeifertMatrix (V.map f) :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.map f hV
/-- Transposing a square matrix preserves and reflects metabolicity. -/
theorem isMetabolicSeifertMatrix_transpose_iff {R ι : Type*} [CommRing R] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix Vᵀ ↔ IsMetabolicSeifertMatrix V :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_transpose_iff V
/-- Negating a square matrix preserves and reflects metabolicity. -/
theorem isMetabolicSeifertMatrix_neg_iff {R ι : Type*} [CommRing R] (V : Matrix ι ι R) :
    IsMetabolicSeifertMatrix (-V) ↔ IsMetabolicSeifertMatrix V :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_neg_iff V
/-- The orthogonal block sum of two metabolic Seifert matrices is metabolic. -/
theorem isMetabolicSeifertMatrix_fromBlocks_zero {R ι κ : Type*} [CommRing R]
    {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsMetabolicSeifertMatrix V) (hW : IsMetabolicSeifertMatrix W) :
    IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 W) :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.fromBlocks_zero hV hW
/-- For every finite square matrix `V`, `fromBlocks V 0 0 (-V)` is metabolic. -/
theorem isMetabolicSeifertMatrix_fromBlocks_neg_self {R ι : Type*} [CommRing R] [Finite ι]
    (V : Matrix ι ι R) : IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 (-V)) :=
  TauCeti.KnotTheory.isMetabolicSeifertMatrix_fromBlocks_neg_self V

end MetabolicAPI

/-! ### 2. Rational-to-integral saturation and Levine's cancellation lemma -/

section SaturationAndCancellation

private def intToRatVec {ι : Type*} : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' _ _ := funext fun _ ↦ Int.cast_add _ _
  map_smul' _ _ := funext fun _ ↦ Int.cast_mul _ _

private lemma rat_clear_den_eq {ι : Type*} [Finite ι] (g : ι → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i, ∃ c : ℤ, (c : ℚ) = (D : ℚ) * g i := by
  cases nonempty_fintype ι
  refine ⟨∏ i, (g i).den, Finset.prod_ne_zero_iff.mpr fun i _ ↦ (g i).den_nz, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j ↦ (g j).den) (Finset.mem_univ i)
  refine ⟨(m : ℤ) * (g i).num, ?_⟩
  calc (((m : ℤ) * (g i).num : ℤ) : ℚ) = (m : ℚ) * (g i * (g i).den) := by
          push_cast; rw [Rat.mul_den_eq_num]
    _ = ((∏ j, (g j).den : ℕ) : ℚ) * g i := by rw [hm, Nat.cast_mul]; ring

private lemma det_map_sub_transpose_ne_zero {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det ≠ 0) (φ : ℤ →+* K) :
    (V.map φ - (V.map φ)ᵀ).det ≠ 0 := by
  rw [RingHom.ext_int φ (Int.castRingHom K), show V.map (Int.castRingHom K) -
    (V.map (Int.castRingHom K))ᵀ = (V - Vᵀ).map (Int.castRingHom K) from by ext i j; simp,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hV

private lemma finrank_comap_intToRatVec_eq {ι : Type*} [Finite ι] (U : Submodule ℚ (ι → ℚ)) :
    Module.finrank ℤ ((U.restrictScalars ℤ).comap (intToRatVec (ι := ι))) = Module.finrank ℚ U := by
  cases nonempty_fintype ι; let L : Submodule ℤ (ι → ℤ) := (U.restrictScalars ℤ).comap intToRatVec
  refine le_antisymm ?_ ?_
  · let bL := Module.finBasis ℤ L
    let v : Fin (Module.finrank ℤ L) → U := fun k ↦ ⟨intToRatVec (bL k : ι → ℤ), (bL k).2⟩
    have hv : LinearIndependent ℚ v := Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
      obtain ⟨D, hD0, hc⟩ := rat_clear_den_eq g; choose c hc_eq using hc
      have hg' : (∑ j, g j • (v j : ι → ℚ)) = 0 := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype, ZeroMemClass.coe_zero] using
          congrArg (Submodule.subtype U) hg
      have h1 : intToRatVec (∑ j, c j • (bL j : ι → ℤ)) = 0 := by
        rw [← smul_zero (D : ℚ), ← hg', map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ funext fun i ↦ ?_
        simp only [intToRatVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Int.cast_mul, v, hc_eq j]; ring
      have hsumL : ∑ j, c j • bL j = 0 := Subtype.ext (funext fun i ↦
        (Int.cast_injective (α := ℚ)) (by simpa [intToRatVec] using congrFun h1 i))
      exact (mul_eq_zero.mp (by rw [← hc_eq k,
        (Fintype.linearIndependent_iff.mp bL.linearIndependent) c hsumL k,
        Int.cast_zero])).resolve_left (Nat.cast_ne_zero.mpr hD0)
    simpa using hv.fintype_card_le_finrank
  · let bU := Module.finBasis ℚ U
    obtain ⟨D, hD0, hc⟩ :=
      rat_clear_den_eq (fun p : Fin (Module.finrank ℚ U) × ι ↦ (bU p.1 : ι → ℚ) p.2)
    choose c hc_eq using hc; let w₀ : Fin (Module.finrank ℚ U) → (ι → ℤ) := fun j i ↦ c (j, i)
    have hw₀ : ∀ j, w₀ j ∈ L := fun j ↦ by
      change intToRatVec (w₀ j) ∈ U
      rw [show intToRatVec (w₀ j) = (D : ℚ) • (bU j : ι → ℚ) from
        funext fun i ↦ by simp [intToRatVec, w₀, hc_eq (j, i)]]
      exact U.smul_mem (D : ℚ) (bU j).2
    have hw : LinearIndependent ℤ (fun j ↦ (⟨w₀ j, hw₀ j⟩ : L)) :=
      Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
        have hgw : ∑ k, g k • w₀ k = 0 := by
          simpa only [map_sum, map_smul, Submodule.coe_subtype, ZeroMemClass.coe_zero] using
            congrArg (Submodule.subtype L) hg
        have h1 : (D : ℚ) • ∑ k, (g k : ℚ) • (bU k : ι → ℚ) = 0 := by
          rw [← map_zero (intToRatVec (ι := ι)), ← hgw, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ funext fun i ↦ ?_
          simp only [intToRatVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            Int.cast_mul, w₀, hc_eq (k, i)]; ring
        have hsumU : ∑ k, (g k : ℚ) • bU k = 0 := Subtype.ext (funext fun i ↦ by
          simpa using congrFun ((smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD0)) i)
        exact Int.cast_eq_zero.mp
          ((Fintype.linearIndependent_iff.mp bU.linearIndependent) (fun k ↦ (g k : ℚ)) hsumU j)
    simpa using hw.fintype_card_le_finrank

/-- **Rational-to-integral saturation**: `V : Matrix ι ι ℤ` is metabolic over `ℤ` iff
`V.map (Int.castRingHom ℚ)` is metabolic over `ℚ`. -/
theorem isMetabolicSeifertMatrix_iff_map_rat {ι : Type*} [Finite ι] (V : Matrix ι ι ℤ) :
    IsMetabolicSeifertMatrix V ↔ IsMetabolicSeifertMatrix (V.map (Int.castRingHom ℚ)) := by
  cases nonempty_fintype ι; refine ⟨isMetabolicSeifertMatrix_map (Int.castRingHom ℚ), fun hVQ ↦ ?_⟩
  obtain ⟨U, hUdim, hUiso⟩ := (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic _).mp hVQ
  let L : Submodule ℤ (ι → ℤ) := (U.restrictScalars ℤ).comap intToRatVec
  have htf : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ L) := Module.IsTorsionFree.mk fun r hr x y hxy ↦ by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    have hxy' : r • z ∈ L := by
      rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hz, smul_sub, sub_eq_zero]
    rw [← sub_eq_zero, ← hz, Submodule.Quotient.mk_eq_zero]
    have hzU : (r : ℚ)⁻¹ • intToRatVec (r • z) ∈ U := U.smul_mem (r : ℚ)⁻¹ hxy'
    rwa [show intToRatVec (r • z) =
      (r : ℚ) • intToRatVec z from funext fun i ↦ by simp [intToRatVec],
      smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hr.ne_zero), one_smul] at hzU
  have : Module.Free ℤ ((ι → ℤ) ⧸ L) := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ ((ι → ℤ) ⧸ L)
  let s : ((ι → ℤ) ⧸ L) →ₗ[ℤ] (ι → ℤ) := bQ.constr ℤ fun j ↦ Quotient.out (bQ j)
  have hsec : L.mkQ.comp s = LinearMap.id := bQ.ext fun j ↦ by simp [s]
  have hLK : IsCompl L (LinearMap.range s) := IsCompl.of_eq
    (by rw [Submodule.eq_bot_iff]; rintro x ⟨hxL, q, rfl⟩
        have hq : L.mkQ (s q) = q := DFunLike.congr_fun hsec q
        rw [hq.symm.trans ((Submodule.Quotient.mk_eq_zero L).mpr hxL), map_zero])
    (by rw [Submodule.eq_top_iff']; intro x
        have hsub : x - s (L.mkQ x) ∈ L := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
          have h : L.mkQ (s (L.mkQ x)) = L.mkQ x := DFunLike.congr_fun hsec (L.mkQ x)
          rw [h, sub_self]
        exact (sub_add_cancel x (s (L.mkQ x))) ▸ Submodule.add_mem_sup hsub ⟨L.mkQ x, rfl⟩)
  have hLdim := finrank_comap_intToRatVec_eq U; have hsum := finrank_pi_eq_of_isCompl hLK
  rw [hLdim, hUdim] at hsum
  refine (isMetabolicSeifertMatrix_iff_exists_isCompl_metabolizer V).mpr
    ⟨L, LinearMap.range s, hLK, by rw [hLdim]; omega, fun x hx y hy ↦
      Int.cast_injective (α := ℚ) ?_⟩
  exact (show intToRatVec x ⬝ᵥ V.map (Int.castRingHom ℚ) *ᵥ intToRatVec y =
    ((x ⬝ᵥ V *ᵥ y : ℤ) : ℚ) from by simp [intToRatVec, dotProduct, mulVec]).symm.trans
      (hUiso _ hx _ hy)

/-- `Fin n` specialization of rational-to-integral saturation for metabolic Seifert matrices. -/
theorem isMetabolicSeifertMatrix_fin_iff_map_rat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    IsMetabolicSeifertMatrix V ↔ IsMetabolicSeifertMatrix (V.map (Int.castRingHom ℚ)) :=
  isMetabolicSeifertMatrix_iff_map_rat V

private lemma nondegenerate_toBilin'_of_det_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} (hA : A.det ≠ 0) : A.toBilin'.Nondegenerate := by
  have hAu := hA.isUnit; refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxA : x ᵥ* A = 0 := funext fun j ↦ by
      simpa [Matrix.toBilin'_apply', vecMul, dotProduct, mulVec, Pi.single_apply] using
        hx (Pi.single j 1)
    rw [← vecMul_one x, ← Matrix.mul_nonsing_inv A hAu, ← vecMul_vecMul, hxA, zero_vecMul]
  · have hAy : A *ᵥ y = 0 := funext fun i ↦ by
      simpa [Matrix.toBilin'_apply'] using hy (Pi.single i 1)
    rw [← one_mulVec y, ← Matrix.nonsing_inv_mul A hAu, ← mulVec_mulVec, hAy, mulVec_zero]

private lemma bilinearForm_comp_equiv_nondegenerate {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {B₀ : LinearMap.BilinForm K V₁} (hB₀ : B₀.Nondegenerate) (e : V₁ ≃ₗ[K] V₂) :
    (B₀.comp e.symm.toLinearMap e.symm.toLinearMap).Nondegenerate :=
  ⟨fun x hx ↦ e.symm.injective (by rw [map_zero]; exact hB₀.1 _ fun y ↦ by simpa using hx (e y)),
   fun y hy ↦ e.symm.injective (by rw [map_zero]; exact hB₀.2 _ fun x ↦ by simpa using hy (e x))⟩

private lemma finrank_inf_orthogonal_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (W L' : Submodule K V) (hW : B.orthogonal W = W) :
    Module.finrank K ↥(W ⊓ B.orthogonal L') + Module.finrank K W + Module.finrank K L' =
      Module.finrank K V + Module.finrank K ↥(W ⊓ L') := by
  have h1 : W ⊓ B.orthogonal L' = B.orthogonal (W ⊔ L') := by
    ext z; simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_sup]
    refine ⟨fun ⟨ha, hb⟩ _ hz ↦ ?_, fun hz ↦ ⟨?_, fun v hv ↦ hz v ⟨0, Submodule.zero_mem _, v, hv,
      zero_add v⟩⟩⟩
    · rw [← hW] at ha; rcases hz with ⟨u, hu, v, hv, rfl⟩
      rw [map_add, LinearMap.add_apply, ha u hu, hb v hv, add_zero]
    · rw [← hW]; exact fun u hu ↦ hz u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB (W ⊔ L')
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq W L'
  have hle := Submodule.finrank_le (W ⊔ L'); rw [h1]; omega

private lemma orthogonal_eq_of_le_of_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    {W U : Submodule K V} (hle : U ≤ B.orthogonal W)
    (hdim : Module.finrank K W + Module.finrank K U = Module.finrank K V) : B.orthogonal W = U := by
  have ho := LinearMap.BilinForm.finrank_orthogonal hB W
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma dotProduct_transpose_mulVec {K ι : Type*} [CommRing K] [Fintype ι]
    (A : Matrix ι ι K) (x y : ι → K) : x ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma sumArrowEquiv_symm_dotProduct_fromBlocks_zero {K ι κ : Type*} [CommRing K]
    [Fintype ι] [Fintype κ] (V : Matrix ι ι K) (M : Matrix κ κ K) (z₁ z₂ : (ι → K) × (κ → K)) :
    (LinearEquiv.sumArrowLequivProdArrow ι κ K K).symm z₁ ⬝ᵥ
        (Matrix.fromBlocks V 0 0 M) *ᵥ (LinearEquiv.sumArrowLequivProdArrow ι κ K K).symm z₂ =
      z₁.1 ⬝ᵥ V *ᵥ z₂.1 + z₁.2 ⬝ᵥ M *ᵥ z₂.2 := by
  have he : ∀ (x : ι → K) (y : κ → K),
      (LinearEquiv.sumArrowLequivProdArrow ι κ K K).symm (x, y) = Sum.elim x y :=
    fun _ _ ↦ by ext (_ | _) <;> rfl
  rw [he, he, fromBlocks_mulVec, sumElim_dotProduct_sumElim]; simp

private lemma det_fromBlocks_sub_transpose {K ι κ : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (V : Matrix ι ι K) (M : Matrix κ κ K) :
    (Matrix.fromBlocks V 0 0 M - (Matrix.fromBlocks V 0 0 M)ᵀ).det =
      (V - Vᵀ).det * (M - Mᵀ).det := by
  rw [show Matrix.fromBlocks V 0 0 M - (Matrix.fromBlocks V 0 0 M)ᵀ =
      Matrix.fromBlocks (V - Vᵀ) 0 0 (M - Mᵀ) from by ext (i | i) (j | j) <;> simp,
    Matrix.det_fromBlocks_zero₂₁]

private lemma exists_halfRank_isotropic_of_symplectic_quotient {K ι β : Type*} [Field K]
    [Fintype ι] {V : Matrix ι ι K} {B : LinearMap.BilinForm K ((ι → K) × (β → K))}
    [FiniteDimensional K ((ι → K) × (β → K))] (hB : B.Nondegenerate)
    {W L' U' : Submodule K ((ι → K) × (β → K))} (g : ℕ) (hcardV : Fintype.card ι = 2 * g)
    (hdimProd : Module.finrank K ((ι → K) × (β → K)) = 2 * g + 2 * Module.finrank K L')
    (hW_orth : B.orthogonal W = W) (hW_dim : Module.finrank K W = g + Module.finrank K L')
    (hL'_orth : B.orthogonal L' = U')
    (hproj_iso : ∀ z₁ ∈ W ⊓ U', ∀ z₂ ∈ W ⊓ U', z₁.1 ⬝ᵥ V *ᵥ z₂.1 = 0)
    (hker : (LinearMap.fst K (ι → K) (β → K)).comp (W ⊓ U').subtype |>.ker ≃ₗ[K] ↥(W ⊓ L')) :
    IsMetabolicSeifertMatrix V := by
  have h1 := finrank_inf_orthogonal_eq hB W L' hW_orth; rw [hL'_orth, hW_dim, hdimProd] at h1
  let π := (LinearMap.fst K (ι → K) (β → K)).comp (W ⊓ U').subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [show Module.finrank K π.ker = Module.finrank K ↥(W ⊓ L') from hker.finrank_eq] at hrn
  refine (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic V).mpr
    ⟨π.range, by rw [hcardV]; omega, ?_⟩
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩; exact hproj_iso z₁.1 z₁.2 z₂.1 z₂.2

/-- **Levine's cancellation lemma over a field `K`**: if `V` and `M` have invertible
skew-symmetric intersection forms, `M` is metabolic, and `fromBlocks V 0 0 M` is metabolic,
then `V` is metabolic. -/
theorem isMetabolicSeifertMatrix_of_fromBlocks_zero {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {V : Matrix ι ι K} {M : Matrix κ κ K}
    (hVdet : (V - Vᵀ).det ≠ 0) (hMdet : (M - Mᵀ).det ≠ 0) (hM : IsMetabolicSeifertMatrix M)
    (hVM : IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 M)) : IsMetabolicSeifertMatrix V := by
  obtain ⟨h, hcardM⟩ := hM.exists_card_eq_two_mul; obtain ⟨m, hcardVM⟩ := hVM.exists_card_eq_two_mul
  rw [Fintype.card_sum, hcardM] at hcardVM; obtain ⟨g, hg⟩ : ∃ g : ℕ, m = g + h := ⟨m - h, by omega⟩
  have hcardV : Fintype.card ι = 2 * g := by omega
  obtain ⟨L, hLdim, hLiso⟩ := (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic M).mp hM
  obtain ⟨W₀, hW₀dim, hW₀iso⟩ :=
    (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic (Matrix.fromBlocks V 0 0 M)).mp hVM
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ K K
  let W : Submodule K ((ι → K) × (κ → K)) := W₀.map e.toLinearMap
  have hWdim : Module.finrank K W = g + h := by
    have h1 := (e.submoduleMap W₀).symm.finrank_eq
    rw [Fintype.card_sum, hcardV, hcardM] at hW₀dim; change Module.finrank K W = _ at h1; omega
  have hWiso : ∀ z₁ ∈ W, ∀ z₂ ∈ W, z₁.1 ⬝ᵥ V *ᵥ z₂.1 + z₁.2 ⬝ᵥ M *ᵥ z₂.2 = 0 := by
    rintro z₁ ⟨w₁, hw₁, rfl⟩ z₂ ⟨w₂, hw₂, rfl⟩
    have hp := sumArrowEquiv_symm_dotProduct_fromBlocks_zero V M (e w₁) (e w₂)
    rw [LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] at hp; exact hp ▸ hW₀iso w₁ hw₁ w₂ hw₂
  let B : LinearMap.BilinForm K ((ι → K) × (κ → K)) :=
    ((Matrix.fromBlocks V 0 0 M - (Matrix.fromBlocks V 0 0 M)ᵀ).toBilin').comp
      e.symm.toLinearMap e.symm.toLinearMap
  have hB_apply : ∀ z₁ z₂ : (ι → K) × (κ → K), B z₁ z₂ =
      (z₁.1 ⬝ᵥ V *ᵥ z₂.1 - z₂.1 ⬝ᵥ V *ᵥ z₁.1) + (z₁.2 ⬝ᵥ M *ᵥ z₂.2 - z₂.2 ⬝ᵥ M *ᵥ z₁.2) :=
    fun z₁ z₂ ↦ by
      simp only [B, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, Matrix.toBilin'_apply',
        Matrix.sub_mulVec, dotProduct_sub]
      rw [dotProduct_transpose_mulVec, sumArrowEquiv_symm_dotProduct_fromBlocks_zero,
        sumArrowEquiv_symm_dotProduct_fromBlocks_zero]; ring
  have hB_nondeg : B.Nondegenerate := bilinearForm_comp_equiv_nondegenerate
    (nondegenerate_toBilin'_of_det_ne_zero
      (by rw [det_fromBlocks_sub_transpose]; exact mul_ne_zero hVdet hMdet)) e
  have hdimProd : Module.finrank K ((ι → K) × (κ → K)) = 2 * g + 2 * h := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hcardV, hcardM]
  have hW_orth : B.orthogonal W = W := orthogonal_eq_of_le_of_finrank hB_nondeg
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      change B z₂ z₁ = 0; rw [hB_apply]
      linear_combination hWiso z₂ hz₂ z₁ hz₁ - hWiso z₁ hz₁ z₂ hz₂)
    (by rw [hdimProd, hWdim]; omega)
  let L' : Submodule K ((ι → K) × (κ → K)) := L.map (LinearMap.inr K (ι → K) (κ → K))
  let EL : Submodule K ((ι → K) × (κ → K)) := (⊤ : Submodule K (ι → K)).prod L
  have hL'_dim : Module.finrank K L' = h := by
    rw [(Submodule.equivMapOfInjective _ LinearMap.inr_injective L).symm.finrank_eq]; omega
  have hEL_dim : Module.finrank K EL = 2 * g + h := by
    let eEL : EL ≃ₗ[K] (ι → K) × L :=
      { toFun := fun z ↦ (z.1.1, ⟨z.1.2, z.2.2⟩), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, invFun := fun p ↦ ⟨(p.1, p.2.1), trivial, p.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [eEL.finrank_eq, Module.finrank_prod, Module.finrank_pi, hcardV]; omega
  have hL'_orth : B.orthogonal L' = EL := orthogonal_eq_of_le_of_finrank hB_nondeg
    (by rintro ⟨x₁, y₁⟩ ⟨_, hy₁⟩ ⟨x₂, y₂⟩ ⟨y, hy, hxy⟩
        obtain ⟨rfl, rfl⟩ : 0 = x₂ ∧ y = y₂ := Prod.ext_iff.mp hxy
        rw [hB_apply]; simp [hLiso y hy y₁ hy₁, hLiso y₁ hy₁ y hy])
    (by rw [hdimProd, hL'_dim, hEL_dim]; omega)
  exact exists_halfRank_isotropic_of_symplectic_quotient hB_nondeg g hcardV
    (by rw [hdimProd, hL'_dim]) hW_orth (by omega) hL'_orth
    (fun z₁ ⟨hz₁W, _, hy₁L⟩ z₂ ⟨hz₂W, _, hy₂L⟩ ↦ by
      simpa [hLiso z₁.2 hy₁L z₂.2 hy₂L] using hWiso z₁ hz₁W z₂ hz₂W)
    { toFun := fun z ↦ ⟨z.1.1, z.1.2.1, z.1.1.2, z.1.2.2.2,
        Prod.ext (LinearMap.mem_ker.mp z.2).symm rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨z.1, z.2.1, trivial, by
        rcases z.2.2 with ⟨y', hy', hxy⟩; exact (Prod.ext_iff.mp hxy).2 ▸ hy'⟩,
        by rcases z.2.2 with ⟨y', hy', hxy⟩; simp [(Prod.ext_iff.mp hxy).1.symm]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- **Levine's cancellation lemma over `ℤ`**: if `V` and `M` have nonsingular skew-symmetric forms,
`M` is metabolic, and `fromBlocks V 0 0 M` is metabolic, then `V` is metabolic. -/
theorem isMetabolicSeifertMatrix_of_fromBlocks_zero_int {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι ℤ} {M : Matrix κ κ ℤ}
    (hVdet : (V - Vᵀ).det ≠ 0) (hMdet : (M - Mᵀ).det ≠ 0) (hM : IsMetabolicSeifertMatrix M)
    (hVM : IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 M)) : IsMetabolicSeifertMatrix V := by
  rw [isMetabolicSeifertMatrix_iff_map_rat]; let φ := Int.castRingHom ℚ
  have hVMQ : IsMetabolicSeifertMatrix (Matrix.fromBlocks (V.map φ) 0 0 (M.map φ)) := by
    rw [show Matrix.fromBlocks (V.map φ) 0 0 (M.map φ) = (Matrix.fromBlocks V 0 0 M).map φ by
      simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ)]]
    exact isMetabolicSeifertMatrix_map φ hVM
  exact isMetabolicSeifertMatrix_of_fromBlocks_zero (det_map_sub_transpose_ne_zero hVdet φ)
    (det_map_sub_transpose_ne_zero hMdet φ) (isMetabolicSeifertMatrix_map φ hM) hVMQ

end SaturationAndCancellation

/-! ### 3. Enlargement reduction and `S`-equivalence invariance of metabolicity -/

section EnlargementReduction

private lemma sumArrowEquiv_symm_dotProduct_enlargeColumn {K ι : Type*} [CommRing K] [Fintype ι]
    (V : Matrix ι ι K) (ξ : ι → K) (z₁ z₂ : (ι → K) × (Fin 2 → K)) :
    (LinearEquiv.sumArrowLequivProdArrow ι (Fin 2) K K).symm z₁ ⬝ᵥ
        TauCeti.KnotTheory.enlargeColumn V ξ *ᵥ
          (LinearEquiv.sumArrowLequivProdArrow ι (Fin 2) K K).symm z₂ =
      z₁.1 ⬝ᵥ V *ᵥ z₂.1 + (z₁.1 ⬝ᵥ ξ) * z₂.2 0 + z₁.2 0 * z₂.2 1 := by
  have he : ∀ (x : ι → K) (y : Fin 2 → K),
      (LinearEquiv.sumArrowLequivProdArrow ι (Fin 2) K K).symm (x, y) = Sum.elim x y :=
    fun _ _ ↦ by ext (_ | _) <;> rfl
  have hξ : (∑ i, z₁.1 i * ξ i) * z₂.2 0 = ∑ a₁, z₁.1 a₁ * (ξ a₁ * z₂.2 0) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [he, he]; simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, TauCeti.KnotTheory.enlargeColumn_apply_inl_inl,
    TauCeti.KnotTheory.enlargeColumn_apply_inl_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inl_inr_one,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_inl,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_zero_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_zero_inr_one,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_one_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_one_inr_one,
    mul_add, Finset.sum_add_distrib, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [hξ]; ring

private lemma isMetabolicSeifertMatrix_of_enlargeColumn_field {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι K} (hVdet : (V - Vᵀ).det ≠ 0) (ξ : ι → K)
    (hM : IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeColumn V ξ)) :
    IsMetabolicSeifertMatrix V := by
  let M := TauCeti.KnotTheory.enlargeColumn V ξ
  obtain ⟨m, hcardM⟩ := hM.exists_card_eq_two_mul; rw [Fintype.card_sum, Fintype.card_fin] at hcardM
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, m = g + 1 := ⟨m - 1, by omega⟩
  have hcardV : Fintype.card ι = 2 * g := by omega
  obtain ⟨W₀, hW₀dim, hW₀iso⟩ := (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic M).mp hM
  let e := LinearEquiv.sumArrowLequivProdArrow ι (Fin 2) K K
  let W : Submodule K ((ι → K) × (Fin 2 → K)) := W₀.map e.toLinearMap
  have hWdim : Module.finrank K W = g + 1 := by
    have h1 := (e.submoduleMap W₀).symm.finrank_eq
    rw [Fintype.card_sum, Fintype.card_fin, hcardV] at hW₀dim; change Module.finrank K W = _ at h1
    omega
  have hWiso : ∀ z₁ ∈ W, ∀ z₂ ∈ W,
      z₁.1 ⬝ᵥ V *ᵥ z₂.1 + (z₁.1 ⬝ᵥ ξ) * z₂.2 0 + z₁.2 0 * z₂.2 1 = 0 := by
    rintro z₁ ⟨w₁, hw₁, rfl⟩ z₂ ⟨w₂, hw₂, rfl⟩
    have hp := sumArrowEquiv_symm_dotProduct_enlargeColumn V ξ (e w₁) (e w₂)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hp
    exact hp ▸ hW₀iso w₁ hw₁ w₂ hw₂
  let B : LinearMap.BilinForm K ((ι → K) × (Fin 2 → K)) :=
    ((M - Mᵀ).toBilin').comp e.symm.toLinearMap e.symm.toLinearMap
  have hB_apply : ∀ z₁ z₂ : (ι → K) × (Fin 2 → K),
      B z₁ z₂ = (z₁.1 ⬝ᵥ V *ᵥ z₂.1 - z₂.1 ⬝ᵥ V *ᵥ z₁.1) +
        ((z₁.1 ⬝ᵥ ξ) * z₂.2 0 - (z₂.1 ⬝ᵥ ξ) * z₁.2 0) + (z₁.2 0 * z₂.2 1 - z₂.2 0 * z₁.2 1) :=
    fun z₁ z₂ ↦ by
      simp only [B, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, Matrix.toBilin'_apply',
        Matrix.sub_mulVec, dotProduct_sub]
      rw [dotProduct_transpose_mulVec, sumArrowEquiv_symm_dotProduct_enlargeColumn,
        sumArrowEquiv_symm_dotProduct_enlargeColumn]; ring
  have hB_nondeg : B.Nondegenerate := by
    have hdet : (M - Mᵀ).det = (V - Vᵀ).det := by
      rw [← TauCeti.KnotTheory.eval₂_one_alexander, TauCeti.KnotTheory.alexander_enlargeColumn,
        TauCeti.KnotTheory.eval₂_one_alexander]
    exact bilinearForm_comp_equiv_nondegenerate
      (nondegenerate_toBilin'_of_det_ne_zero (hdet ▸ hVdet)) e
  have hdimProd : Module.finrank K ((ι → K) × (Fin 2 → K)) = 2 * g + 2 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hcardV, Fintype.card_fin]
  have hW_orth : B.orthogonal W = W := orthogonal_eq_of_le_of_finrank hB_nondeg
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      change B z₂ z₁ = 0; rw [hB_apply]
      linear_combination hWiso z₂ hz₂ z₁ hz₁ - hWiso z₁ hz₁ z₂ hz₂)
    (by rw [hdimProd, hWdim]; omega)
  let v₁ : (ι → K) × (Fin 2 → K) := (0, ![0, 1])
  let L' : Submodule K ((ι → K) × (Fin 2 → K)) := K ∙ v₁
  have hL'_dim : Module.finrank K L' = 1 := finrank_span_singleton fun h ↦ by
    have := congrFun (congrArg Prod.snd h) 1; simp [v₁] at this
  have hH_zero : ∀ z ∈ B.orthogonal L', z.2 0 = 0 := fun z hz ↦ by
    have h0 := hz v₁ (Submodule.mem_span_singleton_self v₁)
    simp only [hB_apply, v₁, zero_dotProduct, zero_mul, mul_zero, Matrix.mulVec_zero,
      dotProduct_zero, neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      zero_sub, zero_add] at h0
    exact neg_eq_zero.mp h0
  exact exists_halfRank_isotropic_of_symplectic_quotient hB_nondeg g hcardV
    (by rw [hdimProd, hL'_dim]) hW_orth (by rw [hWdim, hL'_dim])
    (rfl : B.orthogonal L' = B.orthogonal L')
    (fun z₁ ⟨hz₁W, hz₁H⟩ z₂ ⟨hz₂W, hz₂H⟩ ↦ by
      have h12 := hWiso z₁ hz₁W z₂ hz₂W
      rwa [hH_zero _ hz₁H, hH_zero _ hz₂H, mul_zero, zero_mul, add_zero, add_zero] at h12)
    { toFun := fun z ↦ ⟨z.1.1, z.1.2.1, Submodule.mem_span_singleton.mpr ⟨z.1.1.2 1,
        Prod.ext (by have hx0 : z.1.1.1 = 0 := LinearMap.mem_ker.mp z.2; ext i; simp [v₁, hx0])
          (by ext i; fin_cases i
              · change z.1.1.2 1 • (![0, 1] : Fin 2 → K) 0 = z.1.1.2 0; simp [hH_zero z.1.1 z.1.2.2]
              · change z.1.1.2 1 • (![0, 1] : Fin 2 → K) 1 = z.1.1.2 1; simp)⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨z.1, z.2.1, fun w hw ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2.2
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [← hc, hB_apply, v₁]⟩,
        by obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2.2
           change z.1.1 = 0; simp [← hc, v₁]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Elementary column enlargement preserves and reflects metabolicity over `ℤ` when
`(V - Vᵀ).det ≠ 0`. -/
theorem isMetabolicSeifertMatrix_enlargeColumn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hVdet : (V - Vᵀ).det ≠ 0) (ξ : ι → ℤ) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeColumn V ξ) ↔
      IsMetabolicSeifertMatrix V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.enlargeColumn ξ⟩
  rw [isMetabolicSeifertMatrix_iff_map_rat] at h ⊢; let φ := Int.castRingHom ℚ
  have hmap : (TauCeti.KnotTheory.enlargeColumn V ξ).map φ =
      TauCeti.KnotTheory.enlargeColumn (V.map φ) (fun i ↦ φ (ξ i)) := by
    ext (i | i) (j | j)
    · simp
    · fin_cases j <;> simp
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp
  rw [hmap] at h
  exact isMetabolicSeifertMatrix_of_enlargeColumn_field
    (det_map_sub_transpose_ne_zero hVdet φ) (fun i ↦ φ (ξ i)) h
/-- Elementary row enlargement preserves and reflects metabolicity over `ℤ` when
`(V - Vᵀ).det ≠ 0`. -/
theorem isMetabolicSeifertMatrix_enlargeRow_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hVdet : (V - Vᵀ).det ≠ 0) (η : ι → ℤ) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeRow V η) ↔ IsMetabolicSeifertMatrix V := by
  rw [TauCeti.KnotTheory.enlargeRow_def, isMetabolicSeifertMatrix_transpose_iff]
  have hVT : (Vᵀ - (Vᵀ)ᵀ).det ≠ 0 := by
    rw [show Vᵀ - (Vᵀ)ᵀ = -(V - Vᵀ) from by ext i j; simp, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hVdet
  rw [isMetabolicSeifertMatrix_enlargeColumn_iff hVT η, isMetabolicSeifertMatrix_transpose_iff]
/-- Canonically reindexed column enlargement preserves and reflects metabolicity over `ℤ`. -/
theorem isMetabolicSeifertMatrix_enlargeColumnFin_iff {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hVdet : (V - Vᵀ).det ≠ 0) (ξ : Fin n → ℤ) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeColumnFin V ξ) ↔
      IsMetabolicSeifertMatrix V := by
  rw [TauCeti.KnotTheory.enlargeColumnFin_def, isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_enlargeColumn_iff hVdet ξ
/-- Canonically reindexed row enlargement preserves and reflects metabolicity over `ℤ`. -/
theorem isMetabolicSeifertMatrix_enlargeRowFin_iff {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hVdet : (V - Vᵀ).det ≠ 0) (η : Fin n → ℤ) :
    IsMetabolicSeifertMatrix (TauCeti.KnotTheory.enlargeRowFin V η) ↔
      IsMetabolicSeifertMatrix V := by
  rw [TauCeti.KnotTheory.enlargeRowFin_def, isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_enlargeRow_iff hVdet η
/-- Elementary `S`-equivalence moves preserve and reflect metabolicity when
`(X.2 - X.2ᵀ).det ≠ 0`. -/
theorem isMetabolicSeifertMatrix_iff_of_isMove {X Y : TauCeti.KnotTheory.IntegralSquareMatrix}
    (h : X.IsMove Y) (hdet : (X.2 - X.2ᵀ).det ≠ 0) :
    IsMetabolicSeifertMatrix X.2 ↔ IsMetabolicSeifertMatrix Y.2 := by
  cases h with
  | congr V P hP => exact (isMetabolicSeifertMatrix_congr_iff hP V).symm
  | enlargeColumn V ξ => exact (isMetabolicSeifertMatrix_enlargeColumnFin_iff hdet ξ).symm
  | enlargeRow V η => exact (isMetabolicSeifertMatrix_enlargeRowFin_iff hdet η).symm
private lemma det_sub_transpose_eq_of_sEquivalent
    {X Y : TauCeti.KnotTheory.IntegralSquareMatrix} (h : X.SEquivalent Y) :
    (X.2 - X.2ᵀ).det = (Y.2 - Y.2ᵀ).det := by
  rw [← TauCeti.KnotTheory.eval₂_one_alexander, h.alexander_eq,
    TauCeti.KnotTheory.eval₂_one_alexander]
/-- `S`-equivalence preserves and reflects metabolicity when `(X.2 - X.2ᵀ).det ≠ 0`. -/
theorem isMetabolicSeifertMatrix_iff_of_sEquivalent {X Y : TauCeti.KnotTheory.IntegralSquareMatrix}
    (h : X.SEquivalent Y) (hdet : (X.2 - X.2ᵀ).det ≠ 0) :
    IsMetabolicSeifertMatrix X.2 ↔ IsMetabolicSeifertMatrix Y.2 := by
  suffices H : (X.2 - X.2ᵀ).det ≠ 0 →
      (IsMetabolicSeifertMatrix X.2 ↔ IsMetabolicSeifertMatrix Y.2) from H hdet
  refine TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.induction
    (fun hmove hX ↦ isMetabolicSeifertMatrix_iff_of_isMove hmove hX) (fun _ _ ↦ Iff.rfl)
    (fun hAB ih hB ↦ (ih (det_sub_transpose_eq_of_sEquivalent hAB ▸ hB)).symm)
    (fun hAB _ ihAB ihBC hA ↦
      (ihAB hA).trans (ihBC ((det_sub_transpose_eq_of_sEquivalent hAB).symm ▸ hA))) h
/-- On any integral square matrix `X` with `(X.2 - X.2ᵀ).det ≠ 0`, algebraic sliceness is
equivalent to metabolicity of `X.2`. -/
theorem isAlgebraicallySlice_iff_isMetabolicSeifertMatrix_of_det_ne_zero
    {X : TauCeti.KnotTheory.IntegralSquareMatrix} (hdet : (X.2 - X.2ᵀ).det ≠ 0) :
    X.IsAlgebraicallySlice ↔ IsMetabolicSeifertMatrix X.2 :=
  ⟨fun ⟨_, hXY, hY⟩ ↦ (isMetabolicSeifertMatrix_iff_of_sEquivalent hXY hdet).mpr hY,
    fun h ↦ h.isAlgebraicallySlice⟩

end EnlargementReduction

/-! ### 4. Knot Seifert matrices and Levine's `AlgebraicConcordanceGroup` -/

section AlgebraicConcordance

/-- The genus-one Seifert matrix `!![a, 0; -1, -a]` of the negative amphicheiral family. -/
@[expose] def negAmphicheiralMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![a, 0], ![-1, -a]]
/-- Defining formula for `negAmphicheiralMatrix`. -/
theorem negAmphicheiralMatrix_def (a : ℤ) :
    negAmphicheiralMatrix a = Matrix.of ![![a, 0], ![-1, -a]] := rfl
/-- Entrywise evaluation of `negAmphicheiralMatrix`. -/
@[simp] theorem negAmphicheiralMatrix_apply (a : ℤ) (i j : Fin 2) :
    negAmphicheiralMatrix a i j = Matrix.of ![![a, 0], ![-1, -a]] i j := rfl
/-- Mapping `negAmphicheiralMatrix a` into an arbitrary additive group with one. -/
@[simp] theorem map_negAmphicheiralMatrix {S : Type*} [AddGroupWithOne S] (a : ℤ) :
    (negAmphicheiralMatrix a).map ((↑) : ℤ → S) = Matrix.of ![![(a : S), 0], ![-1, -(a : S)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Every `negAmphicheiralMatrix a` has unimodular alternating Seifert intersection form. -/
theorem isKnotSeifertMatrix_negAmphicheiralMatrix (a : ℤ) :
    (negAmphicheiralMatrix a - (negAmphicheiralMatrix a)ᵀ).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Any integral square matrix `V` with `det(V - Vᵀ) = 1` has even dimension. -/
theorem even_of_det_sub_transpose_eq_one {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : (V - Vᵀ).det = 1) : Even n := by
  have h1 : (-1 : ℤ) ^ n = 1 := by
    have h := congrArg Matrix.det (show (V - Vᵀ)ᵀ = -(V - Vᵀ) by simp)
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hV, mul_one] at h
    exact h.symm
  exact (neg_one_pow_eq_one_iff_even (by decide)).mp h1

/-- A square integer matrix `val` together with `isKnot : (val.2 - val.2ᵀ).det = 1`. -/
@[ext] structure KnotSeifertMatrix where
  /-- The underlying integral square matrix `(n, V)`. -/
  val : TauCeti.KnotTheory.IntegralSquareMatrix
  /-- Unimodularity of the alternating Seifert intersection form `det(V - Vᵀ) = 1`. -/
  isKnot : (val.2 - val.2ᵀ).det = 1

namespace KnotSeifertMatrix

/-- Construct a `KnotSeifertMatrix` from a finite square integer matrix `V`. -/
@[expose] def ofMatrix {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : (V - Vᵀ).det = 1) : KnotSeifertMatrix := ⟨⟨n, V⟩, hV⟩
/-- Underlying integral square matrix of `ofMatrix V hV`. -/
@[simp] theorem ofMatrix_val {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : (V - Vᵀ).det = 1) : (ofMatrix V hV).val = ⟨n, V⟩ := rfl
/-- The empty `0 × 0` knot Seifert matrix (identity element of `AlgebraicConcordanceGroup`). -/
@[expose] def zero : KnotSeifertMatrix := ⟨⟨0, 0⟩, by simp⟩
instance : Zero KnotSeifertMatrix := ⟨zero⟩
/-- Underlying integral square matrix of `0 : KnotSeifertMatrix`. -/
@[simp] theorem zero_val : (0 : KnotSeifertMatrix).val = ⟨0, 0⟩ := rfl
/-- Orthogonal block sum preserves unimodularity of the Seifert intersection form. -/
theorem isKnot_orthogonalSum {X Y : KnotSeifertMatrix} :
    ((X.val.orthogonalSum Y.val).2 - (X.val.orthogonalSum Y.val).2ᵀ).det = 1 := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩
  rw [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]
  dsimp only
  rw [Matrix.transpose_submatrix, show (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm - (Matrix.fromBlocks A 0 0 B)ᵀ.submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm = (Matrix.fromBlocks A 0 0 B - (Matrix.fromBlocks A 0 0 B)ᵀ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm from rfl,
    Matrix.det_submatrix_equiv_self, det_fromBlocks_sub_transpose, hA, hB, one_mul]
/-- Negation preserves unimodularity of the Seifert intersection form. -/
theorem isKnot_neg {X : KnotSeifertMatrix} : (X.val.neg.2 - X.val.neg.2ᵀ).det = 1 := by
  rcases X with ⟨⟨n, V⟩, hV⟩
  rw [TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk]
  dsimp only
  rw [show -V - (-V)ᵀ = -(V - Vᵀ) by ext i j; simp; ring, Matrix.det_neg, Fintype.card_fin,
    (even_of_det_sub_transpose_eq_one hV).neg_one_pow, one_mul, hV]

/-- Orthogonal block sum of two knot Seifert matrices. -/
@[expose] def add (X Y : KnotSeifertMatrix) : KnotSeifertMatrix :=
  ⟨X.val.orthogonalSum Y.val, isKnot_orthogonalSum⟩
instance : Add KnotSeifertMatrix := ⟨add⟩
/-- Underlying integral square matrix of `X + Y`. -/
@[simp] theorem add_val (X Y : KnotSeifertMatrix) : (X + Y).val = X.val.orthogonalSum Y.val := rfl
/-- Entrywise negation of a knot Seifert matrix (mirror-image orientation reversal). -/
@[expose] def neg (X : KnotSeifertMatrix) : KnotSeifertMatrix := ⟨X.val.neg, isKnot_neg⟩
instance : Neg KnotSeifertMatrix := ⟨neg⟩
/-- Underlying integral square matrix of `-X`. -/
@[simp] theorem neg_val (X : KnotSeifertMatrix) : (-X).val = X.val.neg := rfl
/-- Orthogonal difference `X + (-Y)` of two knot Seifert matrices. -/
@[expose] def sub (X Y : KnotSeifertMatrix) : KnotSeifertMatrix := X + -Y
instance : Sub KnotSeifertMatrix := ⟨sub⟩
/-- Underlying integral square matrix of `X - Y`. -/
@[simp] theorem sub_val (X Y : KnotSeifertMatrix) :
    (X - Y).val = X.val.orthogonalSum Y.val.neg := rfl
/-- Canonical `KnotSeifertMatrix` for the right-handed trefoil `3₁`. -/
@[expose] def trefoil : KnotSeifertMatrix :=
  ofMatrix TauCeti.KnotTheory.trefoilSeifertMatrix (by
    rw [Matrix.det_fin_two]; simp [TauCeti.KnotTheory.trefoilSeifertMatrix_apply])
/-- Underlying integral square matrix of `KnotSeifertMatrix.trefoil`. -/
@[simp] theorem trefoil_val : trefoil.val = ⟨2, TauCeti.KnotTheory.trefoilSeifertMatrix⟩ := rfl
/-- Canonical `KnotSeifertMatrix` for the figure-eight knot `4₁`. -/
@[expose] def figureEight : KnotSeifertMatrix :=
  ofMatrix TauCeti.KnotTheory.figureEightSeifertMatrix (by
    rw [Matrix.det_fin_two]; simp [TauCeti.KnotTheory.figureEightSeifertMatrix_apply])
/-- Underlying integral square matrix of `KnotSeifertMatrix.figureEight`. -/
@[simp] theorem figureEight_val :
    figureEight.val = ⟨2, TauCeti.KnotTheory.figureEightSeifertMatrix⟩ := rfl
/-- Canonical `KnotSeifertMatrix` for the stevedore slice knot `6₁`. -/
@[expose] def stevedore : KnotSeifertMatrix :=
  ofMatrix TauCeti.KnotTheory.stevedoreSeifertMatrix (by
    rw [Matrix.det_fin_two]; simp [TauCeti.KnotTheory.stevedoreSeifertMatrix_apply])
/-- Underlying integral square matrix of `KnotSeifertMatrix.stevedore`. -/
@[simp] theorem stevedore_val :
    stevedore.val = ⟨2, TauCeti.KnotTheory.stevedoreSeifertMatrix⟩ := rfl
/-- Canonical `KnotSeifertMatrix` for the negative amphicheiral family `negAmphicheiralMatrix a`. -/
@[expose] def negAmphicheiral (a : ℤ) : KnotSeifertMatrix :=
  ofMatrix (negAmphicheiralMatrix a) (isKnotSeifertMatrix_negAmphicheiralMatrix a)
/-- Underlying integral square matrix of `KnotSeifertMatrix.negAmphicheiral a`. -/
@[simp] theorem negAmphicheiral_val (a : ℤ) :
    (negAmphicheiral a).val = ⟨2, negAmphicheiralMatrix a⟩ := rfl
/-- For every `X : KnotSeifertMatrix`, `(X.val.2 - X.val.2ᵀ).det = 1 ≠ 0`. -/
theorem det_sub_transpose_ne_zero (X : KnotSeifertMatrix) : (X.val.2 - X.val.2ᵀ).det ≠ 0 := by
  rw [X.isKnot]; exact one_ne_zero
/-- For every `X : KnotSeifertMatrix`, `alexander X.val.2 ≠ 0`. -/
theorem alexander_ne_zero (X : KnotSeifertMatrix) : TauCeti.KnotTheory.alexander X.val.2 ≠ 0 := by
  intro h0; have hev := TauCeti.KnotTheory.eval₂_one_alexander X.val.2
  rw [h0, map_zero, X.isKnot] at hev
  exact zero_ne_one hev
/-- On `KnotSeifertMatrix`, algebraic sliceness is equivalent to metabolicity. -/
theorem isAlgebraicallySlice_iff (X : KnotSeifertMatrix) :
    X.val.IsAlgebraicallySlice ↔ IsMetabolicSeifertMatrix X.val.2 :=
  isAlgebraicallySlice_iff_isMetabolicSeifertMatrix_of_det_ne_zero X.det_sub_transpose_ne_zero

end KnotSeifertMatrix

/-- Two knot Seifert matrices `X` and `Y` are *metabolically concordant* if `X ⊕ (-Y)` is
metabolic. -/
@[expose] def MetabolicConcordant (X Y : KnotSeifertMatrix) : Prop :=
  IsMetabolicSeifertMatrix (X.val.orthogonalSum Y.val.neg).2
/-- Defining formula for `MetabolicConcordant`. -/
theorem metabolicConcordant_def (X Y : KnotSeifertMatrix) :
    MetabolicConcordant X Y = IsMetabolicSeifertMatrix (X.val.orthogonalSum Y.val.neg).2 := rfl
/-- Characterization of `MetabolicConcordant X Y`. -/
theorem metabolicConcordant_iff (X Y : KnotSeifertMatrix) :
    MetabolicConcordant X Y ↔ IsMetabolicSeifertMatrix (X.val.orthogonalSum Y.val.neg).2 := Iff.rfl

private def sum4Swap (A B C D : Type*) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c) | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr (.inl c)
    | .inr (.inl b) => .inl (.inr b) | .inr (.inr d) => .inr (.inr d)
  left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

private lemma isMetabolic_fromBlocks_neg_of_equiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
    {ι : Type*} [Finite ι] (e₁ : ι ≃ Fin m) (e₂ : ι ≃ Fin n)
    (h : ∀ i j, A (e₁ i) (e₁ j) = B (e₂ i) (e₂ j)) :
    IsMetabolicSeifertMatrix (Matrix.fromBlocks A 0 0 (-B)) := by
  let e : ι ⊕ ι ≃ Fin m ⊕ Fin n := Equiv.sumCongr e₁ e₂
  rw [← isMetabolicSeifertMatrix_submatrix_equiv_iff e,
    show (Matrix.fromBlocks A 0 0 (-B)).submatrix e e =
      Matrix.fromBlocks (A.submatrix e₁ e₁) 0 0 (-(A.submatrix e₁ e₁)) from by
      ext (i | i) (j | j) <;> simp [e, h]]
  exact isMetabolicSeifertMatrix_fromBlocks_neg_self _

private lemma det_neg_sub_transpose_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : (A - Aᵀ).det = 1) : (-A - (-A)ᵀ).det ≠ 0 := by
  rw [show -A - (-A)ᵀ = -(A - Aᵀ) from by ext i j; simp; ring, Matrix.det_neg, hA, mul_one]
  exact pow_ne_zero _ (by norm_num)

private lemma metabolicConcordant_iff_fromBlocks {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    {hA : (A - Aᵀ).det = 1} {hB : (B - Bᵀ).det = 1} :
    MetabolicConcordant ⟨⟨m, A⟩, hA⟩ ⟨⟨n, B⟩, hB⟩ ↔
      IsMetabolicSeifertMatrix (Matrix.fromBlocks A 0 0 (-B)) := by
  simp [metabolicConcordant_iff, TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]

/-- Reflexivity of `MetabolicConcordant`. -/
theorem metabolicConcordant_refl (X : KnotSeifertMatrix) : MetabolicConcordant X X := by
  rcases X with ⟨⟨m, A⟩, hA⟩
  exact metabolicConcordant_iff_fromBlocks.mpr (isMetabolicSeifertMatrix_fromBlocks_neg_self A)
/-- Symmetry of `MetabolicConcordant`. -/
theorem metabolicConcordant_symm {X Y : KnotSeifertMatrix} (h : MetabolicConcordant X Y) :
    MetabolicConcordant Y X := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩
  rw [metabolicConcordant_iff_fromBlocks] at h ⊢; rw [← isMetabolicSeifertMatrix_neg_iff] at h
  rwa [show Matrix.fromBlocks B 0 0 (-A) =
      (-(Matrix.fromBlocks A 0 0 (-B))).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) from by
      ext (i | i) (j | j) <;> simp, isMetabolicSeifertMatrix_submatrix_equiv_iff]
/-- Transitivity of `MetabolicConcordant`, via `V ⊕ (-V)` metabolicity and Levine's cancellation. -/
theorem metabolicConcordant_trans {X Y Z : KnotSeifertMatrix} (hXY : MetabolicConcordant X Y)
    (hYZ : MetabolicConcordant Y Z) : MetabolicConcordant X Z := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩; rcases Z with ⟨⟨p, C⟩, hC⟩
  rw [metabolicConcordant_iff_fromBlocks] at hXY hYZ ⊢
  let V := Matrix.fromBlocks A 0 0 (-C); let M := Matrix.fromBlocks (-B) 0 0 B
  have hVdet : (V - Vᵀ).det ≠ 0 := by
    rw [det_fromBlocks_sub_transpose, hA, one_mul]
    exact det_neg_sub_transpose_ne_zero hC
  have hMdet : (M - Mᵀ).det ≠ 0 := by
    rw [det_fromBlocks_sub_transpose, hB, mul_one]
    exact det_neg_sub_transpose_ne_zero hB
  have hM : IsMetabolicSeifertMatrix M := by
    rw [show M = (Matrix.fromBlocks B 0 0 (-B)).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)
      from by ext (i | i) (j | j) <;> simp [M], isMetabolicSeifertMatrix_submatrix_equiv_iff]
    exact isMetabolicSeifertMatrix_fromBlocks_neg_self B
  let σ : (Fin m ⊕ Fin p) ⊕ (Fin n ⊕ Fin n) ≃ (Fin m ⊕ Fin n) ⊕ (Fin n ⊕ Fin p) :=
    (sum4Swap (Fin m) (Fin p) (Fin n) (Fin n)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin p) (Fin n)))
  have hVM : IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 M) := by
    rw [show Matrix.fromBlocks V 0 0 M = (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (-B)) 0 0
          (Matrix.fromBlocks B 0 0 (-C))).submatrix σ σ from by
          ext i j; rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> rfl,
      isMetabolicSeifertMatrix_submatrix_equiv_iff]
    exact isMetabolicSeifertMatrix_fromBlocks_zero hXY hYZ
  exact isMetabolicSeifertMatrix_of_fromBlocks_zero_int hVdet hMdet hM hVM
/-- `MetabolicConcordant` is an equivalence relation on `KnotSeifertMatrix`. -/
theorem metabolicConcordant_equivalence : Equivalence MetabolicConcordant :=
  ⟨metabolicConcordant_refl, metabolicConcordant_symm, metabolicConcordant_trans⟩
/-- On `KnotSeifertMatrix`, metabolic concordance coincides with `AlgebraicallyConcordant`. -/
theorem metabolicConcordant_iff_algebraicallyConcordant (X Y : KnotSeifertMatrix) :
    MetabolicConcordant X Y ↔ X.val.AlgebraicallyConcordant Y.val := by
  rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff]
  exact (isAlgebraicallySlice_iff_isMetabolicSeifertMatrix_of_det_ne_zero
    (X - Y).det_sub_transpose_ne_zero).symm
/-- `S`-equivalent knot Seifert matrices are metabolically concordant. -/
theorem metabolicConcordant_of_sEquivalent {X Y : KnotSeifertMatrix}
    (h : X.val.SEquivalent Y.val) : MetabolicConcordant X Y :=
  (metabolicConcordant_iff_algebraicallyConcordant X Y).mpr
    (TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.of_sEquivalent h
      (TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.refl Y.val)
      (TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl Y.val))
/-- Compatibility of `MetabolicConcordant` with orthogonal sum. -/
theorem metabolicConcordant_add {X₁ Y₁ X₂ Y₂ : KnotSeifertMatrix}
    (h₁ : MetabolicConcordant X₁ Y₁) (h₂ : MetabolicConcordant X₂ Y₂) :
    MetabolicConcordant (X₁ + X₂) (Y₁ + Y₂) := by
  rcases X₁ with ⟨⟨m₁, A₁⟩, hA₁⟩; rcases Y₁ with ⟨⟨n₁, B₁⟩, hB₁⟩
  rcases X₂ with ⟨⟨m₂, A₂⟩, hA₂⟩; rcases Y₂ with ⟨⟨n₂, B₂⟩, hB₂⟩
  rw [metabolicConcordant_iff_fromBlocks] at h₁ h₂
  change IsMetabolicSeifertMatrix _; simp only [KnotSeifertMatrix.add_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk, isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e := Equiv.sumCongr (finSumFinEquiv (m := m₁) (n := m₂)) (finSumFinEquiv (m := n₁) (n := n₂))
  rw [← isMetabolicSeifertMatrix_submatrix_equiv_iff e,
    show (Matrix.fromBlocks ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) 0 0
      (-((Matrix.fromBlocks B₁ 0 0 B₂).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm))).submatrix e e =
      (Matrix.fromBlocks (Matrix.fromBlocks A₁ 0 0 (-B₁)) 0 0
        (Matrix.fromBlocks A₂ 0 0 (-B₂))).submatrix
        (sum4Swap (Fin m₁) (Fin m₂) (Fin n₁) (Fin n₂))
        (sum4Swap (Fin m₁) (Fin m₂) (Fin n₁) (Fin n₂)) from by
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [e, sum4Swap],
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_fromBlocks_zero h₁ h₂
/-- Compatibility of `MetabolicConcordant` with negation. -/
theorem metabolicConcordant_neg {X Y : KnotSeifertMatrix} (h : MetabolicConcordant X Y) :
    MetabolicConcordant (-X) (-Y) := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩
  rw [metabolicConcordant_iff_fromBlocks] at h; change IsMetabolicSeifertMatrix _
  simp only [KnotSeifertMatrix.neg_val, TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  rw [show Matrix.fromBlocks (-A) 0 0 (- -B) = -(Matrix.fromBlocks A 0 0 (-B)) from by
    ext (i | i) (j | j) <;> simp, isMetabolicSeifertMatrix_neg_iff]; exact h
/-- Associativity of orthogonal sum up to metabolic concordance. -/
theorem metabolicConcordant_add_assoc (X Y Z : KnotSeifertMatrix) :
    MetabolicConcordant ((X + Y) + Z) (X + (Y + Z)) := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩; rcases Z with ⟨⟨p, C⟩, hC⟩
  change IsMetabolicSeifertMatrix _; simp only [KnotSeifertMatrix.add_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e₁ : (Fin m ⊕ Fin n) ⊕ Fin p ≃ Fin ((m + n) + p) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let e₂ : (Fin m ⊕ Fin n) ⊕ Fin p ≃ Fin (m + (n + p)) :=
    (Equiv.sumAssoc (Fin m) (Fin n) (Fin p)).trans
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
  exact isMetabolic_fromBlocks_neg_of_equiv _ _ e₁ e₂ fun i j ↦ by
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [e₁, e₂]
/-- Left identity of orthogonal sum up to metabolic concordance. -/
theorem metabolicConcordant_zero_add (X : KnotSeifertMatrix) : MetabolicConcordant (0 + X) X := by
  rcases X with ⟨⟨m, A⟩, hA⟩; change IsMetabolicSeifertMatrix _
  simp only [KnotSeifertMatrix.add_val, KnotSeifertMatrix.zero_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e₁ : Fin m ≃ Fin (0 + m) := (Equiv.emptySum (Fin 0) (Fin m)).symm.trans finSumFinEquiv
  have he₁ : ∀ i, finSumFinEquiv.symm (e₁ i) = Sum.inr i :=
    fun i ↦ finSumFinEquiv.symm_apply_apply (Sum.inr i)
  exact isMetabolic_fromBlocks_neg_of_equiv _ A e₁ (Equiv.refl _) fun i j ↦ by simp [he₁]
/-- Right identity of orthogonal sum up to metabolic concordance. -/
theorem metabolicConcordant_add_zero (X : KnotSeifertMatrix) : MetabolicConcordant (X + 0) X := by
  rcases X with ⟨⟨m, A⟩, hA⟩; change IsMetabolicSeifertMatrix _
  simp only [KnotSeifertMatrix.add_val, KnotSeifertMatrix.zero_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e₁ : Fin m ≃ Fin (m + 0) := (Equiv.sumEmpty (Fin m) (Fin 0)).symm.trans finSumFinEquiv
  have he₁ : ∀ i, finSumFinEquiv.symm (e₁ i) = Sum.inl i :=
    fun i ↦ finSumFinEquiv.symm_apply_apply (Sum.inl i)
  exact isMetabolic_fromBlocks_neg_of_equiv _ A e₁ (Equiv.refl _) fun i j ↦ by simp [he₁]
/-- Commutativity of orthogonal sum up to metabolic concordance. -/
theorem metabolicConcordant_add_comm (X Y : KnotSeifertMatrix) :
    MetabolicConcordant (X + Y) (Y + X) := by
  rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩; change IsMetabolicSeifertMatrix _
  simp only [KnotSeifertMatrix.add_val, TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e₂ : Fin m ⊕ Fin n ≃ Fin (n + m) := (Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv
  have he₂ : ∀ x, finSumFinEquiv.symm (e₂ x) = Equiv.sumComm (Fin m) (Fin n) x :=
    fun x ↦ finSumFinEquiv.symm_apply_apply _
  exact isMetabolic_fromBlocks_neg_of_equiv _ _ finSumFinEquiv e₂ fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j <;> simp [he₂]
/-- Left inverse law `-X + X ~ 0` for metabolic concordance. -/
theorem metabolicConcordant_neg_add_cancel (X : KnotSeifertMatrix) :
    MetabolicConcordant (-X + X) 0 := by
  rcases X with ⟨⟨m, A⟩, hA⟩; change IsMetabolicSeifertMatrix _
  simp only [KnotSeifertMatrix.add_val, KnotSeifertMatrix.neg_val, KnotSeifertMatrix.zero_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e : Fin (m + m) ≃ Fin (m + m) ⊕ Fin 0 := (Equiv.sumEmpty (Fin (m + m)) (Fin 0)).symm
  rw [← isMetabolicSeifertMatrix_submatrix_equiv_iff e,
    show (Matrix.fromBlocks ((Matrix.fromBlocks (-A) 0 0 A).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) 0 0 (-0)).submatrix e e =
      (Matrix.fromBlocks (-A) 0 0 A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm from by
      ext i j; simp [e],
    isMetabolicSeifertMatrix_submatrix_equiv_iff,
    show Matrix.fromBlocks (-A) 0 0 A =
      (Matrix.fromBlocks A 0 0 (-A)).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) from by
      ext (i | i) (j | j) <;> simp,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  exact isMetabolicSeifertMatrix_fromBlocks_neg_self A

/-- Setoid of knot Seifert matrices modulo metabolic concordance. -/
@[expose] def knotSeifertSetoid : Setoid KnotSeifertMatrix where
  r := MetabolicConcordant; iseqv := metabolicConcordant_equivalence
/-- **Levine's algebraic knot concordance group** $\mathcal{C}_{\mathrm{alg}}$. -/
@[expose] def AlgebraicConcordanceGroup : Type := Quotient knotSeifertSetoid
/-- Canonical quotient projection from `KnotSeifertMatrix` into `AlgebraicConcordanceGroup`. -/
@[expose] def mk : KnotSeifertMatrix → AlgebraicConcordanceGroup := Quotient.mk knotSeifertSetoid
/-- Induction principle on `AlgebraicConcordanceGroup` via representatives. -/
@[elab_as_elim]
theorem AlgebraicConcordanceGroup.inductionOn {motive : AlgebraicConcordanceGroup → Prop}
    (x : AlgebraicConcordanceGroup) (h : ∀ X : KnotSeifertMatrix, motive (mk X)) : motive x :=
  Quotient.inductionOn x h
/-- Surjectivity of `mk : KnotSeifertMatrix → AlgebraicConcordanceGroup`. -/
theorem mk_surjective : Function.Surjective mk := Quotient.mk_surjective

/-- Abelian group structure on Levine's algebraic concordance group `AlgebraicConcordanceGroup`. -/
instance : AddCommGroup AlgebraicConcordanceGroup :=
  let addFn : AlgebraicConcordanceGroup → AlgebraicConcordanceGroup → AlgebraicConcordanceGroup :=
    Quotient.lift₂ (fun X Y ↦ mk (X + Y)) fun _ _ _ _ h₁ h₂ ↦
      Quotient.sound (metabolicConcordant_add h₁ h₂)
  let negFn : AlgebraicConcordanceGroup → AlgebraicConcordanceGroup :=
    Quotient.lift (fun X ↦ mk (-X)) fun _ _ h ↦ Quotient.sound (metabolicConcordant_neg h)
  let subFn : AlgebraicConcordanceGroup → AlgebraicConcordanceGroup → AlgebraicConcordanceGroup :=
    Quotient.lift₂ (fun X Y ↦ mk (X - Y)) fun _ _ _ _ h₁ h₂ ↦
      Quotient.sound (metabolicConcordant_add h₁ (metabolicConcordant_neg h₂))
  { zero := mk 0, add := addFn, neg := negFn, sub := subFn
    nsmul := @nsmulRec _ ⟨mk 0⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨mk 0⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨mk 0⟩ ⟨addFn⟩)
    nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun X Y Z ↦
      Quotient.sound (metabolicConcordant_add_assoc X Y Z)
    zero_add := fun a ↦ Quotient.inductionOn a fun X ↦
      Quotient.sound (metabolicConcordant_zero_add X)
    add_zero := fun a ↦ Quotient.inductionOn a fun X ↦
      Quotient.sound (metabolicConcordant_add_zero X)
    neg_add_cancel := fun a ↦ Quotient.inductionOn a fun X ↦
      Quotient.sound (metabolicConcordant_neg_add_cancel X)
    add_comm := fun a b ↦ Quotient.inductionOn₂ a b fun X Y ↦
      Quotient.sound (metabolicConcordant_add_comm X Y)
    sub_eq_add_neg := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ rfl }

/-- The empty knot Seifert matrix maps to `0` in `AlgebraicConcordanceGroup`. -/
@[simp] theorem mk_zero : mk 0 = 0 := by rfl
/-- `mk` is additive (`mk (X + Y) = mk X + mk Y`). -/
@[simp] theorem mk_add (X Y : KnotSeifertMatrix) : mk (X + Y) = mk X + mk Y := by rfl
/-- `mk` respects negation (`mk (-X) = -mk X`). -/
@[simp] theorem mk_neg (X : KnotSeifertMatrix) : mk (-X) = -mk X := by rfl
/-- `mk` respects subtraction (`mk (X - Y) = mk X - mk Y`). -/
@[simp] theorem mk_sub (X Y : KnotSeifertMatrix) : mk (X - Y) = mk X - mk Y := by rfl
/-- Two knot Seifert matrices represent the same element of `AlgebraicConcordanceGroup` iff
they are metabolically concordant. -/
@[simp] theorem mk_eq_mk_iff {X Y : KnotSeifertMatrix} : mk X = mk Y ↔ MetabolicConcordant X Y :=
  Quotient.eq
/-- A knot Seifert matrix represents `0` in `AlgebraicConcordanceGroup` iff its underlying matrix
is metabolic. -/
@[simp]
theorem mk_eq_zero_iff (X : KnotSeifertMatrix) : mk X = 0 ↔ IsMetabolicSeifertMatrix X.val.2 := by
  rw [← mk_zero, mk_eq_mk_iff, metabolicConcordant_iff]; rcases X with ⟨⟨m, A⟩, hA⟩
  simp only [KnotSeifertMatrix.zero_val, TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let e : Fin m ≃ Fin m ⊕ Fin 0 := (Equiv.sumEmpty (Fin m) (Fin 0)).symm
  rw [← isMetabolicSeifertMatrix_submatrix_equiv_iff e,
    show (Matrix.fromBlocks A 0 0 (-0)).submatrix e e = A from by ext i j; simp [e]]
/-- Two knot Seifert matrices represent the same element of `AlgebraicConcordanceGroup` iff
they are algebraically concordant modulo `S`-equivalence. -/
theorem mk_eq_mk_iff_algebraicallyConcordant {X Y : KnotSeifertMatrix} :
    mk X = mk Y ↔ X.val.AlgebraicallyConcordant Y.val :=
  mk_eq_mk_iff.trans (metabolicConcordant_iff_algebraicallyConcordant X Y)
/-- `S`-equivalent knot Seifert matrices map to the same class in `AlgebraicConcordanceGroup`. -/
theorem mk_eq_mk_of_sEquivalent {X Y : KnotSeifertMatrix} (h : X.val.SEquivalent Y.val) :
    mk X = mk Y :=
  mk_eq_mk_iff.mpr (metabolicConcordant_of_sEquivalent h)

end AlgebraicConcordance

/-! ### 5. The Fox–Milnor criterion and concrete knot concordance witnesses -/

section FoxMilnorAndWitnesses

/-- **The Fox–Milnor factorization theorem**: for every metabolic integral Seifert matrix `V`,
there exists `f : ℤ[T;T⁻¹]` with `alexander V = f * LaurentPolynomial.invert f`. -/
theorem foxMilnor_alexanderFactorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) :
    ∃ f : ℤ[T;T⁻¹], TauCeti.KnotTheory.alexander V = f * LaurentPolynomial.invert f :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.exists_alexander_eq_mul_invert hV
/-- **Refined Fox–Milnor theorem for knot Seifert matrices**: if `V` is metabolic and
`det(V - Vᵀ) = 1`, then `alexander V = f * invert f` with `f(1) ^ 2 = 1`. -/
theorem foxMilnor_alexanderFactorization_knot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) (hKnot : (V - Vᵀ).det = 1) :
    ∃ f : ℤ[T;T⁻¹], TauCeti.KnotTheory.alexander V = f * LaurentPolynomial.invert f ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 :=
  TauCeti.KnotTheory.IsMetabolicSeifertMatrix.exists_alexander_eq_mul_invert_and_eval₂_one_sq hV
    (hKnot.symm ▸ isUnit_one)
/-- **Fox–Milnor criterion on `AlgebraicConcordanceGroup`**: if `mk X = 0`, then
`alexander X.val.2 = f * invert f` with `f(1) ^ 2 = 1`. -/
theorem foxMilnor_alexanderFactorization_of_mk_eq_zero {X : KnotSeifertMatrix} (hX : mk X = 0) :
    ∃ f : ℤ[T;T⁻¹], TauCeti.KnotTheory.alexander X.val.2 = f * LaurentPolynomial.invert f ∧
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 :=
  foxMilnor_alexanderFactorization_knot ((mk_eq_zero_iff X).mp hX) X.isKnot
/-- For every metabolic integral Seifert matrix `V`, `|det(V + Vᵀ)|` is a perfect square. -/
theorem isSquare_knotDeterminant_of_isMetabolic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) :
    IsSquare (V + Vᵀ).det.natAbs := by
  obtain ⟨k, hk⟩ := TauCeti.KnotTheory.IsMetabolicSeifertMatrix.isSquare_eval₂_neg_one_alexander hV
  rw [TauCeti.KnotTheory.eval₂_neg_one_alexander_eq_det] at hk
  refine ⟨k.natAbs, ?_⟩
  have h := congrArg Int.natAbs hk
  simpa [Int.natAbs_mul, Int.natAbs_pow] using h
/-- For every `X` with `mk X = 0`, `|det(X.val.2 + X.val.2ᵀ)|` is a perfect square. -/
theorem isSquare_knotDeterminant_of_mk_eq_zero {X : KnotSeifertMatrix} (hX : mk X = 0) :
    IsSquare (X.val.2 + X.val.2ᵀ).det.natAbs :=
  isSquare_knotDeterminant_of_isMetabolic ((mk_eq_zero_iff X).mp hX)
/-- The stevedore knot `6₁` is algebraically slice (`mk KnotSeifertMatrix.stevedore = 0`). -/
theorem mk_stevedore_eq_zero : mk KnotSeifertMatrix.stevedore = 0 := by
  rw [mk_eq_zero_iff, KnotSeifertMatrix.stevedore_val]
  exact TauCeti.KnotTheory.isMetabolicSeifertMatrix_stevedoreSeifertMatrix
/-- The stevedore knot `6₁` has nontrivial Alexander polynomial `Δ_{6₁}(T) ≠ 1`. -/
theorem alexander_stevedore_ne_one :
    TauCeti.KnotTheory.alexander KnotSeifertMatrix.stevedore.val.2 ≠ 1 := by
  rw [KnotSeifertMatrix.stevedore_val]
  exact TauCeti.KnotTheory.alexander_stevedoreSeifertMatrix_ne_one
/-- The figure-eight knot `4₁` is not algebraically slice (`mk figureEight ≠ 0`). -/
theorem mk_figureEight_ne_zero : mk KnotSeifertMatrix.figureEight ≠ 0 := by
  rw [Ne, mk_eq_zero_iff, KnotSeifertMatrix.figureEight_val]
  exact TauCeti.KnotTheory.not_isMetabolicSeifertMatrix_figureEightSeifertMatrix
/-- The right-handed trefoil `3₁` is not algebraically slice (`mk trefoil ≠ 0`). -/
theorem mk_trefoil_ne_zero : mk KnotSeifertMatrix.trefoil ≠ 0 := by
  rw [Ne, mk_eq_zero_iff, KnotSeifertMatrix.trefoil_val]
  exact TauCeti.KnotTheory.not_isMetabolicSeifertMatrix_trefoilSeifertMatrix

end FoxMilnorAndWitnesses

/-! ### 6. Tristram–Levine signature and jump homomorphisms and torsion witnesses -/

section TristramLevineHomAndTorsion

private lemma eventually_det_tristramLevineForm_ne_zero_knot (X : KnotSeifertMatrix) (ω : Circle) :
    ∀ᶠ z : Circle in 𝓝[≠] ω,
      (TauCeti.KnotTheory.tristramLevineForm (X.val.2.map ((↑) : ℤ → ℝ)) z).det ≠ 0 :=
  TauCeti.KnotTheory.eventually_det_tristramLevineForm_ne_zero
    (mt (TauCeti.KnotTheory.alexander_map_intCast_eq_zero_iff X.val.2).mp X.alexander_ne_zero) ω
private lemma even_of_modEq_two_card {X : KnotSeifertMatrix} {s : ℤ}
    (hmod : s ≡ Fintype.card (Fin X.val.1) [ZMOD 2]) : Even s := by
  obtain ⟨g, hg⟩ := even_of_det_sub_transpose_eq_one X.isKnot
  rw [Fintype.card_fin] at hmod; obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  exact ⟨(g : ℤ) - k, by omega⟩
/-- For every `X : KnotSeifertMatrix` and `ω : Circle`, `tristramLevineLeftLim` is even. -/
theorem even_tristramLevineLeftLim (X : KnotSeifertMatrix) (ω : Circle) :
    Even (TauCeti.KnotTheory.tristramLevineLeftLim (X.val.2.map ((↑) : ℤ → ℝ)) ω) :=
  even_of_modEq_two_card (TauCeti.KnotTheory.tristramLevineLeftLim_modEq_two
    (eventually_det_tristramLevineForm_ne_zero_knot X ω))
/-- For every `X : KnotSeifertMatrix` and `ω : Circle`, `tristramLevineRightLim` is even. -/
theorem even_tristramLevineRightLim (X : KnotSeifertMatrix) (ω : Circle) :
    Even (TauCeti.KnotTheory.tristramLevineRightLim (X.val.2.map ((↑) : ℤ → ℝ)) ω) :=
  even_of_modEq_two_card (TauCeti.KnotTheory.tristramLevineRightLim_modEq_two
    (eventually_det_tristramLevineForm_ne_zero_knot X ω))

private noncomputable def halfTristramLevine (X : KnotSeifertMatrix) (ω : Circle) : ℤ :=
  (TauCeti.KnotTheory.tristramLevineLeftLim (X.val.2.map ((↑) : ℤ → ℝ)) ω +
    TauCeti.KnotTheory.tristramLevineRightLim (X.val.2.map ((↑) : ℤ → ℝ)) ω) / 2
private lemma coe_halfTristramLevine (X : KnotSeifertMatrix) (ω : Circle) :
    (halfTristramLevine X ω : ℚ) =
      TauCeti.KnotTheory.averagedTristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω := by
  obtain ⟨a, ha⟩ := even_tristramLevineLeftLim X ω
  obtain ⟨b, hb⟩ := even_tristramLevineRightLim X ω
  have hdiv : halfTristramLevine X ω = a + b := by rw [halfTristramLevine]; omega
  rw [hdiv, TauCeti.KnotTheory.averagedTristramLevineSignature_eq_half_add, ha, hb]; push_cast; ring
private lemma fromBlocks_submatrix_map_real {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    ((Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map
        ((↑) : ℤ → ℝ) =
      (Matrix.fromBlocks (A.map ((↑) : ℤ → ℝ)) 0 0 (B.map ((↑) : ℤ → ℝ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j; rcases hi : finSumFinEquiv.symm i with i | i <;>
    rcases hj : finSumFinEquiv.symm j with j | j <;> simp [hi, hj]
private noncomputable def sigHomFun (ω : Circle) (x : AlgebraicConcordanceGroup) : ℤ :=
  Quotient.liftOn x (fun X ↦ halfTristramLevine X ω) fun X Y hXY ↦ by
    apply Int.cast_injective (α := ℚ); rw [coe_halfTristramLevine, coe_halfTristramLevine]
    exact ((metabolicConcordant_iff_algebraicallyConcordant X Y).mp
      hXY).averagedTristramLevineSignature_eq X.alexander_ne_zero Y.alexander_ne_zero ω

/-- **The Tristram–Levine averaged signature group homomorphism**
$\sigma_\omega^{\mathrm{avg}} : \mathcal{C}_{\mathrm{alg}} \to \mathbb{Z}$. -/
noncomputable def tristramLevineSignatureHom (ω : Circle) : AlgebraicConcordanceGroup →+ ℤ where
  toFun := sigHomFun ω
  map_zero' := by
    rw [← mk_zero]; change halfTristramLevine 0 ω = 0; apply Int.cast_injective (α := ℚ)
    rw [coe_halfTristramLevine, KnotSeifertMatrix.zero_val,
      Matrix.map_zero ((↑) : ℤ → ℝ) Int.cast_zero, Int.cast_zero]
    exact TauCeti.KnotTheory.averagedTristramLevineSignature_zero_matrix ω
  map_add' x y := x.inductionOn fun X ↦ y.inductionOn fun Y ↦ by
    rw [← mk_add]; change halfTristramLevine (X + Y) ω =
      halfTristramLevine X ω + halfTristramLevine Y ω
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, coe_halfTristramLevine, coe_halfTristramLevine, coe_halfTristramLevine]
    rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩
    rw [KnotSeifertMatrix.add_val, TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]
    dsimp only; rw [fromBlocks_submatrix_map_real,
      TauCeti.KnotTheory.averagedTristramLevineSignature_submatrix_equiv_self]
    exact TauCeti.KnotTheory.averagedTristramLevineSignature_fromBlocks_zero
      (eventually_det_tristramLevineForm_ne_zero_knot ⟨⟨m, A⟩, hA⟩ ω)
      (eventually_det_tristramLevineForm_ne_zero_knot ⟨⟨n, B⟩, hB⟩ ω)
/-- Evaluation of `tristramLevineSignatureHom ω` on `mk X`. -/
theorem tristramLevineSignatureHom_apply (ω : Circle) (X : KnotSeifertMatrix) :
    tristramLevineSignatureHom ω (mk X) =
      (TauCeti.KnotTheory.tristramLevineLeftLim (X.val.2.map ((↑) : ℤ → ℝ)) ω +
        TauCeti.KnotTheory.tristramLevineRightLim (X.val.2.map ((↑) : ℤ → ℝ)) ω) / 2 := by rfl
/-- Rational coercion of `tristramLevineSignatureHom ω (mk X)` equals
`averagedTristramLevineSignature`. -/
theorem coe_tristramLevineSignatureHom_mk (ω : Circle) (X : KnotSeifertMatrix) :
    (tristramLevineSignatureHom ω (mk X) : ℚ) =
      TauCeti.KnotTheory.averagedTristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω :=
  coe_halfTristramLevine X ω
/-- Conjugation symmetry: `tristramLevineSignatureHom ω⁻¹ = tristramLevineSignatureHom ω`. -/
theorem tristramLevineSignatureHom_inv (ω : Circle) :
    tristramLevineSignatureHom ω⁻¹ = tristramLevineSignatureHom ω := by
  ext x; exact x.inductionOn fun X ↦ Int.cast_injective (α := ℚ) (by
    rw [coe_tristramLevineSignatureHom_mk, coe_tristramLevineSignatureHom_mk]
    exact TauCeti.KnotTheory.averagedTristramLevineSignature_inv _ ω)
/-- Vanishing at `ω = 1`: `tristramLevineSignatureHom 1 = 0`. -/
theorem tristramLevineSignatureHom_one : tristramLevineSignatureHom 1 = 0 := by
  ext x; exact x.inductionOn fun X ↦ Int.cast_injective (α := ℚ) (by
    rw [coe_tristramLevineSignatureHom_mk, AddMonoidHom.zero_apply, Int.cast_zero]
    exact TauCeti.KnotTheory.averagedTristramLevineSignature_one_of_det_sub_transpose_ne_zero
      (det_map_sub_transpose_ne_zero X.det_sub_transpose_ne_zero (Int.castRingHom ℝ)))
/-- Away from roots of `alexander X`, `tristramLevineSignatureHom ω (mk X)` equals
`tristramLevineSignature`. -/
theorem tristramLevineSignatureHom_eq_of_alexander_ne_zero {ω : Circle} {X : KnotSeifertMatrix}
    (hΔ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
      (TauCeti.KnotTheory.alexander X.val.2) ≠ 0) :
    tristramLevineSignatureHom ω (mk X) =
      TauCeti.KnotTheory.tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω := by
  rcases eq_or_ne ω 1 with rfl | hω1
  · rw [tristramLevineSignatureHom_one, AddMonoidHom.zero_apply, Circle.coe_one,
      TauCeti.KnotTheory.tristramLevineSignature_one]
  · apply Int.cast_injective (α := ℚ); rw [coe_tristramLevineSignatureHom_mk]
    change TauCeti.KnotTheory.averagedTristramLevineSignature (X.val.2.map (Int.castRingHom ℝ)) ω =
      (TauCeti.KnotTheory.tristramLevineSignature (X.val.2.map (Int.castRingHom ℝ)) ω : ℚ)
    refine TauCeti.KnotTheory.averagedTristramLevineSignature_eq_of_alexander_ne_zero hω1 ?_
    rwa [TauCeti.KnotTheory.eval₂_alexander_map,
      RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
/-- At every prime-power root of unity `ω ^ (p ^ m) = 1`, `tristramLevineSignatureHom ω (mk X)`
agrees with the unaveraged Tristram–Levine signature. -/
theorem tristramLevineSignatureHom_eq_of_pow_prime_pow_eq_one {p : ℕ} (hp : p.Prime) {m : ℕ}
    {ω : Circle} (hω : ω ^ (p ^ m) = 1) (X : KnotSeifertMatrix) :
    tristramLevineSignatureHom ω (mk X) =
      TauCeti.KnotTheory.tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω :=
  tristramLevineSignatureHom_eq_of_alexander_ne_zero
    (TauCeti.KnotTheory.eval₂_alexander_ne_zero_of_isUnit_det_of_pow_prime_pow_eq_one
      (X.isKnot.symm ▸ isUnit_one) hp hω)
/-- At `ω = -1`, `tristramLevineSignatureHom (-1) (mk X)` equals the Murasugi signature. -/
theorem tristramLevineSignatureHom_neg_one (X : KnotSeifertMatrix) :
    tristramLevineSignatureHom (-1) (mk X) =
      TauCeti.KnotTheory.tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) (-1) :=
  tristramLevineSignatureHom_eq_of_pow_prime_pow_eq_one Nat.prime_two (m := 1) (by simp) X

private noncomputable def jumpHomFun (ω : Circle) (x : AlgebraicConcordanceGroup) : ℤ :=
  Quotient.liftOn x (fun X ↦ TauCeti.KnotTheory.tristramLevineJump (X.val.2.map ((↑) : ℤ → ℝ)) ω)
    fun X Y hXY ↦ ((metabolicConcordant_iff_algebraicallyConcordant X Y).mp
      hXY).tristramLevineJump_eq X.alexander_ne_zero Y.alexander_ne_zero ω
/-- **The Tristram–Levine signature jump group homomorphism**
$j_\omega : \mathcal{C}_{\mathrm{alg}} \to \mathbb{Z}$. -/
noncomputable def tristramLevineJumpHom (ω : Circle) : AlgebraicConcordanceGroup →+ ℤ where
  toFun := jumpHomFun ω
  map_zero' := by
    rw [← mk_zero]; change TauCeti.KnotTheory.tristramLevineJump _ ω = 0
    rw [KnotSeifertMatrix.zero_val, Matrix.map_zero ((↑) : ℤ → ℝ) Int.cast_zero]
    exact TauCeti.KnotTheory.tristramLevineJump_zero_matrix ω
  map_add' x y := x.inductionOn fun X ↦ y.inductionOn fun Y ↦ by
    rw [← mk_add]; change TauCeti.KnotTheory.tristramLevineJump _ ω = _ + _
    rcases X with ⟨⟨m, A⟩, hA⟩; rcases Y with ⟨⟨n, B⟩, hB⟩
    rw [KnotSeifertMatrix.add_val, TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]
    dsimp only; rw [fromBlocks_submatrix_map_real,
      TauCeti.KnotTheory.tristramLevineJump_submatrix_equiv_self]
    exact TauCeti.KnotTheory.tristramLevineJump_fromBlocks_zero
      (eventually_det_tristramLevineForm_ne_zero_knot ⟨⟨m, A⟩, hA⟩ ω)
      (eventually_det_tristramLevineForm_ne_zero_knot ⟨⟨n, B⟩, hB⟩ ω)
/-- Evaluation of `tristramLevineJumpHom ω` on `mk X`. -/
theorem tristramLevineJumpHom_apply (ω : Circle) (X : KnotSeifertMatrix) :
    tristramLevineJumpHom ω (mk X) =
      TauCeti.KnotTheory.tristramLevineJump (X.val.2.map ((↑) : ℤ → ℝ)) ω := by rfl
/-- Every value of `tristramLevineJumpHom ω` is an even integer. -/
theorem even_tristramLevineJumpHom (ω : Circle) (x : AlgebraicConcordanceGroup) :
    Even (tristramLevineJumpHom ω x) :=
  x.inductionOn fun X ↦ (tristramLevineJumpHom_apply ω X).symm ▸
    TauCeti.KnotTheory.even_tristramLevineJump (eventually_det_tristramLevineForm_ne_zero_knot X ω)
/-- Conjugation antisymmetry: `tristramLevineJumpHom ω⁻¹ = -tristramLevineJumpHom ω`. -/
theorem tristramLevineJumpHom_inv (ω : Circle) :
    tristramLevineJumpHom ω⁻¹ = -tristramLevineJumpHom ω := by
  ext x; exact x.inductionOn fun X ↦ by
    rw [AddMonoidHom.neg_apply, tristramLevineJumpHom_apply, tristramLevineJumpHom_apply]
    exact TauCeti.KnotTheory.tristramLevineJump_inv _ ω
/-- Vanishing of the jump homomorphism at `ω = 1`. -/
theorem tristramLevineJumpHom_one : tristramLevineJumpHom 1 = 0 := by
  ext x; exact x.inductionOn fun X ↦ by
    rw [tristramLevineJumpHom_apply, AddMonoidHom.zero_apply]
    exact TauCeti.KnotTheory.tristramLevineJump_one _
/-- Vanishing of the jump homomorphism at `ω = -1`. -/
theorem tristramLevineJumpHom_neg_one : tristramLevineJumpHom (-1) = 0 := by
  ext x; exact x.inductionOn fun X ↦ by
    rw [tristramLevineJumpHom_apply, AddMonoidHom.zero_apply]
    exact TauCeti.KnotTheory.tristramLevineJump_neg_one _
/-- Away from roots of `alexander X.val.2`, `tristramLevineJumpHom ω (mk X) = 0`. -/
theorem tristramLevineJumpHom_eq_zero_of_alexander_ne_zero {ω : Circle} {X : KnotSeifertMatrix}
    (hΔ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
      (TauCeti.KnotTheory.alexander X.val.2) ≠ 0) :
    tristramLevineJumpHom ω (mk X) = 0 := by
  rcases eq_or_ne ω 1 with rfl | hω1
  · rw [tristramLevineJumpHom_one, AddMonoidHom.zero_apply]
  · rw [tristramLevineJumpHom_apply]
    change TauCeti.KnotTheory.tristramLevineJump (X.val.2.map (Int.castRingHom ℝ)) ω = 0
    refine TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_alexander_ne_zero hω1 ?_
    rwa [TauCeti.KnotTheory.eval₂_alexander_map,
      RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
/-- At every prime-power root of unity `ω ^ (p ^ m) = 1`, `tristramLevineJumpHom ω` vanishes. -/
theorem tristramLevineJumpHom_eq_zero_of_pow_prime_pow_eq_one {p : ℕ} (hp : p.Prime) {m : ℕ}
    {ω : Circle} (hω : ω ^ (p ^ m) = 1) (x : AlgebraicConcordanceGroup) :
    tristramLevineJumpHom ω x = 0 :=
  x.inductionOn fun X ↦ (tristramLevineJumpHom_apply ω X).symm ▸
    TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
      (X.isKnot.symm ▸ isUnit_one) hp hω

private lemma hom_eq_zero_of_nsmul_eq_zero (φ : AlgebraicConcordanceGroup →+ ℤ)
    {x : AlgebraicConcordanceGroup} {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) : φ x = 0 := by
  have h1 := congrArg φ hx; rw [map_nsmul, map_zero, nsmul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)
/-- Every torsion element lies in `ker (tristramLevineSignatureHom ω)`. -/
theorem tristramLevineSignatureHom_eq_zero_of_nsmul_eq_zero {x : AlgebraicConcordanceGroup}
    {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) (ω : Circle) : tristramLevineSignatureHom ω x = 0 :=
  hom_eq_zero_of_nsmul_eq_zero (tristramLevineSignatureHom ω) hn hx
/-- Every torsion element lies in `ker (tristramLevineJumpHom ω)`. -/
theorem tristramLevineJumpHom_eq_zero_of_nsmul_eq_zero {x : AlgebraicConcordanceGroup}
    {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) (ω : Circle) : tristramLevineJumpHom ω x = 0 :=
  hom_eq_zero_of_nsmul_eq_zero (tristramLevineJumpHom ω) hn hx
private lemma addOrderOf_eq_two_of_two_nsmul_eq_zero {x : AlgebraicConcordanceGroup}
    (h2 : x + x = 0) (hne : x ≠ 0) : addOrderOf x = 2 := by
  have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact absurd (by have hz := addOrderOf_nsmul_eq_zero x; rwa [h1, one_nsmul] at hz) hne
  · exact h2'

/-- The figure-eight knot class satisfies `mk figureEight + mk figureEight = 0`. -/
theorem mk_figureEight_add_mk_figureEight :
    mk KnotSeifertMatrix.figureEight + mk KnotSeifertMatrix.figureEight = 0 := by
  rw [← mk_add, mk_eq_zero_iff, KnotSeifertMatrix.add_val, KnotSeifertMatrix.figureEight_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff]
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.fromBlocks 1 !![0, 1; 1, 1] 0 1
  refine ⟨2, Equiv.refl _, P, by rw [show P.det = 1 by simp [P]]; exact isUnit_one,
    Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.toBlocks₁₁, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, TauCeti.KnotTheory.figureEightSeifertMatrix_apply]
/-- The figure-eight knot class has exact additive order `2` in `AlgebraicConcordanceGroup`. -/
theorem addOrderOf_mk_figureEight : addOrderOf (mk KnotSeifertMatrix.figureEight) = 2 :=
  addOrderOf_eq_two_of_two_nsmul_eq_zero mk_figureEight_add_mk_figureEight mk_figureEight_ne_zero
/-- The figure-eight knot class lies in `ker (tristramLevineSignatureHom ω)` for all `ω`. -/
theorem tristramLevineSignatureHom_mk_figureEight (ω : Circle) :
    tristramLevineSignatureHom ω (mk KnotSeifertMatrix.figureEight) = 0 :=
  tristramLevineSignatureHom_eq_zero_of_nsmul_eq_zero two_ne_zero
    (by rw [two_nsmul]; exact mk_figureEight_add_mk_figureEight) ω
/-- Exact knot determinant `|det(V + Vᵀ)| = 4 * a.natAbs ^ 2 + 1` for `negAmphicheiralMatrix a`. -/
theorem knotDeterminant_negAmphicheiralMatrix (a : ℤ) :
    (negAmphicheiralMatrix a + (negAmphicheiralMatrix a)ᵀ).det.natAbs = 4 * a.natAbs ^ 2 + 1 := by
  rw [Matrix.det_fin_two,
    show (negAmphicheiralMatrix a + (negAmphicheiralMatrix a)ᵀ) 0 0 *
        (negAmphicheiralMatrix a + (negAmphicheiralMatrix a)ᵀ) 1 1 -
        (negAmphicheiralMatrix a + (negAmphicheiralMatrix a)ᵀ) 0 1 *
        (negAmphicheiralMatrix a + (negAmphicheiralMatrix a)ᵀ) 1 0 =
      -((4 * a ^ 2 + 1 : ℤ)) from by simp; ring, Int.natAbs_neg]
  zify; rw [abs_of_nonneg (by positivity), sq_abs]
/-- For `a ≠ 0`, `mk (negAmphicheiral a) ≠ 0` in `AlgebraicConcordanceGroup`. -/
theorem mk_negAmphicheiral_ne_zero {a : ℤ} (ha : a ≠ 0) :
    mk (KnotSeifertMatrix.negAmphicheiral a) ≠ 0 := by
  intro h0; obtain ⟨k, hk⟩ := isSquare_knotDeterminant_of_mk_eq_zero h0
  rw [KnotSeifertMatrix.negAmphicheiral_val, knotDeterminant_negAmphicheiralMatrix] at hk
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hlt : 2 * a.natAbs < k := by nlinarith
  nlinarith
/-- For every `a : ℤ`, `mk (negAmphicheiral a) + mk (negAmphicheiral a) = 0`. -/
theorem mk_negAmphicheiral_add_self (a : ℤ) :
    mk (KnotSeifertMatrix.negAmphicheiral a) + mk (KnotSeifertMatrix.negAmphicheiral a) = 0 := by
  rw [← mk_add, mk_eq_zero_iff, KnotSeifertMatrix.add_val, KnotSeifertMatrix.negAmphicheiral_val,
    TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
    isMetabolicSeifertMatrix_submatrix_equiv_iff, isMetabolicSeifertMatrix_iff_map_rat]
  let φ := Int.castRingHom ℚ; let VQ : Matrix (Fin 2) (Fin 2) ℚ := (negAmphicheiralMatrix a).map φ
  have hVQ : VQ = Matrix.of ![![(a : ℚ), 0], ![-1, -(a : ℚ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VQ, φ]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := Matrix.fromBlocks VQ 0 0 VQ
  rw [show (Matrix.fromBlocks (negAmphicheiralMatrix a) 0 0 (negAmphicheiralMatrix a)).map φ = M by
    simp only [M, VQ, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ)]]
  let v₁ : Fin 2 ⊕ Fin 2 → ℚ := Sum.elim ![1, 0] ![0, 1]
  let v₂ : Fin 2 ⊕ Fin 2 → ℚ := Sum.elim ![0, (a : ℚ)] ![(a : ℚ), -1]
  let U : Submodule ℚ (Fin 2 ⊕ Fin 2 → ℚ) := Submodule.span ℚ {v₁, v₂}
  have hv₁₂ : LinearIndependent ℚ ![v₁, v₂] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 : (∑ j : Fin 2, c j • ![v₁, v₂] j) (Sum.inl 0) = 0 := by rw [hc]; rfl
    have h1 : (∑ j : Fin 2, c j • ![v₁, v₂] j) (Sum.inr 1) = 0 := by rw [hc]; rfl
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, v₁, v₂, Sum.elim_inl, Sum.elim_inr] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hU_dim : Fintype.card (Fin 2 ⊕ Fin 2) = 2 * Module.finrank ℚ U := by
    have hspan : Submodule.span ℚ (Set.range ![v₁, v₂]) = U := by
      simp only [U, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    rw [← hspan, finrank_span_eq_card hv₁₂, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  have hdot : ∀ x₀ x₁ y₀ y₁ : ℚ,
      ![x₀, x₁] ⬝ᵥ VQ *ᵥ ![y₀, y₁] = (a : ℚ) * x₀ * y₀ - x₁ * y₀ - (a : ℚ) * x₁ * y₁ := by
    intro x₀ x₁ y₀ y₁; rw [hVQ]; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hfrom : ∀ x₁ x₂ y₁ y₂ : Fin 2 → ℚ,
      (Sum.elim x₁ x₂) ⬝ᵥ M *ᵥ (Sum.elim y₁ y₂) = x₁ ⬝ᵥ VQ *ᵥ y₁ + x₂ ⬝ᵥ VQ *ᵥ y₂ :=
    fun x₁ x₂ y₁ y₂ ↦ by simp [M, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have hvis : ∀ x ∈ ({v₁, v₂} : Set _), ∀ y ∈ ({v₁, v₂} : Set _), x ⬝ᵥ M *ᵥ y = 0 := by
    rintro _ (rfl | rfl) _ (rfl | rfl) <;> rw [hfrom, hdot, hdot] <;> ring
  refine (isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic M).mpr ⟨U, hU_dim,
    fun x hx y hy ↦ ?_⟩
  obtain ⟨c₁, d₁, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c₂, d₂, rfl⟩ := Submodule.mem_span_pair.mp hy
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, hvis v₁ (by simp) v₁ (by simp), hvis v₁ (by simp) v₂ (by simp),
    hvis v₂ (by simp) v₁ (by simp), hvis v₂ (by simp) v₂ (by simp), smul_zero, add_zero]
/-- For every `a ≠ 0`, `mk (negAmphicheiral a)` has exact additive order `2`. -/
theorem addOrderOf_mk_negAmphicheiral {a : ℤ} (ha : a ≠ 0) :
    addOrderOf (mk (KnotSeifertMatrix.negAmphicheiral a)) = 2 :=
  addOrderOf_eq_two_of_two_nsmul_eq_zero (mk_negAmphicheiral_add_self a)
    (mk_negAmphicheiral_ne_zero ha)
/-- Every `mk (negAmphicheiral a)` lies in `ker (tristramLevineSignatureHom ω)` for all `ω`. -/
theorem tristramLevineSignatureHom_mk_negAmphicheiral (a : ℤ) (ω : Circle) :
    tristramLevineSignatureHom ω (mk (KnotSeifertMatrix.negAmphicheiral a)) = 0 :=
  tristramLevineSignatureHom_eq_zero_of_nsmul_eq_zero two_ne_zero
    (by rw [two_nsmul]; exact mk_negAmphicheiral_add_self a) ω
/-- At `ω = -1`, the right-handed trefoil has Tristram–Levine signature `-2`. -/
theorem tristramLevineSignatureHom_neg_one_mk_trefoil :
    tristramLevineSignatureHom (-1) (mk KnotSeifertMatrix.trefoil) = -2 := by
  have h := TauCeti.KnotTheory.tristramLevineSignature_trefoilSeifertMatrix (-1)
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h
  rw [tristramLevineSignatureHom_neg_one, KnotSeifertMatrix.trefoil_val]; dsimp only
  rw [h]; norm_num
/-- The right-handed trefoil has infinite additive order (`addOrderOf = 0`) in
`AlgebraicConcordanceGroup`. -/
theorem addOrderOf_mk_trefoil : addOrderOf (mk KnotSeifertMatrix.trefoil) = 0 := by
  rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hnsmul⟩
  have hsig : tristramLevineSignatureHom (-1) (n • mk KnotSeifertMatrix.trefoil) =
    (n : ℤ) * (-2) := by
    rw [map_nsmul, tristramLevineSignatureHom_neg_one_mk_trefoil, nsmul_eq_mul]
  rw [hnsmul, map_zero] at hsig; omega

end TristramLevineHomAndTorsion

end KnotTheory.ConcordanceTorusVassiliev
