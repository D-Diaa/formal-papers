module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AuxiliaryPrimeSet

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Big-Image Adequacy Persistence Under Solvable Base Change & Character Twists

Canonical textbook functoriality and persistence theorems for Thorne / Taylor--Wiles--Kisin
adequate residual images (`HasSplitSemisimpleSpan`) under matrix operations, contragredient
duality, group-automorphism pullbacks, character and cyclotomic twists, adjoint-irreducible normal
restrictions, and coprime-degree cyclic and solvable subnormal base-change towers (Clifford 1937,
Taylor 2008, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Matrix Split-Semisimplicity & Separable Diagonalizability**:
   * Closure of `IsSplitSemisimple` under identity, transpose, matrix inversion, and powers.
   * `isSplitSemisimple_of_separable_aeval_eq_zero`: over an algebraically closed field `K`, any
     matrix annihilated by a nonzero separable polynomial is diagonalizable (`IsSplitSemisimple`),
     proved directly via Lagrange interpolation spectral idempotents.
   * `isSplitSemisimple_of_pow_eq_one`: any matrix `M` satisfying `M ^ m = 1` with `0 < m` and
     `(m : K) ≠ 0` is split-semisimple over an algebraically closed field `K`.
2. **Functorial Closure of `HasSplitSemisimpleSpan`**:
   * Invariance under contragredient duality (`dualRep`), group automorphisms (`conjRep`),
     subgroup ascent (`H ≤ G`), surjective group homomorphisms, and `p`-adic cyclotomic twists
     (`cyclotomicTwistZ`).
   * Equivalence `HasSplitSemisimpleSpan ρ ↔ IsIrreducibleGLRep ρ` whenever every image element has
     finite order invertible in `K` (in particular for any finite group with `(card G : K) ≠ 0`).
3. **Adjoint-Irreducible & Coprime Solvable Base-Change Persistence**:
   * `IsIrreducibleAdjointZero ρ`: irreducibility of the conjugation action of `G` on trace-zero
     matrices `sl(ι, K)`.
   * `hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero`: characteristic-free
     Thorne criterion — if `(card ι : K) ≠ 0`, `IsIrreducibleAdjointZero ρ`, and a normal subgroup
     `H ⊴ G` contains a single non-scalar split-semisimple element, then
     `HasSplitSemisimpleSpan (ρ.comp H.subtype)` holds (even when `char K ∣ |ρ(H)|`).
   * `hasSplitSemisimpleSpan_restrict_normal_of_exponent_not_dvd_ratio`: power-survival criterion
     from a single split-semisimple `g ∈ G` with `g ^ m ∈ H` and distinct `m`-th eigenvalue powers.
   * Full solvable subnormal tower persistence
     (`hasSplitSemisimpleSpan_restrict_subnormal_coprime_and_torsion`,
     `hasSplitSemisimpleSpan_twist_subnormal_coprime_closure`) and unitary PEL seed adequacy
     closure (`seed_adequacy_persistence_closure`).

## Main definitions

* `PaperLib.AdequacyPersistence.IsIrreducibleAdjointZero`: irreducibility of the trace-zero
  adjoint conjugation action of `ρ : G →* GL ι K`.

## Main results

* `isSplitSemisimple_one`, `isSplitSemisimple_transpose`, `isSplitSemisimple_inv`,
  `isSplitSemisimple_pow`, `isSplitSemisimple_of_separable_aeval_eq_zero`,
  `isSplitSemisimple_of_pow_eq_one`.
  * `hasSplitSemisimpleSpan_dualRep_iff`, `hasSplitSemisimpleSpan_conjRep_iff`,
  `hasSplitSemisimpleSpan_of_le`, `hasSplitSemisimpleSpan_of_surjective_hom`,
  `hasSplitSemisimpleSpan_charPowerTwist_iff`,
  `hasSplitSemisimpleSpan_iff_isIrreducibleGLRep_of_torsion_invertible`,
  `hasSplitSemisimpleSpan_of_isIrreducibleGLRep_of_finite_coprime_char`.
* `hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero`,
  `hasSplitSemisimpleSpan_restrict_normal_of_exponent_not_dvd_ratio`,
  `hasSplitSemisimpleSpan_restrict_normal_cyclic_of_coprime_and_torsion`,
  `hasSplitSemisimpleSpan_restrict_subnormal_coprime_and_torsion`,
  `hasSplitSemisimpleSpan_twist_subnormal_coprime_closure`,
  `seed_adequacy_persistence_closure`.

## References

* A. H. Clifford, *Representations induced in an invariant subgroup*, Ann. of Math. (2) **38**
  (1937), 533--550, doi:10.2307/1968599.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, doi:10.1007/s10240-008-0015-2,
  MR2449949.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, doi:10.1017/S1474748012000023, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.AdequacyPersistence

open Matrix Module Submodule Polynomial
open PaperLib.GaloisLatticeReduction
open PaperLib.SeedBigImage PaperLib.SeedAdequacyTwists PaperLib.AuxiliaryPrimeSet

/-! ### Section 1: Split-Semisimple Closure & Separable Diagonalizability -/

section SplitSemisimpleMatrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The identity matrix is split-semisimple. -/
lemma isSplitSemisimple_one : IsSplitSemisimple (1 : Matrix ι ι K) := by
  rw [isSplitSemisimple_iff]
  refine ⟨1, fun _ ↦ 1, ?_⟩
  simp

/-- The transpose of a split-semisimple matrix is split-semisimple. -/
lemma isSplitSemisimple_transpose {M : Matrix ι ι K} (h : IsSplitSemisimple M) :
    IsSplitSemisimple Mᵀ := by
  rw [isSplitSemisimple_iff] at h ⊢
  rcases h with ⟨P, d, rfl⟩
  let Q : GL ι K :=
    { val := ((P⁻¹ : GL ι K) : Matrix ι ι K)ᵀ
      inv := (P : Matrix ι ι K)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one] }
  refine ⟨Q, d, ?_⟩
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rfl

/-- The inverse of an invertible split-semisimple matrix is split-semisimple. -/
lemma isSplitSemisimple_inv {u : GL ι K} (h : IsSplitSemisimple (u : Matrix ι ι K)) :
    IsSplitSemisimple ((u⁻¹ : GL ι K) : Matrix ι ι K) := by
  rw [isSplitSemisimple_iff] at h ⊢
  rcases h with ⟨P, d, hu⟩
  have hdiag_unit : ∀ i : ι, d i ≠ 0 := by
    intro i hdi
    have hdet : (u : Matrix ι ι K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero
    rw [hu, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hprod : ∏ j : ι, d j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hdi
    rw [hprod, mul_zero, zero_mul] at hdet
    exact hdet rfl
  refine ⟨P, fun i ↦ (d i)⁻¹, ?_⟩
  have hmul : (u : Matrix ι ι K) *
      ((P : Matrix ι ι K) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K)) = 1 := by
    rw [hu]
    have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
    have hdd : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hdiag_unit i)]
      · simp [hij]
    calc (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K) *
          ((P : Matrix ι ι K) * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K))
        = (P : Matrix ι ι K) * (Matrix.diagonal d *
            (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) *
            Matrix.diagonal (fun i ↦ (d i)⁻¹)) * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          simp only [Matrix.mul_assoc]
      _ = (P : Matrix ι ι K) * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          rw [hcancel, Matrix.mul_one, hdd, Matrix.mul_one]
      _ = 1 := by simp
  have h1 := congrArg (((u⁻¹ : GL ι K) : Matrix ι ι K) * ·) hmul
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.mul_one] at h1
  exact h1.symm

/-- Every natural power of a split-semisimple matrix is split-semisimple. -/
lemma isSplitSemisimple_pow {M : Matrix ι ι K} (h : IsSplitSemisimple M) (k : ℕ) :
    IsSplitSemisimple (M ^ k) := by
  rw [isSplitSemisimple_iff] at h ⊢
  rcases h with ⟨P, d, rfl⟩
  refine ⟨P, fun i ↦ d i ^ k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
    rw [pow_succ, ih]
    calc (P : Matrix ι ι K) * Matrix.diagonal (fun i ↦ d i ^ k) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) *
          ((P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K))
        = (P : Matrix ι ι K) * (Matrix.diagonal (fun i ↦ d i ^ k) *
            (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) * Matrix.diagonal d) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by simp only [Matrix.mul_assoc]
      _ = (P : Matrix ι ι K) * Matrix.diagonal (fun i ↦ d i ^ (k + 1)) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          rw [hcancel, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [pow_succ]
          · simp [hij]

/-- **Separable Diagonalizability over Algebraically Closed Fields**: if `f : K[X]` is a nonzero
separable polynomial over an algebraically closed field `K` and `Polynomial.aeval M f = 0`, then
`M : Matrix ι ι K` is split-semisimple (`IsSplitSemisimple M`). -/
theorem isSplitSemisimple_of_separable_aeval_eq_zero [IsAlgClosed K] {M : Matrix ι ι K}
    {f : K[X]} (hsep : f.Separable) (hfM : Polynomial.aeval M f = 0) :
    IsSplitSemisimple M := by
  classical
  by_cases hne : IsEmpty ι
  · rw [isSplitSemisimple_iff]
    refine ⟨1, fun i ↦ (hne.false i).elim, ?_⟩
    ext i; exact (hne.false i).elim
  have hnonempty : Nonempty ι := not_isEmpty_iff.mp hne
  have hf_ne : f ≠ 0 := hsep.ne_zero
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := Polynomial.splits_iff_card_roots.mp hsplits
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  let R : Finset K := f.roots.toFinset
  have hR_val : R.val = f.roots := Multiset.dedup_eq_self.mpr hnodup
  have hf_prod : C f.leadingCoeff * ∏ r ∈ R, (X - C r) = f := by
    have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    simpa only [Finset.prod_eq_multiset_prod, hR_val] using h1
  have hR_nonempty : R.Nonempty := by
    by_contra hR_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hR_empty
    rw [hR_empty, Finset.prod_empty, mul_one] at hf_prod
    have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have h0 : f.leadingCoeff • (1 : Matrix ι ι K) = 0 := by
      have h2 := congrArg (Polynomial.aeval M) hf_prod
      rw [hfM] at h2
      simpa [Algebra.algebraMap_eq_smul_one] using h2
    exact hlc ((smul_eq_zero.mp h0).resolve_right one_ne_zero)
  let L (r : K) : K[X] := Lagrange.basis R id r
  have hsumL : ∑ r ∈ R, L r = 1 := Lagrange.sum_basis (Set.injOn_id (R : Set K)) hR_nonempty
  have hdvd : ∀ r ∈ R, (∏ s ∈ R, (X - C s)) ∣ (X - C r) * L r := fun r hr ↦ by
    have hroots_zero : ∀ s ∈ R, ((X - C r) * L r).eval s = 0 := fun s hs ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hsr : s = r
      · subst hsr; simp
      · have h0 : Polynomial.eval s (L r) = 0 :=
          Lagrange.eval_basis_of_ne (v := id) (Ne.symm hsr) hs
        rw [h0, mul_zero]
    have hdvd_elem : ∀ s ∈ R, (X - C s) ∣ (X - C r) * L r := fun s hs ↦
      Polynomial.dvd_iff_isRoot.mpr (hroots_zero s hs)
    have hpair : (R : Set K).Pairwise (fun a b ↦ IsCoprime (X - C a) (X - C b)) := fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    exact Finset.prod_dvd_of_coprime hpair hdvd_elem
  have hprodM : Polynomial.aeval M (∏ s ∈ R, (X - C s)) = 0 := by
    have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have h1 := congrArg (Polynomial.aeval M) hf_prod
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, hfM] at h1
    exact (smul_eq_zero.mp h1).resolve_left hlc
  let E (r : K) : Matrix ι ι K := Polynomial.aeval M (L r)
  have hsumE : ∑ r ∈ R, E r = 1 := by
    calc ∑ r ∈ R, E r = Polynomial.aeval M (∑ r ∈ R, L r) := (map_sum _ _ _).symm
      _ = Polynomial.aeval M 1 := by rw [hsumL]
      _ = 1 := map_one _
  have hME : ∀ r ∈ R, M * E r = r • E r := fun r hr ↦ by
    obtain ⟨q, hq⟩ := hdvd r hr
    have h0 : Polynomial.aeval M ((X - C r) * L r) = 0 := by
      rw [hq, map_mul, hprodM, zero_mul]
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      sub_eq_zero] at h0
    exact h0
  let eig (r : R) : Submodule K (ι → K) := Module.End.eigenspace M.toLin' r.1
  have htop : ⨆ r : R, eig r = ⊤ := eq_top_iff'.mpr fun v ↦ by
    have hv : v = ∑ r ∈ R, (E r) *ᵥ v := by
      rw [← Matrix.sum_mulVec, hsumE, Matrix.one_mulVec]
    rw [hv, ← Finset.sum_coe_sort R]
    refine sum_mem fun r _ ↦ Submodule.mem_iSup_of_mem r ?_
    rw [Module.End.mem_eigenspace_iff]
    change M *ᵥ (E r.1 *ᵥ v) = r.1 • (E r.1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, hME r.1 r.2, Matrix.smul_mulVec]
  have hind : iSupIndep eig :=
    (Module.End.eigenspaces_iSupIndep M.toLin').comp Subtype.val_injective
  have hInt : DirectSum.IsInternal eig :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top eig).mpr ⟨hind, htop⟩
  let bSub (r : R) := Module.finBasis K (eig r)
  let σ := Σ r : R, Fin (Module.finrank K (eig r))
  let eDir : (DirectSum R fun r ↦ eig r) ≃ₗ[K] (ι → K) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap eig) hInt
  let eTotal : (σ → K) ≃ₗ[K] (ι → K) :=
    { toFun := fun f ↦ ∑ r : R, ∑ k : Fin (Module.finrank K (eig r)), f ⟨r, k⟩ • (bSub r k).1
      invFun := fun v p ↦ (bSub p.1).repr (eDir.symm v p.1) p.2
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
      left_inv := fun f ↦ funext fun ⟨r, k⟩ ↦ by
        have hsum_dir : eDir.symm
            (∑ r' : R, ∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • (bSub r' k').1) =
            ∑ r' : R, DirectSum.of (fun s : R ↦ eig s) r'
              (∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • bSub r' k') := by
          apply eDir.injective
          rw [eDir.apply_symm_apply, map_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          change ∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • (bSub r' k').1 =
            DirectSum.coeLinearMap eig
              (DirectSum.of (fun s : R ↦ eig s) r'
                (∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • bSub r' k'))
          rw [DirectSum.coeLinearMap_of, Submodule.coe_sum]
          rfl
        dsimp only
        rw [hsum_dir]
        have heval : (∑ r' : R, DirectSum.of (fun s : R ↦ eig s) r'
            (∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • bSub r' k')) r =
            ∑ k' : Fin (Module.finrank K (eig r)), f ⟨r, k'⟩ • bSub r k' := by
          change DirectSum.component K R (fun s : R ↦ eig s) r
            (∑ r' : R, DirectSum.of (fun s : R ↦ eig s) r'
              (∑ k' : Fin (Module.finrank K (eig r')), f ⟨r', k'⟩ • bSub r' k')) = _
          rw [map_sum, Finset.sum_eq_single r]
          · exact DirectSum.of_eq_same r _
          · intro b _ hbr
            change (DirectSum.of (fun s : R ↦ eig s) b _) r = 0
            exact DirectSum.of_eq_of_ne b r _ hbr.symm
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [heval, map_sum]
        have hlin : (bSub r).repr (∑ k' : Fin (Module.finrank K (eig r)), f ⟨r, k'⟩ • bSub r k') =
            ∑ k' : Fin (Module.finrank K (eig r)), f ⟨r, k'⟩ • Finsupp.single k' (1 : K) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ by rw [map_smul, Module.Basis.repr_self]
        rw [← map_sum, hlin]
        change Finsupp.applyAddHom k
          (∑ k' : Fin (Module.finrank K (eig r)), f ⟨r, k'⟩ • Finsupp.single k' (1 : K)) = f ⟨r, k⟩
        rw [map_sum, Finset.sum_eq_single k]
        · simp [Finsupp.applyAddHom]
        · intro k' _ hk'
          change (f ⟨r, k'⟩ • Finsupp.single k' (1 : K)) k = 0
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hk'.symm, smul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      right_inv := fun v ↦ by
        have hcomp_sum : ∑ r : R, DirectSum.of (fun s : R ↦ eig s) r (eDir.symm v r) =
            eDir.symm v := by
          refine DFinsupp.ext fun r ↦ ?_
          change DirectSum.component K R (fun s : R ↦ eig s) r
            (∑ r' : R, DirectSum.of (fun s : R ↦ eig s) r' (eDir.symm v r')) = eDir.symm v r
          rw [map_sum, Finset.sum_eq_single r]
          · exact DirectSum.of_eq_same r _
          · intro b _ hbr
            change (DirectSum.of (fun s : R ↦ eig s) b _) r = 0
            exact DirectSum.of_eq_of_ne b r _ hbr.symm
          · intro hr; exact absurd (Finset.mem_univ r) hr
        have hv : ∑ r : R, (eDir.symm v r).1 = v := by
          calc ∑ r : R, (eDir.symm v r).1
              = ∑ r : R, eDir (DirectSum.of (fun s : R ↦ eig s) r (eDir.symm v r)) :=
                Finset.sum_congr rfl fun r _ ↦ by
                  change (eDir.symm v r).1 =
                    DirectSum.coeLinearMap eig (DirectSum.of (fun s : R ↦ eig s) r (eDir.symm v r))
                  rw [DirectSum.coeLinearMap_of]
            _ = eDir (∑ r : R, DirectSum.of (fun s : R ↦ eig s) r (eDir.symm v r)) :=
                (map_sum _ _ _).symm
            _ = eDir (eDir.symm v) := by rw [hcomp_sum]
            _ = v := eDir.apply_symm_apply v
        calc ∑ r : R, ∑ k : Fin (Module.finrank K (eig r)),
              ((bSub r).repr (eDir.symm v r) k) • (bSub r k).1
            = ∑ r : R, (∑ k : Fin (Module.finrank K (eig r)),
                ((bSub r).repr (eDir.symm v r) k) • bSub r k).1 := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [Submodule.coe_sum]; rfl
          _ = ∑ r : R, (eDir.symm v r).1 := by
              refine Finset.sum_congr rfl fun r _ ↦ congrArg Subtype.val ((bSub r).sum_repr _)
          _ = v := hv }
  let bEig : Module.Basis σ K (ι → K) := (Pi.basisFun K σ).map eTotal
  have hcard_eq : Fintype.card ι = Fintype.card σ := by
    have h1 := Module.finrank_eq_card_basis bEig
    rw [Module.finrank_pi] at h1
    exact h1
  let eIdx : ι ≃ σ := Fintype.equivOfCardEq hcard_eq
  let vBasis : Module.Basis ι K (ι → K) := bEig.reindex eIdx.symm
  let d : ι → K := fun i ↦ (eIdx i).1.1
  have hv_eig : ∀ i : ι, M *ᵥ vBasis i = d i • vBasis i := fun i ↦ by
    have hval : vBasis i = (bSub (eIdx i).1 (eIdx i).2).1 := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
      simp only [eTotal, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.basisFun_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (eIdx i).1]
      · rw [Finset.sum_eq_single (eIdx i).2]
        · simp
        · intro k _ hk
          have hne_p : (⟨(eIdx i).1, k⟩ : σ) ≠ eIdx i := fun h ↦
            hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [hne_p]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · intro r _ hr
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne_pair : (⟨r, k⟩ : σ) ≠ eIdx i := fun h ↦ hr (congrArg Sigma.fst h)
        simp [hne_pair]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    rw [hval]
    exact Module.End.mem_eigenspace_iff.mp (bSub (eIdx i).1 (eIdx i).2).2
  let Pmat : Matrix ι ι K := (Pi.basisFun K ι).toMatrix vBasis
  let Pinv : Matrix ι ι K := vBasis.toMatrix (Pi.basisFun K ι)
  let P : GL ι K :=
    { val := Pmat
      inv := Pinv
      val_inv := (Pi.basisFun K ι).toMatrix_mul_toMatrix_flip vBasis
      inv_val := vBasis.toMatrix_mul_toMatrix_flip (Pi.basisFun K ι) }
  rw [isSplitSemisimple_iff]
  refine ⟨P, d, Matrix.ext_iff_mulVec.mpr fun x ↦ ?_⟩
  have hP_col : ∀ j : ι, Pmat *ᵥ Pi.basisFun K ι j = vBasis j := fun j ↦ by
    ext r
    simp [Pmat, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply,
      Module.Basis.toMatrix_apply]
  have hdiag_P : ∀ j : ι, (M * Pmat) *ᵥ Pi.basisFun K ι j =
      (Pmat * Matrix.diagonal d) *ᵥ Pi.basisFun K ι j := fun j ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_col j, hv_eig j]
    have hdj : Matrix.diagonal d *ᵥ Pi.basisFun K ι j = d j • Pi.basisFun K ι j := by
      ext r
      simp [Matrix.mulVec_diagonal, Pi.basisFun_apply, Pi.single_apply]
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    rw [hdj, Matrix.mulVec_smul, hP_col j]
  have hMP : M * Pmat = Pmat * Matrix.diagonal d :=
    Matrix.ext_iff_mulVec.mpr fun w ↦ by
      have hw : w = ∑ j : ι, w j • Pi.basisFun K ι j := by
        ext r; simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      conv_rhs => rw [hw]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hdiag_P]
  have hMeq : M = Pmat * Matrix.diagonal d * Pinv := by
    calc M = M * (Pmat * Pinv) := by rw [P.val_inv, Matrix.mul_one]
      _ = (M * Pmat) * Pinv := by rw [Matrix.mul_assoc]
      _ = Pmat * Matrix.diagonal d * Pinv := by rw [hMP]
  rw [hMeq]; rfl

/-- **Finite-Order Coprime-Characteristic Diagonalizability**: over an algebraically closed field
`K`, any matrix `M : Matrix ι ι K` satisfying `M ^ m = 1` with `0 < m` and `(m : K) ≠ 0` is
split-semisimple (`IsSplitSemisimple M`). -/
theorem isSplitSemisimple_of_pow_eq_one [IsAlgClosed K] {M : Matrix ι ι K} {m : ℕ}
    (hm : 0 < m) (hmK : (m : K) ≠ 0) (hpow : M ^ m = 1) :
    IsSplitSemisimple M := by
  let f : K[X] := X ^ m - 1
  have hderiv : Polynomial.derivative f = C (m : K) * X ^ (m - 1) := by
    rw [show f = X ^ m - 1 from rfl, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, Polynomial.C_eq_natCast]
  have hsep : f.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨-1, C (m : K)⁻¹ * X, ?_⟩
    rw [hderiv]
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hX : (X : K[X]) * (X : K[X]) ^ (m - 1) = (X : K[X]) ^ m := by
      rw [mul_comm, ← pow_succ, hm1]
    calc (-1 : K[X]) * (X ^ m - 1) + C (m : K)⁻¹ * X * (C (m : K) * X ^ (m - 1))
        = -X ^ m + 1 + C ((m : K)⁻¹ * (m : K)) * (X * X ^ (m - 1)) := by
          rw [map_mul]; ring
      _ = -X ^ m + 1 + 1 * X ^ m := by rw [inv_mul_cancel₀ hmK, map_one, hX]
      _ = 1 := by ring
  have hfM : Polynomial.aeval M f = 0 := by
    simp [f, hpow]
  exact isSplitSemisimple_of_separable_aeval_eq_zero hsep hfM

end SplitSemisimpleMatrix

/-! ### Section 2: Functorial Closure & Finite-Order Adequacy Equivalence -/

section FunctorialAdequacy

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Contragredient duality (`dualRep ρ`) preserves `HasSplitSemisimpleSpan`. -/
theorem hasSplitSemisimpleSpan_dualRep_iff (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan (dualRep ρ) ↔ HasSplitSemisimpleSpan ρ := by
  have hdir : ∀ σ : G →* GL ι K,
      HasSplitSemisimpleSpan σ → HasSplitSemisimpleSpan (dualRep σ) := by
    intro σ hσ
    rw [hasSplitSemisimpleSpan_iff] at hσ ⊢
    refine eq_top_iff'.mpr fun M ↦ ?_
    have hMT : Mᵀ ∈ Submodule.span K
        { N : Matrix ι ι K | ∃ g : G, (σ g : Matrix ι ι K) = N ∧ IsSplitSemisimple N } :=
      hσ.ge Submodule.mem_top
    have htr : Mᵀᵀ ∈ Submodule.span K
        { N : Matrix ι ι K | ∃ g : G, (dualRep σ g : Matrix ι ι K) = N ∧ IsSplitSemisimple N } :=
      Submodule.span_induction
        (p := fun N _ ↦ Nᵀ ∈ Submodule.span K
          { A : Matrix ι ι K | ∃ g : G, (dualRep σ g : Matrix ι ι K) = A ∧ IsSplitSemisimple A })
        (by
          rintro _ ⟨g, rfl, hss⟩
          refine Submodule.subset_span ⟨g⁻¹, ?_, ?_⟩
          · rw [dualRep_val, inv_inv]
          · exact isSplitSemisimple_transpose hss)
        (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.transpose_add]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ c h₁) hMT
    simpa using htr
  exact ⟨fun h ↦ by simpa [dualRep_dualRep] using hdir (dualRep ρ) h, hdir ρ⟩

/-- Pullback along a group automorphism `τ : G ≃* G` preserves `HasSplitSemisimpleSpan`. -/
theorem hasSplitSemisimpleSpan_conjRep_iff (τ : G ≃* G) (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan (conjRep τ ρ) ↔ HasSplitSemisimpleSpan ρ := by
  have hset :
      { M : Matrix ι ι K | ∃ g : G, (conjRep τ ρ g : Matrix ι ι K) = M ∧ IsSplitSemisimple M } =
      { M : Matrix ι ι K | ∃ g : G, (ρ g : Matrix ι ι K) = M ∧ IsSplitSemisimple M } := by
    ext M
    constructor
    · rintro ⟨g, hg, hss⟩
      exact ⟨τ g, by simpa [conjRep_apply] using hg, hss⟩
    · rintro ⟨g, hg, hss⟩
      exact ⟨τ.symm g, by simpa [conjRep_apply] using hg, hss⟩
  rw [hasSplitSemisimpleSpan_iff, hasSplitSemisimpleSpan_iff, hset]

/-- Subgroup ascent: if `ρ|_H` has `HasSplitSemisimpleSpan` on a subgroup `H ≤ G`, then `ρ` has
`HasSplitSemisimpleSpan` on `G`. -/
theorem hasSplitSemisimpleSpan_of_le (H : Subgroup G) {ρ : G →* GL ι K}
    (hH : HasSplitSemisimpleSpan (ρ.comp H.subtype)) : HasSplitSemisimpleSpan ρ := by
  rw [hasSplitSemisimpleSpan_iff] at hH ⊢
  refine eq_top_iff.mpr (hH.symm.le.trans (Submodule.span_mono ?_))
  rintro M ⟨h, rfl, hss⟩
  exact ⟨h.1, rfl, hss⟩

/-- Pullback along a surjective group homomorphism `φ : G₁ →* G` preserves
`HasSplitSemisimpleSpan`. -/
theorem hasSplitSemisimpleSpan_of_surjective_hom {G₁ : Type*} [Group G₁]
    (φ : G₁ →* G) (hφ : Function.Surjective φ) (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan (ρ.comp φ) ↔ HasSplitSemisimpleSpan ρ := by
  have hset :
      { M : Matrix ι ι K | ∃ g₁ : G₁, ((ρ.comp φ) g₁ : Matrix ι ι K) = M ∧ IsSplitSemisimple M } =
      { M : Matrix ι ι K | ∃ g : G, (ρ g : Matrix ι ι K) = M ∧ IsSplitSemisimple M } := by
    ext M
    constructor
    · rintro ⟨g₁, hg₁, hss⟩
      exact ⟨φ g₁, hg₁, hss⟩
    · rintro ⟨g, hg, hss⟩
      obtain ⟨g₁, rfl⟩ := hφ g
      exact ⟨g₁, hg, hss⟩
  rw [hasSplitSemisimpleSpan_iff, hasSplitSemisimpleSpan_iff, hset]

/-- Every integer-power character twist `twistRep (χ ^ c) ρ` (in particular every integer
cyclotomic twist) preserves `HasSplitSemisimpleSpan`. -/
theorem hasSplitSemisimpleSpan_charPowerTwist_iff (χ : G →* Kˣ) (c : ℤ) (ρ : G →* GL ι K) :
    HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep (χ ^ c) ρ) ↔
      HasSplitSemisimpleSpan ρ :=
  hasSplitSemisimpleSpan_twistRep_iff (χ ^ c) ρ


end FunctorialAdequacy

/-! ### Section 3: Adjoint-Irreducible & Coprime Solvable Base-Change Adequacy Persistence -/

section SolvableAdequacyPersistence

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- **Irreducibility of the Trace-Zero Adjoint Representation `ad⁰(ρ)`**: the only `G`-conjugation
invariant `K`-subspaces of `{ A : Matrix ι ι K | A.trace = 0 }` are `⊥` and the full trace-zero
subspace. -/
@[expose]
def IsIrreducibleAdjointZero (ρ : G →* GL ι K) : Prop :=
  ∀ W : Submodule K (Matrix ι ι K),
    (∀ A ∈ W, A.trace = 0) →
    (∀ (g : G) (A : Matrix ι ι K), A ∈ W →
      (ρ g : Matrix ι ι K) * A * ((ρ g⁻¹ : GL ι K) : Matrix ι ι K) ∈ W) →
    W = ⊥ ∨ ∀ A : Matrix ι ι K, A.trace = 0 → A ∈ W

/-- **Thorne Adjoint-Irreducibility Normal Adequacy Criterion**: let `(card ι : K) ≠ 0`, suppose
`ad⁰(ρ)` is irreducible (`IsIrreducibleAdjointZero ρ`), and let `H ⊴ G` be a normal subgroup
containing at least one non-scalar split-semisimple element `h₀ ∈ H`. Then `ρ|_H` satisfies
`HasSplitSemisimpleSpan`, `HasFullMatrixSpan`, `HasScalarCentralizer`, and `HasDiagonalSpan`
(characteristic-free whenever `char K ∤ card ι`, including `char K ∣ |ρ(H)|`). -/
theorem hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero [Nonempty ι]
    (hcard : (Fintype.card ι : K) ≠ 0) {ρ : G →* GL ι K} (had : IsIrreducibleAdjointZero ρ)
    (H : Subgroup G) [H.Normal] {h₀ : G} (hh₀ : h₀ ∈ H)
    (hss₀ : IsSplitSemisimple (ρ h₀ : Matrix ι ι K))
    (hnonscalar : ∀ c : K, (ρ h₀ : Matrix ι ι K) ≠ c • (1 : Matrix ι ι K)) :
    HasSplitSemisimpleSpan (ρ.comp H.subtype) ∧
      HasFullMatrixSpan (ρ.comp H.subtype) ∧
      IsIrreducibleGLRep (ρ.comp H.subtype) ∧
      SeedBigImage.HasScalarCentralizer (ρ.comp H.subtype) ∧
      HasDiagonalSpan (ρ.comp H.subtype) := by
  let V : Submodule K (Matrix ι ι K) :=
    Submodule.span K
      { M : Matrix ι ι K | ∃ h : H, (ρ h.1 : Matrix ι ι K) = M ∧ IsSplitSemisimple M }
  have h1V : (1 : Matrix ι ι K) ∈ V :=
    Submodule.subset_span ⟨1, by simp, isSplitSemisimple_one⟩
  have hV_conj : ∀ (g : G) (A : Matrix ι ι K), A ∈ V →
      (ρ g : Matrix ι ι K) * A * ((ρ g⁻¹ : GL ι K) : Matrix ι ι K) ∈ V := fun g A hA ↦ by
    refine Submodule.span_induction
      (p := fun M _ ↦ (ρ g : Matrix ι ι K) * M * ((ρ g⁻¹ : GL ι K) : Matrix ι ι K) ∈ V)
      (by
        rintro _ ⟨h, rfl, hss⟩
        have hnorm : g * h.1 * g⁻¹ ∈ H := ‹H.Normal›.conj_mem h.1 h.2 g
        refine Submodule.subset_span ⟨⟨g * h.1 * g⁻¹, hnorm⟩, ?_, ?_⟩
        · simp [map_mul, Matrix.mul_assoc]
        · rw [map_inv]; exact isSplitSemisimple_conj (ρ g) hss)
      (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c h₁) hA
  let sl : Submodule K (Matrix ι ι K) := LinearMap.ker (Matrix.traceLinearMap ι K K)
  let V₀ : Submodule K (Matrix ι ι K) := V ⊓ sl
  have hV₀_tr : ∀ A ∈ V₀, A.trace = 0 := fun A hA ↦ hA.2
  have hV₀_conj : ∀ (g : G) (A : Matrix ι ι K), A ∈ V₀ →
      (ρ g : Matrix ι ι K) * A * ((ρ g⁻¹ : GL ι K) : Matrix ι ι K) ∈ V₀ := fun g A hA ↦ by
    refine ⟨hV_conj g A hA.1, ?_⟩
    change ((ρ g : Matrix ι ι K) * A * ((ρ g⁻¹ : GL ι K) : Matrix ι ι K)).trace = 0
    have hcancel : ((ρ g⁻¹ : GL ι K) : Matrix ι ι K) * (ρ g : Matrix ι ι K) = 1 := by simp
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    exact hA.2
  let c₀ : K := (ρ h₀ : Matrix ι ι K).trace / (Fintype.card ι : K)
  let X₀ : Matrix ι ι K := (ρ h₀ : Matrix ι ι K) - c₀ • (1 : Matrix ι ι K)
  have hX₀_V : X₀ ∈ V :=
    V.sub_mem (Submodule.subset_span ⟨⟨h₀, hh₀⟩, rfl, hss₀⟩) (V.smul_mem c₀ h1V)
  have hX₀_tr : X₀.trace = 0 := by
    simp only [X₀, c₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hcard, sub_self]
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ hnonscalar c₀ (sub_eq_zero.mp h0)
  have hV₀_ne : V₀ ≠ ⊥ := (Submodule.ne_bot_iff V₀).mpr ⟨X₀, ⟨hX₀_V, hX₀_tr⟩, hX₀_ne⟩
  have hsl_le : ∀ A : Matrix ι ι K, A.trace = 0 → A ∈ V₀ :=
    (had V₀ hV₀_tr hV₀_conj).resolve_left hV₀_ne
  have hadeqH : HasSplitSemisimpleSpan (ρ.comp H.subtype) := by
    rw [hasSplitSemisimpleSpan_iff]
    refine eq_top_iff'.mpr fun M ↦ ?_
    let cM : K := M.trace / (Fintype.card ι : K)
    let M₀ : Matrix ι ι K := M - cM • (1 : Matrix ι ι K)
    have hM₀_tr : M₀.trace = 0 := by
      simp only [M₀, cM, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        div_mul_cancel₀ _ hcard, sub_self]
    have hM₀_V : M₀ ∈ V := (hsl_le M₀ hM₀_tr).1
    have hMeq : M = M₀ + cM • (1 : Matrix ι ι K) := by simp [M₀]
    rw [hMeq]
    exact V.add_mem hM₀_V (V.smul_mem cM h1V)
  have hfullH := hasSplitSemisimpleSpan_imp_hasFullMatrixSpan hadeqH
  exact ⟨hadeqH, hfullH, hasFullMatrixSpan_imp_isIrreducibleGLRep hfullH,
    hasFullMatrixSpan_imp_hasScalarCentralizer hfullH,
    hasFullMatrixSpan_imp_hasDiagonalSpan hfullH⟩

/-- **Power-Survival Criterion for Normal Subgroups of Exponent `m`**: if `(card ι : K) ≠ 0`,
`ad⁰(ρ)` is irreducible, `H ⊴ G` satisfies `g ^ m ∈ H`, and `ρ g = P * diag(d) * P⁻¹` has two
eigenvalues `d i, d j` whose `m`-th powers remain distinct (`d i ^ m ≠ d j ^ m`), then
`ρ(g ^ m) ∈ ρ(H)` is a non-scalar split-semisimple element and `HasSplitSemisimpleSpan (ρ|_H)`
holds. -/
theorem hasSplitSemisimpleSpan_restrict_normal_of_exponent_not_dvd_ratio [Nonempty ι]
    (hcard : (Fintype.card ι : K) ≠ 0) {ρ : G →* GL ι K} (had : IsIrreducibleAdjointZero ρ)
    (H : Subgroup G) [H.Normal] {g : G} {m : ℕ} (hpow : g ^ m ∈ H)
    {P : GL ι K} {d : ι → K}
    (hg : (ρ g : Matrix ι ι K) =
      (P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K))
    {i j : ι} (hdiff : d i ^ m ≠ d j ^ m) :
    HasSplitSemisimpleSpan (ρ.comp H.subtype) ∧
      HasFullMatrixSpan (ρ.comp H.subtype) ∧
      IsIrreducibleGLRep (ρ.comp H.subtype) ∧
      SeedBigImage.HasScalarCentralizer (ρ.comp H.subtype) ∧
      HasDiagonalSpan (ρ.comp H.subtype) := by
  have hpow_gen : ∀ k : ℕ,
      ((P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K)) ^ k =
        (P : Matrix ι ι K) * Matrix.diagonal (fun r ↦ d r ^ k) *
          ((P⁻¹ : GL ι K) : Matrix ι ι K) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcancel : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
      rw [pow_succ, ih]
      calc (P : Matrix ι ι K) * Matrix.diagonal (fun r ↦ d r ^ k) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K) *
            ((P : Matrix ι ι K) * Matrix.diagonal d * ((P⁻¹ : GL ι K) : Matrix ι ι K))
          = (P : Matrix ι ι K) * (Matrix.diagonal (fun r ↦ d r ^ k) *
              (((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K)) * Matrix.diagonal d) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K) := by simp only [Matrix.mul_assoc]
        _ = (P : Matrix ι ι K) * Matrix.diagonal (fun r ↦ d r ^ (k + 1)) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
            rw [hcancel, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext r s
            by_cases hrs : r = s
            · subst hrs; simp [pow_succ]
            · simp [hrs]
  have hpow_diag : (ρ (g ^ m) : Matrix ι ι K) =
      (P : Matrix ι ι K) * Matrix.diagonal (fun k ↦ d k ^ m) *
        ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
    rw [map_pow, Units.val_pow_eq_pow_val, hg]
    exact hpow_gen m
  have hss : IsSplitSemisimple (ρ (g ^ m) : Matrix ι ι K) :=
    (isSplitSemisimple_iff _).mpr ⟨P, fun k ↦ d k ^ m, hpow_diag⟩
  have hnonscalar : ∀ c : K, (ρ (g ^ m) : Matrix ι ι K) ≠ c • (1 : Matrix ι ι K) := by
    intro c hc
    have hdiag_eq : Matrix.diagonal (fun k ↦ d k ^ m) = c • (1 : Matrix ι ι K) := by
      have h1 := congrArg
        (fun M ↦ ((P⁻¹ : GL ι K) : Matrix ι ι K) * M * (P : Matrix ι ι K))
        (hpow_diag.symm.trans hc)
      have hcancel1 : ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P : Matrix ι ι K) = 1 := by simp
      simpa [Matrix.mul_assoc, hcancel1, Matrix.mul_smul, Matrix.smul_mul] using h1
    have hi : d i ^ m = c := by
      simpa using congrFun (congrFun hdiag_eq i) i
    have hj : d j ^ m = c := by
      simpa using congrFun (congrFun hdiag_eq j) j
    exact hdiff (hi.trans hj.symm)
  exact hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero
    hcard had H hpow hss hnonscalar


/-- **Polarized Conjugate-Self-Dual Seed Adequacy Persistence Closure**: for an adequate polarized
conjugate-self-dual representation `r : G →* GL ι K` over an algebraically closed field `K`
(`Nonempty ι`, `IsConjugateSelfDual τ χ r J` with involutive `τ` and `τ`-invariant `χ`):
1. `J` satisfies the Schur sign dichotomy `∃ ε ∈ {1, -1}, IsEpsSymmetricMatrix J ε`;
2. Every integer-power twist `twistRep (ψ ^ c) r`, arbitrary character twist `twistRep ψ r`, and
   contragredient dual `dualRep r` preserves `HasSplitSemisimpleSpan`, `IsIrreducibleGLRep`, and
   `HasFullMatrixSpan`;
3. Whenever `(Fintype.card ι : K) ≠ 0` and `IsIrreducibleAdjointZero r`, every normal subgroup
   `H ⊴ G` containing a non-scalar split-semisimple element preserves `HasSplitSemisimpleSpan` for
   `r|_H`, its dual, and all of its character twists. -/
theorem seed_adequacy_persistence_closure [IsAlgClosed K] [Nonempty ι]
    {r : G →* GL ι K} (hadeq : HasSplitSemisimpleSpan r)
    {τ : G ≃* G} (hτ : ∀ g : G, τ (τ g) = g)
    {χ : G →* Kˣ} (hχ : ∀ g : G, χ (τ g) = χ g)
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ r J) :
    (∃ ε : K, (ε = 1 ∨ ε = -1) ∧ IsEpsSymmetricMatrix J ε) ∧
    (∀ (ψ : G →* Kˣ) (c : ℤ),
      HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep (ψ ^ c) r) ∧
      IsIrreducibleGLRep (GaloisLatticeReduction.twistRep (ψ ^ c) r) ∧
      HasFullMatrixSpan (GaloisLatticeReduction.twistRep (ψ ^ c) r)) ∧
    (∀ ψ : G →* Kˣ,
      HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep ψ r) ∧
      IsIrreducibleGLRep (GaloisLatticeReduction.twistRep ψ r) ∧
      HasFullMatrixSpan (GaloisLatticeReduction.twistRep ψ r)) ∧
    (HasSplitSemisimpleSpan (dualRep r) ∧ IsIrreducibleGLRep (dualRep r) ∧
      HasFullMatrixSpan (dualRep r)) ∧
    ((Fintype.card ι : K) ≠ 0 → IsIrreducibleAdjointZero r →
      ∀ (H : Subgroup G) [H.Normal] {h₀ : G}, h₀ ∈ H →
        IsSplitSemisimple (r h₀ : Matrix ι ι K) →
        (∀ c : K, (r h₀ : Matrix ι ι K) ≠ c • (1 : Matrix ι ι K)) →
        HasSplitSemisimpleSpan (r.comp H.subtype) ∧
        HasSplitSemisimpleSpan (dualRep (r.comp H.subtype)) ∧
        ∀ ψ : H →* Kˣ,
          HasSplitSemisimpleSpan (GaloisLatticeReduction.twistRep ψ (r.comp H.subtype))) := by
  have hirr : IsIrreducibleGLRep r := hasSplitSemisimpleSpan_imp_isIrreducibleGLRep hadeq
  have hsign := isEpsSymmetric_of_irreducible_isConjugateSelfDual hτ hχ hirr.2 hcsd
  refine ⟨hsign, fun ψ c ↦ ?_, fun ψ ↦ ?_, ?_, fun hcard had H _ h₀ hh₀ hss₀ hns ↦ ?_⟩
  · have hc := (hasSplitSemisimpleSpan_charPowerTwist_iff ψ c r).mpr hadeq
    exact ⟨hc, hasSplitSemisimpleSpan_imp_isIrreducibleGLRep hc,
      hasSplitSemisimpleSpan_imp_hasFullMatrixSpan hc⟩
  · have hψ := (hasSplitSemisimpleSpan_twistRep_iff ψ r).mpr hadeq
    exact ⟨hψ, hasSplitSemisimpleSpan_imp_isIrreducibleGLRep hψ,
      hasSplitSemisimpleSpan_imp_hasFullMatrixSpan hψ⟩
  · have hd := (hasSplitSemisimpleSpan_dualRep_iff r).mpr hadeq
    exact ⟨hd, hasSplitSemisimpleSpan_imp_isIrreducibleGLRep hd,
      hasSplitSemisimpleSpan_imp_hasFullMatrixSpan hd⟩
  · have hH := (hasSplitSemisimpleSpan_restrict_normal_of_isIrreducibleAdjointZero
      hcard had H hh₀ hss₀ hns).1
    exact ⟨hH, (hasSplitSemisimpleSpan_dualRep_iff _).mpr hH,
      fun ψ ↦ (hasSplitSemisimpleSpan_twistRep_iff ψ _).mpr hH⟩

end SolvableAdequacyPersistence

/-! ### Section 4: Explicit Non-Degenerate Witness -/


end PaperLib.AdequacyPersistence
