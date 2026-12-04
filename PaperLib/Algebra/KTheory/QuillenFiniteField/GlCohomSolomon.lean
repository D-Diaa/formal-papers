/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomAlternant
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlPolyExt
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free Solomon Invariant Theorem, Weyl Invariants, and Brauer–Chern Polynomials

This module establishes the invariant-theoretic core of Quillen's (1972) computation of the
mod-`ℓ` cohomology of `GL_N(𝔽_q)` over an arbitrary integral domain `R` (covering both odd primes
and characteristic `2`):

1. **Characteristic-Free Solomon Theorem (`solomonHom`, `mem_range_solomonHom_iff`)**:
   Injectivity (`solomonHom_injective`) and exact image characterization
   `f ∈ Set.range (solomonHom R m) ↔ IsPermInvariant f ∧ DiagVanishing f` over any integral domain
   `R`. Whenever `(2 : R) ≠ 0`, `solomonEquivPermInvariant` gives the full Solomon isomorphism
   `PolyExtAlg R m ≃ₐ[R] permInvariantSubalg R m`.
2. **Weyl-Group Invariants for `C_r^m ⋊ S_m` (`weylInvariantsEquiv`)**:
   For any primitive `r`-th root of unity `ζ : Rˣ` (`(2 : R) ≠ 0`), `(PolyExtAlg R m)^{C_r^m ⋊ S_m}`
   is isomorphic to `PolyExtAlg R m` via `x_j ↦ σ_{j+1}(x_0^r, …, x_{m-1}^r)` and
   `y_j ↦ ∑_a (∂_a σ_{j+1})(x^r) · x_a^{r-1} y_a`.
3. **Brauer-Orbit Chern Compatibility (`brauerOrbitRoots`, `chernClass_brauerOrbitRoots`)**:
   Proves `totalChernPoly` and `chernClass` on Frobenius orbits `(i, s) ↦ u^s x_i` vanish unless
   `r ∣ k`, where they match `((-1)^(r - 1))^(k / r) * σ_{k / r}(x_0^r, …, x_{m-1}^r)`.

## References

* L. Solomon, *Invariants of finite reflection groups*, Nagoya Math. J. **22** (1963), 57–64.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–6.
-/

public noncomputable section

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

open PolyExtAlg

/-! ### 1. Characteristic-Free Solomon Invariant Theorem (All Ranks `m ≥ 0`) -/

section SolomonTheorem

variable {R : Type*} {m : ℕ} [CommRing R]

/-- Diagonal-vanishing predicate: for every subset `I` and distinct `i, j ∈ I`, setting `x_j = x_i`
annihilates `f.coeff I`. -/
@[expose] def DiagVanishing (f : PolyExtAlg R m) : Prop :=
  ∀ (I : Finset (Fin m)), ∀ i ∈ I, ∀ j ∈ I, i ≠ j → evalPairEq i j (f.coeff I) = 0

theorem diagVanishing_iff (f : PolyExtAlg R m) :
    DiagVanishing f ↔
      ∀ (I : Finset (Fin m)), ∀ i ∈ I, ∀ j ∈ I, i ≠ j → evalPairEq i j (f.coeff I) = 0 := Iff.rfl

variable (R m) in
/-- The Solomon algebra homomorphism `x_j ↦ σ_{j+1}(x)`, `y_j ↦ ∑_a (∂_{x_a} σ_{j+1}) y_a`. -/
def solomonHom : PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  (extMap (esymmJacobian R m)).comp (polyBaseMap (esymmPolyHom R m))

variable (R m) in
theorem solomonHom_injective [IsDomain R] :
    Function.Injective (solomonHom R m) :=
  (extMap_injective_of_det_ne_zero _ (esymmJacobian_det_ne_zero R m)).comp
    (polyBaseMap_injective (esymmPolyHom_injective R m))

private theorem permAct_extMap_signedVandermonde_of_symm (h : PolyExtAlg R m)
    (hsym : ∀ I, h.coeff I ∈ MvPolynomial.symmetricSubalgebra (Fin m) R) :
    IsPermInvariant (extMap (signedVandermonde R m) h) := by
  have hgen : ∀ (σ : Equiv.Perm (Fin m)) (t : Fin m),
      permAct σ (extMap (signedVandermonde R m) (yGen t)) =
        extMap (signedVandermonde R m) (yGen t) := fun σ t ↦ by
    rw [extMap_yGen, map_sum]
    simp_rw [map_mul, permAct_polyIncl, permAct_yGen, signedVandermonde_apply, map_pow, map_neg,
      MvPolynomial.rename_X]
    exact Equiv.sum_comp σ fun a : Fin m ↦
      (-polyIncl (MvPolynomial.X a : MvPolynomial (Fin m) R)) ^ t.val * yGen a
  rw [isPermInvariant_iff]
  intro σ
  rw [eq_sum_single h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl, map_mul, permAct_polyIncl, (hsym I) σ]
  congr 1
  rw [← yMonom_eq_single, yMonom_eq_list_prod, map_list_prod, map_list_prod, List.map_map,
    List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ hgen σ t

theorem isPermInvariant_solomonHom (f : PolyExtAlg R m) :
    IsPermInvariant (solomonHom R m f) := by
  rw [solomonHom, AlgHom.comp_apply, esymmJacobian_eq_mul, extMap_mul, AlgHom.comp_apply]
  refine permAct_extMap_signedVandermonde_of_symm _ fun I ↦ ?_
  refine extMap_mem_subalgebra _ (esymmUnitriangular_mem_symmetric R m) _ (fun J ↦ ?_) I
  exact (mem_range_esymmPolyHom_iff R m _).mp ⟨f.coeff J, (polyBaseMap_coeff _ _ _).symm⟩

theorem diagVanishing_solomonHom (f : PolyExtAlg R m) : DiagVanishing (solomonHom R m f) := by
  rw [solomonHom, AlgHom.comp_apply, esymmJacobian_eq_mul, extMap_mul, AlgHom.comp_apply]
  set h := extMap (esymmUnitriangular R m) (polyBaseMap (esymmPolyHom R m) f)
  intro I i hi j hj hij
  rw [eq_sum_single h, map_sum, sum_coeff, map_sum]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl, ← yMonom_eq_single, polyIncl_mul_coeff,
    map_mul]
  refine mul_eq_zero_of_right _ ?_
  by_cases hcard : I.card = J.card
  · rw [extMap_yMonom_coeff_eq_submatrixDet _ I J hcard rfl, submatrixDet_eq_det]
    change (evalPairEq i j).toRingHom _ = 0
    rw [RingHom.map_det]
    let ai : Fin J.card := (I.orderIsoOfFin hcard).symm ⟨i, hi⟩
    let aj : Fin J.card := (I.orderIsoOfFin hcard).symm ⟨j, hj⟩
    have haij : ai ≠ aj := fun heq ↦
      hij (congrArg Subtype.val ((I.orderIsoOfFin hcard).symm.injective heq))
    refine Matrix.det_zero_of_row_eq haij (funext fun b ↦ ?_)
    have hvi : I.orderEmbOfFin hcard ai = i := by
      change ((I.orderIsoOfFin hcard ai : {x // x ∈ I}) : Fin m) = i; simp [ai]
    have hvj : I.orderEmbOfFin hcard aj = j := by
      change ((I.orderIsoOfFin hcard aj : {x // x ∈ I}) : Fin m) = j; simp [aj]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, hvi, hvj, signedVandermonde_apply, map_pow, map_neg,
      evalPairEq_X, ↓reduceIte, hij]
  · rw [extMap_yMonom_coeff_card_ne _ I J hcard, map_zero]

/-! #### 3d. Reduction of Alternants via Monic Symmetric Polynomial Division -/

private theorem poly_sum_coeff {S ι : Type*} [Semiring S] (s : Finset ι)
    (f : ι → Polynomial S) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat _ => simp [Finset.sum_insert hat]

private theorem alternant_in_extMap_signedVandermonde {k : ℕ} (hk : k ≤ m) (d : Fin k → ℕ) :
    ∃ h : PolyExtAlg R m,
      (∀ J, h.coeff J ∈ MvPolynomial.symmetricSubalgebra (Fin m) R) ∧
      (∀ J, J.card ≠ k → h.coeff J = 0) ∧
      (extMap (signedVandermonde R m) h).coeff (initSub (m := m) k) =
        Matrix.det (Matrix.of fun a b : Fin k ↦
          (MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ : MvPolynomial (Fin m) R) ^ (d b)) := by
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, fun _ ↦ Subalgebra.zero_mem _, fun _ _ ↦ rfl, Subsingleton.elim _ _⟩
  let S := MvPolynomial.symmetricSubalgebra (Fin m) R
  -- Monic polynomial `F(T) = ∏_{i < m} (T + X_i) ∈ S[T]` annihilating `-X_a` for all `a : Fin m`
  let F : Polynomial S :=
    ∑ t ∈ Finset.range (m + 1),
      Polynomial.C ⟨MvPolynomial.esymm (Fin m) R (m - t),
        MvPolynomial.esymm_isSymmetric (Fin m) R (m - t)⟩ * Polynomial.X ^ t
  have hF_map : F.map S.val.toRingHom =
      ∏ a : Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X a)) := by
    have hprod : ∏ a : Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X a)) =
        ∑ t ∈ Finset.range (m + 1),
          Polynomial.C (MvPolynomial.esymm (Fin m) R (m - t)) * Polynomial.X ^ t := by
      rw [Finset.prod_add]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      change (∑ s ∈ Finset.univ.powerset,
          (∏ _a ∈ s, Polynomial.X) *
            ∏ a ∈ Finset.univ \ s, Polynomial.C (MvPolynomial.X a)).coeff n =
        (∑ t ∈ Finset.range (m + 1),
          Polynomial.C (MvPolynomial.esymm (Fin m) R (m - t)) * Polynomial.X ^ t).coeff n
      rw [poly_sum_coeff, poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n ≤ m
      · rw [Finset.sum_eq_single n (fun t _ htn ↦ by simp [htn.symm])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))]
        simp only [↓reduceIte, MvPolynomial.esymm]
        have hterm : ∀ s : Finset (Fin m),
            (((Polynomial.X : Polynomial (MvPolynomial (Fin m) R)) ^ s.card) *
              (∏ a ∈ Finset.univ \ s, Polynomial.C (MvPolynomial.X a))).coeff n =
            if s.card = n then ∏ a ∈ Finset.univ \ s, MvPolynomial.X a else 0 := fun s ↦ by
          rw [← map_prod Polynomial.C, mul_comm, Polynomial.coeff_C_mul_X_pow]
          by_cases hsn : s.card = n
          · simp [hsn]
          · simp [hsn, Ne.symm hsn]
        simp_rw [Finset.prod_const, hterm]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun s _ ↦ Finset.univ \ s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs
          rw [Finset.mem_filter] at hs
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
            Fintype.card_fin, hs.2]
        · intro s₁ _ s₂ _ heq
          have h1 : s₁ = Finset.univ \ (Finset.univ \ s₁) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₁)).symm
          have h2 : s₂ = Finset.univ \ (Finset.univ \ s₂) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_univ s₂)).symm
          rw [h1, h2, heq]
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          refine ⟨Finset.univ \ t, ?_, Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
            Fintype.card_fin, ht.2]
          omega
      · rw [Finset.sum_eq_zero fun s _ ↦ ?_]
        · symm
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have htn : n ≠ t := by have := Finset.mem_range.mp ht; omega
          simp [htn]
        · rw [Finset.prod_const, ← map_prod Polynomial.C, mul_comm, Polynomial.coeff_C_mul_X_pow]
          have hlt : n ≠ s.card := by
            have := Finset.card_le_univ s; rw [Fintype.card_fin] at this; omega
          simp [hlt]
    rw [hprod]
    simp [F, Polynomial.map_sum]
  have hF_natDeg : F.natDegree = m := by
    refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [poly_sum_coeff, Finset.sum_eq_single m]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Nat.sub_self, MvPolynomial.esymm_zero]
      intro h0
      exact one_ne_zero (congrArg Subtype.val h0)
    · intro t _ htm; simp [htm.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hF_monic : F.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hF_natDeg, poly_sum_coeff,
      Finset.sum_eq_single m]
    · apply Subtype.ext; simp
    · intro t _ htm; simp [htm.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  -- Remainder of `T^(d b)` modulo `F`
  let rem (n : ℕ) : Polynomial S := (Polynomial.X ^ n : Polynomial S) %ₘ F
  have hpow_eq : ∀ (n : ℕ) (a : Fin m),
      (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ n =
        ∑ t : Fin m, (-MvPolynomial.X a) ^ t.val *
          (((-1 : MvPolynomial (Fin m) R) ^ n) *
            ((rem n).coeff t.val : MvPolynomial (Fin m) R)) := by
    intro n a
    have hdiv : (Polynomial.X ^ n : Polynomial S) =
        F * ((Polynomial.X ^ n : Polynomial S) /ₘ F) + rem n := by
      dsimp only [rem]
      rw [add_comm, Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial S) F]
    have heval := congrArg
      (fun P : Polynomial S ↦ Polynomial.eval (-MvPolynomial.X a) (P.map S.val.toRingHom)) hdiv
    simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul,
      hF_map] at heval
    have hFa : Polynomial.eval (-MvPolynomial.X a : MvPolynomial (Fin m) R)
        (∏ i : Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X i))) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [hFa, zero_mul, zero_add] at heval
    have hrem_eval : Polynomial.eval (-MvPolynomial.X a) ((rem n).map S.val.toRingHom) =
        ∑ t : Fin m, (-MvPolynomial.X a) ^ t.val *
          ((rem n).coeff t.val : MvPolynomial (Fin m) R) := by
      rw [Polynomial.eval_eq_sum_range' (n := m)]
      · rw [Fin.sum_univ_eq_sum_range (fun t ↦
          (-MvPolynomial.X a) ^ t * ((rem n).coeff t : MvPolynomial (Fin m) R))]
        refine Finset.sum_congr rfl fun t _ ↦ by rw [Polynomial.coeff_map, mul_comm]; rfl
      · by_cases hrem0 : (rem n).map S.val.toRingHom = 0
        · rw [hrem0, Polynomial.natDegree_zero]
          by_cases hm0 : m = 0
          · subst hm0; exact Fin.elim0 a
          · omega
        · have h1 : ((rem n).map S.val.toRingHom).natDegree ≤ (rem n).natDegree :=
            Polynomial.natDegree_map_le
          have h2 : (rem n).natDegree < m := by
            have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ n : Polynomial S) hF_monic
            rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero, hF_natDeg] at hlt
            by_cases hr0 : rem n = 0
            · rw [hr0, Polynomial.natDegree_zero]
              by_cases hm0 : m = 0
              · subst hm0; exact Fin.elim0 a
              · omega
            · rw [Polynomial.degree_eq_natDegree hr0] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          exact lt_of_le_of_lt h1 h2
    rw [hrem_eval] at heval
    have hmul := congrArg (fun x ↦ ((-1 : MvPolynomial (Fin m) R) ^ n) * x) heval
    have hlhs : ((-1 : MvPolynomial (Fin m) R) ^ n) * (-MvPolynomial.X a) ^ n =
        (MvPolynomial.X a) ^ n := by rw [← mul_pow]; simp
    rw [hlhs, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  let B : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
    Matrix.of fun t j ↦
      if h : j.val < k then
        ((-1 : MvPolynomial (Fin m) R) ^ d ⟨j.val, h⟩) *
          ((rem (d ⟨j.val, h⟩)).coeff t.val : MvPolynomial (Fin m) R)
      else 0
  have hB_sym : ∀ t j, B t j ∈ S := fun t j ↦ by
    simp only [B, Matrix.of_apply]
    split_ifs
    · exact Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        ((rem _).coeff t.val).2
    · exact Subalgebra.zero_mem _
  let I₀ := initSub (m := m) k
  have hI₀ : I₀.card = k := card_initSub hk
  refine ⟨extMap B (yMonom I₀), ?_, ?_, ?_⟩
  · intro J
    refine extMap_mem_subalgebra B hB_sym (yMonom I₀) (fun K ↦ ?_) J
    by_cases hK : K = I₀
    · simp [hK]
    · simp [hK]
  · intro J hJk
    exact extMap_yMonom_coeff_card_ne B J I₀ (by rw [hI₀]; exact hJk)
  · rw [← AlgHom.comp_apply, ← extMap_mul, extMap_yMonom_coeff_eq_submatrixDet _ I₀ I₀ hI₀ hI₀,
      submatrixDet_eq_det]
    congr 1
    refine Matrix.ext fun a b ↦ ?_
    have hIemb : ∀ u : Fin k,
        I₀.orderEmbOfFin hI₀ u = ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ := fun u ↦ by
      let emb : Fin k ↪o Fin m :=
        OrderEmbedding.ofStrictMono (fun x : Fin k ↦ (⟨x.val, lt_of_lt_of_le x.isLt hk⟩ : Fin m))
          (fun x y hxy ↦ hxy)
      have huniq := Finset.orderEmbOfFin_unique (s := I₀) hI₀ (f := emb)
        (fun x ↦ mem_initSub_iff.mpr x.isLt) emb.strictMono
      exact congrFun huniq.symm u
    simp only [Matrix.of_apply]
    rw [hIemb a, hIemb b, Matrix.mul_apply, hpow_eq (d b)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [signedVandermonde_apply, B, b.isLt]

/-! #### 3e. Exact Image Characterization of `solomonHom` over Any Integral Domain -/

private theorem eq_of_isPermInvariant_of_coeff_initSub_eq {k : ℕ} (hk : k ≤ m)
    {f₁ f₂ : PolyExtAlg R m} (h1 : IsPermInvariant f₁) (h2 : IsPermInvariant f₂)
    (hdeg1 : ∀ I, I.card ≠ k → f₁.coeff I = 0) (hdeg2 : ∀ I, I.card ≠ k → f₂.coeff I = 0)
    (hinit : f₁.coeff (initSub (m := m) k) = f₂.coeff (initSub (m := m) k)) :
    f₁ = f₂ := by
  ext1 I
  by_cases hcard : I.card = k
  · let I₀ := initSub (m := m) k
    have hI₀ : I₀.card = k := card_initSub hk
    let eI : {x : Fin m // x ∈ I₀} ≃ {x : Fin m // x ∈ I} :=
      (I₀.orderIsoOfFin hI₀).symm.trans (I.orderIsoOfFin hcard)
    have hcomp_card : (I₀ᶜ : Finset (Fin m)).card = (Iᶜ : Finset (Fin m)).card := by
      rw [Finset.card_compl, Finset.card_compl, hI₀, hcard]
    let eC : {x : Fin m // x ∈ (I₀ᶜ : Finset (Fin m))} ≃ {x : Fin m // x ∈ (Iᶜ : Finset (Fin m))} :=
      ((I₀ᶜ : Finset (Fin m)).orderIsoOfFin rfl).symm.trans
        ((Iᶜ : Finset (Fin m)).orderIsoOfFin hcomp_card.symm)
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun x ↦ if hx : x ∈ I₀ then (eI ⟨x, hx⟩).1 else (eC ⟨x, Finset.mem_compl.mpr hx⟩).1
        invFun := fun y ↦ if hy : y ∈ I then (eI.symm ⟨y, hy⟩).1 else
          (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x ∈ I₀
          · simp [hx, (eI ⟨x, hx⟩).2]
          · have hnot : (eC ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ I :=
              Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp [hx, hnot]
        right_inv := fun y ↦ by
          by_cases hy : y ∈ I
          · simp [hy, (eI.symm ⟨y, hy⟩).2]
          · have hnot : (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ I₀ :=
              Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp [hy, hnot] }
    have hmap : I.map σ⁻¹.toEmbedding = I₀ := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change (if hy' : y ∈ I then (eI.symm ⟨y, hy'⟩).1 else _) ∈ I₀
        simp [hy, (eI.symm ⟨y, hy⟩).2]
      · intro hx
        refine ⟨σ x, ?_, by simp⟩
        change (if hx' : x ∈ I₀ then (eI ⟨x, hx'⟩).1 else _) ∈ I
        simp [hx, (eI ⟨x, hx⟩).2]
    have hc1 : f₁.coeff I = ((permSetSign σ I₀ : ℤ) : MvPolynomial (Fin m) R) *
        MvPolynomial.rename σ (f₁.coeff I₀) := by
      have := congrArg (fun u : PolyExtAlg R m ↦ u.coeff I) (isPermInvariant_iff.mp h1 σ)
      rw [permAct_coeff, hmap] at this
      exact this.symm
    have hc2 : f₂.coeff I = ((permSetSign σ I₀ : ℤ) : MvPolynomial (Fin m) R) *
        MvPolynomial.rename σ (f₂.coeff I₀) := by
      have := congrArg (fun u : PolyExtAlg R m ↦ u.coeff I) (isPermInvariant_iff.mp h2 σ)
      rw [permAct_coeff, hmap] at this
      exact this.symm
    rw [hc1, hc2, hinit]
  · rw [hdeg1 I hcard, hdeg2 I hcard]

private theorem map_swap_inv_eq_self {I : Finset (Fin m)} {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) :
    I.map (Equiv.swap i j)⁻¹.toEmbedding = I := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hx ↦ ⟨Equiv.swap i j x, ?_, by simp⟩⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases hyi : y = i
    · subst hyi; simpa using hj
    · by_cases hyj : y = j
      · subst hyj; simpa using hi
      · simpa [Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
  · by_cases hxi : x = i
    · subst hxi; simpa using hj
    · by_cases hxj : x = j
      · subst hxj; simpa using hi
      · simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx

private theorem exists_extMap_signedVandermonde_of_homog [IsDomain R] {k : ℕ} (hk : k ≤ m)
    {f : PolyExtAlg R m} (hinv : IsPermInvariant f) (hdiag : DiagVanishing f)
    (hdeg : ∀ I, I.card ≠ k → f.coeff I = 0) :
    ∃ h : PolyExtAlg R m,
      (∀ I, h.coeff I ∈ MvPolynomial.symmetricSubalgebra (Fin m) R) ∧
      extMap (signedVandermonde R m) h = f := by
  let S := MvPolynomial.symmetricSubalgebra (Fin m) R
  let I₀ := initSub (m := m) k
  have hI₀ : I₀.card = k := card_initSub hk
  let P₀ : Finset (Fin m × Fin m) := (I₀ ×ˢ I₀).filter fun p ↦ p.1 < p.2
  have hdvd : (∏ e ∈ P₀, (MvPolynomial.X e.1 - MvPolynomial.X e.2)) ∣ f.coeff I₀ :=
    prod_X_sub_X_dvd_of_evalPairEq_zero P₀ (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun e he ↦ by
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp he).1
        exact hdiag I₀ e.1 hmem.1 e.2 hmem.2 (ne_of_lt (Finset.mem_filter.mp he).2))
  obtain ⟨g, hg⟩ := hdvd
  set Δ := ∏ e ∈ P₀, (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Fin m) R)
  have hΔ_ne : Δ ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro e he h0
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
    have hv := congrArg (MvPolynomial.eval (Pi.single e.1 (1 : R))) h0
    simp [Pi.single_eq_of_ne hne.symm] at hv
  have hP₀_prod : (∏ e ∈ strictPairs k,
      (MvPolynomial.X (⟨e.1.val, lt_of_lt_of_le e.1.isLt hk⟩ : Fin m) -
        MvPolynomial.X (⟨e.2.val, lt_of_lt_of_le e.2.isLt hk⟩ : Fin m) :
        MvPolynomial (Fin m) R)) = Δ := by
    refine Finset.prod_bij (s := strictPairs k) (t := P₀)
      (f := fun e : Fin k × Fin k ↦
        (MvPolynomial.X (⟨e.1.val, lt_of_lt_of_le e.1.isLt hk⟩ : Fin m) -
          MvPolynomial.X (⟨e.2.val, lt_of_lt_of_le e.2.isLt hk⟩ : Fin m) :
          MvPolynomial (Fin m) R))
      (g := fun e : Fin m × Fin m ↦
        (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Fin m) R))
      (fun e _ ↦ (⟨e.1.val, lt_of_lt_of_le e.1.isLt hk⟩,
        ⟨e.2.val, lt_of_lt_of_le e.2.isLt hk⟩)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      simp only [mem_strictPairs_iff, P₀, I₀, Finset.mem_filter, Finset.mem_product,
        mem_initSub_iff] at he ⊢
      exact ⟨⟨e.1.isLt, e.2.isLt⟩, he⟩
    · intro e₁ _ e₂ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun p : Fin m × Fin m ↦ p.1.val) heq))
        (Fin.ext (congrArg (fun p : Fin m × Fin m ↦ p.2.val) heq))
    · intro e he
      simp only [P₀, I₀, Finset.mem_filter, Finset.mem_product, mem_initSub_iff] at he
      refine ⟨(⟨e.1.val, he.1.1⟩, ⟨e.2.val, he.1.2⟩), mem_strictPairs_iff.mpr he.2,
        Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
  have hg_L : ∀ τ : Equiv.Perm (Fin k),
      MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr τ 1)) g = g := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one =>
      have h1 : (splitFinEquiv hk).permCongr
          (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin (m - k)))) = 1 := by
        ext x; simp [Equiv.permCongr_apply]
      rw [h1, Equiv.Perm.coe_one, MvPolynomial.rename_id, AlgHom.id_apply]
    | swap_mul τ a b hab ih =>
      have hswap_g : ∀ u v : Fin k, u ≠ v →
          MvPolynomial.rename
            ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr (Equiv.swap u v) 1)) g = g := by
        intro u v huv
        let i : Fin m := ⟨u.val, lt_of_lt_of_le u.isLt hk⟩
        let j : Fin m := ⟨v.val, lt_of_lt_of_le v.isLt hk⟩
        have hij : i ≠ j := fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        have hi : i ∈ I₀ := mem_initSub_iff.mpr u.isLt
        have hj : j ∈ I₀ := mem_initSub_iff.mpr v.isLt
        have hperm_eq : (splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr (Equiv.swap u v) 1) =
            Equiv.swap i j := by
          refine Equiv.ext fun x ↦ ?_
          by_cases hx : x.val < k
          · rw [Equiv.permCongr_apply, splitFinEquiv_symm_of_lt hk hx, Equiv.Perm.sumCongr_apply,
              Sum.map_inl, splitFinEquiv_inl]
            by_cases hxu : (⟨x.val, hx⟩ : Fin k) = u
            · have hxi : x = i := Fin.ext (congrArg (Fin.val : Fin k → ℕ) hxu)
              subst hxi
              rw [hxu, Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases hxv : (⟨x.val, hx⟩ : Fin k) = v
              · have hxj : x = j := Fin.ext (congrArg (Fin.val : Fin k → ℕ) hxv)
                subst hxj
                rw [hxv, Equiv.swap_apply_right, Equiv.swap_apply_right]
              · have hxi : x ≠ i := fun h ↦ hxu (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                have hxj : x ≠ j := fun h ↦ hxv (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hxi hxj]
          · have hxi : x ≠ i := fun h ↦ hx (h ▸ u.isLt)
            have hxj : x ≠ j := fun h ↦ hx (h ▸ v.isLt)
            rw [Equiv.permCongr_apply, splitFinEquiv_symm_of_ge hk hx, Equiv.Perm.sumCongr_apply,
              Sum.map_inr, Equiv.Perm.coe_one, id_eq, splitFinEquiv_inr,
              Equiv.swap_apply_of_ne_of_ne hxi hxj]
            exact Fin.ext (by dsimp; omega)
        rw [hperm_eq]
        have hmapI₀ : I₀.map (Equiv.swap i j)⁻¹.toEmbedding = I₀ := map_swap_inv_eq_self hi hj
        have hf_swap : MvPolynomial.rename (Equiv.swap i j) (f.coeff I₀) = -f.coeff I₀ := by
          have hc := congrArg (fun x : PolyExtAlg R m ↦ x.coeff I₀)
            (isPermInvariant_iff.mp hinv (Equiv.swap i j))
          rw [permAct_coeff, hmapI₀, permSetSign_swap_of_mem hij hi hj] at hc
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
            one_mul] at hc
          have := congrArg Neg.neg hc; simpa using this
        have hΔ_eq : Δ = MvPolynomial.rename (fun a : Fin k ↦ splitFinEquiv hk (Sum.inl a))
            (vandermondePoly R k) := by
          rw [vandermondePoly_def, map_prod]
          simp only [map_sub, MvPolynomial.rename_X, splitFinEquiv_inl]
          exact hP₀_prod.symm
        have hΔ_swap : MvPolynomial.rename (Equiv.swap i j) Δ = -Δ := by
          rw [hΔ_eq, MvPolynomial.rename_rename]
          have hfun : (Equiv.swap i j ∘ fun a : Fin k ↦ splitFinEquiv hk (Sum.inl a)) =
              (fun a : Fin k ↦ splitFinEquiv hk (Sum.inl a)) ∘ Equiv.swap u v := by
            funext a
            simp only [Function.comp_apply, splitFinEquiv_inl]
            by_cases hau : a = u
            · subst hau; simp [i, j]
            · by_cases hav : a = v
              · subst hav; simp [i, j]
              · have hai : (⟨a.val, lt_of_lt_of_le a.isLt hk⟩ : Fin m) ≠ i :=
                  fun h ↦ hau (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                have haj : (⟨a.val, lt_of_lt_of_le a.isLt hk⟩ : Fin m) ≠ j :=
                  fun h ↦ hav (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hai haj]
          rw [hfun, ← MvPolynomial.rename_rename, rename_vandermondePoly,
            Equiv.Perm.sign_swap huv]
          simp [map_neg]
        have hmul_eq : (-Δ) * MvPolynomial.rename (Equiv.swap i j) g = (-Δ) * g := by
          conv_lhs => rw [← hΔ_swap]
          rw [← map_mul, ← hg, hf_swap, hg, neg_mul]
        exact mul_left_cancel₀ (neg_ne_zero.mpr hΔ_ne) hmul_eq
      have hperm_mul : (splitFinEquiv hk).permCongr
            ((Equiv.swap a b * τ).sumCongr (1 : Equiv.Perm (Fin (m - k)))) =
          (splitFinEquiv hk).permCongr ((Equiv.swap a b).sumCongr 1) *
            (splitFinEquiv hk).permCongr (τ.sumCongr 1) := by
        refine Equiv.ext fun x ↦ ?_
        rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, Equiv.permCongr_apply,
          Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
          Equiv.Perm.sumCongr_apply, Equiv.Perm.sumCongr_apply]
        cases (splitFinEquiv hk).symm x <;> rfl
      rw [hperm_mul, Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, ih, hswap_g a b hab]
  have hg_R : ∀ ρ : Equiv.Perm (Fin (m - k)),
      MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr 1 ρ)) g = g := by
    intro ρ
    let σ := (splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr 1 ρ)
    have hfix : ∀ a ∈ I₀, σ a = a := fun a ha ↦ by
      have hlt : a.val < k := mem_initSub_iff.mp ha
      rw [Equiv.permCongr_apply, splitFinEquiv_symm_of_lt hk hlt, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, Equiv.Perm.coe_one, id_eq, splitFinEquiv_inl]
    have hfix_inv : ∀ a ∈ I₀, σ⁻¹ a = a := fun a ha ↦ by
      have h1 := congrArg (fun x ↦ (σ⁻¹ : Equiv.Perm (Fin m)) x) (hfix a ha).symm
      simpa using h1
    have hmapI₀ : I₀.map σ⁻¹.toEmbedding = I₀ := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hx ↦ ⟨x, hx, hfix_inv x hx⟩⟩
      rintro ⟨y, hy, rfl⟩
      rwa [hfix_inv y hy]
    have hf_fix : MvPolynomial.rename σ (f.coeff I₀) = f.coeff I₀ := by
      have hc := congrArg (fun x : PolyExtAlg R m ↦ x.coeff I₀) (isPermInvariant_iff.mp hinv σ)
      rw [permAct_coeff, hmapI₀, permSetSign_of_eq_on hfix] at hc
      simpa using hc
    have hΔ_fix : MvPolynomial.rename σ Δ = Δ := by
      simp only [Δ, map_prod, map_sub, MvPolynomial.rename_X]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      rw [hfix e.1 hmem.1, hfix e.2 hmem.2]
    have hmul_eq : Δ * MvPolynomial.rename σ g = Δ * g := by
      conv_lhs => rw [← hΔ_fix]
      rw [← map_mul, ← hg, hf_fix, hg]
    exact mul_left_cancel₀ hΔ_ne hmul_eq
  obtain ⟨gtilde, hgt_sym, hgt_eq⟩ := exists_symm_lift_of_block_symm hk hg_L hg_R
  have hF_eval : liftLeftHom hk (vandermondePoly S k * gtilde) = f.coeff I₀ := by
    rw [map_mul, hgt_eq, hg]
    congr 1
    rw [vandermondePoly_def, map_prod]
    simp only [map_sub, S, liftLeftHom_X]
    exact hP₀_prod
  have hexp := vandermonde_mul_symm_eq_sum_alternants hgt_sym
  dsimp only at hexp
  set F := vandermondePoly S k * gtilde
  set D := F.support.filter fun d : Fin k →₀ ℕ ↦ StrictMono (fun a : Fin k ↦ d a)
  choose hAlt hhAlt_sym hhAlt_deg hhAlt_coeff using fun d : Fin k →₀ ℕ ↦
    alternant_in_extMap_signedVandermonde (R := R) hk (fun b ↦ d b)
  let h : PolyExtAlg R m := ∑ d ∈ D, polyIncl ((F.coeff d : S) : MvPolynomial (Fin m) R) * hAlt d
  refine ⟨h, ?_, ?_⟩
  · intro I
    rw [sum_coeff]
    refine Subalgebra.sum_mem S fun d _ ↦ ?_
    rw [polyIncl_mul_coeff]
    exact Subalgebra.mul_mem S (F.coeff d).2 (hhAlt_sym d I)
  · refine eq_of_isPermInvariant_of_coeff_initSub_eq hk
      (permAct_extMap_signedVandermonde_of_symm h fun I ↦ by
        rw [sum_coeff]
        refine Subalgebra.sum_mem S fun d _ ↦ ?_
        rw [polyIncl_mul_coeff]; exact Subalgebra.mul_mem S (F.coeff d).2 (hhAlt_sym d I))
      hinv ?_ hdeg ?_
    · intro I hIk
      rw [eq_sum_single h, map_sum, sum_coeff]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl, ← yMonom_eq_single, polyIncl_mul_coeff]
      by_cases hJk : J.card = k
      · rw [extMap_yMonom_coeff_card_ne _ I J (by omega), mul_zero]
      · have hh0 : h.coeff J = 0 := by
          rw [sum_coeff]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          rw [polyIncl_mul_coeff]; simp [hhAlt_deg d J hJk]
        rw [hh0, zero_mul]
    · rw [map_sum, sum_coeff]
      conv_rhs => rw [← hF_eval, hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_mul, extMap_polyIncl, polyIncl_mul_coeff, hhAlt_coeff d, map_mul, liftLeftHom_C]
      congr 1
      rw [Matrix.det_apply, Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, map_zsmul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [liftLeftHom_X]

/-- **Characteristic-Free Solomon Invariant Theorem (All Ranks `m ≥ 0`)**:
over any integral domain `R`, an element `f : PolyExtAlg R m` lies in `Set.range (solomonHom R m)`
if and only if `f` is `S_m`-invariant and satisfies diagonal vanishing `DiagVanishing f`. -/
theorem mem_range_solomonHom_iff [IsDomain R] (f : PolyExtAlg R m) :
    f ∈ Set.range (solomonHom R m) ↔ IsPermInvariant f ∧ DiagVanishing f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨isPermInvariant_solomonHom g, diagVanishing_solomonHom g⟩
  · rintro ⟨hinv, hdiag⟩
    let S := MvPolynomial.symmetricSubalgebra (Fin m) R
    let piece (k : ℕ) : PolyExtAlg R m := ⟨fun I ↦ if I.card = k then f.coeff I else 0⟩
    have hf_sum : f = ∑ k ∈ Finset.range (m + 1), piece k := by
      ext1 I
      rw [sum_coeff, Finset.sum_eq_single I.card]
      · simp [piece]
      · intro k _ hk; simp [piece, hk.symm]
      · intro hnot
        have hle : I.card ≤ m := by simpa using Finset.card_le_univ I
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have hpiece_sol : ∀ k ∈ Finset.range (m + 1),
        ∃ g : PolyExtAlg R m, solomonHom R m g = piece k := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpinv : IsPermInvariant (piece k) := isPermInvariant_iff.mpr fun σ ↦ by
        ext1 I
        rw [permAct_coeff]
        have hcard : (I.map σ⁻¹.toEmbedding).card = I.card := Finset.card_map _
        have hc := congrArg (fun x : PolyExtAlg R m ↦ x.coeff I) (isPermInvariant_iff.mp hinv σ)
        rw [permAct_coeff] at hc
        by_cases hIk : I.card = k
        · simp only [piece, hcard, hIk, ↓reduceIte]; exact hc
        · simp only [piece, hcard, hIk, ↓reduceIte, map_zero, mul_zero]
      have hpdiag : DiagVanishing (piece k) := fun I i hi j hj hij ↦ by
        by_cases hIk : I.card = k
        · simp only [piece, hIk, ↓reduceIte]; exact hdiag I i hi j hj hij
        · simp [piece, hIk]
      obtain ⟨h, hh_sym, hh_eq⟩ := exists_extMap_signedVandermonde_of_homog hkm hpinv hpdiag
        (fun I hIk ↦ by simp [piece, hIk])
      let h' := extMap (esymmUnitriangular R m).adjugate h
      have hh'_sym : ∀ I, h'.coeff I ∈ S := fun I ↦
        extMap_mem_subalgebra _ (esymmUnitriangular_adjugate_mem_symmetric R m) h hh_sym I
      let g : PolyExtAlg R m :=
        ⟨fun I ↦ (MvPolynomial.esymmAlgEquiv (Fin m) R (Fintype.card_fin m)).symm
          ⟨h'.coeff I, hh'_sym I⟩⟩
      refine ⟨g, ?_⟩
      have hbase : polyBaseMap (esymmPolyHom R m) g = h' := by
        ext1 I
        rw [polyBaseMap_coeff]
        have hcomp : esymmPolyHom R m =
            S.val.comp (MvPolynomial.esymmAlgEquiv (Fin m) R (Fintype.card_fin m)).toAlgHom := by
          refine MvPolynomial.algHom_ext fun j ↦ ?_; simp [MvPolynomial.esymmAlgHom]
        rw [hcomp]; simp [g]
      rw [solomonHom, AlgHom.comp_apply, hbase, esymmJacobian_eq_mul, extMap_mul, AlgHom.comp_apply,
        ← AlgHom.comp_apply (extMap (esymmUnitriangular R m)), ← extMap_mul,
        Matrix.mul_adjugate, esymmUnitriangular_det_eq_one, one_smul, extMap_one, AlgHom.id_apply,
        hh_eq]
    choose g hg using fun k (hk : k ∈ Finset.range (m + 1)) ↦ hpiece_sol k hk
    refine ⟨∑ k ∈ Finset.range (m + 1), if h : k ∈ Finset.range (m + 1) then g k h else 0, ?_⟩
    rw [map_sum, hf_sum]
    refine Finset.sum_congr rfl fun k hk ↦ by simp [hk, hg k hk]

/-- Whenever `2 ≠ 0` in an integral domain `R`, every `S_m`-invariant element of `PolyExtAlg R m`
automatically satisfies diagonal vanishing. -/
theorem diagVanishing_of_isPermInvariant [IsDomain R] (h2 : (2 : R) ≠ 0) {f : PolyExtAlg R m}
    (hinv : IsPermInvariant f) : DiagVanishing f := by
  intro I i hi j hj hij
  have hmapI : I.map (Equiv.swap i j)⁻¹.toEmbedding = I := map_swap_inv_eq_self hi hj
  have hswap : MvPolynomial.rename (Equiv.swap i j) (f.coeff I) = -f.coeff I := by
    have hc := congrArg (fun x : PolyExtAlg R m ↦ x.coeff I)
      (isPermInvariant_iff.mp hinv (Equiv.swap i j))
    rw [permAct_coeff, hmapI, permSetSign_swap_of_mem hij hi hj] at hc
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hc
    have := congrArg Neg.neg hc; simpa using this
  have hcomp : (evalPairEq (R := R) i j).comp (MvPolynomial.rename (Equiv.swap i j)) =
      evalPairEq i j := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evalPairEq_X]
    by_cases hai : a = i
    · subst hai; simp [hij]
    · by_cases haj : a = j
      · subst haj; simp [hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj, haj]
  have heq : evalPairEq i j (f.coeff I) = -evalPairEq i j (f.coeff I) := by
    calc evalPairEq i j (f.coeff I)
        = (evalPairEq i j).comp (MvPolynomial.rename (Equiv.swap i j)) (f.coeff I) := by
            rw [hcomp]
      _ = evalPairEq i j (-f.coeff I) := by rw [AlgHom.comp_apply, hswap]
      _ = -evalPairEq i j (f.coeff I) := map_neg _ _
  have h2mul : (2 : MvPolynomial (Fin m) R) * evalPairEq i j (f.coeff I) = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr heq
  have h2ne : (2 : MvPolynomial (Fin m) R) ≠ 0 := by
    intro h0; exact h2 (by simpa using congrArg (fun p : MvPolynomial (Fin m) R ↦ p.coeff 0) h0)
  exact (mul_eq_zero.mp h2mul).resolve_left h2ne

variable (R) in
/-- **Classical Solomon Algebra Isomorphism (Odd Characteristics / `2 ≠ 0`)**:
`PolyExtAlg R m ≃ₐ[R] permInvariantSubalg R m`. -/
def solomonEquivPermInvariant [IsDomain R] (h2 : (2 : R) ≠ 0) (m : ℕ) :
    PolyExtAlg R m ≃ₐ[R] permInvariantSubalg R m :=
  AlgEquiv.ofBijective
    ((solomonHom R m).codRestrict (permInvariantSubalg R m)
      (fun x ↦ mem_permInvariantSubalg.mpr (isPermInvariant_solomonHom x)))
    ⟨fun _ _ h ↦ solomonHom_injective R m (congrArg Subtype.val h),
     fun ⟨f, hf⟩ ↦ by
       have hf' : IsPermInvariant f := mem_permInvariantSubalg.mp hf
       obtain ⟨g, hg⟩ := (mem_range_solomonHom_iff f).mpr
         ⟨hf', diagVanishing_of_isPermInvariant h2 hf'⟩
       exact ⟨g, Subtype.ext hg⟩⟩

@[simp]
theorem solomonEquivPermInvariant_apply [IsDomain R] (h2 : (2 : R) ≠ 0) (m : ℕ)
    (x : PolyExtAlg R m) :
    (solomonEquivPermInvariant R h2 m x).1 = solomonHom R m x := by
  rfl

end SolomonTheorem

/-! ### 4. Weyl-Group Invariants for `C_r^m ⋊ S_m` -/

section WeylInvariants

variable {R : Type*} {m : ℕ} [CommRing R]

variable (R m) in
/-- Power substitution homomorphism `x_a ↦ x_a^r`, `y_a ↦ x_a^{r-1} y_a` (`r ≥ 1`), whose image
is the `C_r^m`-invariant subalgebra of `PolyExtAlg R m`. -/
def weylPowerHom (r : ℕ) : PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  PolyExtAlg.lift
    (polyIncl.comp
      (MvPolynomial.aeval fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r))
    (fun a ↦ polyIncl ((MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) * yGen a)
    (fun p a ↦ by
      rw [AlgHom.comp_apply, ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc,
        ← mul_polyIncl (yGen a), ← mul_assoc])
    (fun a ↦ by
      rw [mul_assoc, ← mul_assoc (yGen a), mul_polyIncl (yGen a), mul_assoc, yGen_mul_self,
        mul_zero, mul_zero])
    (fun a b ↦ by
      calc (polyIncl ((MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) * yGen a) *
              (polyIncl ((MvPolynomial.X b : MvPolynomial (Fin m) R) ^ (r - 1)) * yGen b)
          = polyIncl (MvPolynomial.X a ^ (r - 1)) *
              ((yGen a * polyIncl (MvPolynomial.X b ^ (r - 1))) * yGen b) := by
              simp only [mul_assoc]
        _ = (polyIncl (MvPolynomial.X a ^ (r - 1)) * polyIncl (MvPolynomial.X b ^ (r - 1))) *
              (yGen a * yGen b) := by rw [mul_polyIncl (yGen a)]; simp only [mul_assoc]
        _ = -(polyIncl (MvPolynomial.X b ^ (r - 1) * MvPolynomial.X a ^ (r - 1)) *
              (yGen b * yGen a)) := by
              rw [← map_mul, mul_comm (MvPolynomial.X a ^ _), yGen_mul_comm a b, mul_neg]
        _ = -((polyIncl (MvPolynomial.X b ^ (r - 1)) * yGen b) *
              (polyIncl (MvPolynomial.X a ^ (r - 1)) * yGen a)) := by
              congr 1
              rw [map_mul, mul_assoc, ← mul_assoc (polyIncl (MvPolynomial.X a ^ _)),
                ← mul_polyIncl (yGen b)]
              simp only [mul_assoc])

@[simp]
theorem weylPowerHom_polyIncl (r : ℕ) (p : MvPolynomial (Fin m) R) :
    weylPowerHom R m r (polyIncl p) =
      polyIncl (MvPolynomial.aeval
        (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r) p) :=
  lift_polyIncl _ _ _ _ _ p

@[simp]
theorem weylPowerHom_yGen (r : ℕ) (a : Fin m) :
    weylPowerHom R m r (yGen a) =
      polyIncl ((MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) * yGen a :=
  lift_yGen _ _ _ _ _ a

private theorem prod_X_pow_eq_monomial {ι : Type*} (s : Finset ι) (f : ι → Fin m) (e : ι → ℕ) :
    (∏ a ∈ s, (MvPolynomial.X (f a) : MvPolynomial (Fin m) R) ^ e a) =
      MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (f a) (e a)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem prod_X_pow_r_mul_eq_monomial (r : ℕ) (e : Fin m →₀ ℕ) :
    (∏ a ∈ e.support, ((MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r) ^ e a) =
      MvPolynomial.monomial (r • e) 1 := by
  simp_rw [← pow_mul]
  rw [prod_X_pow_eq_monomial]
  refine congrArg (fun u ↦ MvPolynomial.monomial u (1 : R)) (Finsupp.ext fun a ↦ ?_)
  change (Finsupp.applyAddHom a) (∑ b ∈ e.support, Finsupp.single b (r * e b)) = (r • e) a
  rw [map_sum, Finsupp.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ e.support
  · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
      (fun hnot ↦ False.elim (hnot ha))]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      simp [hba]]
    rw [Finsupp.notMem_support_iff.mp ha, mul_zero]

theorem weylPowerHom_coeff (r : ℕ) (f : PolyExtAlg R m) (I : Finset (Fin m)) :
    (weylPowerHom R m r f).coeff I =
      MvPolynomial.aeval (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r)
          (f.coeff I) *
        ∏ a ∈ I, (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1) := by
  have hy : ∀ J : Finset (Fin m),
      weylPowerHom R m r (yMonom J) =
        polyIncl (∏ a ∈ J, (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) * yMonom J :=
    fun J ↦ by
    rw [yMonom_eq_list_prod, map_list_prod]
    have hprod : (∏ a ∈ J, (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) =
        ((J.sort (· ≤ ·)).map
          fun a ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
    rw [hprod]
    induction (J.sort (· ≤ ·)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, weylPowerHom_yGen]
      rw [mul_assoc, ← mul_assoc (yGen a), mul_polyIncl (yGen a), ← mul_assoc, ← mul_assoc,
        ← map_mul, mul_assoc]
  conv_lhs => rw [eq_sum_single f]
  rw [map_sum, sum_coeff, Finset.sum_eq_single I]
  · rw [single_eq_polyIncl_mul, map_mul, weylPowerHom_polyIncl, ← yMonom_eq_single, hy I,
      ← mul_assoc, ← map_mul, polyIncl_mul_coeff]
    simp
  · intro J _ hJI
    rw [single_eq_polyIncl_mul, map_mul, weylPowerHom_polyIncl, ← yMonom_eq_single, hy J,
      ← mul_assoc, ← map_mul, polyIncl_mul_coeff]
    simp [hJI.symm]
  · intro hI; exact False.elim (hI (Finset.mem_univ I))

theorem weylPowerHom_injective [IsDomain R] {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (weylPowerHom R m r) := by
  intro f g hfg
  ext1 I
  have hI := congrArg (fun u : PolyExtAlg R m ↦ u.coeff I) hfg
  rw [weylPowerHom_coeff, weylPowerHom_coeff] at hI
  have hprod_ne : (∏ a ∈ I, (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (MvPolynomial.X_ne_zero a)
  have haev := mul_right_cancel₀ hprod_ne hI
  ext d
  have hcoeff : ∀ p : MvPolynomial (Fin m) R,
      (MvPolynomial.aeval (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r) p).coeff
        (r • d) = p.coeff d := fun p ↦ by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hmon : ∀ e : Fin m →₀ ℕ,
        (MvPolynomial.aeval (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r)
            (MvPolynomial.monomial e (p.coeff e))).coeff (r • d) =
          if e = d then p.coeff e else 0 := fun e ↦ by
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Finsupp.prod,
        prod_X_pow_r_mul_eq_monomial, MvPolynomial.smul_eq_C_mul, mul_one,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have heq : r • e = r • d ↔ e = d :=
        ⟨fun h ↦ Finsupp.ext fun a ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
          (congrArg (fun u : Fin m →₀ ℕ ↦ u a) h), fun h ↦ h ▸ rfl⟩
      by_cases h : e = d <;> simp [heq, h]
    simp_rw [hmon]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d (fun _ _ h ↦ by simp [h]) (fun h ↦ False.elim (h hd))]; simp
    · rw [Finset.sum_eq_zero fun e he ↦ by
        have h : e ≠ d := fun h' ↦ hd (h' ▸ he); simp [h]]
      exact (Finsupp.notMem_support_iff.mp hd).symm
  rw [← hcoeff (f.coeff I), ← hcoeff (g.coeff I), haev]

theorem permAct_weylPowerHom (σ : Equiv.Perm (Fin m)) (r : ℕ) (f : PolyExtAlg R m) :
    permAct σ (weylPowerHom R m r f) = weylPowerHom R m r (permAct σ f) := by
  have hcomp : (permAct (R := R) σ).comp (weylPowerHom R m r) =
      (weylPowerHom R m r).comp (permAct σ) := by
    refine AlgHom.ext fun g ↦ ?_
    rw [eq_sum_single g, AlgHom.comp_apply, AlgHom.comp_apply, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [single_eq_polyIncl_mul, map_mul, map_mul, map_mul, map_mul]
    congr 1
    · simp only [weylPowerHom_polyIncl, permAct_polyIncl]
      congr 1
      induction (g.coeff I) using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p a hp => simp [map_mul, hp]
    · rw [← yMonom_eq_single, yMonom_eq_list_prod, map_list_prod, map_list_prod, map_list_prod,
        map_list_prod, List.map_map, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun a _ ↦ by
        simp [Function.comp_apply, weylPowerHom_yGen, map_mul, permAct_polyIncl, permAct_yGen]
  exact congrArg (fun φ : PolyExtAlg R m →ₐ[R] PolyExtAlg R m ↦ φ f) hcomp

/-- Subalgebra of `(C_r^m ⋊ S_m)`-invariant elements of `PolyExtAlg R m` for a unit `ζ : Rˣ`. -/
def weylInvariantSubalg (ζ : Rˣ) : Subalgebra R (PolyExtAlg R m) where
  carrier := {f | IsPermInvariant f ∧ ∀ c : Fin m → ℕ, scaleAct (fun a ↦ (ζ : R) ^ c a) f = f}
  mul_mem' := fun ⟨hp1, hs1⟩ ⟨hp2, hs2⟩ ↦
    ⟨isPermInvariant_iff.mpr fun σ ↦ by
        rw [map_mul, isPermInvariant_iff.mp hp1 σ, isPermInvariant_iff.mp hp2 σ],
      fun c ↦ by rw [map_mul, hs1 c, hs2 c]⟩
  one_mem' := ⟨isPermInvariant_iff.mpr fun _ ↦ map_one _, fun _ ↦ map_one _⟩
  add_mem' := fun ⟨hp1, hs1⟩ ⟨hp2, hs2⟩ ↦
    ⟨isPermInvariant_iff.mpr fun σ ↦ by
        rw [map_add, isPermInvariant_iff.mp hp1 σ, isPermInvariant_iff.mp hp2 σ],
      fun c ↦ by rw [map_add, hs1 c, hs2 c]⟩
  zero_mem' := ⟨isPermInvariant_iff.mpr fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  algebraMap_mem' r := ⟨isPermInvariant_iff.mpr fun _ ↦ AlgHom.commutes _ r,
    fun _ ↦ AlgHom.commutes _ r⟩

@[simp]
theorem mem_weylInvariantSubalg {ζ : Rˣ} {f : PolyExtAlg R m} :
    f ∈ weylInvariantSubalg (m := m) ζ ↔
      IsPermInvariant f ∧ ∀ c : Fin m → ℕ, scaleAct (fun a ↦ (ζ : R) ^ c a) f = f :=
  Iff.rfl

variable (R m) in
/-- Combined Weyl-invariant embedding `weylHom R m r = weylPowerHom R m r ∘ solomonHom R m`
sending `x_j ↦ σ_{j+1}(x_0^r, …, x_{m-1}^r)` and `y_j ↦ ∑_a (∂_a σ_{j+1})(x^r) x_a^{r-1} y_a`. -/
def weylHom (r : ℕ) : PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  (weylPowerHom R m r).comp (solomonHom R m)

@[simp]
theorem weylHom_apply (r : ℕ) (f : PolyExtAlg R m) :
    weylHom R m r f = weylPowerHom R m r (solomonHom R m f) := by
  rfl

@[simp]
theorem solomonHom_apply (f : PolyExtAlg R m) :
    solomonHom R m f = extMap (esymmJacobian R m) (polyBaseMap (esymmPolyHom R m) f) := by
  rfl

/-- **Weyl-Group Invariant Algebra Isomorphism for `C_r^m ⋊ S_m`**:
for an integral domain `R` with `2 ≠ 0` and a unit `ζ : Rˣ` of exact multiplicative order `r ≥ 1`,
`weylHom R m r` restricts to a canonical `R`-algebra isomorphism
`PolyExtAlg R m ≃ₐ[R] weylInvariantSubalg ζ`. -/
def weylInvariantsEquiv [IsDomain R] (h2 : (2 : R) ≠ 0) (ζ : Rˣ) {r : ℕ} (hr : 1 ≤ r)
    (hord : orderOf ζ = r) :
    PolyExtAlg R m ≃ₐ[R] weylInvariantSubalg (m := m) ζ := by
  have hmem : ∀ f : PolyExtAlg R m, weylHom R m r f ∈ weylInvariantSubalg (m := m) ζ := fun f ↦ by
    refine ⟨?_, ?_⟩
    · rw [isPermInvariant_iff]
      intro σ
      rw [weylHom, AlgHom.comp_apply, permAct_weylPowerHom,
        isPermInvariant_iff.mp (isPermInvariant_solomonHom f) σ]
    · intro c
      have hζr : (ζ : R) ^ r = 1 := by
        rw [← hord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
      have hcomp : (scaleAct (fun a ↦ (ζ : R) ^ c a)).comp (weylPowerHom R m r) =
          weylPowerHom R m r := by
        refine AlgHom.ext fun g ↦ ?_
        rw [eq_sum_single g, AlgHom.comp_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [single_eq_polyIncl_mul, map_mul, map_mul]
        congr 1
        · simp only [weylPowerHom_polyIncl, scaleAct_polyIncl]
          congr 1
          induction (g.coeff I) using MvPolynomial.induction_on with
          | C a => simp
          | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          | mul_X p a hp =>
            rw [map_mul, map_mul, hp]
            congr 1
            simp only [map_pow, MvPolynomial.aeval_X]
            have hC : ((MvPolynomial.C (ζ : R) : MvPolynomial (Fin m) R) ^ c a) ^ r = 1 := by
              rw [← pow_mul, mul_comm (c a) r, pow_mul, ← map_pow, hζr, map_one, one_pow]
            rw [mul_pow, hC, one_mul]
        · rw [← yMonom_eq_single, yMonom_eq_list_prod, map_list_prod, map_list_prod,
            List.map_map, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun a _ ↦ ?_
          simp only [Function.comp_apply, weylPowerHom_yGen, map_mul, scaleAct_polyIncl,
            scaleAct_yGen]
          rw [map_pow, MvPolynomial.aeval_X, mul_pow, ← MvPolynomial.C_pow]
          ext1 K
          simp only [mul_smul_comm, smul_coeff, polyIncl_mul_coeff, yGen_coeff]
          split_ifs
          · have hexp : c a + c a * (r - 1) = r * c a := by
              cases r with
              | zero => omega
              | succ r' => simp only [Nat.add_sub_cancel]; ring
            rw [mul_one, mul_one, ← MvPolynomial.C_mul', ← mul_assoc, ← map_mul, ← pow_mul,
              ← pow_add, hexp, pow_mul, hζr, one_pow, map_one, one_mul]
          · simp
      rw [weylHom, AlgHom.comp_apply]
      exact congrArg (fun φ : PolyExtAlg R m →ₐ[R] PolyExtAlg R m ↦ φ (solomonHom R m f)) hcomp
  refine AlgEquiv.ofBijective ((weylHom R m r).codRestrict (weylInvariantSubalg ζ) hmem) ⟨?_, ?_⟩
  · intro f g hfg
    exact solomonHom_injective R m (weylPowerHom_injective hr (congrArg Subtype.val hfg))
  · rintro ⟨f, hpinv, hsinv⟩
    -- Every monomial `x^d` in `f.coeff I` satisfies `r ∣ d a` (`a ∉ I`) and `r ∣ d a + 1` (`a ∈ I`)
    have hdvd : ∀ (I : Finset (Fin m)) (d : Fin m →₀ ℕ) (a : Fin m),
        (f.coeff I).coeff d ≠ 0 → r ∣ (d a + if a ∈ I then 1 else 0) := by
      intro I d a hne
      let c : Fin m → ℕ := Pi.single a 1
      have hsc := congrArg (fun u : PolyExtAlg R m ↦ (u.coeff I).coeff d) (hsinv c)
      rw [scaleAct_coeff] at hsc
      have hprod : ∏ b ∈ I, (ζ : R) ^ c b = (ζ : R) ^ (if a ∈ I then 1 else 0) := by
        by_cases ha : a ∈ I
        · rw [Finset.prod_eq_single a (fun b _ hba ↦ by simp [c, Pi.single_eq_of_ne hba])
            (fun h ↦ False.elim (h ha))]
          simp [c, ha]
        · rw [Finset.prod_eq_one fun b hb ↦ by
            have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
            simp [c, Pi.single_eq_of_ne hba]]
          simp [ha]
      have haev_c : (MvPolynomial.aeval (fun b : Fin m ↦ MvPolynomial.C ((ζ : R) ^ c b) *
            MvPolynomial.X b) (f.coeff I)).coeff d =
          ((ζ : R) ^ d a) * (f.coeff I).coeff d := by
        conv_lhs => rw [(f.coeff I).as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        have hterm : ∀ e : Fin m →₀ ℕ,
            (MvPolynomial.aeval (fun b : Fin m ↦ MvPolynomial.C ((ζ : R) ^ c b) * MvPolynomial.X b)
                (MvPolynomial.monomial e ((f.coeff I).coeff e))).coeff d =
              if e = d then ((ζ : R) ^ d a) * (f.coeff I).coeff e else 0 := fun e ↦ by
          rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Finsupp.prod]
          simp_rw [mul_pow, ← map_pow]
          rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, MvPolynomial.smul_eq_C_mul,
            mul_one, ← mul_assoc, ← map_mul]
          have hX : (∏ b ∈ e.support, (MvPolynomial.X b : MvPolynomial (Fin m) R) ^ e b) =
              MvPolynomial.monomial e 1 := by
            rw [prod_X_pow_eq_monomial]
            exact congrArg (fun u ↦ MvPolynomial.monomial u (1 : R)) (Finsupp.sum_single e)
          rw [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          by_cases hed : e = d
          · subst hed
            simp only [↓reduceIte]
            have hp : ∏ b ∈ e.support, ((ζ : R) ^ c b) ^ e b = (ζ : R) ^ e a := by
              by_cases ha : a ∈ e.support
              · rw [Finset.prod_eq_single a (fun b _ hba ↦ by simp [c, Pi.single_eq_of_ne hba])
                  (fun h ↦ False.elim (h ha))]
                simp [c]
              · rw [Finset.prod_eq_one fun b hb ↦ by
                  have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
                  simp [c, Pi.single_eq_of_ne hba]]
                rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
            rw [hp, mul_comm]
          · simp [hed]
        simp_rw [hterm]
        by_cases hd : d ∈ (f.coeff I).support
        · rw [Finset.sum_eq_single d (fun _ _ h ↦ by simp [h]) (fun h ↦ False.elim (h hd))]; simp
        · rw [Finset.sum_eq_zero fun e he ↦ by
            have h : e ≠ d := fun h' ↦ hd (h' ▸ he); simp [h]]
          rw [Finsupp.notMem_support_iff.mp hd, mul_zero]
      rw [hprod, MvPolynomial.coeff_smul, haev_c, smul_eq_mul, ← mul_assoc, ← pow_add,
        add_comm (if a ∈ I then 1 else 0)] at hsc
      have hpow1 : (ζ : R) ^ (d a + if a ∈ I then 1 else 0) = 1 :=
        mul_right_cancel₀ hne (hsc.trans (one_mul _).symm)
      have hpowU : ζ ^ (d a + if a ∈ I then 1 else 0) = 1 := by
        apply Units.ext; simpa using hpow1
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpowU
    -- Define the unique preimage `f₀` under `weylPowerHom R m r`
    let f₀ : PolyExtAlg R m :=
      ⟨fun I ↦ ∑ d ∈ (f.coeff I).support,
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun a ↦ (d a - if a ∈ I then r - 1 else 0) / r)
          ((f.coeff I).coeff d)⟩
    have hf₀_eq : weylPowerHom R m r f₀ = f := by
      ext1 I
      rw [weylPowerHom_coeff]
      change MvPolynomial.aeval (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ r)
          (∑ d ∈ (f.coeff I).support, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun a ↦ (d a - if a ∈ I then r - 1 else 0) / r)
            ((f.coeff I).coeff d)) *
          (∏ a ∈ I, (MvPolynomial.X a : MvPolynomial (Fin m) R) ^ (r - 1)) = f.coeff I
      rw [map_sum, Finset.sum_mul]
      conv_rhs => rw [(f.coeff I).as_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hne : (f.coeff I).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Finsupp.prod,
        prod_X_pow_r_mul_eq_monomial, prod_X_pow_eq_monomial, MvPolynomial.smul_eq_C_mul, mul_one,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun u ↦ MvPolynomial.monomial u ((f.coeff I).coeff d))
        (Finsupp.ext fun a ↦ ?_)
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have hsum_a : (∑ b ∈ I, Finsupp.single b (r - 1)) a =
          ∑ b ∈ I, (Finsupp.single b (r - 1)) a := by
        change (Finsupp.applyAddHom a) (∑ b ∈ I, Finsupp.single b (r - 1)) = _
        rw [map_sum]; rfl
      rw [hsum_a]
      have hda := hdvd I d a hne
      by_cases ha : a ∈ I
      · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
          (fun h ↦ False.elim (h ha))]
        rw [Finsupp.single_eq_same]
        change r * ((d a - if a ∈ I then r - 1 else 0) / r) + (r - 1) = d a
        simp only [ha, ↓reduceIte] at hda ⊢
        rcases hda with ⟨q, hq⟩
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp at hq
        · have hq1 : q = (q - 1) + 1 := by omega
          rw [hq1, mul_add, mul_one] at hq
          have hsub : d a - (r - 1) = r * (q - 1) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ (by omega : 0 < r)]
          omega
      · rw [Finset.sum_eq_zero fun b hb ↦ by
          have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
          simp [hba]]
        change r * ((d a - if a ∈ I then r - 1 else 0) / r) + 0 = d a
        simp only [ha, ↓reduceIte, Nat.sub_zero, add_zero] at hda ⊢
        exact Nat.mul_div_cancel' hda
    have hf₀_inv : IsPermInvariant f₀ := isPermInvariant_iff.mpr fun σ ↦
      weylPowerHom_injective hr (by
        rw [← permAct_weylPowerHom, hf₀_eq, isPermInvariant_iff.mp hpinv σ])
    obtain ⟨g, hg⟩ := (mem_range_solomonHom_iff f₀).mpr
      ⟨hf₀_inv, diagVanishing_of_isPermInvariant h2 hf₀_inv⟩
    exact ⟨g, Subtype.ext (by
      change weylHom R m r g = f
      rw [weylHom, AlgHom.comp_apply, hg, hf₀_eq])⟩

@[simp]
theorem weylInvariantsEquiv_apply [IsDomain R] (h2 : (2 : R) ≠ 0) (ζ : Rˣ) {r : ℕ} (hr : 1 ≤ r)
    (hord : orderOf ζ = r) (f : PolyExtAlg R m) :
    (weylInvariantsEquiv (R := R) (m := m) h2 ζ hr hord f).1 = weylHom R m r f := by
  rfl

end WeylInvariants

/-! ### 5. Brauer-Orbit Chern Polynomial Compatibility -/

section BrauerChern

/-- Frobenius-orbit root family `(i, s) ↦ q^s * x i` on `Fin m × Fin r`, modeling the Brauer-lift
Chern roots of an `m`-dimensional `𝔽_{q^r}`-torus embedded into `GL_{mr}(𝔽_q)`. -/
def brauerOrbitRoots {R : Type*} [CommRing R] {m : ℕ} (q : R) (r : ℕ) (x : Fin m → R) :
    Fin m × Fin r → R :=
  fun p ↦ q ^ p.2.val * x p.1

@[simp]
theorem brauerOrbitRoots_apply {R : Type*} [CommRing R] {m : ℕ} (q : R) (r : ℕ) (x : Fin m → R)
    (p : Fin m × Fin r) :
    brauerOrbitRoots q r x p = q ^ p.2.val * x p.1 := by rfl

/-- Orbit product identity over a field `F`: for a unit `u : Fˣ` of exact multiplicative order
`r ≥ 1` and any `c : F`,
`∏_{s < r} (1 + u^s c T) = 1 + (-1)^(r - 1) c^r T^r`. -/
theorem prod_one_add_unit_pow_mul_X {F : Type*} [Field F] (u : Fˣ) {r : ℕ} (hr : 1 ≤ r)
    (hord : orderOf u = r) (c : F) :
    (∏ s : Fin r, (1 + Polynomial.C ((u : F) ^ s.val * c) * Polynomial.X)) =
      1 + Polynomial.C ((-1 : F) ^ (r - 1) * c ^ r) * Polynomial.X ^ r := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [zero_pow (by omega : r ≠ 0)]
  · let P : Polynomial F := ∏ s : Fin r, (1 + Polynomial.C ((u : F) ^ s.val * c) * Polynomial.X)
    let Q : Polynomial F := 1 + Polynomial.C ((-1 : F) ^ (r - 1) * c ^ r) * Polynomial.X ^ r
    suffices hsub : P - Q = 0 from sub_eq_zero.mp hsub
    by_contra hne
    have hdegP : P.natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have h1 : ∀ s : Fin r,
          (1 + Polynomial.C ((u : F) ^ s.val * c) * Polynomial.X).natDegree ≤ 1 := fun s ↦ by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        simpa using Polynomial.natDegree_C_mul_X_pow_le ((u : F) ^ s.val * c) 1
      exact le_trans (Finset.sum_le_sum fun s _ ↦ h1 s) (by simp)
    have hdegQ : Q.natDegree ≤ r :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by simp) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    have hdeg : (P - Q).natDegree ≤ r :=
      le_trans (Polynomial.natDegree_sub_le P Q) (max_le hdegP hdegQ)
    let rt : Fin r → F := fun s ↦ -(((u : F) ^ s.val * c)⁻¹)
    have hrt_inj : Function.Injective rt := fun s₁ s₂ heq ↦ by
      have h1 : (u : F) ^ s₁.val = (u : F) ^ s₂.val :=
        mul_right_cancel₀ hc (inv_injective (neg_injective heq))
      have h2 : u ^ s₁.val = u ^ s₂.val := Units.ext (by simpa using h1)
      have hdiff : ∀ a b : Fin r, a.val ≤ b.val → u ^ a.val = u ^ b.val → a = b :=
        fun a b hle h ↦ by
        have hpow1 : u ^ (b.val - a.val) = 1 := by
          apply mul_left_cancel (a := u ^ a.val)
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, h]
        have hdvd : r ∣ (b.val - a.val) := by
          generalize b.val - a.val = k at hpow1 ⊢
          rw [← hord]
          exact orderOf_dvd_of_pow_eq_one hpow1
        have hlt : b.val - a.val < r := by omega
        have hz : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      rcases le_total s₁.val s₂.val with hle | hle
      · exact hdiff s₁ s₂ hle h2
      · exact (hdiff s₂ s₁ hle h2.symm).symm
    have hrt_ne0 : ∀ s : Fin r, rt s ≠ 0 := fun s ↦
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (pow_ne_zero _ u.ne_zero) hc))
    let rootsSet : Finset F := insert 0 (Finset.univ.image rt)
    have hcard : rootsSet.card = r + 1 := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun s ↦ hrt_ne0 s), Finset.card_image_of_injective _ hrt_inj, Finset.card_fin]
    have hsub_roots : rootsSet.val ⊆ (P - Q).roots := by
      intro x hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      have hx' : x ∈ rootsSet := hx
      rcases Finset.mem_insert.mp hx' with rfl | hx''
      · simp [P, Q, Polynomial.eval_prod, zero_pow (by omega : r ≠ 0)]
      · rcases Finset.mem_image.mp hx'' with ⟨s, -, rfl⟩
        have hP0 : Polynomial.eval (rt s) P = 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          dsimp only [rt]
          rw [mul_neg, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ u.ne_zero) hc), add_neg_cancel]
        have hQ0 : Polynomial.eval (rt s) Q = 0 := by
          dsimp only [Q, rt]
          rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, neg_pow (((u : F) ^ s.val * c)⁻¹) r, inv_pow,
            mul_pow]
          have hur : (u : F) ^ r = 1 := by
            rw [← hord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
          have hus : ((u : F) ^ s.val) ^ r = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hur, one_pow]
          rw [hus, one_mul]
          have hsign : (-1 : F) ^ (r - 1) * (-1 : F) ^ r = -1 := by
            rw [← pow_add, show r - 1 + r = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul]
            simp
          calc 1 + (-1 : F) ^ (r - 1) * c ^ r * ((-1 : F) ^ r * (c ^ r)⁻¹)
              = 1 + ((-1 : F) ^ (r - 1) * (-1 : F) ^ r) * (c ^ r * (c ^ r)⁻¹) := by ring
            _ = 1 + (-1) * 1 := by rw [hsign, mul_inv_cancel₀ (pow_ne_zero r hc)]
            _ = 0 := by ring
        rw [hP0, hQ0]
    have hle : rootsSet.card ≤ (P - Q).natDegree := by
      have hnd : rootsSet.val.Nodup := rootsSet.nodup
      have hle_m : rootsSet.val ≤ (P - Q).roots :=
        (Multiset.le_iff_subset hnd).mpr hsub_roots
      exact le_trans (Multiset.card_le_card hle_m) (Polynomial.card_roots' (P - Q))
    omega

/-- **Brauer-Orbit Total Chern Polynomial Formula**:
`totalChernPoly (brauerOrbitRoots u r x)` equals the `r`-fold expansion
`expand F r (totalChernPoly (fun i ↦ (-1)^(r-1) * x i ^ r))`. -/
theorem totalChernPoly_brauerOrbitRoots {F : Type*} [Field F] {m : ℕ} (u : Fˣ) {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf u = r) (x : Fin m → F) :
    AlgebraicTopology.totalChernPoly (brauerOrbitRoots (u : F) r x) =
      Polynomial.expand F r
        (AlgebraicTopology.totalChernPoly fun i : Fin m ↦ (-1 : F) ^ (r - 1) * x i ^ r) := by
  rw [AlgebraicTopology.totalChernPoly_def, AlgebraicTopology.totalChernPoly_def,
    Fintype.prod_prod_type, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_add, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X]
  exact prod_one_add_unit_pow_mul_X u hr hord (x i)

/-- **Brauer-Orbit Chern Class Formula**:
`chernClass (brauerOrbitRoots u r x) k` vanishes unless `r ∣ k`, and for `k = j * r` equals
`((-1)^(r - 1))^j * σ_j(x_0^r, …, x_{m-1}^r)`. -/
theorem chernClass_brauerOrbitRoots {F : Type*} [Field F] {m : ℕ} (u : Fˣ) {r : ℕ}
    (hr : 1 ≤ r) (hord : orderOf u = r) (x : Fin m → F) (k : ℕ) :
    AlgebraicTopology.chernClass (brauerOrbitRoots (u : F) r x) k =
      if r ∣ k then
        ((-1 : F) ^ (r - 1)) ^ (k / r) *
          MvPolynomial.eval (fun i : Fin m ↦ x i ^ r) (MvPolynomial.esymm (Fin m) F (k / r))
      else 0 := by
  rw [AlgebraicTopology.chernClass_def, totalChernPoly_brauerOrbitRoots u hr hord x]
  by_cases hdvd : r ∣ k
  · rcases hdvd with ⟨j, rfl⟩
    have hdiv : r * j / r = j := Nat.mul_div_cancel_left j (by omega)
    simp only [dvd_mul_right, ↓reduceIte, hdiv]
    rw [Polynomial.coeff_expand_mul' (by omega : 0 < r)]
    rw [← AlgebraicTopology.chernClass_def, AlgebraicTopology.chernClass_eq_sum_powersetCard,
      MvPolynomial.esymm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [map_prod, Finset.prod_mul_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.mp hs).2]
    simp
  · simp only [hdvd, ↓reduceIte]
    rw [Polynomial.coeff_expand (by omega : 0 < r)]
    simp [hdvd]

end BrauerChern

end PaperLib.Algebra.KTheory.QuillenFiniteField
