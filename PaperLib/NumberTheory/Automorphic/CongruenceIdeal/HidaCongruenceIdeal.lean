/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# DVR Generalized Matrix Algebra Congruences and Hida Augmentation Ideals

This module develops reusable commutative-algebraic foundations for generalized matrix algebra (GMA)
reducibility ideals over discrete valuation rings and Hida augmentation congruence ideals under
standard Lean axioms:

1. **DVR Gauss Lemma, Smith Normal Form, and Block-Determinant GMA Congruence Bound**:
   Over any discrete valuation ring `O`, we prove Gauss's primitive multivariate content
   factorization (`exists_C_mul_primitive`, `length_quot_le_of_coeff_prod`),
   the Smith normal form cokernel-length formula (`length_coker_eq_addVal_det`), the
   divisible kernel-length inequality (`addVal_det_le_ker_length`), and the multi-block
   generalized matrix algebra determinant-congruence bound
   (`dvr_gma_congruence_length_le`).
2. **Hida Congruence Ideal, Split-Product Base Case, and Dual-Number Counterexample**:
   We define Hida's augmentation congruence ideal `hidaCongruenceIdeal` for any
   `R`-algebra augmentation `lam : T →ₐ[R] R` and establish both the split direct-product base case
   (`hidaCongruenceIdeal_fst_prod_eq_top`, quotient length `0`) and the non-reduced
   `DualNumber` sharpness counterexample (`hidaCongruenceIdeal_dualNumber_eq_bot`,
   quotient length `⊤` over any discrete valuation ring).

## Main declarations

* `length_coker_eq_addVal_det`, `exists_C_mul_primitive`,
  `length_quot_le_of_coeff_prod`, `addVal_det_le_ker_length`,
  `dvrStdLattice`, `DvrDivMod`, `matDvrDivMod`,
  `exists_dvr_block_relations`, `dvr_gma_congruence_length_le`.
* `hidaCongruenceIdeal`, `mem_hidaCongruenceIdeal_iff`,
  `hidaCongruenceIdeal_fst_prod_eq_top`,
  `length_quot_hidaCongruenceIdeal_fst_prod_eq_zero`,
  `hidaCongruenceIdeal_dualNumber_eq_bot`,
  `length_quot_hidaCongruenceIdeal_dualNumber_eq_top`.

## References

* H. Hida, *Congruence of cusp forms and special values of their zeta functions*,
  Invent. Math. **63** (1981), no. 2, 225–261.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141**
  (1995), no. 3, 443–551.
* H. W. Lenstra Jr., *Complete intersections and Gorenstein rings*, in *Elliptic Curves,
  Modular Forms, & Fermat's Last Theorem*, International Press (1995), 99–109.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
-/

public section

open scoped BigOperators
open IsDiscreteValuationRing

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

/-! ### 1. DVR Gauss Lemma, Smith Normal Form, and Block-Determinant GMA Congruence Bound -/

section DVRBlockDetGMA

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- `IsDiscreteValuationRing.addVal O` converts finite products into finite sums. -/
theorem addVal_finset_prod {ι : Type*} (s : Finset ι) (a : ι → O) :
    addVal O (∏ i ∈ s, a i) = ∑ i ∈ s, addVal O (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, addVal_mul, ih]

/-- If `ker f ≤ P`, then `Module.length R (X ⧸ P) ≤ Module.length R S` via `X / ker f ↪ S`. -/
theorem length_quot_le_of_ker_le {R X S : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup S] [Module R S] (f : X →ₗ[R] S) (P : Submodule R X)
    (h : LinearMap.ker f ≤ P) :
    Module.length R (X ⧸ P) ≤ Module.length R S := by
  refine (Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)).trans
    ?_
  refine Module.length_le_of_injective ((LinearMap.ker f).liftQ f le_rfl) ?_
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl

/-- **Smith Normal Form Cokernel-Length Formula**:
For any square matrix `P : Matrix ι ι O` over a discrete valuation ring `O`, the `O`-module length
of the cokernel `(ι → O) ⧸ range P.mulVecLin` equals `addVal O P.det`. -/
theorem length_coker_eq_addVal_det {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι O) :
    Module.length O ((ι → O) ⧸ LinearMap.range P.mulVecLin) = addVal O P.det := by
  by_cases h0 : P.det = 0
  · rw [h0, addVal_zero]
    obtain ⟨w, hw, hwP⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    let g : O →ₗ[O] (ι → O) ⧸ LinearMap.range P.mulVecLin :=
      (LinearMap.range P.mulVecLin).mkQ ∘ₗ LinearMap.single O (fun _ : ι ↦ O) k
    have hg : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hr
      have h1 : dotProduct w (P.mulVec x) = 0 := by
        rw [Matrix.dotProduct_mulVec, hwP, zero_dotProduct]
      rw [Matrix.mulVecLin_apply] at hx
      rw [hx] at h1
      simp only [LinearMap.single_apply, dotProduct_single] at h1
      exact (mul_eq_zero.mp h1).resolve_left hk
    exact top_le_iff.mp (dvr_length_self_eq_top O ▸ Module.length_le_of_injective g hg)
  · have hinj : Function.Injective P.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      exact h0 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hx⟩)
    let b := Pi.basisFun O ι
    have hr : Module.finrank O (LinearMap.range P.mulVecLin) = Module.finrank O (ι → O) :=
      LinearMap.finrank_range_of_inj hinj
    set c := Submodule.smithNormalFormCoeffs b hr
    set bt := Submodule.smithNormalFormTopBasis b hr
    set bb := Submodule.smithNormalFormBotBasis b hr
    have hdef : ∀ i, (bb i : ι → O) = c i • bt i := Submodule.smithNormalFormBotBasis_def b hr
    have h1 : Module.length O ((ι → O) ⧸ LinearMap.range P.mulVecLin) = ∑ i, addVal O (c i) := by
      rw [(Submodule.quotientEquivPiSpan _ b hr).length_eq, Module.length_pi_of_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ Ring.ord_eq_addVal (c i)
    have h2 := LinearMap.associated_det_comp_equiv (LinearMap.range P.mulVecLin).subtype
      (LinearEquiv.ofInjective P.mulVecLin hinj) (bt.equiv bb (Equiv.refl ι))
    have h3 : (LinearMap.range P.mulVecLin).subtype ∘ₗ
        (LinearEquiv.ofInjective P.mulVecLin hinj : (ι → O) →ₗ[O] _) = P.mulVecLin := by
      ext x
      rfl
    have h4 : LinearMap.det ((LinearMap.range P.mulVecLin).subtype ∘ₗ
        (bt.equiv bb (Equiv.refl ι) : (ι → O) →ₗ[O] LinearMap.range P.mulVecLin)) =
          ∏ i, c i := by
      rw [← LinearMap.det_toMatrix bt, ← Matrix.det_diagonal]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
        Equiv.refl_apply, Submodule.subtype_apply, hdef, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    rw [h3, h4] at h2
    have hdet : LinearMap.det P.mulVecLin = P.det := by
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    rw [hdet] at h2
    rw [h1, (addVal_eq_iff_associated _ _).mpr h2, addVal_finset_prod]

/-- **Gauss Content Factorization over a DVR**:
Every multivariate polynomial `F ∈ MvPolynomial σ O` factors as `F = C c * G` where `G` has
nonvanishing reduction in the residue field of `O`. -/
theorem exists_C_mul_primitive {σ : Type*} (F : MvPolynomial σ O) :
    ∃ (c : O) (G : MvPolynomial σ O), F = MvPolynomial.C c * G ∧
      MvPolynomial.map (IsLocalRing.residue O) G ≠ 0 := by
  classical
  by_cases hF : F = 0
  · refine ⟨0, 1, ?_, ?_⟩
    · simp [hF]
    · rw [map_one]
      exact one_ne_zero
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image F.support (fun m ↦ addVal O (F.coeff m))
    (MvPolynomial.support_nonempty.2 hF)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have hd : MvPolynomial.C (F.coeff m) ∣ F := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ∈ F.support
    · exact addVal_le_iff_dvd.1 (hmin i hi)
    · rw [MvPolynomial.notMem_support_iff.1 hi]
      exact dvd_zero _
  obtain ⟨G, hG⟩ := hd
  refine ⟨F.coeff m, G, hG, fun h0 ↦ ?_⟩
  have h1 : F.coeff m = F.coeff m * G.coeff m := by
    conv_lhs => rw [hG]
    rw [MvPolynomial.coeff_C_mul]
  have h2 : G.coeff m = 1 := mul_left_cancel₀ hc (by rw [← h1, mul_one])
  have h3 := congrArg (fun P ↦ P.coeff m) h0
  rw [MvPolynomial.coeff_map, h2] at h3
  simp at h3

/-- **Gauss's Lemma Ideal-Length Bound**:
If all coefficients of `∏ j, F j` belong to `I ≤ O`, then for any evaluation points `x j : σ → O`,
`Module.length O (O ⧸ I) ≤ ∑ j, addVal O (MvPolynomial.eval (x j) (F j))`. -/
theorem length_quot_le_of_coeff_prod {σ J : Type*} [Fintype J] (F : J → MvPolynomial σ O)
    (x : J → σ → O) (I : Ideal O) (h : ∀ m, (∏ j, F j).coeff m ∈ I) :
    Module.length O (O ⧸ I) ≤ ∑ j, addVal O (MvPolynomial.eval (x j) (F j)) := by
  classical
  choose c G hF hG using fun j ↦ exists_C_mul_primitive (F j)
  have h1 : MvPolynomial.map (IsLocalRing.residue O) (∏ j, G j) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hG j
  obtain ⟨m, hm⟩ :
      ∃ m, (MvPolynomial.map (IsLocalRing.residue O) (∏ j, G j)).coeff m ≠ 0 := by
    by_contra! hh
    exact h1 (MvPolynomial.ext _ _ fun m ↦ by simpa using hh m)
  rw [MvPolynomial.coeff_map] at hm
  have hu : IsUnit ((∏ j, G j).coeff m) := by
    by_contra hn
    exact hm ((IsLocalRing.residue_eq_zero_iff _).2 hn)
  have h2 : (∏ j, F j) = MvPolynomial.C (∏ j, c j) * ∏ j, G j := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hF j
  have h3 := h m
  rw [h2, MvPolynomial.coeff_C_mul] at h3
  have h4 : (∏ j, c j) ∈ I := (Ideal.mul_unit_mem_iff_mem I hu).1 h3
  have h5 : Ideal.span {∏ j, c j} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 h4
  calc Module.length O (O ⧸ I)
      ≤ Module.length O (O ⧸ Ideal.span {∏ j, c j}) :=
        Module.length_le_of_surjective (Submodule.factor h5) (Submodule.factor_surjective h5)
    _ = addVal O (∏ j, c j) := Ring.ord_eq_addVal _
    _ = ∑ j, addVal O (c j) := addVal_finset_prod _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ addVal_le_iff_dvd.2 ⟨MvPolynomial.eval (x j) (G j), by
        rw [hF j]
        simp⟩

/-- **Determinant Valuation vs. Divisible-Module Kernel Length**:
Given `M : Matrix ι ι O` and `π : (ι → FractionRing O) →ₗ[O] V` whose kernel lies in `O^ι`, if
every `y` with `M y ∈ O^ι` maps into `S ≤ V`, then `addVal O M.det ≤ Module.length O S`. -/
theorem addVal_det_le_ker_length {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module O V] (M : Matrix ι ι O) (π : (ι → FractionRing O) →ₗ[O] V)
    (hπ : ∀ y, π y = 0 → ∀ i, ∃ a, algebraMap O (FractionRing O) a = y i) (S : Submodule O V)
    (hS : ∀ y, (∀ p, ∃ a, algebraMap O (FractionRing O) a =
      (M.map (algebraMap O (FractionRing O))).mulVec y p) → π y ∈ S) :
    addVal O M.det ≤ Module.length O S := by
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  set M' := M.map (algebraMap O (FractionRing O)) with hM'
  by_cases h0 : M.det = 0
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact hv0 (funext hh)
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
    have key : ∀ n : ℕ, (n : ℕ∞) ≤ Module.length O S := by
      intro n
      let y : ι → FractionRing O := fun k ↦
        (algebraMap O (FractionRing O) (v i * ϖ ^ n))⁻¹ * algebraMap O (FractionRing O) (v k)
      have hy : M'.mulVec y = 0 := by
        have hy_smul : y = (algebraMap O (FractionRing O) (v i * ϖ ^ n))⁻¹ •
            (algebraMap O (FractionRing O) ∘ v) := rfl
        rw [hy_smul, Matrix.mulVec_smul]
        funext p
        have h1 := RingHom.map_mulVec (algebraMap O (FractionRing O)) M v p
        rw [hv] at h1
        simp only [Pi.smul_apply, hM', ← h1]
        simp
      have hyS : π y ∈ S := hS y fun p ↦ ⟨0, by rw [hy]; simp⟩
      have h2 := length_quot_le_of_ker_le (LinearMap.toSpanSingleton O S ⟨π y, hyS⟩)
        (Ideal.span {ϖ ^ n}) (by
          intro a ha
          have h3 : π (a • y) = 0 := by
            rw [map_smul]
            exact congrArg Subtype.val (LinearMap.mem_ker.1 ha)
          obtain ⟨b, hb⟩ := hπ _ h3 i
          refine Ideal.mem_span_singleton'.2 ⟨b, hinj ?_⟩
          have h4 : algebraMap O (FractionRing O) (v i) ≠ 0 := fun h ↦ hi (hinj (by simpa using h))
          have h5 : algebraMap O (FractionRing O) ϖ ≠ 0 :=
            fun h ↦ hϖ.ne_zero (hinj (by simpa using h))
          rw [map_mul, hb]
          simp only [y, Pi.smul_apply, Algebra.smul_def, map_mul, map_pow]
          field_simp)
      have h6 : Module.length O (O ⧸ Ideal.span {ϖ ^ n}) = addVal O (ϖ ^ n) :=
        Ring.ord_eq_addVal _
      rw [h6, addVal_pow, addVal_uniformizer hϖ] at h2
      simpa using h2
    have htop : Module.length O S = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      have hlt := key (k + 1)
      rw [← hk] at hlt
      exact absurd (ENat.natCast_le_natCast.1 hlt) (by omega)
    rw [htop]
    exact le_top
  · have hdet : IsUnit M'.det := by
      have hmap : M'.det = algebraMap O (FractionRing O) M.det := (RingHom.map_det _ M).symm
      rw [hmap]
      exact Ne.isUnit fun h ↦ h0 (hinj (by simpa using h))
    let φ : (ι → O) →ₗ[O] (ι → FractionRing O) :=
      ((M'⁻¹).mulVecLin.restrictScalars O).comp
        (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) ι)
    have hφ : ∀ u, M'.mulVec (φ u) = algebraMap O (FractionRing O) ∘ u := by
      intro u
      change M'.mulVec ((M'⁻¹).mulVec (algebraMap O (FractionRing O) ∘ u)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hφS : ∀ u, (π.comp φ) u ∈ S := fun u ↦ hS (φ u) fun p ↦ ⟨u p, by rw [hφ]; rfl⟩
    rw [← length_coker_eq_addVal_det]
    refine length_quot_le_of_ker_le (LinearMap.codRestrict S (π.comp φ) hφS) _ ?_
    intro u hu
    have h3 : π (φ u) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
    choose w hw using hπ _ h3
    refine ⟨w, funext fun p ↦ hinj ?_⟩
    have h4 : φ u = algebraMap O (FractionRing O) ∘ w := funext fun i ↦ (hw i).symm
    have h5 := congrFun (hφ u) p
    rw [h4] at h5
    rw [Matrix.mulVecLin_apply, RingHom.map_mulVec]
    exact h5

end DVRBlockDetGMA

/-- The standard integral lattice `O^k` inside `(FractionRing O)^k`. -/
noncomputable def dvrStdLattice (O : Type*) [CommRing O] (k : ℕ) :
    Submodule O (Fin k → FractionRing O) :=
  LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) (Fin k))

/-- Definitional unfolding of `dvrStdLattice`. -/
theorem dvrStdLattice_def (O : Type*) [CommRing O] (k : ℕ) :
    dvrStdLattice O k =
      LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) (Fin k)) := by
  rfl

/-- The divisible quotient module `(Frac(O) / O)^k`. -/
abbrev DvrDivMod (O : Type*) [CommRing O] (k : ℕ) : Type _ :=
  (Fin k → FractionRing O) ⧸ dvrStdLattice O k

/-- Induced `O`-linear action of `A : Matrix (Fin k) (Fin k) O` on `DvrDivMod O k`. -/
noncomputable def matDvrDivMod {O : Type*} [CommRing O] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) O) : DvrDivMod O k →ₗ[O] DvrDivMod O k :=
  Submodule.mapQ (dvrStdLattice O k) (dvrStdLattice O k)
    ((A.map (algebraMap O (FractionRing O))).mulVecLin.restrictScalars O)
    (by
      rintro _ ⟨u, rfl⟩
      refine ⟨A.mulVec u, ?_⟩
      funext i
      exact RingHom.map_mulVec (algebraMap O (FractionRing O)) A u i)

/-- Definitional unfolding of `matDvrDivMod` on quotient classes. -/
@[simp]
theorem matDvrDivMod_mk {O : Type*} [CommRing O] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) O) (y : Fin k → FractionRing O) :
    matDvrDivMod A (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((A.map (algebraMap O (FractionRing O))).mulVec y) := by
  rfl

private lemma dvrDivMod_mk_eq_zero_iff {O : Type*} [CommRing O] {k : ℕ}
    (y : Fin k → FractionRing O) :
    (Submodule.Quotient.mk y : DvrDivMod O k) = 0 ↔
      ∀ i, ∃ a, algebraMap O (FractionRing O) a = y i := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨u, hu⟩ i
    exact ⟨u i, congrFun hu i⟩
  · intro h
    choose u hu using h
    exact ⟨u, funext hu⟩

section DVRBlockRelations

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma exists_dvr_family_span {ι : Type*} [Finite ι]
    (N : Submodule O (ι → O)) :
    ∃ r : ι → ι → O, (∀ p, r p ∈ N) ∧ ∀ P : Submodule O (ι → O), (∀ p, r p ∈ P) → N ≤ P := by
  classical
  cases nonempty_fintype ι
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun O ι)
  refine ⟨Function.extend snf.f (fun i ↦ (snf.bN i : ι → O)) 0, fun p ↦ ?_, fun P hP ↦ ?_⟩
  · by_cases h : ∃ i, snf.f i = p
    · obtain ⟨i, rfl⟩ := h
      rw [snf.f.injective.extend_apply]
      exact (snf.bN i).2
    · rw [Function.extend_apply' _ _ _ h]
      exact N.zero_mem
  · intro v hv
    have hsub : Submodule.span O (Set.range snf.bN) ≤ P.comap N.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hPi := hP (snf.f i)
      rw [snf.f.injective.extend_apply] at hPi
      exact hPi
    have hmem : (⟨v, hv⟩ : N) ∈ Submodule.span O (Set.range snf.bN) := by
      rw [snf.bN.span_eq]
      trivial
    exact hsub hmem

/-- Using Smith normal form and surjectivity of `ψ : A →ₐ[O] Matrix (Fin d) (Fin d) O`, selects `g`
relations in `Rel` whose `(g * d) × (g * d)` block matrix has determinant valuation bounded by the
divisible relation-kernel length. -/
theorem exists_dvr_block_relations {A : Type*} [Ring A] [Algebra O A] {d : ℕ}
    (ψ : A →ₐ[O] Matrix (Fin d) (Fin d) O) (hψ : Function.Surjective ψ)
    {g : ℕ} (Rel : Submodule A (Fin g → A)) :
    ∃ Θ : Fin g → Fin g → A, (∀ p, Θ p ∈ Rel) ∧
      addVal O (Matrix.det (Matrix.of fun (pa qb : Fin g × Fin d) ↦ ψ (Θ pa.1 qb.1) pa.2 qb.2)) ≤
        Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matDvrDivMod (ψ (θ q))).comp
          (LinearMap.proj q : (Fin g → DvrDivMod O d) →ₗ[O] DvrDivMod O d))) := by
  classical
  let N : Submodule O (Fin g × Fin d → O) :=
    { carrier := {v | ∀ a, ∃ θ ∈ Rel, ∀ q a' b, ψ (θ q) a' b = if a' = a then v (q, b) else 0}
      add_mem' := by
        intro v w hv hw a
        obtain ⟨θ, hθ, h⟩ := hv a
        obtain ⟨θ', hθ', h'⟩ := hw a
        refine ⟨θ + θ', Rel.add_mem hθ hθ', fun q a' b ↦ ?_⟩
        rw [Pi.add_apply, map_add, Matrix.add_apply, h, h']
        split_ifs
        · simp
        · simp
      zero_mem' := fun a ↦ ⟨0, Rel.zero_mem, fun q a' b ↦ by simp⟩
      smul_mem' := by
        intro c v hv a
        obtain ⟨θ, hθ, h⟩ := hv a
        refine ⟨c • θ, Rel.smul_of_tower_mem c hθ, fun q a' b ↦ ?_⟩
        rw [Pi.smul_apply, map_smul, Matrix.smul_apply, h]
        split_ifs
        · simp
        · simp }
  have hrow : ∀ θ ∈ Rel, ∀ a₀, (fun qb : Fin g × Fin d ↦ ψ (θ qb.1) a₀ qb.2) ∈ N := by
    intro θ hθ a₀ a
    obtain ⟨e, he⟩ := hψ (Matrix.single a a₀ 1)
    refine ⟨e • θ, Rel.smul_mem e hθ, fun q a' b ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, he]
    split_ifs with h
    · subst h
      simp
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  obtain ⟨r, hrN, hr⟩ := exists_dvr_family_span N
  choose θ hθ hθr using fun (p : Fin g) (a : Fin d) ↦ hrN (p, a) a
  have hM : (Matrix.of fun (pa qb : Fin g × Fin d) ↦ ψ ((∑ a, θ pa.1 a) qb.1) pa.2 qb.2) =
      Matrix.of r := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp [Finset.sum_apply, map_sum, Matrix.sum_apply, hθr]
  refine ⟨fun p ↦ ∑ a, θ p a, fun p ↦ Rel.sum_mem fun a _ ↦ hθ p a, ?_⟩
  rw [hM]
  let π : (Fin g × Fin d → FractionRing O) →ₗ[O] (Fin g → DvrDivMod O d) :=
    LinearMap.pi fun q ↦ (dvrStdLattice O d).mkQ.comp
      (LinearMap.funLeft O (FractionRing O) fun b ↦ (q, b))
  have hπ : ∀ y q, π y q = Submodule.Quotient.mk (fun b ↦ y (q, b)) := fun _ _ ↦ rfl
  refine addVal_det_le_ker_length (Matrix.of r) π (fun y hy i ↦ ?_) _ (fun y hy ↦ ?_)
  · have hyi := congrFun hy i.1
    rw [hπ] at hyi
    exact (dvrDivMod_mk_eq_zero_iff _).1 hyi i.2
  · let P : Submodule O (Fin g × Fin d → O) :=
      { carrier := {v | ∃ a, algebraMap O (FractionRing O) a =
            ∑ i, algebraMap O (FractionRing O) (v i) * y i}
        add_mem' := by
          rintro v w ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a + b, by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c v ⟨a, ha⟩
          exact ⟨c * a, by simp [ha, Finset.mul_sum, mul_assoc]⟩ }
    have hNP : N ≤ P := hr P fun p ↦ hy p
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro t ht
    have h1 : (∑ q : Fin g, (matDvrDivMod (ψ (t q))).comp
          (LinearMap.proj q : (Fin g → DvrDivMod O d) →ₗ[O] DvrDivMod O d)) (π y) =
        (dvrStdLattice O d).mkQ
          (∑ q, ((ψ (t q)).map (algebraMap O (FractionRing O))).mulVec fun b ↦ y (q, b)) := by
      rw [LinearMap.sum_apply, map_sum]
      rfl
    rw [h1, Submodule.mkQ_apply, dvrDivMod_mk_eq_zero_iff]
    intro a
    obtain ⟨c, hc⟩ := hNP (hrow t ht a)
    refine ⟨c, ?_⟩
    rw [hc, Fintype.sum_prod_type, Finset.sum_apply]
    rfl

end DVRBlockRelations

/-- **DVR Block-Determinant Generalized Matrix Algebra Congruence Bound**:
Given surjective block representations `ψ j : A →ₐ[O] Matrix (Fin (d j)) (Fin (d j)) O` (`j : J`),
a relation submodule `Rel ≤ (Fin g → A)`, and an ideal `I ≤ O` containing all coefficients of
generic linear-combination products of block determinants, `Module.length O (O ⧸ I)` is bounded by
the sum of the divisible-module relation-kernel lengths across all blocks `j : J`. -/
theorem dvr_gma_congruence_length_le (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (A : Type*) [Ring A] [Algebra O A] (J : Type*) [Fintype J]
    (d : J → ℕ) (ψ : ∀ j, A →ₐ[O] Matrix (Fin (d j)) (Fin (d j)) O)
    (hψ : ∀ j, Function.Surjective (ψ j)) (g : ℕ) (Rel : Submodule A (Fin g → A)) (I : Ideal O)
    (hI : ∀ (n : ℕ) (θ : Fin n → Fin g → Fin g → A), (∀ k p, θ k p ∈ Rel) →
      ∀ m : Fin n →₀ ℕ,
        (∏ j, Matrix.det (Matrix.of fun (pa qb : Fin g × Fin (d j)) ↦
          ∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) O) *
            MvPolynomial.C (ψ j (θ k pa.1 qb.1) pa.2 qb.2))).coeff m ∈ I) :
    Module.length O (O ⧸ I) ≤
      ∑ j, Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matDvrDivMod (ψ j (θ q))).comp
        (LinearMap.proj q : (Fin g → DvrDivMod O (d j)) →ₗ[O] DvrDivMod O (d j)))) := by
  classical
  choose Θ hΘ hle using fun j ↦ exists_dvr_block_relations (ψ j) (hψ j) Rel
  let e := Fintype.equivFin J
  have h1 := length_quot_le_of_coeff_prod _ (fun j ↦ Pi.single (e j) (1 : O)) I
    (hI (Fintype.card J) (fun k ↦ Θ (e.symm k)) fun k p ↦ hΘ _ p)
  refine h1.trans (Finset.sum_le_sum fun j _ ↦ le_trans (le_of_eq ?_) (hle j))
  congr 1
  rw [RingHom.map_det]
  congr 1
  ext pa qb
  simp [Pi.single_apply]

/-! ### 2. Hida Congruence Ideal, Split-Product Base Case, and Dual-Number Counterexample -/

section HidaCongruenceIdeal

/-- Augmentation kernel ideal $\mathfrak{p}_\lambda = \ker(\lambda : T \to_R R)$. -/
@[expose]
def augIdeal {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) : Ideal T :=
  RingHom.ker lam.toRingHom

/-- **Hida's Congruence Ideal** $\eta_\lambda(T) = \lambda(\mathrm{Ann}_T(\ker \lambda)) \le R$
attached to an $R$-algebra augmentation $\lambda : T \to_R R$. -/
@[expose]
def hidaCongruenceIdeal (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) : Ideal R :=
  Ideal.map lam.toRingHom (augIdeal lam).annihilator

/-- Definitional unfolding of `hidaCongruenceIdeal`. -/
theorem hidaCongruenceIdeal_def (R T : Type*) [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) :
    hidaCongruenceIdeal R T lam =
      Ideal.map lam.toRingHom (augIdeal lam).annihilator := by
  rfl

/-- Membership characterization for `hidaCongruenceIdeal` when `lam` is an `R`-algebra
augmentation (hence automatically surjective). -/
theorem mem_hidaCongruenceIdeal_iff {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (lam : T →ₐ[R] R) {r : R} :
    r ∈ hidaCongruenceIdeal R T lam ↔
      ∃ t : T, (∀ y ∈ RingHom.ker lam.toRingHom, t * y = 0) ∧ lam t = r := by
  have hsurj : Function.Surjective lam.toRingHom := fun x ↦ ⟨algebraMap R T x, lam.commutes x⟩
  rw [hidaCongruenceIdeal_def, Ideal.mem_map_iff_of_surjective _ hsurj]
  refine exists_congr fun t ↦ and_congr_left' ?_
  rw [Submodule.mem_annihilator]
  exact ⟨fun h y hy ↦ h y hy, fun h y hy ↦ h y hy⟩

/-- **Split Direct-Product Base Case**:
For the first projection `AlgHom.fst R R R : R × R →ₐ[R] R`, the idempotent `(1, 0)` annihilates
`ker fst = {0} × R` and maps to `1`, so `hidaCongruenceIdeal R (R × R) (AlgHom.fst R R R) = ⊤`. -/
theorem hidaCongruenceIdeal_fst_prod_eq_top (R : Type*) [CommRing R] :
    hidaCongruenceIdeal R (R × R) (AlgHom.fst R R R) = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_hidaCongruenceIdeal_iff]
  refine ⟨(1, 0), ?_, rfl⟩
  intro y hy
  have hy1 : y.1 = 0 := hy
  ext
  · simp [hy1]
  · simp

/-- Consequently, the congruence quotient `R ⧸ hidaCongruenceIdeal` of a split product has module
length zero over any commutative ring `R`. -/
theorem length_quot_hidaCongruenceIdeal_fst_prod_eq_zero (R : Type*) [CommRing R] :
    Module.length R (R ⧸ hidaCongruenceIdeal R (R × R) (AlgHom.fst R R R)) = 0 := by
  rw [hidaCongruenceIdeal_fst_prod_eq_top]
  have hsub : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.length_eq_zero_iff.mpr hsub

/-- **Sharpness Counterexample (Dropping Reducedness on `DualNumber R`)**:
Over any commutative ring `R`, the finite free rank-`2` algebra `DualNumber R = R[ε]/(ε²)` with
augmentation `TrivSqZeroExt.fstHom R R R` is non-reduced (when `R` is nontrivial), and its Hida
congruence ideal collapses to `⊥` because every annihilator of `ε = (0, 1)` lies in `ker fstHom`. -/
theorem hidaCongruenceIdeal_dualNumber_eq_bot (R : Type*) [CommRing R] :
    hidaCongruenceIdeal R (DualNumber R) (TrivSqZeroExt.fstHom R R R) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [mem_hidaCongruenceIdeal_iff] at hr
  obtain ⟨t, ht_ann, rfl⟩ := hr
  have heps :
      (DualNumber.eps : DualNumber R) ∈ RingHom.ker (TrivSqZeroExt.fstHom R R R).toRingHom :=
    TrivSqZeroExt.fst_inr (R := R) (M := R) 1
  have hmul := ht_ann DualNumber.eps heps
  have hsnd := congrArg TrivSqZeroExt.snd hmul
  rw [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
    smul_eq_mul, mul_one, MulOpposite.op_zero, zero_smul, add_zero,
    TrivSqZeroExt.snd_zero] at hsnd
  exact hsnd

/-- Over a discrete valuation ring `O`, dropping `[IsReduced T]` on `DualNumber O` causes the
congruence quotient `O ⧸ hidaCongruenceIdeal` to have infinite length `⊤`. -/
theorem length_quot_hidaCongruenceIdeal_dualNumber_eq_top (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    Module.length O
      (O ⧸ hidaCongruenceIdeal O (DualNumber O) (TrivSqZeroExt.fstHom O O O)) = ⊤ := by
  rw [hidaCongruenceIdeal_dualNumber_eq_bot]
  have hinj : Function.Injective (⊥ : Ideal O).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
  exact top_le_iff.mp
    (dvr_length_self_eq_top O ▸ Module.length_le_of_injective (⊥ : Ideal O).mkQ hinj)

end HidaCongruenceIdeal


/-! ### 3. Squarefree Radical and Prime-Divisor Level Invariance -/

section RadicalInvariance

/-- The squarefree radical $\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$
of a natural number $n$ (equal to $1$ at $n \in \{0, 1\}$). -/
@[expose]
def natRadical (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- Definitional unfolding of `natRadical`. -/
theorem natRadical_def (n : ℕ) : natRadical n = n.primeFactors.prod id :=
  rfl

/-- Positivity `1 ≤ natRadical n` for every natural number `n`. -/
theorem one_le_natRadical (n : ℕ) : 1 ≤ natRadical n := by
  rw [natRadical_def]
  exact Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).ne_zero


/-- Evaluation of `natRadical` at `0`. -/
@[simp]
theorem natRadical_zero : natRadical 0 = 1 := by
  simp [natRadical_def]

/-- Evaluation of `natRadical` at `1`. -/
@[simp]
theorem natRadical_one : natRadical 1 = 1 := by
  simp [natRadical_def]

/-- A prime divides `natRadical n` (`n ≠ 0`) if and only if it divides `n`. -/
theorem prime_dvd_natRadical_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ natRadical n ↔ p ∣ n := by
  rw [natRadical_def]
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · obtain ⟨q, hq_mem, hqp⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hqp
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq_mem
  · exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)

/-- Every prime factor of a nonzero integer `n` is bounded above by `natRadical n`. -/
theorem prime_le_natRadical_of_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hdvd : p ∣ n) :
    p ≤ natRadical n :=
  Nat.le_of_dvd (one_le_natRadical n) ((prime_dvd_natRadical_iff hp hn).mpr hdvd)

/-- Any prime strictly greater than `natRadical n` (`n ≠ 0`) does not divide `n`. -/
theorem not_dvd_of_prime_gt_natRadical {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hgt : natRadical n < q) : ¬ (q ∣ n) :=
  fun hdvd ↦ not_le_of_gt hgt (prime_le_natRadical_of_dvd hq hn hdvd)

/-- Two nonzero integers with the same prime divisors have identical squarefree radicals. -/
theorem natRadical_eq_of_prime_dvd_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ n)) :
    natRadical m = natRadical n := by
  rw [natRadical_def, natRadical_def]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  refine ⟨fun ⟨hp, hpm, _⟩ ↦ ⟨hp, (h p hp).mp hpm, hn⟩,
    fun ⟨hp, hpn, _⟩ ↦ ⟨hp, (h p hp).mpr hpn, hm⟩⟩

/-- Monotonicity of `natRadical` under inclusion of prime divisor sets. -/
theorem natRadical_le_of_prime_dvd_imp {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) :
    natRadical m ≤ natRadical n := by
  rw [natRadical_def, natRadical_def]
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hn⟩
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).pos

/-- Power invariance `natRadical (n ^ k) = natRadical n` for `1 ≤ k`. -/
theorem natRadical_pow {n k : ℕ} (hk : 1 ≤ k) :
    natRadical (n ^ k) = natRadical n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_pow (by omega : k ≠ 0)]
  · exact natRadical_eq_of_prime_dvd_iff (pow_ne_zero k hn) hn
      (fun p hp ↦ ⟨hp.dvd_of_dvd_pow, fun hdvd ↦ dvd_pow hdvd (by omega)⟩)

/-- Concrete unconditional evaluation: `natRadical (2 ^ (k + 1)) = 2` for every `k : ℕ`. -/
theorem natRadical_two_pow_succ (k : ℕ) : natRadical (2 ^ (k + 1)) = 2 := by
  have hk : natRadical (2 ^ (k + 1)) = natRadical 2 := natRadical_pow (Nat.succ_pos k)
  have h2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  rw [hk, natRadical_def, h2, Finset.prod_singleton, id_eq]


end RadicalInvariance

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
