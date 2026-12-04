/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.HasseMinkowski.Local
public import PaperLib.NumberTheory.FunctionField.HasseMinkowski.NormPrinciple
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.BaseChange

import PaperLib.FieldTheory.RatFunc.QuadraticIsotropy
import TauCeti.LinearAlgebra.QuadraticForm.Quaternary.TernarySubspace
import TauCeti.LinearAlgebra.QuadraticForm.QuaternaryDescent

/-!
# The Hasse–Minkowski Theorem for Global Function Fields

This module establishes the full global-to-local theory of quadratic forms over an arbitrary
global function field `F / k` (`TauCeti.IsFunctionField k F`, `[Finite k]`, in arbitrary
universes):

1. **Global isotropy in dimension ≥ 5** (arbitrary characteristic): bridging `IsFunctionField k F`
   to `PaperLib.FieldTheory.RatFunc.QuadraticIsotropy` via `RatFunc.algEquivOfTranscendental`,
   every quadratic form of dimension `≥ 5` over `F` is isotropic and every regular form class has
   anisotropic rank `≤ 4`.
2. **Albert–Brauer–Hasse–Noether for quaternion algebras and Rank-3 Hasse–Minkowski**
   (`char(F) ≠ 2`): local-global splitting of `ℍ[F, a, b]` and global isotropy of locally
   isotropic ternary forms from the quadratic norm local-global principle.
3. **Rank-4 Hasse–Minkowski**: O'Meara's ternary-subspace reduction in the square-discriminant
   case and quaternary descent from `F(√d)` in the nonsquare-discriminant case.
4. **Full $n$-variable Strong Hasse–Minkowski**: local-global isotropy for `RegularFormClass F`,
   diagonal `weightedSumSquares` forms, and coordinate-free nondegenerate `QuadraticForm F V`.
5. **Weak Hasse–Minkowski, Witt Ring Injectivity, and Global Anisotropic Rank**: local-global unit
   representation, injectivity of `wittGlobalToLocal : W(F) →+* ∏_P W(F_P)`, local-global
   hyperbolicity and isometry, global invariant classification by `(rank, signedDiscr, s_P)`, and
   existence of a place realizing the global anisotropic rank and Witt index.
6. **Concrete `[Nontrivial]` witnesses** on `RatFunc (ZMod 3)`: global and local isotropy of
   `⟨1, 1, 1⟩`, and global and local anisotropy of `⟨1, 1⟩` at `Place.infty (ZMod 3)`.

## Main declarations

* `TauCeti.FunctionField.exists_ne_zero_eq_zero_of_finrank_ge_five_of_isFunctionField`,
  `TauCeti.FunctionField.not_anisotropic_of_finrank_ge_five_of_isFunctionField`,
  `TauCeti.FunctionField.not_anisotropic_regularFormClass_of_five_le_rank`,
  `TauCeti.FunctionField.anisotropicPart_rank_le_four_of_isFunctionField`.
* `TauCeti.FunctionField.instInvertibleTwoCompletion`,
  `TauCeti.FunctionField.nonempty_quaternionAlgEquiv_matrix_iff_forall_placeHilbertSymbol_eq_one`,
  `TauCeti.FunctionField.nonempty_quaternionAlgEquiv_matrix_iff_forall_place_completion`.
* `TauCeti.FunctionField.not_anisotropic_regularFormClass_iff_forall_place_completion`,
  `TauCeti.FunctionField.anisotropic_regularFormClass_iff_exists_place_completion`,
  `TauCeti.FunctionField.not_anisotropic_weightedSumSquares_units_iff_forall_place_completion`,
  `TauCeti.FunctionField.not_anisotropic_weightedSumSquares_iff_forall_place_completion`,
  `TauCeti.FunctionField.not_anisotropic_quadraticForm_iff_forall_place_completion`,
  `TauCeti.FunctionField.anisotropic_quadraticForm_iff_exists_place_completion`.
* `TauCeti.FunctionField.mem_unitValueSet_iff_forall_place_completion`,
  `TauCeti.FunctionField.exists_weightedSumSquares_eq_iff_forall_place_completion`,
  `TauCeti.FunctionField.wittGlobalToLocal`, `TauCeti.FunctionField.wittGlobalToLocal_def`,
  `TauCeti.FunctionField.wittGlobalToLocal_apply`,
  `TauCeti.FunctionField.wittGlobalToLocal_injective`,
  `TauCeti.FunctionField.anisotropicPart_eq_zero_iff_forall_place_completion`,
  `TauCeti.FunctionField.wittClass_eq_zero_iff_forall_place_completion`,
  `TauCeti.FunctionField.eq_nsmul_hyperbolicClass_iff_forall_place_completion`,
  `TauCeti.FunctionField.eq_nsmul_hyperbolicClass_iff_rank_and_signedDiscr_and_placeLocalHasse`,
  `TauCeti.FunctionField.regularFormClass_eq_iff_forall_place_completion`,
  `TauCeti.FunctionField.equivalent_iff_forall_place_completion`,
  `TauCeti.FunctionField.regularFormClass_eq_iff_rank_and_signedDiscr_and_placeLocalHasse`,
  `TauCeti.FunctionField.anisotropicPart_rank_baseChange_le`,
  `TauCeti.FunctionField.exists_place_anisotropicPart_rank_baseChange_eq`,
  `TauCeti.FunctionField.exists_place_wittIndex_baseChange_eq`.
* `TauCeti.FunctionField.not_anisotropic_sumThreeSquares_ratFunc_zmod_three`,
  `TauCeti.FunctionField.anisotropic_sumTwoSquares_ratFunc_zmod_three`.
-/

@[expose] public section

noncomputable section

open IntermediateField QuadraticMap QuadraticForm
open scoped Quaternion

namespace TauCeti.FunctionField

/-! ### 1. Global isotropy in dimension ≥ 5 over `IsFunctionField k F` -/

section RankAtLeastFive

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

/-- Every quadratic form on a vector space of dimension at least `5` over a global function field
`F / k` (arbitrary characteristic) admits a nonzero isotropic vector. -/
theorem exists_ne_zero_eq_zero_of_finrank_ge_five_of_isFunctionField (hF : IsFunctionField k F)
    {V : Type*} [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (hdim : 5 ≤ Module.finrank F V) : ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have hfin : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮x⟯ F).comp e.toAlgHom.toRingHom).toAlgebra
  have hfin_rf : Module.Finite (RatFunc k) F := by
    obtain ⟨s, hs⟩ := hfin.fg_top
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun y _ ↦ ?_⟩
    exact Submodule.span_induction
      (p := fun z _ ↦ z ∈ Submodule.span (RatFunc k) (s : Set F))
      (fun z hz ↦ Submodule.subset_span hz) (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun c z _ hz ↦ by
        have hsmul : c • z = e.symm c • z := by
          change (c : F) * z = algebraMap (RatFunc k) F (e.symm c) * z
          change (c : F) * z = ((e (e.symm c) : k⟮x⟯) : F) * z
          rw [e.apply_symm_apply]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hz)
      (hs ▸ Submodule.mem_top : y ∈ Submodule.span k⟮x⟯ (s : Set F))
  exact QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five (Fq := k) Q hdim

/-- Over a global function field `F / k` (arbitrary characteristic), no quadratic form on a vector
space of dimension at least `5` is anisotropic. -/
theorem not_anisotropic_of_finrank_ge_five_of_isFunctionField (hF : IsFunctionField k F)
    {V : Type*} [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (hdim : 5 ≤ Module.finrank F V) : ¬ Q.Anisotropic := by
  intro hani
  obtain ⟨v, hv_ne, hv0⟩ :=
    exists_ne_zero_eq_zero_of_finrank_ge_five_of_isFunctionField hF Q hdim
  exact hv_ne (hani v hv0)

/-- Over a global function field `F / k` (arbitrary characteristic), every regular form class of
rank at least `5` is isotropic. -/
theorem not_anisotropic_regularFormClass_of_five_le_rank (hF : IsFunctionField k F)
    {c : RegularFormClass F} (hc : 5 ≤ c.rank) : ¬ c.Anisotropic := by
  induction c using Quotient.inductionOn with
  | h p =>
    rw [RegularFormClass.rank_mk] at hc
    rw [RegularFormClass.anisotropic_mk]
    exact not_anisotropic_of_finrank_ge_five_of_isFunctionField hF (presentedForm p)
      (by simpa [Module.finrank_fin_fun] using hc)

/-- Over a global function field `F / k` (`2` invertible), every regular form class has anisotropic
part of rank at most `4`. -/
theorem anisotropicPart_rank_le_four_of_isFunctionField [Invertible (2 : F)]
    (hF : IsFunctionField k F) (c : RegularFormClass F) : c.anisotropicPart.rank ≤ 4 := by
  by_contra! hgt
  exact not_anisotropic_regularFormClass_of_five_le_rank hF hgt
    (RegularFormClass.anisotropic_anisotropicPart c)

end RankAtLeastFive

/-! ### 2. Completion `Invertible 2`, Quaternion Splitting, and Low-Rank Hasse–Minkowski -/

section InvertibleCompletion

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Presentation-level formula for scalar extension to `P.Completion`. -/
private theorem baseChange_completion_eq (P : Place k F) {n : ℕ} (w : Fin n → Fˣ) :
    RegularFormPresentation.baseChange P.Completion ⟨n, w⟩ =
      ⟨n, fun i ↦ Units.map P.completionEmbedding.toRingHom.toMonoidHom (w i)⟩ :=
  RegularFormPresentation.ext (RegularFormPresentation.fst_baseChange _ _) fun i ↦
    Units.ext (by simp [algebraMap_fieldCompletion_eq])

variable [Invertible (2 : F)]

/-- Invertibility of `2` transfers from `F` to every completion `P.Completion`. -/
instance instInvertibleTwoCompletion (P : Place k F) : Invertible (2 : P.Completion) :=
  (Invertible.map (algebraMap F P.Completion) 2).copy 2 (map_ofNat _ _).symm

/-- Unfolding `placeLocalHasse` using the canonical `instInvertibleTwoCompletion` instance. -/
private theorem placeLocalHasse_eq_localHasse [Finite k] (hF : IsFunctionField k F)
    (P : Place k F) (c : RegularFormClass F) :
    have : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
    placeLocalHasse hF P c = RegularFormClass.localHasse (c.baseChange P.Completion) := by
  have : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  rw [placeLocalHasse_def]
  congr 1
  exact Subsingleton.elim _ _

end InvertibleCompletion

section QuaternionAndLowRank

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] [Invertible (2 : F)]

/-- **Albert–Brauer–Hasse–Noether Theorem for Quaternion Algebras** (Hilbert symbol form):
over a global function field `F / k` with `2` invertible, `ℍ[F, a, b]` splits over `F` iff
`(a, b)_P = 1` at every place `P : Place k F`. -/
theorem nonempty_quaternionAlgEquiv_matrix_iff_forall_placeHilbertSymbol_eq_one
    (hF : IsFunctionField k F) (a b : Fˣ) :
    Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
      ∀ P : Place k F, placeHilbertSymbol P a b = 1 := by
  rw [TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq,
    exists_sq_sub_mul_sq_iff_forall_placeHilbertSymbol_eq_one hF (Invertible.ne_zero (2 : F))]

/-- **Albert–Brauer–Hasse–Noether Theorem for Quaternion Algebras** (completion form): over a
global function field `F / k` with `2` invertible, `ℍ[F, a, b]` splits over `F` iff its scalar
extension splits over `P.Completion` for every place `P : Place k F`. -/
theorem nonempty_quaternionAlgEquiv_matrix_iff_forall_place_completion
    (hF : IsFunctionField k F) (a b : Fˣ) :
    Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
      ∀ P : Place k F, Nonempty (ℍ[P.Completion, P.completionEmbedding (a : F),
        P.completionEmbedding (b : F)] ≃ₐ[P.Completion]
          Matrix (Fin 2) (Fin 2) P.Completion) := by
  rw [TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq,
    exists_sq_sub_mul_sq_iff_forall_place_completion hF (Invertible.ne_zero (2 : F))]
  refine forall_congr' fun P ↦ ?_
  have h := (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
    (Units.map P.completionEmbedding.toRingHom.toMonoidHom a)
    (Units.map P.completionEmbedding.toRingHom.toMonoidHom b)).symm
  have ha : ((Units.map P.completionEmbedding.toRingHom.toMonoidHom a : P.Completionˣ) :
      P.Completion) = P.completionEmbedding (a : F) := by simp
  have hb : ((Units.map P.completionEmbedding.toRingHom.toMonoidHom b : P.Completionˣ) :
      P.Completion) = P.completionEmbedding (b : F) := by simp
  rwa [ha, hb] at h

private theorem not_anisotropic_weightedSumSquares_smul {K : Type*} [Field K] {n : ℕ}
    {c : K} (hc : c ≠ 0) (w : Fin n → K) :
    ¬ (weightedSumSquares K (fun i ↦ c * w i)).Anisotropic ↔
      ¬ (weightedSumSquares K w).Anisotropic := by
  have hscale (v : Fin n → K) :
      weightedSumSquares K (fun i ↦ c * w i) v = c * weightedSumSquares K w v := by
    simp only [weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [not_anisotropic_iff_exists, hscale, mul_eq_zero, hc, false_or]

private theorem not_anisotropic_ternary_iff_exists_sq_sub_mul_sq {K : Type*} [Field K]
    [Invertible (2 : K)] (w : Fin 3 → Kˣ) :
    ¬ (presentedForm ⟨3, w⟩).Anisotropic ↔
      ∃ x y : K, (-((w 0)⁻¹ * w 2) : Kˣ) = x ^ 2 - (-((w 0)⁻¹ * w 1) : Kˣ) * y ^ 2 := by
  let a : Kˣ := -((w 0)⁻¹ * w 1)
  let b : Kˣ := -((w 0)⁻¹ * w 2)
  have hvec : (fun i : Fin 3 ↦ (((w 0)⁻¹ : Kˣ) : K) * (w i : K)) =
      ![1, -(a : K), -(b : K)] := by
    ext i; fin_cases i <;> simp [a, b]
  rw [presentedForm_eq_weightedSumSquares_coe,
    ← not_anisotropic_weightedSumSquares_smul (w 0)⁻¹.ne_zero, hvec,
    ← TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_weightedSumSquares,
    TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq a b]

private theorem not_anisotropic_rank_three_of_forall_place_completion (hF : IsFunctionField k F)
    (p : RegularFormPresentation F) (hp : p.1 = 3)
    (hloc : ∀ P : Place k F, ¬ (RegularFormClass.baseChange P.Completion
      (Quotient.mk (regularFormSetoid F) p)).Anisotropic) :
    ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp; subst hp
  rw [not_anisotropic_ternary_iff_exists_sq_sub_mul_sq,
    exists_sq_sub_mul_sq_iff_forall_place_completion hF (Invertible.ne_zero (2 : F))]
  intro P
  have hP := hloc P
  rw [RegularFormClass.baseChange_mk, RegularFormClass.anisotropic_mk,
    baseChange_completion_eq P w, not_anisotropic_ternary_iff_exists_sq_sub_mul_sq] at hP
  simpa [map_neg, map_mul, map_inv₀] using hP

private theorem not_anisotropic_rank_four_of_isSquare_prod (hF : IsFunctionField k F)
    (p : RegularFormPresentation F) (hp : p.1 = 4) (hsq : IsSquare (∏ i, p.2 i))
    (hloc : ∀ P : Place k F, ¬ (RegularFormClass.baseChange P.Completion
      (Quotient.mk (regularFormSetoid F) p)).Anisotropic) :
    ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp; subst hp
  let q : RegularFormPresentation F := ⟨3, fun i ↦ w i.succ⟩
  refine (presentedForm_tail_isRepresentedBy w).not_anisotropic
    (not_anisotropic_rank_three_of_forall_place_completion hF q rfl fun P ↦ ?_)
  have hP := hloc P
  rw [RegularFormClass.baseChange_mk, RegularFormClass.anisotropic_mk] at hP ⊢
  let wP : Fin 4 → P.Completionˣ :=
    fun i ↦ Units.map P.completionEmbedding.toRingHom.toMonoidHom (w i)
  have hqP : RegularFormPresentation.baseChange P.Completion q = ⟨3, fun i ↦ wP i.succ⟩ :=
    baseChange_completion_eq P (fun i : Fin 3 ↦ w i.succ)
  have hpP : RegularFormPresentation.baseChange P.Completion ⟨4, w⟩ = ⟨4, wP⟩ :=
    baseChange_completion_eq P w
  have hdisc : RegularFormClass.discr (formClass (presentedForm ⟨4, wP⟩)
      (nondegenerate_presentedForm _)) = 0 := by
    rw [formClass_presentedForm, ← hpP, ← RegularFormClass.baseChange_mk,
      RegularFormClass.discr_baseChange, RegularFormClass.discr_mk,
      (squareClass_eq_zero_iff _).mpr hsq, map_zero]
  rw [hqP]
  rw [hpP] at hP
  exact QuadraticMap.Nondegenerate.not_anisotropic_of_isRepresentedBy_of_finrank_ge_three
    (nondegenerate_presentedForm ⟨4, wP⟩) (presentedForm_tail_isRepresentedBy wP)
    (by simp) (by simp) hdisc hP

private theorem not_anisotropic_rank_four_of_forall_place_completion (hF : IsFunctionField k F)
    (p : RegularFormPresentation F) (hp : p.1 = 4)
    (hloc : ∀ P : Place k F, ¬ (RegularFormClass.baseChange P.Completion
      (Quotient.mk (regularFormSetoid F) p)).Anisotropic) :
    ¬ (presentedForm p).Anisotropic := by
  by_cases hsq : IsSquare (∏ i, p.2 i)
  · exact not_anisotropic_rank_four_of_isSquare_prod hF p hp hsq hloc
  set d : Fˣ := ∏ i, p.2 i
  have hd_nsq : ¬ IsSquare (d : F) := by rwa [Units.isSquare_coe_iff]
  have : Fact (¬ IsSquare (d : F)) := ⟨hd_nsq⟩
  let E := QuadraticAlgebra F (d : F) 0
  have : Algebra.IsQuadraticExtension F E := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by
    rw [QuadraticAlgebra.finrank_eq_two]; omega)
  have hE : IsFunctionField k E := hF.finite_extension
  let _ : Invertible (2 : E) :=
    (Invertible.map (algebraMap F E) 2).copy 2 (map_ofNat _ _).symm
  have hs : (QuadraticAlgebra.omega : E) * QuadraticAlgebra.omega = algebraMap F E (d : F) := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  let pE : RegularFormPresentation E := RegularFormPresentation.baseChange E p
  have hsqE : IsSquare (∏ i, pE.2 i) := by
    rw [RegularFormPresentation.prod_baseChange, ← Units.isSquare_coe_iff]
    exact ⟨QuadraticAlgebra.omega, by simpa [d] using hs.symm⟩
  have hlocE : ∀ Q : Place k E, ¬ (RegularFormClass.baseChange Q.Completion
      (Quotient.mk (regularFormSetoid E) pE)).Anisotropic := by
    intro Q
    let P : Place k F := Q.restrict k F
    have hP := hloc P
    rw [RegularFormClass.baseChange_mk, RegularFormClass.anisotropic_mk,
      not_anisotropic_iff_exists] at hP ⊢
    obtain ⟨v, hv_ne, hv0⟩ := hP
    let φ : P.Completion →+* Q.Completion := P.completionExtension Q rfl
    have hfst : (RegularFormPresentation.baseChange Q.Completion pE).1 =
        (RegularFormPresentation.baseChange P.Completion p).1 := by simp [pE]
    refine ⟨fun i ↦ φ (v (Fin.cast hfst i)),
      fun hw0 ↦ hv_ne (funext fun j ↦ φ.injective ?_), ?_⟩
    · have hj := congrFun hw0 (Fin.cast hfst.symm j)
      simpa using hj
    · have h0 : φ (presentedForm (RegularFormPresentation.baseChange P.Completion p) v) = 0 := by
        rw [hv0, map_zero]
      rw [presentedForm_apply, map_sum] at h0
      rw [presentedForm_apply, ← h0]
      refine Fintype.sum_equiv (finCongr hfst) _ _ fun i ↦ ?_
      simp only [pE, RegularFormPresentation.baseChange_apply, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, algebraMap_fieldCompletion_eq,
        map_mul, finCongr_apply, φ]
      congr 1
      change Q.completionEmbedding (algebraMap F E _) =
        P.completionExtension Q rfl (P.completionEmbedding _)
      rw [P.completionExtension_completionEmbedding Q rfl]
      exact congrArg (fun j ↦ Q.completionEmbedding (algebraMap F E (p.2 j : F))) (Fin.ext rfl)
  have hisoE : ¬ ((presentedForm p).baseChange E).Anisotropic := by
    have hE' :=
      not_anisotropic_rank_four_of_isSquare_prod hE pE (by simpa [pE] using hp) hsqE hlocE
    exact (QuadraticMap.Equivalent.anisotropic_iff
      ⟨presentedFormBaseChange (L := E) p⟩).not.mpr hE'
  exact QuadraticForm.not_anisotropic_of_not_anisotropic_baseChange_quaternary (presentedForm p)
    (nondegenerate_presentedForm p) (by simpa [Module.finrank_fin_fun] using hp) d
    (by rw [formClass_presentedForm, RegularFormClass.discr_mk]) hsq QuadraticAlgebra.omega hs hisoE

end QuaternionAndLowRank

/-! ### 3. Full $n$-Variable Strong Hasse–Minkowski Theorem -/

section StrongHasseMinkowski

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] [Invertible (2 : F)]

/-- **Strong Hasse–Minkowski Theorem** (`RegularFormClass` form): over a global function field
`F / k` (`2` invertible), a regular form class is isotropic iff it is isotropic over `P.Completion`
at every place `P : Place k F`. -/
theorem not_anisotropic_regularFormClass_iff_forall_place_completion (hF : IsFunctionField k F)
    (c : RegularFormClass F) :
    ¬ c.Anisotropic ↔ ∀ P : Place k F, ¬ (c.baseChange P.Completion).Anisotropic := by
  refine ⟨fun hc P ↦ ?_, fun hloc ↦ ?_⟩
  · induction c using Quotient.inductionOn with
    | h p =>
      rw [RegularFormClass.anisotropic_mk] at hc
      rw [RegularFormClass.baseChange_mk, RegularFormClass.anisotropic_mk]
      exact ((QuadraticMap.Equivalent.anisotropic_iff
        ⟨presentedFormBaseChange (L := P.Completion) p⟩).not).mp
        (QuadraticForm.not_anisotropic_baseChange hc)
  · by_cases hle1 : c.rank ≤ 1
    · obtain ⟨P⟩ := Place.nonempty hF
      exact absurd (RegularFormClass.anisotropic_of_rank_le_one
        (by simpa [RegularFormClass.rank_baseChange] using hle1)) (hloc P)
    by_cases h2 : c.rank = 2
    · rw [RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two h2]
      obtain ⟨u, hu⟩ : ∃ u : Fˣ, squareClass u = c.discr :=
        ⟨_, squareClass_toMul_out c.discr⟩
      rw [← hu, squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff,
        isSquare_iff_forall_place_completion hF (Invertible.ne_zero (2 : F))]
      intro P
      have hP := (RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two
        (by rw [RegularFormClass.rank_baseChange, h2])).mp (hloc P)
      rw [RegularFormClass.discr_baseChange, ← hu, RingHom.squareClassMap_apply,
        squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff] at hP
      simpa [algebraMap_fieldCompletion_eq] using hP
    by_cases h3 : c.rank = 3
    · induction c using Quotient.inductionOn with
      | h p =>
        rw [RegularFormClass.rank_mk] at h3
        rw [RegularFormClass.anisotropic_mk]
        exact not_anisotropic_rank_three_of_forall_place_completion hF p h3 hloc
    by_cases h4 : c.rank = 4
    · induction c using Quotient.inductionOn with
      | h p =>
        rw [RegularFormClass.rank_mk] at h4
        rw [RegularFormClass.anisotropic_mk]
        exact not_anisotropic_rank_four_of_forall_place_completion hF p h4 hloc
    exact not_anisotropic_regularFormClass_of_five_le_rank hF (by omega)

/-- Contrapositive form of Strong Hasse–Minkowski: a regular form class over a global function
field `F / k` (`2` invertible) is anisotropic iff it is anisotropic over `P.Completion` for some
place `P : Place k F`. -/
theorem anisotropic_regularFormClass_iff_exists_place_completion (hF : IsFunctionField k F)
    (c : RegularFormClass F) :
    c.Anisotropic ↔ ∃ P : Place k F, (c.baseChange P.Completion).Anisotropic := by
  rw [← not_iff_not, not_exists]
  exact not_anisotropic_regularFormClass_iff_forall_place_completion hF c

/-- **Strong Hasse–Minkowski Theorem** (diagonal unit-weights form): a regular diagonal quadratic
form `weightedSumSquares F (fun i ↦ (w i : F))` is isotropic over `F` iff it is isotropic over
`P.Completion` at every place `P : Place k F`. -/
theorem not_anisotropic_weightedSumSquares_units_iff_forall_place_completion
    (hF : IsFunctionField k F) {n : ℕ} (w : Fin n → Fˣ) :
    ¬ (weightedSumSquares F (fun i ↦ (w i : F))).Anisotropic ↔
      ∀ P : Place k F,
        ¬ (weightedSumSquares P.Completion
            (fun i ↦ P.completionEmbedding (w i : F))).Anisotropic := by
  have h := not_anisotropic_regularFormClass_iff_forall_place_completion hF
    (Quotient.mk (regularFormSetoid F) ⟨n, w⟩)
  rw [RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe] at h
  rw [h]
  refine forall_congr' fun P ↦ ?_
  rw [RegularFormClass.baseChange_mk, baseChange_completion_eq P w,
    RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe]
  simp

/-- **Strong Hasse–Minkowski Theorem** (diagonal nonzero-weights form): a diagonal quadratic form
`weightedSumSquares F a` with `∀ i, a i ≠ 0` is isotropic over `F` iff it is isotropic over
`P.Completion` at every place `P : Place k F`. -/
theorem not_anisotropic_weightedSumSquares_iff_forall_place_completion
    (hF : IsFunctionField k F) {n : ℕ} {a : Fin n → F} (ha : ∀ i, a i ≠ 0) :
    ¬ (weightedSumSquares F a).Anisotropic ↔
      ∀ P : Place k F,
        ¬ (weightedSumSquares P.Completion (fun i ↦ P.completionEmbedding (a i))).Anisotropic :=
  not_anisotropic_weightedSumSquares_units_iff_forall_place_completion hF
    (fun i ↦ Units.mk0 (a i) (ha i))

/-- **Strong Hasse–Minkowski Theorem** (coordinate-free `QuadraticForm` form): a nondegenerate
quadratic form `Q` on a finite-dimensional `F`-vector space `V` is isotropic over `F` iff its
scalar extension `Q.baseChange P.Completion` is isotropic at every place `P : Place k F`. -/
theorem not_anisotropic_quadraticForm_iff_forall_place_completion (hF : IsFunctionField k F)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : Q.Nondegenerate) :
    ¬ Q.Anisotropic ↔ ∀ P : Place k F, ¬ (Q.baseChange P.Completion).Anisotropic := by
  rw [← QuadraticForm.anisotropic_formClass Q hQ,
    not_anisotropic_regularFormClass_iff_forall_place_completion hF]
  refine forall_congr' fun P ↦ ?_
  rw [← QuadraticForm.formClass_baseChange Q hQ, QuadraticForm.anisotropic_formClass]

/-- Contrapositive coordinate-free Strong Hasse–Minkowski: a nondegenerate quadratic form `Q` is
anisotropic over `F` iff `Q.baseChange P.Completion` is anisotropic at some place `P`. -/
theorem anisotropic_quadraticForm_iff_exists_place_completion (hF : IsFunctionField k F)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : Q.Nondegenerate) :
    Q.Anisotropic ↔ ∃ P : Place k F, (Q.baseChange P.Completion).Anisotropic := by
  rw [← not_iff_not, not_exists]
  exact not_anisotropic_quadraticForm_iff_forall_place_completion hF Q hQ

end StrongHasseMinkowski

/-! ### 4. Weak Hasse–Minkowski, Witt Ring Injectivity, and Global Anisotropic Rank -/

section WittGlobalToLocal

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [Invertible (2 : F)]

/-- The **global-to-local Witt ring homomorphism** `W(F) →+* ∏_P W(F_P)` sending each Witt class
to its family of scalar extensions at all places `P : Place k F`. -/
def wittGlobalToLocal : WittRing F →+* ∀ P : Place k F, WittRing P.Completion :=
  RingHom.pi fun _ ↦ WittRing.baseChange

/-- Definitional unfolding of `wittGlobalToLocal`. -/
theorem wittGlobalToLocal_def :
    wittGlobalToLocal k F = RingHom.pi fun _ : Place k F ↦ WittRing.baseChange := rfl

/-- Evaluation of `wittGlobalToLocal` at a place `P : Place k F`. -/
@[simp, grind =]
theorem wittGlobalToLocal_apply (x : WittRing F) (P : Place k F) :
    wittGlobalToLocal k F x P = WittRing.baseChange x := rfl

end WittGlobalToLocal

section AnisotropicRankBaseChange

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Invertible (2 : F)]

/-- Extending scalars to a completion `P.Completion` cannot increase the anisotropic rank. -/
theorem anisotropicPart_rank_baseChange_le (P : Place k F) (c : RegularFormClass F) :
    (c.baseChange P.Completion).anisotropicPart.rank ≤ c.anisotropicPart.rank := by
  have hle := RegularFormClass.wittIndex_le_wittIndex_baseChange (L := P.Completion) c
  have h1 := RegularFormClass.rank_eq_two_mul_wittIndex_add c
  have h2 := RegularFormClass.rank_eq_two_mul_wittIndex_add (c.baseChange P.Completion)
  rw [RegularFormClass.rank_baseChange] at h2
  omega

end AnisotropicRankBaseChange

section WeakHasseMinkowski

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] [Invertible (2 : F)]

/-- **Local-Global Unit Representation Principle**: a nondegenerate quadratic form `Q` over a
global function field `F / k` (`2` invertible) represents `u : Fˣ` iff `Q.baseChange P.Completion`
represents `u` at every place `P : Place k F`. -/
theorem mem_unitValueSet_iff_forall_place_completion (hF : IsFunctionField k F)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (hQ : Q.Nondegenerate) (u : Fˣ) :
    u ∈ Q.unitValueSet ↔
      ∀ P : Place k F,
        Units.map P.completionEmbedding.toMonoidHom u ∈
          (Q.baseChange P.Completion).unitValueSet := by
  rw [QuadraticForm.mem_unitValueSet_iff_not_anisotropic_mk_rankOne_add Q hQ u,
    not_anisotropic_regularFormClass_iff_forall_place_completion hF]
  refine forall_congr' fun P ↦ ?_
  rw [QuadraticForm.mem_unitValueSet_iff_not_anisotropic_mk_rankOne_add
      (Q.baseChange P.Completion) (QuadraticForm.Nondegenerate.baseChange hQ),
    QuadraticForm.formClass_baseChange Q hQ, RegularFormClass.baseChange_add,
    RegularFormClass.baseChange_mk]
  have hline : RegularFormPresentation.baseChange P.Completion ⟨1, fun _ ↦ -u⟩ =
      ⟨1, fun _ ↦ -Units.map P.completionEmbedding.toMonoidHom u⟩ :=
    RegularFormPresentation.ext (RegularFormPresentation.fst_baseChange _ _) fun _ ↦
      Units.ext (by simp [algebraMap_fieldCompletion_eq])
  rw [hline]

/-- **Local-Global Unit Representation Principle** (diagonal `weightedSumSquares` form). -/
theorem exists_weightedSumSquares_eq_iff_forall_place_completion (hF : IsFunctionField k F)
    {n : ℕ} (w : Fin n → Fˣ) (u : Fˣ) :
    (∃ x : Fin n → F, weightedSumSquares F (fun i ↦ (w i : F)) x = (u : F)) ↔
      ∀ P : Place k F, ∃ x : Fin n → P.Completion,
        weightedSumSquares P.Completion (fun i ↦ P.completionEmbedding (w i : F)) x =
          P.completionEmbedding (u : F) := by
  have h := mem_unitValueSet_iff_forall_place_completion hF (presentedForm ⟨n, w⟩)
    (nondegenerate_presentedForm _) u
  rw [mem_unitValueSet, represents_iff, Set.mem_range, presentedForm_eq_weightedSumSquares_coe] at h
  rw [h]
  refine forall_congr' fun P ↦ ?_
  have heq : (QuadraticForm.baseChange P.Completion
      (weightedSumSquares F (fun i ↦ (w i : F)))).Equivalent
      (weightedSumSquares P.Completion (fun i ↦ P.completionEmbedding (w i : F))) := by
    have h1 : (QuadraticForm.baseChange P.Completion
        (weightedSumSquares F (fun i ↦ (w i : F)))).Equivalent
        (weightedSumSquares P.Completion (fun i ↦ algebraMap F P.Completion (w i : F))) :=
      ⟨QuadraticForm.baseChangeWeightedSumSquares (A := P.Completion) (fun i ↦ (w i : F))⟩
    simpa [algebraMap_fieldCompletion_eq] using h1
  rw [heq.unitValueSet_eq, mem_unitValueSet, represents_iff, Set.mem_range]
  simp

/-- **Witt Ring Local-Global Injectivity**: for any global function field `F / k` (`2` invertible),
the global-to-local Witt ring homomorphism `wittGlobalToLocal k F : W(F) →+* ∏_P W(F_P)` is
injective. -/
theorem wittGlobalToLocal_injective (hF : IsFunctionField k F) :
    Function.Injective (wittGlobalToLocal k F) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := wittClass_surjective x
  rw [wittClass_eq_zero_iff]
  by_contra hne
  have hloc :
      ∀ P : Place k F, (c.anisotropicPart.baseChange P.Completion).anisotropicPart = 0 := by
    intro P
    have hP := congrFun hx P
    rw [wittGlobalToLocal_apply, Pi.zero_apply, ← wittClass_anisotropicPart c,
      WittRing.baseChange_wittClass, wittClass_eq_zero_iff] at hP
    exact hP
  obtain ⟨P, hPani⟩ := (anisotropic_regularFormClass_iff_exists_place_completion hF
    c.anisotropicPart).mp (RegularFormClass.anisotropic_anisotropicPart c)
  have hP0 : c.anisotropicPart.baseChange P.Completion = 0 := by
    rw [← RegularFormClass.anisotropicPart_eq_self hPani, hloc P]
  have hrank0 : c.anisotropicPart.rank = 0 := by
    rw [← RegularFormClass.rank_baseChange P.Completion, hP0, RegularFormClass.rank_zero]
  exact hne (RegularFormClass.rank_eq_zero_iff.mp hrank0)

/-- A regular form class over `F` is hyperbolic (`anisotropicPart = 0`) iff it is hyperbolic over
`P.Completion` at every place `P : Place k F`. -/
theorem anisotropicPart_eq_zero_iff_forall_place_completion (hF : IsFunctionField k F)
    (c : RegularFormClass F) :
    c.anisotropicPart = 0 ↔
      ∀ P : Place k F, (c.baseChange P.Completion).anisotropicPart = 0 := by
  rw [← wittClass_eq_zero_iff, ← (wittGlobalToLocal_injective hF).eq_iff, map_zero, funext_iff]
  refine forall_congr' fun P ↦ ?_
  rw [wittGlobalToLocal_apply, Pi.zero_apply, WittRing.baseChange_wittClass, wittClass_eq_zero_iff]

/-- A regular form class has trivial Witt class iff its scalar extension has trivial Witt class at
every place `P : Place k F`. -/
theorem wittClass_eq_zero_iff_forall_place_completion (hF : IsFunctionField k F)
    (c : RegularFormClass F) :
    wittClass c = 0 ↔ ∀ P : Place k F, wittClass (c.baseChange P.Completion) = 0 := by
  simp only [wittClass_eq_zero_iff]
  exact anisotropicPart_eq_zero_iff_forall_place_completion hF c

/-- **Local-Global Hyperbolicity**: a regular form class over `F` equals `m • hyperbolicClass F`
iff its scalar extension equals `m • hyperbolicClass P.Completion` at every place `P`. -/
theorem eq_nsmul_hyperbolicClass_iff_forall_place_completion (hF : IsFunctionField k F)
    (c : RegularFormClass F) (m : ℕ) :
    c = m • hyperbolicClass F ↔
      ∀ P : Place k F, c.baseChange P.Completion = m • hyperbolicClass P.Completion := by
  refine ⟨fun h P ↦ by
    rw [h, RegularFormClass.baseChange_nsmul, RegularFormClass.baseChange_hyperbolicClass],
    fun hloc ↦ ?_⟩
  obtain ⟨P₀⟩ := Place.nonempty hF
  have hrank : c.rank = 2 * m := by
    have := congrArg RegularFormClass.rank (hloc P₀)
    rw [RegularFormClass.rank_baseChange, RegularFormClass.rank_nsmul, rank_hyperbolicClass] at this
    omega
  have hani0 : c.anisotropicPart = 0 :=
    (anisotropicPart_eq_zero_iff_forall_place_completion hF c).mpr fun P ↦ by
      rw [← wittClass_eq_zero_iff, hloc P, map_nsmul, wittClass_hyperbolicClass, smul_zero]
  have hwitt : c.wittIndex = m := by
    have h := RegularFormClass.rank_eq_two_mul_wittIndex_add c
    rw [hani0, RegularFormClass.rank_zero, add_zero, hrank] at h
    omega
  rw [RegularFormClass.wittDecomposition c, hwitt, hani0, add_zero]

/-- **Global Invariant Criterion for Hyperbolicity**: over a global function field `F / k` (`2`
invertible), `c = m • hyperbolicClass F` iff `c.rank = 2 * m`, `c.signedDiscr = 0`, and
`placeLocalHasse hF P c = 1` for every place `P : Place k F`. -/
theorem eq_nsmul_hyperbolicClass_iff_rank_and_signedDiscr_and_placeLocalHasse
    (hF : IsFunctionField k F) (c : RegularFormClass F) (m : ℕ) :
    c = m • hyperbolicClass F ↔
      c.rank = 2 * m ∧ c.signedDiscr = 0 ∧ ∀ P : Place k F, placeLocalHasse hF P c = 1 := by
  rw [eq_nsmul_hyperbolicClass_iff_forall_place_completion hF c m]
  refine ⟨fun hloc ↦ ?_, fun ⟨hrank, hsd, hhasse⟩ P ↦ ?_⟩
  · obtain ⟨P₀⟩ := Place.nonempty hF
    have hrank : c.rank = 2 * m := by
      have := congrArg RegularFormClass.rank (hloc P₀)
      rw [RegularFormClass.rank_baseChange, RegularFormClass.rank_nsmul,
        rank_hyperbolicClass] at this
      omega
    have hc : c = m • hyperbolicClass F :=
      (eq_nsmul_hyperbolicClass_iff_forall_place_completion hF c m).mpr hloc
    refine ⟨hrank, ?_, fun P ↦ ?_⟩
    · rw [hc, ← add_zero (m • hyperbolicClass F),
        RegularFormClass.signedDiscr_nsmul_hyperbolicClass_add, RegularFormClass.signedDiscr_zero]
    · have : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
      have h2P := isUnit_two_completion_integers P (Invertible.ne_zero (2 : F))
      rw [placeLocalHasse_eq_localHasse hF P c, hloc P,
        RegularFormClass.localHasse_nsmul_hyperbolicClass,
        hilbertSymbol_neg_one_neg_one_of_isUnit_two h2P, one_pow]
  · have : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
    have h2P := isUnit_two_completion_integers P (Invertible.ne_zero (2 : F))
    have hani0 : (c.baseChange P.Completion).anisotropicPart.rank = 0 := by
      rw [RegularFormClass.anisotropicPart_rank_eq_zero_iff_of_isUnit_two h2P]
      refine ⟨⟨m, by rw [RegularFormClass.rank_baseChange, hrank]; omega⟩,
        by rw [RegularFormClass.signedDiscr_baseChange, hsd, map_zero],
        by rw [← placeLocalHasse_eq_localHasse hF P c, hhasse P]⟩
    have hani : (c.baseChange P.Completion).anisotropicPart = 0 :=
      RegularFormClass.rank_eq_zero_iff.mp hani0
    have hwitt : (c.baseChange P.Completion).wittIndex = m := by
      have h := RegularFormClass.rank_eq_two_mul_wittIndex_add (c.baseChange P.Completion)
      rw [RegularFormClass.rank_baseChange, hrank, hani0, add_zero] at h
      omega
    rw [RegularFormClass.wittDecomposition (c.baseChange P.Completion), hwitt, hani, add_zero]

/-- **Weak Hasse–Minkowski Theorem** (`RegularFormClass` form): two regular form classes over a
global function field `F / k` (`2` invertible) are equal iff their scalar extensions to
`P.Completion` are equal at every place `P : Place k F`. -/
theorem regularFormClass_eq_iff_forall_place_completion (hF : IsFunctionField k F)
    (c₁ c₂ : RegularFormClass F) :
    c₁ = c₂ ↔
      ∀ P : Place k F, c₁.baseChange P.Completion = c₂.baseChange P.Completion := by
  refine ⟨fun h P ↦ h ▸ rfl, fun hloc ↦ ?_⟩
  obtain ⟨P₀⟩ := Place.nonempty hF
  have hrank : c₁.rank = c₂.rank := by
    have := congrArg RegularFormClass.rank (hloc P₀)
    simpa [RegularFormClass.rank_baseChange] using this
  have hwitt : wittClass c₁ = wittClass c₂ :=
    wittGlobalToLocal_injective hF <| funext fun P ↦ by
      rw [wittGlobalToLocal_apply, wittGlobalToLocal_apply, WittRing.baseChange_wittClass,
        WittRing.baseChange_wittClass, hloc P]
  have hani : c₁.anisotropicPart = c₂.anisotropicPart :=
    wittClass_eq_iff_anisotropicPart_eq.mp hwitt
  have hind : c₁.wittIndex = c₂.wittIndex := by
    have h1 := RegularFormClass.rank_eq_two_mul_wittIndex_add c₁
    have h2 := RegularFormClass.rank_eq_two_mul_wittIndex_add c₂
    rw [hrank, hani] at h1
    omega
  rw [RegularFormClass.wittDecomposition c₁, RegularFormClass.wittDecomposition c₂, hind, hani]

/-- **Weak Hasse–Minkowski Theorem** (coordinate-free `QuadraticForm` form): two nondegenerate
quadratic forms over a global function field `F / k` (`2` invertible) are isometric iff their
scalar extensions to `P.Completion` are isometric at every place `P : Place k F`. -/
theorem equivalent_iff_forall_place_completion (hF : IsFunctionField k F)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    (Q₁ : QuadraticForm F V₁) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : QuadraticForm F V₂) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      ∀ P : Place k F,
        (Q₁.baseChange P.Completion).Equivalent (Q₂.baseChange P.Completion) := by
  rw [← formClass_eq_iff Q₁ hQ₁ Q₂ hQ₂,
    regularFormClass_eq_iff_forall_place_completion hF]
  refine forall_congr' fun P ↦ ?_
  rw [← formClass_eq_iff _ (QuadraticForm.Nondegenerate.baseChange hQ₁) _
      (QuadraticForm.Nondegenerate.baseChange hQ₂),
    QuadraticForm.formClass_baseChange Q₁ hQ₁, QuadraticForm.formClass_baseChange Q₂ hQ₂]

/-- **Global Invariant Classification**: two regular form classes over a global function field
`F / k` (`2` invertible) are equal iff they have equal rank, equal signed discriminant, and equal
local Hasse invariant `placeLocalHasse hF P` at every place `P : Place k F`. -/
theorem regularFormClass_eq_iff_rank_and_signedDiscr_and_placeLocalHasse
    (hF : IsFunctionField k F) (c₁ c₂ : RegularFormClass F) :
    c₁ = c₂ ↔
      c₁.rank = c₂.rank ∧ c₁.signedDiscr = c₂.signedDiscr ∧
        ∀ P : Place k F, placeLocalHasse hF P c₁ = placeLocalHasse hF P c₂ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, fun _ ↦ rfl⟩, fun ⟨hrank, hsd, hhasse⟩ ↦ ?_⟩
  refine (regularFormClass_eq_iff_forall_place_completion hF c₁ c₂).mpr fun P ↦ ?_
  have : IsNonarchimedeanLocalField P.Completion := isNonarchimedeanLocalField_completion hF P
  rw [RegularFormClass.eq_iff_rank_eq_and_signedDiscr_eq_and_localHasse_eq]
  refine ⟨by rw [RegularFormClass.rank_baseChange, RegularFormClass.rank_baseChange, hrank],
    by rw [RegularFormClass.signedDiscr_baseChange, RegularFormClass.signedDiscr_baseChange, hsd],
    by rw [← placeLocalHasse_eq_localHasse hF P c₁, ← placeLocalHasse_eq_localHasse hF P c₂,
      hhasse P]⟩

/-- **Global Anisotropic-Rank Realization**: for every regular form class `c` over a global
function field `F / k` (`2` invertible), there is a place `P : Place k F` at which the local
anisotropic rank equals the global anisotropic rank. -/
theorem exists_place_anisotropicPart_rank_baseChange_eq (hF : IsFunctionField k F)
    (c : RegularFormClass F) :
    ∃ P : Place k F,
      (c.baseChange P.Completion).anisotropicPart.rank = c.anisotropicPart.rank := by
  obtain ⟨P, hPani⟩ := (anisotropic_regularFormClass_iff_exists_place_completion hF
    c.anisotropicPart).mp (RegularFormClass.anisotropic_anisotropicPart c)
  refine ⟨P, ?_⟩
  rw [RegularFormClass.anisotropicPart_baseChange (L := P.Completion) c hPani,
    RegularFormClass.rank_baseChange]

/-- **Global Witt-Index Realization**: for every regular form class `c` over a global function
field `F / k` (`2` invertible), there is a place `P : Place k F` at which the local Witt index
equals the global Witt index. -/
theorem exists_place_wittIndex_baseChange_eq (hF : IsFunctionField k F) (c : RegularFormClass F) :
    ∃ P : Place k F, (c.baseChange P.Completion).wittIndex = c.wittIndex := by
  obtain ⟨P, hPani⟩ := (anisotropic_regularFormClass_iff_exists_place_completion hF
    c.anisotropicPart).mp (RegularFormClass.anisotropic_anisotropicPart c)
  exact ⟨P, (RegularFormClass.wittIndex_baseChange_eq_iff (L := P.Completion) c).mpr hPani⟩

end WeakHasseMinkowski

/-! ### 5. Concrete `[Nontrivial]` Non-Vacuity Witnesses over `RatFunc (ZMod 3)` -/

section Witnesses

private theorem two_ne_zero_ratFunc_zmod_three : (2 : RatFunc (ZMod 3)) ≠ 0 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  intro h
  rw [← map_ofNat (algebraMap (ZMod 3) (RatFunc (ZMod 3))) 2,
    ← map_zero (algebraMap (ZMod 3) (RatFunc (ZMod 3)))] at h
  exact h2 ((algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective h)

/-- Positive witness over `RatFunc (ZMod 3)`: the ternary unit form `⟨1, 1, 1⟩` is globally
isotropic (`1² + 1² + 1² = 0` in characteristic `3`) and locally isotropic at every place. -/
theorem not_anisotropic_sumThreeSquares_ratFunc_zmod_three :
    ¬ (weightedSumSquares (RatFunc (ZMod 3))
        (fun _ : Fin 3 ↦ (1 : RatFunc (ZMod 3)))).Anisotropic ∧
      ∀ P : Place (ZMod 3) (RatFunc (ZMod 3)),
        ¬ (weightedSumSquares P.Completion
            (fun _ : Fin 3 ↦ P.completionEmbedding (1 : RatFunc (ZMod 3)))).Anisotropic := by
  let _ : Invertible (2 : RatFunc (ZMod 3)) := invertibleOfNonzero two_ne_zero_ratFunc_zmod_three
  have hglob : ¬ (weightedSumSquares (RatFunc (ZMod 3))
      (fun _ : Fin 3 ↦ (1 : RatFunc (ZMod 3)))).Anisotropic := by
    rw [not_anisotropic_iff_exists]
    refine ⟨fun _ ↦ (1 : RatFunc (ZMod 3)), fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    rw [weightedSumSquares_apply]
    have h3 : (3 : RatFunc (ZMod 3)) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 3) (RatFunc (ZMod 3))) 3]
      simp [show (3 : ZMod 3) = 0 by decide]
    simpa [Fin.sum_univ_three, show (1 : RatFunc (ZMod 3)) + 1 + 1 = 3 by ring] using h3
  exact ⟨hglob, (not_anisotropic_weightedSumSquares_iff_forall_place_completion
    (IsFunctionField.ratFunc (ZMod 3)) (fun _ : Fin 3 ↦ one_ne_zero)).mp hglob⟩

/-- Negative witness over `RatFunc (ZMod 3)`: the binary form `⟨1, 1⟩` is locally anisotropic at
`Place.infty (ZMod 3)` (since `-1` is not a square in `𝔽₃`) and therefore globally
anisotropic. -/
theorem anisotropic_sumTwoSquares_ratFunc_zmod_three :
    (weightedSumSquares (Place.infty (ZMod 3)).Completion
        (fun _ : Fin 2 ↦ (Place.infty (ZMod 3)).completionEmbedding
          (1 : RatFunc (ZMod 3)))).Anisotropic ∧
      (weightedSumSquares (RatFunc (ZMod 3))
        (fun _ : Fin 2 ↦ (1 : RatFunc (ZMod 3)))).Anisotropic := by
  let _ : Invertible (2 : RatFunc (ZMod 3)) := invertibleOfNonzero two_ne_zero_ratFunc_zmod_three
  let c : RegularFormClass (RatFunc (ZMod 3)) :=
    Quotient.mk (regularFormSetoid _) ⟨2, fun _ ↦ (1 : (RatFunc (ZMod 3))ˣ)⟩
  have hloc_c : (c.baseChange (Place.infty (ZMod 3)).Completion).Anisotropic := by
    by_contra hiso
    have hdiscr := (RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two
      (by simp [c])).mp hiso
    rw [RegularFormClass.discr_baseChange, RegularFormClass.discr_mk, Finset.prod_const_one,
      squareClass_one, map_zero, eq_comm, squareClass_eq_zero_iff, ← Units.isSquare_coe_iff,
      Units.val_neg, Units.val_one, isSquare_neg_one_completion_iff
        (IsFunctionField.ratFunc (ZMod 3)) (Place.infty (ZMod 3))
        two_ne_zero_ratFunc_zmod_three,
      Place.degree_infty, Nat.card_zmod] at hdiscr
    exact absurd hdiscr (by decide)
  have hglob_c : c.Anisotropic :=
    (anisotropic_regularFormClass_iff_exists_place_completion
      (IsFunctionField.ratFunc (ZMod 3)) c).mpr ⟨Place.infty (ZMod 3), hloc_c⟩
  rw [RegularFormClass.baseChange_mk, baseChange_completion_eq (Place.infty (ZMod 3)),
    RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe] at hloc_c
  rw [RegularFormClass.anisotropic_mk, presentedForm_eq_weightedSumSquares_coe] at hglob_c
  exact ⟨by simpa using hloc_c, by simpa using hglob_c⟩

end Witnesses

end TauCeti.FunctionField
