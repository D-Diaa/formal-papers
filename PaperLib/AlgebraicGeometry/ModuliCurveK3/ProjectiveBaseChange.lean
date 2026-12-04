/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

import Mathlib.Data.Finsupp.Encodable

/-!
# Direct base change and zero-flatness ideal sheaf descent for `projectiveSpace`

This module constructs direct affine base change `projectiveSpaceBaseChangeIso` for
`projectiveSpace R n = Proj (⊥ : HomogeneousIdeal R[Z₀, …, Zₙ]).quotientGrading`, identifies
its action on affine charts `D₊(Z_j) ≅ Spec R[Y₀, …, Y_{n-1}]` with `MvPolynomial.map`,
and deduces zero-flatness ideal sheaf descent of closed subschemes of `ℙ^n_A` to a countable
subring `A₀ ⊆ A` when `A` is Noetherian.

## Main declarations

* `AlgebraicGeometry.projectiveSpaceMap`, `AlgebraicGeometry.projectiveSpaceMap_eq_projMap`,
  `AlgebraicGeometry.isPullback_projectiveSpaceMap`,
  `AlgebraicGeometry.projectiveSpaceMap_comp_over`,
  `AlgebraicGeometry.projectiveSpaceBaseChangeIso`,
  `AlgebraicGeometry.projectiveSpaceBaseChangeIso_hom_fst`,
  `AlgebraicGeometry.projectiveSpaceBaseChangeIso_hom_snd`,
  `AlgebraicGeometry.instIsAffineHomProjectiveSpaceMap`,
  `AlgebraicGeometry.projectiveSpaceMap_preimage_basicOpen`: direct affine base change and
  standard chart compatibility for `projectiveSpace`.
* `AlgebraicGeometry.exists_finset_coeffs_of_closedImmersion`,
  `AlgebraicGeometry.countable_subring_of_finset`,
  `AlgebraicGeometry.exists_countable_subring_of_finset_int`,
  `AlgebraicGeometry.isPullback_baseChange_of_closedImmersion`: zero-flatness ideal sheaf descent
  for closed subschemes of `projectiveSpace A N` over a Noetherian ring `A`, with a (Lean with
  standard axioms) nontrivial witness on `ℤ`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open HomogeneousLocalization

namespace AlgebraicGeometry

universe u

section ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev botHomIdeal (K : Type u) [CommRing K] (n : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := ⊥

private noncomputable def botHomIdealMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) : (botHomIdeal R n).quotientGrading →+*ᵍ (botHomIdeal S n).quotientGrading where
  toRingHom := Ideal.Quotient.lift (botHomIdeal R n).toIdeal
    ((Ideal.Quotient.mk (botHomIdeal S n).toIdeal).comp (MvPolynomial.map (algebraMap R S)))
    (fun a ha ↦ by
      have ha0 : a = 0 := ha
      subst ha0
      simp)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hhom : (MvPolynomial.map (algebraMap R S) p).IsHomogeneous d :=
      ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map (algebraMap R S)
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr hhom)

private theorem botHomIdealMap_mk (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (p : MvPolynomial (Fin (n + 1)) R) :
    botHomIdealMap R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal p) =
      Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.map (algebraMap R S) p) := rfl

private theorem botHomIdealMap_algebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (r : R) :
    botHomIdealMap R S n
        (algebraMap R (MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal) r) =
      algebraMap R (MvPolynomial (Fin (n + 1)) S ⧸ (botHomIdeal S n).toIdeal) r := by
  change botHomIdealMap R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)) =
    Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.C (algebraMap R S r))
  rw [botHomIdealMap_mk, MvPolynomial.map_C]

private theorem isBaseChange_botHomIdealMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    IsBaseChange S
      (AlgHom.mk (botHomIdealMap R S n).toRingHom
        (botHomIdealMap_algebraMap R S n)).toLinearMap := by
  let eR := AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)
  let eS := AlgEquiv.quotientBot S (MvPolynomial (Fin (n + 1)) S)
  let eT : TensorProduct R S (MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal) ≃ₗ[S]
      (MvPolynomial (Fin (n + 1)) S ⧸ (botHomIdeal S n).toIdeal) :=
    ((eR.toLinearEquiv.baseChange R S _ _).trans
      (MvPolynomial.scalarRTensorAlgEquiv (R := R) (N := S)
        (σ := Fin (n + 1))).toLinearEquiv).trans eS.symm.toLinearEquiv
  refine IsBaseChange.of_equiv eT fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change eS.symm (MvPolynomial.scalarRTensorAlgEquiv (1 ⊗ₜ[R] eR (Ideal.Quotient.mk ⊥ p))) =
    Ideal.Quotient.mk ⊥ (MvPolynomial.map (algebraMap R S) p)
  have heR : eR (Ideal.Quotient.mk ⊥ p) = p := AlgEquiv.quotientBot_mk p
  rw [heR]
  clear heR
  apply eS.injective
  rw [eS.apply_symm_apply, AlgEquiv.quotientBot_mk]
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C]
    simp [MvPolynomial.scalarRTensorAlgEquiv, AddMonoidAlgebra.scalarTensorEquiv,
      MvPolynomial.C, MvPolynomial.monomial, Algebra.smul_def]
  | add p q hp hq =>
    rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    have hmul : (1 : S) ⊗ₜ[R] (p * MvPolynomial.X j) =
        ((1 : S) ⊗ₜ[R] p) * ((1 : S) ⊗ₜ[R] MvPolynomial.X j) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, map_mul, hp, map_mul, MvPolynomial.map_X]
    congr 1
    simp [MvPolynomial.scalarRTensorAlgEquiv, AddMonoidAlgebra.scalarTensorEquiv,
      MvPolynomial.X, MvPolynomial.monomial]

/-- Canonical base-change morphism `ℙⁿ_S ⟶ ℙⁿ_R` induced by an algebra map `R →+* S`. -/
noncomputable def projectiveSpaceMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) : projectiveSpace S n ⟶ projectiveSpace R n :=
  Proj.map (botHomIdealMap R S n)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (botHomIdeal R n).quotientGrading
      (botHomIdealMap R S n) (botHomIdealMap_algebraMap R S n)
      (isBaseChange_botHomIdealMap R S n))

/-- Any graded ring homomorphism on `(⊥ : HomogeneousIdeal ...).quotientGrading` acting as
`MvPolynomial.map (algebraMap R S)` on cosets induces `projectiveSpaceMap R S n` via
`Proj.map`. -/
theorem projectiveSpaceMap_eq_projMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ)
    (φ : (⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).quotientGrading →+*ᵍ
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)).quotientGrading)
    (hφ : HomogeneousIdeal.irrelevant
        (⊥ : HomogeneousIdeal
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) S)).quotientGrading ≤
      (HomogeneousIdeal.irrelevant
        (⊥ : HomogeneousIdeal
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).quotientGrading).map φ)
    (hmk : ∀ p : MvPolynomial (Fin (n + 1)) R,
      φ (Ideal.Quotient.mk ⊥ p) = Ideal.Quotient.mk ⊥ (MvPolynomial.map (algebraMap R S) p)) :
    projectiveSpaceMap R S n = Proj.map φ hφ := by
  rw [projectiveSpaceMap]
  refine Proj.map_congr (GradedRingHom.ext fun x ↦ ?_) _ hφ
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (botHomIdealMap_mk R S n p).trans (hmk p).symm

/-- Projective `n`-space commutes with arbitrary affine base change `Spec S ⟶ Spec R`. -/
theorem isPullback_projectiveSpaceMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) :
    IsPullback (projectiveSpaceMap R S n) (projectiveSpace S n ↘ Spec (.of S))
      (projectiveSpace R n ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (botHomIdeal R n).quotientGrading
    (botHomIdealMap R S n) (botHomIdealMap_algebraMap R S n)
    (isBaseChange_botHomIdealMap R S n)

/-- The base-change morphism `projectiveSpaceMap R S n` commutes with the structure morphisms to
`Spec S` and `Spec R`. -/
@[simp]
theorem projectiveSpaceMap_comp_over (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) :
    projectiveSpaceMap R S n ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      (projectiveSpace S n ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  (isPullback_projectiveSpaceMap R S n).w

/-- The canonical base-change isomorphism `ℙⁿ_S ≅ ℙⁿ_R ×_{Spec R} Spec S`. -/
noncomputable def projectiveSpaceBaseChangeIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    projectiveSpace S n ≅
      Limits.pullback (projectiveSpace R n ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projectiveSpaceMap R S n).isoPullback

/-- Composing `projectiveSpaceBaseChangeIso R S n` with the first pullback projection recovers
`projectiveSpaceMap R S n`. -/
@[simp]
theorem projectiveSpaceBaseChangeIso_hom_fst (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    (projectiveSpaceBaseChangeIso R S n).hom ≫ Limits.pullback.fst _ _ =
      projectiveSpaceMap R S n :=
  (isPullback_projectiveSpaceMap R S n).isoPullback_hom_fst

/-- Composing `projectiveSpaceBaseChangeIso R S n` with the second pullback projection recovers the
structure morphism `ℙⁿ_S ⟶ Spec S`. -/
@[simp]
theorem projectiveSpaceBaseChangeIso_hom_snd (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    (projectiveSpaceBaseChangeIso R S n).hom ≫ Limits.pullback.snd _ _ =
      (projectiveSpace S n ↘ Spec (.of S)) :=
  (isPullback_projectiveSpaceMap R S n).isoPullback_hom_snd

/-- The base-change map `ℙⁿ_S ⟶ ℙⁿ_R` is an affine morphism. -/
instance instIsAffineHomProjectiveSpaceMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) : IsAffineHom (projectiveSpaceMap R S n) :=
  MorphismProperty.of_isPullback (isPullback_projectiveSpaceMap R S n).flip
    (inferInstance : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- The preimage of the `j`-th standard affine chart of `ℙⁿ_R` under `projectiveSpaceMap R S n` is
the `j`-th standard affine chart of `ℙⁿ_S`. -/
@[simp]
theorem projectiveSpaceMap_preimage_basicOpen (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (j : Fin (n + 1)) :
    projectiveSpaceMap R S n ⁻¹ᵁ projectiveSpaceBasicOpen R n j =
      projectiveSpaceBasicOpen S n j := by
  have hmap : botHomIdealMap R S n
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j)) =
      Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X j) := by
    rw [botHomIdealMap_mk, MvPolynomial.map_X]
  change Proj.map (botHomIdealMap R S n) _ ⁻¹ᵁ
      Proj.basicOpen (botHomIdeal R n).quotientGrading _ =
    Proj.basicOpen (botHomIdeal S n).quotientGrading _
  rw [Proj.map_preimage_basicOpen, hmap]

private noncomputable def chartAwayAlgEquiv (R : Type u) [CommRing R] (n : ℕ)
    (j : Fin (n + 1)) :
    Away (botHomIdeal R n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j)) ≃ₐ[R]
      MvPolynomial (Fin n) R :=
  ((botHomIdeal R n).awayEquivDehomogenize j).trans
    ((Ideal.quotientEquivAlgOfEq R
      (show (botHomIdeal R n).toIdeal.map (TauCeti.dehomogenize j) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin n) R)))

private theorem chartAwayAlgEquiv_mk (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    (hp : Ideal.Quotient.mk (botHomIdeal R n).toIdeal p ∈
      (botHomIdeal R n).quotientGrading (m • 1)) :
    chartAwayAlgEquiv R n j
        (Away.mk _ ((botHomIdeal R n).mk_X_mem_quotientGrading j) m _ hp) =
      TauCeti.dehomogenize j p := by
  simp only [chartAwayAlgEquiv, AlgEquiv.trans_apply, HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize j p)

private theorem chartAwayAlgEquiv_symm_X (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 1))
    (k : Fin n) :
    (chartAwayAlgEquiv R n j).symm (MvPolynomial.X k) =
      Away.mk (botHomIdeal R n).quotientGrading ((botHomIdeal R n).mk_X_mem_quotientGrading j) 1
        (Ideal.Quotient.mk _ (MvPolynomial.X (j.succAbove k)))
        (by simpa using (botHomIdeal R n).mk_X_mem_quotientGrading (j.succAbove k)) := by
  simp only [chartAwayAlgEquiv, AlgEquiv.symm_trans_apply]
  change ((botHomIdeal R n).awayEquivDehomogenize j).symm
    (Ideal.Quotient.mk _ (MvPolynomial.X k)) = _
  exact (botHomIdeal R n).awayEquivDehomogenize_symm_mk_X j k

private noncomputable def awayEqEquiv {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x y : A} (h : x = y) :
    Away 𝒜 x ≃+* Away 𝒜 y :=
  h ▸ RingEquiv.refl _

private theorem awayEqEquiv_mk {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x y : A} (h : x = y)
    {d : ℕ} (hx : x ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (m : ℕ) (a : A)
    (ha : a ∈ 𝒜 (m • d)) :
    awayEqEquiv 𝒜 h (Away.mk 𝒜 hx m a ha) = Away.mk 𝒜 hy m a ha := by
  subst h
  rfl

private theorem botHomIdealMap_mk_X (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (j : Fin (n + 1)) :
    botHomIdealMap R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j)) =
      Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X j) := by
  rw [botHomIdealMap_mk, MvPolynomial.map_X]

private theorem chartAwayAlgEquiv_comp_awayMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (j : Fin (n + 1)) :
    ((chartAwayAlgEquiv S n j).toRingHom.comp
      (((awayEqEquiv (botHomIdeal S n).quotientGrading
        (botHomIdealMap_mk_X R S n j)).toRingHom.comp
        (Away.map (botHomIdealMap R S n)
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j)))).comp
        (chartAwayAlgEquiv R n j).symm.toRingHom)) =
      MvPolynomial.map (algebraMap R S) := by
  have hfs := botHomIdealMap_mk_X R S n j
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
  · simp only [RingHom.comp_apply, MvPolynomial.map_C]
    change chartAwayAlgEquiv S n j
      (awayEqEquiv (botHomIdeal S n).quotientGrading hfs
        (Away.map (botHomIdealMap R S n)
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j))
          ((chartAwayAlgEquiv R n j).symm (MvPolynomial.C r)))) = _
    have hC : (chartAwayAlgEquiv R n j).symm (MvPolynomial.C r) =
        Away.mk (botHomIdeal R n).quotientGrading ((botHomIdeal R n).mk_X_mem_quotientGrading j) 0
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)) (by simp) := by
      apply (chartAwayAlgEquiv R n j).injective
      rw [AlgEquiv.apply_symm_apply, chartAwayAlgEquiv_mk]
      exact (MvPolynomial.algHom_C (TauCeti.dehomogenize j) r).symm
    rw [hC, Away.map_mk, awayEqEquiv_mk _ hfs _ ((botHomIdeal S n).mk_X_mem_quotientGrading j)]
    have hmk : botHomIdealMap R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r))
        = Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.C (algebraMap R S r)) := by
      rw [botHomIdealMap_mk, MvPolynomial.map_C]
    have hEq :
        Away.mk (botHomIdeal S n).quotientGrading ((botHomIdeal S n).mk_X_mem_quotientGrading j) 0
          (botHomIdealMap R S n (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.C r)))
          (by rw [hmk]; simp) =
        Away.mk (botHomIdeal S n).quotientGrading ((botHomIdeal S n).mk_X_mem_quotientGrading j) 0
          (Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.C (algebraMap R S r)))
          (by simp) := by
      apply HomogeneousLocalization.val_injective
      simp only [Away.val_mk, hmk]
    rw [hEq, chartAwayAlgEquiv_mk]
    exact MvPolynomial.algHom_C (TauCeti.dehomogenize j) (algebraMap R S r)
  · simp only [RingHom.comp_apply, MvPolynomial.map_X]
    change chartAwayAlgEquiv S n j
      (awayEqEquiv (botHomIdeal S n).quotientGrading hfs
        (Away.map (botHomIdealMap R S n)
          (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j))
          ((chartAwayAlgEquiv R n j).symm (MvPolynomial.X k)))) = _
    rw [chartAwayAlgEquiv_symm_X, Away.map_mk,
      awayEqEquiv_mk _ hfs _ ((botHomIdeal S n).mk_X_mem_quotientGrading j)]
    have hmk : botHomIdealMap R S n
        (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X (j.succAbove k))) =
        Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X (j.succAbove k)) := by
      rw [botHomIdealMap_mk, MvPolynomial.map_X]
    have hEq :
        Away.mk (botHomIdeal S n).quotientGrading ((botHomIdeal S n).mk_X_mem_quotientGrading j) 1
          (botHomIdealMap R S n
            (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X (j.succAbove k))))
          (by rw [hmk]; simpa using (botHomIdeal S n).mk_X_mem_quotientGrading (j.succAbove k)) =
        Away.mk (botHomIdeal S n).quotientGrading ((botHomIdeal S n).mk_X_mem_quotientGrading j) 1
          (Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X (j.succAbove k)))
          (by simpa using (botHomIdeal S n).mk_X_mem_quotientGrading (j.succAbove k)) := by
      apply HomogeneousLocalization.val_injective
      simp only [Away.val_mk, hmk]
    rw [hEq, chartAwayAlgEquiv_mk, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]

private noncomputable def chartIsoSpec (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 1)) :
    (projectiveSpaceBasicOpen R n j : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin n) R)) :=
  Proj.basicOpenIsoSpec (botHomIdeal R n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j))
      ((botHomIdeal R n).mk_X_mem_quotientGrading j) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (chartAwayAlgEquiv R n j).toRingEquiv.toCommRingCatIso.symm.op

private theorem chartIsoSpec_compat (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (j : Fin (n + 1)) :
    (chartIsoSpec S n j).inv ≫
      (projectiveSpaceMap R S n).resLE (projectiveSpaceBasicOpen R n j)
        (projectiveSpaceBasicOpen S n j) (projectiveSpaceMap_preimage_basicOpen R S n j).ge ≫
      (chartIsoSpec R n j).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) := by
  let f := botHomIdealMap R S n
  let hf := HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (botHomIdeal R n).quotientGrading
    f (botHomIdealMap_algebraMap R S n) (isBaseChange_botHomIdealMap R S n)
  let s := Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X j)
  let s' := Ideal.Quotient.mk (botHomIdeal S n).toIdeal (MvPolynomial.X j)
  have hs := (botHomIdeal R n).mk_X_mem_quotientGrading j
  have hs' := (botHomIdeal S n).mk_X_mem_quotientGrading j
  have hfs : f s = s' := botHomIdealMap_mk_X R S n j
  have hkey :
      (Proj.basicOpenIsoSpec (botHomIdeal S n).quotientGrading s' hs' Nat.one_pos).inv ≫
      (projectiveSpaceMap R S n).resLE (projectiveSpaceBasicOpen R n j)
        (projectiveSpaceBasicOpen S n j) (projectiveSpaceMap_preimage_basicOpen R S n j).ge ≫
      (Proj.basicOpenIsoSpec (botHomIdeal R n).quotientGrading s hs Nat.one_pos).hom =
      Spec.map (CommRingCat.ofHom
        ((awayEqEquiv (botHomIdeal S n).quotientGrading hfs).toRingHom.comp (Away.map f s))) := by
    have hkey0 : ∀ (y : MvPolynomial (Fin (n + 1)) S ⧸ (botHomIdeal S n).toIdeal)
        (hy : f s = y) (hy_mem : y ∈ (botHomIdeal S n).quotientGrading 1)
        (hpre : Proj.map f hf ⁻¹ᵁ Proj.basicOpen (botHomIdeal R n).quotientGrading s =
          Proj.basicOpen (botHomIdeal S n).quotientGrading y),
        (Proj.basicOpenIsoSpec (botHomIdeal S n).quotientGrading y hy_mem Nat.one_pos).inv ≫
        (Proj.map f hf).resLE (Proj.basicOpen (botHomIdeal R n).quotientGrading s)
          (Proj.basicOpen (botHomIdeal S n).quotientGrading y) hpre.ge ≫
        (Proj.basicOpenIsoSpec (botHomIdeal R n).quotientGrading s hs Nat.one_pos).hom =
        Spec.map (CommRingCat.ofHom
          ((awayEqEquiv (botHomIdeal S n).quotientGrading hy).toRingHom.comp
            (Away.map f s))) := by
      rintro _ rfl hy_mem hpre
      have hid : (awayEqEquiv (botHomIdeal S n).quotientGrading rfl).toRingHom.comp
          (Away.map f s) = Away.map f s := rfl
      rw [hid, ← cancel_mono (Proj.awayι (botHomIdeal R n).quotientGrading s hs Nat.one_pos),
        ← Proj.awayι_comp_map f hf Nat.one_pos s hs,
        ← Proj.basicOpenIsoSpec_inv_ι, ← Proj.basicOpenIsoSpec_inv_ι]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
    exact hkey0 s' hfs hs' (projectiveSpaceMap_preimage_basicOpen R S n j)
  have h1 : (chartIsoSpec S n j).inv ≫
      (projectiveSpaceMap R S n).resLE (projectiveSpaceBasicOpen R n j)
        (projectiveSpaceBasicOpen S n j) (projectiveSpaceMap_preimage_basicOpen R S n j).ge ≫
      (chartIsoSpec R n j).hom =
      Spec.map (chartAwayAlgEquiv S n j).toRingEquiv.toCommRingCatIso.hom ≫
        ((Proj.basicOpenIsoSpec (botHomIdeal S n).quotientGrading s' hs' Nat.one_pos).inv ≫
          (projectiveSpaceMap R S n).resLE (projectiveSpaceBasicOpen R n j)
            (projectiveSpaceBasicOpen S n j)
            (projectiveSpaceMap_preimage_basicOpen R S n j).ge ≫
          (Proj.basicOpenIsoSpec (botHomIdeal R n).quotientGrading s hs Nat.one_pos).hom) ≫
        Spec.map (chartAwayAlgEquiv R n j).toRingEquiv.toCommRingCatIso.inv := by
    simp only [chartIsoSpec, Category.assoc]
    rfl
  rw [h1, hkey, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  change CommRingCat.ofHom
    ((chartAwayAlgEquiv S n j).toRingHom.comp
      (((awayEqEquiv (botHomIdeal S n).quotientGrading hfs).toRingHom.comp
        (Away.map f s)).comp (chartAwayAlgEquiv R n j).symm.toRingHom)) = _
  rw [chartAwayAlgEquiv_comp_awayMap]

private noncomputable def chartSectionIso (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 1)) :
    CommRingCat.of (MvPolynomial (Fin n) R) ≅
      Γ(projectiveSpace R n, projectiveSpaceBasicOpen R n j) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) R))).symm ≪≫
    Scheme.Γ.mapIso (chartIsoSpec R n j).op ≪≫
    (projectiveSpaceBasicOpen R n j).topIso

private theorem projectiveSpaceMap_app_chartSectionIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (j : Fin (n + 1)) :
    (chartSectionIso R n j).hom ≫
        (projectiveSpaceMap R S n).app (projectiveSpaceBasicOpen R n j) =
      CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫ (chartSectionIso S n j).hom ≫
        (projectiveSpace S n).presheaf.map
          (eqToHom (projectiveSpaceMap_preimage_basicOpen R S n j)).op := by
  let π := projectiveSpaceMap R S n
  let UR := projectiveSpaceBasicOpen R n j
  let US := projectiveSpaceBasicOpen S n j
  let hpre := projectiveSpaceMap_preimage_basicOpen R S n j
  have hres :
      (chartIsoSpec R n j).hom.appTop ≫ (π.resLE UR US hpre.ge).appTop =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))).appTop ≫
        (chartIsoSpec S n j).hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    have hsq : π.resLE UR US hpre.ge ≫ (chartIsoSpec R n j).hom =
        (chartIsoSpec S n j).hom ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) := by
      rw [← Iso.inv_comp_eq, ← Category.assoc]
      exact chartIsoSpec_compat R S n j
    rw [hsq]
  have htop :
      UR.topIso.hom ≫ π.app UR =
      (π.resLE UR US hpre.ge).appTop ≫ US.topIso.hom ≫
        (projectiveSpace S n).presheaf.map (eqToHom hpre).op := by
    have h1 : (π.resLE UR US hpre.ge).appTop =
        UR.topIso.hom ≫ π.appLE UR US hpre.ge ≫ US.topIso.inv :=
      Scheme.Hom.resLE_app_top π hpre.ge
    rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    simp only [Scheme.Hom.appLE, Category.assoc]
    have hcomp :
        (projectiveSpace S n).presheaf.map (homOfLE hpre.ge).op ≫
          (projectiveSpace S n).presheaf.map (eqToHom hpre).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      have : eqToHom hpre ≫ homOfLE hpre.ge = 𝟙 _ := Subsingleton.elim _ _
      rw [this, op_id, CategoryTheory.Functor.map_id]
    rw [hcomp, Category.comp_id]
  have hspec := (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap R S)))).symm
  dsimp only [chartSectionIso, Iso.trans_hom, Scheme.Γ.mapIso_hom]
  change (Scheme.ΓSpecIso _).inv ≫ (chartIsoSpec R n j).hom.appTop ≫
      UR.topIso.hom ≫ π.app UR =
    CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫
      (Scheme.ΓSpecIso _).inv ≫ (chartIsoSpec S n j).hom.appTop ≫ US.topIso.hom ≫
      (projectiveSpace S n).presheaf.map (eqToHom hpre).op
  rw [htop, ← Category.assoc (chartIsoSpec R n j).hom.appTop, hres, Category.assoc,
    ← Category.assoc (Scheme.ΓSpecIso _).inv, hspec, Category.assoc]

private lemma isAffineOpen_projectiveSpaceBasicOpen (R : Type u) [CommRing R] (n : ℕ)
    (j : Fin (n + 1)) : IsAffineOpen (projectiveSpaceBasicOpen R n j) :=
  IsAffine.of_isIso (chartIsoSpec R n j).hom

end ProjectiveSpaceBaseChange

section IdealSheafDescent

private theorem comap_map_eq_of_cover_generators {Y Y₀ : Scheme.{u}} (π : Y ⟶ Y₀)
    [IsAffineHom π] (I : Y.IdealSheafData) {ι : Type*} (U₀ : ι → Y₀.affineOpens)
    (hcov : ⨆ i, π ⁻¹ᵁ (U₀ i).1 = ⊤)
    (hgen : ∀ i, I.ideal ⟨π ⁻¹ᵁ (U₀ i).1, (U₀ i).2.preimage π⟩ ≤
      Ideal.span (Set.range (π.app (U₀ i).1).hom ∩
        (I.ideal ⟨π ⁻¹ᵁ (U₀ i).1, (U₀ i).2.preimage π⟩ : Set _))) :
    (I.map π).comap π = I := by
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I π) ?_
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun i ↦ ⟨π ⁻¹ᵁ (U₀ i).1, (U₀ i).2.preimage π⟩) hcov fun i ↦ ?_
  refine (hgen i).trans (Ideal.span_le.mpr ?_)
  rintro x ⟨⟨g, rfl⟩, hgx⟩
  have hg_map : g ∈ (I.map π).ideal (U₀ i) := by
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    exact hgx
  have hg_ker : ((I.map π).subschemeι.app (U₀ i)).hom g = 0 := by
    rw [← RingHom.mem_ker, ← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
    exact hg_map
  change (π.app (U₀ i).1).hom g ∈ ((I.map π).comap π).ideal ⟨π ⁻¹ᵁ (U₀ i).1, _⟩
  rw [Scheme.IdealSheafData.comap, Scheme.Hom.ker_apply, RingHom.mem_ker]
  let p₁ := Limits.pullback.fst π (I.map π).subschemeι
  let p₂ := Limits.pullback.snd π (I.map π).subschemeι
  have hcond : p₁ ≫ π = p₂ ≫ (I.map π).subschemeι := Limits.pullback.condition
  let W := p₁ ⁻¹ᵁ (π ⁻¹ᵁ (U₀ i).1)
  have hcongr : ∀ {a b : Limits.pullback π (I.map π).subschemeι ⟶ Y₀} (h : a = b)
      (ha : W ≤ a ⁻¹ᵁ (U₀ i).1) (hb : W ≤ b ⁻¹ᵁ (U₀ i).1),
      a.appLE (U₀ i).1 W ha = b.appLE (U₀ i).1 W hb := by
    rintro a _ rfl _ _
    rfl
  have happ := hcongr hcond (by rw [Scheme.Hom.comp_preimage])
    (by rw [← hcond, Scheme.Hom.comp_preimage])
  rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app] at happ
  have hval := congrArg (fun φ ↦ φ.hom g) happ
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hval
  rw [hg_ker, map_zero] at hval
  exact hval

/-- Any closed subscheme `X ↪ ℙ^N_A` over a Noetherian ring `A` has a finite set `S ⊆ A` of
equation coefficients such that `X` descends to every subring `A₀ ⊆ A` containing `S`. -/
theorem exists_finset_coeffs_of_closedImmersion {A : Type 0} [CommRing A]
    [IsNoetherianRing A] {N : ℕ} {X : Scheme.{0}} (j : X ⟶ projectiveSpace A N) :
    ∃ S : Finset A, ∀ (A₀ : Subring A), (S : Set A) ⊆ A₀ →
      ((j.ker.map (projectiveSpaceMap A₀ A N)).comap (projectiveSpaceMap A₀ A N) = j.ker) := by
  classical
  have hChart (k : Fin (N + 1)) : ∃ T : Finset (MvPolynomial (Fin N) A),
      Ideal.span (T : Set (MvPolynomial (Fin N) A)) =
        (j.ker.ideal ⟨projectiveSpaceBasicOpen A N k,
          isAffineOpen_projectiveSpaceBasicOpen A N k⟩).comap
            (chartSectionIso A N k).hom.hom := by
    have hfg : ((j.ker.ideal ⟨projectiveSpaceBasicOpen A N k,
        isAffineOpen_projectiveSpaceBasicOpen A N k⟩).comap (chartSectionIso A N k).hom.hom).FG :=
      IsNoetherian.noetherian _
    obtain ⟨T, hT⟩ := hfg
    exact ⟨T, hT⟩
  choose T hT using hChart
  let S : Finset A := Finset.univ.biUnion fun k : Fin (N + 1) ↦
    (T k).biUnion fun p ↦ p.support.image p.coeff
  refine ⟨S, fun A₀ hSA₀ ↦ ?_⟩
  let π := projectiveSpaceMap A₀ A N
  let U₀ : Fin (N + 1) → (projectiveSpace A₀ N).affineOpens := fun k ↦
    ⟨projectiveSpaceBasicOpen A₀ N k, isAffineOpen_projectiveSpaceBasicOpen A₀ N k⟩
  have hcov : ⨆ k : Fin (N + 1), π ⁻¹ᵁ (U₀ k).1 = ⊤ := by
    simp only [U₀, π, projectiveSpaceMap_preimage_basicOpen]
    exact iSup_projectiveSpaceBasicOpen A N
  refine comap_map_eq_of_cover_generators π j.ker U₀ hcov fun k ↦ ?_
  let hpre := projectiveSpaceMap_preimage_basicOpen A₀ A N k
  let resIso := (projectiveSpace A N).presheaf.mapIso (eqToIso hpre).op
  have hIdealEq :
      j.ker.ideal ⟨π ⁻¹ᵁ (U₀ k).1, (U₀ k).2.preimage π⟩ =
        (j.ker.ideal ⟨projectiveSpaceBasicOpen A N k,
          isAffineOpen_projectiveSpaceBasicOpen A N k⟩).map resIso.hom.hom := by
    have h1 := j.ker.map_ideal (U := ⟨π ⁻¹ᵁ (U₀ k).1, (U₀ k).2.preimage π⟩)
      (V := ⟨projectiveSpaceBasicOpen A N k, isAffineOpen_projectiveSpaceBasicOpen A N k⟩)
      hpre.le
    exact h1.symm
  rw [hIdealEq]
  have hspan_chart :
      j.ker.ideal ⟨projectiveSpaceBasicOpen A N k,
        isAffineOpen_projectiveSpaceBasicOpen A N k⟩ =
      Ideal.span ((chartSectionIso A N k).hom.hom '' (T k : Set (MvPolynomial (Fin N) A))) := by
    rw [← Ideal.map_span, hT k]
    have hsurj : Function.Surjective (chartSectionIso A N k).hom.hom :=
      (chartSectionIso A N k).commRingCatIsoToRingEquiv.surjective
    exact (Ideal.map_comap_of_surjective _ hsurj _).symm
  rw [hspan_chart, Ideal.map_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨_, ⟨p, hpT, rfl⟩, rfl⟩
  have hcoeffs : ∀ d ∈ p.support, p.coeff d ∈ A₀ := fun d hd ↦
    hSA₀ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_image_of_mem p.coeff hd⟩⟩)
  let q : MvPolynomial (Fin N) A₀ :=
    ∑ d ∈ p.support, MvPolynomial.monomial d ⟨p.coeff d,
      if h : d ∈ p.support then hcoeffs d h
      else by rw [MvPolynomial.notMem_support_iff.mp h]; exact A₀.zero_mem⟩
  have hmap_q : MvPolynomial.map A₀.subtype q = p := by
    ext d
    simp only [q, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, Finset.sum_eq_zero]
      intro b hb
      have hbd : b ≠ d := fun h ↦ hd (h ▸ hb)
      simp [hbd]
  have hrange : resIso.hom.hom ((chartSectionIso A N k).hom.hom p) ∈
      Set.range (π.app (U₀ k).1).hom := by
    refine ⟨(chartSectionIso A₀ N k).hom.hom q, ?_⟩
    have happ := congrArg (fun φ ↦ φ.hom q) (projectiveSpaceMap_app_chartSectionIso A₀ A N k)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at happ
    change (π.app (U₀ k).1).hom ((chartSectionIso A₀ N k).hom.hom q) = _
    rw [happ]
    change resIso.hom.hom ((chartSectionIso A N k).hom.hom (MvPolynomial.map A₀.subtype q)) = _
    rw [hmap_q]
  exact Ideal.subset_span ⟨hrange, Ideal.subset_span ⟨_, ⟨p, hpT, rfl⟩, rfl⟩⟩

/-- Every finite subset `S ⊆ A` is contained in a countable subring `A₀ ⊆ A`. -/
theorem countable_subring_of_finset {A : Type 0} [CommRing A] (S : Finset A) :
    ∃ A₀ : Subring A, (S : Set A) ⊆ A₀ ∧ Countable A₀ := by
  let φ : MvPolynomial S ℤ →+* A :=
    MvPolynomial.eval₂Hom (Int.castRingHom A) (Subtype.val : S → A)
  refine ⟨φ.range, fun a ha ↦ ⟨MvPolynomial.X ⟨a, ha⟩, by simp [φ]⟩, ?_⟩
  let toCoeff : MvPolynomial S ℤ → ((S →₀ ℕ) →₀ ℤ) := AddMonoidAlgebra.coeff
  have hinj : Function.Injective toCoeff := fun p q h ↦ by cases p; cases q; congr
  have : Countable (MvPolynomial S ℤ) := hinj.countable
  exact (Set.countable_range φ).to_subtype

/-- Under standard Lean axioms, non-vacuity witness for `countable_subring_of_finset` on the
nontrivial ring `ℤ`:
the finite subset `{0, 1}` lies inside a countable nontrivial subring of `ℤ`. -/
theorem exists_countable_subring_of_finset_int :
    ∃ A₀ : Subring ℤ, (({0, 1} : Finset ℤ) : Set ℤ) ⊆ A₀ ∧ Countable A₀ ∧ Nontrivial A₀ := by
  obtain ⟨A₀, hsub, hcnt⟩ := countable_subring_of_finset ({0, 1} : Finset ℤ)
  refine ⟨A₀, hsub, hcnt, ⟨⟨⟨0, hsub (by simp)⟩, ⟨1, hsub (by simp)⟩, by simp⟩⟩⟩

/-- When `(j.ker.map π).comap π = j.ker`, the closed subscheme `X ↪ ℙ^N_A` is the base change
of the closed subscheme `(j.ker.map π).subscheme ↪ ℙ^N_{A₀}` along `Spec A ⟶ Spec A₀`. -/
theorem isPullback_baseChange_of_closedImmersion {A : Type 0} [CommRing A]
    (A₀ : Subring A) {N : ℕ} {X : Scheme.{0}} (j : X ⟶ projectiveSpace A N)
    [IsClosedImmersion j]
    (hcomap : (j.ker.map (projectiveSpaceMap A₀ A N)).comap (projectiveSpaceMap A₀ A N) =
      j.ker) :
    let π := projectiveSpaceMap A₀ A N
    let I₀ := j.ker.map π
    let fX : X ⟶ Spec (.of A) := j ≫ (projectiveSpace A N ↘ Spec (.of A))
    let f₀ : I₀.subscheme ⟶ Spec (.of A₀) :=
      I₀.subschemeι ≫ (projectiveSpace A₀ N ↘ Spec (.of A₀))
    ∃ g : X ⟶ I₀.subscheme,
      IsPullback g fX f₀ (Spec.map (CommRingCat.ofHom A₀.subtype)) := by
  intro π I₀ fX f₀
  let g : X ⟶ I₀.subscheme := IsClosedImmersion.lift I₀.subschemeι (j ≫ π) (by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp])
  have hg : g ≫ I₀.subschemeι = j ≫ π := IsClosedImmersion.lift_fac _ _ _
  have hpb_proj : IsPullback j g π I₀.subschemeι :=
    AlgebraicGeometry.isPullback_of_isClosedImmersion j I₀.subschemeι g π hg.symm (by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact hcomap)
  have hpb_space : IsPullback π (projectiveSpace A N ↘ Spec (.of A))
      (projectiveSpace A₀ N ↘ Spec (.of A₀)) (Spec.map (CommRingCat.ofHom A₀.subtype)) :=
    isPullback_projectiveSpaceMap A₀ A N
  exact ⟨g, hpb_proj.flip.paste_vert hpb_space⟩

end IdealSheafDescent

end AlgebraicGeometry
