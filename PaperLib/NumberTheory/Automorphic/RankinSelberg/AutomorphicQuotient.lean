/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalEigenvector
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic General Linear Topology, Unipotent Cocompactness, and Coset Measure Uniqueness
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix NumberField Set Topology
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

/-! ### 1. Adelic Factorizations, Locally Compact Second-Countable Topology, and Unipotents -/

section AdelicGLTopology

/-- Canonical multiplicative equivalence $\mathrm{GL}_n(R_1) \times \mathrm{GL}_n(R_2) \simeq_*
\mathrm{GL}_n(R_1 \times R_2)$ for commutative rings $R_1, R_2$. -/
def glProdEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (n : ℕ) :
    GL (Fin n) R₁ × GL (Fin n) R₂ ≃* GL (Fin n) (R₁ × R₂) where
  toFun p :=
    { val := Matrix.of fun i j ↦ (p.1.val i j, p.2.val i j)
      inv := Matrix.of fun i j ↦ ((p.1⁻¹).val i j, (p.2⁻¹).val i j)
      val_inv := Matrix.ext fun i j ↦ Prod.ext
        (by
          have h := congrFun (congrFun p.1.val_inv i) j
          simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.fst_sum] at h ⊢
          by_cases hij : i = j
          · subst hij
            simpa using h
          · simpa [Matrix.one_apply_ne hij] using h)
        (by
          have h := congrFun (congrFun p.2.val_inv i) j
          simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.snd_sum] at h ⊢
          by_cases hij : i = j
          · subst hij
            simpa using h
          · simpa [Matrix.one_apply_ne hij] using h)
      inv_val := Matrix.ext fun i j ↦ Prod.ext
        (by
          have h := congrFun (congrFun p.1.inv_val i) j
          simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.fst_sum] at h ⊢
          by_cases hij : i = j
          · subst hij
            simpa using h
          · simpa [Matrix.one_apply_ne hij] using h)
        (by
          have h := congrFun (congrFun p.2.inv_val i) j
          simp only [Matrix.mul_apply, Matrix.of_apply, Prod.mk_mul_mk, Prod.snd_sum] at h ⊢
          by_cases hij : i = j
          · subst hij
            simpa using h
          · simpa [Matrix.one_apply_ne hij] using h) }
  invFun g :=
    (Matrix.GeneralLinearGroup.map (RingHom.fst R₁ R₂) g,
     Matrix.GeneralLinearGroup.map (RingHom.snd R₁ R₂) g)
  left_inv p := Prod.ext
    (Units.ext (Matrix.ext fun _ _ ↦ rfl))
    (Units.ext (Matrix.ext fun _ _ ↦ rfl))
  right_inv g := Units.ext (Matrix.ext fun _ _ ↦ Prod.ext rfl rfl)
  map_mul' p q := Units.ext (Matrix.ext fun i j ↦ Prod.ext
    (by simp [Matrix.mul_apply, Prod.fst_sum])
    (by simp [Matrix.mul_apply, Prod.snd_sum]))

@[simp, grind =]
theorem glProdEquiv_val_apply {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (n : ℕ)
    (p : GL (Fin n) R₁ × GL (Fin n) R₂) (i j : Fin n) :
    (glProdEquiv n p).val i j = (p.1.val i j, p.2.val i j) := by
  rfl

variable (F : Type*) [Field F] [NumberField F]

/-- Archimedean projection $\pi_\infty : \mathrm{GL}_n(\mathbb{A}_F) \to
\mathrm{GL}_n(F_\infty)$. -/
def glInfProj (n : ℕ) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (InfiniteAdeleRing F) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

theorem glInfProj_def (n : ℕ) :
    glInfProj F n =
      Matrix.GeneralLinearGroup.map
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) := by
  rfl

/-- Finite-adele projection $\pi_f : \mathrm{GL}_n(\mathbb{A}_F) \to
\mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
def glFinProj (n : ℕ) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
  Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

theorem glFinProj_def (n : ℕ) :
    glFinProj F n =
      Matrix.GeneralLinearGroup.map
        (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) := by
  rfl

/-- Canonical embedding $\iota_\infty : \mathrm{GL}_n(F_\infty) \to \mathrm{GL}_n(\mathbb{A}_F)$. -/
def glOfInfiniteAdele (n : ℕ) :
    GL (Fin n) (InfiniteAdeleRing F) →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  (glProdEquiv (R₁ := InfiniteAdeleRing F) (R₂ := FiniteAdeleRing (𝓞 F) F) n).toMonoidHom.comp
    (MonoidHom.inl _ _)

theorem glOfInfiniteAdele_def (n : ℕ) :
    glOfInfiniteAdele F n =
      (glProdEquiv (R₁ := InfiniteAdeleRing F) (R₂ := FiniteAdeleRing (𝓞 F) F) n).toMonoidHom.comp
        (MonoidHom.inl _ _) := by
  rfl

/-- Canonical embedding $\iota_f : \mathrm{GL}_n(\mathbb{A}_{F, f}) \to
\mathrm{GL}_n(\mathbb{A}_F)$. -/
def glOfFiniteAdele (n : ℕ) :
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F) →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  (glProdEquiv (R₁ := InfiniteAdeleRing F) (R₂ := FiniteAdeleRing (𝓞 F) F) n).toMonoidHom.comp
    (MonoidHom.inr _ _)

theorem glOfFiniteAdele_def (n : ℕ) :
    glOfFiniteAdele F n =
      (glProdEquiv (R₁ := InfiniteAdeleRing F) (R₂ := FiniteAdeleRing (𝓞 F) F) n).toMonoidHom.comp
        (MonoidHom.inr _ _) := by
  rfl

/-- Archimedean and finite-adele factor embeddings commute in $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem glOfInfiniteAdele_comm_glOfFiniteAdele {n : ℕ}
    (h : GL (Fin n) (InfiniteAdeleRing F)) (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    glOfInfiniteAdele F n h * glOfFiniteAdele F n k =
      glOfFiniteAdele F n k * glOfInfiniteAdele F n h := by
  change glProdEquiv n (h, 1) * glProdEquiv n (1, k) =
    glProdEquiv n (1, k) * glProdEquiv n (h, 1)
  rw [← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- Every element of $\mathrm{GL}_n(\mathbb{A}_F)$ factors into its archimedean and finite-adele
projections. -/
theorem glOfInfiniteAdele_mul_glOfFiniteAdele_proj {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    glOfInfiniteAdele F n (glInfProj F n g) * glOfFiniteAdele F n (glFinProj F n g) = g := by
  change glProdEquiv n (glInfProj F n g, 1) * glProdEquiv n (1, glFinProj F n g) = g
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  exact (glProdEquiv n).apply_symm_apply g

private theorem countable_numberField_aq : Countable F := by
  let b := Module.finBasis ℚ F
  exact b.equivFun.toEquiv.countable_iff.mpr inferInstance

private theorem countable_heightOneSpectrum_aq :
    Countable (HeightOneSpectrum (𝓞 F)) := by
  have hfib : ∀ m : ℕ, Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = m} :=
    fun m ↦ Ring.HasFiniteQuotients.finite_absNorm_eq m
  have hIdeal : Countable (Ideal (𝓞 F)) := by
    refine Function.Injective.countable (f := fun I : Ideal (𝓞 F) ↦
      (⟨Ideal.absNorm I, ⟨I, rfl⟩⟩ : Σ m : ℕ, {J : Ideal (𝓞 F) // Ideal.absNorm J = m})) ?_
    intro I₁ I₂ h
    exact congrArg (fun p : Σ m : ℕ, {J : Ideal (𝓞 F) // Ideal.absNorm J = m} ↦ p.2.1) h
  exact Function.Injective.countable (f := fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal)
    fun _ _ h ↦ HeightOneSpectrum.ext h

private theorem secondCountableTopology_of_iUnion_isOpen_aq {X ι : Type*} [TopologicalSpace X]
    [Countable ι] {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_sc : ∀ i, SecondCountableTopology (U i)) (hU_cover : ⋃ i, U i = Set.univ) :
    SecondCountableTopology X := by
  have hex : ∀ i, ∃ B : Set (Set (U i)), B.Countable ∧
      TopologicalSpace.IsTopologicalBasis B := fun i ↦ by
    have _ : SecondCountableTopology (U i) := hU_sc i
    obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis (U i)
    exact ⟨B, hBc, hB⟩
  choose B hBc hB_gen using hex
  let B' : Set (Set X) := ⋃ i, (Set.image (Subtype.val : U i → X)) '' B i
  have hbasis : TopologicalSpace.IsTopologicalBasis B' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, V, hV, rfl⟩
      exact (hU_open i).isOpenMap_subtype_val V ((hB_gen i).isOpen hV)
    · intro x W hxW hW
      have hx_univ : x ∈ ⋃ i, U i := by
        rw [hU_cover]
        exact Set.mem_univ x
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_univ
      have hW_pre : IsOpen ((Subtype.val : U i → X) ⁻¹' W) := hW.preimage continuous_subtype_val
      obtain ⟨V, hVB, hxV, hVW⟩ :=
        (hB_gen i).mem_nhds_iff.mp (hW_pre.mem_nhds (x := ⟨x, hxi⟩) hxW)
      refine ⟨Subtype.val '' V, Set.mem_iUnion.mpr ⟨i, V, hVB, rfl⟩, ⟨⟨x, hxi⟩, hxV, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hVW hy
  exact hbasis.secondCountableTopology (Set.countable_iUnion fun i ↦ (hBc i).image _)

private theorem secondCountableTopology_units_aq {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have _ : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

private theorem secondCountableTopology_infiniteAdeleRing_aq :
    SecondCountableTopology (InfiniteAdeleRing F) := by
  have _ : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w ↦ by
    by_cases hw : w.IsReal
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
        hw).toHomeomorph.secondCountableTopology
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)).toHomeomorph.secondCountableTopology
  change SecondCountableTopology (∀ w : InfinitePlace F, w.Completion)
  infer_instance

private theorem secondCountableTopology_finiteAdeleRing_aq :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := by
  have _ : Countable F := countable_numberField_aq F
  have _ : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum_aq F
  let R : HeightOneSpectrum (𝓞 F) → Type _ := fun v ↦ v.adicCompletion F
  let A : ∀ v : HeightOneSpectrum (𝓞 F), Set (R v) :=
    fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  have _ : ∀ v : HeightOneSpectrum (𝓞 F), SecondCountableTopology (R v) := fun v ↦ by
    have _ : TopologicalSpace.SeparableSpace (v.adicCompletion F) :=
      ⟨⟨Set.range (algebraMap F (v.adicCompletion F)), Set.countable_range _,
        v.denseRange_algebraMap (K := F)⟩⟩
    exact UniformSpace.secondCountable_of_separable (v.adicCompletion F)
  have hA_open : ∀ v : HeightOneSpectrum (𝓞 F), IsOpen (A v) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  let hS : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤ 𝓟 (S : Set _)ᶜ :=
    fun S ↦ Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by simp))
  let U : Finset (HeightOneSpectrum (𝓞 F)) → Set (Πʳ v : HeightOneSpectrum (𝓞 F), [R v, A v]) :=
    fun S ↦ Set.range (RestrictedProduct.inclusion R A (hS S))
  have hU_open : ∀ S, IsOpen (U S) := fun S ↦
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hA_open (hS S)).isOpen_range
  have hU_sc : ∀ S, SecondCountableTopology (U S) := fun S ↦ by
    have _ : SecondCountableTopology
        (Πʳ v : HeightOneSpectrum (𝓞 F), [R v, A v]_[𝓟 (S : Set _)ᶜ]) :=
      (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)
        (S := (S : Set _)ᶜ)).secondCountableTopology
    let emb := RestrictedProduct.isOpenEmbedding_inclusion_principal hA_open (hS S)
    exact emb.isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hU_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 F)), U S = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hfin : {v : HeightOneSpectrum (𝓞 F) | x v ∉ A v}.Finite :=
      Filter.eventually_cofinite.mp x.2
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset, ⟨x.1, Filter.eventually_principal.mpr fun v hv ↦ ?_⟩,
      rfl⟩
    by_contra hnot
    exact hv (hfin.mem_toFinset.mpr hnot)
  exact secondCountableTopology_of_iUnion_isOpen_aq hU_open hU_sc hU_cover

/-- The adele ring $\mathbb{A}_F$ of a number field $F$ is second-countable. -/
theorem secondCountableTopology_adeleRing :
    SecondCountableTopology (AdeleRing (𝓞 F) F) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing F) :=
    secondCountableTopology_infiniteAdeleRing_aq F
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    secondCountableTopology_finiteAdeleRing_aq F
  change SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
  infer_instance

/-- The idele group $\mathbb{A}_F^\times$ of a number field $F$ is second-countable. -/
theorem secondCountableTopology_ideleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 F) F) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
  exact secondCountableTopology_units_aq

private def glDetLocusHomeomorph {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (n : ℕ) :
    GL (Fin n) A ≃ₜ {p : Matrix (Fin n) (Fin n) A × Aˣ // p.1.det = (p.2 : A)} where
  toFun g := ⟨(g.val, Matrix.GeneralLinearGroup.det g), rfl⟩
  invFun p :=
    { val := p.1.1
      inv := ((p.1.2⁻¹ : Aˣ) : A) • p.1.1.adjugate
      val_inv := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, p.2, smul_smul, Units.inv_mul, one_smul]
      inv_val := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, p.2, smul_smul, Units.inv_mul, one_smul] }
  left_inv g := by
    apply Units.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl (Units.ext p.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_val.prodMk ?_) _
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk (Continuous.matrix_det Units.continuous_val) ?_
    have hinv_det : (fun g : GL (Fin n) A ↦ MulOpposite.op (((Matrix.GeneralLinearGroup.det g)⁻¹ :
        Aˣ) : A)) = fun g ↦ MulOpposite.op (g⁻¹).val.det := by
      ext g
      rw [← map_inv]
      rfl
    rw [hinv_det]
    exact MulOpposite.continuous_op.comp (Continuous.matrix_det Units.continuous_coe_inv)
  continuous_invFun := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    have hval : Continuous (fun p : {p : Matrix (Fin n) (Fin n) A × Aˣ // p.1.det = (p.2 : A)} ↦
        p.1.1) := continuous_fst.comp continuous_subtype_val
    have hinv : Continuous (fun p : {p : Matrix (Fin n) (Fin n) A × Aˣ // p.1.det = (p.2 : A)} ↦
        ((p.1.2⁻¹ : Aˣ) : A) • p.1.1.adjugate) :=
      (Units.continuous_coe_inv.comp (continuous_snd.comp continuous_subtype_val)).smul
        (Continuous.matrix_adjugate hval)
    exact hval.prodMk (MulOpposite.continuous_op.comp hinv)

private theorem locallyCompactSpace_gl_of_ring {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A] [LocallyCompactSpace Aˣ]
    (n : ℕ) : LocallyCompactSpace (GL (Fin n) A) := by
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) A) :=
    show LocallyCompactSpace (Fin n → Fin n → A) from inferInstance
  have hcl : IsClosed {p : Matrix (Fin n) (Fin n) A × Aˣ | p.1.det = (p.2 : A)} :=
    isClosed_eq (Continuous.matrix_det continuous_fst) (Units.continuous_val.comp continuous_snd)
  have _ : LocallyCompactSpace {p : Matrix (Fin n) (Fin n) A × Aˣ // p.1.det = (p.2 : A)} :=
    hcl.locallyCompactSpace
  exact (glDetLocusHomeomorph n).isClosedEmbedding.locallyCompactSpace

private def prodUnitsHomeomorph {R₁ R₂ : Type*} [Monoid R₁] [Monoid R₂]
    [TopologicalSpace R₁] [TopologicalSpace R₂] :
    (R₁ × R₂)ˣ ≃ₜ R₁ˣ × R₂ˣ where
  toEquiv := MulEquiv.prodUnits.toEquiv
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [Units.isEmbedding_embedProduct.continuous_iff]
      exact (continuous_fst.comp Units.continuous_val).prodMk
        (MulOpposite.continuous_op.comp (continuous_fst.comp Units.continuous_coe_inv))
    · rw [Units.isEmbedding_embedProduct.continuous_iff]
      exact (continuous_snd.comp Units.continuous_val).prodMk
        (MulOpposite.continuous_op.comp (continuous_snd.comp Units.continuous_coe_inv))
  continuous_invFun := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · exact (Units.continuous_val.comp continuous_fst).prodMk
        (Units.continuous_val.comp continuous_snd)
    · exact (Units.continuous_coe_inv.comp continuous_fst).prodMk
        (Units.continuous_coe_inv.comp continuous_snd)

/-- The archimedean general linear group $\mathrm{GL}_n(F_\infty)$ is locally compact. -/
theorem locallyCompactSpace_infiniteAdeleGL (n : ℕ) :
    LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) := by
  have _ : LocallyCompactSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) :=
    show LocallyCompactSpace (AdeleRing (𝓞 F) F) from inferInstance
  have _ : LocallyCompactSpace (InfiniteAdeleRing F) :=
    ({ toIsInducing := .of_comp (continuous_id.prodMk continuous_const) continuous_fst .id
       injective := fun _ _ h ↦ congrArg Prod.fst h
       isClosed_range := by
         have hr : Set.range (fun x : InfiniteAdeleRing F ↦
             (x, (0 : FiniteAdeleRing (𝓞 F) F))) =
             Prod.snd ⁻¹' {(0 : FiniteAdeleRing (𝓞 F) F)} := by
           ext ⟨x, y⟩; simp [eq_comm]
         rw [hr]; exact isClosed_singleton.preimage continuous_snd } :
      Topology.IsClosedEmbedding fun x : InfiniteAdeleRing F ↦
        (x, (0 : FiniteAdeleRing (𝓞 F) F))).locallyCompactSpace
  have _ : LocallyCompactSpace ((InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)ˣ) :=
    show LocallyCompactSpace (IdeleGroup (𝓞 F) F) from inferInstance
  have _ : LocallyCompactSpace ((InfiniteAdeleRing F)ˣ × (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    prodUnitsHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have _ : LocallyCompactSpace (InfiniteAdeleRing F)ˣ :=
    ({ toIsInducing := .of_comp (continuous_id.prodMk continuous_const) continuous_fst .id
       injective := fun _ _ h ↦ congrArg Prod.fst h
       isClosed_range := by
         have hr : Set.range (fun x : (InfiniteAdeleRing F)ˣ ↦
             (x, (1 : (FiniteAdeleRing (𝓞 F) F)ˣ))) =
             Prod.snd ⁻¹' {(1 : (FiniteAdeleRing (𝓞 F) F)ˣ)} := by
           ext ⟨x, y⟩; simp [eq_comm]
         rw [hr]; exact isClosed_singleton.preimage continuous_snd } :
      Topology.IsClosedEmbedding fun x : (InfiniteAdeleRing F)ˣ ↦
        (x, (1 : (FiniteAdeleRing (𝓞 F) F)ˣ))).locallyCompactSpace
  exact locallyCompactSpace_gl_of_ring n

/-- The finite-adele general linear group $\mathrm{GL}_n(\mathbb{A}_{F, f})$ is locally compact. -/
theorem locallyCompactSpace_finiteAdeleGL (n : ℕ) :
    LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := by
  have _ : LocallyCompactSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) :=
    show LocallyCompactSpace (AdeleRing (𝓞 F) F) from inferInstance
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 F) F) :=
    ({ toIsInducing := .of_comp (continuous_const.prodMk continuous_id) continuous_snd .id
       injective := fun _ _ h ↦ congrArg Prod.snd h
       isClosed_range := by
         have hr : Set.range (fun y : FiniteAdeleRing (𝓞 F) F ↦
             ((0 : InfiniteAdeleRing F), y)) =
             Prod.fst ⁻¹' {(0 : InfiniteAdeleRing F)} := by
           ext ⟨x, y⟩; simp [eq_comm]
         rw [hr]; exact isClosed_singleton.preimage continuous_fst } :
      Topology.IsClosedEmbedding fun y : FiniteAdeleRing (𝓞 F) F ↦
        ((0 : InfiniteAdeleRing F), y)).locallyCompactSpace
  have _ : LocallyCompactSpace ((InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)ˣ) :=
    show LocallyCompactSpace (IdeleGroup (𝓞 F) F) from inferInstance
  have _ : LocallyCompactSpace ((InfiniteAdeleRing F)ˣ × (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    prodUnitsHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 F) F)ˣ :=
    ({ toIsInducing := .of_comp (continuous_const.prodMk continuous_id) continuous_snd .id
       injective := fun _ _ h ↦ congrArg Prod.snd h
       isClosed_range := by
         have hr : Set.range (fun y : (FiniteAdeleRing (𝓞 F) F)ˣ ↦
             ((1 : (InfiniteAdeleRing F)ˣ), y)) =
             Prod.fst ⁻¹' {(1 : (InfiniteAdeleRing F)ˣ)} := by
           ext ⟨x, y⟩; simp [eq_comm]
         rw [hr]; exact isClosed_singleton.preimage continuous_fst } :
      Topology.IsClosedEmbedding fun y : (FiniteAdeleRing (𝓞 F) F)ˣ ↦
        ((1 : (InfiniteAdeleRing F)ˣ), y)).locallyCompactSpace
  exact locallyCompactSpace_gl_of_ring n

/-- The archimedean general linear group $\mathrm{GL}_n(F_\infty)$ is second-countable. -/
theorem secondCountableTopology_infiniteAdeleGL (n : ℕ) :
    SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing F) :=
    secondCountableTopology_infiniteAdeleRing_aq F
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) :=
    show SecondCountableTopology (Fin n → Fin n → InfiniteAdeleRing F) from inferInstance
  exact secondCountableTopology_units_aq

/-- The finite-adele general linear group $\mathrm{GL}_n(\mathbb{A}_{F, f})$ is
second-countable. -/
theorem secondCountableTopology_finiteAdeleGL (n : ℕ) :
    SecondCountableTopology (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := by
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    secondCountableTopology_finiteAdeleRing_aq F
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    show SecondCountableTopology (Fin n → Fin n → FiniteAdeleRing (𝓞 F) F) from inferInstance
  exact secondCountableTopology_units_aq

/-- For every ordered block partition $P$ and Hausdorff topological commutative ring $A$, the
unipotent radical $N_P(A)$ is closed in $\mathrm{GL}_n(A)$. -/
theorem isClosed_blockUnipotentSubgroup {n : ℕ} (P : ParabolicBlockPartition n)
    (A : Type*) [CommRing A] [TopologicalSpace A] [T2Space A] :
    IsClosed (blockUnipotentSubgroup P A : Set (GL (Fin n) A)) := by
  have hentry_val : ∀ i j : Fin n, Continuous (fun u : GL (Fin n) A ↦ u.val i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun u : GL (Fin n) A ↦ u.val))
  have hentry_inv : ∀ i j : Fin n, Continuous (fun u : GL (Fin n) A ↦ (u⁻¹).val i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_coe_inv : Continuous fun u : GL (Fin n) A ↦ (u⁻¹).val))
  have hset : (blockUnipotentSubgroup P A : Set (GL (Fin n) A)) =
      (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
        {u | u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j}) ∩
      (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
        {u | u.val i j = 0}) ∩
      (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
        {u | (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j}) ∩
      (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
        {u | (u⁻¹).val i j = 0}) := by
    ext u
    simp [mem_blockUnipotentSubgroup_iff, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [hset]
  have hcl₁ : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
      {u : GL (Fin n) A | u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry_val i j) continuous_const
  have hcl₂ : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
      {u : GL (Fin n) A | u.val i j = 0}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry_val i j) continuous_const
  have hcl₃ : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
      {u : GL (Fin n) A | (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry_inv i j) continuous_const
  have hcl₄ : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
      {u : GL (Fin n) A | (u⁻¹).val i j = 0}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry_inv i j) continuous_const
  exact ((hcl₁.inter hcl₂).inter hcl₃).inter hcl₄

/-- The adelic block unipotent radical $N_P(\mathbb{A}_F)$ is locally compact. -/
theorem locallyCompactSpace_adelicBlockUnipotent {n : ℕ} (P : ParabolicBlockPartition n) :
    LocallyCompactSpace (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) := by
  have _ : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  exact (isClosed_blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)).locallyCompactSpace

/-- The adelic block unipotent radical $N_P(\mathbb{A}_F)$ is second-countable. -/
theorem secondCountableTopology_adelicBlockUnipotent {n : ℕ} (P : ParabolicBlockPartition n) :
    SecondCountableTopology (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) := by
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

private lemma strictBlockUpper_pow_apply_eq_zero {n : ℕ} (P : ParabolicBlockPartition n)
    {A : Type*} [CommRing A] {X : Matrix (Fin n) (Fin n) A}
    (hX : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → X i j = 0) :
    ∀ (m : ℕ) (i j : Fin n), (P.blockOf j).1 < (P.blockOf i).1 + m → (X ^ m) i j = 0
  | 0, i, j, hij => by
    rw [pow_zero]
    refine Matrix.one_apply_ne fun heq ↦ ?_
    subst heq
    omega
  | m + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : P.blockOf k < P.blockOf j
    · have : (P.blockOf k).1 < (P.blockOf j).1 := hkj
      have hik : (P.blockOf k).1 < (P.blockOf i).1 + m := by omega
      rw [strictBlockUpper_pow_apply_eq_zero P hX m i k hik, zero_mul]
    · rw [hX k j hkj, mul_zero]

private lemma strictBlockUpper_pow_numBlocks_eq_zero {n : ℕ} (P : ParabolicBlockPartition n)
    {A : Type*} [CommRing A] {X : Matrix (Fin n) (Fin n) A}
    (hX : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → X i j = 0) :
    X ^ P.numBlocks = 0 := by
  ext i j
  have hj_lt : (P.blockOf j).1 < P.numBlocks := (P.blockOf j).2
  exact strictBlockUpper_pow_apply_eq_zero P hX P.numBlocks i j (by omega)

private def unipotentOfStrictBlockUpper {n : ℕ} (P : ParabolicBlockPartition n)
    {A : Type*} [CommRing A] (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → X i j = 0) :
    blockUnipotentSubgroup P A := by
  have hneg : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → (-X) i j = 0 := fun i j hij ↦ by
    simp [hX i j hij]
  have hpow0 : (-X) ^ P.numBlocks = 0 := strictBlockUpper_pow_numBlocks_eq_zero P hneg
  have hmul₁ : (1 + X) * ∑ k ∈ Finset.range P.numBlocks, (-X) ^ k = 1 := by
    simpa [sub_neg_eq_add, hpow0] using mul_neg_geom_sum (-X) P.numBlocks
  have hmul₂ : (∑ k ∈ Finset.range P.numBlocks, (-X) ^ k) * (1 + X) = 1 := by
    simpa [sub_neg_eq_add, hpow0] using geom_sum_mul_neg (-X) P.numBlocks
  let u : GL (Fin n) A :=
    { val := 1 + X
      inv := ∑ k ∈ Finset.range P.numBlocks, (-X) ^ k
      val_inv := hmul₁
      inv_val := hmul₂ }
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change (1 : Matrix (Fin n) (Fin n) A) i j + X i j = (1 : Matrix (Fin n) (Fin n) A) i j
    rw [hX i j (by rw [hij]; exact lt_irrefl _), add_zero]
  · intro i j hij
    change (1 : Matrix (Fin n) (Fin n) A) i j + X i j = 0
    have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hij)
    rw [Matrix.one_apply_ne hne, hX i j (not_lt_of_gt hij), add_zero]
  · intro i j hij
    change (∑ k ∈ Finset.range P.numBlocks, (-X) ^ k) i j = (1 : Matrix (Fin n) (Fin n) A) i j
    by_cases hr : P.numBlocks = 0
    · exfalso
      exact Fin.elim0 (hr ▸ P.blockOf i)
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
      rw [hr', Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply, pow_zero]
      have htail : ∑ k ∈ Finset.range r', ((-X) ^ (k + 1)) i j = 0 :=
        Finset.sum_eq_zero fun k _ ↦
          strictBlockUpper_pow_apply_eq_zero P hneg (k + 1) i j (by
            have : (P.blockOf i).1 = (P.blockOf j).1 := congrArg Fin.val hij
            omega)
      rw [htail, zero_add]
  · intro i j hij
    change (∑ k ∈ Finset.range P.numBlocks, (-X) ^ k) i j = 0
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : (P.blockOf j).1 < (P.blockOf i).1 := hij
    exact strictBlockUpper_pow_apply_eq_zero P hneg k i j (by omega)

/-- For every ordered block partition $P$, the unipotent coset quotient
$N_P(F) \backslash N_P(\mathbb{A}_F)$ is compact. -/
theorem compactSpace_quotient_rationalUnipotent {n : ℕ} (P : ParabolicBlockPartition n) :
    CompactSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) := by
  obtain ⟨D, hD_comp, hD_cover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem F
  have hstep : ∀ (k : ℕ) (u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)),
      ∃ γ ∈ rationalUnipotentSubgroup (𝓞 F) F P,
        ∀ i j : Fin n, P.blockOf i < P.blockOf j →
          (P.blockOf j).1 - (P.blockOf i).1 ≤ k →
          (γ * u).1.val i j ∈ D := by
    intro k
    induction k with
    | zero =>
      intro u
      refine ⟨1, Subgroup.one_mem _, fun i j hij hle ↦ ?_⟩
      have : (P.blockOf i).1 < (P.blockOf j).1 := hij
      omega
    | succ k ih =>
      intro u
      obtain ⟨γ₀, hγ₀_mem, hγ₀⟩ := ih u
      set v : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) := γ₀ * u
      choose x hx using fun (i j : Fin n) ↦ hD_cover (v.1.val i j)
      let XF : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
        if P.blockOf i < P.blockOf j ∧ (P.blockOf j).1 - (P.blockOf i).1 = k + 1
        then -x i j else 0
      have hXF : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → XF i j = 0 := fun i j hij ↦ by
        simp [XF, hij]
      let γ₁F : blockUnipotentSubgroup P F := unipotentOfStrictBlockUpper P XF hXF
      have hγ₁_unip : rationalGLHom (𝓞 F) F n γ₁F.1 ∈
          blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) := by
        rcases γ₁F.2 with ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ by simp [ha2 i j hij],
          fun i j hij ↦ ?_, fun i j hij ↦ by simp [← map_inv, ha4 i j hij]⟩
        · simp only [rationalGLHom_val_apply, ha1 i j hij]
          by_cases h : i = j
          · subst h
            simp
          · simp [Matrix.one_apply_ne h]
        · simp only [← map_inv, rationalGLHom_val_apply, ha3 i j hij]
          by_cases h : i = j
          · subst h
            simp
          · simp [Matrix.one_apply_ne h]
      let γ₁ : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) :=
        ⟨rationalGLHom (𝓞 F) F n γ₁F.1, hγ₁_unip⟩
      have hγ₁_mem : γ₁ ∈ rationalUnipotentSubgroup (𝓞 F) F P :=
        mem_rationalUnipotentSubgroup_iff.mpr ⟨γ₁F.1, γ₁F.2, rfl⟩
      refine ⟨γ₁ * γ₀, Subgroup.mul_mem _ hγ₁_mem hγ₀_mem, fun i j hij hle ↦ ?_⟩
      have hmul_entry : ((γ₁ * γ₀) * u).1.val i j =
          v.1.val i j + ∑ l : Fin n, algebraMap F (AdeleRing (𝓞 F) F) (XF i l) * v.1.val l j := by
        rw [mul_assoc]
        change ((rationalGLHom (𝓞 F) F n γ₁F.1).val * v.1.val) i j = _
        rw [Matrix.mul_apply]
        have h1 : ∀ l : Fin n, (rationalGLHom (𝓞 F) F n γ₁F.1).val i l * v.1.val l j =
            (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i l * v.1.val l j +
              algebraMap F (AdeleRing (𝓞 F) F) (XF i l) * v.1.val l j := fun l ↦ by
          change algebraMap F (AdeleRing (𝓞 F) F) ((1 : Matrix (Fin n) (Fin n) F) i l + XF i l) *
            v.1.val l j = _
          rw [map_add, add_mul]
          congr 2
          by_cases hil : i = l
          · subst hil
            simp
          · simp [Matrix.one_apply_ne hil]
        rw [Finset.sum_congr rfl fun l _ ↦ h1 l, Finset.sum_add_distrib, ← Matrix.mul_apply,
          Matrix.one_mul]
      rw [hmul_entry]
      rcases Nat.of_le_succ hle with hle_k | heq_k
      · have hzero : ∑ l : Fin n, algebraMap F (AdeleRing (𝓞 F) F) (XF i l) * v.1.val l j = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hcond : P.blockOf i < P.blockOf l ∧ (P.blockOf l).1 - (P.blockOf i).1 = k + 1
          · have hjl : P.blockOf j < P.blockOf l := by
              change (P.blockOf j).1 < (P.blockOf l).1
              have : (P.blockOf i).1 < (P.blockOf j).1 := hij
              have : (P.blockOf i).1 < (P.blockOf l).1 := hcond.1
              omega
            rw [v.2.2.1 l j hjl, mul_zero]
          · have hXF0 : XF i l = 0 := by simp [XF, hcond]
            rw [hXF0, map_zero, zero_mul]
        rw [hzero, add_zero]
        exact hγ₀ i j hij hle_k
      · have hsingle : ∑ l : Fin n, algebraMap F (AdeleRing (𝓞 F) F) (XF i l) * v.1.val l j =
            -algebraMap F (AdeleRing (𝓞 F) F) (x i j) := by
          rw [Finset.sum_eq_single j]
          · have hXF_ij : XF i j = -x i j := by simp [XF, hij, heq_k]
            rw [hXF_ij, map_neg, v.2.1 j j rfl, Matrix.one_apply_eq, mul_one]
          · intro l _ hlj
            by_cases hcond : P.blockOf i < P.blockOf l ∧ (P.blockOf l).1 - (P.blockOf i).1 = k + 1
            · have hblk_eq : P.blockOf l = P.blockOf j := by
                apply Fin.ext
                have : (P.blockOf i).1 < (P.blockOf j).1 := hij
                have : (P.blockOf i).1 < (P.blockOf l).1 := hcond.1
                omega
              rw [v.2.1 l j hblk_eq, Matrix.one_apply_ne hlj, mul_zero]
            · have hXF0 : XF i l = 0 := by simp [XF, hcond]
              rw [hXF0, map_zero, zero_mul]
          · intro hj_abs
            exact absurd (Finset.mem_univ j) hj_abs
        rw [hsingle, ← sub_eq_add_neg]
        exact hx i j
  let boxSet : Set (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦
      if P.blockOf i < P.blockOf j then D
      else if i = j then {(1 : AdeleRing (𝓞 F) F)} else {(0 : AdeleRing (𝓞 F) F)}
  have hbox_comp : IsCompact boxSet := by
    refine isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ ?_
    split_ifs
    · exact hD_comp
    · exact isCompact_singleton
    · exact isCompact_singleton
  have hsum_cont : ∀ s : Finset ℕ,
      Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦ ∑ m ∈ s, (1 - M) ^ m) :=
    fun s ↦ s.induction_on continuous_zero fun m t hmt ih ↦ by
      have hp : Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦ (1 - M) ^ m) :=
        Continuous.pow (continuous_const.sub continuous_id) m
      have hadd : Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦
          (1 - M) ^ m + ∑ k ∈ t, (1 - M) ^ k) := hp.add ih
      simpa only [Finset.sum_insert hmt] using hadd
  have hemb : Topology.IsEmbedding
      (fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val) := by
    let g_inv : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) →
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ×
          (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))ᵐᵒᵖ :=
      fun M ↦ (M, MulOpposite.op (∑ m ∈ Finset.range P.numBlocks, (1 - M) ^ m))
    have hg_cont : Continuous g_inv :=
      continuous_id.prodMk (MulOpposite.continuous_op.comp (hsum_cont (Finset.range P.numBlocks)))
    refine Topology.IsEmbedding.of_comp
      ((Units.continuous_val :
        Continuous fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ g.val).comp continuous_subtype_val)
      hg_cont ?_
    have hcomp_eq : (g_inv ∘ fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val) =
        Units.embedProduct _ ∘ Subtype.val := by
      ext u : 1
      refine Prod.ext rfl (congrArg MulOpposite.op ?_)
      have hstrict : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → (u.1.val - 1) i j = 0 := by
        intro i j hij
        rcases lt_or_eq_of_le (not_lt.mp hij) with hlt | heq
        · have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt)
          simp [u.2.2.1 i j hlt, Matrix.one_apply_ne hne]
        · simp [u.2.1 i j heq.symm]
      have hneg_strict : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j →
          (1 - u.1.val) i j = 0 := fun i j hij ↦ by
        have h0 := hstrict i j hij
        change (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j - u.1.val i j = 0
        change u.1.val i j - (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j = 0 at h0
        rw [sub_eq_zero.mp h0, sub_self]
      have hpow0 := strictBlockUpper_pow_numBlocks_eq_zero P hneg_strict
      have hmul₁ : u.1.val * ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m = 1 := by
        simpa [sub_sub_cancel, hpow0] using mul_neg_geom_sum (1 - u.1.val) P.numBlocks
      have hu_inv : (u.1⁻¹).val = ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m := by
        calc (u.1⁻¹).val = (u.1⁻¹).val * (u.1.val *
              ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m) := by
              rw [hmul₁, Matrix.mul_one]
          _ = ((u.1⁻¹).val * u.1.val) *
              ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m := (Matrix.mul_assoc _ _ _).symm
          _ = ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m := by
              change (u.1.inv * u.1.val) * _ = _
              rw [u.1.inv_val, Matrix.one_mul]
      exact hu_inv.symm
    rw [hcomp_eq]
    exact Units.isEmbedding_embedProduct.comp Topology.IsEmbedding.subtypeVal
  let K_unip : Set (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) :=
    (fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val) ⁻¹' boxSet
  have hrange_cl : IsClosed (Set.range
      (fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val)) := by
    let S_inv : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) →
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
      fun M ↦ ∑ m ∈ Finset.range P.numBlocks, (1 - M) ^ m
    have hS_cont : Continuous S_inv := hsum_cont (Finset.range P.numBlocks)
    have hentry_M : ∀ i j : Fin n,
        Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦ M i j) :=
      fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    have hentry_S : ∀ i j : Fin n,
        Continuous (fun M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦ S_inv M i j) :=
      fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp hS_cont)
    have hset_eq : Set.range (fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val) =
        {M | M * S_inv M = 1} ∩ {M | S_inv M * M = 1} ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
          {M | M i j = (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j}) ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i), {M | M i j = 0}) ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
          {M | S_inv M i j = (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j}) ∩
        (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i), {M | S_inv M i j = 0}) := by
      ext M
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, rfl⟩
        have hstrict : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j → (u.1.val - 1) i j = 0 := by
          intro i j hij
          rcases lt_or_eq_of_le (not_lt.mp hij) with hlt | heq
          · have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt)
            simp [u.2.2.1 i j hlt, Matrix.one_apply_ne hne]
          · simp [u.2.1 i j heq.symm]
        have hneg_strict : ∀ i j : Fin n, ¬ P.blockOf i < P.blockOf j →
            (1 - u.1.val) i j = 0 := fun i j hij ↦ by
          have h0 := hstrict i j hij
          change (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j - u.1.val i j = 0
          change u.1.val i j - (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j = 0 at h0
          rw [sub_eq_zero.mp h0, sub_self]
        have hpow0 := strictBlockUpper_pow_numBlocks_eq_zero P hneg_strict
        have hmul₁ : u.1.val * ∑ m ∈ Finset.range P.numBlocks, (1 - u.1.val) ^ m = 1 := by
          simpa [sub_sub_cancel, hpow0] using mul_neg_geom_sum (1 - u.1.val) P.numBlocks
        have hu_inv : S_inv u.1.val = (u.1⁻¹).val := by
          symm
          calc (u.1⁻¹).val = (u.1⁻¹).val * (u.1.val * S_inv u.1.val) := by
                rw [hmul₁, Matrix.mul_one]
            _ = ((u.1⁻¹).val * u.1.val) * S_inv u.1.val := (Matrix.mul_assoc _ _ _).symm
            _ = S_inv u.1.val := by
                change (u.1.inv * u.1.val) * S_inv u.1.val = S_inv u.1.val
                rw [u.1.inv_val, Matrix.one_mul]
        rw [hu_inv]
        exact ⟨⟨⟨⟨⟨u.1.val_inv, u.1.inv_val⟩, u.2.1⟩, u.2.2.1⟩, u.2.2.2.1⟩, u.2.2.2.2⟩
      · rintro ⟨⟨⟨⟨⟨hm1, hm2⟩, hd1⟩, hl1⟩, hd2⟩, hl2⟩
        exact ⟨⟨⟨M, S_inv M, hm1, hm2⟩, hd1, hl1, hd2, hl2⟩, rfl⟩
    rw [hset_eq]
    have hc1 : IsClosed {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) | M * S_inv M = 1} :=
      isClosed_eq (continuous_id.mul hS_cont) continuous_const
    have hc2 : IsClosed {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) | S_inv M * M = 1} :=
      isClosed_eq (hS_cont.mul continuous_id) continuous_const
    have hc3 : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
        {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) |
          M i j = (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hentry_M i j) continuous_const
    have hc4 : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
        {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) | M i j = 0}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hentry_M i j) continuous_const
    have hc5 : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf i = P.blockOf j),
        {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) |
          S_inv M i j = (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hentry_S i j) continuous_const
    have hc6 : IsClosed (⋂ (i : Fin n) (j : Fin n) (_ : P.blockOf j < P.blockOf i),
        {M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) | S_inv M i j = 0}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hentry_S i j) continuous_const
    exact ((((hc1.inter hc2).inter hc3).inter hc4).inter hc5).inter hc6
  have hK_comp : IsCompact K_unip := by
    have hcl_emb : Topology.IsClosedEmbedding
        (fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦ u.1.val) :=
      ⟨hemb, hrange_cl⟩
    exact hcl_emb.isCompact_preimage hbox_comp
  let q_map : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) →
      RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P) :=
    Quotient.mk (QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P))
  have hsurj : q_map '' K_unip = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨u, rfl⟩ := Quotient.exists_rep z
    obtain ⟨γ, hγ_mem, hγD⟩ := hstep P.numBlocks u
    refine ⟨γ * u, ?_, ?_⟩
    · intro i _ j _
      dsimp only
      split_ifs with hij heq
      · exact hγD i j hij (by
          have : (P.blockOf j).1 < P.numBlocks := (P.blockOf j).2
          omega)
      · subst heq
        simpa using (γ * u).2.1 i i rfl
      · rcases lt_or_eq_of_le (not_lt.mp hij) with hlt | hblk_eq
        · simpa using (γ * u).2.2.1 i j hlt
        · simpa [Matrix.one_apply_ne heq] using (γ * u).2.1 i j hblk_eq.symm
    · refine @Quotient.sound _
        (QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P)) _ _ ?_
      change QuotientGroup.rightRel (rationalUnipotentSubgroup (𝓞 F) F P) (γ * u) u
      rw [QuotientGroup.rightRel_apply]
      change u * ((γ * u)⁻¹ : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) ∈
        rationalUnipotentSubgroup (𝓞 F) F P
      have hcancel : u * (γ * u)⁻¹ = γ⁻¹ := by group
      rw [hcancel]
      exact Subgroup.inv_mem _ hγ_mem
  exact isCompact_univ_iff.mp (hsurj ▸ hK_comp.image continuous_quot_mk)

end AdelicGLTopology

/-! ### 2. Discreteness and Proportionality of Right-Invariant Borel Coset Measures -/

section CosetMeasureUniqueness

private lemma countable_of_discrete_secondCountable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [DiscreteTopology X] : Countable X := by
  have _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hs_univ : s = Set.univ := by
    rw [← hs_dense.closure_eq]
    exact (isClosed_discrete s).closure_eq.symm
  have _ : Countable (Set.univ : Set X) := hs_univ ▸ hs_cnt.to_subtype
  exact (Equiv.Set.univ X).symm.countable_iff.mpr inferInstance

/-- **Proportionality of Right-Invariant Borel Coset Measures**: for any locally compact,
second-countable, Hausdorff topological group $G_0$, any discrete subgroup $\Lambda \le G_0$, and
any two finite, open-positive, right-$G_0$-invariant Borel measures $\mu_1, \mu_2$ on
$\Lambda \backslash G_0$, there exists a positive real scalar $c > 0$ such that
$\mu_1 = \mathrm{ENNReal.ofReal}\,c \bullet \mu_2$. -/
theorem rightInvariantCosetMeasure_eq_smul_of_discrete {G₀ : Type*} [Group G₀]
    [TopologicalSpace G₀] [IsTopologicalGroup G₀] [LocallyCompactSpace G₀]
    [SecondCountableTopology G₀] (Λ : Subgroup G₀) [DiscreteTopology Λ]
    (μ₁ μ₂ : @Measure (RightCosetQuotient Λ) (borel (RightCosetQuotient Λ)))
    (hpos₁ : @Measure.IsOpenPosMeasure _ _ (borel (RightCosetQuotient Λ)) μ₁)
    (hfin₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient Λ)) μ₁)
    (hinv₁ : @IsRightInvariantCosetMeasure G₀ _ Λ (borel (RightCosetQuotient Λ)) μ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _ (borel (RightCosetQuotient Λ)) μ₂)
    (hfin₂ : @IsFiniteMeasure _ (borel (RightCosetQuotient Λ)) μ₂)
    (hinv₂ : @IsRightInvariantCosetMeasure G₀ _ Λ (borel (RightCosetQuotient Λ)) μ₂) :
    let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
    ∃ c : ℝ, 0 < c ∧ μ₁ = ENNReal.ofReal c • μ₂ := by
  let _ : MeasurableSpace G₀ := borel G₀
  have _ : BorelSpace G₀ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
  have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩
  have _ : Countable Λ := countable_of_discrete_secondCountable
  let πΛ : G₀ → RightCosetQuotient Λ := Quotient.mk (QuotientGroup.rightRel Λ)
  have hπ_cont : Continuous πΛ := continuous_quot_mk
  have hπ_open : IsOpenMap πΛ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Λ
  have hone_open : IsOpen ({(1 : Λ)} : Set Λ) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := isOpen_induced_iff.mp hone_open
  have h1W₀ : (1 : G₀) ∈ W₀ := by
    have hmem : (1 : Λ) ∈ Subtype.val ⁻¹' W₀ := hW₀_pre ▸ Set.mem_singleton (1 : Λ)
    exact hmem
  have hW₀_inter : ∀ g ∈ W₀, g ∈ Λ → g = 1 := fun g hgW hgΛ ↦ by
    have hmem : (⟨g, hgΛ⟩ : Λ) ∈ ({(1 : Λ)} : Set Λ) := hW₀_pre ▸ hgW
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have hmul_cont : Continuous (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have hnhds : (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G₀), (1 : G₀)) :=
    (hW₀_open.preimage hmul_cont).mem_nhds (by simpa using h1W₀)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨V₁, hV₁_nhds, V₂, hV₂_nhds, hV_sub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨V, hV_sub_inter, hV_open, h1V⟩ := mem_nhds_iff.mp (Filter.inter_mem hV₁_nhds hV₂_nhds)
  have hVV : ∀ a ∈ V, ∀ b ∈ V, a * b⁻¹ ∈ W₀ := fun a ha b hb ↦ by
    have hm : (a, b) ∈ (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ :=
      hV_sub ⟨(hV_sub_inter ha).1, (hV_sub_inter hb).2⟩
    exact hm
  let U_at : G₀ → Set G₀ := fun x ↦ (· * x) '' V
  have hU_open : ∀ x : G₀, IsOpen (U_at x) := fun x ↦
    (Homeomorph.mulRight x).isOpenMap V hV_open
  have hx_mem : ∀ x : G₀, x ∈ U_at x := fun x ↦ ⟨1, h1V, one_mul x⟩
  have hπ_inj_U : ∀ x : G₀, Set.InjOn πΛ (U_at x) := by
    rintro x _ ⟨a, haV, rfl⟩ _ ⟨b, hbV, rfl⟩ heq
    have hrel : (b * x) * (a * x)⁻¹ ∈ Λ := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    have hsimp : (b * x) * (a * x)⁻¹ = b * a⁻¹ := by group
    rw [hsimp] at hrel
    have hba1 : b * a⁻¹ = 1 := hW₀_inter (b * a⁻¹) (hVV b hbV a haV) hrel
    rw [mul_inv_eq_one.mp hba1]
  obtain ⟨S_cov, hS_cnt, hS_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U_at hU_open
  have hS_univ : (⋃ x ∈ S_cov, U_at x) = Set.univ := by
    rw [hS_cov]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx_mem x⟩
  have hS_nonempty : S_cov.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hS_univ
    have hmem1 : (1 : G₀) ∈ (⋃ x ∈ (∅ : Set G₀), U_at x) := hS_univ ▸ Set.mem_univ 1
    simp at hmem1
  obtain ⟨x_seq, rfl⟩ := hS_cnt.exists_eq_range hS_nonempty
  let U : ℕ → Set G₀ := fun m ↦ U_at (x_seq m)
  have hU_m_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦ hU_open (x_seq m)
  have hU_m_cover : (⋃ m : ℕ, U m) = Set.univ := by
    ext g
    constructor
    · intro _
      exact Set.mem_univ g
    · intro hg
      obtain ⟨x, ⟨m, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hS_univ ▸ hg)
      exact Set.mem_iUnion.mpr ⟨m, hx⟩
  let VQ : ℕ → Set (RightCosetQuotient Λ) := fun m ↦ πΛ '' U m
  have hVQ_open : ∀ m : ℕ, IsOpen (VQ m) := fun m ↦ hπ_open (U m) (hU_m_open m)
  have hVQ_cover : ∀ z : RightCosetQuotient Λ, ∃ m : ℕ, z ∈ VQ m := fun z ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    have hg : g ∈ ⋃ m : ℕ, U m := hU_m_cover ▸ Set.mem_univ g
    obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp hg
    exact ⟨m, g, hgm, rfl⟩
  let locEquiv : ∀ m : ℕ, U m ≃ VQ m := fun m ↦
    Equiv.ofBijective
      (fun u ↦ ⟨πΛ u.1, u.1, u.2, rfl⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hπ_inj_U (x_seq m) u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨_, g, hgU, rfl⟩ ↦ ⟨⟨g, hgU⟩, rfl⟩⟩
  have hloc_symm_cont : ∀ m : ℕ, Continuous (fun v : VQ m ↦ ((locEquiv m).symm v).1) := by
    intro m
    refine continuous_def.mpr fun W hW ↦ ?_
    let W_U : Set (U m) := (Subtype.val : U m → G₀) ⁻¹' W
    have hWU_open : IsOpen W_U := hW.preimage continuous_subtype_val
    have hW_sub_open : IsOpen ((Subtype.val : U m → G₀) '' W_U) :=
      (hU_m_open m).isOpenMap_subtype_val W_U hWU_open
    have hQ_open : IsOpen (πΛ '' ((Subtype.val : U m → G₀) '' W_U)) :=
      hπ_open _ hW_sub_open
    have hpre_eq : (fun v : VQ m ↦ ((locEquiv m).symm v).1) ⁻¹' W =
        (Subtype.val : VQ m → RightCosetQuotient Λ) ⁻¹'
          (πΛ '' ((Subtype.val : U m → G₀) '' W_U)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hv
        refine ⟨((locEquiv m).symm v).1, ⟨(locEquiv m).symm v, hv, rfl⟩, ?_⟩
        exact congrArg Subtype.val ((locEquiv m).apply_symm_apply v)
      · rintro ⟨g, ⟨u, huW, rfl⟩, hπu⟩
        have heq_u : (locEquiv m).symm v = u := by
          apply (locEquiv m).injective
          rw [(locEquiv m).apply_symm_apply]
          exact Subtype.ext hπu.symm
        rwa [heq_u]
    rw [hpre_eq]
    exact hQ_open.preimage continuous_subtype_val
  classical
  let idxOf : RightCosetQuotient Λ → ℕ := fun z ↦ Nat.find (hVQ_cover z)
  let A_part : ℕ → Set (RightCosetQuotient Λ) := fun m ↦
    VQ m \ ⋃ k ∈ Finset.range m, VQ k
  have hA_meas : ∀ m : ℕ, MeasurableSet (A_part m) := fun m ↦
    (hVQ_open m).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun k _ ↦ (hVQ_open k).measurableSet)
  have hidx_iff : ∀ (z : RightCosetQuotient Λ) (m : ℕ), idxOf z = m ↔ z ∈ A_part m := by
    intro z m
    dsimp only [idxOf, A_part]
    rw [Nat.find_eq_iff (hVQ_cover z)]
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
  have hA_disj : Pairwise (Disjoint on A_part) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (((hidx_iff z m₁).mpr hz₁).symm.trans ((hidx_iff z m₂).mpr hz₂))
  have hA_iUnion : (⋃ m : ℕ, A_part m) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨idxOf z, (hidx_iff z _).mp rfl⟩
  let σ : RightCosetQuotient Λ → G₀ := fun z ↦
    ((locEquiv (idxOf z)).symm ⟨z, Nat.find_spec (hVQ_cover z)⟩).1
  have hπ_σ : ∀ z : RightCosetQuotient Λ, πΛ (σ z) = z := fun z ↦
    congrArg Subtype.val ((locEquiv (idxOf z)).apply_symm_apply _)
  have hσ_meas : Measurable σ := by
    intro B hB
    have hpre : σ ⁻¹' B = ⋃ m : ℕ, A_part m ∩
        (Subtype.val : VQ m → RightCosetQuotient Λ) ''
          ((fun v : VQ m ↦ ((locEquiv m).symm v).1) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
      constructor
      · intro hzB
        exact ⟨idxOf z, (hidx_iff z _).mp rfl, ⟨z, Nat.find_spec (hVQ_cover z)⟩, hzB, rfl⟩
      · rintro ⟨m, hzA, ⟨z', hz'V⟩, hz'B, rfl⟩
        have hm : idxOf z' = m := (hidx_iff z' m).mpr hzA
        subst hm
        exact hz'B
    rw [hpre]
    refine MeasurableSet.iUnion fun m ↦ (hA_meas m).inter ?_
    have hsub_meas : MeasurableSet ((fun v : VQ m ↦ ((locEquiv m).symm v).1) ⁻¹' B) :=
      (hloc_symm_cont m).measurable hB
    exact (MeasurableEmbedding.subtype_coe (hVQ_open m).measurableSet).measurableSet_image.mpr
      hsub_meas
  let liftM : Measure (RightCosetQuotient Λ) → Measure G₀ := fun μ ↦
    Measure.sum fun γ : Λ ↦ Measure.map (fun z ↦ (γ : G₀) * σ z) μ
  have hlift_apply : ∀ (μ : Measure (RightCosetQuotient Λ)) {B : Set G₀}, MeasurableSet B →
      liftM μ B = ∫⁻ z, (∑' γ : Λ, B.indicator 1 ((γ : G₀) * σ z)) ∂μ := by
    intro μ B hB
    have hmap_γ : ∀ γ : Λ, Measurable (fun z : RightCosetQuotient Λ ↦ (γ : G₀) * σ z) :=
      fun γ ↦ (continuous_const.mul continuous_id).measurable.comp hσ_meas
    rw [Measure.sum_apply _ hB]
    have h1 : ∀ γ : Λ, Measure.map (fun z ↦ (γ : G₀) * σ z) μ B =
        ∫⁻ z, B.indicator 1 ((γ : G₀) * σ z) ∂μ := fun γ ↦ by
      rw [Measure.map_apply (hmap_γ γ) hB, ← lintegral_indicator_one ((hmap_γ γ) hB)]
      rfl
    simp_rw [h1]
    exact (lintegral_tsum fun γ ↦
      (Measurable.indicator measurable_const hB).comp (hmap_γ γ) |>.aemeasurable).symm
  have hfiber_coset : ∀ (B : Set G₀) {g₁ g₂ : G₀}, πΛ g₁ = πΛ g₂ →
      (∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g₁)) =
        ∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * g₂) := by
    intro B g₁ g₂ heq
    have hrel : g₂ * g₁⁻¹ ∈ Λ :=
      QuotientGroup.rightRel_apply.mp (@Quotient.exact _ (QuotientGroup.rightRel Λ) _ _ heq)
    let lam₀ : Λ := ⟨g₂ * g₁⁻¹, hrel⟩
    rw [← (Equiv.mulRight lam₀).tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    have hmul : (((Equiv.mulRight lam₀ γ : Λ) : G₀) * g₁) = (γ : G₀) * g₂ := by
      change ((γ : G₀) * (g₂ * g₁⁻¹)) * g₁ = (γ : G₀) * g₂
      group
    rw [hmul]
  have hlift_local : ∀ (μ : Measure (RightCosetQuotient Λ)) (m : ℕ)
      {A : Set (RightCosetQuotient Λ)}, MeasurableSet A → A ⊆ VQ m →
      liftM μ (πΛ ⁻¹' A ∩ U m) = μ A := by
    intro μ m A hA hAV
    have hmeas_B : MeasurableSet (πΛ ⁻¹' A ∩ U m) :=
      (hπ_cont.measurable hA).inter (hU_m_open m).measurableSet
    rw [hlift_apply μ hmeas_B]
    have hpoint : ∀ z : RightCosetQuotient Λ,
        (∑' γ : Λ, (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          A.indicator 1 z := by
      intro z
      have hπ_γ : ∀ γ : Λ, πΛ ((γ : G₀) * σ z) = z := fun γ ↦ by
        refine (show πΛ ((γ : G₀) * σ z) = πΛ (σ z) from ?_).trans (hπ_σ z)
        refine @Quotient.sound _ (QuotientGroup.rightRel Λ) _ _ ?_
        change QuotientGroup.rightRel Λ ((γ : G₀) * σ z) (σ z)
        rw [QuotientGroup.rightRel_apply]
        have hc : (σ z) * ((γ : G₀) * σ z)⁻¹ = (γ : G₀)⁻¹ := by group
        rw [hc]
        exact Subgroup.inv_mem _ γ.2
      by_cases hzA : z ∈ A
      · obtain ⟨u, huU, hπu⟩ := hAV hzA
        have hrel : u * (σ z)⁻¹ ∈ Λ :=
          QuotientGroup.rightRel_apply.mp
            (@Quotient.exact _ (QuotientGroup.rightRel Λ) (σ z) u ((hπ_σ z).trans hπu.symm))
        let γ₀ : Λ := ⟨u * (σ z)⁻¹, hrel⟩
        have hγ₀_eq : (γ₀ : G₀) * σ z = u := inv_mul_cancel_right _ _
        have hu_mem : u ∈ πΛ ⁻¹' A ∩ U m := ⟨by simpa [hπu] using hzA, huU⟩
        have hsingle : HasSum
            (fun γ : Λ ↦ (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z))
            ((πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ₀ : G₀) * σ z)) := by
          refine hasSum_single γ₀ fun γ hγγ₀ ↦ ?_
          refine Set.indicator_of_notMem (fun hmem ↦ hγγ₀ ?_) _
          have heq_gu : (γ : G₀) * σ z = u :=
            hπ_inj_U (x_seq m) hmem.2 huU ((hπ_γ γ).trans hπu.symm)
          apply Subtype.ext
          calc (γ : G₀) = ((γ : G₀) * σ z) * (σ z)⁻¹ := by group
            _ = u * (σ z)⁻¹ := by rw [heq_gu]
        rw [hsingle.tsum_eq, hγ₀_eq, Set.indicator_of_mem hu_mem,
          Set.indicator_of_mem hzA, Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem hzA]
        have hzero_fun :
            (fun γ : Λ ↦ (πΛ ⁻¹' A ∩ U m).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
              fun _ ↦ 0 := by
          funext γ
          refine Set.indicator_of_notMem (fun hmem ↦ hzA ?_) _
          have hpreA : πΛ ((γ : G₀) * σ z) ∈ A := hmem.1
          rwa [hπ_γ γ] at hpreA
        rw [hzero_fun, tsum_zero]
    simp_rw [hpoint]
    exact lintegral_indicator_one hA
  have hrm_cont : ∀ g₀ : G₀, Continuous (rightMulCoset Λ g₀) := fun g₀ ↦ by
    refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
    have hcomp : rightMulCoset Λ g₀ ∘ πΛ = fun x ↦ πΛ (x * g₀) :=
      funext fun x ↦ rightMulCoset_mk Λ g₀ x
    exact hW.preimage (hcomp.symm ▸ hπ_cont.comp (continuous_id.mul continuous_const))
  have hlift_right_inv : ∀ (μ : Measure (RightCosetQuotient Λ)),
      IsRightInvariantCosetMeasure Λ μ →
      ∀ g₀ : G₀, Measure.map (· * g₀) (liftM μ) = liftM μ := by
    intro μ hinv g₀
    ext B hB
    have hmeas_mul : Measurable (· * g₀) := (Homeomorph.mulRight g₀).continuous.measurable
    rw [Measure.map_apply hmeas_mul hB, hlift_apply μ (hmeas_mul hB), hlift_apply μ hB]
    let FB : RightCosetQuotient Λ → ℝ≥0∞ :=
      fun w ↦ ∑' γ : Λ, B.indicator 1 ((γ : G₀) * σ w)
    have hFB_meas : Measurable FB :=
      Measurable.tsum fun γ ↦
        (Measurable.indicator measurable_const hB).comp
          ((continuous_const.mul continuous_id).measurable.comp hσ_meas)
    have hshift : ∀ z : RightCosetQuotient Λ,
        (∑' γ : Λ, ((· * g₀) ⁻¹' B).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          FB (rightMulCoset Λ g₀ z) := by
      intro z
      have h1 : (∑' γ : Λ, ((· * g₀) ⁻¹' B).indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * σ z)) =
          ∑' γ : Λ, B.indicator (1 : G₀ → ℝ≥0∞) ((γ : G₀) * (σ z * g₀)) := by
        refine tsum_congr fun γ ↦ ?_
        change B.indicator (1 : G₀ → ℝ≥0∞) (((γ : G₀) * σ z) * g₀) = _
        rw [mul_assoc]
      rw [h1]
      refine hfiber_coset B ?_
      have hπ1 : πΛ (σ z * g₀) = rightMulCoset Λ g₀ z :=
        (rightMulCoset_mk Λ g₀ (σ z)).symm.trans (congrArg (rightMulCoset Λ g₀) (hπ_σ z))
      exact hπ1.trans (hπ_σ _).symm
    simp_rw [hshift]
    have hmap_eq : ∫⁻ z, FB (rightMulCoset Λ g₀ z) ∂μ =
        ∫⁻ w, FB w ∂Measure.map (rightMulCoset Λ g₀) μ :=
      (lintegral_map hFB_meas (hrm_cont g₀).measurable).symm
    rw [hmap_eq, hinv g₀]
  have hlift_haar : ∀ (μ : Measure (RightCosetQuotient Λ)),
      Measure.IsOpenPosMeasure μ → IsFiniteMeasure μ → IsRightInvariantCosetMeasure Λ μ →
      Measure.IsHaarMeasure (liftM μ).inv := by
    intro μ hpos hfin hinv
    have _ : Measure.IsMulLeftInvariant (liftM μ).inv := by
      refine ⟨fun x ↦ ?_⟩
      change Measure.map (x * ·) (Measure.map Inv.inv (liftM μ)) = Measure.map Inv.inv (liftM μ)
      have hml : Measurable (x * ·) := (continuous_const.mul continuous_id).measurable
      have hmr : Measurable (· * x⁻¹) := (continuous_id.mul continuous_const).measurable
      rw [Measure.map_map hml continuous_inv.measurable]
      have hfun : ((x * ·) ∘ (Inv.inv : G₀ → G₀)) = Inv.inv ∘ (· * x⁻¹) := by
        ext g
        change x * g⁻¹ = (g * x⁻¹)⁻¹
        group
      rw [hfun, ← Measure.map_map continuous_inv.measurable hmr, hlift_right_inv μ hinv x⁻¹]
    have _ : IsFiniteMeasureOnCompacts (liftM μ).inv := by
      refine ⟨fun K hK ↦ ?_⟩
      change Measure.map Inv.inv (liftM μ) K < ⊤
      have hKinv : IsCompact K⁻¹ := hK.inv
      have hsub_cov : K⁻¹ ⊆ ⋃ m : ℕ, U m := by
        rw [hU_m_cover]
        exact Set.subset_univ _
      obtain ⟨F_fin, hF_sub⟩ := hKinv.elim_finite_subcover U hU_m_open hsub_cov
      have hval_le : Measure.map Inv.inv (liftM μ) K ≤
          ∑ m ∈ F_fin, liftM μ (U m) := by
        calc Measure.map Inv.inv (liftM μ) K
            ≤ Measure.map Inv.inv (liftM μ) ((Inv.inv : G₀ → G₀) ⁻¹' (⋃ m ∈ F_fin, U m)) := by
              refine measure_mono fun g hg ↦ ?_
              change g⁻¹ ∈ ⋃ m ∈ F_fin, U m
              exact hF_sub (Set.inv_mem_inv.mpr hg)
          _ = liftM μ (⋃ m ∈ F_fin, U m) := by
              have hmeas_union : MeasurableSet (⋃ m ∈ F_fin, U m) :=
                Finset.measurableSet_biUnion _ fun m _ ↦ (hU_m_open m).measurableSet
              rw [Measure.map_apply continuous_inv.measurable
                (hmeas_union.preimage continuous_inv.measurable)]
              congr 1
              ext g
              simp
          _ ≤ ∑ m ∈ F_fin, liftM μ (U m) := measure_biUnion_finset_le F_fin U
      refine hval_le.trans_lt (ENNReal.sum_lt_top.mpr fun m _ ↦ ?_)
      have hUm_eq : U m = πΛ ⁻¹' VQ m ∩ U m := by
        ext g
        simp only [VQ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        exact ⟨fun hg ↦ ⟨⟨g, hg, rfl⟩, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩
      rw [hUm_eq, hlift_local μ m (hVQ_open m).measurableSet Subset.rfl]
      exact (measure_mono (Set.subset_univ _)).trans_lt hfin.measure_univ_lt_top
    have _ : Measure.IsOpenPosMeasure (liftM μ).inv := by
      refine ⟨fun O hO hOne ↦ ?_⟩
      obtain ⟨g₀, hg₀⟩ := hOne
      have hOinv_open : IsOpen O⁻¹ := hO.inv
      have hg₀_univ : g₀⁻¹ ∈ ⋃ m : ℕ, U m := hU_m_cover ▸ Set.mem_univ g₀⁻¹
      obtain ⟨m, hgm⟩ := Set.mem_iUnion.mp hg₀_univ
      let O₁ : Set G₀ := O⁻¹ ∩ U m
      have hO₁_open : IsOpen O₁ := hOinv_open.inter (hU_m_open m)
      have hO₁_ne : O₁.Nonempty := ⟨g₀⁻¹, Set.inv_mem_inv.mpr hg₀, hgm⟩
      have hO₁_eq : πΛ ⁻¹' (πΛ '' O₁) ∩ U m = O₁ := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        refine ⟨?_, fun hg ↦ ⟨⟨g, hg, rfl⟩, hg.2⟩⟩
        rintro ⟨⟨y, hyO₁, hπ_eq⟩, hgU⟩
        have hyg : y = g := hπ_inj_U (x_seq m) hyO₁.2 hgU hπ_eq
        rwa [← hyg]
      have hmap_O : (liftM μ).inv O = liftM μ O⁻¹ := by
        change Measure.map Inv.inv (liftM μ) O = liftM μ O⁻¹
        rw [Measure.map_apply continuous_inv.measurable hO.measurableSet]
        rfl
      rw [hmap_O]
      have hpos_Q : 0 < μ (πΛ '' O₁) :=
        pos_iff_ne_zero.mpr (@Measure.IsOpenPosMeasure.open_pos _ _ _ μ hpos (πΛ '' O₁)
          (hπ_open O₁ hO₁_open) (hO₁_ne.image πΛ))
      have hle_O : μ (πΛ '' O₁) ≤ liftM μ O⁻¹ := by
        rw [← hlift_local μ m (hπ_open O₁ hO₁_open).measurableSet
          (Set.image_mono Set.inter_subset_right), hO₁_eq]
        exact measure_mono Set.inter_subset_left
      exact (hpos_Q.trans_le hle_O).ne'
    exact {}
  have _ : Measure.IsHaarMeasure (liftM μ₁).inv := hlift_haar μ₁ hpos₁ hfin₁ hinv₁
  have _ : Measure.IsHaarMeasure (liftM μ₂).inv := hlift_haar μ₂ hpos₂ hfin₂ hinv₂
  let c₀ : ℝ≥0 := Measure.haarScalarFactor (liftM μ₁).inv (liftM μ₂).inv
  have hc₀_pos : 0 < c₀ := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hinv_eq : (liftM μ₁).inv = c₀ • (liftM μ₂).inv :=
    Measure.isMulLeftInvariant_eq_smul (liftM μ₁).inv (liftM μ₂).inv
  have hlift_eq : liftM μ₁ = (c₀ : ℝ≥0∞) • liftM μ₂ := by
    have hmap := congrArg (Measure.map (Inv.inv : G₀ → G₀)) hinv_eq
    change Measure.map Inv.inv (Measure.map Inv.inv (liftM μ₁)) =
      Measure.map Inv.inv ((c₀ : ℝ≥0∞) • (liftM μ₂).inv) at hmap
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable,
      Measure.map_smul (c₀ : ℝ≥0∞) continuous_inv.measurable.aemeasurable] at hmap
    change Measure.map (Inv.inv ∘ Inv.inv) (liftM μ₁) =
      (c₀ : ℝ≥0∞) • Measure.map Inv.inv (Measure.map Inv.inv (liftM μ₂)) at hmap
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap
    have hid : (Inv.inv ∘ Inv.inv : G₀ → G₀) = id := funext inv_inv
    simpa only [hid, Measure.map_id] using hmap
  refine ⟨(c₀ : ℝ), hc₀_pos, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  ext E hE
  have hE_union : E = ⋃ m : ℕ, E ∩ A_part m := by
    rw [← Set.inter_iUnion, hA_iUnion, Set.inter_univ]
  have hEA_disj : Pairwise (Disjoint on fun m : ℕ ↦ E ∩ A_part m) := fun m₁ m₂ hne ↦
    (hA_disj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hEA_meas : ∀ m : ℕ, MeasurableSet (E ∩ A_part m) := fun m ↦ hE.inter (hA_meas m)
  have hEA_sub : ∀ m : ℕ, E ∩ A_part m ⊆ VQ m := fun m ↦
    Set.inter_subset_right.trans Set.sdiff_subset
  calc μ₁ E
      = μ₁ (⋃ m : ℕ, E ∩ A_part m) := congrArg μ₁ hE_union
    _ = ∑' m : ℕ, μ₁ (E ∩ A_part m) := measure_iUnion hEA_disj hEA_meas
    _ = ∑' m : ℕ, liftM μ₁ (πΛ ⁻¹' (E ∩ A_part m) ∩ U m) := by
        refine tsum_congr fun m ↦ (hlift_local μ₁ m (hEA_meas m) (hEA_sub m)).symm
    _ = ∑' m : ℕ, (c₀ : ℝ≥0∞) * liftM μ₂ (πΛ ⁻¹' (E ∩ A_part m) ∩ U m) := by
        refine tsum_congr fun m ↦ ?_
        rw [hlift_eq]
        rfl
    _ = (c₀ : ℝ≥0∞) * ∑' m : ℕ, μ₂ (E ∩ A_part m) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun m ↦ hlift_local μ₂ m (hEA_meas m) (hEA_sub m)
    _ = ((c₀ : ℝ≥0∞) • μ₂) E := by
        rw [← measure_iUnion hEA_disj hEA_meas, ← hE_union]
        rfl

/-- Any two finite, open-positive, right-invariant Borel measures on the unipotent coset quotient
$N_P(F) \backslash N_P(\mathbb{A}_F)$ differ by a positive real scalar factor. -/
theorem rationalUnipotentMeasure_eq_smul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (P : ParabolicBlockPartition n)
    (μ₁ μ₂ : @Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))))
    (hpos₁ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₁)
    (hfin₁ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₁)
    (hinv₁ : @IsRightInvariantCosetMeasure _ _ (rationalUnipotentSubgroup (𝓞 F) F P)
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₂)
    (hfin₂ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₂)
    (hinv₂ : @IsRightInvariantCosetMeasure _ _ (rationalUnipotentSubgroup (𝓞 F) F P)
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μ₂) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
      borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
    ∃ c : ℝ, 0 < c ∧ μ₁ = ENNReal.ofReal c • μ₂ := by
  have _ : LocallyCompactSpace (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_adelicBlockUnipotent F P
  have _ : SecondCountableTopology (blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)) :=
    secondCountableTopology_adelicBlockUnipotent F P
  have _ : DiscreteTopology (rationalUnipotentSubgroup (𝓞 F) F P) := by
    let f : rationalUnipotentSubgroup (𝓞 F) F P →
        Fin n → Fin n → AdeleRing.principalSubgroup (𝓞 F) F :=
      fun γ i j ↦ ⟨γ.1.1.val i j, by
        obtain ⟨u₀, _, hu₀_eq⟩ := mem_rationalUnipotentSubgroup_iff.mp γ.2
        rw [← hu₀_eq]
        exact ⟨u₀.val i j, rfl⟩⟩
    have hf_cont : Continuous f := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
      exact (continuous_apply j).comp
        ((continuous_apply i).comp
          ((Units.continuous_val :
            Continuous fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ g.val).comp
            (continuous_subtype_val.comp continuous_subtype_val)))
    have hf_inj : Function.Injective f := fun γ₁ γ₂ h ↦
      Subtype.ext <| Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦
        congrArg Subtype.val (congrFun (congrFun h i) j)
    have _ : DiscreteTopology (Fin n → Fin n → AdeleRing.principalSubgroup (𝓞 F) F) := by
      rw [discreteTopology_iff_forall_isOpen]
      intro S
      have hS : S = ⋃ g ∈ S, Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ {g i j} := by
        ext h
        constructor
        · intro hh
          exact Set.mem_biUnion hh fun _ _ _ _ ↦ rfl
        · simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
            forall_true_left]
          rintro ⟨g, hgS, hgh⟩
          convert hgS
          funext i j
          exact hgh i j
      rw [hS]
      refine isOpen_biUnion fun g _ ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ ?_
      exact isOpen_set_pi Set.finite_univ fun j _ ↦ isOpen_discrete _
    exact DiscreteTopology.of_continuous_injective hf_cont hf_inj
  exact rightInvariantCosetMeasure_eq_smul_of_discrete
    (rationalUnipotentSubgroup (𝓞 F) F P) μ₁ μ₂ hpos₁ hfin₁ hinv₁ hpos₂ hfin₂ hinv₂

end CosetMeasureUniqueness

end AutomorphicForm.RankinSelberg
end PaperLib
