/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AutomorphicQuotient

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Projective Automorphic Measure Uniqueness, Unitary Schur Lemma, and Petersson Intertwining

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AutomorphicQuotient`,
this module proves proportionality of finite open-positive right-invariant Borel measures on the
projective automorphic quotient $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash
\mathrm{GL}_n(\mathbb{A}_F)$, establishes the infinite-dimensional unitary Schur lemma via the
real continuous functional calculus on Hilbert spaces, and derives the Petersson inner-product
intertwining criterion for unitary cuspidal automorphic representations:

1. **Projective automorphic coset measure uniqueness**:
   `AutomorphicForm.projectiveAutomorphicMeasure_eq_smul`.
2. **Infinite-dimensional unitary Schur's lemma and Petersson intertwining criterion**:
   `AutomorphicForm.nonempty_equiv_of_intertwining_ne_zero` and
   `AutomorphicForm.nonempty_equiv_of_petersson_pairing_ne_zero`.

## Main declarations

- `AutomorphicForm.projectiveAutomorphicMeasure_eq_smul`.
- `AutomorphicForm.nonempty_equiv_of_intertwining_ne_zero`,
  `AutomorphicForm.nonempty_equiv_of_petersson_pairing_ne_zero`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set Topology
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ComplexStarModule ENNReal InnerProductSpace
open scoped Matrix MatrixGroups NNReal _root_.NumberField nonZeroDivisors Pointwise

namespace AutomorphicForm.RankinSelberg

/-! ### 1. Projective Automorphic Coset Measure Uniqueness -/

section ProjectiveMeasureUniqueness

private lemma normal_scalarRange {A : Type*} [CommRing A] (n : ℕ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n)).range : Subgroup (GL (Fin n) A)).Normal := by
  refine ⟨fun m hm g ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hm
  refine ⟨z, Units.ext ?_⟩
  have hcomm : g.val * Matrix.diagonal (fun _ : Fin n ↦ (z : A)) =
      Matrix.diagonal (fun _ : Fin n ↦ (z : A)) * g.val := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  calc Matrix.diagonal (fun _ : Fin n ↦ (z : A))
      = Matrix.diagonal (fun _ : Fin n ↦ (z : A)) * (g.val * (g⁻¹).val) := by
          change Matrix.diagonal (fun _ : Fin n ↦ (z : A)) =
            Matrix.diagonal (fun _ : Fin n ↦ (z : A)) * (g.val * g.inv)
          rw [g.val_inv, Matrix.mul_one]
    _ = (Matrix.diagonal (fun _ : Fin n ↦ (z : A)) * g.val) * (g⁻¹).val :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (g * Matrix.GeneralLinearGroup.scalar (Fin n) z * g⁻¹).val := by
          rw [← hcomm]
          rfl

private lemma isClosed_scalarRange {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (((Matrix.GeneralLinearGroup.scalar (Fin n)).range :
      Subgroup (GL (Fin n) A)) : Set (GL (Fin n) A)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hentry : ∀ i j : Fin n, Continuous (fun g : GL (Fin n) A ↦ g.val i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun g : GL (Fin n) A ↦ g.val))
  have hset : (((Matrix.GeneralLinearGroup.scalar (Fin n)).range :
      Subgroup (GL (Fin n) A)) : Set (GL (Fin n) A)) =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {g : GL (Fin n) A | g.val i j = 0}) ∩
      (⋂ i : Fin n, {g : GL (Fin n) A | g.val i i = g.val i₀ i₀}) := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · change Matrix.diagonal (fun _ : Fin n ↦ (z : A)) i j = 0
        exact Matrix.diagonal_apply_ne _ hij
      · change Matrix.diagonal (fun _ : Fin n ↦ (z : A)) i i =
          Matrix.diagonal (fun _ : Fin n ↦ (z : A)) i₀ i₀
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rintro ⟨hoff, hdiag⟩
      have hmul_one : g.val i₀ i₀ * (g⁻¹).val i₀ i₀ = 1 := by
        have h1 := congrFun (congrFun g.val_inv i₀) i₀
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single i₀] at h1
        · exact h1
        · intro k _ hki₀
          rw [hoff i₀ k hki₀.symm, zero_mul]
        · intro habs
          exact absurd (Finset.mem_univ i₀) habs
      let z : Aˣ := ⟨g.val i₀ i₀, (g⁻¹).val i₀ i₀, hmul_one, mul_comm (g.val i₀ i₀) _ ▸ hmul_one⟩
      refine ⟨z, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
      by_cases hij : i = j
      · subst hij
        change Matrix.diagonal (fun _ : Fin n ↦ (z : A)) i i = g.val i i
        rw [Matrix.diagonal_apply_eq]
        exact (hdiag i).symm
      · change Matrix.diagonal (fun _ : Fin n ↦ (z : A)) i j = g.val i j
        rw [Matrix.diagonal_apply_ne _ hij, hoff i j hij]
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (hentry i j) continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_eq (hentry i i) (hentry i₀ i₀))

private lemma t2Space_quotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) (hN : IsClosed (N : Set G)) :
    T2Space (G ⧸ N) := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hnotMem : g₁⁻¹ * g₂ ∉ N := fun hmem ↦ hne (QuotientGroup.eq.mpr hmem)
  have hopen_pair : IsOpen ((fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G)ᶜ) :=
    hN.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)
  have hnhds : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G)ᶜ ∈ 𝓝 (g₁, g₂) :=
    hopen_pair.mem_nhds hnotMem
  rw [nhds_prod_eq] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨V₁, hV₁_sub, hV₁_open, hg₁V⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂_sub, hV₂_open, hg₂V⟩ := mem_nhds_iff.mp hU₂
  refine ⟨QuotientGroup.mk '' V₁, QuotientGroup.mk '' V₂,
    QuotientGroup.isOpenMap_coe V₁ hV₁_open, QuotientGroup.isOpenMap_coe V₂ hV₂_open,
    ⟨g₁, hg₁V, rfl⟩, ⟨g₂, hg₂V, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hmemN : x₁⁻¹ * x₂ ∈ N := QuotientGroup.eq.mp heq.symm
  have hm : (x₁, x₂) ∈ (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G)ᶜ :=
    hsub ⟨hV₁_sub hx₁, hV₂_sub hx₂⟩
  exact hm hmemN

private lemma locallyCompactSpace_quotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (N : Subgroup G)
    (hN : IsClosed (N : Set G)) :
    LocallyCompactSpace (G ⧸ N) := by
  have _ : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed N hN
  have _ : WeaklyLocallyCompactSpace (G ⧸ N) := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g
    exact ⟨QuotientGroup.mk '' K, hK_comp.image QuotientGroup.continuous_mk,
      QuotientGroup.isOpenMap_coe.image_mem_nhds hK_nhds⟩
  infer_instance

/-- Any two finite, open-positive, right-invariant Borel measures on the projective automorphic
quotient $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$ differ by a
positive real scalar factor. -/
theorem projectiveAutomorphicMeasure_eq_smul {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (μ₁ μ₂ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (hpos₁ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₁)
    (hfin₁ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₁)
    (hinv₁ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₂)
    (hfin₂ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₂)
    (hinv₂ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₂) :
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    ∃ c : ℝ, 0 < c ∧ μ₁ = ENNReal.ofReal c • μ₂ := by
  let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
    borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
  by_cases hn0 : n = 0
  · subst hn0
    have hsub_G : Subsingleton (GL (Fin 0) (AdeleRing (𝓞 F) F)) :=
      ⟨fun g₁ g₂ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    have hsub_Q : Subsingleton (RightCosetQuotient (projectiveAutomorphicSubgroup F 0)) :=
      ⟨fun q₁ q₂ ↦ by
        obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
        rw [hsub_G.elim g₁ g₂]⟩
    let q₀ : RightCosetQuotient (projectiveAutomorphicSubgroup F 0) := Quotient.mk _ 1
    have hpos_u₁ : 0 < μ₁ Set.univ :=
      pos_iff_ne_zero.mpr
        (@Measure.IsOpenPosMeasure.open_pos _ _ _ μ₁ hpos₁ Set.univ isOpen_univ ⟨q₀, trivial⟩)
    have hpos_u₂ : 0 < μ₂ Set.univ :=
      pos_iff_ne_zero.mpr
        (@Measure.IsOpenPosMeasure.open_pos _ _ _ μ₂ hpos₂ Set.univ isOpen_univ ⟨q₀, trivial⟩)
    have hlt_u₁ : μ₁ Set.univ < ⊤ := hfin₁.measure_univ_lt_top
    have hlt_u₂ : μ₂ Set.univ < ⊤ := hfin₂.measure_univ_lt_top
    let c : ℝ := (μ₁ Set.univ / μ₂ Set.univ).toReal
    have hc_div_pos : 0 < μ₁ Set.univ / μ₂ Set.univ :=
      ENNReal.div_pos hpos_u₁.ne' hlt_u₂.ne
    have hc_div_lt : μ₁ Set.univ / μ₂ Set.univ < ⊤ :=
      ENNReal.div_lt_top hlt_u₁.ne hpos_u₂.ne'
    have hc_pos : 0 < c := ENNReal.toReal_pos hc_div_pos.ne' hc_div_lt.ne
    refine ⟨c, hc_pos, ?_⟩
    rw [ENNReal.ofReal_toReal hc_div_lt.ne]
    ext E _
    by_cases hE : E.Nonempty
    · obtain ⟨x, hx⟩ := hE
      have hE_univ : E = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ hsub_Q.elim x y ▸ hx
      rw [hE_univ]
      change μ₁ Set.univ = (μ₁ Set.univ / μ₂ Set.univ) * μ₂ Set.univ
      exact (ENNReal.div_mul_cancel hpos_u₂.ne' hlt_u₂.ne).symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty, smul_apply, measure_empty,
        smul_zero]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have _ : Nontrivial (AdeleRing (𝓞 F) F) :=
      show Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) from inferInstance
    let G := GL (Fin n) (AdeleRing (𝓞 F) F)
    have _ : LocallyCompactSpace G :=
      AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
    have _ : SecondCountableTopology G :=
      AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
    let Z : Subgroup G := (Matrix.GeneralLinearGroup.scalar (Fin n)).range
    have _ : Z.Normal := normal_scalarRange n
    have hZ_cl : IsClosed (Z : Set G) := isClosed_scalarRange hn
    let G₀ := G ⧸ Z
    have _ : T2Space G₀ := t2Space_quotient_of_isClosed Z hZ_cl
    have _ : LocallyCompactSpace G₀ := locallyCompactSpace_quotient_of_isClosed Z hZ_cl
    have _ : SecondCountableTopology G₀ :=
      Topology.IsOpenQuotientMap.secondCountableTopology
        ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk, QuotientGroup.isOpenMap_coe⟩
    let qZ : G →* G₀ := QuotientGroup.mk' Z
    let Λ : Subgroup G₀ := (rationalGLSubgroup (𝓞 F) F n).map qZ
    have _ : DiscreteTopology Λ := by
      let i₀ : Fin n := ⟨0, hn⟩
      have h0_open : IsOpen ({(0 : AdeleRing.principalSubgroup (𝓞 F) F)} :
          Set (AdeleRing.principalSubgroup (𝓞 F) F)) := isOpen_discrete _
      obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := isOpen_induced_iff.mp h0_open
      have h0U₀ : (0 : AdeleRing (𝓞 F) F) ∈ U₀ := by
        have hm : (0 : AdeleRing.principalSubgroup (𝓞 F) F) ∈ Subtype.val ⁻¹' U₀ :=
          hU₀_pre ▸ Set.mem_singleton _
        exact hm
      have hU₀_rat : ∀ x : F, algebraMap F (AdeleRing (𝓞 F) F) x ∈ U₀ → x = 0 := fun x hxU ↦ by
        have hm : (⟨algebraMap F (AdeleRing (𝓞 F) F) x, ⟨x, rfl⟩⟩ :
            AdeleRing.principalSubgroup (𝓞 F) F) ∈
            ({(0 : AdeleRing.principalSubgroup (𝓞 F) F)} : Set _) := hU₀_pre ▸ hxU
        have h0_eq : algebraMap F (AdeleRing (𝓞 F) F) x = 0 :=
          congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
        exact (RingHom.injective (algebraMap F (AdeleRing (𝓞 F) F)))
          (h0_eq.trans (map_zero _).symm)
      let Ω : Set G := ⋂ (i : Fin n) (j : Fin n),
        {g : G | (g⁻¹).val i₀ i₀ * g.val i j -
          (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j ∈ U₀}
      have hΩ_open : IsOpen Ω := by
        refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
        have hc1 : Continuous (fun g : G ↦ (g⁻¹).val i₀ i₀) :=
          (continuous_apply i₀).comp ((continuous_apply i₀).comp
            (Units.continuous_coe_inv : Continuous fun g : G ↦ (g⁻¹).val))
        have hc2 : Continuous (fun g : G ↦ g.val i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp
            (Units.continuous_val : Continuous fun g : G ↦ g.val))
        exact hU₀_open.preimage ((hc1.mul hc2).sub continuous_const)
      have h1Ω : (1 : G) ∈ Ω := by
        simp only [Ω, Set.mem_iInter, Set.mem_ofPred_eq, inv_one, Units.val_one,
          Matrix.one_apply_eq, one_mul, sub_self]
        intro _ _
        exact h0U₀
      have hΩ_inter : (qZ '' Ω) ∩ (Λ : Set G₀) = {(1 : G₀)} := by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨g, hgΩ, rfl⟩, ⟨_, ⟨γ, rfl⟩, hq_eq⟩⟩
          have hrel : (rationalGLHom (𝓞 F) F n γ)⁻¹ * g ∈ Z :=
            QuotientGroup.eq.mp hq_eq
          obtain ⟨z, hz_eq⟩ := hrel
          have hg_eq : g = Matrix.GeneralLinearGroup.scalar (Fin n) z *
              rationalGLHom (𝓞 F) F n γ := by
            have hcomm : rationalGLHom (𝓞 F) F n γ * Matrix.GeneralLinearGroup.scalar (Fin n) z =
                Matrix.GeneralLinearGroup.scalar (Fin n) z * rationalGLHom (𝓞 F) F n γ := by
              apply Units.ext
              ext i j
              change ((rationalGLHom (𝓞 F) F n γ).val *
                Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F))) i j =
                (Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) *
                  (rationalGLHom (𝓞 F) F n γ).val) i j
              rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
            calc g = rationalGLHom (𝓞 F) F n γ *
                  ((rationalGLHom (𝓞 F) F n γ)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
              _ = rationalGLHom (𝓞 F) F n γ * Matrix.GeneralLinearGroup.scalar (Fin n) z := by
                  rw [← hz_eq]
              _ = Matrix.GeneralLinearGroup.scalar (Fin n) z * rationalGLHom (𝓞 F) F n γ := hcomm
          have hprod_ij : ∀ i j : Fin n,
              (γ⁻¹).val i₀ i₀ * γ.val i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
            intro i j
            have hg_ij : (g⁻¹).val i₀ i₀ * g.val i j -
                (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j ∈ U₀ :=
              Set.mem_iInter.mp (Set.mem_iInter.mp hgΩ i) j
            have hval_ij : g.val i j = (z : AdeleRing (𝓞 F) F) *
                algebraMap F (AdeleRing (𝓞 F) F) (γ.val i j) := by
              rw [hg_eq]
              change (Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) *
                (rationalGLHom (𝓞 F) F n γ).val) i j = _
              rw [Matrix.diagonal_mul, rationalGLHom_val_apply]
            have hinv_00 : (g⁻¹).val i₀ i₀ = ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
                algebraMap F (AdeleRing (𝓞 F) F) ((γ⁻¹).val i₀ i₀) := by
              have hgi : g⁻¹ = rationalGLHom (𝓞 F) F n γ⁻¹ *
                  Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹ := by
                rw [hg_eq, _root_.mul_inv_rev, map_inv, map_inv]
              rw [hgi]
              change ((rationalGLHom (𝓞 F) F n γ⁻¹).val *
                Matrix.diagonal (fun _ : Fin n ↦
                  ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F))) i₀ i₀ = _
              rw [Matrix.mul_diagonal, rationalGLHom_val_apply, mul_comm]
            have hcancel : (g⁻¹).val i₀ i₀ * g.val i j =
                algebraMap F (AdeleRing (𝓞 F) F) ((γ⁻¹).val i₀ i₀ * γ.val i j) := by
              rw [hinv_00, hval_ij, map_mul]
              have hz_one : ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
                  (z : AdeleRing (𝓞 F) F) = 1 := Units.inv_mul z
              calc (((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
                    algebraMap F (AdeleRing (𝓞 F) F) ((γ⁻¹).val i₀ i₀)) *
                    ((z : AdeleRing (𝓞 F) F) * algebraMap F (AdeleRing (𝓞 F) F) (γ.val i j))
                  = (((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) *
                      (z : AdeleRing (𝓞 F) F)) *
                    (algebraMap F (AdeleRing (𝓞 F) F) ((γ⁻¹).val i₀ i₀) *
                      algebraMap F (AdeleRing (𝓞 F) F) (γ.val i j)) := by ring
                _ = algebraMap F (AdeleRing (𝓞 F) F) ((γ⁻¹).val i₀ i₀) *
                    algebraMap F (AdeleRing (𝓞 F) F) (γ.val i j) := by rw [hz_one, one_mul]
            have h1_map : (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j =
                algebraMap F (AdeleRing (𝓞 F) F) ((1 : Matrix (Fin n) (Fin n) F) i j) := by
              by_cases hij : i = j
              · subst hij
                simp
              · simp [Matrix.one_apply_ne hij]
            rw [hcancel, h1_map, ← map_sub] at hg_ij
            exact sub_eq_zero.mp (hU₀_rat _ hg_ij)
          have h00 := hprod_ij i₀ i₀
          rw [Matrix.one_apply_eq] at h00
          let c_unit : Fˣ :=
            ⟨γ.val i₀ i₀, (γ⁻¹).val i₀ i₀, mul_comm (γ.val i₀ i₀) ((γ⁻¹).val i₀ i₀) ▸ h00, h00⟩
          have hγ_diag : γ = Matrix.GeneralLinearGroup.scalar (Fin n) c_unit := by
            apply Units.ext
            ext i j
            have hij_eq := congrArg ((c_unit : F) * ·) (hprod_ij i j)
            change (c_unit : F) * ((γ⁻¹).val i₀ i₀ * γ.val i j) =
              (c_unit : F) * (1 : Matrix (Fin n) (Fin n) F) i j at hij_eq
            have hc_cancel : (c_unit : F) * ((γ⁻¹).val i₀ i₀ * γ.val i j) = γ.val i j := by
              rw [← mul_assoc, c_unit.val_inv, one_mul]
            rw [hc_cancel] at hij_eq
            by_cases hij : i = j
            · subst hij
              rw [hij_eq, Matrix.one_apply_eq, mul_one]
              change c_unit.1 = Matrix.diagonal (fun _ : Fin n ↦ (c_unit : F)) i i
              exact (Matrix.diagonal_apply_eq (fun _ : Fin n ↦ (c_unit : F)) i).symm
            · rw [hij_eq, Matrix.one_apply_ne hij, mul_zero]
              change (0 : F) = Matrix.diagonal (fun _ : Fin n ↦ (c_unit : F)) i j
              exact (Matrix.diagonal_apply_ne _ hij).symm
          rw [← hq_eq, hγ_diag]
          apply (QuotientGroup.eq_one_iff _).mpr
          refine ⟨IdeleGroup.unitEmbedding (𝓞 F) F c_unit, ?_⟩
          apply Units.ext
          ext i j
          rw [rationalGLHom_val_apply]
          by_cases hij : i = j
          · subst hij
            change Matrix.diagonal (fun _ : Fin n ↦
              (IdeleGroup.unitEmbedding (𝓞 F) F c_unit : AdeleRing (𝓞 F) F)) i i =
              algebraMap F (AdeleRing (𝓞 F) F)
                (Matrix.diagonal (fun _ : Fin n ↦ (c_unit : F)) i i)
            rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
            rfl
          · change Matrix.diagonal (fun _ : Fin n ↦
              (IdeleGroup.unitEmbedding (𝓞 F) F c_unit : AdeleRing (𝓞 F) F)) i j =
              algebraMap F (AdeleRing (𝓞 F) F)
                (Matrix.diagonal (fun _ : Fin n ↦ (c_unit : F)) i j)
            rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
        · rintro rfl
          exact ⟨⟨1, h1Ω, map_one qZ⟩, ⟨1, Subgroup.one_mem _, map_one qZ⟩⟩
      have hone_open_Λ : IsOpen ({(1 : Λ)} : Set Λ) := by
        rw [isOpen_induced_iff]
        refine ⟨qZ '' Ω, QuotientGroup.isOpenMap_coe Ω hΩ_open, ?_⟩
        ext ⟨q, hqΛ⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        exact ⟨fun hqΩ ↦ Set.mem_singleton_iff.mp (hΩ_inter ▸ ⟨hqΩ, hqΛ⟩),
          fun hq1 ↦ (hΩ_inter ▸ Set.mem_singleton_iff.mpr hq1).1⟩
      rw [discreteTopology_iff_forall_isOpen]
      intro S
      have hS_union : S = ⋃ x ∈ S, {x} := by
        ext y
        simp
      rw [hS_union]
      refine isOpen_biUnion fun x _ ↦ ?_
      have hsing : ({x} : Set Λ) = (· * x) '' {(1 : Λ)} := by
        ext y
        simp
      rw [hsing]
      exact (Homeomorph.mulRight x).isOpenMap _ hone_open_Λ
    have hrel_iff : ∀ a b : G,
        QuotientGroup.rightRel (projectiveAutomorphicSubgroup F n) a b ↔
          QuotientGroup.rightRel Λ (qZ a) (qZ b) := by
      intro a b
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
        projectiveAutomorphicSubgroup_def]
      change b * a⁻¹ ∈ Z ⊔ rationalGLSubgroup (𝓞 F) F n ↔
        qZ (b * a⁻¹) ∈ (rationalGLSubgroup (𝓞 F) F n).map qZ
      constructor
      · intro hmem
        have hle : Z ⊔ rationalGLSubgroup (𝓞 F) F n ≤
            ((rationalGLSubgroup (𝓞 F) F n).map qZ).comap qZ :=
          sup_le
            (fun z hz ↦ by
              change QuotientGroup.mk z ∈ (rationalGLSubgroup (𝓞 F) F n).map qZ
              rw [(QuotientGroup.eq_one_iff z).mpr hz]
              exact Subgroup.one_mem _)
            (fun r hr ↦ ⟨r, hr, rfl⟩)
        exact hle hmem
      · rintro ⟨r, hr, hqr⟩
        have hz_in : r⁻¹ * (b * a⁻¹) ∈ Z :=
          QuotientGroup.eq.mp hqr
        have hprod : r * (r⁻¹ * (b * a⁻¹)) = b * a⁻¹ := mul_inv_cancel_left _ _
        rw [← hprod]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hr) (Subgroup.mem_sup_left hz_in)
    let eQ : RightCosetQuotient (projectiveAutomorphicSubgroup F n) ≃ₜ RightCosetQuotient Λ :=
      { toFun := Quotient.lift (fun g ↦ Quotient.mk (QuotientGroup.rightRel Λ) (qZ g))
          fun a b hab ↦ Quotient.sound ((hrel_iff a b).mp hab)
        invFun := Quotient.lift
          (Quotient.lift (fun g ↦ Quotient.mk
              (QuotientGroup.rightRel (projectiveAutomorphicSubgroup F n)) g)
            fun a b hab ↦ @Quotient.sound _
              (QuotientGroup.rightRel (projectiveAutomorphicSubgroup F n)) _ _ (by
              change QuotientGroup.rightRel (projectiveAutomorphicSubgroup F n) a b
              rw [QuotientGroup.rightRel_apply, projectiveAutomorphicSubgroup_def]
              have hz : a⁻¹ * b ∈ Z := QuotientGroup.leftRel_apply.mp hab
              have hba : b * a⁻¹ ∈ Z := by
                have hc := ‹Z.Normal›.conj_mem (a⁻¹ * b) hz a
                have h1 : a * (a⁻¹ * b) * a⁻¹ = b * a⁻¹ := by group
                rwa [h1] at hc
              exact Subgroup.mem_sup_left hba))
          fun q₁ q₂ hq ↦ by
            obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
            obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
            exact Quotient.sound ((hrel_iff g₁ g₂).mpr hq)
        left_inv := fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
        right_inv := fun w ↦ Quotient.inductionOn w fun q ↦
          QuotientGroup.induction_on q fun _ ↦ rfl
        continuous_toFun := by
          refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
          exact continuous_quot_mk.comp QuotientGroup.continuous_mk
        continuous_invFun := by
          refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
          rw [Topology.IsQuotientMap.continuous_iff
            (QuotientGroup.isOpenQuotientMap_mk (N := Z)).isQuotientMap]
          exact continuous_quot_mk }
    let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
    have _ : BorelSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) := ⟨rfl⟩
    have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩
    let mQ : RightCosetQuotient (projectiveAutomorphicSubgroup F n) ≃ᵐ RightCosetQuotient Λ :=
      eQ.toMeasurableEquiv
    have hpush : ∀ (μ : Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))),
        Measure.IsOpenPosMeasure μ → IsFiniteMeasure μ →
        IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) μ →
        Measure.IsOpenPosMeasure (Measure.map mQ μ) ∧
          IsFiniteMeasure (Measure.map mQ μ) ∧
          IsRightInvariantCosetMeasure Λ (Measure.map mQ μ) := by
      intro μ hpos hfin hinv
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun O hO hOne ↦ ?_⟩
        rw [Measure.map_apply mQ.measurable hO.measurableSet]
        exact @Measure.IsOpenPosMeasure.open_pos _ _ _ μ hpos (eQ ⁻¹' O)
          (hO.preimage eQ.continuous) (hOne.preimage eQ.surjective)
      · refine ⟨?_⟩
        rw [Measure.map_apply mQ.measurable MeasurableSet.univ, Set.preimage_univ]
        exact hfin.measure_univ_lt_top
      · intro q₀
        obtain ⟨g₀, rfl⟩ := (QuotientGroup.mk'_surjective Z : Function.Surjective qZ) q₀
        have hrm_meas₁ : Measurable (rightMulCoset Λ (qZ g₀)) := by
          refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
          exact (continuous_quot_mk.comp (continuous_id.mul continuous_const)).congr fun x ↦
            (rightMulCoset_mk Λ (qZ g₀) x).symm
        have hrm_meas₂ : Measurable
            (rightMulCoset (projectiveAutomorphicSubgroup F n) g₀) := by
          refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
          exact (continuous_quot_mk.comp (continuous_id.mul continuous_const)).congr fun x ↦
            (rightMulCoset_mk _ g₀ x).symm
        rw [Measure.map_map hrm_meas₁ mQ.measurable]
        have hcomm_rm : rightMulCoset Λ (qZ g₀) ∘ mQ =
            mQ ∘ rightMulCoset (projectiveAutomorphicSubgroup F n) g₀ := by
          funext z
          refine Quotient.inductionOn z fun g ↦ ?_
          change rightMulCoset Λ (qZ g₀) (Quotient.mk _ (qZ g)) =
            mQ (Quotient.mk _ (g * g₀))
          rw [rightMulCoset_mk, ← map_mul]
          rfl
        rw [hcomm_rm, ← Measure.map_map mQ.measurable hrm_meas₂, hinv g₀]
    obtain ⟨hp₁, hf₁, hi₁⟩ := hpush μ₁ hpos₁ hfin₁ hinv₁
    obtain ⟨hp₂, hf₂, hi₂⟩ := hpush μ₂ hpos₂ hfin₂ hinv₂
    obtain ⟨c, hc_pos, hmap_eq⟩ :=
      rightInvariantCosetMeasure_eq_smul_of_discrete Λ
        (Measure.map mQ μ₁) (Measure.map mQ μ₂) hp₁ hf₁ hi₁ hp₂ hf₂ hi₂
    refine ⟨c, hc_pos, ?_⟩
    have hpull := congrArg (Measure.map mQ.symm) hmap_eq
    rw [Measure.map_map mQ.symm.measurable mQ.measurable,
      Measure.map_smul _ mQ.symm.measurable.aemeasurable,
      Measure.map_map mQ.symm.measurable mQ.measurable] at hpull
    simpa only [MeasurableEquiv.symm_comp_self, Measure.map_id] using hpull

end ProjectiveMeasureUniqueness

/-! ### 2. Infinite-Dimensional Unitary Schur Orthogonality & Petersson Intertwining -/

section UnitarySchur

/-- **Infinite-Dimensional Unitary Schur's Lemma**: any nonzero continuous linear intertwining
operator $T : H_1 \to H_2$ between topologically irreducible unitary representations $\pi_1, \pi_2$
on complete complex Hilbert spaces can be rescaled by a positive real constant to a $G$-equivariant
linear isometry equivalence $H_1 \simeq_{\ell_i} H_2$; in particular, $\mathrm{Nonempty}\,
(\pi_1.\mathrm{Equiv}\,\pi_2)$ holds. -/
theorem nonempty_equiv_of_intertwining_ne_zero {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hunit₁ : ∀ g, π₁ g ∈ unitary (H₁ →L[ℂ] H₁))
    (hunit₂ : ∀ g, π₂ g ∈ unitary (H₂ →L[ℂ] H₂))
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    {T : H₁ →L[ℂ] H₂} (hT_ne : T ≠ 0)
    (hT_int : ∀ (g : G) (x : H₁), T (π₁ g x) = π₂ g (T x)) :
    (∃ e : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (g : G) (x : H₁), e (π₁ g x) = π₂ g (e x)) ∧
      Nonempty (π₁.Equiv π₂) := by
  let T_adj : H₂ →L[ℂ] H₁ := ContinuousLinearMap.adjoint T
  let S : H₁ →L[ℂ] H₁ := T_adj.comp T
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    dsimp only [S, T_adj]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hπ₁_adj : ∀ g : G, ContinuousLinearMap.adjoint (π₁ g) = π₁ g⁻¹ := fun g ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    have hmul : star (π₁ g) * π₁ g = 1 := (Unitary.mem_iff.mp (hunit₁ g)).1
    calc star (π₁ g) = star (π₁ g) * (π₁ g * π₁ g⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = (star (π₁ g) * π₁ g) * π₁ g⁻¹ := (mul_assoc _ _ _).symm
      _ = π₁ g⁻¹ := by rw [hmul, one_mul]
  have hπ₂_adj : ∀ g : G, ContinuousLinearMap.adjoint (π₂ g) = π₂ g⁻¹ := fun g ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    have hmul : star (π₂ g) * π₂ g = 1 := (Unitary.mem_iff.mp (hunit₂ g)).1
    calc star (π₂ g) = star (π₂ g) * (π₂ g * π₂ g⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = (star (π₂ g) * π₂ g) * π₂ g⁻¹ := (mul_assoc _ _ _).symm
      _ = π₂ g⁻¹ := by rw [hmul, one_mul]
  have hT_adj_int : ∀ (g : G) (y : H₂), T_adj (π₂ g y) = π₁ g (T_adj y) := by
    intro g y
    refine ext_inner_right ℂ fun z ↦ ?_
    calc ⟪T_adj (π₂ g y), z⟫_ℂ
        = ⟪π₂ g y, T z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T z (π₂ g y)
      _ = ⟪y, ContinuousLinearMap.adjoint (π₂ g) (T z)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right (π₂ g) y (T z)).symm
      _ = ⟪y, T (π₁ g⁻¹ z)⟫_ℂ := by rw [hπ₂_adj g, hT_int g⁻¹ z]
      _ = ⟪T_adj y, π₁ g⁻¹ z⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left T (π₁ g⁻¹ z) y).symm
      _ = ⟪T_adj y, ContinuousLinearMap.adjoint (π₁ g) z⟫_ℂ := by rw [hπ₁_adj g]
      _ = ⟪π₁ g (T_adj y), z⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (π₁ g) (T_adj y) z
  have hS_comm : ∀ g : G, Commute S (π₁ g) := fun g ↦ by
    change S * π₁ g = π₁ g * S
    ext x
    change T_adj (T (π₁ g x)) = π₁ g (T_adj (T x))
    rw [hT_int, hT_adj_int]
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hT_ne
    ext x
    have hx0 : ⟪T x, T x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left T x (T x)]
      change ⟪S x, x⟫_ℂ = 0
      rw [hS0, zero_apply, inner_zero_left]
    exact inner_self_eq_zero.mp hx0
  have hspec_ne : (spectrum ℝ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq_zero : Set.EqOn (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (0 : ℝ)) (spectrum ℝ S) := by
      rw [hemp]
      exact Set.eqOn_empty _ _
    have hc_id : cfc (fun t : ℝ ↦ t) S = S := cfc_id' ℝ S hS_sa
    have hc_0 : cfc (fun _ : ℝ ↦ (0 : ℝ)) S = 0 := by
      rw [cfc_const (0 : ℝ) S hS_sa, map_zero]
    have hS0 : S = 0 := by
      rw [← hc_id, cfc_congr heq_zero, hc_0]
    exact hS_ne hS0
  obtain ⟨c, hc_mem⟩ := hspec_ne
  have hspec_sub : ∀ b ∈ spectrum ℝ S, b = c := by
    intro b hb_mem
    by_contra hbc
    let d : ℝ := |b - c| / 3
    have hd_pos : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hbc)) (by norm_num)
    let f₁ : ℝ → ℝ := fun t ↦ max 0 (1 - |t - c| / d)
    let f₂ : ℝ → ℝ := fun t ↦ max 0 (1 - |t - b| / d)
    have hf₁_cont : Continuous f₁ :=
      continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).abs.div_const d))
    have hf₂_cont : Continuous f₂ :=
      continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).abs.div_const d))
    have hf₁_c : f₁ c = 1 := by simp [f₁]
    have hf₂_b : f₂ b = 1 := by simp [f₂]
    have hf_mul_zero : ∀ t : ℝ, f₁ t * f₂ t = 0 := by
      intro t
      by_cases htc : d ≤ |t - c|
      · have hle0 : 1 - |t - c| / d ≤ 0 := by
          have h1 : 1 ≤ |t - c| / d := (le_div_iff₀ hd_pos).mpr (by linarith)
          linarith
        simp [f₁, max_eq_left hle0]
      · push Not at htc
        have htb : d ≤ |t - b| := by
          have htri : |b - c| ≤ |t - c| + |t - b| := by
            calc |b - c| = |(b - t) + (t - c)| := by ring_nf
              _ ≤ |b - t| + |t - c| := abs_add_le _ _
              _ = |t - c| + |t - b| := by rw [abs_sub_comm b t, add_comm]
          have h3d : |b - c| = 3 * d := by
            dsimp only [d]
            ring
          linarith
        have hle0 : 1 - |t - b| / d ≤ 0 := by
          have h1 : 1 ≤ |t - b| / d := (le_div_iff₀ hd_pos).mpr (by linarith)
          linarith
        simp [f₂, max_eq_left hle0]
    let A₁ : H₁ →L[ℂ] H₁ := cfc f₁ S
    let A₂ : H₁ →L[ℂ] H₁ := cfc f₂ S
    have hA_mul : A₁ * A₂ = 0 := by
      dsimp only [A₁, A₂]
      rw [← cfc_mul f₁ f₂ S hf₁_cont.continuousOn hf₂_cont.continuousOn]
      have hfun0 : (fun x : ℝ ↦ f₁ x * f₂ x) = fun _ : ℝ ↦ (0 : ℝ) := funext hf_mul_zero
      rw [hfun0, cfc_const (0 : ℝ) S hS_sa, map_zero]
    have _ : Nontrivial H₁ := hirr₁.nontrivial
    have _ : Nontrivial (H₁ →L[ℂ] H₁) := inferInstance
    have hA₁_ne : A₁ ≠ 0 := by
      intro hA0
      have h1_mem : (1 : ℝ) ∈ spectrum ℝ A₁ := by
        dsimp only [A₁]
        rw [cfc_map_spectrum f₁ S hS_sa hf₁_cont.continuousOn]
        exact ⟨c, hc_mem, hf₁_c⟩
      rw [hA0, spectrum.zero_eq] at h1_mem
      exact one_ne_zero (Set.mem_singleton_iff.mp h1_mem)
    have hA₂_ne : A₂ ≠ 0 := by
      intro hA0
      have h1_mem : (1 : ℝ) ∈ spectrum ℝ A₂ := by
        dsimp only [A₂]
        rw [cfc_map_spectrum f₂ S hS_sa hf₂_cont.continuousOn]
        exact ⟨b, hb_mem, hf₂_b⟩
      rw [hA0, spectrum.zero_eq] at h1_mem
      exact one_ne_zero (Set.mem_singleton_iff.mp h1_mem)
    let K₁ : Submodule ℂ H₁ := LinearMap.ker A₁.toLinearMap
    have hK₁_cl : IsClosed (K₁ : Set H₁) := A₁.isClosed_ker
    have hK₁_inv : ∀ g : G, ∀ v ∈ K₁, π₁ g v ∈ K₁ := by
      intro g v hv
      have hcomm_g : Commute A₁ (π₁ g) := (hS_comm g).cfc_real f₁
      change A₁ (π₁ g v) = 0
      have heq_ap : A₁ (π₁ g v) = π₁ g (A₁ v) :=
        congrArg (fun M : H₁ →L[ℂ] H₁ ↦ M v) hcomm_g
      rw [heq_ap]
      have hv0 : A₁ v = 0 := hv
      rw [hv0, map_zero]
    rcases hirr₁.eq_bot_or_eq_top K₁ hK₁_cl hK₁_inv with hbot | htop
    · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : H₁, A₂ w₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA₂_ne (ContinuousLinearMap.ext hall)
      have hmem_K₁ : A₂ w₀ ∈ K₁ := by
        change (A₁ * A₂) w₀ = 0
        rw [hA_mul, zero_apply]
      rw [hbot, Submodule.mem_bot] at hmem_K₁
      exact hw₀ hmem_K₁
    · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : H₁, A₁ v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA₁_ne (ContinuousLinearMap.ext hall)
      have hmem_K₁ : v₀ ∈ K₁ := htop.symm ▸ Submodule.mem_top
      exact hv₀ hmem_K₁
  have heq_const : Set.EqOn (fun t : ℝ ↦ t) (fun _ : ℝ ↦ c) (spectrum ℝ S) :=
    fun b hb ↦ hspec_sub b hb
  have hS_scalar : S = algebraMap ℝ (H₁ →L[ℂ] H₁) c := by
    rw [← cfc_id' ℝ S hS_sa, cfc_congr heq_const, cfc_const c S hS_sa]
  have hS_apply : ∀ x : H₁, S x = (c : ℂ) • x := fun x ↦ by
    rw [hS_scalar, Algebra.algebraMap_eq_smul_one]
    rfl
  obtain ⟨v₀, hv₀_ne⟩ : ∃ v₀ : H₁, T v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT_ne (ContinuousLinearMap.ext hall)
  have hv₀_base : v₀ ≠ 0 := fun h0 ↦ hv₀_ne (by rw [h0, map_zero])
  have hnorm_sq : ∀ x : H₁, ‖T x‖ ^ 2 = c * ‖x‖ ^ 2 := by
    intro x
    have h1 : (⟪T x, T x⟫_ℂ).re = ‖T x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    have h2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [← h1, ← h2, ← ContinuousLinearMap.adjoint_inner_left T x (T x)]
    change (⟪S x, x⟫_ℂ).re = c * (⟪x, x⟫_ℂ).re
    rw [hS_apply x, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc_pos : 0 < c := by
    have h1 : 0 < ‖T v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    have h2 : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_base)
    rw [hnorm_sq v₀] at h1
    exact pos_of_mul_pos_left h1 h2.le
  let r : ℝ := (Real.sqrt c)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hc_pos)
  let J : H₁ →ₗᵢ[ℂ] H₂ :=
    { toLinearMap := (r : ℂ) • T.toLinearMap
      norm_map' := fun x ↦ by
        change ‖(r : ℂ) • T x‖ = ‖x‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have hTx : ‖T x‖ = Real.sqrt c * ‖x‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (T x)), hnorm_sq x, Real.sqrt_mul hc_pos.le,
            Real.sqrt_sq (norm_nonneg x)]
        rw [hTx, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc_pos).ne', one_mul] }
  have hJ_int : ∀ (g : G) (x : H₁), J (π₁ g x) = π₂ g (J x) := fun g x ↦ by
    change (r : ℂ) • T (π₁ g x) = π₂ g ((r : ℂ) • T x)
    rw [hT_int, map_smul]
  let R₂ : Submodule ℂ H₂ := J.range
  have hR₂_comp : IsComplete (R₂ : Set H₂) := by
    change IsComplete (Set.range J)
    exact J.isometry.isUniformInducing.isComplete_range
  have hR₂_cl : IsClosed (R₂ : Set H₂) := hR₂_comp.isClosed
  have hR₂_inv : ∀ g : G, ∀ y ∈ R₂, π₂ g y ∈ R₂ := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨π₁ g x, hJ_int g x⟩
  have hR₂_ne_bot : R₂ ≠ ⊥ := by
    intro hbot
    have hmem : J v₀ ∈ R₂ := ⟨v₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : ‖J v₀‖ = 0 := by rw [hmem, norm_zero]
    rw [J.norm_map] at h0
    exact hv₀_base (norm_eq_zero.mp h0)
  have hR₂_top : R₂ = ⊤ := (hirr₂.eq_bot_or_eq_top R₂ hR₂_cl hR₂_inv).resolve_left hR₂_ne_bot
  have hJ_surj : Function.Surjective J := fun y ↦ by
    have hy : y ∈ R₂ := hR₂_top.symm ▸ Submodule.mem_top
    exact hy
  let e : H₁ ≃ₗᵢ[ℂ] H₂ :=
    { LinearEquiv.ofBijective J.toLinearMap ⟨J.injective, hJ_surj⟩ with
      norm_map' := J.norm_map }
  have he_int : ∀ (g : G) (x : H₁), e (π₁ g x) = π₂ g (e x) := hJ_int
  refine ⟨⟨e, he_int⟩, ⟨?_⟩⟩
  exact
    { toLinearEquiv := e.toLinearEquiv
      isIntertwining' := fun g ↦ by
        ext x
        exact he_int g x
      continuous_toFun := e.continuous
      continuous_invFun := e.symm.continuous }

/-- **Petersson Intertwining Criterion**: if two unitary cuspidal automorphic representations
$(\omega, \pi_1)$ and $(\omega, \pi_2)$ of $\mathrm{GL}_n(\mathbb{A}_F)$ share the same central
Hecke character $\omega$ and admit vectors $w_1 \in W_1$, $w_2 \in W_2$ in their dense automorphic
realizations with nonzero Petersson inner product on
$Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$, then $\pi_1$ and $\pi_2$
are continuously equivalent. -/
theorem nonempty_equiv_of_petersson_pairing_ne_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ω : HeckeCharacter F}
    {π₁ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₁}
    {π₂ : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H₂}
    (hω : ω.shift = 0)
    (hunit₁ : ∀ g, π₁ g ∈ unitary (H₁ →L[ℂ] H₁))
    (hunit₂ : ∀ g, π₂ g ∈ unitary (H₂ →L[ℂ] H₂))
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    (μQ₁ μQ₂ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (W₁ : Submodule ℂ H₁) (W₂ : Submodule ℂ H₂)
    (ι₁ : W₁ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (ι₂ : W₂ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hpos₁ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₁)
    (hfin₁ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₁)
    (hinv₁ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₂)
    (hfin₂ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₂)
    (hinv₂ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₂)
    (hdense₁ : Dense (W₁ : Set H₁)) (hdense₂ : Dense (W₂ : Set H₂))
    (hW₁_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W₁), π₁ g w.1 ∈ W₁)
    (hW₂_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W₂), π₂ g w.1 ∈ W₂)
    (hι₁_rt : ∀ (w : W₁) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π₁ h w.1 ∈ W₁),
      ι₁ ⟨π₁ h w.1, hw'⟩ g = ι₁ w (g * h))
    (hι₂_rt : ∀ (w : W₂) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π₂ h w.1 ∈ W₂),
      ι₂ ⟨π₂ h w.1, hw'⟩ g = ι₂ w (g * h))
    (hι₁_props :
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      ∀ w : W₁, Continuous (ι₁ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι₁ w (rationalGLHom (𝓞 F) F n γ * g) = ι₁ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι₁ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι₁ w g) ∧
      Integrable
        (leftCosetEval (projectiveAutomorphicSubgroup F n) (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ))) μQ₁ ∧
      (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι₁ w g‖ ^ 2 : ℝ)) z ∂μQ₁) = C₁ * ‖w.1‖ ^ 2)
    (hι₂_props :
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      ∀ w : W₂, Continuous (ι₂ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι₂ w (rationalGLHom (𝓞 F) F n γ * g) = ι₂ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι₂ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι₂ w g) ∧
      Integrable
        (leftCosetEval (projectiveAutomorphicSubgroup F n) (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ))) μQ₂ ∧
      (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι₂ w g‖ ^ 2 : ℝ)) z ∂μQ₂) = C₂ * ‖w.1‖ ^ 2)
    (w₁₀ : W₁) (w₂₀ : W₂)
    (hne_pair :
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ ι₁ w₁₀ g * star (ι₂ w₂₀ g)) z ∂μQ₁) ≠ 0) :
    Nonempty (π₁.Equiv π₂) := by
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  obtain ⟨c₀, hc₀_pos, hμ_eq⟩ :=
    projectiveAutomorphicMeasure_eq_smul n μQ₁ μQ₂ hpos₁ hfin₁ hinv₁ hpos₂ hfin₂ hinv₂
  have hleft_inv_pair : ∀ (w₁ : W₁) (w₂ : W₂),
      IsLeftSubgroupInvariant H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) := by
    intro w₁ w₂
    dsimp only [H_proj]
    rw [projectiveAutomorphicSubgroup_def]
    refine IsLeftSubgroupInvariant.sup ?_ ?_
    · rintro _ ⟨z, rfl⟩ g
      dsimp only
      rw [(hι₁_props w₁).2.2.1 z g, (hι₂_props w₂).2.2.1 z g, star_mul]
      have hnorm1 : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
        rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
      have hunit_z : (ω (QuotientGroup.mk z) : ℂ) * star (ω (QuotientGroup.mk z) : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
          Complex.ofReal_one]
      calc ((ω (QuotientGroup.mk z) : ℂ) * ι₁ w₁ g) *
            (star (ι₂ w₂ g) * star (ω (QuotientGroup.mk z) : ℂ))
          = ((ω (QuotientGroup.mk z) : ℂ) * star (ω (QuotientGroup.mk z) : ℂ)) *
              (ι₁ w₁ g * star (ι₂ w₂ g)) := by ring
        _ = ι₁ w₁ g * star (ι₂ w₂ g) := by rw [hunit_z, one_mul]
    · rintro _ ⟨γ, rfl⟩ g
      dsimp only
      rw [(hι₁_props w₁).2.1 γ g, (hι₂_props w₂).2.1 γ g]
  have hleft_inv_sq₁ : ∀ w₁ : W₁,
      IsLeftSubgroupInvariant H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) := by
    intro w₁
    dsimp only [H_proj]
    rw [projectiveAutomorphicSubgroup_def]
    refine IsLeftSubgroupInvariant.sup ?_ ?_
    · rintro _ ⟨z, rfl⟩ g
      dsimp only
      rw [(hι₁_props w₁).2.2.1 z g, norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift, hω,
        Real.rpow_zero, one_mul]
    · rintro _ ⟨γ, rfl⟩ g
      dsimp only
      rw [(hι₁_props w₁).2.1 γ g]
  have hleft_inv_sq₂ : ∀ w₂ : W₂,
      IsLeftSubgroupInvariant H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) := by
    intro w₂
    dsimp only [H_proj]
    rw [projectiveAutomorphicSubgroup_def]
    refine IsLeftSubgroupInvariant.sup ?_ ?_
    · rintro _ ⟨z, rfl⟩ g
      dsimp only
      rw [(hι₂_props w₂).2.2.1 z g, norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift, hω,
        Real.rpow_zero, one_mul]
    · rintro _ ⟨γ, rfl⟩ g
      dsimp only
      rw [(hι₂_props w₂).2.1 γ g]
  have hcont_eval_pair : ∀ (w₁ : W₁) (w₂ : W₂),
      Continuous (leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g))) := by
    intro w₁ w₂
    refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
    exact ((hι₁_props w₁).1.mul (continuous_star.comp (hι₂_props w₂).1)).congr fun g ↦
      (leftCosetEval_mk (hleft_inv_pair w₁ w₂) g).symm
  have hι₂_μ₁ : ∀ w₂ : W₂,
      Integrable (leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ))) μQ₁ ∧
        (∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) z ∂μQ₁) =
          (c₀ * C₂) * ‖w₂.1‖ ^ 2 := by
    intro w₂
    rw [hμ_eq]
    refine ⟨(hι₂_props w₂).2.2.2.1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₀_pos.le, smul_eq_mul,
      (hι₂_props w₂).2.2.2.2, mul_assoc]
  have hmemLp_f₁ : ∀ w₁ : W₁,
      MemLp (fun z : Q ↦ (Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z)))
        2 μQ₁ := by
    intro w₁
    have hcont_q : Continuous (fun z : Q ↦
        Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z)) := by
      refine Real.continuous_sqrt.comp (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
      exact ((hι₁_props w₁).1.norm.pow 2).congr fun g ↦
        (leftCosetEval_mk (hleft_inv_sq₁ w₁) g).symm
    rw [memLp_two_iff_integrable_sq hcont_q.aestronglyMeasurable]
    refine (hι₁_props w₁).2.2.2.1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    refine Quotient.inductionOn z fun g ↦ ?_
    dsimp only
    rw [leftCosetEval_mk (hleft_inv_sq₁ w₁) g, Real.sq_sqrt (sq_nonneg _)]
  have hmemLp_f₂ : ∀ w₂ : W₂,
      MemLp (fun z : Q ↦ (Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) z)))
        2 μQ₁ := by
    intro w₂
    have hcont_q : Continuous (fun z : Q ↦
        Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) z)) := by
      refine Real.continuous_sqrt.comp (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
      exact ((hι₂_props w₂).1.norm.pow 2).congr fun g ↦
        (leftCosetEval_mk (hleft_inv_sq₂ w₂) g).symm
    rw [memLp_two_iff_integrable_sq hcont_q.aestronglyMeasurable]
    refine (hι₂_μ₁ w₂).1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    refine Quotient.inductionOn z fun g ↦ ?_
    dsimp only
    rw [leftCosetEval_mk (hleft_inv_sq₂ w₂) g, Real.sq_sqrt (sq_nonneg _)]
  have hint_pair : ∀ (w₁ : W₁) (w₂ : W₂),
      Integrable (leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g))) μQ₁ ∧
        ‖∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ₁‖ ≤
          Real.sqrt C₁ * Real.sqrt (c₀ * C₂) * ‖w₁.1‖ * ‖w₂.1‖ := by
    intro w₁ w₂
    let f₁_r : Q → ℝ := fun z ↦
      Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) z)
    let f₂_r : Q → ℝ := fun z ↦
      Real.sqrt (leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) z)
    have hnorm_eq : ∀ z : Q,
        ‖leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z‖ = f₁_r z * f₂_r z := by
      intro z
      refine Quotient.inductionOn z fun g ↦ ?_
      dsimp only [f₁_r, f₂_r]
      rw [leftCosetEval_mk (hleft_inv_pair w₁ w₂) g,
        leftCosetEval_mk (hleft_inv_sq₁ w₁) g,
        leftCosetEval_mk (hleft_inv_sq₂ w₂) g,
        norm_mul, norm_star, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hint_prod : Integrable (fun z ↦ f₁_r z * f₂_r z) μQ₁ :=
      (hmemLp_f₁ w₁).integrable_mul (hmemLp_f₂ w₂)
    have hint_c : Integrable (leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g))) μQ₁ :=
      Integrable.mono' hint_prod (hcont_eval_pair w₁ w₂).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ (hnorm_eq z).le)
    refine ⟨hint_c, ?_⟩
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      ((ENNReal.ofReal_ofNat 2).symm ▸ hmemLp_f₁ w₁)
      ((ENNReal.ofReal_ofNat 2).symm ▸ hmemLp_f₂ w₂)
    have hl2_1 : (∫ z, ‖f₁_r z‖ ^ (2 : ℝ) ∂μQ₁) ^ (1 / (2 : ℝ)) = Real.sqrt C₁ * ‖w₁.1‖ := by
      have hsq_eq : (fun z : Q ↦ ‖f₁_r z‖ ^ (2 : ℝ)) =
          leftCosetEval H_proj (fun g ↦ (‖ι₁ w₁ g‖ ^ 2 : ℝ)) := by
        funext z
        refine Quotient.inductionOn z fun g ↦ ?_
        dsimp only [f₁_r]
        rw [leftCosetEval_mk (hleft_inv_sq₁ w₁) g, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.rpow_two, Real.sq_sqrt (sq_nonneg _)]
      rw [hsq_eq, (hι₁_props w₁).2.2.2.2, ← Real.sqrt_eq_rpow, Real.sqrt_mul hC₁.le,
        Real.sqrt_sq (norm_nonneg _)]
    have hl2_2 : (∫ z, ‖f₂_r z‖ ^ (2 : ℝ) ∂μQ₁) ^ (1 / (2 : ℝ)) =
        Real.sqrt (c₀ * C₂) * ‖w₂.1‖ := by
      have hsq_eq : (fun z : Q ↦ ‖f₂_r z‖ ^ (2 : ℝ)) =
          leftCosetEval H_proj (fun g ↦ (‖ι₂ w₂ g‖ ^ 2 : ℝ)) := by
        funext z
        refine Quotient.inductionOn z fun g ↦ ?_
        dsimp only [f₂_r]
        rw [leftCosetEval_mk (hleft_inv_sq₂ w₂) g, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.rpow_two, Real.sq_sqrt (sq_nonneg _)]
      rw [hsq_eq, (hι₂_μ₁ w₂).2, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (mul_nonneg hc₀_pos.le hC₂.le), Real.sqrt_sq (norm_nonneg _)]
    calc ‖∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ₁‖
        ≤ ∫ z, ‖leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z‖ ∂μQ₁ :=
          norm_integral_le_integral_norm _
      _ = ∫ z, f₁_r z * f₂_r z ∂μQ₁ := integral_congr_ae (Filter.Eventually.of_forall hnorm_eq)
      _ ≤ ∫ z, ‖f₁_r z * f₂_r z‖ ∂μQ₁ :=
          integral_mono hint_prod hint_prod.norm fun z ↦ Real.le_norm_self _
      _ ≤ (∫ z, ‖f₁_r z‖ ^ (2 : ℝ) ∂μQ₁) ^ (1 / (2 : ℝ)) *
            (∫ z, ‖f₂_r z‖ ^ (2 : ℝ) ∂μQ₁) ^ (1 / (2 : ℝ)) := by
          simpa only [norm_mul] using hcs
      _ = Real.sqrt C₁ * Real.sqrt (c₀ * C₂) * ‖w₁.1‖ * ‖w₂.1‖ := by
          rw [hl2_1, hl2_2]
          ring
  set K_bnd : ℝ := Real.sqrt C₁ * Real.sqrt (c₀ * C₂)
  have hK_nonneg : 0 ≤ K_bnd :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let pairVal : W₁ → W₂ → ℂ := fun w₁ w₂ ↦
    ∫ z, leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ w₂ g)) z ∂μQ₁
  have hpair_add₂ : ∀ (w₁ : W₁) (u v : W₂),
      star (pairVal w₁ (u + v)) = star (pairVal w₁ u) + star (pairVal w₁ v) := by
    intro w₁ u v
    dsimp only [pairVal]
    have hfun : leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ (u + v) g)) =
        leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ u g)) +
          leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ v g)) := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [Pi.add_apply, leftCosetEval_mk (hleft_inv_pair w₁ (u + v)) g,
        leftCosetEval_mk (hleft_inv_pair w₁ u) g,
        leftCosetEval_mk (hleft_inv_pair w₁ v) g, map_add, Pi.add_apply, star_add, mul_add]
    simp only [hfun, Pi.add_apply]
    rw [integral_add (hint_pair w₁ u).1 (hint_pair w₁ v).1, star_add]
  have hpair_smul₂ : ∀ (w₁ : W₁) (c : ℂ) (u : W₂),
      star (pairVal w₁ (c • u)) = c • star (pairVal w₁ u) := by
    intro w₁ c u
    dsimp only [pairVal]
    have hfun : leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ (c • u) g)) =
        fun z ↦ star c * leftCosetEval H_proj (fun g ↦ ι₁ w₁ g * star (ι₂ u g)) z := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [leftCosetEval_mk (hleft_inv_pair w₁ (c • u)) g,
        leftCosetEval_mk (hleft_inv_pair w₁ u) g, map_smul, Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    rw [hfun, integral_const_mul, star_mul', star_star, smul_eq_mul]
  let subIncl₂ : W₂ →L[ℂ] H₂ := W₂.subtypeL
  have hd_range₂ : DenseRange subIncl₂ := by
    change Dense (Set.range (Subtype.val : W₂ → H₂))
    rwa [Subtype.range_val]
  have hu_ind₂ : IsUniformInducing subIncl₂ :=
    Isometry.isUniformInducing (fun _ _ ↦ rfl : Isometry (subIncl₂ : W₂ → H₂))
  let φ_on_W₁ : W₁ → StrongDual ℂ H₂ := fun w₁ ↦
    ContinuousLinearMap.extend
      (LinearMap.mkContinuous
        { toFun := fun w₂ ↦ star (pairVal w₁ w₂)
          map_add' := hpair_add₂ w₁
          map_smul' := hpair_smul₂ w₁ }
        (K_bnd * ‖w₁.1‖)
        (fun w₂ ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [norm_star]
          exact (hint_pair w₁ w₂).2))
      subIncl₂
  have hφ_apply : ∀ (w₁ : W₁) (w₂ : W₂), φ_on_W₁ w₁ w₂.1 = star (pairVal w₁ w₂) := fun w₁ w₂ ↦ by
    dsimp only [φ_on_W₁]
    exact ContinuousLinearMap.extend_eq _ hd_range₂ hu_ind₂ w₂
  have hφ_norm : ∀ w₁ : W₁, ‖φ_on_W₁ w₁‖ ≤ K_bnd * ‖w₁.1‖ := by
    intro w₁
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nonneg (norm_nonneg _)) fun y ↦ ?_
    have hclosed : IsClosed {y : H₂ | ‖φ_on_W₁ w₁ y‖ ≤ K_bnd * ‖w₁.1‖ * ‖y‖} :=
      isClosed_le (φ_on_W₁ w₁).continuous.norm
        (continuous_const.mul continuous_norm)
    refine hclosed.closure_subset_iff.mpr ?_ (hdense₂ y)
    intro w₂_v hw₂_mem
    let w₂ : W₂ := ⟨w₂_v, hw₂_mem⟩
    change ‖φ_on_W₁ w₁ w₂.1‖ ≤ K_bnd * ‖w₁.1‖ * ‖w₂.1‖
    rw [hφ_apply w₁ w₂, norm_star]
    exact (hint_pair w₁ w₂).2
  let T_on_W₁ : W₁ → H₂ := fun w₁ ↦ (InnerProductSpace.toDual ℂ H₂).symm (φ_on_W₁ w₁)
  have hT_inner : ∀ (w₁ : W₁) (w₂ : W₂), ⟪w₂.1, T_on_W₁ w₁⟫_ℂ = pairVal w₁ w₂ := by
    intro w₁ w₂
    have hdual : ⟪T_on_W₁ w₁, w₂.1⟫_ℂ = φ_on_W₁ w₁ w₂.1 :=
      InnerProductSpace.toDual_symm_apply
    rw [← inner_conj_symm, hdual, hφ_apply w₁ w₂]
    change star (star (pairVal w₁ w₂)) = pairVal w₁ w₂
    exact star_star _
  have hT_W₁_add : ∀ u v : W₁, T_on_W₁ (u + v) = T_on_W₁ u + T_on_W₁ v := by
    intro u v
    refine ext_inner_left ℂ fun y ↦ ?_
    have hcl : IsClosed {y : H₂ | ⟪y, T_on_W₁ (u + v)⟫_ℂ = ⟪y, T_on_W₁ u + T_on_W₁ v⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine hcl.closure_subset_iff.mpr ?_ (hdense₂ y)
    intro w₂_v hw₂_mem
    let w₂ : W₂ := ⟨w₂_v, hw₂_mem⟩
    change ⟪w₂.1, T_on_W₁ (u + v)⟫_ℂ = ⟪w₂.1, T_on_W₁ u + T_on_W₁ v⟫_ℂ
    rw [inner_add_right, hT_inner, hT_inner, hT_inner]
    dsimp only [pairVal]
    have hfun : leftCosetEval H_proj (fun g ↦ ι₁ (u + v) g * star (ι₂ w₂ g)) =
        leftCosetEval H_proj (fun g ↦ ι₁ u g * star (ι₂ w₂ g)) +
          leftCosetEval H_proj (fun g ↦ ι₁ v g * star (ι₂ w₂ g)) := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [Pi.add_apply, leftCosetEval_mk (hleft_inv_pair (u + v) w₂) g,
        leftCosetEval_mk (hleft_inv_pair u w₂) g,
        leftCosetEval_mk (hleft_inv_pair v w₂) g, map_add, Pi.add_apply, add_mul]
    simp only [hfun, Pi.add_apply]
    rw [integral_add (hint_pair u w₂).1 (hint_pair v w₂).1]
  have hT_W₁_smul : ∀ (c : ℂ) (u : W₁), T_on_W₁ (c • u) = c • T_on_W₁ u := by
    intro c u
    refine ext_inner_left ℂ fun y ↦ ?_
    have hcl : IsClosed {y : H₂ | ⟪y, T_on_W₁ (c • u)⟫_ℂ = ⟪y, c • T_on_W₁ u⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine hcl.closure_subset_iff.mpr ?_ (hdense₂ y)
    intro w₂_v hw₂_mem
    let w₂ : W₂ := ⟨w₂_v, hw₂_mem⟩
    change ⟪w₂.1, T_on_W₁ (c • u)⟫_ℂ = ⟪w₂.1, c • T_on_W₁ u⟫_ℂ
    rw [inner_smul_right, hT_inner, hT_inner]
    dsimp only [pairVal]
    have hfun : leftCosetEval H_proj (fun g ↦ ι₁ (c • u) g * star (ι₂ w₂ g)) =
        fun z ↦ c * leftCosetEval H_proj (fun g ↦ ι₁ u g * star (ι₂ w₂ g)) z := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [leftCosetEval_mk (hleft_inv_pair (c • u) w₂) g,
        leftCosetEval_mk (hleft_inv_pair u w₂) g, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hfun, integral_const_mul]
  let subIncl₁ : W₁ →L[ℂ] H₁ := W₁.subtypeL
  have hd_range₁ : DenseRange subIncl₁ := by
    change Dense (Set.range (Subtype.val : W₁ → H₁))
    rwa [Subtype.range_val]
  have hu_ind₁ : IsUniformInducing subIncl₁ :=
    Isometry.isUniformInducing (fun _ _ ↦ rfl : Isometry (subIncl₁ : W₁ → H₁))
  let T : H₁ →L[ℂ] H₂ :=
    ContinuousLinearMap.extend
      (LinearMap.mkContinuous
        { toFun := T_on_W₁
          map_add' := hT_W₁_add
          map_smul' := hT_W₁_smul }
        K_bnd
        (fun w₁ ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, T_on_W₁]
          rw [LinearIsometryEquiv.norm_map]
          exact hφ_norm w₁))
      subIncl₁
  have hT_apply : ∀ w₁ : W₁, T w₁.1 = T_on_W₁ w₁ := fun w₁ ↦
    ContinuousLinearMap.extend_eq _ hd_range₁ hu_ind₁ w₁
  have hT_ne : T ≠ 0 := by
    intro hT0
    apply hne_pair
    change pairVal w₁₀ w₂₀ = 0
    rw [← hT_inner w₁₀ w₂₀, ← hT_apply w₁₀, hT0, zero_apply, inner_zero_right]
  have hT_int : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (x : H₁),
      T (π₁ g x) = π₂ g (T x) := by
    intro g x
    have hcl₁ : IsClosed {x : H₁ | T (π₁ g x) = π₂ g (T x)} :=
      isClosed_eq (T.continuous.comp (π₁ g).continuous)
        ((π₂ g).continuous.comp T.continuous)
    refine hcl₁.closure_subset_iff.mpr ?_ (hdense₁ x)
    intro w₁_v hw₁_mem
    let w₁ : W₁ := ⟨w₁_v, hw₁_mem⟩
    let w₁_g : W₁ := ⟨π₁ g w₁.1, hW₁_inv g w₁⟩
    change T w₁_g.1 = π₂ g (T w₁.1)
    rw [hT_apply w₁_g, hT_apply w₁]
    refine ext_inner_left ℂ fun y ↦ ?_
    have hcl₂ : IsClosed {y : H₂ | ⟪y, T_on_W₁ w₁_g⟫_ℂ = ⟪y, π₂ g (T_on_W₁ w₁)⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine hcl₂.closure_subset_iff.mpr ?_ (hdense₂ y)
    intro w₂_v hw₂_mem
    let w₂ : W₂ := ⟨w₂_v, hw₂_mem⟩
    let w₂_ginv : W₂ := ⟨π₂ g⁻¹ w₂.1, hW₂_inv g⁻¹ w₂⟩
    have hunit₂_adj : ⟪w₂.1, π₂ g (T_on_W₁ w₁)⟫_ℂ = ⟪w₂_ginv.1, T_on_W₁ w₁⟫_ℂ := by
      have hu : (π₂ g⁻¹) (π₂ g (T_on_W₁ w₁)) = T_on_W₁ w₁ := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          inv_mul_cancel, map_one]
        rfl
      have hiso : ∀ a b : H₂, ⟪π₂ g⁻¹ a, π₂ g⁻¹ b⟫_ℂ = ⟪a, b⟫_ℂ := by
        intro a b
        have hm := (Unitary.mem_iff.mp (hunit₂ g⁻¹)).1
        rw [ContinuousLinearMap.star_eq_adjoint] at hm
        calc ⟪π₂ g⁻¹ a, π₂ g⁻¹ b⟫_ℂ
            = ⟪ContinuousLinearMap.adjoint (π₂ g⁻¹) (π₂ g⁻¹ a), b⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left (π₂ g⁻¹) b (π₂ g⁻¹ a)).symm
          _ = ⟪(ContinuousLinearMap.adjoint (π₂ g⁻¹) * π₂ g⁻¹) a, b⟫_ℂ := rfl
          _ = ⟪a, b⟫_ℂ := by rw [hm, one_apply_eq_self]
      rw [← hiso w₂.1 (π₂ g (T_on_W₁ w₁)), hu]
    change ⟪w₂.1, T_on_W₁ w₁_g⟫_ℂ = ⟪w₂.1, π₂ g (T_on_W₁ w₁)⟫_ℂ
    rw [hunit₂_adj, hT_inner, hT_inner]
    dsimp only [pairVal]
    have hrm_meas : Measurable (rightMulCoset H_proj g) := by
      refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
      exact (continuous_quot_mk.comp (continuous_id.mul continuous_const)).congr fun x ↦
        (rightMulCoset_mk H_proj g x).symm
    have hshift_eq : leftCosetEval H_proj (fun x ↦ ι₁ w₁_g x * star (ι₂ w₂ x)) =
        fun z ↦ leftCosetEval H_proj (fun x ↦ ι₁ w₁ x * star (ι₂ w₂_ginv x))
          (rightMulCoset H_proj g z) := by
      funext z
      refine Quotient.inductionOn z fun x ↦ ?_
      rw [rightMulCoset_mk, leftCosetEval_mk (hleft_inv_pair w₁_g w₂) x,
        leftCosetEval_mk (hleft_inv_pair w₁ w₂_ginv) (x * g),
        hι₁_rt w₁ g x (hW₁_inv g w₁), hι₂_rt w₂ g⁻¹ (x * g) (hW₂_inv g⁻¹ w₂),
        mul_inv_cancel_right]
    rw [hshift_eq]
    have hmap_int : ∫ z, leftCosetEval H_proj (fun x ↦ ι₁ w₁ x * star (ι₂ w₂_ginv x))
        (rightMulCoset H_proj g z) ∂μQ₁ =
        ∫ u, leftCosetEval H_proj (fun x ↦ ι₁ w₁ x * star (ι₂ w₂_ginv x)) u
          ∂Measure.map (rightMulCoset H_proj g) μQ₁ :=
      (integral_map hrm_meas.aemeasurable
        (hcont_eval_pair w₁ w₂_ginv).aestronglyMeasurable).symm
    rw [hmap_int, hinv₁ g]
  exact (nonempty_equiv_of_intertwining_ne_zero hunit₁ hunit₂ hirr₁ hirr₂ hT_ne hT_int).2

end UnitarySchur

end AutomorphicForm.RankinSelberg

end PaperLib
