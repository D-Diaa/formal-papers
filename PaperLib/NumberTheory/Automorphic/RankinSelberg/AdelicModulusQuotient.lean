/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.LocallyFiniteCosets
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Norm-One Adelic Automorphic Quotients, Finite Volume, and Global Radial Unfolding

Let $F$ be a global number field. Building on `AdelicHaarUnimodular` and `LocallyFiniteCosets`,
this section proves discreteness of $\mathrm{GL}_n(F) \le \mathrm{GL}_n(\mathbb{A}_F)^1$ and
constructs the finite, contragredient-invariant, right-$\mathrm{GL}_n(\mathbb{A}_F)^1$-invariant
quotient measure $\mu_{Q_1}$ on $\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$,
establishing global radial unfolding and rational parabolic tower unfolding.

## Main declarations

- `discreteTopology_rationalNormOneGL`
- `exists_adelicNormOneQuotientMeasure`
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix NumberField Set Topology
open MeasureTheory hiding RightCosetQuotient
open PaperLib.GodementJacquet.MellinContinuation PaperLib.GodementJacquet.StandardL
open NumberField.AdelicTheta.Global TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped Pointwise

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

section NormOneQuotientMeasure

/-- Principal rational matrices $\mathrm{GL}_n(F)$ form a discrete subgroup of
$\mathrm{GL}_n(\mathbb{A}_F)^1$. -/
theorem discreteTopology_rationalNormOneGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    DiscreteTopology (rationalNormOneGL F n) := by
  let f : rationalNormOneGL F n → Fin n → Fin n → AdeleRing.principalSubgroup (𝓞 F) F :=
    fun γ i j ↦ ⟨γ.1.1.val i j, by
      obtain ⟨γ₀, hγ₀⟩ := mem_rationalNormOneGL_iff.mp γ.2
      rw [hγ₀]
      exact ⟨γ₀.val i j, rfl⟩⟩
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    have hc_val : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ g.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ g.val))
    exact hc_val.comp (continuous_subtype_val.comp continuous_subtype_val)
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
    exact isOpen_biUnion fun g _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_discrete _
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

private lemma projectiveAutomorphicMeasure_eq_smul_of_locallyFinite {F : Type*} [Field F]
    [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (μ₁ μ₂ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (hpos₁ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₁)
    (hloc₁ : ∀ K : Set (RightCosetQuotient (projectiveAutomorphicSubgroup F n)), IsCompact K →
      (let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
         borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
       μ₁ K < ⊤))
    (hinv₁ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₁)
    (hpos₂ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₂)
    (hloc₂ : ∀ K : Set (RightCosetQuotient (projectiveAutomorphicSubgroup F n)), IsCompact K →
      (let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
         borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
       μ₂ K < ⊤))
    (hinv₂ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μ₂) :
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    ∃ c : ℝ, 0 < c ∧ μ₁ = ENNReal.ofReal c • μ₂ := by
  let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
    borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
  have _ : Nontrivial (AdeleRing (𝓞 F) F) :=
    show Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) from inferInstance
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  let Z : Subgroup G := (Matrix.GeneralLinearGroup.scalar (Fin n)).range
  have _ : Z.Normal := by
    refine ⟨fun m ⟨z, hz⟩ g ↦ ⟨z, ?_⟩⟩
    subst hz
    apply Units.ext
    have hcomm : g.val * Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) =
        Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) * g.val := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    calc Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F))
        = Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) * (g.val * (g⁻¹).val) := by
            change _ = _ * (g.val * g.inv)
            rw [g.val_inv, Matrix.mul_one]
      _ = (Matrix.diagonal (fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) * g.val) * (g⁻¹).val :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (g * Matrix.GeneralLinearGroup.scalar (Fin n) z * g⁻¹).val := by
            rw [← hcomm]
            rfl
  have hZ_cl : IsClosed (Z : Set G) := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hentry : ∀ i j : Fin n, Continuous (fun g : G ↦ g.val i j) :=
      fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun g : G ↦ g.val))
    have hset : (Z : Set G) =
        (⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {g : G | g.val i j = 0}) ∩
        (⋂ i : Fin n, {g : G | g.val i i = g.val i₀ i₀}) := by
      ext g
      simp only [Z, SetLike.mem_coe, MonoidHom.mem_range, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩
        subst hz
        refine ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij, fun i ↦ ?_⟩
        change (Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i i =
          (Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)) i₀ i₀
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · rintro ⟨hoff, hdiag⟩
        have hmul_one : g.val i₀ i₀ * (g⁻¹).val i₀ i₀ = 1 := by
          have h1 := congrFun (congrFun g.val_inv i₀) i₀
          rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₀
            (fun k _ hk ↦ by rw [hoff i₀ k hk.symm, zero_mul])
            (fun habs ↦ absurd (Finset.mem_univ i₀) habs)] at h1
          exact h1
        let z : IdeleGroup (𝓞 F) F :=
          ⟨g.val i₀ i₀, (g⁻¹).val i₀ i₀, hmul_one, mul_comm (g.val i₀ i₀) _ ▸ hmul_one⟩
        refine ⟨z, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
        by_cases hij : i = j
        · subst hij
          exact (Matrix.diagonal_apply_eq _ i).trans (hdiag i).symm
        · exact (Matrix.diagonal_apply_ne _ hij).trans (hoff i j hij).symm
    rw [hset]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry i j) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_eq (hentry i i) (hentry i₀ i₀))
  let G₀ := G ⧸ Z
  have _ : T2Space G₀ := by
    refine ⟨fun q₁ q₂ hne ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hnotMem : g₁⁻¹ * g₂ ∉ Z := fun hmem ↦ hne (QuotientGroup.eq.mpr hmem)
    have hnhds : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (Z : Set G)ᶜ ∈ 𝓝 (g₁, g₂) :=
      (hZ_cl.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)).mem_nhds hnotMem
    rw [nhds_prod_eq] at hnhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hnhds
    obtain ⟨V₁, hV₁_sub, hV₁_open, hg₁V⟩ := mem_nhds_iff.mp hU₁
    obtain ⟨V₂, hV₂_sub, hV₂_open, hg₂V⟩ := mem_nhds_iff.mp hU₂
    refine ⟨QuotientGroup.mk '' V₁, QuotientGroup.mk '' V₂,
      QuotientGroup.isOpenMap_coe V₁ hV₁_open, QuotientGroup.isOpenMap_coe V₂ hV₂_open,
      ⟨g₁, hg₁V, rfl⟩, ⟨g₂, hg₂V, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hmem_prod : (x₁, x₂) ∈ U₁ ×ˢ U₂ := ⟨hV₁_sub hx₁, hV₂_sub hx₂⟩
    exact hsub hmem_prod ((@QuotientGroup.eq G _ Z x₁ x₂).mp heq.symm)
  have _ : WeaklyLocallyCompactSpace G₀ := ⟨fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g
    exact ⟨QuotientGroup.mk '' K, hK_comp.image QuotientGroup.continuous_mk,
      QuotientGroup.isOpenMap_coe.image_mem_nhds hK_nhds⟩⟩
  have _ : SecondCountableTopology G₀ := by
    obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis G
    refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (s := (Set.image (QuotientGroup.mk : G → G₀)) '' B)
      (fun _ ⟨U, hU, hU_eq⟩ ↦ hU_eq ▸ QuotientGroup.isOpenMap_coe U (hB.isOpen hU))
      (fun y V hyV hV ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨U, hUB, hxU, hUV⟩ :=
          hB.mem_nhds_iff.mp ((hV.preimage QuotientGroup.continuous_mk).mem_nhds hyV)
        exact ⟨QuotientGroup.mk '' U, ⟨U, hUB, rfl⟩, Set.mem_image_of_mem _ hxU,
          Set.image_subset_iff.mpr hUV⟩)).secondCountableTopology (hBc.image _)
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
        obtain ⟨z, hz_eq⟩ := QuotientGroup.eq.mp hq_eq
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
      have hz_in : r⁻¹ * (b * a⁻¹) ∈ Z := QuotientGroup.eq.mp hqr
      rw [← mul_inv_cancel_left r (b * a⁻¹)]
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
      Measure.IsOpenPosMeasure μ →
      (∀ K : Set (RightCosetQuotient (projectiveAutomorphicSubgroup F n)),
        IsCompact K → μ K < ⊤) →
      IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) μ →
      Measure.IsOpenPosMeasure (Measure.map mQ μ) ∧
        (∀ K : Set (RightCosetQuotient Λ), IsCompact K → Measure.map mQ μ K < ⊤) ∧
        IsRightInvariantCosetMeasure Λ (Measure.map mQ μ) := by
    intro μ hpos hloc hinv
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun O hO hOne ↦ ?_⟩
      rw [Measure.map_apply mQ.measurable hO.measurableSet]
      exact @Measure.IsOpenPosMeasure.open_pos _ _ _ μ hpos (eQ ⁻¹' O)
        (hO.preimage eQ.continuous) (hOne.preimage eQ.surjective)
    · intro K hK
      rw [mQ.measurableEmbedding.map_apply]
      have hpre_K : (mQ : RightCosetQuotient (projectiveAutomorphicSubgroup F n) →
          RightCosetQuotient Λ) ⁻¹' K = eQ.symm '' K := by
        ext q
        simp only [Set.mem_preimage, Set.mem_image]
        refine ⟨fun hq ↦ ⟨eQ q, hq, eQ.left_inv q⟩, fun ⟨w, hw, hwq⟩ ↦ ?_⟩
        rw [← hwq]
        change eQ (eQ.symm w) ∈ K
        rwa [eQ.apply_symm_apply]
      rw [hpre_K]
      exact hloc _ (hK.image eQ.symm.continuous)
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
  obtain ⟨hp₁, hl₁, hi₁⟩ := hpush μ₁ hpos₁ hloc₁ hinv₁
  obtain ⟨hp₂, hl₂, hi₂⟩ := hpush μ₂ hpos₂ hloc₂ hinv₂
  obtain ⟨c, hc_pos, hmap_eq⟩ :=
    rightInvariantCosetMeasure_eq_smul_of_locallyFinite Λ
      (Measure.map mQ μ₁) (Measure.map mQ μ₂) hp₁ hl₁ hi₁ hp₂ hl₂ hi₂
  refine ⟨c, hc_pos, ?_⟩
  have hpull := congrArg (Measure.map mQ.symm) hmap_eq
  rw [Measure.map_map mQ.symm.measurable mQ.measurable,
    Measure.map_smul _ mQ.symm.measurable.aemeasurable,
    Measure.map_map mQ.symm.measurable mQ.measurable] at hpull
  simpa only [MeasurableEquiv.symm_comp_self, Measure.map_id] using hpull

/-- **Norm-One Automorphic Quotient Measure, Radial Unfolding, and Parabolic Tower Unfolding**: for
any rank $n \ge 1$ and any finite, open-positive, right-$\mathrm{GL}_n(\mathbb{A}_F)$-invariant
Borel measure $\mu_Q$ on $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$,
there exist a finite, open-positive, right-$\mathrm{GL}_n(\mathbb{A}_F)^1$-invariant Borel measure
$\mu_{Q_1}$ on $\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$ and $c_{\mathrm{rad}} >
0$ such that $\mu_{Q_1}$ is invariant under `contragredientNormOneQuot F n`, unfolds `adelicGLHaar F
n` radially across $(0, \infty) \times (\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1)$,
and unfolds across every discrete subgroup $\Lambda' \le \mathrm{GL}_n(F)$. -/
theorem exists_adelicNormOneQuotientMeasure (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n)
    (μQ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (hposQ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hfinQ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hinvQ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    let _ : MeasurableSpace (adelicNormOneGL F n) := borel (adelicNormOneGL F n)
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    ∃ (μQ₁ : Measure (RightCosetQuotient (rationalNormOneGL F n))) (c_rad : ℝ),
      0 < c_rad ∧
      Measure.IsOpenPosMeasure μQ₁ ∧
      IsFiniteMeasure μQ₁ ∧
      IsRightInvariantCosetMeasure (rationalNormOneGL F n) μQ₁ ∧
      Measure.map (contragredientNormOneQuot F n) μQ₁ = μQ₁ ∧
      (∀ Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ≥0∞, Measurable Φ →
        (∫⁻ g, Φ g ∂adelicGLHaar F n) =
          ENNReal.ofReal c_rad * ∫⁻ x : Set.Ioi (0 : ℝ),
            (∫⁻ z, leftCosetEval (rationalNormOneGL F n)
              (fun g₁ ↦ ∑' γ : GL (Fin n) F,
                Φ (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) z ∂μQ₁)
              ∂mulHaarPos) ∧
      (∀ (Λ' : Subgroup (adelicNormOneGL F n)), Λ' ≤ rationalNormOneGL F n →
        let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
        ∃ μΛ' : Measure (RightCosetQuotient Λ'),
          Measure.IsOpenPosMeasure μΛ' ∧
          (∀ K : Set (RightCosetQuotient Λ'), IsCompact K → μΛ' K < ⊤) ∧
          IsRightInvariantCosetMeasure Λ' μΛ' ∧
          ∀ H : adelicNormOneGL F n → ℝ≥0∞, Measurable H → IsLeftSubgroupInvariant Λ' H →
            (∫⁻ z, leftCosetEval (rationalNormOneGL F n)
              (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf (rationalNormOneGL F n)),
                leftCosetEval (Λ'.subgroupOf (rationalNormOneGL F n))
                  (fun γ : rationalNormOneGL F n ↦ H ((γ : adelicNormOneGL F n) * g)) c) z ∂μQ₁) =
              ∫⁻ w, leftCosetEval Λ' H w ∂μΛ') := by
  have _ : Nontrivial (AdeleRing (𝓞 F) F) :=
    show Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) from inferInstance
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let G₁ := adelicNormOneGL F n
  let Λ₁ := rationalNormOneGL F n
  let Q₁ := RightCosetQuotient Λ₁
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace G₁ := borel G₁
  let _ : MeasurableSpace Q₁ := borel Q₁
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : BorelSpace G₁ := ⟨rfl⟩
  have _ : BorelSpace Q₁ := ⟨rfl⟩
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : LocallyCompactSpace G₁ := (isClosed_adelicNormOneGL F n).locallyCompactSpace
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  let K₁_pos : TopologicalSpace.PositiveCompacts G₁ := by
    let hK := exists_compact_mem_nhds (1 : G₁)
    exact ⟨⟨Classical.choose hK, (Classical.choose_spec hK).1⟩,
      ⟨1, mem_interior_iff_mem_nhds.mpr (Classical.choose_spec hK).2⟩⟩
  let μG₁ : Measure G₁ := Measure.haarMeasure K₁_pos
  have _ : Measure.IsHaarMeasure μG₁ := Measure.isHaarMeasure_haarMeasure K₁_pos
  let μG := adelicGLHaar F n
  have _ : Measure.IsHaarMeasure μG := isHaarMeasure_adelicGLHaar F n
  have _ : Measure.IsMulRightInvariant μG := isMulRightInvariant_adelicGLHaar F n
  let eRad := adelicRadialProdHomeomorph F hn
  have _ : SigmaFinite mulHaarPos :=
    show SigmaFinite (Measure.map expMeasEquiv MeasureTheory.volume) from
      expMeasEquiv.sigmaFinite_map
  have hRad_left : Measure.IsMulLeftInvariant (Measure.map eRad (mulHaarPos.prod μG₁)) := by
    refine ⟨fun g ↦ ?_⟩
    let p₀ := eRad.symm g
    have hm_g : Measurable (g * · : G → G) := (continuous_const.mul continuous_id).measurable
    have hm_f1 : Measurable (fun x : Set.Ioi (0 : ℝ) ↦
        (⟨p₀.1.1 * x.1, mul_pos p₀.1.2 x.2⟩ : Set.Ioi (0 : ℝ))) :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _ |>.measurable
    have hm_f2 : Measurable (p₀.2 * · : G₁ → G₁) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hm_g eRad.continuous.measurable]
    have hcomp : (g * · : G → G) ∘ eRad =
        eRad ∘ Prod.map (fun x : Set.Ioi (0 : ℝ) ↦ ⟨p₀.1.1 * x.1, mul_pos p₀.1.2 x.2⟩)
          (p₀.2 * ·) := by
      funext p
      have hg_eq : g = eRad p₀ := (eRad.apply_symm_apply g).symm
      change g * eRad p = eRad (⟨p₀.1.1 * p.1.1, mul_pos p₀.1.2 p.1.2⟩, p₀.2 * p.2)
      rw [hg_eq]
      dsimp only [eRad]
      rw [adelicRadialProdHomeomorph_apply, adelicRadialProdHomeomorph_apply,
        adelicRadialProdHomeomorph_apply, adelicRadialSection_mul, Subgroup.coe_mul]
      calc (adelicRadialSection F n p₀.1 * p₀.2.1) * (adelicRadialSection F n p.1 * p.2.1)
          = adelicRadialSection F n p₀.1 * (p₀.2.1 * adelicRadialSection F n p.1) * p.2.1 := by
              group
        _ = adelicRadialSection F n p₀.1 * (adelicRadialSection F n p.1 * p₀.2.1) * p.2.1 := by
              rw [(adelicRadialSection_comm F n p.1 p₀.2.1).symm]
        _ = (adelicRadialSection F n p₀.1 * adelicRadialSection F n p.1) *
              (p₀.2.1 * p.2.1) := by group
    rw [hcomp, ← Measure.map_map eRad.continuous.measurable (hm_f1.prodMap hm_f2),
      ← Measure.map_prod_map _ _ hm_f1 hm_f2, map_mulPos_mulHaarPos p₀.1, map_mul_left_eq_self]
  have hRad_comp : IsFiniteMeasureOnCompacts (Measure.map eRad (mulHaarPos.prod μG₁)) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply eRad.continuous.measurable hK.measurableSet]
    let KP := eRad ⁻¹' K
    have hKP_comp : IsCompact KP := eRad.isClosedEmbedding.isCompact_preimage hK
    have hsub : KP ⊆ (Prod.fst '' KP) ×ˢ (Prod.snd '' KP) :=
      fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    have hc1 : IsCompact (Prod.fst '' KP) := hKP_comp.image continuous_fst
    have hc2 : IsCompact (Prod.snd '' KP) := hKP_comp.image continuous_snd
    have hm1_lt : mulHaarPos (Prod.fst '' KP) < ⊤ := by
      change (Measure.map expMeasEquiv MeasureTheory.volume) (Prod.fst '' KP) < ⊤
      rw [Measure.map_apply expMeasEquiv.measurable hc1.isClosed.measurableSet]
      have hlog_c : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ Real.log x.1) :=
        continuous_subtype_val.log fun x ↦ x.2.ne'
      have himg : expMeasEquiv ⁻¹' (Prod.fst '' KP) =
          (fun x : Set.Ioi (0 : ℝ) ↦ Real.log x.1) '' (Prod.fst '' KP) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_image]
        refine ⟨fun hu ↦ ⟨expMeasEquiv u, hu, Real.log_exp u⟩, fun ⟨x, hx, hux⟩ ↦ ?_⟩
        rw [← hux]
        have hexp : expMeasEquiv (Real.log x.1) = x := Subtype.ext (Real.exp_log x.2)
        rwa [hexp]
      rw [himg]
      exact (hc1.image hlog_c).measure_lt_top
    have hprod_lt : (mulHaarPos.prod μG₁) ((Prod.fst '' KP) ×ˢ (Prod.snd '' KP)) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hm1_lt hc2.measure_lt_top
    exact (measure_mono hsub).trans_lt hprod_lt
  have hRad_pos : Measure.IsOpenPosMeasure (Measure.map eRad (mulHaarPos.prod μG₁)) := by
    refine ⟨fun O hO ⟨g₀, hg₀⟩ ↦ ?_⟩
    rw [Measure.map_apply eRad.continuous.measurable hO.measurableSet]
    obtain ⟨U₁, V₁, hU₁_open, hV₁_open, hp_U, hp_V, hprod_sub⟩ :=
      isOpen_prod_iff.mp (hO.preimage eRad.continuous) (eRad.symm g₀).1 (eRad.symm g₀).2
        (by simpa using hg₀)
    have hU₁_pos : 0 < mulHaarPos U₁ := by
      change 0 < (Measure.map expMeasEquiv MeasureTheory.volume) U₁
      rw [Measure.map_apply expMeasEquiv.measurable hU₁_open.measurableSet]
      have hcont_exp : Continuous expMeasEquiv :=
        Real.continuous_exp.subtype_mk fun u ↦ Real.exp_pos u
      exact (hU₁_open.preimage hcont_exp).measure_pos MeasureTheory.volume
        ⟨Real.log (eRad.symm g₀).1.1, by
          change expMeasEquiv (Real.log (eRad.symm g₀).1.1) ∈ U₁
          have hexp : expMeasEquiv (Real.log (eRad.symm g₀).1.1) = (eRad.symm g₀).1 :=
            Subtype.ext (Real.exp_log (eRad.symm g₀).1.2)
          rwa [hexp]⟩
    have hV₁_pos : 0 < μG₁ V₁ := hV₁_open.measure_pos μG₁ ⟨(eRad.symm g₀).2, hp_V⟩
    have hprod_le : mulHaarPos U₁ * μG₁ V₁ ≤ (mulHaarPos.prod μG₁) (eRad ⁻¹' O) := by
      rw [← Measure.prod_prod]
      exact measure_mono hprod_sub
    exact ((ENNReal.mul_pos hU₁_pos.ne' hV₁_pos.ne').trans_le hprod_le).ne'
  have _ : Measure.IsHaarMeasure (Measure.map eRad (mulHaarPos.prod μG₁)) := ⟨⟩
  let c₀ : ℝ≥0 := Measure.haarScalarFactor μG (Measure.map eRad (mulHaarPos.prod μG₁))
  have hc₀_pos : 0 < c₀ := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hμG_eq : μG = (c₀ : ℝ≥0∞) • Measure.map eRad (mulHaarPos.prod μG₁) :=
    Measure.isMulLeftInvariant_eq_smul μG _
  have hIoo_pos : mulHaarPos (Set.Ioo ⟨1, zero_lt_one⟩ ⟨2, by norm_num⟩) ≠ 0 ∧
      mulHaarPos (Set.Ioo ⟨1, zero_lt_one⟩ ⟨2, by norm_num⟩) ≠ ⊤ := by
    let I_sub : Set (Set.Ioi (0 : ℝ)) := Set.Ioo ⟨1, zero_lt_one⟩ ⟨2, by norm_num⟩
    have hpre : expMeasEquiv ⁻¹' I_sub = Set.Ioo 0 (Real.log 2) := by
      ext u
      simp only [I_sub, Set.mem_preimage, Set.mem_Ioo]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have h1' : (1 : ℝ) < Real.exp u := Subtype.mk_lt_mk.mp h1
        have h2' : Real.exp u < 2 := Subtype.mk_lt_mk.mp h2
        exact ⟨Real.exp_lt_exp.mp (by simpa using h1'),
          (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2'⟩
      · exact ⟨Subtype.mk_lt_mk.mpr (by simpa using Real.exp_strictMono h1),
          Subtype.mk_lt_mk.mpr ((Real.lt_log_iff_exp_lt (by norm_num)).mp h2)⟩
    change (Measure.map expMeasEquiv MeasureTheory.volume) I_sub ≠ 0 ∧
      (Measure.map expMeasEquiv MeasureTheory.volume) I_sub ≠ ⊤
    rw [Measure.map_apply expMeasEquiv.measurable isOpen_Ioo.measurableSet, hpre,
      Real.volume_Ioo, sub_zero]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)) |>.ne', ENNReal.ofReal_lt_top.ne⟩
  have _ : Measure.IsMulRightInvariant μG₁ := by
    refine ⟨fun g₁ ↦ ?_⟩
    let I_sub : Set (Set.Ioi (0 : ℝ)) := Set.Ioo ⟨1, zero_lt_one⟩ ⟨2, by norm_num⟩
    ext E hE
    have hrm := map_mul_right_eq_self μG g₁.1
    have hcomp : (· * g₁.1 : G → G) ∘ eRad = eRad ∘ Prod.map id (· * g₁) := funext fun p ↦ by
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, eRad]
      rw [adelicRadialProdHomeomorph_apply, adelicRadialProdHomeomorph_apply]
      exact mul_assoc (adelicRadialSection F n p.1) p.2.1 g₁.1
    have hm_rG : Measurable (· * g₁.1 : G → G) := (continuous_id.mul continuous_const).measurable
    have hm_r1 : Measurable (· * g₁ : G₁ → G₁) := (continuous_id.mul continuous_const).measurable
    have h1 := congrArg (fun ν : Measure G ↦ ν (eRad '' (I_sub ×ˢ E))) hrm
    rw [hμG_eq, Measure.map_smul _ hm_rG.aemeasurable,
      Measure.map_map hm_rG eRad.continuous.measurable, hcomp,
      ← Measure.map_map eRad.continuous.measurable (measurable_id.prodMap hm_r1),
      ← Measure.map_prod_map _ _ measurable_id hm_r1, Measure.map_id] at h1
    have hmeas_im : MeasurableSet (eRad '' (I_sub ×ˢ E)) := by
      have him_eq : eRad '' (I_sub ×ˢ E) = eRad.symm ⁻¹' (I_sub ×ˢ E) := by
        ext g
        simp only [Set.mem_image, Set.mem_preimage]
        refine ⟨fun ⟨p, hp, hpg⟩ ↦ ?_, fun hg ↦ ⟨eRad.symm g, hg, eRad.apply_symm_apply g⟩⟩
        rw [← hpg, eRad.symm_apply_apply]
        exact hp
      rw [him_eq]
      exact (isOpen_Ioo.measurableSet.prod hE).preimage eRad.symm.continuous.measurable
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply eRad.continuous.measurable hmeas_im,
      Measure.map_apply eRad.continuous.measurable hmeas_im,
      Set.preimage_image_eq _ eRad.injective, Measure.prod_prod, Measure.prod_prod] at h1
    have h2 := (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hc₀_pos.ne')
      ENNReal.coe_ne_top).mp h1
    exact (ENNReal.mul_right_inj hIoo_pos.1 hIoo_pos.2).mp h2
  obtain ⟨μQ₁, hposQ₁, hlocQ₁, hinvQ₁, hunfold_G₁, htower_Q₁⟩ :=
    exists_unimodularDiscreteQuotientMeasure Λ₁ μG₁ inferInstance inferInstance
  -- Finiteness of μQ₁ via projection Q₁ → Q and compactness of IdeleClassGroup.normOne F
  let π₁ : G₁ → Q₁ := Quotient.mk (QuotientGroup.rightRel Λ₁)
  have hπ₁_cont : Continuous π₁ := continuous_quot_mk
  have hπ₁_open : IsOpenMap π₁ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Λ₁
  let πQ : G → Q := Quotient.mk (QuotientGroup.rightRel H_proj)
  have hπQ_cont : Continuous πQ := continuous_quot_mk
  have hπQ_open : IsOpenMap πQ := AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk H_proj
  have hfinQ₁ : IsFiniteMeasure μQ₁ := by
    let p_proj : Q₁ → Q := Quotient.map' Subtype.val fun a b hab ↦ by
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      obtain ⟨γ, hγ⟩ := mem_rationalNormOneGL_iff.mp hab
      exact Subgroup.mem_sup_right ⟨γ, hγ.symm⟩
    have hp_cont : Continuous p_proj :=
      continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr
        (hW.preimage (hπQ_cont.comp continuous_subtype_val))
    let cAct : IdeleClassGroup.normOne F → Q₁ → Q₁ := fun c ↦
      Quotient.lift
        (fun z : IdeleGroup (𝓞 F) F ↦
          if hz : ideleNorm z = 1 then
            rightMulCoset Λ₁ ⟨Matrix.GeneralLinearGroup.scalar (Fin n) z, by
              rw [mem_adelicNormOneGL_iff, glAdelicNorm_apply F]
              have hdet : Matrix.GeneralLinearGroup.det
                  (Matrix.GeneralLinearGroup.scalar (Fin n) z) = z ^ n := by
                apply Units.ext
                change (Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)).det = _
                rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  Units.val_pow_eq_pow_val]
              rw [hdet, map_pow, hz, one_pow]⟩
          else id)
        (fun z₁ z₂ hrel ↦ by
          have hz₁_iff : ideleNorm z₁ = 1 ↔ ideleNorm z₂ = 1 := by
            have heq : (z₁ : IdeleClassGroup (𝓞 F) F) = (z₂ : IdeleClassGroup (𝓞 F) F) :=
              Quotient.sound hrel
            rw [← ideleClassNorm_mk z₁, ← ideleClassNorm_mk z₂, heq]
          by_cases hz₁ : ideleNorm z₁ = 1
          · have hz₂ : ideleNorm z₂ = 1 := hz₁_iff.mp hz₁
            simp only [hz₁, hz₂, ↓reduceDIte]
            funext q
            obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q
            rw [rightMulCoset_mk, rightMulCoset_mk]
            refine Quotient.sound ?_
            change QuotientGroup.rightRel Λ₁ _ _
            rw [QuotientGroup.rightRel_apply]
            obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp hrel
            refine mem_rationalNormOneGL_iff.mpr ⟨Matrix.GeneralLinearGroup.scalar (Fin n) a, ?_⟩
            change (g₁.1 * Matrix.GeneralLinearGroup.scalar (Fin n) z₂) *
              (g₁.1 * Matrix.GeneralLinearGroup.scalar (Fin n) z₁)⁻¹ =
              rationalGLHom (𝓞 F) F n (Matrix.GeneralLinearGroup.scalar (Fin n) a)
            have hcomm : ∀ z : IdeleGroup (𝓞 F) F,
                g₁.1 * Matrix.GeneralLinearGroup.scalar (Fin n) z =
                  Matrix.GeneralLinearGroup.scalar (Fin n) z * g₁.1 := fun z ↦ by
              apply Units.ext
              rw [Units.val_mul, Units.val_mul]
              change g₁.1.val * Matrix.diagonal _ = Matrix.diagonal _ * g₁.1.val
              refine Matrix.ext fun i j ↦ ?_
              rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
              exact mul_comm _ _
            rw [hcomm z₁, hcomm z₂]
            have hcancel : (Matrix.GeneralLinearGroup.scalar (Fin n) z₂ * g₁.1) *
                (Matrix.GeneralLinearGroup.scalar (Fin n) z₁ * g₁.1)⁻¹ =
                Matrix.GeneralLinearGroup.scalar (Fin n) (z₁⁻¹ * z₂) := by
              calc (Matrix.GeneralLinearGroup.scalar (Fin n) z₂ * g₁.1) *
                    (Matrix.GeneralLinearGroup.scalar (Fin n) z₁ * g₁.1)⁻¹
                  = Matrix.GeneralLinearGroup.scalar (Fin n) z₂ *
                      (Matrix.GeneralLinearGroup.scalar (Fin n) z₁)⁻¹ := by group
                _ = Matrix.GeneralLinearGroup.scalar (Fin n) (z₂ * z₁⁻¹) := by
                      rw [← map_inv, ← map_mul]
                _ = Matrix.GeneralLinearGroup.scalar (Fin n) (z₁⁻¹ * z₂) := by rw [mul_comm z₂]
            rw [hcancel, ← ha]
            apply Units.ext
            refine Matrix.ext fun i j ↦ ?_
            rw [rationalGLHom_val_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
              rfl
            · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
          · have hz₂ : ¬ ideleNorm z₂ = 1 := fun h ↦ hz₁ (hz₁_iff.mpr h)
            simp only [hz₁, hz₂, ↓reduceDIte])
        c.1
    have hcAct_cont : Continuous (fun p : IdeleClassGroup.normOne F × Q₁ ↦ cAct p.1 p.2) := by
      refine continuous_def.mpr fun W hW ↦ ?_
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨c₁, q₀⟩ hmem
      obtain ⟨z₀, hz₀_mk⟩ := QuotientGroup.mk_surjective c₁.1
      obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
      let I₁ : Subgroup (IdeleGroup (𝓞 F) F) := (ideleNorm (K := F)).ker
      let q₁_map : I₁ → IdeleClassGroup.normOne F := fun z ↦
        ⟨(z.1 : IdeleClassGroup (𝓞 F) F), IdeleClassGroup.mk_mem_normOne_iff.mpr z.2⟩
      have hq₁_open : IsOpenMap q₁_map := by
        intro U hU
        obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
        rw [isOpen_induced_iff]
        refine ⟨(QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)) '' V,
          QuotientGroup.isOpenMap_coe V hV_open, ?_⟩
        ext c
        simp only [Set.mem_preimage, Set.mem_image]
        refine ⟨fun ⟨v, hv, hvc⟩ ↦ ?_, fun ⟨z, hzV, hzc⟩ ↦ ?_⟩
        · have hv_mem : (v : IdeleClassGroup (𝓞 F) F) ∈ IdeleClassGroup.normOne F := by
            change ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)) v) ∈
              IdeleClassGroup.normOne F
            rw [hvc]
            exact c.2
          exact ⟨⟨v, IdeleClassGroup.mk_mem_normOne_iff.mp hv_mem⟩, hv, Subtype.ext hvc⟩
        · subst hzc
          exact ⟨z.1, hzV, rfl⟩
      let mapI : I₁ × G₁ → Q₁ := fun p ↦
        π₁ (p.2 * ⟨Matrix.GeneralLinearGroup.scalar (Fin n) p.1.1, by
          rw [mem_adelicNormOneGL_iff, glAdelicNorm_apply F]
          have hdet : Matrix.GeneralLinearGroup.det
              (Matrix.GeneralLinearGroup.scalar (Fin n) p.1.1) = p.1.1 ^ n := by
            apply Units.ext
            change (Matrix.diagonal fun _ : Fin n ↦ (p.1.1 : AdeleRing (𝓞 F) F)).det = _
            rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Units.val_pow_eq_pow_val]
          rw [hdet, map_pow, p.1.2, one_pow]⟩)
      have hmapI_cont : Continuous mapI :=
        hπ₁_cont.comp (continuous_snd.mul
          (((continuous_scalar_adelicGL F n).comp
            (continuous_subtype_val.comp continuous_fst)).subtype_mk _))
      have hz₀_1 : ideleNorm z₀ = 1 := IdeleClassGroup.mk_mem_normOne_iff.mp (hz₀_mk ▸ c₁.2)
      have hval_eq : ∀ (z : I₁) (g : G₁), cAct (q₁_map z) (π₁ g) = mapI (z, g) := fun z g ↦ by
        have hz1 : ideleNorm z.1 = 1 := z.2
        dsimp only [cAct, q₁_map]
        change (if hz : ideleNorm z.1 = 1 then _ else id) (π₁ g) = mapI (z, g)
        simp only [hz1, ↓reduceDIte]
        exact rightMulCoset_mk _ _ g
      have hc₁_eq : q₁_map ⟨z₀, hz₀_1⟩ = c₁ := Subtype.ext hz₀_mk
      have hmem_I : ((⟨z₀, hz₀_1⟩ : I₁), g₀) ∈ mapI ⁻¹' W := by
        change mapI (⟨z₀, hz₀_1⟩, g₀) ∈ W
        rw [← hval_eq, hc₁_eq]
        exact hmem
      have hnhds_I := (hW.preimage hmapI_cont).mem_nhds hmem_I
      rw [nhds_prod_eq] at hnhds_I
      obtain ⟨A₁, hA₁, A₂, hA₂, hsub_I⟩ := Filter.mem_prod_iff.mp hnhds_I
      obtain ⟨O₁, hO₁_sub, hO₁_open, hzO₁⟩ := mem_nhds_iff.mp hA₁
      obtain ⟨O₂, hO₂_sub, hO₂_open, hgO₂⟩ := mem_nhds_iff.mp hA₂
      refine ⟨(q₁_map '' O₁) ×ˢ (π₁ '' O₂), ?_,
        (hq₁_open O₁ hO₁_open).prod (hπ₁_open O₂ hO₂_open),
        ⟨⟨⟨z₀, hz₀_1⟩, hzO₁, hc₁_eq⟩, ⟨g₀, hgO₂, rfl⟩⟩⟩
      rintro ⟨_, _⟩ ⟨⟨z, hzO₁', rfl⟩, ⟨g, hgO₂', rfl⟩⟩
      change cAct (q₁_map z) (π₁ g) ∈ W
      rw [hval_eq]
      exact hsub_I ⟨hO₁_sub hzO₁', hO₂_sub hgO₂'⟩
    have hp_surj : Function.Surjective p_proj := fun q ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      refine ⟨π₁ (eRad.symm g).2, ?_⟩
      change πQ (eRad.symm g).2.1 = πQ g
      conv_rhs =>
        rw [(eRad.apply_symm_apply g).symm]
        dsimp only [eRad]
        rw [adelicRadialProdHomeomorph_apply]
      refine Quotient.sound ?_
      change QuotientGroup.rightRel H_proj (eRad.symm g).2.1
        (adelicRadialSection F n (eRad.symm g).1 * (eRad.symm g).2.1)
      rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
      exact Subgroup.mem_sup_left (adelicRadialSection_mem_scalarRange F hn _)
    have hp_fiber : ∀ (h₁ g₁ : G₁), p_proj (π₁ h₁) = p_proj (π₁ g₁) →
        ∃ c : IdeleClassGroup.normOne F, cAct c (π₁ g₁) = π₁ h₁ := by
      intro h₁ g₁ heq
      have hrel : g₁.1 * h₁.1⁻¹ ∈ H_proj := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
      have hZ_comm : ∀ (z : IdeleGroup (𝓞 F) F) (x : G),
          x * Matrix.GeneralLinearGroup.scalar (Fin n) z =
            Matrix.GeneralLinearGroup.scalar (Fin n) z * x := fun z x ↦ by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul]
        change x.val * Matrix.diagonal _ = Matrix.diagonal _ * x.val
        refine Matrix.ext fun i j ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        exact mul_comm _ _
      let S_ZR : Subgroup G :=
        { carrier := {x | ∃ z : IdeleGroup (𝓞 F) F, ∃ γ : GL (Fin n) F,
            x = Matrix.GeneralLinearGroup.scalar (Fin n) z * rationalGLHom (𝓞 F) F n γ}
          one_mem' := ⟨1, 1, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨z₁, γ₁, rfl⟩ ⟨z₂, γ₂, rfl⟩
            refine ⟨z₁ * z₂, γ₁ * γ₂, ?_⟩
            rw [map_mul, map_mul]
            calc (Matrix.GeneralLinearGroup.scalar (Fin n) z₁ * rationalGLHom (𝓞 F) F n γ₁) *
                  (Matrix.GeneralLinearGroup.scalar (Fin n) z₂ * rationalGLHom (𝓞 F) F n γ₂)
                = Matrix.GeneralLinearGroup.scalar (Fin n) z₁ *
                    (rationalGLHom (𝓞 F) F n γ₁ * Matrix.GeneralLinearGroup.scalar (Fin n) z₂) *
                    rationalGLHom (𝓞 F) F n γ₂ := by group
              _ = Matrix.GeneralLinearGroup.scalar (Fin n) z₁ *
                    (Matrix.GeneralLinearGroup.scalar (Fin n) z₂ * rationalGLHom (𝓞 F) F n γ₁) *
                    rationalGLHom (𝓞 F) F n γ₂ := by rw [hZ_comm z₂]
              _ = (Matrix.GeneralLinearGroup.scalar (Fin n) z₁ *
                    Matrix.GeneralLinearGroup.scalar (Fin n) z₂) *
                    (rationalGLHom (𝓞 F) F n γ₁ * rationalGLHom (𝓞 F) F n γ₂) := by group
          inv_mem' := by
            rintro _ ⟨z, γ, rfl⟩
            refine ⟨z⁻¹, γ⁻¹, ?_⟩
            rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, hZ_comm z⁻¹] }
      obtain ⟨z, γ, hzr⟩ :=
        (sup_le (fun x ⟨z, hz⟩ ↦ ⟨z, 1, by rw [← hz]; simp⟩)
          (fun x ⟨γ, hγ⟩ ↦ ⟨1, γ, by rw [← hγ]; simp⟩) : H_proj ≤ S_ZR) hrel
      have hz_inv1 : ideleNorm z⁻¹ = 1 := by
        have h1 : glAdelicNorm F n (g₁.1 * h₁.1⁻¹) = 1 := by
          rw [map_mul, map_inv, mem_adelicNormOneGL_iff.mp g₁.2,
            mem_adelicNormOneGL_iff.mp h₁.2, inv_one, mul_one]
        rw [hzr, map_mul, glAdelicNorm_rationalGL F, mul_one, glAdelicNorm_apply F] at h1
        have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
            z ^ n := by
          apply Units.ext
          change (Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)).det = _
          rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Units.val_pow_eq_pow_val]
        rw [hdet, map_pow] at h1
        have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        have hr_pow : ((ideleNorm z : ℝ≥0) : ℝ) ^ n = 1 := by
          have hv := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) h1
          simpa only [Units.val_pow_eq_pow_val, NNReal.coe_pow, Units.val_one,
            NNReal.coe_one] using hv
        have hr_one : ((ideleNorm z : ℝ≥0) : ℝ) = 1 := by
          have hpos : (0 : ℝ) < ((ideleNorm z : ℝ≥0) : ℝ) :=
            NNReal.coe_pos.mpr (ideleNorm z).ne_zero.bot_lt
          have h_eq : (((ideleNorm z : ℝ≥0) : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = (1 : ℝ) ^ ((n : ℝ)⁻¹) :=
            congrArg (fun u : ℝ ↦ u ^ ((n : ℝ)⁻¹)) hr_pow
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
             mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one, Real.one_rpow] at h_eq
        have hz1 : ideleNorm z = 1 := by
          apply Units.ext
          ext
          exact hr_one
        rw [map_inv, hz1, inv_one]
      refine ⟨⟨(z⁻¹ : IdeleClassGroup (𝓞 F) F),
        IdeleClassGroup.mk_mem_normOne_iff.mpr hz_inv1⟩, ?_⟩
      dsimp only [cAct]
      change (if hz : ideleNorm z⁻¹ = 1 then _ else id) (π₁ g₁) = π₁ h₁
      simp only [hz_inv1, ↓reduceDIte]
      rw [rightMulCoset_mk]
      refine Quotient.sound ?_
      change QuotientGroup.rightRel Λ₁ _ h₁
      rw [QuotientGroup.rightRel_apply]
      refine mem_rationalNormOneGL_iff.mpr ⟨γ⁻¹, ?_⟩
      change h₁.1 * (g₁.1 * Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹)⁻¹ =
        rationalGLHom (𝓞 F) F n γ⁻¹
      have hh₁_eq : h₁.1 = rationalGLHom (𝓞 F) F n γ⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹ * g₁.1 := by
        have hinv_zr := congrArg Inv.inv hzr
        rw [_root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev, ← map_inv, ← map_inv] at hinv_zr
        calc h₁.1 = (h₁.1 * g₁.1⁻¹) * g₁.1 := by group
          _ = rationalGLHom (𝓞 F) F n γ⁻¹ *
              Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹ * g₁.1 := by rw [hinv_zr]
      rw [hh₁_eq, hZ_comm z⁻¹ g₁.1]
      group
    let νQ : Measure Q := Measure.map p_proj μQ₁
    have hpos_νQ : Measure.IsOpenPosMeasure νQ :=
      ⟨fun O hO ⟨q₀, hq₀⟩ ↦ by
        obtain ⟨x₀, rfl⟩ := hp_surj q₀
        rw [Measure.map_apply hp_cont.measurable hO.measurableSet]
        exact ((hO.preimage hp_cont).measure_pos μQ₁ ⟨x₀, hq₀⟩).ne'⟩
    have hinv_νQ : IsRightInvariantCosetMeasure H_proj νQ := fun g ↦ by
      have hrmQ_cont : Continuous (rightMulCoset H_proj g) := by
        refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
        have hc : rightMulCoset H_proj g ∘ πQ = fun x ↦ πQ (x * g) :=
          funext fun x ↦ rightMulCoset_mk H_proj g x
        exact hW.preimage (hc.symm ▸ hπQ_cont.comp (continuous_id.mul continuous_const))
      let g₁ : G₁ := (eRad.symm g).2
      have hrm₁_cont : Continuous (rightMulCoset Λ₁ g₁) := by
        refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
        have hc : rightMulCoset Λ₁ g₁ ∘ π₁ = fun x ↦ π₁ (x * g₁) :=
          funext fun x ↦ rightMulCoset_mk Λ₁ g₁ x
        exact hW.preimage (hc.symm ▸ hπ₁_cont.comp (continuous_id.mul continuous_const))
      have hcomm_p : rightMulCoset H_proj g ∘ p_proj = p_proj ∘ rightMulCoset Λ₁ g₁ := by
        funext x
        obtain ⟨h₁, rfl⟩ := Quotient.exists_rep x
        change rightMulCoset H_proj g (πQ h₁.1) = p_proj (rightMulCoset Λ₁ g₁ (π₁ h₁))
        rw [rightMulCoset_mk, rightMulCoset_mk]
        change πQ (h₁.1 * g) = πQ (h₁.1 * g₁.1)
        conv_lhs =>
          rw [(eRad.apply_symm_apply g).symm]
          dsimp only [eRad]
          rw [adelicRadialProdHomeomorph_apply]
        refine (Quotient.sound ?_).symm
        change QuotientGroup.rightRel H_proj (h₁.1 * g₁.1)
          (h₁.1 * (adelicRadialSection F n (eRad.symm g).1 * g₁.1))
        rw [QuotientGroup.rightRel_apply]
        have hc : (h₁.1 * (adelicRadialSection F n (eRad.symm g).1 * g₁.1)) *
            (h₁.1 * g₁.1)⁻¹ = adelicRadialSection F n (eRad.symm g).1 := by
          calc h₁.1 * (adelicRadialSection F n (eRad.symm g).1 * g₁.1) * (h₁.1 * g₁.1)⁻¹
              = (h₁.1 * adelicRadialSection F n (eRad.symm g).1) * g₁.1 *
                  (g₁.1⁻¹ * h₁.1⁻¹) := by group
            _ = (adelicRadialSection F n (eRad.symm g).1 * h₁.1) * g₁.1 *
                  (g₁.1⁻¹ * h₁.1⁻¹) := by rw [← adelicRadialSection_comm]
            _ = adelicRadialSection F n (eRad.symm g).1 := by group
        rw [hc]
        exact Subgroup.mem_sup_left (adelicRadialSection_mem_scalarRange F hn _)
      dsimp only [νQ]
      rw [Measure.map_map hrmQ_cont.measurable hp_cont.measurable, hcomm_p,
        ← Measure.map_map hp_cont.measurable hrm₁_cont.measurable, hinvQ₁ g₁]
    have hloc_νQ : ∀ K : Set Q, IsCompact K → νQ K < ⊤ := by
      have _ : CompactSpace (IdeleClassGroup.normOne F) := IdeleClassGroup.compactSpace_normOne F
      intro K hK
      have hc_at : ∀ q ∈ K, ∃ W : Set G, IsCompact W ∧ πQ '' W ∈ 𝓝 q := fun q _ ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds g
        exact ⟨W, hW_comp, hπQ_open.image_mem_nhds hW_nhds⟩
      choose Wq hWq_comp hWq_nhds using hc_at
      choose Oq hOq_sub hOq_open hqOq using fun q (hq : q ∈ K) ↦ mem_nhds_iff.mp (hWq_nhds q hq)
      obtain ⟨F_fin, hF_cov⟩ := hK.elim_finite_subcover (fun r : K ↦ Oq r.1 r.2)
        (fun r ↦ hOq_open r.1 r.2) (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqOq q hq⟩)
      have hW_lt : ∀ r : K, νQ (Oq r.1 r.2) < ⊤ := fun r ↦ by
        rw [Measure.map_apply hp_cont.measurable (hOq_open r.1 r.2).measurableSet]
        let W₁ : Set G₁ := Prod.snd '' (eRad.symm '' Wq r.1 r.2)
        have hW₁_comp : IsCompact W₁ :=
          ((hWq_comp r.1 r.2).image eRad.symm.continuous).image continuous_snd
        let K₁_big : Set Q₁ :=
          (fun p : IdeleClassGroup.normOne F × Q₁ ↦ cAct p.1 p.2) '' (Set.univ ×ˢ (π₁ '' W₁))
        have hK₁_comp : IsCompact K₁_big :=
          (isCompact_univ.prod (hW₁_comp.image hπ₁_cont)).image hcAct_cont
        have hsub : p_proj ⁻¹' Oq r.1 r.2 ⊆ K₁_big := by
          intro x hx
          obtain ⟨h₁, rfl⟩ := Quotient.exists_rep x
          obtain ⟨g, hgW, hπg⟩ := hOq_sub r.1 r.2 hx
          let g₁ : G₁ := (eRad.symm g).2
          have hg₁W₁ : g₁ ∈ W₁ := ⟨eRad.symm g, ⟨g, hgW, rfl⟩, rfl⟩
          have hp_eq : p_proj (π₁ h₁) = p_proj (π₁ g₁) := by
            refine hπg.symm.trans ?_
            change πQ g = πQ g₁.1
            conv_lhs =>
              rw [(eRad.apply_symm_apply g).symm]
              dsimp only [eRad]
              rw [adelicRadialProdHomeomorph_apply]
            refine (Quotient.sound ?_).symm
            change QuotientGroup.rightRel H_proj g₁.1
              (adelicRadialSection F n (eRad.symm g).1 * g₁.1)
            rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
            exact Subgroup.mem_sup_left (adelicRadialSection_mem_scalarRange F hn _)
          obtain ⟨c, hc_eq⟩ := hp_fiber h₁ g₁ hp_eq
          exact ⟨(c, π₁ g₁), ⟨Set.mem_univ c, ⟨g₁, hg₁W₁, rfl⟩⟩, hc_eq⟩
        exact (measure_mono hsub).trans_lt (hlocQ₁ K₁_big hK₁_comp)
      calc νQ K
          ≤ νQ (⋃ r ∈ F_fin, Oq r.1 r.2) := measure_mono hF_cov
        _ ≤ ∑ r ∈ F_fin, νQ (Oq r.1 r.2) := measure_biUnion_finset_le F_fin _
        _ < ⊤ := ENNReal.sum_lt_top.mpr fun r _ ↦ hW_lt r
    obtain ⟨c_Q, _, hc_Q_eq⟩ :=
      projectiveAutomorphicMeasure_eq_smul_of_locallyFinite hn νQ μQ
        hpos_νQ hloc_νQ hinv_νQ hposQ (fun K _ ↦ measure_lt_top μQ K) hinvQ
    refine ⟨?_⟩
    have huniv_eq : μQ₁ Set.univ = νQ Set.univ := by
      dsimp only [νQ]
      rw [Measure.map_apply hp_cont.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv_eq, hc_Q_eq, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinQ.measure_univ_lt_top
  -- Contragredient invariance of μQ₁
  have hcontra_μQ₁ : Measure.map (contragredientNormOneQuot F n) μQ₁ = μQ₁ := by
    let e_c := contragredientNormOneQuot F n
    let μ_c := Measure.map e_c μQ₁
    have hpos_c : Measure.IsOpenPosMeasure μ_c :=
      ⟨fun O hO hOne ↦ by
        rw [Measure.map_apply e_c.continuous.measurable hO.measurableSet]
        exact ((hO.preimage e_c.continuous).measure_pos μQ₁ (hOne.preimage e_c.surjective)).ne'⟩
    have hfin_c : IsFiniteMeasure μ_c := ⟨by
      rw [Measure.map_apply e_c.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      exact hfinQ₁.measure_univ_lt_top⟩
    have hinv_c : IsRightInvariantCosetMeasure Λ₁ μ_c := fun g₁ ↦ by
      let g₁' := contragredientNormOneGL F n g₁
      have hm_1 : Continuous (rightMulCoset Λ₁ g₁) := by
        refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
        have hc : rightMulCoset Λ₁ g₁ ∘ π₁ = fun x ↦ π₁ (x * g₁) :=
          funext fun x ↦ rightMulCoset_mk Λ₁ g₁ x
        exact hW.preimage (hc.symm ▸ hπ₁_cont.comp (continuous_id.mul continuous_const))
      have hm_2 : Continuous (rightMulCoset Λ₁ g₁') := by
        refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
        have hc : rightMulCoset Λ₁ g₁' ∘ π₁ = fun x ↦ π₁ (x * g₁') :=
          funext fun x ↦ rightMulCoset_mk Λ₁ g₁' x
        exact hW.preimage (hc.symm ▸ hπ₁_cont.comp (continuous_id.mul continuous_const))
      have hcomm : rightMulCoset Λ₁ g₁ ∘ e_c = e_c ∘ rightMulCoset Λ₁ g₁' := by
        funext z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change rightMulCoset Λ₁ g₁ (e_c (π₁ x)) = e_c (rightMulCoset Λ₁ g₁' (π₁ x))
        rw [rightMulCoset_mk, contragredientNormOneQuot_mk, rightMulCoset_mk,
          contragredientNormOneQuot_mk]
        congr 1
        apply Subtype.ext
        rw [Subgroup.coe_mul, coe_contragredientNormOneGL, coe_contragredientNormOneGL,
          Subgroup.coe_mul, map_mul]
        dsimp only [g₁']
        rw [coe_contragredientNormOneGL, contragredientGL_apply_contragredientGL]
      dsimp only [μ_c]
      rw [Measure.map_map hm_1.measurable e_c.continuous.measurable, hcomm,
        ← Measure.map_map e_c.continuous.measurable hm_2.measurable, hinvQ₁ g₁']
    obtain ⟨c_ι, _, hc_ι_eq⟩ :=
      rightInvariantCosetMeasure_eq_smul_of_discrete Λ₁ μ_c μQ₁
        hpos_c hfin_c hinv_c hposQ₁ hfinQ₁ hinvQ₁
    have hu_pos : μQ₁ Set.univ ≠ 0 := (isOpen_univ.measure_pos μQ₁ ⟨π₁ 1, trivial⟩).ne'
    have hu_top : μQ₁ Set.univ ≠ ⊤ := hfinQ₁.measure_univ_lt_top.ne
    have hev := congrArg (fun ν : Measure Q₁ ↦ ν Set.univ) hc_ι_eq
    dsimp only [μ_c] at hev
    rw [Measure.map_apply e_c.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      smul_apply, smul_eq_mul] at hev
    have hev1 : 1 * μQ₁ Set.univ = ENNReal.ofReal c_ι * μQ₁ Set.univ := by
      rw [one_mul]
      exact hev
    have hc1 : ENNReal.ofReal c_ι = 1 := ((ENNReal.mul_left_inj hu_pos hu_top).mp hev1).symm
    rw [hc1, one_smul] at hc_ι_eq
    exact hc_ι_eq
  let e_rat : GL (Fin n) F ≃ Λ₁ :=
    Equiv.ofBijective
      (fun γ ↦ ⟨⟨rationalGLHom (𝓞 F) F n γ,
          mem_adelicNormOneGL_iff.mpr (glAdelicNorm_rationalGL F γ)⟩,
        mem_rationalNormOneGL_iff.mpr ⟨γ, rfl⟩⟩)
      ⟨fun γ₁ γ₂ h ↦ by
        have hmat := congrArg (fun x : Λ₁ ↦ x.1.1) h
        apply Units.ext
        refine Matrix.ext fun i j ↦
          (RingHom.injective (algebraMap F (AdeleRing (𝓞 F) F))) ?_
        have hval := congrArg (Units.val : GL (Fin n) (AdeleRing (𝓞 F) F) → _) hmat
        simpa [rationalGLHom_val_apply] using congrFun (congrFun hval i) j,
       fun γΛ ↦ by
        obtain ⟨γ, hγ⟩ := mem_rationalNormOneGL_iff.mp γΛ.2
        exact ⟨γ, Subtype.ext (Subtype.ext hγ.symm)⟩⟩
  refine ⟨μQ₁, (c₀ : ℝ), hc₀_pos, hposQ₁, hfinQ₁, hinvQ₁, hcontra_μQ₁, ?_, htower_Q₁⟩
  intro Φ hΦ
  rw [ENNReal.ofReal_coe_nnreal]
  change (∫⁻ g, Φ g ∂μG) = _
  have hΦ_rad : AEMeasurable (fun a ↦ Φ (eRad a)) (mulHaarPos.prod μG₁) :=
    (hΦ.comp eRad.continuous.measurable).aemeasurable
  rw [hμG_eq, lintegral_smul_measure, smul_eq_mul, lintegral_map hΦ eRad.continuous.measurable,
    lintegral_prod _ hΦ_rad]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hm_x : Measurable (fun g₁ : G₁ ↦ Φ (eRad (x, g₁))) :=
    hΦ.comp (eRad.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  rw [hunfold_G₁ _ hm_x]
  refine lintegral_congr fun z ↦ ?_
  congr 1
  funext g₁
  rw [← e_rat.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have her : ((e_rat γ : G₁) : G) = rationalGLHom (𝓞 F) F n γ := rfl
  simp only [eRad, adelicRadialProdHomeomorph_apply, Subgroup.coe_mul, her, mul_assoc]

end NormOneQuotientMeasure

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
