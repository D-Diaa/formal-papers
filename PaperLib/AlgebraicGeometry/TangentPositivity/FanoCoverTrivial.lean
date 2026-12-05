/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.EndomorphismSplit
public import PaperLib.AlgebraicGeometry.TangentPositivity.FixedPointTrace
public import PaperLib.AlgebraicGeometry.TangentPositivity.InvariantDescent
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreCriterion
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing

import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.AlgebraicGeometry.TangentPositivity.ProjBundleTrivial
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Projective Embeddings, Group Actions, and Pullback Surjectivity

Auxiliary results on projective embeddings from bases of global sections, group actions on
invertible sheaves, and surjectivity of pullback on global sections of twisting sheaves:

- `exists_eigenbasis_of_pow_eq_one` and `isClosedImmersion_toProjectiveSpace_of_basis`:
  finite-order endomorphisms over an algebraically closed field of characteristic zero admit an
  eigenbasis, and any basis of global sections of a very ample invertible sheaf on a proper
  scheme yields a closed immersion into projective space.
- `subsingleton_of_finrank_eq_one`, `isInvariant_nonvanishingLocus_of_eigen`, and
  `pullbackSectionsAct_sectionRatio`: a group acting freely on $K$-points of a proper smooth
  variety admitting a very ample invertible sheaf with 1-dimensional global sections is
  subsingleton, and eigensections under a pullback action yield invariant nonvanishing loci and
  equivariant section ratios.
- `pullbackNpowIso`, `symTwistingOneNpowIso`, and
  `surjective_toProjectiveSpace_pullbackSections_npow`: compatibility of invertible-sheaf
  tensor powers with pullback and twisting sheaves, and surjectivity of pullback on global
  sections of $\mathcal{O}_{\mathbb{P}^k}(d)$ for sufficiently large $d$.
-/

@[expose] public section

open CategoryTheory Opposite Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace AlgebraicGeometry

noncomputable section

section BasisEmbedding

lemma exists_eigenbasis_of_pow_eq_one {K V : Type u} [Field K] [CharZero K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) {e : ℕ} (he : 1 ≤ e) (hTe : T ^ e = 1) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (μ : Fin (Module.finrank K V) → K),
      (∀ i, (μ i) ^ e = 1) ∧ (∀ i, T (b i) = μ i • b i) := by
  classical
  have hsep : Polynomial.Separable ((Polynomial.X : K[X]) ^ e - 1) :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have haev : Polynomial.aeval T ((Polynomial.X : K[X]) ^ e - 1) = 0 := by
    simp [hTe]
  have hss : Module.End.IsSemisimple T :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree haev
  have heig_mem : ∀ (μ : K) (v : V), v ∈ Module.End.eigenspace T μ → v ≠ 0 →
      μ ∈ Polynomial.nthRootsFinset e (1 : K) := by
    intro μ v hv hv0
    have heig : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have hpow : ∀ k : ℕ, (T ^ k) v = μ ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change T ((T ^ k) v) = μ ^ (k + 1) • v
        rw [ih, map_smul, heig, smul_smul, ← pow_succ]
    have hpow_e := hpow e
    rw [hTe, one_apply_eq_self] at hpow_e
    have hsub : (μ ^ e - 1) • v = 0 := by rw [sub_smul, one_smul, ← hpow_e, sub_self]
    rcases smul_eq_zero.mp hsub with hμ | h0
    · exact (Polynomial.mem_nthRootsFinset he (1 : K)).mpr (sub_eq_zero.mp hμ)
    · exact (hv0 h0).elim
  have htop : (⨆ μ : ↥(Polynomial.nthRootsFinset e (1 : K)),
      Module.End.eigenspace T μ.1) = ⊤ := by
    refine top_unique ?_
    rw [← hss.iSup_eigenspace_eq_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ Polynomial.nthRootsFinset e (1 : K)
    · exact le_iSup (fun ν : ↥(Polynomial.nthRootsFinset e (1 : K)) ↦
        Module.End.eigenspace T ν.1) ⟨μ, hμ⟩
    · intro v hv
      by_cases hv0 : v = 0
      · subst hv0; exact Submodule.zero_mem _
      · exact (hμ (heig_mem μ v hv hv0)).elim
  have hind : iSupIndep fun μ : ↥(Polynomial.nthRootsFinset e (1 : K)) ↦
      Module.End.eigenspace T μ.1 :=
    (Module.End.eigenspaces_iSupIndep T).comp Subtype.coe_injective
  have hint :
      DirectSum.IsInternal (fun μ : ↥(Polynomial.nthRootsFinset e (1 : K)) ↦
        Module.End.eigenspace T μ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let bμ (μ : ↥(Polynomial.nthRootsFinset e (1 : K))) :=
    Module.Basis.ofVectorSpace K (Module.End.eigenspace T μ.1)
  let B := hint.collectedBasis bμ
  have _ : Fintype (Σ μ : ↥(Polynomial.nthRootsFinset e (1 : K)),
      Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace T μ.1)) :=
    Fintype.ofFinite _
  let equivFin : Fin (Module.finrank K V) ≃
      (Σ μ : ↥(Polynomial.nthRootsFinset e (1 : K)),
        Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace T μ.1)) :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm).symm
  let b := B.reindex equivFin.symm
  refine ⟨b, fun i ↦ (equivFin i).1.1,
    fun i ↦ (Polynomial.mem_nthRootsFinset he (1 : K)).mp (equivFin i).1.2, fun i ↦ ?_⟩
  have hmem : b i ∈ Module.End.eigenspace T (equivFin i).1.1 := by
    rw [show b i = B (equivFin i) from by simp [b]]
    rw [DirectSum.IsInternal.collectedBasis_coe]
    exact (bμ (equivFin i).1 (equivFin i).2).2
  exact Module.End.mem_eigenspace_iff.mp hmem

private lemma nonvanishingLocus_add_le' {W : Scheme.{u}} (L : InvertibleSheaf W)
    (s t : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus (s + t) ≤ L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus t := by
  intro x hx
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  let j : V ⟶ ⊤ := V.leTop
  have hcoord (u : Γ(L.obj, ⊤)) : x ∈ L.obj.nonvanishingLocus u ↔
      x ∈ W.basicOpen (Scheme.Modules.trivializationCoordinate L.obj tr (𝟙 V)
        (L.obj.presheaf.map j.op u)) := by
    have hm := Scheme.Modules.nonvanishingLocus_map j u
    rw [Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (𝟙 V)] at hm
    exact ⟨fun hu ↦ hm.symm ▸ ⟨hxV, hu⟩, fun hu ↦ (hm ▸ hu).2⟩
  rw [TopologicalSpace.Opens.mem_sup, hcoord s, hcoord t]
  have hst := (hcoord (s + t)).mp hx
  rw [map_add, map_add] at hst
  exact W.basicOpen_add_le _ _ hst

private lemma nonvanishingLocus_base_smul_le' {K : Type u} [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] (L : InvertibleSheaf W) (c : K) (s : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus (c • s) ≤ L.obj.nonvanishingLocus s := by
  rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    Scheme.Modules.nonvanishingLocus_smul]
  exact inf_le_right

lemma isGeneratingSectionFamily_of_basis (K : Type u) [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] (L : InvertibleSheaf W) {n k : ℕ}
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s)
    (b : Module.Basis (Fin (k + 1)) K Γ(L.obj, ⊤)) :
    L.IsGeneratingSectionFamily b := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff] at hs ⊢
  refine top_unique (le_trans (le_of_eq hs.symm) (iSup_le fun i ↦ ?_))
  have hrep : s i = ∑ j : Fin (k + 1), (b.repr (s i) j) • b j := (b.sum_repr (s i)).symm
  rw [hrep]
  have hsum : ∀ A : Finset (Fin (k + 1)),
      L.obj.nonvanishingLocus (∑ j ∈ A, (b.repr (s i) j) • b j) ≤
        ⨆ j : Fin (k + 1), L.obj.nonvanishingLocus (b j) := fun A ↦ by
    induction A using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Scheme.Modules.nonvanishingLocus_zero]; exact bot_le
    | insert a A ha ih =>
      rw [Finset.sum_insert ha]
      exact (nonvanishingLocus_add_le' L _ _).trans
        (sup_le ((nonvanishingLocus_base_smul_le' L _ _).trans
          (le_iSup (fun j : Fin (k + 1) ↦ L.obj.nonvanishingLocus (b j)) a)) ih)
  exact hsum Finset.univ

lemma isClosedImmersion_toProjectiveSpace_of_basis (K : Type u) [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [IsProper (W ↘ Spec (.of K))] (L : InvertibleSheaf W)
    (hL : L.IsVeryAmple K) {k : ℕ} (b : Module.Basis (Fin (k + 1)) K Γ(L.obj, ⊤)) :
    let hb := isGeneratingSectionFamily_of_basis K L
      ((InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp
        hL).choose_spec.choose
      ((InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp
        hL).choose_spec.choose_spec.choose
      b
    IsClosedImmersion (L.toProjectiveSpace K b hb) := by
  classical
  have hvA :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp
      hL
  set n := hvA.choose
  set s := hvA.choose_spec.choose
  set hs := hvA.choose_spec.choose_spec.choose
  have hcl_s : IsClosedImmersion (L.toProjectiveSpace K s hs) :=
    hvA.choose_spec.choose_spec.choose_spec
  set hb := isGeneratingSectionFamily_of_basis K L s hs b
  let v := (Pi.basisFun K (Fin (k + 1))).constr K b
  have hv : L.IsGeneratingLinearMap K v := (L.isGeneratingLinearMap_constr_iff K b).mpr hb
  let fSym := L.toProjSym K v hv
  let m : Fin (n + 1) → (Fin (k + 1) → K) := fun i ↦ ⇑(b.repr (s i))
  have hvm (i : Fin (n + 1)) : v (m i) = s i := by
    have hrepr : (∑ j : Fin (k + 1), m i j • b j) = s i := b.sum_repr (s i)
    rw [← hrepr, Module.Basis.constr_apply_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (k + 1) → K)
  let V : Fin (n + 1) → (Proj 𝒜).Opens :=
    fun i ↦ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι K _ (m i))
  have hpre (i : Fin (n + 1)) : fSym ⁻¹ᵁ V i = L.obj.nonvanishingLocus (s i) := by
    rw [L.toProjSym_preimage_basicOpen_ι v hv (m i), hvm i]
  have hcov : (⨆ i : Fin (n + 1), fSym ⁻¹ᵁ V i) = ⊤ := by
    simp_rw [hpre]
    exact InvertibleSheaf.isGeneratingSectionFamily_iff.mp hs
  have hclV (i : Fin (n + 1)) : IsClosedImmersion (fSym ∣_ V i) := by
    let U := L.obj.nonvanishingLocus (s i)
    refine isClosedImmersion_morphismRestrict_of_resLE fSym (V i) U (hpre i) ?_
    have hpre_s : L.toProjectiveSpace K s hs ⁻¹ᵁ projectiveSpaceBasicOpen K n i = U :=
      L.toProjectiveSpace_preimage_basicOpen s hs i
    have hres_s : IsClosedImmersion ((L.toProjectiveSpace K s hs).resLE
        (projectiveSpaceBasicOpen K n i) U hpre_s.ge) := by
      have heq_ι : ∀ {W₁ W₂ : W.Opens} (e : W₁ = W₂),
          (eqToIso (congrArg Scheme.Opens.toScheme e)).hom ≫ W₂.ι = W₁.ι := by
        rintro W₁ W₂ rfl; simp
      have heq : (L.toProjectiveSpace K s hs).resLE (projectiveSpaceBasicOpen K n i) U hpre_s.ge =
          (eqToIso (congrArg Scheme.Opens.toScheme hpre_s.symm)).hom ≫
            ((L.toProjectiveSpace K s hs) ∣_ projectiveSpaceBasicOpen K n i) := by
        rw [← cancel_mono (projectiveSpaceBasicOpen K n i).ι, Category.assoc,
          morphismRestrict_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, heq_ι hpre_s.symm]
      rw [heq]
      infer_instance
    have haffU : IsAffineOpen U := by
      let _ : IsAffine (projectiveSpaceBasicOpen K n i).toScheme :=
        isAffineOpen_projectiveSpaceBasicOpen K n i
      have haff_pre : IsAffineOpen
          (L.toProjectiveSpace K s hs ⁻¹ᵁ projectiveSpaceBasicOpen K n i) :=
        isAffine_of_isAffineHom ((L.toProjectiveSpace K s hs) ∣_ projectiveSpaceBasicOpen K n i)
      exact hpre_s ▸ haff_pre
    have hsurj_s : Function.Surjective (L.projectiveSpaceChartHom K s i) := by
      have hcl1 : IsClosedImmersion (U.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i))) := by
        rw [← L.resLE_toProjectiveSpace_comp_chartIsoSpec s hs i]
        infer_instance
      have _ : IsIso U.toSpecΓ := by rw [← haffU.isoSpec_hom]; infer_instance
      have hcl2 : IsClosedImmersion
          (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i))) := by
        have hcomp : Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i)) =
            inv U.toSpecΓ ≫ (U.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i))) := by
          simp
        rw [hcomp]
        infer_instance
      have htop := (IsClosedImmersion.isAffine_surjective_of_isAffine
        (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i)))).2
      intro y
      let eR := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).commRingCatIsoToRingEquiv
      let eS := (Scheme.ΓSpecIso (.of Γ(W, U))).commRingCatIsoToRingEquiv
      obtain ⟨x, hx⟩ := htop (eS.symm y)
      refine ⟨eR x, ?_⟩
      have hnat : eS ((Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i))).appTop x) =
          L.projectiveSpaceChartHom K s i (eR x) :=
        congr($(Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (L.projectiveSpaceChartHom K s i))) x)
      rw [← hnat, hx, RingEquiv.apply_symm_apply]
    have hsurj_v : Function.Surjective (L.chartAwayHom K v (m i)) := by
      let Uv := L.obj.nonvanishingLocus (v (m i))
      have hU_eq : Uv = U := congrArg L.obj.nonvanishingLocus (hvm i)
      let eΓ : Γ(W, U) ≃+* Γ(W, Uv) :=
        (W.presheaf.mapIso (eqToIso hU_eq).op).commRingCatIsoToRingEquiv
      have hsub : ∀ p : MvPolynomial (Fin n) K,
          eΓ (L.projectiveSpaceChartHom K s i p) ∈ Set.range (L.chartAwayHom K v (m i)) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          refine ⟨algebraMap (𝒜 0) _ (algebraMap K (𝒜 0) c), ?_⟩
          rw [L.chartAwayHom_algebraMap, L.projectiveSpaceChartHom_C]
          change _ = W.presheaf.map (eqToIso hU_eq).op.hom
            ((W.baseRingToStructurePresheaf K).app (op U) c)
          simpa using ConcreteCategory.congr_hom
            ((W.baseRingToStructurePresheaf K).naturality (eqToIso hU_eq).op.hom) c
        | add p q hp hq =>
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b', hb'⟩ := hq
          exact ⟨a + b', by rw [map_add, map_add, map_add, ha, hb']⟩
        | mul_X p j hp =>
          obtain ⟨a, ha⟩ := hp
          let xj : HomogeneousLocalization.Away 𝒜 (SymmetricAlgebra.ι K _ (m i)) :=
            HomogeneousLocalization.Away.mk 𝒜
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (m i)) 1
              (SymmetricAlgebra.ι K _ (m (i.succAbove j)))
              (by rw [one_smul]
                  exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _
                    (m (i.succAbove j)))
          refine ⟨a * xj, ?_⟩
          rw [map_mul, map_mul, map_mul, ha]
          congr 1
          rw [L.chartAwayHom_mk_ι, L.projectiveSpaceChartHom_X]
          symm
          rw [show eΓ (L.sectionRatio (s i) (s (i.succAbove j)) le_rfl) =
              W.presheaf.map (homOfLE hU_eq.le).op
                (L.sectionRatio (s i) (s (i.succAbove j)) le_rfl) from rfl,
            InvertibleSheaf.sectionRatio_res]
          refine (L.eq_sectionRatio_of_smul_eq (s i) (s (i.succAbove j))
            (homOfLE hU_eq.le).le ?_).symm
          rw [← hvm i, ← hvm (i.succAbove j)]
          exact L.sectionRatio_smul (v (m i)) (v (m (i.succAbove j))) le_rfl
      intro y
      obtain ⟨p, hp⟩ := hsurj_s (eΓ.symm y)
      obtain ⟨a, ha⟩ := hsub p
      refine ⟨a, ha.trans ?_⟩
      rw [hp, eΓ.apply_symm_apply]
    have hpre_v : fSym ⁻¹ᵁ V i = L.obj.nonvanishingLocus (v (m i)) :=
      L.toProjSym_preimage_basicOpen_ι v hv (m i)
    have hcl_res_v : IsClosedImmersion (fSym.resLE (V i) (L.obj.nonvanishingLocus (v (m i)))
        hpre_v.ge) := by
      have haff_v : IsAffineOpen (L.obj.nonvanishingLocus (v (m i))) := by
        rw [hvm i]; exact haffU
      have _ : IsIso (L.obj.nonvanishingLocus (v (m i))).toSpecΓ := by
        rw [← haff_v.isoSpec_hom]; infer_instance
      have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom (L.chartAwayHom K v (m i)))) :=
        IsClosedImmersion.spec_of_surjective _ hsurj_v
      have heq : fSym.resLE (V i) (L.obj.nonvanishingLocus (v (m i))) hpre_v.ge =
          ((L.obj.nonvanishingLocus (v (m i))).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (L.chartAwayHom K v (m i)))) ≫
            (Proj.basicOpenIsoSpec 𝒜 (SymmetricAlgebra.ι K _ (m i))
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (m i)) Nat.one_pos).inv := by
        rw [← cancel_mono (Proj.basicOpenIsoSpec 𝒜 (SymmetricAlgebra.ι K _ (m i))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ (m i)) Nat.one_pos).hom,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact L.resLE_toProjSym_comp_basicOpenIsoSpec v hv (m i)
      rw [heq]
      infer_instance
    have h_eq : ∀ {W₁ W₂ : W.Opens} (e : W₁ = W₂) (h₁ : W₁ ≤ fSym ⁻¹ᵁ V i),
        IsClosedImmersion (fSym.resLE (V i) W₂ (e ▸ h₁)) →
          IsClosedImmersion (fSym.resLE (V i) W₁ h₁) := by
      rintro W₁ W₂ rfl h₁ h; exact h
    exact h_eq (congrArg L.obj.nonvanishingLocus (hvm i).symm) (hpre i).ge hcl_res_v
  have himm_fSym : IsImmersion fSym := isImmersion_of_iSup_preimage_eq_top fSym V hcov hclV
  have himm_ib : IsImmersion (L.toProjectiveSpace K b hb) := by
    rw [L.toProjectiveSpace_def b hb]
    infer_instance
  exact isClosedImmersion_of_isImmersion_projectiveSpace K (L.toProjectiveSpace K b hb)

end BasisEmbedding

section FanoActions

theorem subsingleton_of_finrank_eq_one (K : Type u) [Field K] [IsAlgClosed K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] [W.IsSmoothVarietyOver K]
    [IsProper (W ↘ Spec (.of K))] (L : InvertibleSheaf W) (hL : L.IsVeryAmple K)
    (b : Module.Basis (Fin 1) K Γ(L.obj, ⊤))
    {G : Type*} [Group G] (σ : G →* Aut W)
    (hσ : ∀ g : G, ((σ g).asIso.hom).IsOver (Spec (.of K)))
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : Spec (.of K) ⟶ W,
      x ≫ (W ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) → x ≫ (σ g).asIso.hom ≠ x) :
    Subsingleton G := by
  classical
  have _ : IsIntegral W :=
    (inferInstance : W.IsSmoothVarietyOver K).toIsVarietyOver.toIsIntegral
  have hvA :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace K).mp
      hL
  set hb := isGeneratingSectionFamily_of_basis K L
    hvA.choose_spec.choose hvA.choose_spec.choose_spec.choose b
  have hcl : IsClosedImmersion (L.toProjectiveSpace K b hb) :=
    isClosedImmersion_toProjectiveSpace_of_basis K L hL b
  have hU_top : L.obj.nonvanishingLocus (b 0) = ⊤ := by
    have hgen := InvertibleSheaf.isGeneratingSectionFamily_iff.mp hb
    simpa [ciSup_unique] using hgen
  have hpre : L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K 0 0 = ⊤ := by
    rw [L.toProjectiveSpace_preimage_basicOpen, hU_top]
  have haff_pre : IsAffineOpen (L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K 0 0) := by
    let _ : IsAffine (projectiveSpaceBasicOpen K 0 0).toScheme :=
      isAffineOpen_projectiveSpaceBasicOpen K 0 0
    exact isAffine_of_isAffineHom ((L.toProjectiveSpace K b hb) ∣_ projectiveSpaceBasicOpen K 0 0)
  have haff_top : IsAffineOpen (⊤ : W.Opens) := hpre ▸ haff_pre
  have _ : IsAffine (⊤ : W.Opens).toScheme := haff_top
  have _ : IsAffine W := isAffine_of_isAffineHom W.topIso.inv
  have hbij : Function.Bijective (W ↘ Spec (.of K)).appTop :=
    W.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have hiso_appTop : IsIso (W ↘ Spec (.of K)).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hiso_comp : IsIso ((W ↘ Spec (.of K)) ≫ (Spec (.of K)).toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  have hiso_over : IsIso (W ↘ Spec (.of K)) :=
    IsIso.of_isIso_comp_right (W ↘ Spec (.of K)) (Spec (.of K)).toSpecΓ
  obtain ⟨x, hx⟩ := exists_ratPoint_of_isSmoothVarietyOver K W
  refine ⟨fun g₁ g₂ ↦ ?_⟩
  by_contra hne
  let g := g₂⁻¹ * g₁
  have hg : g ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h).symm
  have _ := hσ g
  have hid : (σ g).asIso.hom = 𝟙 W := by
    rw [← cancel_mono (W ↘ Spec (.of K)), Category.id_comp, comp_over]
  exact hfree g hg x hx (by rw [hid, Category.comp_id])

lemma nonvanishingLocus_smul_ne_zero {K : Type u} [Field K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] (L : InvertibleSheaf W) {c : K} (hc : c ≠ 0) (s : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus (c • s) = L.obj.nonvanishingLocus s := by
  refine le_antisymm (nonvanishingLocus_base_smul_le' L c s) ?_
  have hs : s = c⁻¹ • (c • s) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  conv_lhs => rw [hs]
  exact nonvanishingLocus_base_smul_le' L c⁻¹ (c • s)

private lemma nonvanishingLocus_pullbackSectionsAct_eq
    {X W : Scheme.{u}} {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (s : Γ((Scheme.Modules.pullback p).obj L_X.obj, ⊤)) :
    ((Scheme.Modules.pullback p).obj L_X.obj).nonvanishingLocus
        (pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g s) =
      (σ g⁻¹).asIso.hom ⁻¹ᵁ (((Scheme.Modules.pullback p).obj L_X.obj).nonvanishingLocus s) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
      ((Scheme.Modules.pullback p).obj L_X.obj) :=
    ((InvertibleSheaf.pullback p).obj L_X).property
  rw [pullbackSectionsAct_apply,
    Scheme.Modules.nonvanishingLocus_hom_app (pullbackActIso hσp L_X.obj g),
    Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

lemma isInvariant_nonvanishingLocus_of_eigen {K : Type u} [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] [Finite G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p) (L_X : InvertibleSheaf X)
    (g : G) {μ : K} (hμ : μ ≠ 0)
    (s : Γ((Scheme.Modules.pullback p).obj L_X.obj, ⊤))
    (hs : pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g s = μ • s) :
    (((InvertibleSheaf.pullback p).obj L_X).obj.nonvanishingLocus s).IsInvariant
      (σ.comp (Subgroup.zpowers g).subtype) := by
  let L := (InvertibleSheaf.pullback p).obj L_X
  let U := ((Scheme.Modules.pullback p).obj L_X.obj).nonvanishingLocus s
  have hpow : ∀ n : ℕ,
      pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) (g ^ n) s =
        (μ ^ n) • s := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, pullbackSectionsAct_one]
    | succ n ih =>
      rw [pow_succ', pullbackSectionsAct_mul, ih, pullbackSectionsAct_smul_base, hs, smul_smul,
        ← pow_succ]
  have hpow_pre (n : ℕ) : (σ (g ^ n)⁻¹).asIso.hom ⁻¹ᵁ U = U := by
    change (σ (g ^ n)⁻¹).asIso.hom ⁻¹ᵁ
        ((Scheme.Modules.pullback p).obj L_X.obj).nonvanishingLocus s =
      ((Scheme.Modules.pullback p).obj L_X.obj).nonvanishingLocus s
    rw [← nonvanishingLocus_pullbackSectionsAct_eq hσp L_X (g ^ n) s, hpow n]
    exact nonvanishingLocus_smul_ne_zero L (pow_ne_zero n hμ) s
  rw [Scheme.Opens.isInvariant_iff]
  rintro ⟨h, hh⟩
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  obtain ⟨m, hm⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hh
  obtain ⟨k, hk⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (Subgroup.inv_mem _ hh)
  dsimp only at hk
  have hinv_eq : h = (g ^ k)⁻¹ := by rw [← inv_inv h, ← hk]
  change (σ h).asIso.hom ⁻¹ᵁ U = U
  rw [hinv_eq]
  exact hpow_pre k

lemma pullbackSectionsAct_sectionRatio {K : Type u} [Field K]
    {X W : Scheme.{u}} [W.Over (Spec (.of K))]
    {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p) (L_X : InvertibleSheaf X)
    (g : G) {U : W.Opens}
    (hU_inv : U.IsInvariant (σ.comp (Subgroup.zpowers g).subtype))
    (s : Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤))
    (hU : U ≤ ((InvertibleSheaf.pullback p).obj L_X).obj.nonvanishingLocus s)
    (μ₀ : K) (hμ₀ : μ₀ ≠ 0)
    (hs : pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g s = μ₀ • s)
    (t : Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤)) :
    let _ := Scheme.sectionsMulSemiringAction (σ.comp (Subgroup.zpowers g).subtype) hU_inv
    ((⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) •
        ((InvertibleSheaf.pullback p).obj L_X).sectionRatio s t hU) =
      (W.baseRingToStructurePresheaf K).app (op U) (μ₀⁻¹ : K) *
        ((InvertibleSheaf.pullback p).obj L_X).sectionRatio s
          (pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g t) hU := by
  let H := Subgroup.zpowers g
  let σH := σ.comp H.subtype
  let hσH : ∀ h : H, (σH h).asIso.hom ≫ p = p := fun h ↦ hσp h.1
  let _ := Scheme.sectionsMulSemiringAction σH hU_inv
  let L := (InvertibleSheaf.pullback p).obj L_X
  let M := (Scheme.Modules.pullback p).obj L_X.obj
  let gH : H := ⟨g, Subgroup.mem_zpowers g⟩
  let r := L.sectionRatio s t hU
  let r' := L.sectionRatio s
    (pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g t) hU
  let actU := pullbackSectionsAct hσH L_X.obj hU_inv gH
  have hact_top : ∀ u : Γ(M, ⊤),
      actU (M.presheaf.map U.leTop.op u) =
        M.presheaf.map U.leTop.op
          (pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g u) := fun u ↦ by
    change pullbackSectionsAct hσH L_X.obj hU_inv gH (M.presheaf.map U.leTop.op u) =
      M.presheaf.map U.leTop.op (pullbackSectionsAct hσH L_X.obj
        (Scheme.Opens.IsInvariant.top σH) gH u)
    exact (pullbackSectionsAct_restrict hσH L_X.obj
      (Scheme.Opens.IsInvariant.top σH) hU_inv le_top gH u).symm
  have hact_s : actU (M.presheaf.map U.leTop.op s) =
      ((W.baseRingToStructurePresheaf K).app (op U) μ₀) • (M.presheaf.map U.leTop.op s) := by
    rw [hact_top s, hs]
    change L.obj.presheaf.map U.leTop.op (μ₀ • s) = _
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul K L.obj U.leTop μ₀ s]
    rfl
  have hsmul_r := congrArg actU (L.sectionRatio_smul s t hU)
  change actU (r • M.presheaf.map U.leTop.op s) =
    actU (M.presheaf.map U.leTop.op t) at hsmul_r
  rw [pullbackSectionsAct_smul_section, hact_s, hact_top t, smul_smul] at hsmul_r
  have hsmul_r' := congrArg (((W.baseRingToStructurePresheaf K).app (op U) (μ₀⁻¹ : K)) • ·) hsmul_r
  rw [smul_smul, mul_left_comm, ← map_mul, inv_mul_cancel₀ hμ₀, map_one, mul_one] at hsmul_r'
  let t' : Γ(L.obj, ⊤) :=
    pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g t
  have hmap_smul :
      ((W.baseRingToStructurePresheaf K).app (op U) (μ₀⁻¹ : K)) •
        L.obj.presheaf.map U.leTop.op t' =
      L.obj.presheaf.map U.leTop.op ((μ₀⁻¹ : K) • t') := by
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul K L.obj U.leTop]
  have h1 : gH • r = L.sectionRatio s ((μ₀⁻¹ : K) • t') hU :=
    L.eq_sectionRatio_of_smul_eq s _ hU (hsmul_r'.trans hmap_smul)
  have h2 : ((W.baseRingToStructurePresheaf K).app (op U) (μ₀⁻¹ : K)) * r' =
      L.sectionRatio s ((μ₀⁻¹ : K) • t') hU := by
    refine L.eq_sectionRatio_of_smul_eq s _ hU ?_
    dsimp only [r']
    have h_sm := L.sectionRatio_smul s t' hU
    rw [mul_smul, h_sm, hmap_smul]
  exact h1.trans h2.symm

end FanoActions

section PullbackNpowAndSurj

/-- Promote an isomorphism of underlying module sheaves to an isomorphism in `InvertibleSheaf X`. -/
def invIsoMk {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (e : L₁.obj ≅ L₂.obj) :
    L₁ ≅ L₂ :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible X) e

@[simp]
lemma invIsoMk_hom {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (e : L₁.obj ≅ L₂.obj) :
    (invIsoMk e).hom.hom = e.hom := by
  unfold invIsoMk
  rfl

@[simp]
lemma invIsoMk_inv {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (e : L₁.obj ≅ L₂.obj) :
    (invIsoMk e).inv.hom = e.inv := by
  unfold invIsoMk
  rfl

/-- Pullback of the trivial invertible sheaf is canonically isomorphic to the trivial sheaf. -/
def pullbackTrivialIso {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (InvertibleSheaf.pullback f).obj (InvertibleSheaf.trivial X) ≅ InvertibleSheaf.trivial Y :=
  invIsoMk ((Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
    Scheme.Modules.pullbackObjUnitIso f ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm)

/-- Pullback of a tensor product of invertible sheaves commutes with tensor product. -/
def pullbackTensorIso {X Y : Scheme.{u}} (f : Y ⟶ X) (L₁ L₂ : InvertibleSheaf X) :
    (InvertibleSheaf.pullback f).obj (L₁.tensorProduct L₂) ≅
      ((InvertibleSheaf.pullback f).obj L₁).tensorProduct ((InvertibleSheaf.pullback f).obj L₂) :=
  invIsoMk ((Scheme.Modules.pullback f).mapIso (InvertibleSheaf.tensorProductObjIso L₁ L₂) ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L₁.obj L₂.obj) ≪≫
    (InvertibleSheaf.tensorProductObjIso
      ((InvertibleSheaf.pullback f).obj L₁) ((InvertibleSheaf.pullback f).obj L₂)).symm)

lemma hom_app_inv_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(N, U)) : e.hom.app U (e.inv.app U s) = s := by
  have h := congrArg (fun α : N ⟶ N ↦ α.app U s) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

lemma inv_app_hom_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(M, U)) : e.inv.app U (e.hom.app U s) = s := by
  have h := congrArg (fun α : M ⟶ M ↦ α.app U s) e.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

private lemma app_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (h : V ⟶ U) (s : Γ(M, U)) :
    φ.app V (M.presheaf.map h.op s) = N.presheaf.map h.op (φ.app U s) :=
  φ.mapPresheaf.naturality_apply h.op s

private lemma pullbackTrivialIso_hom_app_pullbackSectionsLE {X Y : Scheme.{u}} (f : Y ⟶ X) :
    (pullbackTrivialIso f).hom.hom.app ⊤
      (f.pullbackSectionsLE (InvertibleSheaf.trivial X).obj ⊤ ⊤ f.preimage_top.ge
        (InvertibleSheaf.npowSection (InvertibleSheaf.trivial X) 0 ⊤
          ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))))) =
      InvertibleSheaf.npowSection (InvertibleSheaf.trivial Y) 0 ⊤
        ((InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤ (1 : Γ(Y, ⊤))) := by
  have h0 : InvertibleSheaf.npowSection (InvertibleSheaf.trivial X) 0 ⊤
      ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))) =
      (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)) := by
    rw [InvertibleSheaf.npowSection_zero]
  have h0Y : InvertibleSheaf.npowSection (InvertibleSheaf.trivial Y) 0 ⊤
      ((InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤ (1 : Γ(Y, ⊤))) =
      (InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤ (1 : Γ(Y, ⊤)) := by
    rw [InvertibleSheaf.npowSection_zero]
  rw [h0, h0Y, Scheme.Hom.pullbackSectionsLE_apply]
  change (InvertibleSheaf.trivialObjIsoUnit Y).inv.app ⊤
    ((Scheme.Modules.pullbackObjUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullback f).map (InvertibleSheaf.trivialObjIsoUnit X).hom).app ⊤
        (((Scheme.Modules.pullback f).obj (InvertibleSheaf.trivial X).obj).presheaf.map
          (homOfLE f.preimage_top.ge).op
          (f.pullbackSections (InvertibleSheaf.trivial X).obj ⊤
            ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))))))) = _
  have hnat : ((Scheme.Modules.pullback f).map
      (InvertibleSheaf.trivialObjIsoUnit X).hom).app ⊤
      (((Scheme.Modules.pullback f).obj (InvertibleSheaf.trivial X).obj).presheaf.map
        (homOfLE f.preimage_top.ge).op
        (f.pullbackSections (InvertibleSheaf.trivial X).obj ⊤
          ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))))) =
      ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)).presheaf.map
        (homOfLE f.preimage_top.ge).op
        (((Scheme.Modules.pullback f).map
          (InvertibleSheaf.trivialObjIsoUnit X).hom).app (f ⁻¹ᵁ ⊤)
          (f.pullbackSections (InvertibleSheaf.trivial X).obj ⊤
            ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))))) :=
    app_presheaf_map _ (homOfLE f.preimage_top.ge) _
  rw [hnat, Scheme.Hom.pullbackSections_naturality]
  erw [hom_app_inv_app (InvertibleSheaf.trivialObjIsoUnit X) ⊤ _]
  have hε : (1 : Γ(X, ⊤)) =
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor ⊤) (1 : Γ(X, ⊤)) :=
    (congrArg (fun φ ↦ φ (1 : Γ(X, ⊤))) (Scheme.Modules.sectionsFunctor_ε ⊤)).symm
  erw [hε]
  have hnat2 := app_presheaf_map (Scheme.Modules.pullbackObjUnitIso f).hom
    (homOfLE f.preimage_top.ge)
    (f.pullbackSections (𝟙_ X.Modules) ⊤
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor ⊤) (1 : Γ(X, ⊤))))
  erw [hnat2]
  rw [Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε]
  have hf1 : (f.app ⊤).hom (1 : Γ(X, ⊤)) = (1 : Γ(Y, f ⁻¹ᵁ ⊤)) := map_one _
  erw [hf1]
  have hεY : Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ ⊤))
      (1 : Γ(Y, f ⁻¹ᵁ ⊤)) = (1 : Γ(Y, f ⁻¹ᵁ ⊤)) :=
    congrArg (fun φ ↦ φ (1 : Γ(Y, f ⁻¹ᵁ ⊤))) (Scheme.Modules.sectionsFunctor_ε (f ⁻¹ᵁ ⊤))
  erw [hεY]
  have hmap1 : (Y.presheaf.map (homOfLE f.preimage_top.ge).op).hom (1 : Γ(Y, f ⁻¹ᵁ ⊤)) =
      (1 : Γ(Y, ⊤)) := map_one _
  erw [hmap1]

private lemma pullbackTensorIso_hom_app_tmulSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L₁ L₂ : InvertibleSheaf X) (s₁ : Γ(L₁.obj, ⊤)) (s₂ : Γ(L₂.obj, ⊤)) :
    (pullbackTensorIso f L₁ L₂).hom.hom.app ⊤
      (f.pullbackSectionsLE (L₁.tensorProduct L₂).obj ⊤ ⊤ f.preimage_top.ge
        (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂)) =
      InvertibleSheaf.tmulSection ((InvertibleSheaf.pullback f).obj L₁)
        ((InvertibleSheaf.pullback f).obj L₂) ⊤
        (f.pullbackSectionsLE L₁.obj ⊤ ⊤ f.preimage_top.ge s₁)
        (f.pullbackSectionsLE L₂.obj ⊤ ⊤ f.preimage_top.ge s₂) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_apply]
  have hnat1 : (pullbackTensorIso f L₁ L₂).hom.hom.app ⊤
      (((Scheme.Modules.pullback f).obj (L₁.tensorProduct L₂).obj).presheaf.map
        (homOfLE f.preimage_top.ge).op
        (f.pullbackSections (L₁.tensorProduct L₂).obj ⊤
          (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂))) =
      (((InvertibleSheaf.pullback f).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback f).obj L₂)).obj.presheaf.map
        (homOfLE f.preimage_top.ge).op
        ((pullbackTensorIso f L₁ L₂).hom.hom.app (f ⁻¹ᵁ ⊤)
          (f.pullbackSections (L₁.tensorProduct L₂).obj ⊤
            (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂))) :=
    app_presheaf_map (pullbackTensorIso f L₁ L₂).hom.hom (homOfLE f.preimage_top.ge) _
  rw [hnat1]
  have hpb : (pullbackTensorIso f L₁ L₂).hom.hom.app (f ⁻¹ᵁ ⊤)
      (f.pullbackSections (L₁.tensorProduct L₂).obj ⊤
        (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂)) =
      InvertibleSheaf.tmulSection ((InvertibleSheaf.pullback f).obj L₁)
        ((InvertibleSheaf.pullback f).obj L₂) (f ⁻¹ᵁ ⊤)
        (f.pullbackSections L₁.obj ⊤ s₁) (f.pullbackSections L₂.obj ⊤ s₂) := by
    change (InvertibleSheaf.tensorProductObjIso ((InvertibleSheaf.pullback f).obj L₁)
        ((InvertibleSheaf.pullback f).obj L₂)).inv.app (f ⁻¹ᵁ ⊤)
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L₁.obj L₂.obj).app (f ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullback f).map
          (InvertibleSheaf.tensorProductObjIso L₁ L₂).hom).app (f ⁻¹ᵁ ⊤)
          (f.pullbackSections (L₁.tensorProduct L₂).obj ⊤
            (InvertibleSheaf.tmulSection L₁ L₂ ⊤ s₁ s₂)))) = _
    rw [Scheme.Hom.pullbackSections_naturality,
      InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection,
      Scheme.Hom.δ_app_pullbackSections_μ]
    exact (InvertibleSheaf.tmulSection_def _ _ _ _ _).symm
  rw [hpb]
  erw [InvertibleSheaf.map_tmulSection]
  rfl

/-- Functorial congruence isomorphism for tensor products of invertible sheaves. -/
def tensorCongr {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : InvertibleSheaf X}
    (e₁ : L₁ ≅ L₁') (e₂ : L₂ ≅ L₂') :
    L₁.tensorProduct L₂ ≅ L₁'.tensorProduct L₂' :=
  let ι := SheafOfModules.isInvertible X |>.ι
  invIsoMk (InvertibleSheaf.tensorProductObjIso L₁ L₂ ≪≫
    (ι.mapIso e₁ ⊗ᵢ ι.mapIso e₂) ≪≫
    (InvertibleSheaf.tensorProductObjIso L₁' L₂').symm)

private lemma tensorCongr_hom_app_tmulSection {X : Scheme.{u}}
    {L₁ L₁' L₂ L₂' : InvertibleSheaf X} (e₁ : L₁ ≅ L₁') (e₂ : L₂ ≅ L₂')
    (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    (tensorCongr e₁ e₂).hom.hom.app U (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂) =
      InvertibleSheaf.tmulSection L₁' L₂' U
        (e₁.hom.hom.app U s₁) (e₂.hom.hom.app U s₂) := by
  change (InvertibleSheaf.tensorProductObjIso L₁' L₂').inv.app U
    (((e₁.hom.hom ⊗ₘ e₂.hom.hom).app U)
      ((InvertibleSheaf.tensorProductObjIso L₁ L₂).hom.app U
        (InvertibleSheaf.tmulSection L₁ L₂ U s₁ s₂))) = _
  rw [InvertibleSheaf.tensorProductObjIso_hom_app_tmulSection]
  have hnat : ((Scheme.Modules.sectionsFunctor U).map (e₁.hom.hom ⊗ₘ e₂.hom.hom))
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
        L₁.obj L₂.obj (s₁ ⊗ₜ s₂)) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁'.obj L₂'.obj
        ((e₁.hom.hom.app U s₁) ⊗ₜ (e₂.hom.hom.app U s₂)) := by
    have h := congrArg (fun φ ↦ φ.hom (s₁ ⊗ₜ s₂))
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U)
        e₁.hom.hom e₂.hom.hom).symm
    exact h
  change (InvertibleSheaf.tensorProductObjIso L₁' L₂').inv.app U
    (((Scheme.Modules.sectionsFunctor U).map (e₁.hom.hom ⊗ₘ e₂.hom.hom))
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
        L₁.obj L₂.obj (s₁ ⊗ₜ s₂))) = _
  rw [hnat]
  exact (InvertibleSheaf.tmulSection_def L₁' L₂' U _ _).symm

/-- Functoriality of `npow` on invertible sheaf isomorphisms. -/
def npowCongr {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) :
    ∀ d : ℕ, L₁.npow d ≅ L₂.npow d
  | 0 => eqToIso (InvertibleSheaf.npow_zero L₁) ≪≫
      (eqToIso (InvertibleSheaf.npow_zero L₂)).symm
  | d + 1 => eqToIso (InvertibleSheaf.npow_succ L₁ d) ≪≫
      tensorCongr (npowCongr e d) e ≪≫
      (eqToIso (InvertibleSheaf.npow_succ L₂ d)).symm

private lemma eqToIso_hom_app_of_heq {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (h : L₁ = L₂) (U : X.Opens) (s : Γ(L₁.obj, U)) (t : Γ(L₂.obj, U)) (hst : HEq s t) :
    (eqToIso h).hom.hom.app U s = t := by
  subst h
  rw [eqToIso_refl]
  exact eq_of_heq hst

private lemma eqToIso_inv_app_of_heq {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (h : L₁ = L₂) (U : X.Opens) (s : Γ(L₁.obj, U)) (t : Γ(L₂.obj, U)) (hst : HEq s t) :
    (eqToIso h).inv.hom.app U t = s := by
  subst h
  rw [eqToIso_refl]
  exact eq_of_heq hst.symm

private lemma eqToIso_hom_app_npowSection_zero {X : Scheme.{u}} (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    (eqToIso (InvertibleSheaf.npow_zero L)).hom.hom.app U (InvertibleSheaf.npowSection L 0 U s) =
      (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)) := by
  refine eqToIso_hom_app_of_heq (InvertibleSheaf.npow_zero L) U _ _ ?_
  exact heq_of_eq (InvertibleSheaf.npowSection_zero L U s)

private lemma eqToIso_inv_app_npowSection_zero {X : Scheme.{u}} (L : InvertibleSheaf X)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    (eqToIso (InvertibleSheaf.npow_zero L)).inv.hom.app U
      ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))) =
      InvertibleSheaf.npowSection L 0 U s := by
  refine eqToIso_inv_app_of_heq (InvertibleSheaf.npow_zero L) U _ _ ?_
  exact heq_of_eq (InvertibleSheaf.npowSection_zero L U s)

private lemma eqToIso_hom_app_npowSection_succ {X : Scheme.{u}} (L : InvertibleSheaf X)
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) :
    (eqToIso (InvertibleSheaf.npow_succ L d)).hom.hom.app U
      (InvertibleSheaf.npowSection L (d + 1) U s) =
      InvertibleSheaf.tmulSection (L.npow d) L U
        (InvertibleSheaf.npowSection L d U s) s := by
  refine eqToIso_hom_app_of_heq (InvertibleSheaf.npow_succ L d) U _ _ ?_
  exact heq_of_eq (InvertibleSheaf.npowSection_succ L d U s)

private lemma eqToIso_inv_app_npowSection_succ {X : Scheme.{u}} (L : InvertibleSheaf X)
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) :
    (eqToIso (InvertibleSheaf.npow_succ L d)).inv.hom.app U
      (InvertibleSheaf.tmulSection (L.npow d) L U
        (InvertibleSheaf.npowSection L d U s) s) =
      InvertibleSheaf.npowSection L (d + 1) U s := by
  refine eqToIso_inv_app_of_heq (InvertibleSheaf.npow_succ L d) U _ _ ?_
  exact heq_of_eq (InvertibleSheaf.npowSection_succ L d U s)

lemma npowCongr_hom_app_npowSection {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) (d : ℕ) (U : X.Opens) (s : Γ(L₁.obj, U)) :
    (npowCongr e d).hom.hom.app U (InvertibleSheaf.npowSection L₁ d U s) =
      InvertibleSheaf.npowSection L₂ d U (e.hom.hom.app U s) := by
  induction d with
  | zero =>
    dsimp only [npowCongr]
    change (eqToIso (InvertibleSheaf.npow_zero L₂)).inv.hom.app U
      ((eqToIso (InvertibleSheaf.npow_zero L₁)).hom.hom.app U
        (InvertibleSheaf.npowSection L₁ 0 U s)) = _
    rw [eqToIso_hom_app_npowSection_zero, eqToIso_inv_app_npowSection_zero]
  | succ d ih =>
    dsimp only [npowCongr]
    change (eqToIso (InvertibleSheaf.npow_succ L₂ d)).inv.hom.app U
      ((tensorCongr (npowCongr e d) e).hom.hom.app U
        ((eqToIso (InvertibleSheaf.npow_succ L₁ d)).hom.hom.app U
          (InvertibleSheaf.npowSection L₁ (d + 1) U s))) = _
    rw [eqToIso_hom_app_npowSection_succ, tensorCongr_hom_app_tmulSection, ih,
      eqToIso_inv_app_npowSection_succ]

/-- Commutativity of invertible-sheaf pullback with `npow`. -/
def pullbackNpowIso {X Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X) :
    ∀ d : ℕ, (InvertibleSheaf.pullback f).obj (L.npow d) ≅
      ((InvertibleSheaf.pullback f).obj L).npow d
  | 0 => (InvertibleSheaf.pullback f).mapIso (eqToIso (InvertibleSheaf.npow_zero L)) ≪≫
      pullbackTrivialIso f ≪≫
      (eqToIso (InvertibleSheaf.npow_zero ((InvertibleSheaf.pullback f).obj L))).symm
  | d + 1 => (InvertibleSheaf.pullback f).mapIso (eqToIso (InvertibleSheaf.npow_succ L d)) ≪≫
      pullbackTensorIso f (L.npow d) L ≪≫
      tensorCongr (pullbackNpowIso f L d) (Iso.refl _) ≪≫
      (eqToIso (InvertibleSheaf.npow_succ ((InvertibleSheaf.pullback f).obj L) d)).symm

lemma pullbackNpowIso_hom_app_pullbackSectionsLE {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) (d : ℕ) (s : Γ(L.obj, ⊤)) :
    (pullbackNpowIso f L d).hom.hom.app ⊤
      (f.pullbackSectionsLE (L.npow d).obj ⊤ ⊤ f.preimage_top.ge
        (InvertibleSheaf.npowSection L d ⊤ s)) =
      InvertibleSheaf.npowSection ((InvertibleSheaf.pullback f).obj L) d ⊤
        (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s) := by
  induction d with
  | zero =>
    dsimp only [pullbackNpowIso]
    change (eqToIso (InvertibleSheaf.npow_zero ((InvertibleSheaf.pullback f).obj L))).inv.hom.app ⊤
      ((pullbackTrivialIso f).hom.hom.app ⊤
        (((Scheme.Modules.pullback f).map
          (eqToIso (InvertibleSheaf.npow_zero L)).hom.hom).app ⊤
          (f.pullbackSectionsLE (L.npow 0).obj ⊤ ⊤ f.preimage_top.ge
            (InvertibleSheaf.npowSection L 0 ⊤ s)))) = _
    rw [Scheme.Hom.pullbackSectionsLE_naturality, eqToIso_hom_app_npowSection_zero]
    have htriv : (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)) =
        InvertibleSheaf.npowSection (InvertibleSheaf.trivial X) 0 ⊤
          ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))) := by
      rw [InvertibleSheaf.npowSection_zero]
    rw [htriv, pullbackTrivialIso_hom_app_pullbackSectionsLE, InvertibleSheaf.npowSection_zero]
    exact eqToIso_inv_app_npowSection_zero _ ⊤ _
  | succ d ih =>
    dsimp only [pullbackNpowIso]
    change (eqToIso (InvertibleSheaf.npow_succ
        ((InvertibleSheaf.pullback f).obj L) d)).inv.hom.app ⊤
      ((tensorCongr (pullbackNpowIso f L d) (Iso.refl _)).hom.hom.app ⊤
        ((pullbackTensorIso f (L.npow d) L).hom.hom.app ⊤
          (((Scheme.Modules.pullback f).map
            (eqToIso (InvertibleSheaf.npow_succ L d)).hom.hom).app ⊤
            (f.pullbackSectionsLE (L.npow (d + 1)).obj ⊤ ⊤ f.preimage_top.ge
              (InvertibleSheaf.npowSection L (d + 1) ⊤ s))))) = _
    let s' := f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge s
    have htc := tensorCongr_hom_app_tmulSection (pullbackNpowIso f L d)
      (Iso.refl ((InvertibleSheaf.pullback f).obj L)) ⊤
      (f.pullbackSectionsLE (L.npow d).obj ⊤ ⊤ f.preimage_top.ge
        (InvertibleSheaf.npowSection L d ⊤ s)) s'
    rw [Scheme.Hom.pullbackSectionsLE_naturality, eqToIso_hom_app_npowSection_succ,
      pullbackTensorIso_hom_app_tmulSection]
    erw [htc]
    have hid : (Iso.refl ((InvertibleSheaf.pullback f).obj L)).hom.hom.app ⊤ s' = s' := rfl
    erw [ih, hid]
    exact eqToIso_inv_app_npowSection_succ ((InvertibleSheaf.pullback f).obj L) d ⊤ s'

/-- The twisting invertible sheaf `𝒪(n)` on `Proj (Sym K M)`. -/
def symTwistSheaf (K M : Type u) [CommRing K] [AddCommMonoid M] [Module K M]
    (n : ℤ) :
    InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) n,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (SymmetricAlgebra.ι K M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K M)
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K M id (by simp)) n⟩

private lemma isoOfSheafIso_hom_app {X : Scheme.{u}} {M N : X.Modules}
    (e : @Iso (SheafOfModules X.ringCatSheaf) _ M N) (U : X.Opens) (s : Γ(M, U)) :
    (Scheme.Modules.isoOfSheafIso X e).hom.app U s = Scheme.Modules.Hom.app e.hom U s := by
  have hv := Scheme.Modules.isoOfSheafIso_hom_val X e
  exact congrArg (fun φ ↦ (φ.app (op U) : Γ(M, U) → Γ(N, U)) s) hv

/-- Identification of `(symTwistingOne K M).npow d` with `symTwistSheaf K M d`. -/
def symTwistingOneNpowIso (K M : Type u) [CommRing K] [AddCommMonoid M] [Module K M] :
    ∀ d : ℕ, (symTwistingOne K M).npow d ≅ symTwistSheaf K M (d : ℤ)
  | 0 => eqToIso (InvertibleSheaf.npow_zero (symTwistingOne K M)) ≪≫
      invIsoMk (InvertibleSheaf.trivialObjIsoUnit _ ≪≫
        Scheme.Modules.isoOfSheafIso _
          (Proj.unitIsoTwistingSheafZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)))
  | d + 1 =>
    eqToIso (InvertibleSheaf.npow_succ (symTwistingOne K M) d) ≪≫
    tensorCongr (symTwistingOneNpowIso K M d) (Iso.refl _) ≪≫
    invIsoMk (eqToIso (InvertibleSheaf.tensorProduct_obj
        (symTwistSheaf K M (d : ℤ)) (symTwistingOne K M)) ≪≫
      Scheme.Modules.isoOfSheafIso _ (Proj.twistingSheaf.tensorProductIso
        (SymmetricAlgebra.ι K M)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K M)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K M id (by simp))
        (d : ℤ) 1) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf _) (by push_cast; rfl)))

lemma pullbackId_hom_app_pullbackSectionsLE {W : Scheme.{u}} (N : W.Modules)
    (x : Γ(N, ⊤)) (hle : (⊤ : W.Opens) ≤ 𝟙 W ⁻¹ᵁ ⊤) :
    ((Scheme.Modules.pullbackId W).hom.app N).app ⊤
      (Scheme.Hom.pullbackSectionsLE (𝟙 W) N ⊤ ⊤ hle x) = x := by
  have hunit := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W))
    (Scheme.Modules.pullbackId W).hom N
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hunit
  have hsec' : ((Scheme.Modules.pullbackId W).hom.app N).app (𝟙 W ⁻¹ᵁ (⊤ : W.Opens))
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app N).app ⊤ x) =
      ((Scheme.Modules.pushforwardId W).inv.app N).app ⊤ x := by
    have h1 := congrArg (fun α : N ⟶ (Scheme.Modules.pushforward (𝟙 W)).obj N ↦
      α.app ⊤ x) hunit.symm
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app] at h1
    exact h1
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackId W).hom.app N).val (homOfLE hle).op
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app N).app ⊤ x)
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  erw [hnat, hsec']
  have hid : (homOfLE hle : (⊤ : W.Opens) ⟶ 𝟙 W ⁻¹ᵁ ⊤) = 𝟙 (⊤ : W.Opens) := Subsingleton.elim _ _
  erw [hid, op_id, ((𝟭 W.Modules).obj N).val.map_id]
  rfl

lemma surjective_toProjectiveSpace_pullbackSections_npow (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))]
    (L : InvertibleSheaf W) {k : ℕ}
    (b : Fin (k + 1) → Γ(L.obj, ⊤)) (hb : L.IsGeneratingSectionFamily b)
    (hi : IsClosedImmersion (L.toProjectiveSpace K b hb)) :
    ∃ D : ℕ, ∀ d ≥ D, Function.Surjective
      ((L.toProjectiveSpace K b hb).pullbackSectionsLE
        ((projectiveSpaceTwistingOne K k).npow d).obj ⊤ ⊤
        (L.toProjectiveSpace K b hb).preimage_top.ge) := by
  let P := projectiveSpace K k
  let O1 := projectiveSpaceTwistingOne K k
  let i := L.toProjectiveSpace K b hb
  let I := i.ker
  let u : 𝟙_ P.Modules ⟶ (Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
  let S : ShortComplex P.Modules := ShortComplex.mk I.sheafι u I.sheafι_toPushforwardSubscheme
  have hS : S.ShortExact := I.shortExact_toPushforwardSubscheme
  have _ : IsNoetherian (Spec (.of K)) := inferInstance
  have _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of K))
  have _ : IsNoetherian P := isNoetherian_of_finiteType (P ↘ Spec (.of K))
  have _ : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ (P ↘ Spec (.of K)))
  have _ : ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι (𝟙_ I.subscheme.Modules)
  have _ : I.sheaf.IsCoherent := by
    have _ : (kernel u).IsCoherent := inferInstance
    let eI : kernel u ≅ I.sheaf :=
      IsLimit.conePointUniqueUpToIso (kernelIsKernel u) I.isLimitKernelForkSheafι
    exact Scheme.Modules.IsCoherent.of_iso eI
  have _ : IsProper (P ↘ Spec (.of K)) := inferInstance
  have hO1_amp : O1.IsAmple :=
    InvertibleSheaf.isAmple_iff.mpr (isAmple_projectiveSpaceTwistingOne K k)
  obtain ⟨m₀, hm₀⟩ := serre_surjective_sections_of_shortExact (R := K) O1 hO1_amp hS
  let D : ℕ := m₀.toNat
  refine ⟨D, fun d hd ↦ ?_⟩
  have hmd : m₀ ≤ (d : ℤ) := by omega
  have hsurj := hm₀ (d : ℤ) hmd
  let e_sub : I.subscheme ⟶ W := IsClosedImmersion.lift i I.subschemeι I.ker_subschemeι.ge
  have _ : IsIso e_sub := IsClosedImmersion.isIso_lift i I.subschemeι I.ker_subschemeι.symm
  have he_sub : e_sub ≫ i = I.subschemeι := IsClosedImmersion.lift_fac i I.subschemeι _
  have hmk : LineBundleClass.mk (O1.zpow (d : ℤ)) = LineBundleClass.mk (O1.npow d) := by
    rw [InvertibleSheaf.mk_zpow, zpow_natCast, InvertibleSheaf.mk_npow]
  obtain ⟨e_dn⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let L_dn := O1.npow d
  let L_dz := O1.zpow (d : ℤ)
  intro s_pb
  let e_pull : (Scheme.Modules.pullback e_sub).obj ((Scheme.Modules.pullback i).obj L_dz.obj) ≅
      (Scheme.Modules.pullback I.subschemeι).obj L_dz.obj :=
    (Scheme.Modules.pullbackComp e_sub i).app L_dz.obj ≪≫
      (Scheme.Modules.pullbackCongr he_sub).app L_dz.obj
  let e_dn_W : (Scheme.Modules.pullback i).obj L_dz.obj ≅
      (Scheme.Modules.pullback i).obj L_dn.obj :=
    (Scheme.Modules.pullback i).mapIso e_dn
  let s_z_W : Γ((Scheme.Modules.pullback i).obj L_dz.obj, ⊤) :=
    e_dn_W.inv.app ⊤ s_pb
  let s_sub : Γ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj, ⊤) :=
    e_pull.hom.app ⊤ (e_sub.pullbackSectionsLE ((Scheme.Modules.pullback i).obj L_dz.obj)
      ⊤ ⊤ e_sub.preimage_top.ge s_z_W)
  let s_push : Γ((Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj), ⊤) :=
    ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj).presheaf.map
      (eqToHom I.subschemeι.preimage_top).op s_sub
  have _ := isIso_projectionFormulaMap I.subschemeι (𝟙_ I.subscheme.Modules) L_dz
  let e_proj : ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)) ⊗
        L_dz.obj ≅
      (Scheme.Modules.pushforward I.subschemeι).obj
        (𝟙_ I.subscheme.Modules ⊗ (Scheme.Modules.pullback I.subschemeι).obj L_dz.obj) :=
    asIso (projectionFormulaMap I.subschemeι (𝟙_ I.subscheme.Modules) L_dz.obj)
  let e_unit : (Scheme.Modules.pushforward I.subschemeι).obj
        (𝟙_ I.subscheme.Modules ⊗ (Scheme.Modules.pullback I.subschemeι).obj L_dz.obj) ≅
      (Scheme.Modules.pushforward I.subschemeι).obj
        ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj) :=
    (Scheme.Modules.pushforward I.subschemeι).mapIso
      (λ_ ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj))
  let e_tot := e_proj ≪≫ e_unit
  obtain ⟨t_ten, ht_ten⟩ := hsurj (e_tot.inv.app ⊤ s_push)
  let t_z : Γ(L_dz.obj, ⊤) := (λ_ L_dz.obj).hom.app ⊤ t_ten
  let t_dn : Γ(L_dn.obj, ⊤) := e_dn.hom.app ⊤ t_z
  refine ⟨t_dn, ?_⟩
  have hdiag : (λ_ L_dz.obj).inv ≫ (S.g ▷ L_dz.obj) ≫ e_tot.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L_dz.obj := by
    have hSg : S.g = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward I.subschemeι) :=
      (Scheme.Modules.pushforward_ε I.subschemeι).symm
    have heproj : e_tot.hom =
        projectionFormulaMap I.subschemeι (𝟙_ I.subscheme.Modules) L_dz.obj ≫
          (Scheme.Modules.pushforward I.subschemeι).map
            (λ_ ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj)).hom := rfl
    rw [heproj]
    rw [projectionFormulaMap_def]
    have hexch : (S.g ▷ L_dz.obj) ≫
        ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) ◁
          (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L_dz.obj) =
        (𝟙_ P.Modules ◁
          (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L_dz.obj) ≫
          (S.g ▷ (Scheme.Modules.pushforward I.subschemeι).obj
            ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj)) :=
      (MonoidalCategory.whisker_exchange S.g
        ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app L_dz.obj)).symm
    simp only [← Category.assoc]
    rw [Category.assoc (λ_ L_dz.obj).inv (S.g ▷ L_dz.obj), hexch]
    simp only [Category.assoc]
    rw [hSg]
    have hlun := Functor.LaxMonoidal.left_unitality (Scheme.Modules.pushforward I.subschemeι)
      ((Scheme.Modules.pullback I.subschemeι).obj L_dz.obj)
    rw [← hlun, ← Category.assoc (λ_ L_dz.obj).inv,
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [Iso.inv_hom_id, Category.comp_id]
  have hunit_t : ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
      L_dz.obj).app ⊤ t_z = s_push := by
    have h1 := ConcreteCategory.congr_hom (congrArg (fun α ↦ Scheme.Modules.Hom.app α ⊤) hdiag)
      t_z
    rw [← h1]
    change e_tot.hom.app ⊤ ((S.g ▷ L_dz.obj).app ⊤ ((λ_ L_dz.obj).inv.app ⊤
      ((λ_ L_dz.obj).hom.app ⊤ t_ten))) = s_push
    rw [inv_app_hom_app (λ_ L_dz.obj) ⊤ t_ten, ht_ten]
    exact hom_app_inv_app e_tot ⊤ s_push
  rw [← I.subschemeι.pullbackSections_apply L_dz.obj ⊤ t_z] at hunit_t
  have hsub_eq : I.subschemeι.pullbackSectionsLE L_dz.obj ⊤ ⊤
      I.subschemeι.preimage_top.ge t_z = s_sub := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, hunit_t]
    dsimp only [s_push]
    have hcomp : homOfLE I.subschemeι.preimage_top.ge ≫ eqToHom I.subschemeι.preimage_top =
        𝟙 (⊤ : I.subscheme.Opens) := Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      hcomp, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have hcomp_pb : e_pull.hom.app ⊤ (e_sub.pullbackSectionsLE
      ((Scheme.Modules.pullback i).obj L_dz.obj) ⊤ ⊤ e_sub.preimage_top.ge
      (i.pullbackSectionsLE L_dz.obj ⊤ ⊤ i.preimage_top.ge t_z)) =
      I.subschemeι.pullbackSectionsLE L_dz.obj ⊤ ⊤ I.subschemeι.preimage_top.ge t_z := by
    have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom i L_dz.obj ⊤ e_sub ⊤
      i.preimage_top.ge e_sub.preimage_top.ge t_z
    have h2 := Scheme.Hom.pullbackSectionsLE_congr (g := e_sub ≫ i) (M := L_dz.obj)
      (U := (⊤ : P.Opens)) (V := (⊤ : I.subscheme.Opens))
      (hV := (e_sub ≫ i).preimage_top.ge) he_sub t_z
    dsimp only [e_pull, Iso.trans_hom, Scheme.Modules.Hom.comp_app, Iso.app_hom]
    rw [ConcreteCategory.comp_apply, h1, h2]
  have hpb_sub : e_sub.pullbackSectionsLE ((Scheme.Modules.pullback i).obj L_dz.obj)
      ⊤ ⊤ e_sub.preimage_top.ge (i.pullbackSectionsLE L_dz.obj ⊤ ⊤ i.preimage_top.ge t_z) =
      e_sub.pullbackSectionsLE ((Scheme.Modules.pullback i).obj L_dz.obj)
        ⊤ ⊤ e_sub.preimage_top.ge s_z_W := by
    apply (ConcreteCategory.bijective_of_isIso (e_pull.hom.app ⊤)).1
    exact hcomp_pb.trans hsub_eq
  have hpb_z : i.pullbackSectionsLE L_dz.obj ⊤ ⊤ i.preimage_top.ge t_z = s_z_W := by
    let N := (Scheme.Modules.pullback i).obj L_dz.obj
    have hinj : Function.Injective (e_sub.pullbackSectionsLE N ⊤ ⊤ e_sub.preimage_top.ge) := by
      intro a b hab
      have hleft (x : Γ(N, ⊤)) :
          ((Scheme.Modules.pullbackId W).hom.app N).app ⊤
            (((Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e_sub)).hom.app N).app ⊤
              (((Scheme.Modules.pullbackComp (inv e_sub) e_sub).hom.app N).app ⊤
                ((inv e_sub).pullbackSectionsLE _ ⊤ ⊤ (inv e_sub).preimage_top.ge
                  (e_sub.pullbackSectionsLE N ⊤ ⊤ e_sub.preimage_top.ge x)))) = x := by
        have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom e_sub N (⊤ : W.Opens) (inv e_sub)
          (⊤ : I.subscheme.Opens) e_sub.preimage_top.ge (inv e_sub).preimage_top.ge x
        have h2 := Scheme.Hom.pullbackSectionsLE_congr (g := inv e_sub ≫ e_sub) (M := N)
          (U := (⊤ : W.Opens)) (V := (⊤ : W.Opens))
          (hV := (inv e_sub ≫ e_sub).preimage_top.ge) (IsIso.inv_hom_id e_sub) x
        rw [h1, h2]
        exact pullbackId_hom_app_pullbackSectionsLE N x (Scheme.Hom.preimage_top (𝟙 W)).ge
      rw [← hleft a, ← hleft b, hab]
    exact hinj hpb_sub
  have hnat_dn := Scheme.Hom.pullbackSectionsLE_naturality (g := i) (M := L_dz.obj)
    (U := (⊤ : P.Opens)) (V := (⊤ : W.Opens)) (hV := i.preimage_top.ge) e_dn.hom t_z
  change i.pullbackSectionsLE L_dn.obj ⊤ ⊤ i.preimage_top.ge (e_dn.hom.app ⊤ t_z) = s_pb
  rw [← hnat_dn, hpb_z]
  exact hom_app_inv_app e_dn_W ⊤ s_pb

end PullbackNpowAndSurj

end

end AlgebraicGeometry
