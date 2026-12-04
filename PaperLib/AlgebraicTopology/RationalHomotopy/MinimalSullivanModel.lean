module

public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Finsupp
import TauCeti.Algebra.Module.GradedModule.Prod

/-!
# Inductive Hirsch Tower and Existence of Minimal Sullivan Models

This module proves Sullivan's inductive Hirsch existence theorem for minimal Sullivan models of
simply connected cochain CDGAs over fields of characteristic zero
(`RationalHomotopy.exists_minimalSullivanModel_simplyConnected`), following Sullivan (1977) and
Félix–Halperin–Thomas (*Rational Homotopy Theory*, GTM 205, 2001, Proposition 12.2).

## Main declarations

* `RationalHomotopy.exists_minimalSullivanModel_simplyConnected`: every cochain CDGA `A` over a
  characteristic-zero field `K` with $H^0(A) \cong K$ and $H^1(A) = 0$ admits a minimal Sullivan
  model $m : (\Lambda V, d) \xrightarrow{\sim} A$.
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

section HirschTower

variable {K : Type u} [Field K]

private abbrev cocyclesSub (B : CochainCDGA K) (n : ℕ) : Submodule K B.Carrier :=
  B.piece (n : ℤ) ⊓ LinearMap.ker B.d

private def mkCohomologyLM (B : CochainCDGA K) (n : ℕ) :
    cocyclesSub B n →ₗ[K] cohomology B n where
  toFun z := mkCohomologyClass B z.1 z.2.1 z.2.2
  map_add' z w := mkCohomologyClass_add B z.2.1 w.2.1 z.2.2 w.2.2
  map_smul' r z := mkCohomologyClass_smul B r z.2.1 z.2.2

private structure HirschStage (A : CochainCDGA K) (k : ℕ) : Type (u + 1) where
  M : MinimalSullivanAlgebra K
  piece_le_one : ∀ ⦃p : ℤ⦄, p ≤ 1 → M.grading.piece p = ⊥
  piece_gt : ∀ ⦃p : ℤ⦄, (k : ℤ) + 1 < p → M.grading.piece p = ⊥
  hom : M.toCDGA.Hom A
  bij_le : ∀ p : ℕ, p ≤ k + 1 → Function.Bijective (cohomologyLinearMap hom p)
  inj_succ : Function.Injective (cohomologyLinearMap hom (k + 2))

private abbrev hirschBaseGrading : TauCeti.InternalGrading K (Empty →₀ K) ℤ :=
  TauCeti.InternalGrading.finsupp K Empty.elim

private theorem hirschBaseGrading_piece_eq_bot (p : ℤ) :
    (hirschBaseGrading (K := K)).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x _; exact Subsingleton.elim x 0

private abbrev hirschBaseAlgebra : MinimalSullivanAlgebra K where
  Gen := Empty →₀ K
  grading := hirschBaseGrading
  piece_nonpos _ _ := hirschBaseGrading_piece_eq_bot _
  δ := 0
  isHomogeneous_δ := TauCeti.LinearMap.isHomogeneous_zero _ _ 1
  isDG := (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff
    (TauCeti.LinearMap.isHomogeneous_zero _ _ 1)).mpr fun _ ↦ by simp
  isMinimal := TauCeti.SignedSym.isMinimalDifferential_zero _
  isNilpotent := isSullivanNilpotent_zero _

private theorem signedSymPiece_hirschBase_pos {p : ℤ} (hp : 0 < p) :
    TauCeti.signedSymPiece (hirschBaseGrading (K := K)) p = ⊥ := by
  have hpos' : ∀ q ≤ 0, (hirschBaseGrading (K := K)).piece q = ⊥ :=
    fun q _ ↦ hirschBaseGrading_piece_eq_bot q
  rw [Submodule.eq_bot_iff]; intro a ha
  refine (TauCeti.SignedSym.homogeneous_induction (hirschBaseGrading (K := K))
    (P := fun q b ↦ b ∈ TauCeti.signedSymPiece (hirschBaseGrading (K := K)) q ∧ (0 < q → b = 0))
    ⟨SetLike.GradedOne.one_mem, by omega⟩
    (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hx, fun _ ↦ by
      rw [Subsingleton.elim x 0, map_zero]⟩)
    (fun q s u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, fun _ ↦ by
      rcases lt_or_ge q 0 with hq0 | hq0
      · rw [eq_zero_of_mem_bot
          (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hq0) hu.1, zero_mul]
      · rcases lt_or_ge s 0 with hs0 | hs0
        · rw [eq_zero_of_mem_bot
            (TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg hpos' hs0) hv.1, mul_zero]
        · rcases eq_or_ne q 0 with rfl | _
          · rw [hv.2 (by omega), mul_zero]
          · rw [hu.2 (by omega), zero_mul]⟩)
    (fun _ ↦ ⟨zero_mem _, fun _ ↦ rfl⟩)
    (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, fun hq ↦ by rw [hu.2 hq, hv.2 hq, add_zero]⟩)
    (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, fun hq ↦ by rw [hu.2 hq, smul_zero]⟩)
    ha).2 hp

private theorem subsingleton_cohomology_hirschBase {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (cohomology (hirschBaseAlgebra (K := K)).toCDGA n) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨zx, hzx, _, rfl⟩ := exists_rep_cohomology (hirschBaseAlgebra (K := K)).toCDGA x
  obtain ⟨zy, hzy, _, rfl⟩ := exists_rep_cohomology (hirschBaseAlgebra (K := K)).toCDGA y
  obtain rfl : zx = 0 :=
    eq_zero_of_mem_bot (signedSymPiece_hirschBase_pos (by omega : 0 < (n : ℤ))) hzx
  obtain rfl : zy = 0 :=
    eq_zero_of_mem_bot (signedSymPiece_hirschBase_pos (by omega : 0 < (n : ℤ))) hzy
  rfl

private abbrev hirschBaseHom (A : CochainCDGA K) : (hirschBaseAlgebra (K := K)).toCDGA.Hom A :=
  cdgaDGLift (hirschBaseAlgebra (K := K)).isDG A 0
    (TauCeti.LinearMap.isHomogeneous_zero _ _ 0) fun _ ↦ by
      change A.d 0 = cdgaGradedLift _ A 0 _ 0; simp

private theorem hirschBase_bij_le (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (p : ℕ) (hp : p ≤ 1) :
    Function.Bijective (cohomologyLinearMap (hirschBaseHom A) p) := by
  rcases eq_or_ne p 0 with rfl | _
  · have hcomp : (cohomologyLinearMap (hirschBaseHom A) 0).comp
        (unitCohomologyZero (hirschBaseAlgebra (K := K)).toCDGA) = unitCohomologyZero A := by
      refine LinearMap.ext fun r ↦ ?_
      rw [LinearMap.comp_apply, unitCohomologyZero_apply, unitCohomologyZero_apply,
        cohomologyLinearMap_mk]
      congr 1
      exact (hirschBaseHom A).toGradedAlgHom.toAlgHom.commutes r
    have heq : Function.Bijective ((cohomologyLinearMap (hirschBaseHom A) 0) ∘
        (unitCohomologyZero (hirschBaseAlgebra (K := K)).toCDGA)) := by
      rw [← LinearMap.coe_comp, hcomp]; exact h0
    exact (Function.Bijective.of_comp_iff _
      (hirschBaseAlgebra (K := K)).isUnitCohomologyZero).mp heq
  · obtain rfl : p = 1 := by omega
    have : Subsingleton (cohomology (hirschBaseAlgebra (K := K)).toCDGA 1) :=
      subsingleton_cohomology_hirschBase (le_refl 1)
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun c ↦ ⟨0, Subsingleton.elim _ c⟩⟩

private theorem hirschBase_inj_succ (A : CochainCDGA K) :
    Function.Injective (cohomologyLinearMap (hirschBaseHom A) 2) := by
  have : Subsingleton (cohomology (hirschBaseAlgebra (K := K)).toCDGA 2) :=
    subsingleton_cohomology_hirschBase (by omega)
  exact fun a b _ ↦ Subsingleton.elim a b

private abbrev hirschBase (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) : HirschStage A 0 where
  M := hirschBaseAlgebra
  piece_le_one _ _ := hirschBaseGrading_piece_eq_bot _
  piece_gt _ _ := hirschBaseGrading_piece_eq_bot _
  hom := hirschBaseHom A
  bij_le := hirschBase_bij_le A h0 h1
  inj_succ := hirschBase_inj_succ A

private def hirschCokerSub {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    Submodule K (cohomology A (k + 2)) :=
  Classical.choose (Submodule.exists_isCompl (LinearMap.range (cohomologyLinearMap S.hom (k + 2))))

private theorem hirschCokerSub_isCompl {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    IsCompl (LinearMap.range (cohomologyLinearMap S.hom (k + 2))) (hirschCokerSub S) :=
  Classical.choose_spec
    (Submodule.exists_isCompl (LinearMap.range (cohomologyLinearMap S.hom (k + 2))))

private def hirschKerSub {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    Submodule K (cohomology S.M.toCDGA (k + 3)) :=
  LinearMap.ker (cohomologyLinearMap S.hom (k + 3))

private def hirschCokerIdx {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) : Type u :=
  ↥(Module.Basis.ofVectorSpaceIndex K (hirschCokerSub S))

private def hirschCokerBasis {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    Module.Basis (hirschCokerIdx S) K (hirschCokerSub S) :=
  Module.Basis.ofVectorSpace K (hirschCokerSub S)

private def hirschKerIdx {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) : Type u :=
  ↥(Module.Basis.ofVectorSpaceIndex K (hirschKerSub S))

private def hirschKerBasis {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    Module.Basis (hirschKerIdx S) K (hirschKerSub S) :=
  Module.Basis.ofVectorSpace K (hirschKerSub S)

/-- Stage-`k` generator module indexed by pure `Finsupp`s over basis index sets so that `Module`
and `AddCommGroup` instances depend only on `K` and never unfold cohomology quotients. -/
private abbrev hirschNewGen {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) : Type u :=
  (hirschCokerIdx S →₀ K) × (hirschKerIdx S →₀ K)

private abbrev hirschNewGrading {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.InternalGrading K (hirschNewGen S) ℤ :=
  (TauCeti.InternalGrading.finsupp K (fun _ : hirschCokerIdx S ↦ (k : ℤ) + 2)).prod
    (TauCeti.InternalGrading.finsupp K (fun _ : hirschKerIdx S ↦ (k : ℤ) + 2))

private theorem mem_hirschNewGrading_self {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    w ∈ (hirschNewGrading S).piece ((k : ℤ) + 2) := by
  rw [hirschNewGrading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
  exact ⟨TauCeti.InternalGrading.mem_finsupp_piece_iff.mpr fun _ _ ↦ rfl,
    TauCeti.InternalGrading.mem_finsupp_piece_iff.mpr fun _ _ ↦ rfl⟩

private theorem hirschNewGrading_piece_eq_bot {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    {p : ℤ} (hp : p ≠ (k : ℤ) + 2) :
    (hirschNewGrading S).piece p = ⊥ := by
  rw [hirschNewGrading, TauCeti.InternalGrading.prod_piece]
  have h1 : (TauCeti.InternalGrading.finsupp K
      (fun _ : hirschCokerIdx S ↦ (k : ℤ) + 2)).piece p = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    refine Finsupp.ext fun i ↦ ?_
    by_contra hne
    exact hp ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) i hne).symm
  have h2 : (TauCeti.InternalGrading.finsupp K
      (fun _ : hirschKerIdx S ↦ (k : ℤ) + 2)).piece p = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    refine Finsupp.ext fun j ↦ ?_
    by_contra hne
    exact hp ((TauCeti.InternalGrading.mem_finsupp_piece_iff.mp hc) j hne).symm
  rw [h1, h2, Submodule.prod_bot]

private def cokerRep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) (i : hirschCokerIdx S) :
    cocyclesSub A (k + 2) :=
  let h := exists_rep_cohomology A (hirschCokerBasis S i).1
  ⟨Classical.choose h, (Classical.choose_spec h).choose,
    (Classical.choose_spec h).choose_spec.choose⟩

private theorem mkCohomologyLM_cokerRep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (i : hirschCokerIdx S) :
    mkCohomologyLM A (k + 2) (cokerRep S i) = (hirschCokerBasis S i).1 :=
  (Classical.choose_spec
    (exists_rep_cohomology A (hirschCokerBasis S i).1)).choose_spec.choose_spec

private def kerRep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) (j : hirschKerIdx S) :
    cocyclesSub S.M.toCDGA (k + 3) :=
  let h := exists_rep_cohomology S.M.toCDGA (hirschKerBasis S j).1
  ⟨Classical.choose h, (Classical.choose_spec h).choose,
    (Classical.choose_spec h).choose_spec.choose⟩

private theorem mkCohomologyLM_kerRep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (j : hirschKerIdx S) :
    mkCohomologyLM S.M.toCDGA (k + 3) (kerRep S j) = (hirschKerBasis S j).1 :=
  (Classical.choose_spec
    (exists_rep_cohomology S.M.toCDGA (hirschKerBasis S j).1)).choose_spec.choose_spec

private theorem exists_coboundary_kerRep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (j : hirschKerIdx S) :
    ∃ u ∈ A.piece ((k : ℤ) + 2), A.d u = S.hom (kerRep S j).1 := by
  have hdz_rep : S.M.toCDGA.d (kerRep S j).1 = 0 := (kerRep S j).2.2
  have hker : cohomologyLinearMap S.hom (k + 3)
      (mkCohomologyClass S.M.toCDGA (kerRep S j).1 (kerRep S j).2.1 hdz_rep) = 0 := by
    change cohomologyLinearMap S.hom (k + 3) (mkCohomologyLM S.M.toCDGA (k + 3) (kerRep S j)) = 0
    rw [mkCohomologyLM_kerRep]; exact (hirschKerBasis S j).2
  rw [cohomologyLinearMap_mk] at hker
  obtain ⟨u, hu_mem, hdu⟩ := (mkCohomologyClass_eq_zero_iff A _ _).mp hker
  have hdeg : ((k + 3 : ℕ) : ℤ) - 1 = (k : ℤ) + 2 := by omega
  exact ⟨u, hdeg ▸ hu_mem, hdu⟩

private def kerCoboundary {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) (j : hirschKerIdx S) :
    A.piece ((k : ℤ) + 2) :=
  ⟨Classical.choose (exists_coboundary_kerRep S j),
    (Classical.choose_spec (exists_coboundary_kerRep S j)).1⟩

private theorem d_kerCoboundary {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (j : hirschKerIdx S) :
    A.d (kerCoboundary S j).1 = S.hom (kerRep S j).1 :=
  (Classical.choose_spec (exists_coboundary_kerRep S j)).2

private def hirschNewDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    hirschNewGen S →ₗ[K] TauCeti.SignedSym S.M.grading :=
  ((cocyclesSub S.M.toCDGA (k + 3)).subtype.comp
    (Finsupp.linearCombination K (kerRep S))).comp (LinearMap.snd K _ _)

private def hirschNewDiffCocycle {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) : cocyclesSub S.M.toCDGA (k + 3) :=
  Finsupp.linearCombination K (kerRep S) w.2

private theorem hirschNewDiff_eq_cocycle {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    hirschNewDiff S w = (hirschNewDiffCocycle S w).1 := rfl

private theorem mkCohomologyLM_hirschNewDiffCocycle {A : CochainCDGA K} {k : ℕ}
    (S : HirschStage A k) (w : hirschNewGen S) :
    mkCohomologyLM S.M.toCDGA (k + 3) (hirschNewDiffCocycle S w) =
      ((hirschKerBasis S).repr.symm w.2).1 := by
  rw [hirschNewDiffCocycle, Finsupp.linearCombination_apply, map_finsuppSum]
  have hrhs : ((hirschKerBasis S).repr.symm w.2).1 =
      w.2.sum fun j c ↦ c • (hirschKerBasis S j).1 := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    exact map_finsuppSum (hirschKerSub S).subtype w.2 _
  rw [hrhs]
  exact Finsupp.sum_congr fun j _ ↦ by rw [map_smul, mkCohomologyLM_kerRep]

private theorem isHomogeneous_hirschNewDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.LinearMap.IsHomogeneous (hirschNewDiff S)
      (hirschNewGrading S).piece (TauCeti.signedSymPiece S.M.grading) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p w hw ↦ by
    rcases eq_or_ne p ((k : ℤ) + 2) with rfl | hpne
    · have hdeg : ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 2 + 1 := by omega
      exact hdeg ▸ (hirschNewDiffCocycle S w).2.1
    · rw [eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot S hpne) hw, map_zero]
      exact zero_mem _

private theorem liftDerivation_hirschNewDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    S.M.toCDGA.d (hirschNewDiff S w) = 0 :=
  (hirschNewDiffCocycle S w).2.2

private theorem hirschNewDiff_mem_decomposable {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    hirschNewDiff S w ∈ TauCeti.SignedSym.decomposableSubmodule S.M.grading := by
  have hdeg : ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 := by omega
  have hw_mem : hirschNewDiff S w ∈ TauCeti.signedSymPiece S.M.grading ((k : ℤ) + 3) :=
    hdeg ▸ (hirschNewDiffCocycle S w).2.1
  rw [TauCeti.SignedSym.mem_decomposableSubmodule_iff]
  refine ⟨TauCeti.SignedSym.augmentation_eq_zero_of_mem_signedSymPiece_pos (by omega) hw_mem, ?_⟩
  exact eq_zero_of_mem_bot (S.piece_gt (by omega : (k : ℤ) + 1 < (k : ℤ) + 3))
    (linearRetract_mem_piece S.M.grading S.M.piece_nonpos hw_mem)

private def hirschCokerCocycle {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w₁ : hirschCokerIdx S →₀ K) : cocyclesSub A (k + 2) :=
  Finsupp.linearCombination K (cokerRep S) w₁

private theorem mkCohomologyLM_hirschCokerCocycle {A : CochainCDGA K} {k : ℕ}
    (S : HirschStage A k) (w₁ : hirschCokerIdx S →₀ K) :
    mkCohomologyLM A (k + 2) (hirschCokerCocycle S w₁) =
      ((hirschCokerBasis S).repr.symm w₁).1 := by
  rw [hirschCokerCocycle, Finsupp.linearCombination_apply, map_finsuppSum]
  have hrhs : ((hirschCokerBasis S).repr.symm w₁).1 =
      w₁.sum fun i c ↦ c • (hirschCokerBasis S i).1 := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    exact map_finsuppSum (hirschCokerSub S).subtype w₁ _
  rw [hrhs]
  exact Finsupp.sum_congr fun i _ ↦ by rw [map_smul, mkCohomologyLM_cokerRep]

private def hirschNewMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    hirschNewGen S →ₗ[K] A.Carrier :=
  LinearMap.coprod
    ((cocyclesSub A (k + 2)).subtype.comp (Finsupp.linearCombination K (cokerRep S)))
    ((A.piece ((k : ℤ) + 2)).subtype.comp (Finsupp.linearCombination K (kerCoboundary S)))

private theorem hirschNewMap_apply {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    hirschNewMap S w = (hirschCokerCocycle S w.1).1 +
      (Finsupp.linearCombination K (kerCoboundary S) w.2).1 := rfl

private theorem isHomogeneous_hirschNewMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.LinearMap.IsHomogeneous (hirschNewMap S) (hirschNewGrading S).piece A.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p w hw ↦ by
    rcases eq_or_ne p ((k : ℤ) + 2) with rfl | hpne
    · rw [add_zero, hirschNewMap_apply]
      have h1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      exact add_mem (h1 ▸ (hirschCokerCocycle S w.1).2.1)
        (Finsupp.linearCombination K (kerCoboundary S) w.2).2
    · rw [eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot S hpne) hw, map_zero]
      exact zero_mem _

private theorem d_hirschNewMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    A.d (hirschNewMap S w) = S.hom (hirschNewDiff S w) := by
  rw [hirschNewMap_apply, map_add, (hirschCokerCocycle S w.1).2.2, zero_add]
  have hlhs : A.d (Finsupp.linearCombination K (kerCoboundary S) w.2).1 =
      w.2.sum fun j c ↦ c • A.d (kerCoboundary S j).1 := by
    rw [Finsupp.linearCombination_apply]
    change (A.d.comp (A.piece ((k : ℤ) + 2)).subtype)
      (w.2.sum fun j c ↦ c • kerCoboundary S j) = _
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ ↦ map_smul _ _ _
  have hrhs : S.hom (hirschNewDiff S w) =
      w.2.sum fun j c ↦ c • S.hom (kerRep S j).1 := by
    rw [hirschNewDiff_eq_cocycle, hirschNewDiffCocycle, Finsupp.linearCombination_apply]
    change (S.hom.toGradedAlgHom.toAlgHom.toLinearMap.comp (cocyclesSub S.M.toCDGA (k + 3)).subtype)
      (w.2.sum fun j c ↦ c • kerRep S j) = _
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ ↦ map_smul _ _ _
  rw [hlhs, hrhs]
  exact Finsupp.sum_congr fun j _ ↦ by rw [d_kerCoboundary]

private abbrev hirschStepGrading {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.InternalGrading K (S.M.Gen × hirschNewGen S) ℤ :=
  S.M.grading.prod (hirschNewGrading S)

private theorem hirschStepGrading_piece_le_one {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    {p : ℤ} (hp : p ≤ 1) : (hirschStepGrading S).piece p = ⊥ := by
  rw [TauCeti.InternalGrading.prod_piece, S.piece_le_one hp,
    hirschNewGrading_piece_eq_bot S (by omega), Submodule.prod_bot]

private theorem hirschStepGrading_piece_gt {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    {p : ℤ} (hp : ((k + 1 : ℕ) : ℤ) + 1 < p) : (hirschStepGrading S).piece p = ⊥ := by
  rw [TauCeti.InternalGrading.prod_piece, S.piece_gt (by omega),
    hirschNewGrading_piece_eq_bot S (by omega), Submodule.prod_bot]

private def hirschStepDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    S.M.Gen × hirschNewGen S →ₗ[K] TauCeti.SignedSym (hirschStepGrading S) :=
  (TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S)).toAlgHom.toLinearMap.comp
    (S.M.δ.comp (LinearMap.fst K _ _) + (hirschNewDiff S).comp (LinearMap.snd K _ _))

@[simp]
private theorem hirschStepDiff_apply {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (z : S.M.Gen × hirschNewGen S) :
    hirschStepDiff S z =
      TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S)
        (S.M.δ z.1 + hirschNewDiff S z.2) := rfl

private theorem isHomogeneous_hirschStepDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.LinearMap.IsHomogeneous (hirschStepDiff S)
      (hirschStepGrading S).piece (TauCeti.signedSymPiece (hirschStepGrading S)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦ by
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact (TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S)).map_mem
      (add_mem (S.M.isHomogeneous_δ.map_mem hz.1) ((isHomogeneous_hirschNewDiff S).map_mem hz.2))

private theorem liftDerivation_hirschStepDiff_inl {A : CochainCDGA K} {k : ℕ}
    (S : HirschStage A k) (a : TauCeti.SignedSym S.M.grading) :
    TauCeti.SignedSym.liftDerivation (hirschStepDiff S) (isHomogeneous_hirschStepDiff S)
      (uzpow_one (-1)) (TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) a) =
      TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) (S.M.toCDGA.d a) := by
  induction a using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece S.M.grading) with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | @homogeneous _ b =>
    refine (TauCeti.SignedSym.homogeneous_induction S.M.grading
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece S.M.grading q ∧
        TauCeti.SignedSym.liftDerivation (hirschStepDiff S) (isHomogeneous_hirschStepDiff S)
          (uzpow_one (-1)) (TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) c) =
          TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) (S.M.toCDGA.d c))
      ⟨SetLike.GradedOne.one_mem, by
        rw [map_one, TauCeti.SignedSym.liftDerivation_one]
        have h1 : S.M.toCDGA.d 1 = 0 := TauCeti.SignedSym.liftDerivation_one _ _
        rw [h1, map_zero]⟩
      (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hx, by
        rw [TauCeti.SignedSym.inl_generator, TauCeti.SignedSym.liftDerivation_generator,
          hirschStepDiff_apply, map_zero, add_zero]
        change _ = TauCeti.SignedSym.inl _ _
          (TauCeti.SignedSym.liftDerivation S.M.δ S.M.isHomogeneous_δ (uzpow_one (-1))
            (TauCeti.SignedSym.generator _ x))
        rw [TauCeti.SignedSym.liftDerivation_generator]⟩)
      (fun q _ u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
        have hmem : TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) u ∈
            TauCeti.signedSymPiece (hirschStepGrading S) q :=
          (TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S)).map_mem hu.1
        rw [map_mul,
          TauCeti.SignedSym.liftDerivation_mul (isHomogeneous_hirschStepDiff S)
            (uzpow_one (-1)) hmem,
          S.M.toCDGA.isDG.leibniz hu.1, Int.negOnePow_def, map_add, map_mul, Units.smul_def,
          Units.smul_def, map_zsmul, map_mul, hu.2, hv.2]⟩)
      (fun _ ↦ ⟨zero_mem _, by rw [map_zero, map_zero, map_zero, map_zero]⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by simp only [map_add, hu.2, hv.2]⟩)
      (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by simp only [map_smul, hu.2]⟩)
      b.2).2
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem isDGAlgebra_hirschStepDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.IsDGAlgebra (TauCeti.signedSymPiece (hirschStepGrading S))
      (TauCeti.SignedSym.liftDerivation (hirschStepDiff S) (isHomogeneous_hirschStepDiff S)
        (uzpow_one (-1))) :=
  (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff (isHomogeneous_hirschStepDiff S)).mpr
    fun ⟨v, w⟩ ↦ by
      rw [hirschStepDiff_apply, liftDerivation_hirschStepDiff_inl, map_add,
        (TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff S.M.isHomogeneous_δ).mp S.M.isDG v,
        liftDerivation_hirschNewDiff S w, add_zero, map_zero]

private theorem isMinimal_hirschStepDiff {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.SignedSym.IsMinimalDifferential (hirschStepGrading S) (hirschStepDiff S) := by
  rw [TauCeti.SignedSym.isMinimalDifferential_iff_linearRetract]
  rintro ⟨v, w⟩
  have hv := (TauCeti.SignedSym.isMinimalDifferential_iff_linearRetract _ _).mp S.M.isMinimal v
  have hw := (TauCeti.SignedSym.mem_decomposableSubmodule_iff _).mp
    (hirschNewDiff_mem_decomposable S w)
  rw [hirschStepDiff_apply, TauCeti.SignedSym.augmentation_inl,
    TauCeti.SignedSym.linearRetract_inl, map_add, map_add, hv.1, hw.1, hv.2, hw.2, add_zero,
    add_zero, Prod.mk_zero_zero]
  exact ⟨rfl, rfl⟩

private abbrev hirschStepAlgebra {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    MinimalSullivanAlgebra K where
  Gen := S.M.Gen × hirschNewGen S
  grading := hirschStepGrading S
  piece_nonpos _ hp := hirschStepGrading_piece_le_one S (by omega)
  δ := hirschStepDiff S
  isHomogeneous_δ := isHomogeneous_hirschStepDiff S
  isDG := isDGAlgebra_hirschStepDiff S
  isMinimal := isMinimal_hirschStepDiff S
  isNilpotent := isSullivanNilpotent_of_piece_le_one_eq_bot (hirschStepGrading S)
    (fun _ hp ↦ hirschStepGrading_piece_le_one S hp)
    (isHomogeneous_hirschStepDiff S) (isMinimal_hirschStepDiff S)

private abbrev hirschStepInl {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    S.M.toCDGA.Hom (hirschStepAlgebra S).toCDGA where
  toGradedAlgHom := TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S)
  map_d' a := liftDerivation_hirschStepDiff_inl S a

@[simp]
private theorem hirschStepInl_apply {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (a : TauCeti.SignedSym S.M.grading) :
    hirschStepInl S a = TauCeti.SignedSym.inl S.M.grading (hirschNewGrading S) a := rfl

private abbrev hirschStepFstMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.signedSymPiece (hirschStepGrading S) →ₐᵍ[K] TauCeti.signedSymPiece S.M.grading :=
  TauCeti.SignedSym.gradedMap (hirschStepGrading S) S.M.grading
    (LinearMap.fst K S.M.Gen (hirschNewGen S))
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦ by
      rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz; simpa using hz.1)

private theorem hirschStepFstMap_inl {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (a : TauCeti.SignedSym S.M.grading) :
    hirschStepFstMap S (hirschStepInl S a) = a := by
  have hcomp : (hirschStepFstMap S).toAlgHom.comp (hirschStepInl S).toGradedAlgHom.toAlgHom =
      AlgHom.id K _ :=
    TauCeti.SignedSym.hom_ext S.M.grading fun v ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change hirschStepFstMap S (TauCeti.SignedSym.inl _ _ (TauCeti.SignedSym.generator _ v)) = _
      rw [TauCeti.SignedSym.inl_generator, hirschStepFstMap, TauCeti.SignedSym.gradedMap_apply,
        TauCeti.SignedSym.map_generator]
      simp
  exact AlgHom.congr_fun hcomp a

private def hirschStepGenMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    S.M.Gen × hirschNewGen S →ₗ[K] A.Carrier :=
  LinearMap.coprod
    (S.hom.toGradedAlgHom.toAlgHom.toLinearMap.comp (TauCeti.SignedSym.generator S.M.grading))
    (hirschNewMap S)

@[simp]
private theorem hirschStepGenMap_apply {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (z : S.M.Gen × hirschNewGen S) :
    hirschStepGenMap S z =
      S.hom (TauCeti.SignedSym.generator S.M.grading z.1) + hirschNewMap S z.2 := rfl

private theorem isHomogeneous_hirschStepGenMap {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    TauCeti.LinearMap.IsHomogeneous (hirschStepGenMap S) (hirschStepGrading S).piece A.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p z hz ↦ by
    rw [add_zero]
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact add_mem (S.hom.toGradedAlgHom.map_mem (TauCeti.generator_mem_signedSymPiece _ hz.1))
      (by simpa using (isHomogeneous_hirschNewMap S).map_mem hz.2)

private abbrev hirschStepHom {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    (hirschStepAlgebra S).toCDGA.Hom A :=
  have hinl_eq : ∀ b : TauCeti.SignedSym S.M.grading,
      cdgaGradedLift (hirschStepGrading S) A (hirschStepGenMap S)
        (isHomogeneous_hirschStepGenMap S) (hirschStepInl S b) = S.hom b := fun b ↦ by
    have hcomp : (cdgaGradedLift (hirschStepGrading S) A (hirschStepGenMap S)
        (isHomogeneous_hirschStepGenMap S)).toAlgHom.comp
        (hirschStepInl S).toGradedAlgHom.toAlgHom = S.hom.toGradedAlgHom.toAlgHom :=
      TauCeti.SignedSym.hom_ext S.M.grading fun v ↦ by
        rw [AlgHom.comp_apply]
        change cdgaGradedLift _ A _ _
          (TauCeti.SignedSym.inl _ _ (TauCeti.SignedSym.generator _ v)) = _
        rw [TauCeti.SignedSym.inl_generator, cdgaGradedLift_generator, hirschStepGenMap_apply,
          map_zero, add_zero]; rfl
    exact AlgHom.congr_fun hcomp b
  cdgaDGLift (isDGAlgebra_hirschStepDiff S) A (hirschStepGenMap S)
    (isHomogeneous_hirschStepGenMap S) fun ⟨v, w⟩ ↦ by
      have hdv : S.M.toCDGA.d (TauCeti.SignedSym.generator S.M.grading v) = S.M.δ v := by
        change TauCeti.SignedSym.liftDerivation S.M.δ S.M.isHomogeneous_δ (uzpow_one (-1))
          (TauCeti.SignedSym.generator S.M.grading v) = S.M.δ v
        rw [TauCeti.SignedSym.liftDerivation_generator]
      have hmap_d : A.d (S.hom (TauCeti.SignedSym.generator S.M.grading v)) =
          S.hom (S.M.toCDGA.d (TauCeti.SignedSym.generator S.M.grading v)) := S.hom.map_d _
      rw [hirschStepGenMap_apply, hirschStepDiff_apply, ← hirschStepInl_apply, hinl_eq, map_add,
        map_add, hmap_d, hdv, d_hirschNewMap]

private theorem hirschStepHom_comp_inl {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    (hirschStepHom S).comp (hirschStepInl S) = S.hom := by
  refine TauCeti.DGAlgHom.ext fun a ↦ ?_
  rw [TauCeti.DGAlgHom.comp_apply]
  have hcomp : (hirschStepHom S).toGradedAlgHom.toAlgHom.comp
      (hirschStepInl S).toGradedAlgHom.toAlgHom = S.hom.toGradedAlgHom.toAlgHom :=
    TauCeti.SignedSym.hom_ext S.M.grading fun v ↦ by
      rw [AlgHom.comp_apply]
      change cdgaGradedLift _ A _ _
        (TauCeti.SignedSym.inl _ _ (TauCeti.SignedSym.generator _ v)) = _
      rw [TauCeti.SignedSym.inl_generator, cdgaGradedLift_generator, hirschStepGenMap_apply,
        map_zero, add_zero]; rfl
  exact AlgHom.congr_fun hcomp a

private theorem hirschStepHom_gen_inr {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    hirschStepHom S (TauCeti.SignedSym.generator (hirschStepGrading S) (0, w)) =
      hirschNewMap S w := by
  change cdgaGradedLift (hirschStepGrading S) A (hirschStepGenMap S) _
    (TauCeti.SignedSym.generator (hirschStepGrading S) (0, w)) = _
  rw [cdgaGradedLift_generator, hirschStepGenMap_apply, map_zero, map_zero, zero_add]

private theorem hirschStep_d_gen_inr {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (w : hirschNewGen S) :
    (hirschStepAlgebra S).toCDGA.d (TauCeti.SignedSym.generator (hirschStepGrading S) (0, w)) =
      hirschStepInl S (hirschNewDiff S w) := by
  change TauCeti.SignedSym.liftDerivation (hirschStepDiff S) (isHomogeneous_hirschStepDiff S)
    (uzpow_one (-1)) (TauCeti.SignedSym.generator (hirschStepGrading S) (0, w)) = _
  rw [TauCeti.SignedSym.liftDerivation_generator, hirschStepDiff_apply, map_zero, zero_add,
    hirschStepInl_apply]

private theorem hirschStep_decomp {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    {q : ℤ} (hq : q ≤ (k : ℤ) + 3) {z : (hirschStepAlgebra S).toCDGA.Carrier}
    (hz : z ∈ (hirschStepAlgebra S).toCDGA.piece q) :
    z = hirschStepInl S (hirschStepFstMap S z) +
      TauCeti.SignedSym.generator (hirschStepGrading S)
        (0, (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z).2) := by
  let proj₁ : S.M.Gen × hirschNewGen S →ₗ[K] S.M.Gen × hirschNewGen S :=
    (LinearMap.inl K S.M.Gen (hirschNewGen S)).comp (LinearMap.fst K S.M.Gen (hirschNewGen S))
  have hproj₁ : TauCeti.LinearMap.IsHomogeneous proj₁
      (hirschStepGrading S).piece (hirschStepGrading S).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]
      rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hx ⊢
      exact ⟨hx.1, zero_mem _⟩
  have hfix : ∀ ⦃s : ℤ⦄, s ≤ (k : ℤ) + 1 → ∀ y ∈ (hirschStepGrading S).piece s, proj₁ y = y := by
    intro s hs y hy
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hy
    have hy2 := eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot S (by omega)) hy.2
    ext <;> simp [proj₁, hy2]
  have hsub := sub_gradedMap_eq_generator_linearRetract (hirschStepGrading S)
    (fun _ hp ↦ hirschStepGrading_piece_le_one S hp) hproj₁ ((k : ℤ) + 1) hfix
    (by omega : q ≤ ((k : ℤ) + 1) + 2) hz
  have hmap_eq : TauCeti.SignedSym.gradedMap (hirschStepGrading S) (hirschStepGrading S)
      proj₁ hproj₁ z = hirschStepInl S (hirschStepFstMap S z) := by
    have hc : (TauCeti.SignedSym.gradedMap (hirschStepGrading S) (hirschStepGrading S)
        proj₁ hproj₁).toAlgHom =
        (hirschStepInl S).toGradedAlgHom.toAlgHom.comp (hirschStepFstMap S).toAlgHom :=
      TauCeti.SignedSym.hom_ext (hirschStepGrading S) fun x ↦ by
        rw [AlgHom.comp_apply]
        change TauCeti.SignedSym.gradedMap _ _ proj₁ hproj₁ (TauCeti.SignedSym.generator _ x) =
          TauCeti.SignedSym.inl _ _ (hirschStepFstMap S (TauCeti.SignedSym.generator _ x))
        rw [hirschStepFstMap, TauCeti.SignedSym.gradedMap_apply,
          TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator,
          TauCeti.SignedSym.map_generator, TauCeti.SignedSym.inl_generator]
        rfl
    exact AlgHom.congr_fun hc z
  have hlr_sub : TauCeti.SignedSym.linearRetract (hirschStepGrading S) z -
      proj₁ (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z) =
      (0, (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z).2) := by
    ext <;> simp [proj₁]
  rw [hmap_eq, hlr_sub] at hsub
  rw [add_comm]
  exact eq_add_of_sub_eq hsub

private theorem hirschStep_bij_le {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k)
    (p : ℕ) (hp : p ≤ (k + 1) + 1) :
    Function.Bijective (cohomologyLinearMap (hirschStepHom S) p) := by
  have hinj_inl : Function.Injective (hirschStepInl S) :=
    Function.LeftInverse.injective (hirschStepFstMap_inl S)
  have hw_zero_of_ne : ∀ ⦃q : ℤ⦄, q ≠ (k : ℤ) + 2 →
      ∀ z ∈ (hirschStepAlgebra S).toCDGA.piece q,
        (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z).2 = 0 := fun q hqne z hz ↦ by
    have hlr := linearRetract_mem_piece (hirschStepGrading S)
      (hirschStepAlgebra S).piece_nonpos hz
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hlr
    exact eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot S hqne) hlr.2
  rcases lt_or_eq_of_le hp with hplt | rfl
  · have hbij_inl : Function.Bijective (cohomologyLinearMap (hirschStepInl S) p) := by
      refine cohomologyLinearMap_bijective_of_surj_le (hirschStepInl S) hinj_inl p
        fun q hqp z hz ↦ ⟨hirschStepFstMap S z, (hirschStepFstMap S).map_mem hz, ?_⟩
      have hdec := hirschStep_decomp S (by omega : q ≤ (k : ℤ) + 3) hz
      rw [hw_zero_of_ne (by omega) z hz, Prod.mk_zero_zero, map_zero, add_zero] at hdec
      exact hdec.symm
    have hcomp : cohomologyLinearMap S.hom p =
        (cohomologyLinearMap (hirschStepHom S) p).comp
          (cohomologyLinearMap (hirschStepInl S) p) := by
      rw [← hirschStepHom_comp_inl S, cohomologyLinearMap_comp]
    have heq : Function.Bijective
        ((cohomologyLinearMap (hirschStepHom S) p) ∘
          (cohomologyLinearMap (hirschStepInl S) p)) := by
      rw [← LinearMap.coe_comp, ← hcomp]; exact S.bij_le p (by omega)
    exact (Function.Bijective.of_comp_iff _ hbij_inl).mp heq
  · change Function.Bijective (cohomologyLinearMap (hirschStepHom S) (k + 2))
    refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨zx, hzx, hdzx, rfl⟩ := exists_rep_cohomology (hirschStepAlgebra S).toCDGA x
      obtain ⟨zy, hzy, hdzy, rfl⟩ := exists_rep_cohomology (hirschStepAlgebra S).toCDGA y
      let z := zx - zy
      have hz : z ∈ (hirschStepAlgebra S).toCDGA.piece ((k + 2 : ℕ) : ℤ) := sub_mem hzx hzy
      have hdz : (hirschStepAlgebra S).toCDGA.d z = 0 := by simp [z, hdzx, hdzy]
      have hmk := mkCohomologyClass_sub (hirschStepAlgebra S).toCDGA hzx hzy hdzx hdzy
      have hhom_z : mkCohomologyClass A (hirschStepHom S z)
          ((hirschStepHom S).toGradedAlgHom.map_mem hz)
          (by rw [(hirschStepHom S).map_d, hdz, map_zero]) = 0 := by
        rw [← cohomologyLinearMap_mk (hirschStepHom S) z hz hdz, hmk,
          (cohomologyLinearMap (hirschStepHom S) (k + 2)).map_sub, sub_eq_zero.mpr hxy]
      let a := hirschStepFstMap S z
      have ha_mem : a ∈ S.M.toCDGA.piece ((k + 2 : ℕ) : ℤ) := (hirschStepFstMap S).map_mem hz
      let w := (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z).2
      have hdec : z = hirschStepInl S a +
          TauCeti.SignedSym.generator (hirschStepGrading S) (0, w) :=
        hirschStep_decomp S (by omega) hz
      have hda_w : S.M.toCDGA.d a + hirschNewDiff S w = 0 := hinj_inl <| by
        have hinl_da : (hirschStepAlgebra S).toCDGA.d (hirschStepInl S a) =
            hirschStepInl S (S.M.toCDGA.d a) := liftDerivation_hirschStepDiff_inl S a
        rw [map_zero, map_add, ← hinl_da, ← hirschStep_d_gen_inr S w,
          ← map_add, ← hdec, hdz]
      have hw2_zero : w.2 = 0 := by
        have hrepr0 : (hirschKerBasis S).repr.symm w.2 = 0 := by
          apply Subtype.ext
          rw [← mkCohomologyLM_hirschNewDiffCocycle S w]
          have hdz_w : S.M.toCDGA.d (hirschNewDiffCocycle S w).1 = 0 :=
            (hirschNewDiffCocycle S w).2.2
          change mkCohomologyClass S.M.toCDGA (hirschNewDiffCocycle S w).1
            (hirschNewDiffCocycle S w).2.1 hdz_w = 0
          refine (mkCohomologyClass_eq_zero_iff S.M.toCDGA _ _).mpr ⟨-a, neg_mem ?_, ?_⟩
          · have hdeg : ((k + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) - 1 := by omega
            exact hdeg ▸ ha_mem
          · rw [map_neg, ← hirschNewDiff_eq_cocycle S w, eq_neg_of_add_eq_zero_left hda_w, neg_neg]
        exact ((hirschKerBasis S).repr.symm.map_eq_zero_iff).mp hrepr0
      have hda : S.M.toCDGA.d a = 0 := by
        have hw_diff0 : hirschNewDiff S w = 0 := by
          change ((cocyclesSub S.M.toCDGA (k + 3)).subtype
            (Finsupp.linearCombination K (kerRep S) w.2)) = 0
          rw [hw2_zero, map_zero, map_zero]
        rwa [hw_diff0, add_zero] at hda_w
      have hhom_eq : hirschStepHom S z = S.hom a + (hirschCokerCocycle S w.1).1 := by
        have hinl_hom : hirschStepHom S (hirschStepInl S a) = S.hom a := by
          rw [← TauCeti.DGAlgHom.comp_apply, hirschStepHom_comp_inl S]
        rw [hdec, map_add, hinl_hom, hirschStepHom_gen_inr, hirschNewMap_apply, hw2_zero,
          map_zero, ZeroMemClass.coe_zero, add_zero]
      have hsum0 : cohomologyLinearMap S.hom (k + 2)
          (mkCohomologyClass S.M.toCDGA a ha_mem hda) +
          ((hirschCokerBasis S).repr.symm w.1).1 = 0 := by
        have hdz_cok : A.d (hirschCokerCocycle S w.1).1 = 0 := (hirschCokerCocycle S w.1).2.2
        have hcok_eq : ((hirschCokerBasis S).repr.symm w.1).1 =
            mkCohomologyClass A (hirschCokerCocycle S w.1).1
              (hirschCokerCocycle S w.1).2.1 hdz_cok :=
          (mkCohomologyLM_hirschCokerCocycle S w.1).symm
        rw [cohomologyLinearMap_mk, hcok_eq, ← mkCohomologyClass_add]
        convert hhom_z using 2
        exact hhom_eq.symm
      have hw1_zero : w.1 = 0 := by
        have hrepr0 : (hirschCokerBasis S).repr.symm w.1 = 0 := by
          apply Subtype.ext
          have hmem_range : -((hirschCokerBasis S).repr.symm w.1).1 ∈
              LinearMap.range (cohomologyLinearMap S.hom (k + 2)) :=
            ⟨mkCohomologyClass S.M.toCDGA a ha_mem hda, eq_neg_of_add_eq_zero_left hsum0⟩
          have hneg0 : -((hirschCokerBasis S).repr.symm w.1).1 = 0 := eq_zero_of_mem_bot rfl
            ((hirschCokerSub_isCompl S).disjoint.le_bot
              ⟨hmem_range, neg_mem ((hirschCokerBasis S).repr.symm w.1).2⟩)
          exact neg_eq_zero.mp hneg0
        exact ((hirschCokerBasis S).repr.symm.map_eq_zero_iff).mp hrepr0
      have hw0 : w = 0 := Prod.ext hw1_zero hw2_zero
      rw [hw1_zero, map_zero, ZeroMemClass.coe_zero, add_zero] at hsum0
      have ha_class0 : mkCohomologyClass S.M.toCDGA a ha_mem hda = 0 :=
        S.inj_succ (hsum0.trans (map_zero _).symm)
      obtain ⟨u, hu_mem, hdu⟩ := (mkCohomologyClass_eq_zero_iff S.M.toCDGA _ _).mp ha_class0
      have hz_class0 : mkCohomologyClass (hirschStepAlgebra S).toCDGA z hz hdz = 0 := by
        refine (mkCohomologyClass_eq_zero_iff (hirschStepAlgebra S).toCDGA _ _).mpr
          ⟨hirschStepInl S u, (hirschStepInl S).toGradedAlgHom.map_mem hu_mem, ?_⟩
        have hinl_du : (hirschStepAlgebra S).toCDGA.d (hirschStepInl S u) =
            hirschStepInl S (S.M.toCDGA.d u) := liftDerivation_hirschStepDiff_inl S u
        rw [hinl_du, hdu, hdec, hw0, Prod.mk_zero_zero, map_zero, add_zero]
      exact sub_eq_zero.mp (hmk.symm.trans hz_class0)
    · have htop : c ∈ LinearMap.range (cohomologyLinearMap S.hom (k + 2)) ⊔ hirschCokerSub S :=
        (hirschCokerSub_isCompl S).sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨_, ⟨c₁, rfl⟩, c₂, hc₂, rfl⟩ := Submodule.mem_sup.mp htop
      obtain ⟨a, ha_mem, hda, rfl⟩ := exists_rep_cohomology S.M.toCDGA c₁
      let w : hirschNewGen S := ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩, 0)
      have hw_mem : ((0 : S.M.Gen), w) ∈ (hirschStepGrading S).piece ((k + 2 : ℕ) : ℤ) := by
        rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
        have hdeg : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        exact ⟨zero_mem _, hdeg ▸ mem_hirschNewGrading_self S w⟩
      let z := hirschStepInl S a + TauCeti.SignedSym.generator (hirschStepGrading S) (0, w)
      have hz_mem : z ∈ (hirschStepAlgebra S).toCDGA.piece ((k + 2 : ℕ) : ℤ) :=
        add_mem ((hirschStepInl S).toGradedAlgHom.map_mem ha_mem)
          (TauCeti.generator_mem_signedSymPiece _ hw_mem)
      have hdz : (hirschStepAlgebra S).toCDGA.d z = 0 := by
        have hinl_da : (hirschStepAlgebra S).toCDGA.d (hirschStepInl S a) =
            hirschStepInl S (S.M.toCDGA.d a) := liftDerivation_hirschStepDiff_inl S a
        rw [map_add, hinl_da, hda, map_zero, zero_add, hirschStep_d_gen_inr]
        have hw_diff0 : hirschNewDiff S w = 0 := by
          change ((cocyclesSub S.M.toCDGA (k + 3)).subtype
            (Finsupp.linearCombination K (kerRep S) 0)) = 0
          rw [map_zero, map_zero]
        rw [hw_diff0, map_zero]
      refine ⟨mkCohomologyClass (hirschStepAlgebra S).toCDGA z hz_mem hdz, ?_⟩
      rw [cohomologyLinearMap_mk]
      have hhom_eq : hirschStepHom S z =
          S.hom a + (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).1 := by
        have hinl_hom : hirschStepHom S (hirschStepInl S a) = S.hom a := by
          rw [← TauCeti.DGAlgHom.comp_apply, hirschStepHom_comp_inl S]
        rw [map_add, hinl_hom, hirschStepHom_gen_inr, hirschNewMap_apply]
        simp [w]
      have hhom_da : A.d (S.hom a) = 0 := by
        have hd_comm : A.d (S.hom a) = S.hom (S.M.toCDGA.d a) := S.hom.map_d a
        rw [hd_comm, hda, map_zero]
      have hdz_cok : A.d (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).1 = 0 :=
        (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).2.2
      have hcok_mem :
          (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).1 ∈
            A.piece ((k + 2 : ℕ) : ℤ) :=
        (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).2.1
      have hhom_mem : S.hom a ∈ A.piece ((k + 2 : ℕ) : ℤ) :=
        S.hom.toGradedAlgHom.map_mem ha_mem
      have hadd := mkCohomologyClass_add A hhom_mem hcok_mem hhom_da hdz_cok
      have hlhs : mkCohomologyClass A (hirschStepHom S z)
          ((hirschStepHom S).toGradedAlgHom.map_mem hz_mem)
          (by rw [(hirschStepHom S).map_d, hdz, map_zero]) =
          mkCohomologyClass A (S.hom a) hhom_mem hhom_da +
            mkCohomologyClass A
              (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)).1
              hcok_mem hdz_cok := by
        rw [← hadd]; congr 1
      rw [hlhs, ← cohomologyLinearMap_mk S.hom a ha_mem hda]
      change cohomologyLinearMap S.hom (k + 2) _ +
        mkCohomologyLM A (k + 2)
          (hirschCokerCocycle S ((hirschCokerBasis S).repr ⟨c₂, hc₂⟩)) = _
      rw [mkCohomologyLM_hirschCokerCocycle, LinearEquiv.symm_apply_apply]

private theorem hirschStep_inj_succ {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    Function.Injective (cohomologyLinearMap (hirschStepHom S) ((k + 1) + 2)) := by
  have hinj_inl : Function.Injective (hirschStepInl S) :=
    Function.LeftInverse.injective (hirschStepFstMap_inl S)
  have hw_zero_of_ne : ∀ ⦃q : ℤ⦄, q ≠ (k : ℤ) + 2 →
      ∀ z ∈ (hirschStepAlgebra S).toCDGA.piece q,
        (TauCeti.SignedSym.linearRetract (hirschStepGrading S) z).2 = 0 := fun q hqne z hz ↦ by
    have hlr := linearRetract_mem_piece (hirschStepGrading S)
      (hirschStepAlgebra S).piece_nonpos hz
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hlr
    exact eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot S hqne) hlr.2
  change Function.Injective (cohomologyLinearMap (hirschStepHom S) (k + 3))
  intro x y hxy
  obtain ⟨zx, hzx, hdzx, rfl⟩ := exists_rep_cohomology (hirschStepAlgebra S).toCDGA x
  obtain ⟨zy, hzy, hdzy, rfl⟩ := exists_rep_cohomology (hirschStepAlgebra S).toCDGA y
  let z := zx - zy
  have hz : z ∈ (hirschStepAlgebra S).toCDGA.piece ((k + 3 : ℕ) : ℤ) := sub_mem hzx hzy
  have hdz : (hirschStepAlgebra S).toCDGA.d z = 0 := by simp [z, hdzx, hdzy]
  have hmk := mkCohomologyClass_sub (hirschStepAlgebra S).toCDGA hzx hzy hdzx hdzy
  let a := hirschStepFstMap S z
  have ha_mem : a ∈ S.M.toCDGA.piece ((k + 3 : ℕ) : ℤ) := (hirschStepFstMap S).map_mem hz
  have hz_eq : z = hirschStepInl S a := by
    have hdec := hirschStep_decomp S (by omega : ((k + 3 : ℕ) : ℤ) ≤ (k : ℤ) + 3) hz
    rw [hw_zero_of_ne (by omega) z hz, Prod.mk_zero_zero, map_zero, add_zero] at hdec
    exact hdec
  have hda : S.M.toCDGA.d a = 0 := hinj_inl <| by
    have hinl_da : (hirschStepAlgebra S).toCDGA.d (hirschStepInl S a) =
        hirschStepInl S (S.M.toCDGA.d a) := liftDerivation_hirschStepDiff_inl S a
    rw [map_zero, ← hinl_da, ← hz_eq, hdz]
  have ha_ker : mkCohomologyClass S.M.toCDGA a ha_mem hda ∈ hirschKerSub S := by
    change cohomologyLinearMap S.hom (k + 3) (mkCohomologyClass S.M.toCDGA a ha_mem hda) = 0
    rw [← hirschStepHom_comp_inl S, cohomologyLinearMap_comp, LinearMap.comp_apply,
      cohomologyLinearMap_mk]
    have hz_mk : mkCohomologyClass (hirschStepAlgebra S).toCDGA (hirschStepInl S a)
        ((hirschStepInl S).toGradedAlgHom.map_mem ha_mem)
        (by rw [(hirschStepInl S).map_d, hda, map_zero]) =
        mkCohomologyClass (hirschStepAlgebra S).toCDGA z hz hdz := by congr 1; exact hz_eq.symm
    rw [hz_mk, hmk, (cohomologyLinearMap (hirschStepHom S) (k + 3)).map_sub,
      sub_eq_zero.mpr hxy]
  let w : hirschNewGen S :=
    (0, (hirschKerBasis S).repr ⟨mkCohomologyClass S.M.toCDGA a ha_mem hda, ha_ker⟩)
  have hw_mem_3 : hirschNewDiff S w ∈ S.M.toCDGA.piece ((k + 3 : ℕ) : ℤ) :=
    (hirschNewDiffCocycle S w).2.1
  have hdiff_class : mkCohomologyClass S.M.toCDGA (a - hirschNewDiff S w)
      (sub_mem ha_mem hw_mem_3)
      (by rw [map_sub, hda, liftDerivation_hirschNewDiff, sub_zero]) = 0 := by
    rw [mkCohomologyClass_sub S.M.toCDGA ha_mem hw_mem_3 hda (liftDerivation_hirschNewDiff S w)]
    change mkCohomologyClass S.M.toCDGA a ha_mem hda -
      mkCohomologyLM S.M.toCDGA (k + 3) (hirschNewDiffCocycle S w) = 0
    rw [mkCohomologyLM_hirschNewDiffCocycle, LinearEquiv.symm_apply_apply, sub_self]
  obtain ⟨u, hu_mem, hdu⟩ := (mkCohomologyClass_eq_zero_iff S.M.toCDGA _ _).mp hdiff_class
  have hw_mem : ((0 : S.M.Gen), w) ∈ (hirschStepGrading S).piece (((k + 3 : ℕ) : ℤ) - 1) := by
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
    have hdeg : ((k + 3 : ℕ) : ℤ) - 1 = (k : ℤ) + 2 := by omega
    exact ⟨zero_mem _, hdeg ▸ mem_hirschNewGrading_self S w⟩
  have hz_class0 : mkCohomologyClass (hirschStepAlgebra S).toCDGA z hz hdz = 0 := by
    refine (mkCohomologyClass_eq_zero_iff (hirschStepAlgebra S).toCDGA _ _).mpr
      ⟨hirschStepInl S u + TauCeti.SignedSym.generator (hirschStepGrading S) (0, w),
        add_mem ((hirschStepInl S).toGradedAlgHom.map_mem hu_mem)
          (TauCeti.generator_mem_signedSymPiece _ hw_mem), ?_⟩
    have hinl_du : (hirschStepAlgebra S).toCDGA.d (hirschStepInl S u) =
        hirschStepInl S (S.M.toCDGA.d u) := liftDerivation_hirschStepDiff_inl S u
    rw [map_add, hinl_du, hirschStep_d_gen_inr, ← map_add, hdu, sub_add_cancel, ← hz_eq]
  exact sub_eq_zero.mp (hmk.symm.trans hz_class0)

private abbrev hirschStep {A : CochainCDGA K} {k : ℕ} (S : HirschStage A k) :
    HirschStage A (k + 1) where
  M := hirschStepAlgebra S
  piece_le_one _ hp := hirschStepGrading_piece_le_one S hp
  piece_gt _ hp := hirschStepGrading_piece_gt S hp
  hom := hirschStepHom S
  bij_le := hirschStep_bij_le S
  inj_succ := hirschStep_inj_succ S

private def hirschTower (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) : ∀ k : ℕ, HirschStage A k
  | 0 => hirschBase A h0 h1
  | m + 1 => hirschStep (hirschTower A h0 h1 m)

private def hirschInStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    ∀ k : ℕ, (hirschTower A h0 h1 k).M.Gen →ₗ[K] ⨁ j : ℕ, hirschNewGen (hirschTower A h0 h1 j)
  | 0 => 0
  | m + 1 => LinearMap.coprod (hirschInStage A h0 h1 m)
      (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m)

@[simp]
private theorem hirschInStage_zero (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    hirschInStage A h0 h1 0 = 0 := rfl

@[simp]
private theorem hirschInStage_succ (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (m : ℕ) :
    hirschInStage A h0 h1 (m + 1) = LinearMap.coprod (hirschInStage A h0 h1 m)
      (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m) := rfl

private def hirschProjStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    ∀ k : ℕ, (⨁ j : ℕ, hirschNewGen (hirschTower A h0 h1 j)) →ₗ[K] (hirschTower A h0 h1 k).M.Gen
  | 0 => 0
  | m + 1 => LinearMap.prod (hirschProjStage A h0 h1 m)
      (DirectSum.component K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m)

@[simp]
private theorem hirschProjStage_zero (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    hirschProjStage A h0 h1 0 = 0 := rfl

@[simp]
private theorem hirschProjStage_succ (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (m : ℕ) :
    hirschProjStage A h0 h1 (m + 1) = LinearMap.prod (hirschProjStage A h0 h1 m)
      (DirectSum.component K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m) := rfl

private theorem hirschProjStage_lof_eq_zero (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) {r m : ℕ} (hrm : r ≤ m)
    (w : hirschNewGen (hirschTower A h0 h1 m)) :
    hirschProjStage A h0 h1 r
      (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m w) = 0 := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    refine Prod.ext (ihr (by omega)) ?_
    change (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m w) r = 0
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]

private theorem hirschProjStage_inStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) (v : (hirschTower A h0 h1 k).M.Gen) :
    hirschProjStage A h0 h1 k (hirschInStage A h0 h1 k v) = v := by
  induction k with
  | zero =>
    dsimp [hirschTower] at v ⊢
    exact Subsingleton.elim _ _
  | succ k ih =>
    rcases v with ⟨v₁, w⟩
    refine Prod.ext ?_ ?_
    · change hirschProjStage A h0 h1 k
        (hirschInStage A h0 h1 k v₁ +
          DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k w) = v₁
      rw [map_add, ih, hirschProjStage_lof_eq_zero A h0 h1 le_rfl w, add_zero]
    · change DirectSum.component K ℕ _ k (hirschInStage A h0 h1 k v₁ +
        DirectSum.lof K ℕ _ k w) = w
      have h0' : DirectSum.component K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k
          (hirschInStage A h0 h1 k v₁) = 0 := by
        have : ∀ m ≤ k, ∀ u : (hirschTower A h0 h1 m).M.Gen,
            DirectSum.component K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k
              (hirschInStage A h0 h1 m u) = 0 := by
          intro m hmk; induction m with
          | zero => intro _; simp
          | succ m ihm' =>
            rintro ⟨u₁, u₂⟩
            change DirectSum.component K ℕ
              (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k
              (hirschInStage A h0 h1 m u₁ +
                DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m u₂) = 0
            rw [map_add, ihm' (by omega) u₁, zero_add]
            change (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m u₂) k = 0
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
        exact this k le_rfl v₁
      rw [map_add, h0', zero_add, DirectSum.component.lof_self]

private abbrev hirschColimGen (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) : Type u :=
  ⨁ j : ℕ, hirschNewGen (hirschTower A h0 h1 j)

private abbrev hirschColimGrading (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    TauCeti.InternalGrading K (hirschColimGen A h0 h1) ℤ :=
  TauCeti.InternalGrading.directSum fun j ↦ hirschNewGrading (hirschTower A h0 h1 j)

private theorem hirschColimGrading_piece_le_one (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) {p : ℤ} (hp : p ≤ 1) :
    (hirschColimGrading A h0 h1).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff] at hx
  exact DFinsupp.ext fun j ↦
    eq_zero_of_mem_bot (hirschNewGrading_piece_eq_bot (hirschTower A h0 h1 j) (by omega)) (hx j)

private theorem isHomogeneous_hirschInStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (hirschInStage A h0 h1 k)
      (hirschTower A h0 h1 k).M.grading.piece (hirschColimGrading A h0 h1).piece 0 := by
  induction k with
  | zero => exact TauCeti.LinearMap.isHomogeneous_zero _ _ 0
  | succ k ih =>
    refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p z hz ↦ ?_
    rw [add_zero]
    rcases z with ⟨z₁, z₂⟩
    have hz' : (z₁, z₂) ∈ ((hirschTower A h0 h1 k).M.grading.prod
        (hirschNewGrading (hirschTower A h0 h1 k))).piece p := hz
    rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hz'
    have h1' : hirschInStage A h0 h1 k z₁ ∈ (hirschColimGrading A h0 h1).piece p := by
      simpa using ih.map_mem hz'.1
    have h2' : DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k z₂ ∈
        (hirschColimGrading A h0 h1).piece p := by
      rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece]
      exact TauCeti.InternalGrading.lof_mem_directSumPiece
        (fun j ↦ hirschNewGrading (hirschTower A h0 h1 j)) p k ⟨z₂, hz'.2⟩
    exact add_mem h1' h2'

private theorem isHomogeneous_hirschProjStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (hirschProjStage A h0 h1 k)
      (hirschColimGrading A h0 h1).piece (hirschTower A h0 h1 k).M.grading.piece 0 := by
  induction k with
  | zero => exact TauCeti.LinearMap.isHomogeneous_zero _ _ 0
  | succ k ih =>
    refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_
    rw [add_zero]
    have hx' := hx
    rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece,
      TauCeti.InternalGrading.mem_directSumPiece_iff] at hx'
    have hmem_prod : (hirschProjStage A h0 h1 k x, x k) ∈
        ((hirschTower A h0 h1 k).M.grading.prod
          (hirschNewGrading (hirschTower A h0 h1 k))).piece p := by
      rw [TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
      exact ⟨by simpa using ih.map_mem hx, hx' k⟩
    exact hmem_prod

private abbrev hirschColimInMap (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) :
    TauCeti.signedSymPiece (hirschTower A h0 h1 k).M.grading →ₐᵍ[K]
      TauCeti.signedSymPiece (hirschColimGrading A h0 h1) :=
  TauCeti.SignedSym.gradedMap (hirschTower A h0 h1 k).M.grading (hirschColimGrading A h0 h1)
    (hirschInStage A h0 h1 k) (isHomogeneous_hirschInStage A h0 h1 k)

private abbrev hirschColimProjMap (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) :
    TauCeti.signedSymPiece (hirschColimGrading A h0 h1) →ₐᵍ[K]
      TauCeti.signedSymPiece (hirschTower A h0 h1 k).M.grading :=
  TauCeti.SignedSym.gradedMap (hirschColimGrading A h0 h1) (hirschTower A h0 h1 k).M.grading
    (hirschProjStage A h0 h1 k) (isHomogeneous_hirschProjStage A h0 h1 k)

private def hirschColimDiff (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    hirschColimGen A h0 h1 →ₗ[K] TauCeti.SignedSym (hirschColimGrading A h0 h1) :=
  DirectSum.toModule K ℕ (TauCeti.SignedSym (hirschColimGrading A h0 h1)) fun j ↦
    (hirschColimInMap A h0 h1 j).toAlgHom.toLinearMap.comp
      (hirschNewDiff (hirschTower A h0 h1 j))

private theorem isHomogeneous_hirschColimDiff (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    TauCeti.LinearMap.IsHomogeneous (hirschColimDiff A h0 h1)
      (hirschColimGrading A h0 h1).piece
      (TauCeti.signedSymPiece (hirschColimGrading A h0 h1)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
    rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece] at hx
    exact TauCeti.InternalGrading.toModule_mem_of_mem_directSumPiece
      (fun j ↦ hirschNewGrading (hirschTower A h0 h1 j))
      (TauCeti.signedSymPiece (hirschColimGrading A h0 h1)) _
      (fun j _ hw ↦ (hirschColimInMap A h0 h1 j).map_mem
        ((isHomogeneous_hirschNewDiff (hirschTower A h0 h1 j)).map_mem hw)) hx

private theorem hirschColimInMap_succ_inl (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ)
    (a : TauCeti.SignedSym (hirschTower A h0 h1 k).M.grading) :
    hirschColimInMap A h0 h1 (k + 1) (hirschStepInl (hirschTower A h0 h1 k) a) =
      hirschColimInMap A h0 h1 k a := by
  let inlAlg : TauCeti.SignedSym (hirschTower A h0 h1 k).M.grading →ₐ[K]
      TauCeti.SignedSym (hirschTower A h0 h1 (k + 1)).M.grading :=
    (TauCeti.SignedSym.inl (hirschTower A h0 h1 k).M.grading
      (hirschNewGrading (hirschTower A h0 h1 k))).toAlgHom
  have hcomp : (hirschColimInMap A h0 h1 (k + 1)).toAlgHom.comp inlAlg =
      (hirschColimInMap A h0 h1 k).toAlgHom :=
    TauCeti.SignedSym.hom_ext (hirschTower A h0 h1 k).M.grading fun v ↦ by
      let v_succ : (hirschTower A h0 h1 (k + 1)).M.Gen := (v, 0)
      have hgen : TauCeti.SignedSym.inl (hirschTower A h0 h1 k).M.grading
          (hirschNewGrading (hirschTower A h0 h1 k)) (TauCeti.SignedSym.generator _ v) =
          TauCeti.SignedSym.generator (hirschTower A h0 h1 (k + 1)).M.grading v_succ :=
        TauCeti.SignedSym.inl_generator _ _ v
      rw [AlgHom.comp_apply]
      change hirschColimInMap A h0 h1 (k + 1)
          (TauCeti.SignedSym.inl (hirschTower A h0 h1 k).M.grading
            (hirschNewGrading (hirschTower A h0 h1 k))
            (TauCeti.SignedSym.generator _ v)) =
        hirschColimInMap A h0 h1 k (TauCeti.SignedSym.generator _ v)
      rw [hgen, hirschColimInMap, hirschColimInMap, TauCeti.SignedSym.gradedMap_apply,
        TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator,
        TauCeti.SignedSym.map_generator]
      congr 1
      change ((hirschInStage A h0 h1 k).coprod
        (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k)) (v, 0) = _
      rw [LinearMap.coprod_apply, map_zero, add_zero]
  exact AlgHom.congr_fun hcomp a

private theorem hirschColimDiff_inStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) (v : (hirschTower A h0 h1 k).M.Gen) :
    hirschColimDiff A h0 h1 (hirschInStage A h0 h1 k v) =
      hirschColimInMap A h0 h1 k ((hirschTower A h0 h1 k).M.δ v) := by
  induction k with
  | zero =>
    have hlhs : hirschInStage A h0 h1 0 v = 0 := rfl
    have hrhs : (hirschTower A h0 h1 0).M.δ v = 0 := rfl
    rw [hlhs, hrhs, map_zero, map_zero]
  | succ k ih =>
    rcases v with ⟨v₁, w⟩
    change hirschColimDiff A h0 h1
        (hirschInStage A h0 h1 k v₁ +
          DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k w) =
      hirschColimInMap A h0 h1 (k + 1)
        (hirschStepInl (hirschTower A h0 h1 k)
          ((hirschTower A h0 h1 k).M.δ v₁ + hirschNewDiff (hirschTower A h0 h1 k) w))
    rw [map_add, ih v₁, hirschColimInMap_succ_inl, map_add]
    congr 1
    dsimp only [hirschColimDiff]
    rw [DirectSum.toModule_lof]; rfl

private theorem liftDerivation_hirschColimDiff_inMap (A : CochainCDGA K)
    (h0 : IsUnitCohomologyZero A) (h1 : Subsingleton (cohomology A 1)) (k : ℕ)
    (a : TauCeti.SignedSym (hirschTower A h0 h1 k).M.grading) :
    TauCeti.SignedSym.liftDerivation (hirschColimDiff A h0 h1)
      (isHomogeneous_hirschColimDiff A h0 h1) (uzpow_one (-1))
      (hirschColimInMap A h0 h1 k a) =
      hirschColimInMap A h0 h1 k ((hirschTower A h0 h1 k).M.toCDGA.d a) := by
  induction a using DirectSum.Decomposition.inductionOn
      (TauCeti.signedSymPiece (hirschTower A h0 h1 k).M.grading) with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | @homogeneous _ b =>
    refine (TauCeti.SignedSym.homogeneous_induction (hirschTower A h0 h1 k).M.grading
      (P := fun q c ↦ c ∈ TauCeti.signedSymPiece (hirschTower A h0 h1 k).M.grading q ∧
        TauCeti.SignedSym.liftDerivation (hirschColimDiff A h0 h1)
          (isHomogeneous_hirschColimDiff A h0 h1) (uzpow_one (-1))
          (hirschColimInMap A h0 h1 k c) =
          hirschColimInMap A h0 h1 k ((hirschTower A h0 h1 k).M.toCDGA.d c))
      ⟨SetLike.GradedOne.one_mem, by
        rw [map_one, TauCeti.SignedSym.liftDerivation_one]
        have h1' : (hirschTower A h0 h1 k).M.toCDGA.d 1 = 0 :=
          TauCeti.SignedSym.liftDerivation_one _ _
        rw [h1', map_zero]⟩
      (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hx, by
        rw [hirschColimInMap, TauCeti.SignedSym.gradedMap_apply,
          TauCeti.SignedSym.map_generator, TauCeti.SignedSym.liftDerivation_generator,
          hirschColimDiff_inStage A h0 h1 k x]
        change _ = hirschColimInMap A h0 h1 k
          (TauCeti.SignedSym.liftDerivation _ _ (uzpow_one (-1))
            (TauCeti.SignedSym.generator _ x))
        rw [TauCeti.SignedSym.liftDerivation_generator]⟩)
      (fun q _ u v hu hv ↦ ⟨SetLike.mul_mem_graded hu.1 hv.1, by
        have hmem : hirschColimInMap A h0 h1 k u ∈
            TauCeti.signedSymPiece (hirschColimGrading A h0 h1) q :=
          (hirschColimInMap A h0 h1 k).map_mem hu.1
        rw [map_mul,
          TauCeti.SignedSym.liftDerivation_mul (isHomogeneous_hirschColimDiff A h0 h1)
            (uzpow_one (-1)) hmem,
          (hirschTower A h0 h1 k).M.toCDGA.isDG.leibniz hu.1, Int.negOnePow_def, map_add, map_mul,
          Units.smul_def, Units.smul_def, map_zsmul, map_mul, hu.2, hv.2]⟩)
      (fun _ ↦ ⟨zero_mem _, by rw [map_zero, map_zero, map_zero, map_zero]⟩)
      (fun _ _ _ hu hv ↦ ⟨add_mem hu.1 hv.1, by simp only [map_add, hu.2, hv.2]⟩)
      (fun _ r _ hu ↦ ⟨Submodule.smul_mem _ r hu.1, by simp only [map_smul, hu.2]⟩)
      b.2).2
  | add _ _ hx hy => simp only [map_add, hx, hy]

private theorem isDGAlgebra_hirschColimDiff (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    TauCeti.IsDGAlgebra (TauCeti.signedSymPiece (hirschColimGrading A h0 h1))
      (TauCeti.SignedSym.liftDerivation (hirschColimDiff A h0 h1)
        (isHomogeneous_hirschColimDiff A h0 h1) (uzpow_one (-1))) := by
  rw [TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff]; intro x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of j w =>
    rw [← DirectSum.lof_eq_of K]
    dsimp only [hirschColimDiff]
    rw [DirectSum.toModule_lof]
    change TauCeti.SignedSym.liftDerivation (hirschColimDiff A h0 h1) _ (uzpow_one (-1))
      (hirschColimInMap A h0 h1 j (hirschNewDiff (hirschTower A h0 h1 j) w)) = 0
    rw [liftDerivation_hirschColimDiff_inMap, liftDerivation_hirschNewDiff, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

private theorem isMinimal_hirschColimDiff (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    TauCeti.SignedSym.IsMinimalDifferential (hirschColimGrading A h0 h1)
      (hirschColimDiff A h0 h1) := by
  rw [TauCeti.SignedSym.isMinimalDifferential_iff_linearRetract]
  intro x; refine ⟨?_, ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of j w =>
      rw [← DirectSum.lof_eq_of K]
      dsimp only [hirschColimDiff]
      rw [DirectSum.toModule_lof]
      change TauCeti.SignedSym.augmentation (hirschColimGrading A h0 h1)
        (hirschColimInMap A h0 h1 j (hirschNewDiff (hirschTower A h0 h1 j) w)) = 0
      rw [hirschColimInMap, TauCeti.SignedSym.gradedMap_apply,
        TauCeti.SignedSym.augmentation_map]
      exact ((TauCeti.SignedSym.mem_decomposableSubmodule_iff _).mp
        (hirschNewDiff_mem_decomposable (hirschTower A h0 h1 j) w)).1
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  · induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of j w =>
      rw [← DirectSum.lof_eq_of K]
      dsimp only [hirschColimDiff]
      rw [DirectSum.toModule_lof]
      change TauCeti.SignedSym.linearRetract (hirschColimGrading A h0 h1)
        (hirschColimInMap A h0 h1 j (hirschNewDiff (hirschTower A h0 h1 j) w)) = 0
      rw [hirschColimInMap, TauCeti.SignedSym.gradedMap_apply,
        TauCeti.SignedSym.linearRetract_map,
        ((TauCeti.SignedSym.mem_decomposableSubmodule_iff _).mp
          (hirschNewDiff_mem_decomposable (hirschTower A h0 h1 j) w)).2, map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

private abbrev hirschColimAlgebra (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) : MinimalSullivanAlgebra K where
  Gen := hirschColimGen A h0 h1
  grading := hirschColimGrading A h0 h1
  piece_nonpos _ hp := hirschColimGrading_piece_le_one A h0 h1 (by omega)
  δ := hirschColimDiff A h0 h1
  isHomogeneous_δ := isHomogeneous_hirschColimDiff A h0 h1
  isDG := isDGAlgebra_hirschColimDiff A h0 h1
  isMinimal := isMinimal_hirschColimDiff A h0 h1
  isNilpotent := isSullivanNilpotent_of_piece_le_one_eq_bot (hirschColimGrading A h0 h1)
    (fun _ hp ↦ hirschColimGrading_piece_le_one A h0 h1 hp)
    (isHomogeneous_hirschColimDiff A h0 h1) (isMinimal_hirschColimDiff A h0 h1)

private abbrev hirschColimInDG (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) :
    (hirschTower A h0 h1 k).M.toCDGA.Hom (hirschColimAlgebra A h0 h1).toCDGA where
  toGradedAlgHom := hirschColimInMap A h0 h1 k
  map_d' a := liftDerivation_hirschColimDiff_inMap A h0 h1 k a

private def hirschColimGenMap (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) : hirschColimGen A h0 h1 →ₗ[K] A.Carrier :=
  DirectSum.toModule K ℕ A.Carrier fun j ↦ hirschNewMap (hirschTower A h0 h1 j)

private theorem isHomogeneous_hirschColimGenMap (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    TauCeti.LinearMap.IsHomogeneous (hirschColimGenMap A h0 h1)
      (hirschColimGrading A h0 h1).piece A.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
    rw [add_zero]
    rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece] at hx
    exact TauCeti.InternalGrading.toModule_mem_of_mem_directSumPiece
      (fun j ↦ hirschNewGrading (hirschTower A h0 h1 j)) A.piece _
      (fun j _ hw ↦ by simpa using (isHomogeneous_hirschNewMap (hirschTower A h0 h1 j)).map_mem hw)
      hx

private theorem hirschColimGenMap_inStage (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ) (v : (hirschTower A h0 h1 k).M.Gen) :
    hirschColimGenMap A h0 h1 (hirschInStage A h0 h1 k v) =
      (hirschTower A h0 h1 k).hom
        (TauCeti.SignedSym.generator (hirschTower A h0 h1 k).M.grading v) := by
  induction k with
  | zero =>
    have hlhs : hirschInStage A h0 h1 0 v = 0 := rfl
    have hrhs : (hirschTower A h0 h1 0).hom
        (TauCeti.SignedSym.generator (hirschTower A h0 h1 0).M.grading v) = 0 := by
      have hv0 : v = 0 := @Subsingleton.elim (Empty →₀ K) inferInstance v 0
      rw [hv0, map_zero, map_zero]
    rw [hlhs, hrhs, map_zero]
  | succ k ih =>
    rcases v with ⟨v₁, w⟩
    let Gstep := hirschStepGrading (hirschTower A h0 h1 k)
    change hirschColimGenMap A h0 h1
        (hirschInStage A h0 h1 k v₁ +
          DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k w) =
      hirschStepHom (hirschTower A h0 h1 k) (TauCeti.SignedSym.generator Gstep (v₁, w))
    have hgen_split : TauCeti.SignedSym.generator Gstep (v₁, w) =
        hirschStepInl (hirschTower A h0 h1 k)
          (TauCeti.SignedSym.generator (hirschTower A h0 h1 k).M.grading v₁) +
          TauCeti.SignedSym.generator Gstep (0, w) := by
      change _ = TauCeti.SignedSym.inl _ _ (TauCeti.SignedSym.generator _ v₁) + _
      rw [TauCeti.SignedSym.inl_generator, ← map_add]; congr 1; ext <;> simp
    have hlof : hirschColimGenMap A h0 h1
        (DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) k w) =
        hirschNewMap (hirschTower A h0 h1 k) w := by
      dsimp only [hirschColimGenMap]; rw [DirectSum.toModule_lof]
    have hinl_hom : hirschStepHom (hirschTower A h0 h1 k)
        (hirschStepInl (hirschTower A h0 h1 k)
          (TauCeti.SignedSym.generator (hirschTower A h0 h1 k).M.grading v₁)) =
        (hirschTower A h0 h1 k).hom
          (TauCeti.SignedSym.generator (hirschTower A h0 h1 k).M.grading v₁) := by
      rw [← TauCeti.DGAlgHom.comp_apply, hirschStepHom_comp_inl]
    rw [map_add, hlof, ih v₁, hgen_split, map_add, hinl_hom, hirschStepHom_gen_inr]

private theorem hirschColimLift_inMap (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) (k : ℕ)
    (b : TauCeti.SignedSym (hirschTower A h0 h1 k).M.grading) :
    cdgaGradedLift (hirschColimGrading A h0 h1) A (hirschColimGenMap A h0 h1)
      (isHomogeneous_hirschColimGenMap A h0 h1) (hirschColimInMap A h0 h1 k b) =
      (hirschTower A h0 h1 k).hom b := by
  have hcomp : (cdgaGradedLift (hirschColimGrading A h0 h1) A (hirschColimGenMap A h0 h1)
      (isHomogeneous_hirschColimGenMap A h0 h1)).toAlgHom.comp
      (hirschColimInMap A h0 h1 k).toAlgHom =
      (hirschTower A h0 h1 k).hom.toGradedAlgHom.toAlgHom :=
    TauCeti.SignedSym.hom_ext (hirschTower A h0 h1 k).M.grading fun v ↦ by
      rw [AlgHom.comp_apply]
      change cdgaGradedLift _ A _ _
        (hirschColimInMap A h0 h1 k (TauCeti.SignedSym.generator _ v)) = _
      rw [hirschColimInMap, TauCeti.SignedSym.gradedMap_apply,
        TauCeti.SignedSym.map_generator, cdgaGradedLift_generator, hirschColimGenMap_inStage]
      rfl
  exact AlgHom.congr_fun hcomp b

private abbrev hirschColimHom (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A)
    (h1 : Subsingleton (cohomology A 1)) :
    (hirschColimAlgebra A h0 h1).toCDGA.Hom A :=
  cdgaDGLift (isDGAlgebra_hirschColimDiff A h0 h1) A (hirschColimGenMap A h0 h1)
    (isHomogeneous_hirschColimGenMap A h0 h1) fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | of j w =>
        have hlof1 : hirschColimGenMap A h0 h1 (DirectSum.of _ j w) =
            hirschNewMap (hirschTower A h0 h1 j) w := by
          rw [← DirectSum.lof_eq_of K]; dsimp only [hirschColimGenMap]
          rw [DirectSum.toModule_lof]
        have hlof2 : hirschColimDiff A h0 h1 (DirectSum.of _ j w) =
            hirschColimInMap A h0 h1 j (hirschNewDiff (hirschTower A h0 h1 j) w) := by
          rw [← DirectSum.lof_eq_of K]; dsimp only [hirschColimDiff]
          rw [DirectSum.toModule_lof]; rfl
        rw [hlof1, hlof2, hirschColimLift_inMap, d_hirschNewMap]
      | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **Existence of Minimal Sullivan Models** (Sullivan, 1977; Félix–Halperin–Thomas, *Rational
Homotopy Theory*, GTM 205, Proposition 12.2): every cochain CDGA `A` over a field `K` with
$H^0(A) \cong K$ and $H^1(A) = 0$ admits a minimal Sullivan model
$m : (\Lambda V, d) \xrightarrow{\sim} A$. -/
theorem exists_minimalSullivanModel_simplyConnected
    (A : CochainCDGA K) (h0 : IsUnitCohomologyZero A) (h1 : Subsingleton (cohomology A 1)) :
    ∃ M : MinimalSullivanAlgebra K, Nonempty (QuasiIso M.toCDGA A) := by
  refine ⟨hirschColimAlgebra A h0 h1, ⟨⟨hirschColimHom A h0 h1, fun n ↦ ?_⟩⟩⟩
  have hm_comp : (hirschColimHom A h0 h1).comp (hirschColimInDG A h0 h1 n) =
      (hirschTower A h0 h1 n).hom :=
    TauCeti.DGAlgHom.ext fun b ↦ by
      rw [TauCeti.DGAlgHom.comp_apply]; exact hirschColimLift_inMap A h0 h1 n b
  have hπ_ι : Function.LeftInverse (hirschColimProjMap A h0 h1 n) (hirschColimInDG A h0 h1 n) :=
    fun b ↦ by
      have hcomp : (hirschColimProjMap A h0 h1 n).toAlgHom.comp
          (hirschColimInMap A h0 h1 n).toAlgHom = AlgHom.id K _ :=
        TauCeti.SignedSym.hom_ext (hirschTower A h0 h1 n).M.grading fun v ↦ by
          rw [AlgHom.comp_apply, AlgHom.id_apply]
          change hirschColimProjMap A h0 h1 n
            (hirschColimInMap A h0 h1 n (TauCeti.SignedSym.generator _ v)) = _
          rw [hirschColimInMap, hirschColimProjMap, TauCeti.SignedSym.gradedMap_apply,
            TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.map_generator,
            TauCeti.SignedSym.map_generator, hirschProjStage_inStage]
      exact AlgHom.congr_fun hcomp b
  have hin_proj_le : ∀ ⦃q : ℤ⦄, q ≤ (n : ℤ) + 1 →
      ∀ x ∈ (hirschColimGrading A h0 h1).piece q,
        hirschInStage A h0 h1 n (hirschProjStage A h0 h1 n x) = x := by
    intro q hqn x hx
    rw [hirschColimGrading, TauCeti.InternalGrading.directSum_piece,
      TauCeti.InternalGrading.mem_directSumPiece_iff] at hx
    have hsupp : ∀ j : ℕ, n ≤ j → x j = 0 := fun j hnj ↦
      eq_zero_of_mem_bot
        (hirschNewGrading_piece_eq_bot (hirschTower A h0 h1 j) (by omega)) (hx j)
    have hrec : ∀ (m : ℕ) (y : hirschColimGen A h0 h1), (∀ j : ℕ, m ≤ j → y j = 0) →
        hirschInStage A h0 h1 m (hirschProjStage A h0 h1 m y) = y := fun m ↦ by
      induction m with
      | zero => intro y h0'; exact DFinsupp.ext fun j ↦ by simp [h0' j (Nat.zero_le j)]
      | succ m ihm =>
        intro y hm'
        change hirschInStage A h0 h1 m (hirschProjStage A h0 h1 m y) +
          DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m (y m) = y
        let y' := y - DirectSum.lof K ℕ (fun j ↦ hirschNewGen (hirschTower A h0 h1 j)) m (y m)
        have hy'_zero : ∀ j : ℕ, m ≤ j → y' j = 0 := fun j hmj ↦ by
          rcases eq_or_lt_of_le hmj with rfl | hlt
          · simp [y']
          · simp [y', hm' j (by omega), DirectSum.lof_eq_of,
              DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_gt hlt)]
        have hproj_eq : hirschProjStage A h0 h1 m y = hirschProjStage A h0 h1 m y' := by
          simp [y', map_sub, hirschProjStage_lof_eq_zero A h0 h1 le_rfl (y m)]
        rw [hproj_eq, ihm y' hy'_zero]; simp [y']
    exact hrec n x hsupp
  have hbij_ι : Function.Bijective (cohomologyLinearMap (hirschColimInDG A h0 h1 n) n) := by
    refine cohomologyLinearMap_bijective_of_surj_le (hirschColimInDG A h0 h1 n) hπ_ι.injective n
      fun q hqn w hw ↦
        ⟨hirschColimProjMap A h0 h1 n w, (hirschColimProjMap A h0 h1 n).map_mem hw, ?_⟩
    have hcomp_map : hirschColimInDG A h0 h1 n (hirschColimProjMap A h0 h1 n w) =
        TauCeti.SignedSym.gradedMap (hirschColimGrading A h0 h1) (hirschColimGrading A h0 h1)
          ((hirschInStage A h0 h1 n).comp (hirschProjStage A h0 h1 n))
          ((isHomogeneous_hirschInStage A h0 h1 n).comp
            (isHomogeneous_hirschProjStage A h0 h1 n)) w := by
      have hc : (hirschColimInMap A h0 h1 n).toAlgHom.comp
          (hirschColimProjMap A h0 h1 n).toAlgHom =
          (TauCeti.SignedSym.gradedMap (hirschColimGrading A h0 h1) (hirschColimGrading A h0 h1)
            ((hirschInStage A h0 h1 n).comp (hirschProjStage A h0 h1 n))
            ((isHomogeneous_hirschInStage A h0 h1 n).comp
              (isHomogeneous_hirschProjStage A h0 h1 n))).toAlgHom :=
        TauCeti.SignedSym.hom_ext (hirschColimGrading A h0 h1) fun x ↦ by
          rw [AlgHom.comp_apply]
          change hirschColimInMap A h0 h1 n
            (hirschColimProjMap A h0 h1 n (TauCeti.SignedSym.generator _ x)) =
            TauCeti.SignedSym.gradedMap _ _ _ _ (TauCeti.SignedSym.generator _ x)
          rw [hirschColimInMap, hirschColimProjMap, TauCeti.SignedSym.gradedMap_apply,
            TauCeti.SignedSym.gradedMap_apply, TauCeti.SignedSym.gradedMap_apply,
            TauCeti.SignedSym.map_generator, TauCeti.SignedSym.map_generator,
            TauCeti.SignedSym.map_generator, LinearMap.comp_apply]
      exact AlgHom.congr_fun hc w
    rw [hcomp_map]
    exact gradedMap_eq_self_of_le (hirschColimGrading A h0 h1)
      (hirschColimAlgebra A h0 h1).piece_nonpos
      ((isHomogeneous_hirschInStage A h0 h1 n).comp (isHomogeneous_hirschProjStage A h0 h1 n))
      ((n : ℤ) + 1) hin_proj_le (by omega) hw
  have hcomp_coh : cohomologyLinearMap (hirschTower A h0 h1 n).hom n =
      (cohomologyLinearMap (hirschColimHom A h0 h1) n).comp
        (cohomologyLinearMap (hirschColimInDG A h0 h1 n) n) := by
    rw [← hm_comp, cohomologyLinearMap_comp]
  have heq : Function.Bijective
      ((cohomologyLinearMap (hirschColimHom A h0 h1) n) ∘
        (cohomologyLinearMap (hirschColimInDG A h0 h1 n) n)) := by
    rw [← LinearMap.coe_comp, ← hcomp_coh]; exact (hirschTower A h0 h1 n).bij_le n (by omega)
  exact (Function.Bijective.of_comp_iff _ hbij_ι).mp heq

end HirschTower

end RationalHomotopy
