module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.UnramifiedCocyclePurity
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.OrdinaryCrystallineSelmer
public import PaperLib.NumberTheory.GaloisWeilSelmer.BlochKatoSubspaces
public import PaperLib.NumberTheory.Selmer.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Multi-Place Exact-Category Crystalline Selmer Non-Vanishing, Rank Bounds, and Bloch–Kato Bridge

This module assembles local unramified purity at places `v ∈ V_ur` with the exact-category
crystalline / Fontaine–Laffaille local realization theorem (`OrdinaryCrystallineSelmer`) at
`p`-adic places `v ∈ V_p` into end-to-end global Ribet–Bellaïche–Chenevier non-vanishing and rank
lower bounds (Bellaïche–Chenevier Theorem 1.5.6 & Lemma 1.5.8), and bridges `categorySelmerH1` to
`PadicHodge.BlochKatoComparisonTriple.h1f` / `h1g`, strictly under standard Lean axioms.

## Main declarations

* `gmaCrystallineHloc`, `gmaCrystallinePullback`, `gmaCrystallineLoc`,
  `gmaCrystallineSelmerStructure`: multi-place localization and Selmer structure combining
  `unramifiedH1` at `V_ur` and `categorySelmerH1 (C_p v)` at `V_p`.
* `gmaCrystallinePullback_gmaCocycleClass`: pullback compatibility of global and local GMA
  extension classes.
* `ribet_bellaicheChenevier_crystalline_selmer_rank_ge`,
  `ribet_bellaicheChenevier_crystalline_selmer_nonvanishing`: global rank lower bound
  `dim_k (B ⧸ J) ≤ dim_k H¹_S` and unconditional non-vanishing `H¹_S ≠ ⊥`.
* `categorySelmerH1_to_blochKatoComparisonTriple`: bridge from `categorySelmerH1` to
  `PadicHodge.BlochKatoComparisonTriple.h1f` and `h1g`.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory GaloisDeformation PadicHodge

private lemma gmaCocycle_pullback_mem_unramifiedH1_k
    {R K k G D I_grp : Type*} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
    [Group G] [Group D] [Group I_grp]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (δ : D →* G) (ι : I_grp →* D)
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] k)
    (hUR : ∀ (σ : I_grp) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ (ι σ)) : blockGMA d₁ d₂ B C hBC) i j = 0) :
    cohomPullbackLinearMap k δ _ (gmaCocycleClass k hinj hI hIk ρ φ) ∈ unramifiedH1 k ι _ := by
  rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
    mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun σ ↦ PullbackAction.ext ?_⟩
  rw [PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero, smul_zero,
    sub_self]
  change ((cocyclePullbackLinearMap k ι _
    (cocyclePullbackLinearMap k δ _
      ⟨gmaCocycle hinj hI hIk ρ φ, isOneCocycle_gmaCocycle hinj hI hIk ρ φ⟩)).1 σ).val = 0
  rw [cocyclePullbackLinearMap_def, cocyclePullbackLinearMap_def]
  apply PullbackAction.ext; apply BlockGMAAdjoint.ext
  rw [PullbackAction.val_zero, toMatrix_gmaCocycle, BlockGMAAdjoint.toMatrix_zero]
  ext i j
  simp [matMulRight_apply, hUR σ]

private lemma gmaCocycleClass_smul_k
    {R K k G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (c : k) (φ : B →ₗ[R] k) :
    gmaCocycleClass k hinj hI hIk ρ (c • φ) = c • gmaCocycleClass k hinj hI hIk ρ φ := by
  rw [gmaCocycleClass_apply, gmaCocycleClass_apply, smul_firstCohomologyMk]
  congr 1; apply Subtype.ext; funext g
  apply BlockGMAAdjoint.ext
  change (gmaCocycle hinj hI hIk ρ (c • φ) g).toMatrix = (c • gmaCocycle hinj hI hIk ρ φ g).toMatrix
  rw [BlockGMAAdjoint.toMatrix_smul, toMatrix_gmaCocycle, toMatrix_gmaCocycle]
  ext i j
  simp only [matMulRight_apply, Matrix.map_apply, LinearMap.smul_apply, Matrix.smul_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ c _

/-- Local cohomology target for unramified + exact-category crystalline places. -/
@[expose] def gmaCrystallineHloc.{u} {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [Field k] [Algebra R k] [Group G] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    {V_ur V_p : Type u}
    {D_ur : V_ur → Type u} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_p : V_p → Type u} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v : V_ur ⊕ V_p) : Type u :=
  match v with
  | .inl v_ur =>
    FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k))
  | .inr v_p =>
    FirstCohomology (D_p v_p)
      (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)))
        (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p))) k)

noncomputable instance instAddCommMonoidGmaCrystallineHloc.{u} {R K k G d₁ d₂ : Type u}
    [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k] [Group G]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    {hinj : Function.Injective (algebraMap R K)}
    {I : Ideal R} {hI : reducibilityIdeal B C ≤ I} {hIk : ∀ r ∈ I, algebraMap R k r = 0}
    {ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ}
    {V_ur V_p : Type u}
    {D_ur : V_ur → Type u} [∀ v, Group (D_ur v)] {δ_ur : ∀ v, D_ur v →* G}
    {D_p : V_p → Type u} [∀ v, Group (D_p v)] {δ_p : ∀ v, D_p v →* G}
    (v : V_ur ⊕ V_p) :
    AddCommMonoid (gmaCrystallineHloc hinj hI hIk ρ δ_ur δ_p v) :=
  match v with
  | .inl v_ur =>
    inferInstanceAs (AddCommMonoid (FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k))))
  | .inr v_p =>
    inferInstanceAs (AddCommMonoid (FirstCohomology (D_p v_p)
      (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)))
        (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p))) k)))

noncomputable instance instModuleGmaCrystallineHloc.{u} {R K k G d₁ d₂ : Type u}
    [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k] [Group G]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    {hinj : Function.Injective (algebraMap R K)}
    {I : Ideal R} {hI : reducibilityIdeal B C ≤ I} {hIk : ∀ r ∈ I, algebraMap R k r = 0}
    {ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ}
    {V_ur V_p : Type u}
    {D_ur : V_ur → Type u} [∀ v, Group (D_ur v)] {δ_ur : ∀ v, D_ur v →* G}
    {D_p : V_p → Type u} [∀ v, Group (D_p v)] {δ_p : ∀ v, D_p v →* G}
    (v : V_ur ⊕ V_p) :
    Module k (gmaCrystallineHloc hinj hI hIk ρ δ_ur δ_p v) :=
  match v with
  | .inl v_ur =>
    inferInstanceAs (Module k (FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k))))
  | .inr v_p =>
    inferInstanceAs (Module k (FirstCohomology (D_p v_p)
      (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)))
        (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p))) k)))

section MultiPlaceCrystalline
universe u
variable {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
  [Group G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
  (hinj : Function.Injective (algebraMap R K))
  {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
  (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
  {V_ur V_p : Type u}
  {D_ur : V_ur → Type u} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
  {I_ur : V_ur → Type u} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
  {D_p : V_p → Type u} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)

private lemma blockGMADiagLeftRep_comp_val (v_p : V_p) (d : D_p v_p) :
    (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)) d : Matrix d₁ d₁ k) =
      (blockGMADiagLeftRep (S := k) hinj hI hIk ρ (δ_p v_p d) : Matrix d₁ d₁ k) := by
  ext i j
  simp [coe_blockGMADiagLeftRep]

private lemma blockGMADiagRightRep_comp (v_p : V_p) (d : D_p v_p) :
    blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)) d =
      blockGMADiagRightRep (S := k) hinj hI hIk ρ (δ_p v_p d) := by
  apply Units.ext; ext i j
  simp [coe_blockGMADiagRightRep]

/-- Pullback of `1`-cocycles on `BlockGMAAdjoint` from `G` to `D_p v` (preserving `BlockGMAAdjoint`
as the coefficient carrier so `categorySelmerH1` applies directly). -/
noncomputable def gmaCrystallinePullback (v_p : V_p) :
    FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k) →ₗ[k]
      FirstCohomology (D_p v_p)
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)))
          (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p))) k) :=
  let e : PullbackAction (δ_p v_p)
      (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k) →ₗ[k]
      BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p)))
        (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v_p))) k :=
    { toFun := fun x ↦ ⟨x.val.toMatrix⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (cohomMapLinearMap k (D_p v_p) e (fun d x ↦ by
    apply BlockGMAAdjoint.ext
    rw [BlockGMAAdjoint.toMatrix_smul_group]
    change (d • x).val.toMatrix = _
    rw [PullbackAction.val_smul_group, BlockGMAAdjoint.toMatrix_smul_group,
      blockGMADiagLeftRep_comp_val, blockGMADiagRightRep_comp]
    rfl)).comp (cohomPullbackLinearMap k (δ_p v_p) _)

/-- Local restriction maps for unramified + exact-category crystalline places. -/
noncomputable def gmaCrystallineLoc (v : V_ur ⊕ V_p) :
    FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k) →ₗ[k]
      gmaCrystallineHloc hinj hI hIk ρ δ_ur δ_p v :=
  match v with
  | .inl v_ur => cohomPullbackLinearMap k (δ_ur v_ur) _
  | .inr v_p => gmaCrystallinePullback hinj hI hIk ρ δ_p v_p

@[simp] theorem gmaCrystallineLoc_inl (v_ur : V_ur) :
    gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p (Sum.inl v_ur) =
      cohomPullbackLinearMap k (δ_ur v_ur) _ := by rfl

@[simp] theorem gmaCrystallineLoc_inr (v_p : V_p) :
    gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p (Sum.inr v_p) =
      gmaCrystallinePullback hinj hI hIk ρ δ_p v_p := by rfl

/-- Unified Selmer structure imposing `unramifiedH1` at `V_ur` and `categorySelmerH1 (C_p v)`
at every `p`-adic place `v : V_p`. -/
noncomputable def gmaCrystallineSelmerStructure
    (C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v))
    (h₁ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (h₂ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v))))) :
    LinearSelmerStructure k (gmaCrystallineHloc hinj hI hIk ρ δ_ur δ_p) where
  localCond
  | .inl v_ur => unramifiedH1 k (ι_ur v_ur) _
  | .inr v_p => categorySelmerH1 (C_p v_p) _ _ (h₁ v_p) (h₂ v_p)

@[simp] theorem gmaCrystallineSelmerStructure_localCond_inl
    (C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v))
    (h₁ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (h₂ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (v_ur : V_ur) :
    (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂).localCond
        (Sum.inl v_ur) =
      unramifiedH1 k (ι_ur v_ur) _ := by rfl

@[simp] theorem gmaCrystallineSelmerStructure_localCond_inr
    (C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v))
    (h₁ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (h₂ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (v_p : V_p) :
    (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂).localCond
        (Sum.inr v_p) =
      categorySelmerH1 (C_p v_p) _ _ (h₁ v_p) (h₂ v_p) := by rfl

/-- Pulling back a global GMA extension class via `gmaCrystallinePullback` yields the local GMA
extension class attached to `ρ ∘ δ_p v_p`. -/
theorem gmaCrystallinePullback_gmaCocycleClass (v_p : V_p) (φ : B →ₗ[R] k) :
    gmaCrystallinePullback hinj hI hIk ρ δ_p v_p (gmaCocycleClass (S := k) k hinj hI hIk ρ φ) =
      gmaCocycleClass (S := k) k hinj hI hIk (ρ.comp (δ_p v_p)) φ := by
  rw [gmaCrystallinePullback, LinearMap.comp_apply, gmaCocycleClass_apply,
    cohomPullbackLinearMap_apply_firstCohomologyMk, cohomMapLinearMap_apply_mk,
    gmaCocycleClass_apply, firstCohomologyLinearMk_apply]
  congr 1
  apply Subtype.ext
  funext d
  apply BlockGMAAdjoint.ext
  rw [cocycleMapLinearMap_apply]
  change ((cocyclePullbackLinearMap k (δ_p v_p) _
    ⟨gmaCocycle hinj hI hIk ρ φ, isOneCocycle_gmaCocycle hinj hI hIk ρ φ⟩).1 d).val.toMatrix =
    (gmaCocycle hinj hI hIk (ρ.comp (δ_p v_p)) φ d).toMatrix
  rw [cocyclePullbackLinearMap_def, toMatrix_gmaCocycle, toMatrix_gmaCocycle,
    blockGMADiagRightRep_comp]
  rfl

/-- **Bellaïche–Chenevier Theorem 1.5.6 & Lemma 1.5.8 (Crystalline / Exact-Category Selmer Rank
Bound)**: if `R[G] → A` is surjective, the GMA is unramified at `V_ur`, and at every `p`-adic
place `v : V_p` the ambient quotient representation `GMAQuotientRep (ρ ∘ δ_p v) (B ⧸ J) J.mkQ`
lies in the closed exact category `C_p v`, then `Module.finrank k (B ⧸ J) ≤ Module.finrank k H¹_S`.
-/
theorem ribet_bellaicheChenevier_crystalline_selmer_rank_ge
    [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    (C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v))
    (h₁ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (h₂ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (hQ : ∀ v : V_p,
      (C_p v).mem (GMAQuotientRep hinj hI hIk (ρ.comp (δ_p v)) (B ⧸ J) J.mkQ))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0)
    [FiniteDimensional k
      (selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
        (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂))] :
    Module.finrank k (B ⧸ J) ≤
      Module.finrank k
        (selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
          (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂)) := by
  let pull : ((B ⧸ J) →ₗ[k] k) →ₗ[k] (B →ₗ[R] k) :=
    { toFun := fun ψ ↦ (ψ.restrictScalars R).comp J.mkQ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpull_inj : Function.Injective pull := fun ψ₁ ψ₂ h ↦ by
    ext q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J q
    exact LinearMap.congr_fun h b
  have hmem : ∀ (ψ : (B ⧸ J) →ₗ[k] k) (v : V_ur ⊕ V_p),
      gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p v
          (gmaCocycleClass (S := k) k hinj hI hIk ρ (pull ψ)) ∈
        (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂).localCond v := by
    intro ψ v
    rcases v with v_ur | v_p
    · exact gmaCocycle_pullback_mem_unramifiedH1_k (δ_ur v_ur) (ι_ur v_ur)
        hinj hI hIk ρ (pull ψ) (hur v_ur)
    · change gmaCrystallinePullback hinj hI hIk ρ δ_p v_p
          (gmaCocycleClass (S := k) k hinj hI hIk ρ (pull ψ)) ∈
        categorySelmerH1 (C_p v_p) _ _ (h₁ v_p) (h₂ v_p)
      rw [gmaCrystallinePullback_gmaCocycleClass]
      exact gmaCocycleClass_mem_categorySelmerH1 (C_p v_p) hinj hI hIk (ρ.comp (δ_p v_p))
        (h₁ v_p) (h₂ v_p) J.mkQ (hQ v_p) (pull ψ) ψ fun _ ↦ rfl
  let f : ((B ⧸ J) →ₗ[k] k) →ₗ[k]
      selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
        (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂) :=
    { toFun := fun ψ ↦
        ⟨gmaCocycleClass (S := k) k hinj hI hIk ρ (pull ψ),
          mem_selmerModule_iff.mpr (hmem ψ)⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (by dsimp only; rw [map_add, map_add]; rfl)
      map_smul' := fun c ψ ↦ Subtype.ext (by
        dsimp only; rw [map_smul, gmaCocycleClass_smul_k]; rfl) }
  have hf_inj : Function.Injective f := fun ψ₁ ψ₂ h ↦
    hpull_inj (gmaCocycleClass_injective hinj hI hIk ρ hsurj (congrArg Subtype.val h))
  calc Module.finrank k (B ⧸ J)
      = Module.finrank k (Module.Dual k (B ⧸ J)) := (Subspace.dual_finrank_eq).symm
    _ ≤ Module.finrank k
        (selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
          (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂)) :=
        LinearMap.finrank_le_finrank_of_injective hf_inj

/-- **Bellaïche–Chenevier Theorem 1.5.6 (Crystalline / Exact-Category Non-Vanishing)**: without
requiring finite-dimensionality, if `B ⧸ J` is nontrivial over `k`, the GMA is unramified at
`V_ur`, and `GMAQuotientRep (ρ ∘ δ_p v) (B ⧸ J) J.mkQ ∈ C_p v` at every `v : V_p`, then
`H¹_S(G, Ad(ρ₁, ρ₂; k)) ≠ ⊥`. -/
theorem ribet_bellaicheChenevier_crystalline_selmer_nonvanishing
    [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)] [Nontrivial (B ⧸ J)]
    (C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v))
    (h₁ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (h₂ : ∀ v : V_p,
      (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))))
    (hQ : ∀ v : V_p,
      (C_p v).mem (GMAQuotientRep hinj hI hIk (ρ.comp (δ_p v)) (B ⧸ J) J.mkQ))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0) :
    selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
      (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂) ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : B ⧸ J)
  let b := Module.Basis.ofVectorSpace k (B ⧸ J)
  have hcoord : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (b.repr.injective (by ext i; simp [hall i]))
  obtain ⟨i, hi⟩ := hcoord
  let ψ : (B ⧸ J) →ₗ[k] k := b.coord i
  let φ : B →ₗ[R] k := (ψ.restrictScalars R).comp J.mkQ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective J x
    have h1 : ψ x = 0 := by rw [← hu]; exact LinearMap.congr_fun h0 u
    exact hi h1
  have hmem : gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈
      selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
        (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁ h₂) := by
    rw [mem_selmerModule_iff]
    intro v
    rcases v with v_ur | v_p
    · exact gmaCocycle_pullback_mem_unramifiedH1_k (δ_ur v_ur) (ι_ur v_ur)
        hinj hI hIk ρ φ (hur v_ur)
    · change gmaCrystallinePullback hinj hI hIk ρ δ_p v_p
          (gmaCocycleClass (S := k) k hinj hI hIk ρ φ) ∈
        categorySelmerH1 (C_p v_p) _ _ (h₁ v_p) (h₂ v_p)
      rw [gmaCrystallinePullback_gmaCocycleClass]
      exact gmaCocycleClass_mem_categorySelmerH1 (C_p v_p) hinj hI hIk (ρ.comp (δ_p v_p))
        (h₁ v_p) (h₂ v_p) J.mkQ (hQ v_p) φ ψ fun _ ↦ rfl
  intro hbot
  have hzero : gmaCocycleClass (S := k) k hinj hI hIk ρ φ = 0 :=
    (Submodule.mem_bot k).mp (hbot ▸ hmem)
  exact hφ_ne (gmaCocycleClass_injective hinj hI hIk ρ hsurj (by rw [hzero, map_zero]))

end MultiPlaceCrystalline

section BlochKatoBridge
universe u
variable {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
  [Group G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- **Bloch–Kato Comparison Bridge**: if a `PadicHodge.BlochKatoComparisonTriple` on
`H¹(G, BlockGMAAdjoint ρ₁ ρ₂ k)` satisfies `categorySelmerH1 C_cat ρ₁ ρ₂ ≤ T.h1f`, then every GMA
extension class realized by `GMAQuotientRep hinj hI hIk ρ Q π ∈ C_cat` lies in `T.h1f` and `T.h1g`.
-/
theorem categorySelmerH1_to_blochKatoComparisonTriple
    (C_cat : ExactRepCategory.{u} k G)
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (h₁ : C_cat.mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)))
    (h₂ : C_cat.mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk ρ)))
    {H1e H1cris : Type*} {ι : Type*} {H1dR : ι → Type*}
    [AddCommMonoid H1e] [Module k H1e] [AddCommMonoid H1cris] [Module k H1cris]
    [∀ i, AddCommMonoid (H1dR i)] [∀ i, Module k (H1dR i)]
    (T : BlochKatoComparisonTriple k
      (FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k))
      H1e H1cris H1dR)
    (hcomp : categorySelmerH1 C_cat (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
      (blockGMADiagRightRep (S := k) hinj hI hIk ρ) h₁ h₂ ≤ T.h1f)
    {Q : Type u} [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q]
    (π : B →ₗ[R] Q) (hQ : C_cat.mem (GMAQuotientRep hinj hI hIk ρ Q π))
    (φ : B →ₗ[R] k) (ψ : Q →ₗ[k] k) (hfac : ∀ b : B, φ b = ψ (π b)) :
    gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈ T.h1f ∧
      gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈ T.h1g := by
  have hmem := hcomp (gmaCocycleClass_mem_categorySelmerH1 C_cat hinj hI hIk ρ h₁ h₂ π hQ φ ψ hfac)
  exact ⟨hmem, T.h1f_le_h1g hmem⟩
end BlochKatoBridge

end NumberTheory.CrystallineGMASelmerFitting
