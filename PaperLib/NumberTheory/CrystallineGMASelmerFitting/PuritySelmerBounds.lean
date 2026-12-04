module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.UnramifiedCocyclePurity
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.OrdinaryFiltrationSelmer
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.SelmerFittingBound

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# End-to-End Multi-Place Ordinary Local Purity and Selmer Rank / Fitting Lower Bounds

This entry module assembles local unramified purity at places `v ∉ Σ`, tame weight-purity at bad
places `v ∈ Σ \ {p}`, and Greenberg ordinary purity at `p`-adic places `v ∣ p` for
Bellaïche–Chenevier generalized matrix algebra (GMA) extension classes into end-to-end global
Selmer rank, discrete-valuation-ring Fitting-ideal, and Iwasawa characteristic-ideal lower bounds
(Ribet, Bellaïche–Chenevier, Skinner–Urban, Hsieh), strictly under standard Lean axioms.
Exact-category crystalline multi-place Selmer bounds live in
`PaperLib.NumberTheory.CrystallineGMASelmerFitting.CrystallineSelmerBounds`, and concrete
arithmetic non-vacuity witnesses live in
`PaperLib.NumberTheory.CrystallineGMASelmerFitting.SemidirectGMAWitness`.

## Main declarations

1. **Multi-place local purity and global Ribet–Bellaïche–Chenevier ordinary Selmer rank bounds**:
   * `MultiPlaceIdx`, `TameQRatioDisjoint`, `gmaMultiPlaceHloc`, `gmaMultiPlaceLoc`,
     `gmaOrdinarySelmerStructure`: unified multi-place localization and Greenberg ordinary Selmer
     structure across unramified places `v ∉ Σ`, tame monodromy-controlled bad places
     `v ∈ Σ \ {p}`, and `p`-adic ordinary places `v ∣ p`.
   * `gmaCocycleClass_mem_gmaOrdinarySelmerStructure`, `algebraMap_residueField_eq_zero_of_mem`,
     `ribet_bellaicheChenevier_ordinary_selmer_nonvanishing`,
     `ribet_bellaicheChenevier_ordinary_selmer_rank_ge`: global non-vanishing and rank lower
     bounds under multi-place ordinary purity.
2. **End-to-end DVR Fitting-ideal and Iwasawa characteristic-ideal lower bounds**:
   * `skinnerUrban_dvr_fitting_and_card_lower_bound`: Fitting ideal `Fitt₀(X_S) ≤ (ϖ^m)` and
     cardinality bound `#(𝒪 / ϖ^m) ≤ #Sel_S` from multi-place GMA local purity.
   * `skinnerUrban_hsieh_iwasawa_charIdeal_divisibility`: height-one prime-by-prime Iwasawa
     divisibility `char_Λ(X_S) ≤ (L_Eis)` and `Fitt₀(X_S) ≤ (L_Eis)` over any Noetherian UFD `Λ`.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory GaloisDeformation IsLocalRing

/-! ### Section 1: Multi-Place Local Purity and Ribet–Bellaïche–Chenevier Selmer Rank Bounds -/

/-- Partitioned index type for the three classes of local places: unramified places `v ∉ Σ`,
bad tame places `v ∈ Σ \ {p}`, and `p`-adic places `v ∣ p`. -/
abbrev MultiPlaceIdx (V_ur V_tame V_p : Type*) := (V_ur ⊕ V_tame) ⊕ V_p

/-- Tame Frobenius–inertia `q`-ratio disjointness hypothesis for a GMA cocycle `φ` at a bad place
`v` with decomposition map `δ : D →* G` and inertia map `ι : I_grp →* D`. -/
def TameQRatioDisjoint {R K S G D I_grp : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G] [Group D] [Group I_grp]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    {M : Type*} [AddCommGroup M] [Module S M] [Module R M]
    (δ : D →* G) (ι : I_grp →* D) (φ : B →ₗ[R] M) : Prop :=
  ∃ (Φ : D) (q : S) (t : I_grp → S)
    (N : BlockGMAAdjoint ((blockGMADiagLeftRep hinj hI hIS ρ).comp δ)
      ((blockGMADiagRightRep hinj hI hIS ρ).comp δ) M)
    (σ σ' : I_grp),
    (∀ τ : I_grp, (blockGMADiagLeftRep hinj hI hIS ρ) (δ (ι τ)) = 1) ∧
    (∀ τ : I_grp, (blockGMADiagRightRep hinj hI hIS ρ) (δ (ι τ)) = 1) ∧
    (∀ τ : I_grp, (gmaCocycle hinj hI hIS ρ φ (δ (ι τ))).toMatrix = (t τ • N).toMatrix) ∧
    Φ * ι σ * Φ⁻¹ = ι σ' ∧
    t σ' = q * t σ ∧
    Function.Injective (fun m : M ↦ t σ • m) ∧
    Function.Injective
      (frobTwistedIntertwiner (ρ₁ := (blockGMADiagLeftRep hinj hI hIS ρ).comp δ)
        (ρ₂ := (blockGMADiagRightRep hinj hI hIS ρ).comp δ) (M := M)
        ((blockGMADiagLeftRep hinj hI hIS ρ) (δ Φ))
        ((blockGMADiagRightRep hinj hI hIS ρ) (δ Φ)) q)

/-- Existential characterization of `TameQRatioDisjoint`. -/
theorem tameQRatioDisjoint_iff {R K S G D I_grp : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G] [Group D] [Group I_grp]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    {M : Type*} [AddCommGroup M] [Module S M] [Module R M]
    (δ : D →* G) (ι : I_grp →* D) (φ : B →ₗ[R] M) :
    TameQRatioDisjoint hinj hI hIS ρ δ ι φ ↔
      ∃ (Φ : D) (q : S) (t : I_grp → S)
        (N : BlockGMAAdjoint ((blockGMADiagLeftRep hinj hI hIS ρ).comp δ)
          ((blockGMADiagRightRep hinj hI hIS ρ).comp δ) M)
        (σ σ' : I_grp),
        (∀ τ : I_grp, (blockGMADiagLeftRep hinj hI hIS ρ) (δ (ι τ)) = 1) ∧
        (∀ τ : I_grp, (blockGMADiagRightRep hinj hI hIS ρ) (δ (ι τ)) = 1) ∧
        (∀ τ : I_grp, (gmaCocycle hinj hI hIS ρ φ (δ (ι τ))).toMatrix = (t τ • N).toMatrix) ∧
        Φ * ι σ * Φ⁻¹ = ι σ' ∧
        t σ' = q * t σ ∧
        Function.Injective (fun m : M ↦ t σ • m) ∧
        Function.Injective
          (frobTwistedIntertwiner (ρ₁ := (blockGMADiagLeftRep hinj hI hIS ρ).comp δ)
            (ρ₂ := (blockGMADiagRightRep hinj hI hIS ρ).comp δ) (M := M)
            ((blockGMADiagLeftRep hinj hI hIS ρ) (δ Φ))
            ((blockGMADiagRightRep hinj hI hIS ρ) (δ Φ)) q) := by
  rfl

private lemma gmaCocycleClass_pullback_mem_unramifiedH1_S
    {R K S G D I_grp : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
    [Group G] [Group D] [Group I_grp]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (δ : D →* G) (ι : I_grp →* D)
    (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M)
    (hUR : ∀ (σ : I_grp) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ (ι σ)) : blockGMA d₁ d₂ B C hBC) i j = 0) :
    cohomPullbackLinearMap S δ _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈ unramifiedH1 S ι _ := by
  rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
    mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun σ ↦ PullbackAction.ext ?_⟩
  rw [PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero, smul_zero,
    sub_self]
  change ((cocyclePullbackLinearMap S ι _
    (cocyclePullbackLinearMap S δ _
      ⟨gmaCocycle hinj hI hIS ρ φ, isOneCocycle_gmaCocycle hinj hI hIS ρ φ⟩)).1 σ).val = 0
  rw [cocyclePullbackLinearMap_def, cocyclePullbackLinearMap_def]
  apply PullbackAction.ext; apply BlockGMAAdjoint.ext
  rw [PullbackAction.val_zero, toMatrix_gmaCocycle, BlockGMAAdjoint.toMatrix_zero]
  ext i j
  simp [matMulRight_apply, hUR σ]

section MultiPlaceOrdinary
universe u_D

/-- Local cohomology target `H¹(D_v, δ_v* Ad(ρ₁, ρ₂; M))` indexed by `MultiPlaceIdx`. -/
@[expose] def gmaMultiPlaceHloc {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v : MultiPlaceIdx V_ur V_tame V_p) : Type _ :=
  match v with
  | .inl (.inl v_ur) =>
    FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))
  | .inl (.inr v_tm) =>
    FirstCohomology (D_tame v_tm)
      (PullbackAction (δ_tame v_tm)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))
  | .inr v_p =>
    FirstCohomology (D_p v_p)
      (PullbackAction (δ_p v_p)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))

noncomputable instance instAddCommMonoidGmaMultiPlaceHloc {R K S G : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    {hinj : Function.Injective (algebraMap R K)}
    {I : Ideal R} {hI : reducibilityIdeal B C ≤ I} {hIS : ∀ r ∈ I, algebraMap R S r = 0}
    {ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ}
    {M : Type*} [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] {δ_ur : ∀ v, D_ur v →* G}
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] {δ_tame : ∀ v, D_tame v →* G}
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] {δ_p : ∀ v, D_p v →* G}
    (v : MultiPlaceIdx V_ur V_tame V_p) :
    AddCommMonoid (gmaMultiPlaceHloc hinj hI hIS ρ M δ_ur δ_tame δ_p v) :=
  match v with
  | .inl (.inl v_ur) =>
    inferInstanceAs (AddCommMonoid (FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))
  | .inl (.inr v_tm) =>
    inferInstanceAs (AddCommMonoid (FirstCohomology (D_tame v_tm)
      (PullbackAction (δ_tame v_tm)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))
  | .inr v_p =>
    inferInstanceAs (AddCommMonoid (FirstCohomology (D_p v_p)
      (PullbackAction (δ_p v_p)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))

noncomputable instance instModuleGmaMultiPlaceHloc {R K S G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    {hinj : Function.Injective (algebraMap R K)}
    {I : Ideal R} {hI : reducibilityIdeal B C ≤ I} {hIS : ∀ r ∈ I, algebraMap R S r = 0}
    {ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ}
    {M : Type*} [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] {δ_ur : ∀ v, D_ur v →* G}
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] {δ_tame : ∀ v, D_tame v →* G}
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] {δ_p : ∀ v, D_p v →* G}
    (v : MultiPlaceIdx V_ur V_tame V_p) :
    Module S (gmaMultiPlaceHloc hinj hI hIS ρ M δ_ur δ_tame δ_p v) :=
  match v with
  | .inl (.inl v_ur) =>
    inferInstanceAs (Module S (FirstCohomology (D_ur v_ur)
      (PullbackAction (δ_ur v_ur)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))
  | .inl (.inr v_tm) =>
    inferInstanceAs (Module S (FirstCohomology (D_tame v_tm)
      (PullbackAction (δ_tame v_tm)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))
  | .inr v_p =>
    inferInstanceAs (Module S (FirstCohomology (D_p v_p)
      (PullbackAction (δ_p v_p)
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M))))

/-- `S`-linear local restriction maps `H¹(G, Ad) →ₗ[S] H¹(D_v, δ_v* Ad)` at all places. -/
noncomputable def gmaMultiPlaceLoc {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v : MultiPlaceIdx V_ur V_tame V_p) :
    FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M) →ₗ[S]
      gmaMultiPlaceHloc hinj hI hIS ρ M δ_ur δ_tame δ_p v :=
  match v with
  | .inl (.inl v_ur) => cohomPullbackLinearMap S (δ_ur v_ur) _
  | .inl (.inr v_tm) => cohomPullbackLinearMap S (δ_tame v_tm) _
  | .inr v_p => cohomPullbackLinearMap S (δ_p v_p) _

@[simp] theorem gmaMultiPlaceLoc_inl_inl {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v_ur : V_ur) :
    gmaMultiPlaceLoc hinj hI hIS ρ M δ_ur δ_tame δ_p (Sum.inl (Sum.inl v_ur)) =
      cohomPullbackLinearMap S (δ_ur v_ur) _ := by rfl

@[simp] theorem gmaMultiPlaceLoc_inl_inr {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v_tm : V_tame) :
    gmaMultiPlaceLoc hinj hI hIS ρ M δ_ur δ_tame δ_p (Sum.inl (Sum.inr v_tm)) =
      cohomPullbackLinearMap S (δ_tame v_tm) _ := by rfl

@[simp] theorem gmaMultiPlaceLoc_inr {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (v_p : V_p) :
    gmaMultiPlaceLoc hinj hI hIS ρ M δ_ur δ_tame δ_p (Sum.inr v_p) =
      cohomPullbackLinearMap S (δ_p v_p) _ := by rfl

/-- Unified multi-place Greenberg ordinary Selmer structure: unramified at `V_ur`, unramified at
tame places `V_tame`, and Greenberg ordinary `greenbergOrdinaryH1` at `p`-adic places `V_p`. -/
noncomputable def gmaOrdinarySelmerStructure {R K S G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration S (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) M))) :
    LinearSelmerStructure S (gmaMultiPlaceHloc hinj hI hIS ρ M δ_ur δ_tame δ_p) where
  localCond
  | .inl (.inl v_ur) => unramifiedH1 S (ι_ur v_ur) _
  | .inl (.inr v_tm) => unramifiedH1 S (ι_tame v_tm) _
  | .inr v_p => greenbergOrdinaryH1 S (ι_p v_p) (F_p v_p)

@[simp] theorem gmaOrdinarySelmerStructure_localCond_inl_inl {R K S G : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration S (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (v_ur : V_ur) :
    (gmaOrdinarySelmerStructure hinj hI hIS ρ M δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p).localCond
        (Sum.inl (Sum.inl v_ur)) =
      unramifiedH1 S (ι_ur v_ur) _ := by rfl

@[simp] theorem gmaOrdinarySelmerStructure_localCond_inl_inr {R K S G : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration S (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (v_tm : V_tame) :
    (gmaOrdinarySelmerStructure hinj hI hIS ρ M δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p).localCond
        (Sum.inl (Sum.inr v_tm)) =
      unramifiedH1 S (ι_tame v_tm) _ := by rfl

@[simp] theorem gmaOrdinarySelmerStructure_localCond_inr {R K S G : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration S (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (v_p : V_p) :
    (gmaOrdinarySelmerStructure hinj hI hIS ρ M δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p).localCond
        (Sum.inr v_p) =
      greenbergOrdinaryH1 S (ι_p v_p) (F_p v_p) := by rfl

/-- **Multi-Place Local Purity for Ordinary GMA Classes**: combines unramified purity at `V_ur`,
tame monodromy vanishing under `q`-ratio disjointness at `V_tame`, and Greenberg ordinary purity
at `V_p` to show every GMA extension class lies in `gmaOrdinarySelmerStructure`. -/
theorem gmaCocycleClass_mem_gmaOrdinarySelmerStructure {R K S G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration S (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) M)))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0)
    (htame : ∀ (v : V_tame) (φ : B →ₗ[R] M),
      TameQRatioDisjoint hinj hI hIS ρ (δ_tame v) (ι_tame v) φ)
    (hp : ∀ (v : V_p) (φ : B →ₗ[R] M),
      (∀ σ : I_p v,
        (F_p v).toQuotient
          (PullbackAction.of (gmaCocycle hinj hI hIS ρ φ (δ_p v (ι_p v σ)))) = 0) ∨
      (∃ τ : I_p v, (∀ σ : I_p v, τ * σ = σ * τ) ∧
        Function.Bijective (fun q : OrdinaryQuotient (F_p v) ↦ ι_p v τ • q - q)))
    (φ : B →ₗ[R] M) (v : MultiPlaceIdx V_ur V_tame V_p) :
    gmaMultiPlaceLoc hinj hI hIS ρ M δ_ur δ_tame δ_p v (gmaCocycleClass M hinj hI hIS ρ φ) ∈
      (gmaOrdinarySelmerStructure hinj hI hIS ρ M δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p).localCond
        v := by
  rcases v with (v_ur | v_tm) | v_p
  · exact gmaCocycleClass_pullback_mem_unramifiedH1_S (δ_ur v_ur) (ι_ur v_ur) M
      hinj hI hIS ρ φ (hur v_ur)
  · obtain ⟨Φ, q, t, N, σ, σ', h1, h2, hmon, hconj, ht, hinj_t, htw⟩ := htame v_tm φ
    let ρ₁' := (blockGMADiagLeftRep hinj hI hIS ρ).comp (δ_tame v_tm)
    let ρ₂' := (blockGMADiagRightRep hinj hI hIS ρ).comp (δ_tame v_tm)
    let c' : D_tame v_tm → BlockGMAAdjoint ρ₁' ρ₂' M :=
      fun d ↦ ⟨(gmaCocycle hinj hI hIS ρ φ (δ_tame v_tm d)).toMatrix⟩
    have hc' : IsOneCocycle (D_tame v_tm) (BlockGMAAdjoint ρ₁' ρ₂' M) c' := fun d₁' d₂' ↦ by
      apply BlockGMAAdjoint.ext
      have hc := congrArg BlockGMAAdjoint.toMatrix
        (isOneCocycle_gmaCocycle hinj hI hIS ρ φ (δ_tame v_tm d₁') (δ_tame v_tm d₂'))
      simpa [c', ρ₁', ρ₂', map_mul] using hc
    have hmon' : ∀ τ : I_tame v_tm, c' (ι_tame v_tm τ) = t τ • N := fun τ ↦
      BlockGMAAdjoint.ext (hmon τ)
    have hres := tame_monodromy_eq_zero_of_q_ratio_disjoint (ρ₁ := ρ₁') (ρ₂ := ρ₂') (M := M)
      (ι_tame v_tm) Φ q hc' h1 h2 t N hmon' hconj ht hinj_t htw
    have hc_zero : ∀ τ : I_tame v_tm,
        gmaCocycle hinj hI hIS ρ φ (δ_tame v_tm (ι_tame v_tm τ)) = 0 :=
      fun τ ↦ BlockGMAAdjoint.ext (by
        have h := congrArg BlockGMAAdjoint.toMatrix (hres.2.1 τ)
        exact h)
    change cohomPullbackLinearMap S (δ_tame v_tm) _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈
      unramifiedH1 S (ι_tame v_tm) _
    rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
      mem_unramifiedH1_iff, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨0, fun τ ↦ PullbackAction.ext ?_⟩
    rw [PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero, smul_zero,
      sub_self]
    change ((cocyclePullbackLinearMap S (ι_tame v_tm) _
      (cocyclePullbackLinearMap S (δ_tame v_tm) _
        ⟨gmaCocycle hinj hI hIS ρ φ, isOneCocycle_gmaCocycle hinj hI hIS ρ φ⟩)).1 τ).val = 0
    rw [cocyclePullbackLinearMap_def, cocyclePullbackLinearMap_def]
    exact PullbackAction.ext (hc_zero τ)
  · rcases hp v_p φ with hfil | ⟨τ, hcent, hbij⟩
    · change cohomPullbackLinearMap S (δ_p v_p) _ (gmaCocycleClass M hinj hI hIS ρ φ) ∈
        greenbergOrdinaryH1 S (ι_p v_p) (F_p v_p)
      rw [gmaCocycleClass_apply, cohomPullbackLinearMap_apply_firstCohomologyMk,
        mem_greenbergOrdinaryH1_iff, cohomMapLinearMap_apply_mk, cohomPullbackLinearMap_apply_mk,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨0, fun σ ↦ PullbackAction.ext ?_⟩
      rw [PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero, smul_zero,
        sub_self]
      change ((cocyclePullbackLinearMap S (ι_p v_p) (OrdinaryQuotient (F_p v_p))
        (cocycleMapLinearMap S (D_p v_p) (F_p v_p).toQuotient (F_p v_p).toQuotient_smul
          (cocyclePullbackLinearMap S (δ_p v_p) _
            ⟨gmaCocycle hinj hI hIS ρ φ, isOneCocycle_gmaCocycle hinj hI hIS ρ φ⟩)) :
          I_p v_p → PullbackAction (ι_p v_p) (OrdinaryQuotient (F_p v_p))) σ).val = 0
      rw [cocyclePullbackLinearMap_def, cocycleMapLinearMap_apply, cocyclePullbackLinearMap_def]
      exact hfil σ
    · exact mem_greenbergOrdinaryH1_of_central_aut S (ι_p v_p) (F_p v_p) τ hcent hbij _

/-- Elements of `maximalIdeal R` map to `0` under `algebraMap R (ResidueField R)`. -/
theorem algebraMap_residueField_eq_zero_of_mem {R : Type*} [CommRing R] [IsLocalRing R]
    (r : R) (hr : r ∈ maximalIdeal R) : algebraMap R (ResidueField R) r = 0 := by
  rw [ResidueField.algebraMap_eq]
  exact RingHom.mem_ker.mp (IsLocalRing.ker_residue (R := R) ▸ hr)

/-- **End-to-End Ribet–Bellaïche–Chenevier Ordinary Selmer Non-Vanishing Theorem**: over a local
ring `(R, 𝔪)` with residue field `k = R ⧸ 𝔪`, a surjective block GMA with finitely generated
nonzero `B` satisfying multi-place unramified, tame `q`-ratio-disjoint, and Greenberg ordinary
purity produces a nonzero global Selmer group `H¹_S(G, Ad(ρ₁, ρ₂; k)) ≠ ⊥`. -/
theorem ribet_bellaicheChenevier_ordinary_selmer_nonvanishing
    {R K G : Type*} [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    [Module.Finite R B] [Nontrivial B]
    (hinj : Function.Injective (algebraMap R K))
    (hI_loc : reducibilityIdeal B C ≤ maximalIdeal R)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration (ResidueField R) (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint
            (blockGMADiagLeftRep (S := ResidueField R) hinj hI_loc
              algebraMap_residueField_eq_zero_of_mem ρ)
            (blockGMADiagRightRep (S := ResidueField R) hinj hI_loc
              algebraMap_residueField_eq_zero_of_mem ρ)
            (ResidueField R))))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0)
    (htame : ∀ (v : V_tame) (φ : B →ₗ[R] ResidueField R),
      TameQRatioDisjoint (S := ResidueField R) hinj hI_loc
        algebraMap_residueField_eq_zero_of_mem ρ (δ_tame v) (ι_tame v) φ)
    (hp : ∀ (v : V_p) (φ : B →ₗ[R] ResidueField R),
      (∀ σ : I_p v,
        (F_p v).toQuotient (PullbackAction.of (gmaCocycle (S := ResidueField R) hinj hI_loc
          algebraMap_residueField_eq_zero_of_mem ρ φ (δ_p v (ι_p v σ)))) = 0) ∨
      (∃ τ : I_p v, (∀ σ : I_p v, τ * σ = σ * τ) ∧
        Function.Bijective (fun q : OrdinaryQuotient (F_p v) ↦ ι_p v τ • q - q))) :
    selmerModule
      (gmaMultiPlaceLoc (S := ResidueField R) hinj hI_loc
        algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R)
        δ_ur δ_tame δ_p)
      (gmaOrdinarySelmerStructure (S := ResidueField R) hinj hI_loc
        algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R)
        δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p) ≠ ⊥ := by
  let _ : ∀ v : MultiPlaceIdx V_ur V_tame V_p,
      Module R (gmaMultiPlaceHloc (S := ResidueField R) hinj hI_loc
        algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R) δ_ur δ_tame δ_p v) :=
    fun v ↦ Module.compHom _ (algebraMap R (ResidueField R))
  have _ : ∀ v : MultiPlaceIdx V_ur V_tame V_p,
      IsScalarTower R (ResidueField R)
        (gmaMultiPlaceHloc (S := ResidueField R) hinj hI_loc
          algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R) δ_ur δ_tame δ_p v) :=
    fun _ ↦ IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hpure := fun φ v ↦
    gmaCocycleClass_mem_gmaOrdinarySelmerStructure (S := ResidueField R) hinj hI_loc
      algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R)
      δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p hur htame hp φ v
  let locR : ∀ v : MultiPlaceIdx V_ur V_tame V_p,
      FirstCohomology G
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := ResidueField R) hinj hI_loc
            algebraMap_residueField_eq_zero_of_mem ρ)
          (blockGMADiagRightRep (S := ResidueField R) hinj hI_loc
            algebraMap_residueField_eq_zero_of_mem ρ)
          (ResidueField R)) →ₗ[R]
        gmaMultiPlaceHloc (S := ResidueField R) hinj hI_loc
          algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R) δ_ur δ_tame δ_p v :=
    fun v ↦
      { toFun := gmaMultiPlaceLoc (S := ResidueField R) hinj hI_loc
          algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R) δ_ur δ_tame δ_p v
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          have hr : r • x = (algebraMap R (ResidueField R) r) • x := by
            obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := ResidueField R) (G := G) x
            rw [firstCohomologyLinearMk_apply, smul_firstCohomologyMk, smul_firstCohomologyMk]
            congr 1
          change (gmaMultiPlaceLoc (S := ResidueField R) hinj hI_loc
            algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R) δ_ur δ_tame δ_p v)
              (r • x) = (algebraMap R (ResidueField R) r) • _
          rw [hr, map_smul] }
  have hne := selmerModule_ne_bot_of_local_gma_nontrivial hinj hI_loc
    algebraMap_residueField_eq_zero_of_mem ρ hsurj locR
    { localCond := fun v ↦
        ((gmaOrdinarySelmerStructure (S := ResidueField R) hinj hI_loc
          algebraMap_residueField_eq_zero_of_mem ρ (ResidueField R)
          δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p).localCond v).restrictScalars R }
    hpure
  intro hbot
  apply hne
  rw [eq_bot_iff] at hbot ⊢
  intro x hx
  exact hbot (mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp hx) v)

/-- **End-to-End Ribet–Bellaïche–Chenevier Ordinary Selmer Rank Lower Bound**: over a field `k`
killing `I` and a quotient `B ⧸ J` with compatible `k`-vector space structure, multi-place local
purity implies `Module.finrank k (B ⧸ J) ≤ Module.finrank k H¹_S`. -/
theorem ribet_bellaicheChenevier_ordinary_selmer_rank_ge
    {R K k G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration k (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
            (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k)))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0)
    (htame : ∀ (v : V_tame) (φ : B →ₗ[R] k),
      TameQRatioDisjoint (S := k) hinj hI hIk ρ (δ_tame v) (ι_tame v) φ)
    (hp : ∀ (v : V_p) (φ : B →ₗ[R] k),
      (∀ σ : I_p v,
        (F_p v).toQuotient (PullbackAction.of (gmaCocycle (S := k) hinj hI hIk ρ φ
          (δ_p v (ι_p v σ)))) = 0) ∨
      (∃ τ : I_p v, (∀ σ : I_p v, τ * σ = σ * τ) ∧
        Function.Bijective (fun q : OrdinaryQuotient (F_p v) ↦ ι_p v τ • q - q)))
    [FiniteDimensional k
      (selmerModule
        (gmaMultiPlaceLoc (S := k) hinj hI hIk ρ k δ_ur δ_tame δ_p)
        (gmaOrdinarySelmerStructure (S := k) hinj hI hIk ρ k
          δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p))] :
    Module.finrank k (B ⧸ J) ≤
      Module.finrank k
        (selmerModule
          (gmaMultiPlaceLoc (S := k) hinj hI hIk ρ k δ_ur δ_tame δ_p)
          (gmaOrdinarySelmerStructure (S := k) hinj hI hIk ρ k
            δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p)) :=
  finrank_selmerModule_ge_of_gma_quotient hinj hI hIk ρ
    (gmaMultiPlaceLoc (S := k) hinj hI hIk ρ k δ_ur δ_tame δ_p)
    (gmaOrdinarySelmerStructure (S := k) hinj hI hIk ρ k
      δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p)
    hsurj J
    (fun φ _ v ↦ gmaCocycleClass_mem_gmaOrdinarySelmerStructure (S := k) hinj hI hIk ρ k
      δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p hur htame hp φ v)

end MultiPlaceOrdinary

/-! ### Section 2: End-to-End DVR Fitting-Ideal and Iwasawa Characteristic-Ideal Theorems -/

section SkinnerUrbanHsieh

/-- **End-to-End Skinner–Urban Multi-Place DVR Fitting-Ideal and Cardinality Lower Bound**:
over a DVR `(𝒪, ϖ)` with `Q = 𝒪 ⧸ (ϖ^m)`, combining multi-place unramified, tame, and Greenberg
ordinary purity with surjections `π : B →ₗ[R] Q` and `p : X →ₗ[𝒪] Hom_Q(Sel_S, Q)` yields
`TauCeti.fittingIdeal 𝒪 X 0 ≤ Ideal.span {ϖ ^ m}` and (when finite) `Nat.card Q ≤ Nat.card Sel_S`.
-/
theorem skinnerUrban_dvr_fitting_and_card_lower_bound.{u_D}
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
    {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Algebra R (O ⧸ Ideal.span {ϖ ^ m})] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIQ : ∀ r ∈ I, algebraMap R (O ⧸ Ideal.span {ϖ ^ m}) r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V_ur V_tame V_p : Type*}
    {D_ur : V_ur → Type u_D} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_tame : V_tame → Type u_D} [∀ v, Group (D_tame v)] (δ_tame : ∀ v, D_tame v →* G)
    {I_tame : V_tame → Type*} [∀ v, Group (I_tame v)] (ι_tame : ∀ v, I_tame v →* D_tame v)
    {D_p : V_p → Type u_D} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    {I_p : V_p → Type*} [∀ v, Group (I_p v)] (ι_p : ∀ v, I_p v →* D_p v)
    (F_p : ∀ v : V_p,
      OrdinaryFiltration (O ⧸ Ideal.span {ϖ ^ m}) (D_p v)
        (PullbackAction (δ_p v)
          (BlockGMAAdjoint (blockGMADiagLeftRep (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ)
            (blockGMADiagRightRep (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ)
            (O ⧸ Ideal.span {ϖ ^ m}))))
    (hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0)
    (htame : ∀ (v : V_tame) (φ : B →ₗ[R] O ⧸ Ideal.span {ϖ ^ m}),
      TameQRatioDisjoint (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ (δ_tame v) (ι_tame v) φ)
    (hp : ∀ (v : V_p) (φ : B →ₗ[R] O ⧸ Ideal.span {ϖ ^ m}),
      (∀ σ : I_p v,
        (F_p v).toQuotient (PullbackAction.of (gmaCocycle (S := O ⧸ Ideal.span {ϖ ^ m})
          hinj hI hIQ ρ φ (δ_p v (ι_p v σ)))) = 0) ∨
      (∃ τ : I_p v, (∀ σ : I_p v, τ * σ = σ * τ) ∧
        Function.Bijective (fun q : OrdinaryQuotient (F_p v) ↦ ι_p v τ • q - q)))
    (π : B →ₗ[R] O ⧸ Ideal.span {ϖ ^ m}) (hπ : Function.Surjective π)
    {X : Type*} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (p : X →ₗ[O]
      (selmerModule
        (gmaMultiPlaceLoc (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
          (O ⧸ Ideal.span {ϖ ^ m}) δ_ur δ_tame δ_p)
        (gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
          (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p) →ₗ[
        O ⧸ Ideal.span {ϖ ^ m}] (O ⧸ Ideal.span {ϖ ^ m})))
    (hp_surj : Function.Surjective p) :
    TauCeti.fittingIdeal O X 0 ≤ Ideal.span {ϖ ^ m} ∧
      (Finite
        (selmerModule
          (gmaMultiPlaceLoc (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
            (O ⧸ Ideal.span {ϖ ^ m}) δ_ur δ_tame δ_p)
          (gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
            (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p)) →
        Nat.card (O ⧸ Ideal.span {ϖ ^ m}) ≤
          Nat.card
            (selmerModule
              (gmaMultiPlaceLoc (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
                (O ⧸ Ideal.span {ϖ ^ m}) δ_ur δ_tame δ_p)
              (gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
                (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p))) :=
  ⟨fittingIdeal_zero_le_pow_of_gma hϖ m hinj hI hIQ ρ hsurj
      (gmaMultiPlaceLoc (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
        (O ⧸ Ideal.span {ϖ ^ m}) δ_ur δ_tame δ_p)
      (gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
        (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p)
      (fun φ v ↦ gmaCocycleClass_mem_gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m})
        hinj hI hIQ ρ (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p
        hur htame hp φ v)
      π hπ p hp_surj,
   fun _ ↦
    (fittingIdeal_zero_le_pow_and_card_ge_of_gma hϖ m hinj hI hIQ ρ hsurj
      (gmaMultiPlaceLoc (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
        (O ⧸ Ideal.span {ϖ ^ m}) δ_ur δ_tame δ_p)
      (gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ
        (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p)
      (fun φ v ↦ gmaCocycleClass_mem_gmaOrdinarySelmerStructure (S := O ⧸ Ideal.span {ϖ ^ m})
        hinj hI hIQ ρ (O ⧸ Ideal.span {ϖ ^ m}) δ_ur ι_ur δ_tame ι_tame δ_p ι_p F_p
        hur htame hp φ v)
      π hπ p hp_surj).2⟩

/-- **End-to-End Skinner–Urban–Hsieh Height-One Iwasawa Divisibility Theorem**: over a Noetherian
UFD `Λ`, if for every height-one prime `𝔭` containing `L_Eis ≠ 0` the localized multi-place GMA
over `Q_𝔭 = Λ_𝔭 ⧸ 𝔪_𝔭 ^ ord_𝔭(L_Eis)` satisfies local purity at every place, admits a surjection
`B →ₗ Q_𝔭`, and admits a surjection `X_𝔭 →ₗ Hom_{Q_𝔭}(Sel_𝔭, Q_𝔭)`, then `char_Λ(X) ≤ (L_Eis)`
and `Fitt₀^Λ(X) ≤ (L_Eis)`. -/
theorem skinnerUrban_hsieh_iwasawa_charIdeal_divisibility.{u}
    {Λ X : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {L_Eis : Λ} (hL : L_Eis ≠ 0)
    (hgma : ∀ (𝔭 : PrimeSpectrum Λ), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      let O := Localization.AtPrime 𝔭.asIdeal
      let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat
      let Q := O ⧸ maximalIdeal O ^ m
      ∃ (R K G : Type u) (_ : CommRing R) (_ : CommRing K) (_ : Algebra R K)
        (_ : Algebra R Q) (_ : Group G)
        (d₁ d₂ : Type u) (_ : Fintype d₁) (_ : Fintype d₂)
        (_ : DecidableEq d₁) (_ : DecidableEq d₂) (_ : Nonempty d₁) (_ : Nonempty d₂)
        (B C : Submodule R K) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
        (hinj : Function.Injective (algebraMap R K))
        (I : Ideal R) (hI : reducibilityIdeal B C ≤ I) (hIQ : ∀ r ∈ I, algebraMap R Q r = 0)
        (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
        (_ : Function.Surjective
          (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
            ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
        (V : Type u) (Hloc : V → Type u)
        (_ : ∀ v, AddCommMonoid (Hloc v)) (_ : ∀ v, Module Q (Hloc v))
        (loc : ∀ v : V,
          FirstCohomology G
            (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
              (blockGMADiagRightRep hinj hI hIQ ρ) Q) →ₗ[Q] Hloc v)
        (F : LinearSelmerStructure Q Hloc)
        (_ : ∀ (φ : B →ₗ[R] Q) (v : V),
          loc v (gmaCocycleClass Q hinj hI hIQ ρ φ) ∈ F.localCond v)
        (π : B →ₗ[R] Q) (_ : Function.Surjective π)
        (p : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[O] (selmerModule loc F →ₗ[Q] Q)),
        Function.Surjective p) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis} :=
  charIdeal_le_span_of_heightOne_gma_data.{u} hX hL hgma

end SkinnerUrbanHsieh

end NumberTheory.CrystallineGMASelmerFitting
