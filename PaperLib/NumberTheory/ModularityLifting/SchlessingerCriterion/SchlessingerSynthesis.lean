module

/-
Copyright (c) 2026 Google LLC
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.CompleteLocalAlg
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.HullTower
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.KrullDimensionBound
public import
  PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.ObstructionPresentation
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.PowerSeriesQuotient

/-!
# Schlessinger's Pro-Representability Criterion and Universal Hull Presentations

Under standard Lean axioms, this module synthesizes `CompleteLocalAlg`, `PowerSeriesQuotient`,
`HullTower`, `ObstructionPresentation`, and `KrullDimensionBound` into Schlessinger's miniversal
hull and pro-representability criterion (M. Schlessinger, *Trans. Amer. Math. Soc.* **130** (1968),
208–222, Lemma 1.1, Proposition 2.9, Theorem 2.11, and Examples 2.12–2.13) together with Mazur and
Böckle's obstruction presentation and Krull dimension bounds (B. Mazur, *MSRI Publ.* **16** (1989),
Section 1.6, and G. Böckle, *Deformations of Galois representations*, Birkhäuser (2013), Theorem
2.1, Proposition 2.2, and Theorem 2.4):
1. **Reverse transfer**: formal smoothness transfers `(H1)`, miniversality transfers `(H3)` and
   cotangent dimension, and `proRepFunctor R ≅ D` transfers `(H0)`–`(H4)`.
2. **Schlessinger's Lemma 1.1 and hull uniqueness**: adic lifting of hull morphisms, automorphism
   upgrade of cotangent-surjective endomorphisms in `CNLAlg O k`, and `CNLEquiv` hull uniqueness.
3. **Schlessinger's criterion, obstruction presentations, and DVR dimension bounds**: iff criteria,
   Pro-Yoneda uniqueness, `O⟦X₁, …, X_{d₁}⟧ ⧸ (f₁, …, f_{d₂})` presentations, Krull and DVR
   `d₁ - d₂ + 1` bounds, and unobstructed formal smoothness.
4. **Hypothesis-sharpness counterexamples**: `axesDefFunctor k` failing `(H2)`, `unitOrbitDefFunctor
   k` admitting `k⟦X₀⟧` as miniversal hull while failing `(H4)` and pro-representability, and
   `sqZeroMaxIdealDefFunctor k k` pro-represented by `k⟦X₀⟧ ⧸ (X₀²)` of Krull dimension `0`.

## Main declarations
- `SchlessingerHull.hasSchlessingerH1_of_isMiniversalHull`, `hasSchlessingerH3_of_isMiniversalHull`,
  `finrank_reducedCotangent_of_isMiniversalHull`, `hasSchlessinger_of_proRepresentable`.
- `SchlessingerHull.exists_cnlHom_comp_eq_of_isFormallySmoothNatTrans`,
  `bijective_cnlHom_of_surjective_cotangentMap`, `bijective_cnlHom_of_tangent_id`,
  `cnlEquivOfTangentId`, `exists_cnlEquiv_of_isMiniversalHull`, `schlessingerHullEquivOfMiniversal`.
- `SchlessingerHull.exists_miniversalHull_iff_h1_and_h3`,
  `exists_proRepresentable_iff_schlessinger`, `existsUnique_cnlEquiv_of_proRepresentable`,
  `exists_miniversalHull_obstruction_presentation`, `ringKrullDim_add_le_of_isMiniversalHull`,
  `krullDimNat_dvr_sub_add_one_le_of_isMiniversalHull`, `unobstructedMiniversalHullCNLEquiv`,
  `unobstructed_miniversalHull_cnlEquiv`.
- `SchlessingerHull.axesDefFunctor`, `not_hasSchlessingerH2_axesDefFunctor`,
  `unitOrbitPowHullNatTrans`, `not_injective_pullback_cubeAlg_unitOrbitDefFunctor`,
  `not_proRepresentable_unitOrbitDefFunctor`, `sharpness_sqZeroMaxIdealDefFunctor`.
-/
@[expose] public section
open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt
open scoped DualNumber Polynomial TensorProduct
universe u w z
namespace SchlessingerHull
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

/-! ### 1. Reverse Transfer of Schlessinger Conditions and Cotangent Dimension -/

section ReverseTransfer
section DifferentialBridges
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Agreement of `schlessingerDifferential η` and `TangentSpace.mapLinear η`. -/
@[simp, grind =] theorem schlessingerDifferential_eq_mapLinear {F G : ArtinLocalAlg O k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) : schlessingerDifferential η = TangentSpace.mapLinear η :=
  LinearMap.ext fun _ ↦ rfl

/-- Equivalence between `IsMiniversalHull η` and `IsHullMorphism η`. -/
theorem isMiniversalHull_iff_isHullMorphism {F G : ArtinLocalAlg O k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (η : F ⟶ G) : IsMiniversalHull η ↔ IsHullMorphism η := by
  rw [isMiniversalHull_iff, isHullMorphism_iff,
    isFormallySmoothNatTrans_iff_isSmallExtSmoothNatTrans, schlessingerDifferential_eq_mapLinear]
end DifferentialBridges

section FromSmoothAndMiniversal
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- If `D` satisfies `(H0)` and `η : proRepFunctor R ⟶ D` is formally smooth, then
`schlessingerPullbackMap D f g hg` is surjective along every surjection `g : A'' ⟶ A`. -/
theorem surjective_schlessingerPullbackMap_of_proRep_smooth {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [hη : IsFormallySmoothNatTrans η] {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (schlessingerPullbackMap D f g hg) := by
  rintro ⟨⟨x', x''⟩, hfg⟩
  obtain ⟨φ', hφ'⟩ := surjective_app_of_isFormallySmoothNatTrans η
    ⟨(uniqueProRepFunctorResidue R).default⟩ A' x'
  have hcompat : η.app A ((proRepFunctor R).map f φ') = D.map g x'' := by
    rw [NatTrans.naturality_apply, hφ', hfg]
  obtain ⟨φ'', hφ''⟩ := hη.surjective_relativeLiftingMap g hg
    ⟨((proRepFunctor R).map f φ', x''), hcompat⟩
  have hφ''_map : (proRepFunctor R).map g φ'' = (proRepFunctor R).map f φ' :=
    congrArg (fun p ↦ p.1.1) hφ''
  have hφ''_app : η.app A'' φ'' = x'' := congrArg (fun p ↦ p.1.2) hφ''
  obtain ⟨φ, hφ⟩ := (bijective_schlessingerPullbackMap_proRepFunctor R f g hg).2
    ⟨(φ', φ''), hφ''_map.symm⟩
  refine ⟨η.app (ArtinLocalAlg.pullback f g hg) φ, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [schlessingerPullbackMap_apply_fst, ← NatTrans.naturality_apply,
      show (proRepFunctor R).map (pullbackFst f g hg) φ = φ' from congrArg (fun p ↦ p.1.1) hφ,
      hφ']
  · rw [schlessingerPullbackMap_apply_snd, ← NatTrans.naturality_apply,
      show (proRepFunctor R).map (pullbackSnd f g hg) φ = φ'' from congrArg (fun p ↦ p.1.2) hφ,
      hφ''_app]

/-- Reverse transfer of `(H1)` along any formally smooth morphism `η : proRepFunctor R ⟶ D`. -/
theorem hasSchlessingerH1_of_proRep_isFormallySmooth {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsFormallySmoothNatTrans η] : HasSchlessingerH1 D where
  surjective_pullback_of_isSmallExtension f g hg :=
    surjective_schlessingerPullbackMap_of_proRep_smooth R η f g hg.surjective

/-- Reverse transfer of `(H1)` from any miniversal hull `η : proRepFunctor R ⟶ D`. -/
theorem hasSchlessingerH1_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] : HasSchlessingerH1 D :=
  hasSchlessingerH1_of_proRep_isFormallySmooth R η
end FromSmoothAndMiniversal

section CotangentTransfer
variable {O k : Type u} [CommRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]
/-- Reverse transfer of `(H3)` from any miniversal hull `η : proRepFunctor R ⟶ D`. -/
theorem hasSchlessingerH3_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] : HasSchlessingerH3 D :=
  (hasSchlessingerH3_iff_of_isMiniversalHull η).mp inferInstance

/-- `k`-linear isomorphism `TangentSpace D ≃ₗ[k] Module.Dual k (ReducedCotangent O R)` induced by a
miniversal hull `η : proRepFunctor R ⟶ D`. -/
noncomputable def miniversalHullDualCotangentEquiv {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] : TangentSpace D ≃ₗ[k] Module.Dual k (ReducedCotangent O R) :=
  (miniversalHullTangentEquiv η).symm.trans (proRepTangentEquiv O R)

/-- For any miniversal hull `η : proRepFunctor R ⟶ D`, `finrank k (ReducedCotangent O R) =
finrank k (TangentSpace D)`. -/
theorem finrank_reducedCotangent_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] :
    Module.finrank k (ReducedCotangent O R) = Module.finrank k (TangentSpace D) :=
  (finrank_tangentSpace_proRepFunctor R).symm.trans (miniversalHullTangentEquiv η).finrank_eq
end CotangentTransfer

section FromProRepresentation
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Any functor `D` naturally isomorphic to `proRepFunctor R` satisfies `(H0)`. -/
theorem hasSchlessingerH0_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) : HasSchlessingerH0 D := by
  let _ : Unique ((proRepFunctor R).obj (residue O k)) := uniqueProRepFunctorResidue R
  exact ⟨⟨(iso.app (residue O k)).toEquiv.symm.unique⟩⟩

/-- Any functor `D` naturally isomorphic to `proRepFunctor R` preserves Schlessinger pullbacks. -/
theorem preservesSchlessingerPullbacks_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) : PreservesSchlessingerPullbacks D where
  bijective_pullback f g hg :=
    bijective_schlessingerPullbackMap_of_iso iso f g hg
      (bijective_schlessingerPullbackMap_proRepFunctor R f g hg)

/-- Any functor `D` naturally isomorphic to `proRepFunctor R` satisfies `(H1)`. -/
theorem hasSchlessingerH1_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) : HasSchlessingerH1 D :=
  let _ := preservesSchlessingerPullbacks_of_proRepresentable R iso
  inferInstance

/-- Any functor `D` naturally isomorphic to `proRepFunctor R` satisfies `(H2)`. -/
theorem hasSchlessingerH2_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) : HasSchlessingerH2 D :=
  let _ := preservesSchlessingerPullbacks_of_proRepresentable R iso
  inferInstance

/-- Any functor `D` naturally isomorphic to `proRepFunctor R` satisfies `(H4)`. -/
theorem hasSchlessingerH4_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) : HasSchlessingerH4 D :=
  let _ := preservesSchlessingerPullbacks_of_proRepresentable R iso
  inferInstance

/-- For any natural isomorphism `iso : proRepFunctor R ≅ D`, `iso.hom` is a miniversal hull. -/
theorem isMiniversalHull_of_natIso {D : ArtinLocalAlg O k ⥤ Type u}
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    let _ := hasSchlessingerH0_of_proRepresentable R iso
    let _ := hasSchlessingerH2_of_proRepresentable R iso
    IsMiniversalHull iso.hom :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := preservesSchlessingerPullbacks_of_proRepresentable R iso
  (isIso_iff_isMiniversalHull iso.hom).mp inferInstance

/-- Under `[IsLocalRing O] [IsResidueAlgebra O k]`, `proRepFunctor R ≅ D` transfers `(H3)`. -/
theorem hasSchlessingerH3_of_proRepresentable [IsLocalRing O] [IsResidueAlgebra O k]
    {D : ArtinLocalAlg O k ⥤ Type u} (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    HasSchlessingerH3 D :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  hasSchlessingerH3_of_isMiniversalHull R iso.hom

/-- Under `[IsLocalRing O] [IsResidueAlgebra O k]`, `proRepFunctor R ≅ D` identifies
`finrank k (ReducedCotangent O R) = finrank k (TangentSpace D)`. -/
theorem finrank_reducedCotangent_of_proRepresentable [IsLocalRing O] [IsResidueAlgebra O k]
    {D : ArtinLocalAlg O k ⥤ Type u} (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    let _ := hasSchlessingerH0_of_proRepresentable R iso
    let _ := hasSchlessingerH2_of_proRepresentable R iso
    Module.finrank k (ReducedCotangent O R) = Module.finrank k (TangentSpace D) :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  finrank_reducedCotangent_of_isMiniversalHull R iso.hom

/-- Reverse direction of Schlessinger's pro-representability theorem (`(H0)`, `(H1)`, `(H3)`,
`(H4)`). -/
theorem hasSchlessinger_of_proRepresentable [IsLocalRing O] [IsResidueAlgebra O k]
    {D : ArtinLocalAlg O k ⥤ Type u} (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    HasSchlessingerH0 D ∧ HasSchlessingerH1 D ∧ HasSchlessingerH3 D ∧ HasSchlessingerH4 D :=
  ⟨hasSchlessingerH0_of_proRepresentable R iso, hasSchlessingerH1_of_proRepresentable R iso,
   hasSchlessingerH3_of_proRepresentable R iso, hasSchlessingerH4_of_proRepresentable R iso⟩
end FromProRepresentation
end ReverseTransfer

/-! ### 2. Schlessinger's Lemma 1.1 and Uniqueness of Miniversal Hulls -/

section HullUniqueness
section AdicMorphismLifting
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]

private def cnlPowQuotStepHom (R : CNLAlg O k) (n : ℕ) :
    cnlPowQuotArtin R (n + 2) (Nat.succ_pos (n + 1)) ⟶
      cnlPowQuotArtin R (n + 1) (Nat.succ_pos n) :=
  cnlQuotArtinHom R
    (h₁ := Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp (Nat.succ_pos (n + 1))))
    (hp₁ := ⟨n + 2, le_rfl⟩)
    (h₂ := Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp (Nat.succ_pos n))) (hp₂ := ⟨n + 1, le_rfl⟩)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.le_succ n)))

private theorem exists_compatible_adic_tower {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] {R₁ R₂ : CNLAlg O k} (η₁ : proRepFunctor R₁ ⟶ D)
    [hη₁ : IsFormallySmoothNatTrans η₁] (η₂ : proRepFunctor R₂ ⟶ D) :
    ∃ ψ : ∀ n : ℕ, (proRepFunctor R₁).obj (cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n)),
      (∀ n : ℕ, η₁.app _ (ψ n) = η₂.app _ (cnlPowQuotPoint R₂ (n + 1) (Nat.succ_pos n))) ∧
      ∀ n : ℕ, (proRepFunctor R₁).map (cnlPowQuotStepHom R₂ n) (ψ (n + 1)) = ψ n := by
  let Q : ℕ → ArtinLocalAlg O k := fun n ↦ cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n)
  let p : ∀ n : ℕ, (proRepFunctor R₂).obj (Q n) :=
    fun n ↦ cnlPowQuotPoint R₂ (n + 1) (Nat.succ_pos n)
  let qStep : ∀ n : ℕ, Q (n + 1) ⟶ Q n := cnlPowQuotStepHom R₂
  have hbase : ∃ φ₀ : (proRepFunctor R₁).obj (Q 0), η₁.app (Q 0) φ₀ = η₂.app (Q 0) (p 0) :=
    surjective_app_of_isFormallySmoothNatTrans η₁
      ⟨(uniqueProRepFunctorResidue R₁).default⟩ (Q 0) (η₂.app (Q 0) (p 0))
  have hstep : ∀ (n : ℕ) (u : { φ : (proRepFunctor R₁).obj (Q n) //
      η₁.app (Q n) φ = η₂.app (Q n) (p n) }), ∃ φ' : (proRepFunctor R₁).obj (Q (n + 1)),
        (proRepFunctor R₁).map (qStep n) φ' = u.1 ∧
          η₁.app (Q (n + 1)) φ' = η₂.app (Q (n + 1)) (p (n + 1)) := fun n u ↦ by
    have hq_map : (proRepFunctor R₂).map (qStep n) (p (n + 1)) = p n :=
      cnlQuotArtinHom_map_cnlQuotPoint R₂
        (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.le_succ n)))
    have hcompat : η₁.app (Q n) u.1 = D.map (qStep n) (η₂.app (Q (n + 1)) (p (n + 1))) := by
      rw [u.2, ← NatTrans.naturality_apply, hq_map]
    obtain ⟨φ', hφ'⟩ := hη₁.surjective_relativeLiftingMap (qStep n)
      (cnlQuotArtinHom_surjective R₂ _) ⟨(u.1, η₂.app (Q (n + 1)) (p (n + 1))), hcompat⟩
    exact ⟨φ', congrArg (fun z ↦ z.1.1) hφ', congrArg (fun z ↦ z.1.2) hφ'⟩
  let seq : ∀ n : ℕ, { φ : (proRepFunctor R₁).obj (Q n) //
      η₁.app (Q n) φ = η₂.app (Q n) (p n) } :=
    Nat.rec ⟨hbase.choose, hbase.choose_spec⟩ fun n un ↦
      ⟨(hstep n un).choose, (hstep n un).choose_spec.2⟩
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2, fun n ↦ (hstep n (seq n)).choose_spec.1⟩

private theorem exists_adic_lift_of_tower {R₁ R₂ : CNLAlg O k}
    (ψ : ∀ n : ℕ, (proRepFunctor R₁).obj (cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n)))
    (hψ_step : ∀ n : ℕ, (proRepFunctor R₁).map (cnlPowQuotStepHom R₂ n) (ψ (n + 1)) = ψ n)
    (r₁ : R₁.carrier) : ∃ r₂ : R₂.carrier, ∀ n : ℕ,
      (Ideal.Quotient.mk (maximalIdeal R₂.carrier ^ (n + 1)) r₂ :
        R₂.carrier ⧸ maximalIdeal R₂.carrier ^ (n + 1)) = (ψ n).1 r₁ := by
  let 𝔪 := maximalIdeal R₂.carrier
  choose g hg using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (I := 𝔪 ^ (n + 1)) ((ψ n).1 r₁)
  have hstep_sub : ∀ n : ℕ, g n - g (n + 1) ∈ 𝔪 ^ (n + 1) := fun n ↦ by
    have hmap : (cnlPowQuotStepHom R₂ n).hom.left.hom ((ψ (n + 1)).1 r₁) = (ψ n).1 r₁ :=
      DFunLike.congr_fun (congrArg Subtype.val (hψ_step n)) r₁
    rw [← hg (n + 1), ← hg n] at hmap
    exact Ideal.Quotient.eq.mp ((cnlQuotArtinHom_apply_mk R₂ _ (g (n + 1))).symm.trans hmap).symm
  have hcompat : ∀ {m n : ℕ}, m ≤ n → g m - g n ∈ 𝔪 ^ (m + 1) := fun {m n} hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [show g m - g (n + 1) = (g m - g n) + (g n - g (n + 1)) by ring]
      exact add_mem ih (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn) (hstep_sub n))
  obtain ⟨r₂, hr₂⟩ := IsPrecomplete.prec (I := 𝔪) inferInstance (f := g) fun {m n} hmn ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (hcompat hmn)
  refine ⟨r₂, fun n ↦ ?_⟩
  have hr1 : g (n + 1) - r₂ ∈ 𝔪 ^ (n + 1) := by simpa [SModEq.sub_mem] using hr₂ (n + 1)
  have hgn : r₂ - g n ∈ 𝔪 ^ (n + 1) := by
    rw [show r₂ - g n = -((g n - g (n + 1)) + (g (n + 1) - r₂)) by ring]
    exact neg_mem (add_mem (hcompat (Nat.le_succ n)) hr1)
  exact (Ideal.Quotient.eq.mpr hgn).trans (hg n)

private noncomputable def cnlHomOfAdicTower {R₁ R₂ : CNLAlg O k}
    (ψ : ∀ n : ℕ, (proRepFunctor R₁).obj (cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n)))
    (hψ_step : ∀ n : ℕ, (proRepFunctor R₁).map (cnlPowQuotStepHom R₂ n) (ψ (n + 1)) = ψ n) :
    CNLHom R₁ R₂ :=
  let liftFn : R₁.carrier → R₂.carrier :=
    fun r₁ ↦ (exists_adic_lift_of_tower ψ hψ_step r₁).choose
  have hlift : ∀ (r₁ : R₁.carrier) (n : ℕ),
      (Ideal.Quotient.mk (maximalIdeal R₂.carrier ^ (n + 1)) (liftFn r₁) :
        R₂.carrier ⧸ maximalIdeal R₂.carrier ^ (n + 1)) = (ψ n).1 r₁ :=
    fun r₁ ↦ (exists_adic_lift_of_tower ψ hψ_step r₁).choose_spec
  { hom :=
      { toFun := liftFn
        map_one' := R₂.eq_of_mk_pow_succ_eq fun n ↦ (hlift 1 n).trans (map_one _)
        map_mul' := fun a b ↦ R₂.eq_of_mk_pow_succ_eq fun n ↦ by
          rw [hlift (a * b) n, map_mul, map_mul, hlift a n, hlift b n]
          rfl
        map_zero' := R₂.eq_of_mk_pow_succ_eq fun n ↦ (hlift 0 n).trans (map_zero _)
        map_add' := fun a b ↦ R₂.eq_of_mk_pow_succ_eq fun n ↦ by
          rw [hlift (a + b) n, map_add, map_add, hlift a n, hlift b n]
          rfl
        commutes' := fun c ↦ R₂.eq_of_mk_pow_succ_eq fun n ↦
          (hlift (algebraMap O R₁.carrier c) n).trans ((ψ n).1.commutes c) }
    aug_comp := AlgHom.ext fun r₁ ↦
      (cnlQuotArtin_augmentation_mk R₂ (maximalIdeal R₂.carrier ^ 1)
        (Ideal.pow_le_self one_ne_zero) ⟨1, le_rfl⟩ (liftFn r₁)).symm.trans
        ((congrArg (cnlPowQuotArtin R₂ 1 le_rfl).augmentation (hlift r₁ 0)).trans
          (proRepFunctor_augmentation_apply (ψ 0) r₁)) }

private theorem cnlHomOfAdicTower_mk_pow_succ {R₁ R₂ : CNLAlg O k}
    (ψ : ∀ n : ℕ, (proRepFunctor R₁).obj (cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n)))
    (hψ_step : ∀ n : ℕ, (proRepFunctor R₁).map (cnlPowQuotStepHom R₂ n) (ψ (n + 1)) = ψ n)
    (r₁ : R₁.carrier) (n : ℕ) :
    (Ideal.Quotient.mk (maximalIdeal R₂.carrier ^ (n + 1))
      ((cnlHomOfAdicTower ψ hψ_step).hom r₁) :
      R₂.carrier ⧸ maximalIdeal R₂.carrier ^ (n + 1)) = (ψ n).1 r₁ :=
  (exists_adic_lift_of_tower ψ hψ_step r₁).choose_spec n

/-- **Adic Lifting of Hull Morphisms**: if `D` satisfies `(H0)`, `η₁ : proRepFunctor R₁ ⟶ D` is
formally smooth, and `η₂ : proRepFunctor R₂ ⟶ D` is any natural transformation, then there exists
`f : CNLHom R₁ R₂` satisfying `natTransOfCNLHom f ≫ η₁ = η₂`. -/
theorem exists_cnlHom_comp_eq_of_isFormallySmoothNatTrans {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] {R₁ R₂ : CNLAlg O k} (η₁ : proRepFunctor R₁ ⟶ D)
    [IsFormallySmoothNatTrans η₁] (η₂ : proRepFunctor R₂ ⟶ D) :
    ∃ f : CNLHom R₁ R₂, natTransOfCNLHom f ≫ η₁ = η₂ := by
  obtain ⟨ψ, hψ_app, hψ_step⟩ := exists_compatible_adic_tower η₁ η₂
  let f := cnlHomOfAdicTower ψ hψ_step
  have hf_pt : ∀ n : ℕ, (natTransOfCNLHom f).app
      (cnlPowQuotArtin R₂ (n + 1) (Nat.succ_pos n))
      (cnlPowQuotPoint R₂ (n + 1) (Nat.succ_pos n)) = ψ n :=
    fun n ↦ Subtype.ext (AlgHom.ext fun r₁ ↦ cnlHomOfAdicTower_mk_pow_succ ψ hψ_step r₁ n)
  refine ⟨f, NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)⟩
  obtain ⟨N, hN1, hpow⟩ := exists_pos_maximalIdeal_pow_eq_bot A
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  have hn_pos : 1 ≤ n + 1 := Nat.succ_pos n
  obtain ⟨h, hh, _⟩ := existsUnique_factor_cnlPowQuotArtin φ hn_pos hpow
  let p_n := cnlPowQuotPoint R₂ (n + 1) hn_pos
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hh,
    NatTrans.naturality_apply (natTransOfCNLHom f) h p_n, hf_pt n,
    NatTrans.naturality_apply η₁ h (ψ n), hψ_app n, ← NatTrans.naturality_apply η₂ h p_n]
end AdicMorphismLifting

section SchlessingerLemmaOneOne
variable {O k : Type u} [CommRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]
/-- Duality pairing between `TangentSpace.mapLinear (natTransOfCNLHom f)` and `ReducedCotangent.map
f`. -/
theorem proRepTangentEquiv_mapLinear_natTransOfCNLHom {R₁ R₂ : CNLAlg O k} (f : CNLHom R₁ R₂)
    (v : TangentSpace (proRepFunctor R₂)) (q : ReducedCotangent O R₁) :
    proRepTangentEquiv O R₁ (TangentSpace.mapLinear (natTransOfCNLHom f) v) q =
      proRepTangentEquiv O R₂ v (ReducedCotangent.map (O := O) f q) := by
  obtain ⟨x, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R₁ q
  rfl

/-- Injectivity of `TangentSpace.mapLinear (natTransOfCNLHom f)` implies surjectivity of
`ReducedCotangent.map f`. -/
theorem surjective_reducedCotangentMap_of_injective_mapLinear {R₁ R₂ : CNLAlg O k}
    (f : CNLHom R₁ R₂) (hinj : Function.Injective (TangentSpace.mapLinear (natTransOfCNLHom f))) :
    Function.Surjective (ReducedCotangent.map (O := O) f) := by
  intro q
  by_contra hnot
  have hnot_mem : q ∉ LinearMap.range (ReducedCotangent.map (O := O) f) := hnot
  obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot_mem
  let v : TangentSpace (proRepFunctor R₂) := (proRepTangentEquiv O R₂).symm ℓ
  have hv_eq : proRepTangentEquiv O R₂ v = ℓ := (proRepTangentEquiv O R₂).apply_symm_apply ℓ
  have hzero_img : TangentSpace.mapLinear (natTransOfCNLHom f) v = 0 := by
    apply (proRepTangentEquiv O R₁).injective
    rw [map_zero]
    ext u
    rw [proRepTangentEquiv_mapLinear_natTransOfCNLHom, hv_eq, LinearMap.zero_apply]
    exact hℓ_ker ⟨u, rfl⟩
  have hv0 : v = 0 := hinj (hzero_img.trans (map_zero _).symm)
  rw [hv0, map_zero] at hv_eq
  exact hℓ_ne (congrArg (fun g : Module.Dual k (ReducedCotangent O R₂) ↦ g q) hv_eq.symm)

private lemma exists_base_maximalIdeal_approx (R : CNLAlg O k) {b : R.carrier}
    (hb : b ∈ Ideal.map (algebraMap O R.carrier) (maximalIdeal O)) :
    ∃ m₀ ∈ maximalIdeal O, b - algebraMap O R.carrier m₀ ∈ maximalIdeal R.carrier ^ 2 := by
  refine Submodule.span_induction
    (p := fun x _ ↦
      ∃ m₀ ∈ maximalIdeal O, x - algebraMap O R.carrier m₀ ∈ maximalIdeal R.carrier ^ 2)
    (fun x hx ↦ ?_) ⟨0, zero_mem _, by simp⟩
    (fun u v _ _ ⟨m₁, hm₁, hu⟩ ⟨m₂, hm₂, hv⟩ ↦ ⟨m₁ + m₂, add_mem hm₁ hm₂, by
      rw [map_add, show u + v - (algebraMap O R.carrier m₁ + algebraMap O R.carrier m₂) =
        (u - algebraMap O R.carrier m₁) + (v - algebraMap O R.carrier m₂) by ring]
      exact add_mem hu hv⟩)
    (fun r u _ ⟨m₁, hm₁, hu⟩ ↦ ?_) hb
  · obtain ⟨m₀, hm₀, rfl⟩ := hx
    exact ⟨m₀, hm₀, by simp⟩
  · obtain ⟨o, ho⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug r)
    refine ⟨o * m₁, Ideal.mul_mem_left _ o hm₁, ?_⟩
    have hr_sub : r - algebraMap O R.carrier o ∈ maximalIdeal R.carrier := by
      rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes, ho, sub_self]
    have hm₁_max : algebraMap O R.carrier m₁ ∈ maximalIdeal R.carrier :=
      R.map_maximalIdeal_base_le (Ideal.mem_map_of_mem _ hm₁)
    have hprod : (r - algebraMap O R.carrier o) * algebraMap O R.carrier m₁ ∈
        maximalIdeal R.carrier ^ 2 :=
      (pow_two (maximalIdeal R.carrier)).symm ▸ Ideal.mul_mem_mul hr_sub hm₁_max
    rw [map_mul, show r • u - algebraMap O R.carrier o * algebraMap O R.carrier m₁ =
      r * (u - algebraMap O R.carrier m₁) +
        (r - algebraMap O R.carrier o) * algebraMap O R.carrier m₁ by
      change r * u - _ = _
      ring]
    exact add_mem (Ideal.mul_mem_left _ r hu) hprod

private def iterCNLRingEnd {S : Type*} [CommRing S] (f : S →+* S) : ℕ → (S →+* S)
  | 0 => RingHom.id S
  | n + 1 => f.comp (iterCNLRingEnd f n)

private lemma iterCNLRingEnd_surjective {S : Type*} [CommRing S] {f : S →+* S}
    (hf : Function.Surjective f) : ∀ n : ℕ, Function.Surjective (iterCNLRingEnd f n)
  | 0 => Function.surjective_id
  | n + 1 => hf.comp (iterCNLRingEnd_surjective hf n)

private lemma injective_of_surjective_noetherian_end {S : Type*} [CommRing S] [IsNoetherianRing S]
    {f : S →+* S} (hf : Function.Surjective f) : Function.Injective f := by
  let K : ℕ →o Ideal S :=
    { toFun := fun n ↦ RingHom.ker (iterCNLRingEnd f n)
      monotone' := monotone_nat_of_le_succ fun n x hx ↦ by
        rw [RingHom.mem_ker] at hx ⊢
        change f (iterCNLRingEnd f n x) = 0
        rw [hx, map_zero] }
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  have hstab : RingHom.ker (iterCNLRingEnd f (m + 1)) = RingHom.ker (iterCNLRingEnd f m) :=
    (hm (m + 1) (Nat.le_succ m)).symm
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := iterCNLRingEnd_surjective hf m x
  have hy : y ∈ RingHom.ker (iterCNLRingEnd f (m + 1)) := RingHom.mem_ker.mpr hx
  rw [hstab, RingHom.mem_ker] at hy
  exact hy ▸ Ideal.zero_mem ⊥

/-- **Schlessinger's Lemma 1.1 (Cotangent Form)**: any endomorphism `w : CNLHom R R` of `R : CNLAlg
O k` inducing a surjective map on `ReducedCotangent O R` is bijective on `R.carrier`. -/
theorem bijective_cnlHom_of_surjective_cotangentMap {R : CNLAlg O k} (w : CNLHom R R)
    (hsurj_cot : Function.Surjective (ReducedCotangent.map (O := O) w)) :
    Function.Bijective w.hom := by
  let 𝔪 := maximalIdeal R.carrier
  have hw_pow : ∀ (n : ℕ) {x : R.carrier}, x ∈ 𝔪 ^ n → w.hom x ∈ 𝔪 ^ n := fun n x hx ↦ by
    have hpow := Ideal.pow_right_mono w.map_maximalIdeal_le n
    rw [← Ideal.map_pow] at hpow
    exact hpow (Ideal.mem_map_of_mem w.hom.toRingHom hx)
  let approxIdeal : ℕ → Ideal R.carrier := fun n ↦
    { carrier := { x : R.carrier | x ∈ 𝔪 ^ n ∧ ∃ y ∈ 𝔪 ^ n, x - w.hom y ∈ 𝔪 ^ (n + 1) }
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun {x₁ x₂} ⟨hx₁, y₁, hy₁, hd₁⟩ ⟨hx₂, y₂, hy₂, hd₂⟩ ↦
        ⟨add_mem hx₁ hx₂, y₁ + y₂, add_mem hy₁ hy₂, by
          rw [map_add, show x₁ + x₂ - (w.hom y₁ + w.hom y₂) =
            (x₁ - w.hom y₁) + (x₂ - w.hom y₂) by ring]
          exact add_mem hd₁ hd₂⟩
      smul_mem' := fun s {x} ⟨hx, y, hy, hd⟩ ↦ by
        rw [smul_eq_mul]
        obtain ⟨o, ho⟩ := IsResidueAlgebra.surjective (O := O) (k := k) (R.aug s)
        refine ⟨Ideal.mul_mem_left _ s hx, algebraMap O R.carrier o * y,
          Ideal.mul_mem_left _ _ hy, ?_⟩
        have hs_sub : s - algebraMap O R.carrier o ∈ 𝔪 := by
          rw [← CNLAlg.aug_eq_zero_iff, map_sub, R.aug.commutes, ho, sub_self]
        rw [map_mul, w.hom.commutes,
          show s * x - algebraMap O R.carrier o * w.hom y =
            algebraMap O R.carrier o * (x - w.hom y) + (s - algebraMap O R.carrier o) * x by ring]
        refine add_mem (Ideal.mul_mem_left _ _ hd) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hs_sub hx }
  have happrox_one : 𝔪 ≤ approxIdeal 1 := fun x hx ↦ by
    obtain ⟨q, hq⟩ := hsurj_cot (ReducedCotangent.mk (O := O) R ⟨x, hx⟩)
    obtain ⟨u, rfl⟩ := ReducedCotangent.mk_surjective (O := O) R q
    rw [ReducedCotangent.map_mk] at hq
    have hmem_cot : x - w.hom u.1 ∈ cotangentSubideal O R :=
      ReducedCotangent.mk_eq_mk_iff.mp hq.symm
    obtain ⟨b, hb, z₁, hz₁, hbz⟩ := Submodule.mem_sup.mp hmem_cot
    obtain ⟨m₀, hm₀, hbm₀⟩ := exists_base_maximalIdeal_approx R hb
    have hm₀_max : algebraMap O R.carrier m₀ ∈ 𝔪 :=
      R.map_maximalIdeal_base_le (Ideal.mem_map_of_mem _ hm₀)
    have hy_mem : u.1 + algebraMap O R.carrier m₀ ∈ 𝔪 ^ 1 := by
      rw [pow_one]
      exact add_mem u.2 hm₀_max
    refine ⟨by rwa [pow_one], u.1 + algebraMap O R.carrier m₀, hy_mem, ?_⟩
    rw [map_add, w.hom.commutes,
      show x - (w.hom u.1 + algebraMap O R.carrier m₀) =
        (x - w.hom u.1) - algebraMap O R.carrier m₀ by ring,
      ← hbz, show b + z₁ - algebraMap O R.carrier m₀ =
        (b - algebraMap O R.carrier m₀) + z₁ by ring]
    exact add_mem hbm₀ hz₁
  have happrox_mul : ∀ n : ℕ, approxIdeal 1 * approxIdeal n ≤ approxIdeal (n + 1) := fun n ↦ by
    rw [Ideal.mul_le]
    rintro a ⟨ha, u, hu, hdu⟩ b ⟨hb, v, hv, hdv⟩
    rw [pow_one] at ha hu
    have hab : a * b ∈ 𝔪 ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha hb
    have huv : u * v ∈ 𝔪 ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hu hv
    refine ⟨hab, u * v, huv, ?_⟩
    rw [map_mul, show a * b - w.hom u * w.hom v =
      (a - w.hom u) * b + w.hom u * (b - w.hom v) by ring]
    have h1 : (a - w.hom u) * b ∈ 𝔪 ^ (n + 2) :=
      (show n + 2 = 2 + n by omega) ▸ (pow_add 𝔪 2 n).symm ▸ Ideal.mul_mem_mul hdu hb
    have h2 : w.hom u * (b - w.hom v) ∈ 𝔪 ^ (n + 2) :=
      (show n + 2 = 1 + (n + 1) by omega) ▸ (pow_add 𝔪 1 (n + 1)).symm ▸
        (pow_one 𝔪).symm ▸ Ideal.mul_mem_mul (w.mem_maximalIdeal hu) hdv
    exact add_mem h1 h2
  have hpow_le_approx : ∀ n : ℕ, 𝔪 ^ n ≤ approxIdeal n := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact ⟨by simp, 1, by simp, by simp⟩
    | succ n ih =>
      exact (pow_succ' 𝔪 n).symm ▸ (Ideal.mul_mono happrox_one ih).trans (happrox_mul n)
  have hsurj : Function.Surjective w.hom := fun s ↦ by
    have hstep : ∀ (n : ℕ) (r : R.carrier), r ∈ 𝔪 ^ n → ∃ y ∈ 𝔪 ^ n, r - w.hom y ∈ 𝔪 ^ (n + 1) :=
      fun n r hr ↦ (hpow_le_approx n hr).2
    let rem : ∀ n : ℕ, { r : R.carrier // r ∈ 𝔪 ^ n } := fun n ↦
      Nat.rec ⟨s, by simp⟩ (fun m rm ↦
        ⟨rm.1 - w.hom (hstep m rm.1 rm.2).choose, (hstep m rm.1 rm.2).choose_spec.2⟩) n
    let ySeq : ℕ → R.carrier := fun m ↦ (hstep m (rem m).1 (rem m).2).choose
    have hy_mem : ∀ m : ℕ, ySeq m ∈ 𝔪 ^ m := fun m ↦ (hstep m (rem m).1 (rem m).2).choose_spec.1
    let partSum : ℕ → R.carrier := fun n ↦ ∑ m ∈ Finset.range n, ySeq m
    have hrem_eq : ∀ n : ℕ, s - w.hom (partSum n) = (rem n).1 := fun n ↦ by
      induction n with
      | zero => simp [partSum, rem]
      | succ n ih =>
        rw [show partSum (n + 1) = partSum n + ySeq n from Finset.sum_range_succ ySeq n,
          map_add, ← sub_sub, ih]
    have hcauchy : ∀ {m n : ℕ}, m ≤ n → partSum m - partSum n ∈ 𝔪 ^ m := fun {m n} hmn ↦ by
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        rw [show partSum (n + 1) = partSum n + ySeq n from Finset.sum_range_succ ySeq n,
          show partSum m - (partSum n + ySeq n) = (partSum m - partSum n) - ySeq n by ring]
        exact sub_mem ih (Ideal.pow_le_pow_right hmn (hy_mem n))
    obtain ⟨t, ht⟩ := IsPrecomplete.prec (I := 𝔪) inferInstance (f := partSum) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact hcauchy hmn
    refine ⟨t, eq_comm.mp (sub_eq_zero.mp (IsHausdorff.haus' (I := 𝔪) (s - w.hom t) fun n ↦ ?_))⟩
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have htn : partSum n - t ∈ 𝔪 ^ n := by simpa [SModEq.sub_mem] using ht n
    have hwtn : w.hom (partSum n) - w.hom t ∈ 𝔪 ^ n := (map_sub w.hom _ _) ▸ hw_pow n htn
    have hsn : s - w.hom (partSum n) ∈ 𝔪 ^ n := (hrem_eq n).symm ▸ (rem n).2
    rw [show s - w.hom t = (s - w.hom (partSum n)) + (w.hom (partSum n) - w.hom t) by ring]
    exact add_mem hsn hwtn
  exact ⟨injective_of_surjective_noetherian_end (f := w.hom.toRingHom) hsurj, hsurj⟩

/-- **Schlessinger's Lemma 1.1 (Injective Differential Form)**: if `w : CNLHom R R` induces an
injective map on `TangentSpace (proRepFunctor R)`, then `w.hom` is bijective. -/
theorem bijective_cnlHom_of_injective_mapLinear {R : CNLAlg O k} (w : CNLHom R R)
    (hinj : Function.Injective (TangentSpace.mapLinear (natTransOfCNLHom w))) :
    Function.Bijective w.hom :=
  bijective_cnlHom_of_surjective_cotangentMap w
    (surjective_reducedCotangentMap_of_injective_mapLinear w hinj)

/-- **Schlessinger's Lemma 1.1 (Tangent-Identity Form)**: if `w : CNLHom R R` induces the identity
on `TangentSpace (proRepFunctor R)`, then `w.hom` is bijective. -/
theorem bijective_cnlHom_of_tangent_id {R : CNLAlg O k} (w : CNLHom R R)
    (hid : TangentSpace.mapLinear (natTransOfCNLHom w) = LinearMap.id) :
    Function.Bijective w.hom :=
  bijective_cnlHom_of_injective_mapLinear w fun _ _ h ↦ by simpa [hid] using h

/-- Upgrade any `w : CNLHom R R` inducing the identity on `TangentSpace` to `CNLEquiv R R`. -/
noncomputable def cnlEquivOfTangentId {R : CNLAlg O k} (w : CNLHom R R)
    (hid : TangentSpace.mapLinear (natTransOfCNLHom w) = LinearMap.id) : CNLEquiv R R where
  equiv := AlgEquiv.ofBijective w.hom (bijective_cnlHom_of_tangent_id w hid)
  aug_comp := w.aug_comp
end SchlessingerLemmaOneOne

section MiniversalHullIsomorphism
variable {O k : Type u} [CommRing O] [IsLocalRing O] [Field k] [Algebra O k]
  [IsResidueAlgebra O k]
/-- **Uniqueness of Miniversal Hulls Up to `CNLEquiv` (Schlessinger 1968, Proposition 2.9)**: any
two miniversal hulls `(R₁, η₁)` and `(R₂, η₂)` of `D` are isomorphic via `e : CNLEquiv R₁ R₂`
compatible with `η₁` and `η₂`, with `finrank k (ReducedCotangent O R₁) = finrank k t_D`. -/
theorem exists_cnlEquiv_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] {R₁ R₂ : CNLAlg O k}
    (η₁ : proRepFunctor R₁ ⟶ D) (η₂ : proRepFunctor R₂ ⟶ D)
    [h₁ : IsMiniversalHull η₁] [h₂ : IsMiniversalHull η₂] :
    ∃ e : CNLEquiv R₁ R₂,
      (natIsoOfCNLEquiv e).hom ≫ η₁ = η₂ ∧
        (natIsoOfCNLEquiv e.symm).hom ≫ η₂ = η₁ ∧
          Module.finrank k (ReducedCotangent O R₁) = Module.finrank k (TangentSpace D) := by
  obtain ⟨f, hf⟩ := exists_cnlHom_comp_eq_of_isFormallySmoothNatTrans η₁ η₂
  obtain ⟨g, hg⟩ := exists_cnlHom_comp_eq_of_isFormallySmoothNatTrans η₂ η₁
  have hgf_comp : natTransOfCNLHom (g.comp f) ≫ η₁ = η₁ := by
    rw [natTransOfCNLHom_comp, Category.assoc, hf, hg]
  have hfg_comp : natTransOfCNLHom (f.comp g) ≫ η₂ = η₂ := by
    rw [natTransOfCNLHom_comp, Category.assoc, hg, hf]
  have h₁_inj : Function.Injective (TangentSpace.mapLinear η₁) :=
    (schlessingerDifferential_eq_mapLinear η₁ ▸ h₁.bijective_differential).1
  have h₂_inj : Function.Injective (TangentSpace.mapLinear η₂) :=
    (schlessingerDifferential_eq_mapLinear η₂ ▸ h₂.bijective_differential).1
  have hgf_id : TangentSpace.mapLinear (natTransOfCNLHom (g.comp f)) = LinearMap.id :=
    LinearMap.ext fun v ↦ h₁_inj <| by
      have hv := congrArg (fun θ ↦ TangentSpace.mapLinear θ v) hgf_comp
      rw [TangentSpace.mapLinear_comp, LinearMap.comp_apply] at hv
      exact hv
  have hfg_id : TangentSpace.mapLinear (natTransOfCNLHom (f.comp g)) = LinearMap.id :=
    LinearMap.ext fun v ↦ h₂_inj <| by
      have hv := congrArg (fun θ ↦ TangentSpace.mapLinear θ v) hfg_comp
      rw [TangentSpace.mapLinear_comp, LinearMap.comp_apply] at hv
      exact hv
  have hgf_bij : Function.Bijective (g.hom.comp f.hom) :=
    bijective_cnlHom_of_tangent_id (g.comp f) hgf_id
  have hfg_bij : Function.Bijective (f.hom.comp g.hom) :=
    bijective_cnlHom_of_tangent_id (f.comp g) hfg_id
  have hf_bij : Function.Bijective f.hom :=
    ⟨Function.Injective.of_comp (f := g.hom) hgf_bij.1,
     Function.Surjective.of_comp (g := g.hom) hfg_bij.2⟩
  let e : CNLEquiv R₁ R₂ := ⟨AlgEquiv.ofBijective f.hom hf_bij, f.aug_comp⟩
  have he_hom : (natIsoOfCNLEquiv e).hom ≫ η₁ = η₂ := by
    have hto : e.toCNLHom = f := CNLHom.ext (AlgHom.ext fun _ ↦ rfl)
    change natTransOfCNLHom e.toCNLHom ≫ η₁ = η₂
    rw [hto, hf]
  have he_symm : (natIsoOfCNLEquiv e.symm).hom ≫ η₂ = η₁ := by
    have hinv : (natIsoOfCNLEquiv e.symm).hom = (natIsoOfCNLEquiv e).inv :=
      NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subtype.ext (AlgHom.ext fun _ ↦ rfl))
    rw [hinv, ← he_hom, ← Category.assoc, (natIsoOfCNLEquiv e).inv_hom_id, Category.id_comp]
  exact ⟨e, he_hom, he_symm, finrank_reducedCotangent_of_isMiniversalHull R₁ η₁⟩

/-- Any miniversal hull `(R, η)` of `D` is isomorphic in `CNLAlg O k` to `schlessingerHullCNLAlg
D`. -/
noncomputable def schlessingerHullEquivOfMiniversal [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] : CNLEquiv R (schlessingerHullCNLAlg D) :=
  (exists_cnlEquiv_of_isMiniversalHull η (schlessingerHullNatTrans D)).choose

/-- Hull-morphism compatibility for `schlessingerHullEquivOfMiniversal R η`. -/
theorem schlessingerHullEquivOfMiniversal_comp [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] (R : CNLAlg O k) (η : proRepFunctor R ⟶ D)
    [IsMiniversalHull η] :
    (natIsoOfCNLEquiv (schlessingerHullEquivOfMiniversal R η)).hom ≫ η =
      schlessingerHullNatTrans D :=
  (exists_cnlEquiv_of_isMiniversalHull η (schlessingerHullNatTrans D)).choose_spec.1
end MiniversalHullIsomorphism
end HullUniqueness

/-! ### 3. Schlessinger's Criterion, Obstruction Presentations, and Krull Dimension Bounds -/

section SchlessingerCriterionAndPresentations
section CanonicalProYonedaUniqueness
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- **Canonical Pro-Yoneda Uniqueness of Pro-Representations**
(`\label{thm:ml-schlessinger-criterion}` (2)): unique `e : CNLEquiv R₁ R₂` compatible with `iso₁`
and `iso₂`. -/
theorem existsUnique_cnlEquiv_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    {R₁ R₂ : CNLAlg O k} (iso₁ : proRepFunctor R₁ ≅ D) (iso₂ : proRepFunctor R₂ ≅ D) :
    ∃! e : CNLEquiv R₁ R₂, (natIsoOfCNLEquiv e).hom ≫ iso₁.hom = iso₂.hom := by
  let θ : proRepFunctor R₂ ≅ proRepFunctor R₁ := iso₂ ≪≫ iso₁.symm
  let e₀ : CNLEquiv R₁ R₂ := (proYonedaIsoEquiv R₂ R₁).symm θ
  have he₀ : natIsoOfCNLEquiv e₀ = θ := (proYonedaIsoEquiv R₂ R₁).apply_symm_apply θ
  refine ⟨e₀, ?_, fun e he ↦ (proYonedaIsoEquiv R₂ R₁).injective ?_⟩
  · dsimp only
    rw [he₀]
    change (iso₂.hom ≫ iso₁.inv) ≫ iso₁.hom = iso₂.hom
    rw [Category.assoc, iso₁.inv_hom_id, Category.comp_id]
  · change natIsoOfCNLEquiv e = natIsoOfCNLEquiv e₀
    rw [he₀]
    refine Iso.ext ?_
    rw [← Category.comp_id (natIsoOfCNLEquiv e).hom, ← iso₁.hom_inv_id, ← Category.assoc, he]
    rfl
end CanonicalProYonedaUniqueness

section MainCriteriaAndPresentations
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
/-- **Schlessinger's Miniversal Hull Criterion** (`\label{thm:ml-schlessinger-criterion}` (1)):
under `(H0)` and `(H2)`, `D` admits a miniversal hull in `CNLAlg O k` iff `(H1)` and `(H3)` hold. -/
theorem exists_miniversalHull_iff_h1_and_h3 (D : ArtinLocalAlg O k ⥤ Type u)
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] :
    (∃ (R : CNLAlg O k) (η : proRepFunctor R ⟶ D), IsMiniversalHull η) ↔
      HasSchlessingerH1 D ∧ HasSchlessingerH3 D :=
  ⟨fun ⟨R, η, hη⟩ ↦ let _ := hη
    ⟨hasSchlessingerH1_of_isMiniversalHull R η, hasSchlessingerH3_of_isMiniversalHull R η⟩,
   fun ⟨h1, h3⟩ ↦ let _ := h1
    let _ := h3
    ⟨schlessingerHullCNLAlg D, schlessingerHullNatTrans D,
      instIsMiniversalHullSchlessingerHullNatTrans D⟩⟩

/-- `D` is pro-representable in `CNLAlg O k` iff `(H1)`–`(H4)` hold (since `(H3)` implies `(H0)`).
-/
theorem exists_proRepresentable_iff_h1_to_h4 (D : ArtinLocalAlg O k ⥤ Type u) :
    (∃ R : CNLAlg O k, Nonempty (proRepFunctor R ≅ D)) ↔
      HasSchlessingerH1 D ∧ HasSchlessingerH2 D ∧ HasSchlessingerH3 D ∧ HasSchlessingerH4 D := by
  refine ⟨fun ⟨R, ⟨iso⟩⟩ ↦ ⟨hasSchlessingerH1_of_proRepresentable R iso,
    hasSchlessingerH2_of_proRepresentable R iso, hasSchlessingerH3_of_proRepresentable R iso,
    hasSchlessingerH4_of_proRepresentable R iso⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  let _ := h1
  let _ := h2
  let _ := h3
  let _ := h4
  exact ⟨schlessingerHullCNLAlg D, ⟨schlessingerHullNatIso D⟩⟩

/-- **Schlessinger's Pro-Representability Criterion** (`\label{thm:ml-schlessinger-criterion}` (2),
Schlessinger 1968, Theorem 2.11): `D` is pro-representable in `CNLAlg O k` iff `(H0)`–`(H4)` hold.
-/
theorem exists_proRepresentable_iff_schlessinger (D : ArtinLocalAlg O k ⥤ Type u) :
    (∃ R : CNLAlg O k, Nonempty (proRepFunctor R ≅ D)) ↔
      HasSchlessingerH0 D ∧ (HasSchlessingerH1 D ∧ HasSchlessingerH2 D ∧
        HasSchlessingerH3 D ∧ HasSchlessingerH4 D) :=
  ⟨fun ⟨R, ⟨iso⟩⟩ ↦ ⟨hasSchlessingerH0_of_proRepresentable R iso,
      (exists_proRepresentable_iff_h1_to_h4 D).mp ⟨R, ⟨iso⟩⟩⟩,
   fun ⟨_, hrest⟩ ↦ (exists_proRepresentable_iff_h1_to_h4 D).mpr hrest⟩

/-- Definitional identification `mvPowerSeriesCNLAlg O k d = presMvPowerSeriesCNLAlg O k d`. -/
theorem mvPowerSeriesCNLAlg_eq_pres (d : ℕ) :
    mvPowerSeriesCNLAlg O k d = presMvPowerSeriesCNLAlg O k d := rfl

/-- Definitional identification of `schlessingerHullCNLAlg D` with the `presMvPowerSeriesCNLAlg`
quotient by `schlessingerHullIdeal D`. -/
theorem schlessingerHullCNLAlg_eq_presQuotient (D : ArtinLocalAlg O k ⥤ Type u)
    [HasSchlessingerH1 D] [HasSchlessingerH3 D] :
    schlessingerHullCNLAlg D =
      (presMvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D))).quotient
        (schlessingerHullIdeal D)
        ((schlessingerHullIdeal_le_firstOrder D).trans (firstOrderMvIdeal_le_maximalIdeal O _)) :=
  rfl

/-- Bound `finrank k (RelationsCotangent O k (schlessingerHullIdeal D)) ≤ finrank k V`. -/
theorem finrank_relationsCotangent_schlessingerHullIdeal_le {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH1 D] [HasSchlessingerH3 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete) :
    Module.finrank k (RelationsCotangent O k (schlessingerHullIdeal D)) ≤ Module.finrank k V :=
  let η₀ : proRepFunctor ((presMvPowerSeriesCNLAlg O k
      (Module.finrank k (TangentSpace D))).quotient (schlessingerHullIdeal D)
      ((schlessingerHullIdeal_le_firstOrder D).trans
        (firstOrderMvIdeal_le_maximalIdeal O _))) ⟶ D := schlessingerHullNatTrans D
  let _ : IsFormallySmoothNatTrans η₀ := instIsFormallySmoothNatTransSchlessingerHullNatTrans D
  finrank_relationsCotangent_le_obstruction O_D hO (schlessingerHullIdeal D)
    (schlessingerHullIdeal_le_firstOrder D) η₀

/-- **Universal Miniversal Hull Obstruction Presentation** (`\label{thm:ml-schlessinger-criterion}`
(3)): every miniversal hull `(R, η)` of `D` with complete obstruction space `V` is isomorphic in
`CNLAlg O k` to `O⟦X₁, …, X_{d₁}⟧ ⧸ (f₁, …, f_{d₂})` with `f_j ∈ firstOrderMvIdeal O d₁`. -/
theorem exists_miniversalHull_obstruction_presentation {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    let d₁ := Module.finrank k (TangentSpace D)
    let d₂ := Module.finrank k V
    ∃ (f : Fin d₂ → MvPowerSeries (Fin d₁) O) (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁),
      Nonempty (CNLEquiv R (mvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
        ((span_range_le_firstOrderMvIdeal hf).trans
          (firstOrderMvIdeal_le_maximalIdeal O d₁)))) := by
  let _ : HasSchlessingerH1 D := hasSchlessingerH1_of_isMiniversalHull R η
  let _ : HasSchlessingerH3 D := hasSchlessingerH3_of_isMiniversalHull R η
  let η₀ : proRepFunctor ((presMvPowerSeriesCNLAlg O k
      (Module.finrank k (TangentSpace D))).quotient (schlessingerHullIdeal D)
      ((schlessingerHullIdeal_le_firstOrder D).trans
        (firstOrderMvIdeal_le_maximalIdeal O _))) ⟶ D := schlessingerHullNatTrans D
  let _ : IsFormallySmoothNatTrans η₀ := instIsFormallySmoothNatTransSchlessingerHullNatTrans D
  obtain ⟨f, hf, _, ⟨e₂⟩⟩ := exists_obstruction_presentation_cnlEquiv O_D hO
    (schlessingerHullIdeal D) (schlessingerHullIdeal_le_firstOrder D) η₀
  exact ⟨f, hf, ⟨(schlessingerHullEquivOfMiniversal R η).trans e₂⟩⟩

/-- `IsObstructedPresentation` instance producer for any miniversal hull `(R, η)` of `D`. -/
theorem isObstructedPresentation_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    IsObstructedPresentation O (Module.finrank k (TangentSpace D)) (Module.finrank k V)
      R.carrier := by
  obtain ⟨f, hf, ⟨e⟩⟩ := exists_miniversalHull_obstruction_presentation O_D hO R η
  let _ := IsObstructedPresentation.quotient_span_range
    (fun j ↦ firstOrderMvIdeal_le_maximalIdeal O _ (hf j))
  let eAlg : (MvPowerSeries (Fin (Module.finrank k (TangentSpace D))) O ⧸
      Ideal.span (Set.range f)) ≃ₐ[O] R.carrier := e.symm.equiv
  exact IsObstructedPresentation.of_algEquiv eAlg

/-- **Krull Dimension Bound for Miniversal Hulls (`WithBot ℕ∞` Form)**
(`\label{thm:ml-schlessinger-criterion}` (3)): `ringKrullDim O + d₁ ≤ ringKrullDim R.carrier + d₂`.
-/
theorem ringKrullDim_add_le_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    ringKrullDim O + (Module.finrank k (TangentSpace D) : WithBot ℕ∞) ≤
      ringKrullDim R.carrier + (Module.finrank k V : WithBot ℕ∞) :=
  let _ := isObstructedPresentation_of_isMiniversalHull O_D hO R η
  IsObstructedPresentation.ringKrullDim_add_le (O := O)
    (Module.finrank k (TangentSpace D)) (Module.finrank k V) R.carrier

/-- **Natural-Number Krull Dimension Bound**: `krullDimNat O + d₁ ≤ krullDimNat R.carrier + d₂`. -/
theorem krullDimNat_add_le_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    krullDimNat O + Module.finrank k (TangentSpace D) ≤
      krullDimNat R.carrier + Module.finrank k V := by
  have hcast := ringKrullDim_add_le_of_isMiniversalHull O_D hO R η
  rw [← natCast_krullDimNat O, ← natCast_krullDimNat R.carrier,
    ← Nat.cast_add, ← Nat.cast_add] at hcast
  exact_mod_cast hcast

/-- **Integer Krull Dimension Bound**: `(krullDimNat O : ℤ) + d₁ - d₂ ≤ krullDimNat R.carrier`. -/
theorem krullDimNat_add_sub_le_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    (krullDimNat O : ℤ) + (Module.finrank k (TangentSpace D) : ℤ) -
      (Module.finrank k V : ℤ) ≤ (krullDimNat R.carrier : ℤ) :=
  let _ := isObstructedPresentation_of_isMiniversalHull O_D hO R η
  IsObstructedPresentation.krullDimNat_add_sub_le (O := O)
    (Module.finrank k (TangentSpace D)) (Module.finrank k V) R.carrier

/-- **Unobstructed Smoothness (`[Subsingleton V]`)**: `CNLEquiv R (mvPowerSeriesCNLAlg O k d₁)`. -/
noncomputable def unobstructedMiniversalHullCNLEquiv {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    CNLEquiv R (mvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D))) :=
  let _ : HasSchlessingerH1 D := hasSchlessingerH1_of_isMiniversalHull R η
  let _ : HasSchlessingerH3 D := hasSchlessingerH3_of_isMiniversalHull R η
  let η₀ : proRepFunctor ((presMvPowerSeriesCNLAlg O k
      (Module.finrank k (TangentSpace D))).quotient (schlessingerHullIdeal D)
      ((schlessingerHullIdeal_le_firstOrder D).trans
        (firstOrderMvIdeal_le_maximalIdeal O _))) ⟶ D := schlessingerHullNatTrans D
  let _ : IsFormallySmoothNatTrans η₀ := instIsFormallySmoothNatTransSchlessingerHullNatTrans D
  (schlessingerHullEquivOfMiniversal R η).trans
    (unobstructedQuotientCNLEquiv O_D hO (schlessingerHullIdeal D)
      (schlessingerHullIdeal_le_firstOrder D) η₀)

/-- Existential smoothness statement `Nonempty (CNLEquiv R (mvPowerSeriesCNLAlg O k d₁))` under
`[Subsingleton V]`. -/
theorem unobstructed_miniversalHull_cnlEquiv {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    Nonempty (CNLEquiv R (mvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D)))) :=
  ⟨unobstructedMiniversalHullCNLEquiv O_D hO R η⟩

/-- **Unobstructed Smoothness (`[IsUnobstructedFunctor D]`)**: `CNLEquiv R (mvPowerSeriesCNLAlg O k
d₁)`. -/
noncomputable def unobstructedFunctorMiniversalHullCNLEquiv {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] [IsUnobstructedFunctor D]
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    CNLEquiv R (mvPowerSeriesCNLAlg O k (Module.finrank k (TangentSpace D))) :=
  unobstructedMiniversalHullCNLEquiv (V := PUnit.{1})
    (ObstructionTheory.zero D : ObstructionTheory D PUnit.{1})
    ((ObstructionTheory.isComplete_zero_iff.{u, u, u, 0} D).mpr inferInstance) R η

/-- Exact Krull dimension of any miniversal hull `R` in the unobstructed case (`[Subsingleton V]`).
-/
theorem unobstructed_miniversalHull_krullDim {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    ringKrullDim R.carrier = ringKrullDim O + (Module.finrank k (TangentSpace D) : WithBot ℕ∞) ∧
      krullDimNat R.carrier = krullDimNat O + Module.finrank k (TangentSpace D) :=
  let e := unobstructedMiniversalHullCNLEquiv O_D hO R η
  ⟨(ringKrullDim_eq_of_ringEquiv e.equiv.toRingEquiv).trans
      (ringKrullDim_mvPowerSeries_fin O (Module.finrank k (TangentSpace D))),
   (krullDimNat_eq_of_ringEquiv e.equiv.toRingEquiv).trans
      (krullDimNat_mvPowerSeries_fin O (Module.finrank k (TangentSpace D)))⟩

/-- **Universal Pro-Representing Obstruction Presentation** (`\label{thm:ml-schlessinger-criterion}`
(3), `(H4)` case): presentation `O⟦X₁, …, X_{d₁}⟧ ⧸ (f₁, …, f_{d₂})` for `iso : proRepFunctor R ≅
D`. -/
theorem exists_proRepresentable_obstruction_presentation {D : ArtinLocalAlg O k ⥤ Type u}
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    let _ := hasSchlessingerH0_of_proRepresentable R iso
    let _ := hasSchlessingerH2_of_proRepresentable R iso
    let d₁ := Module.finrank k (TangentSpace D)
    let d₂ := Module.finrank k V
    ∃ (f : Fin d₂ → MvPowerSeries (Fin d₁) O) (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁),
      Nonempty (CNLEquiv R (mvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
        ((span_range_le_firstOrderMvIdeal hf).trans
          (firstOrderMvIdeal_le_maximalIdeal O d₁)))) :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  exists_miniversalHull_obstruction_presentation O_D hO R iso.hom

/-- **Krull Dimension Bound for Universal Pro-Representing Rings**:
`ringKrullDim O + d₁ ≤ ringKrullDim R.carrier + d₂`. -/
theorem ringKrullDim_add_le_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    let _ := hasSchlessingerH0_of_proRepresentable R iso
    let _ := hasSchlessingerH2_of_proRepresentable R iso
    ringKrullDim O + (Module.finrank k (TangentSpace D) : WithBot ℕ∞) ≤
      ringKrullDim R.carrier + (Module.finrank k V : WithBot ℕ∞) :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  ringKrullDim_add_le_of_isMiniversalHull O_D hO R iso.hom
end MainCriteriaAndPresentations

section DVRPresentations
variable {O k : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]
/-- **Mazur–Böckle DVR Krull Dimension Lower Bound (`WithBot ℕ∞` Form)**: over a DVR `O`,
`d₁ + 1 ≤ ringKrullDim R.carrier + d₂`. -/
theorem ringKrullDim_dvr_le_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    (Module.finrank k (TangentSpace D) + 1 : WithBot ℕ∞) ≤
      ringKrullDim R.carrier + (Module.finrank k V : WithBot ℕ∞) :=
  let _ := isObstructedPresentation_of_isMiniversalHull O_D hO R η
  IsObstructedPresentation.ringKrullDim_dvr_le (O := O)
    (Module.finrank k (TangentSpace D)) (Module.finrank k V) R.carrier

/-- **Mazur–Böckle DVR Krull Dimension Lower Bound (`d₁ - d₂ + 1` in `ℤ`)**
(`\label{thm:ml-schlessinger-criterion}` (3)): over a DVR `O`, `d₁ - d₂ + 1 ≤ krullDimNat R`. -/
theorem krullDimNat_dvr_sub_add_one_le_of_isMiniversalHull {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    (Module.finrank k (TangentSpace D) : ℤ) - (Module.finrank k V : ℤ) + 1 ≤
      (krullDimNat R.carrier : ℤ) :=
  let _ := isObstructedPresentation_of_isMiniversalHull O_D hO R η
  IsObstructedPresentation.krullDimNat_dvr_sub_add_one_le (O := O)
    (Module.finrank k (TangentSpace D)) (Module.finrank k V) R.carrier

/-- Over a DVR `O`, any miniversal hull `R` of an unobstructed functor `D` has `krullDimNat = d₁ +
1`. -/
theorem unobstructed_miniversalHull_dvr_krullDimNat {D : ArtinLocalAlg O k ⥤ Type u}
    [HasSchlessingerH0 D] [HasSchlessingerH2 D] [IsUnobstructedFunctor D]
    (R : CNLAlg O k) (η : proRepFunctor R ⟶ D) [IsMiniversalHull η] :
    krullDimNat R.carrier = Module.finrank k (TangentSpace D) + 1 :=
  (krullDimNat_eq_of_ringEquiv
    (unobstructedFunctorMiniversalHullCNLEquiv R η).equiv.toRingEquiv).trans
    (krullDimNat_mvPowerSeries_dvr O (Module.finrank k (TangentSpace D)))

/-- **Mazur–Böckle DVR Krull Dimension Bound for Universal Pro-Representing Rings**:
`d₁ - d₂ + 1 ≤ krullDimNat R.carrier` over a DVR `O`. -/
theorem krullDimNat_dvr_sub_add_one_le_of_proRepresentable {D : ArtinLocalAlg O k ⥤ Type u}
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    (R : CNLAlg O k) (iso : proRepFunctor R ≅ D) :
    let _ := hasSchlessingerH0_of_proRepresentable R iso
    let _ := hasSchlessingerH2_of_proRepresentable R iso
    (Module.finrank k (TangentSpace D) : ℤ) - (Module.finrank k V : ℤ) + 1 ≤
      (krullDimNat R.carrier : ℤ) :=
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  krullDimNat_dvr_sub_add_one_le_of_isMiniversalHull O_D hO R iso.hom

/-- Mixed-characteristic DVR witness over `(O = ℤ_[p], k = ZMod p)` on `maxIdealDefFunctor`:
`R ≃ ℤ_[p]⟦X₀⟧` with `finrank = 1` and `krullDimNat = 2 = 1 - 0 + 1`. -/
theorem padic_maxIdealDefFunctor_criterion_witness (p : ℕ) [Fact p.Prime] :
    let D := maxIdealDefFunctor ℤ_[p] (ZMod p)
    let R := schlessingerHullCNLAlg D
    Nonempty (CNLEquiv R (mvPowerSeriesCNLAlg ℤ_[p] (ZMod p) 1)) ∧
      Module.finrank (ZMod p) (ReducedCotangent ℤ_[p] R) = 1 ∧
      krullDimNat R.carrier = 2 := by
  let D := maxIdealDefFunctor ℤ_[p] (ZMod p)
  let R := schlessingerHullCNLAlg D
  have hd1 : Module.finrank (ZMod p) (TangentSpace D) = 1 :=
    (maxIdealTangentLinearEquiv ℤ_[p] (ZMod p)).finrank_eq.trans (Module.finrank_self (ZMod p))
  let e₀ := unobstructedFunctorMiniversalHullCNLEquiv R (schlessingerHullNatTrans D)
  have hkd : krullDimNat R.carrier = 2 := by
    rw [unobstructed_miniversalHull_dvr_krullDimNat R (schlessingerHullNatTrans D), hd1]
  exact ⟨⟨hd1 ▸ e₀⟩, (finrank_reducedCotangent_schlessingerHullCNLAlg D).trans hd1, hkd⟩
end DVRPresentations
end SchlessingerCriterionAndPresentations

/-! ### 4. Hypothesis-Sharpness Counterexamples for `(H2)`, `(H4)`, and Krull Dimension -/

section HypothesisSharpness
section CoordinateAxesUnion
variable (k : Type u) [Field k]
/-- The **coordinate-axes union functor** `D_axes : ArtinLocalAlg k k ⥤ Type u` sending `A` to
`{(x, y) ∈ 𝔪_A × 𝔪_A | x = 0 ∨ y = 0}` (`\label{prop:ml-schlessinger-sharpness}` (1)). -/
def axesDefFunctor : ArtinLocalAlg k k ⥤ Type u where
  obj A := { p : A.obj.left × A.obj.left //
    p.1 ∈ maximalIdeal A.obj.left ∧ p.2 ∈ maximalIdeal A.obj.left ∧ (p.1 = 0 ∨ p.2 = 0) }
  map φ := TypeCat.ofHom fun x ↦
    ⟨(φ.hom.left.hom x.1.1, φ.hom.left.hom x.1.2),
      ⟨ArtinLocalAlg.augmentation_eq_zero_iff.mp ((ArtinLocalAlg.augmentation_hom_apply φ
          x.1.1).trans (ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2.1)),
       ArtinLocalAlg.augmentation_eq_zero_iff.mp ((ArtinLocalAlg.augmentation_hom_apply φ
          x.1.2).trans (ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2.2.1)),
       x.2.2.2.imp (fun h1 ↦ (congrArg φ.hom.left.hom h1).trans (map_zero φ.hom.left.hom))
         (fun h2 ↦ (congrArg φ.hom.left.hom h2).trans (map_zero φ.hom.left.hom))⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl)

/-- Object formula for `axesDefFunctor k`. -/
theorem axesDefFunctor_obj (A : ArtinLocalAlg k k) : (axesDefFunctor k).obj A =
    { p : A.obj.left × A.obj.left //
      p.1 ∈ maximalIdeal A.obj.left ∧ p.2 ∈ maximalIdeal A.obj.left ∧ (p.1 = 0 ∨ p.2 = 0) } := rfl

/-- First coordinate of `(axesDefFunctor k).map φ x`. -/
@[scoped simp, grind =] theorem axesDefFunctor_map_fst {A B : ArtinLocalAlg k k} (φ : A ⟶ B)
    (x : (axesDefFunctor k).obj A) : ((axesDefFunctor k).map φ x).1.1 = φ.hom.left.hom x.1.1 := rfl

/-- Second coordinate of `(axesDefFunctor k).map φ x`. -/
@[scoped simp, grind =] theorem axesDefFunctor_map_snd {A B : ArtinLocalAlg k k} (φ : A ⟶ B)
    (x : (axesDefFunctor k).obj A) : ((axesDefFunctor k).map φ x).1.2 = φ.hom.left.hom x.1.2 := rfl

/-- Scoped `(H0)` instance for `axesDefFunctor k`. -/
scoped instance instHasSchlessingerH0AxesDefFunctor : HasSchlessingerH0 (axesDefFunctor k) :=
  ⟨⟨⟨⟨((0 : (residue k k).obj.left), (0 : (residue k k).obj.left)),
      zero_mem _, zero_mem _, Or.inl rfl⟩, fun x ↦ Subtype.ext <| Prod.ext
      ((DFunLike.congr_fun augmentation_residue x.1.1).symm.trans
        (ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2.1))
      ((DFunLike.congr_fun augmentation_residue x.1.2).symm.trans
        (ArtinLocalAlg.augmentation_eq_zero_iff.mpr x.2.2.1))⟩⟩⟩

/-- `axesDefFunctor k` satisfies `(H0)`. -/
theorem hasSchlessingerH0_axesDefFunctor : HasSchlessingerH0 (axesDefFunctor k) := inferInstance

private theorem not_surjective_pullback_axesDefFunctor_dualNumbers :
    ¬ Function.Surjective (schlessingerPullbackMap (axesDefFunctor k)
        (toResidue (dualNumbers k k)) (toResidue (dualNumbers k k))
        (toResidue_surjective (dualNumbers k k))) := fun hsurj ↦ by
  let D := dualNumbers k k
  let ε₀ : D.obj.left := (DualNumber.eps : k[ε])
  have hε_mem : ε₀ ∈ maximalIdeal D.obj.left := inr_mem_maximalIdeal_dualNumbers k k 1
  have hε_ne : ε₀ ≠ 0 := fun h0 ↦
    one_ne_zero (α := k) ((snd_inr k 1).symm.trans (congrArg TrivSqZeroExt.snd h0))
  let x₁ : (axesDefFunctor k).obj D := ⟨(ε₀, 0), hε_mem, zero_mem _, Or.inr rfl⟩
  let x₂ : (axesDefFunctor k).obj D := ⟨(0, ε₀), zero_mem _, hε_mem, Or.inl rfl⟩
  let _ := (HasSchlessingerH0.nonempty_unique_residue (F := axesDefFunctor k)).some
  obtain ⟨z, hz⟩ := hsurj ⟨(x₁, x₂), Subsingleton.elim _ _⟩
  have hz₁ := (schlessingerPullbackMap_apply_fst (axesDefFunctor k) (toResidue D) (toResidue D)
    (toResidue_surjective D) z).symm.trans (congrArg (fun p ↦ p.1.1) hz)
  have hz₂ := (schlessingerPullbackMap_apply_snd (axesDefFunctor k) (toResidue D) (toResidue D)
    (toResidue_surjective D) z).symm.trans (congrArg (fun p ↦ p.1.2) hz)
  rcases z.2.2.2 with h1 | h2
  · have hfst := congrArg (fun u : (axesDefFunctor k).obj D ↦ u.1.1) hz₁
    rw [axesDefFunctor_map_fst, h1, map_zero] at hfst
    exact hε_ne hfst.symm
  · have hsnd := congrArg (fun u : (axesDefFunctor k).obj D ↦ u.1.2) hz₂
    rw [axesDefFunctor_map_snd, h2, map_zero] at hsnd
    exact hε_ne hsnd.symm

/-- **Sharpness of `(H2)`** (`\label{prop:ml-schlessinger-sharpness}` (1)): `axesDefFunctor k`
fails Schlessinger's condition `(H2)` on `k[ε] ×_k k[ε]`. -/
theorem not_hasSchlessingerH2_axesDefFunctor : ¬ HasSchlessingerH2 (axesDefFunctor k) :=
  fun h2 ↦ not_surjective_pullback_axesDefFunctor_dualNumbers k
    (h2.bijective_pullback_dualNumbers (dualNumbers k k)).2

/-- `axesDefFunctor k` also fails `(H1)`. -/
theorem not_hasSchlessingerH1_axesDefFunctor : ¬ HasSchlessingerH1 (axesDefFunctor k) :=
  fun h1 ↦ not_surjective_pullback_axesDefFunctor_dualNumbers k
    (h1.surjective_pullback_of_isSmallExtension _ _ isSmallExtension_toResidue_dualNumbers)

/-- `axesDefFunctor k` is not pro-representable in `CNLAlg k k`. -/
theorem not_proRepresentable_axesDefFunctor :
    ¬ ∃ R : CNLAlg k k, Nonempty (proRepFunctor R ≅ axesDefFunctor k) :=
  fun ⟨R, ⟨iso⟩⟩ ↦
    not_hasSchlessingerH2_axesDefFunctor k (hasSchlessingerH2_of_proRepresentable R iso)
end CoordinateAxesUnion

section UnitOrbitSharpness
variable (k : Type u) [Field k]
/-- Explicit miniversal hull morphism `proRepFunctor (mvPowerSeriesCNLAlg k k 1) ⟶
unitOrbitDefFunctor k` realizing `k⟦X₀⟧` as a `1`-dimensional miniversal hull. -/
noncomputable def unitOrbitPowHullNatTrans :
    proRepFunctor (mvPowerSeriesCNLAlg k k 1) ⟶ unitOrbitDefFunctor k :=
  (maxIdealPowNatIso k k).hom ≫ toUnitOrbitNatTrans k

/-- `unitOrbitPowHullNatTrans k` is a miniversal hull of `unitOrbitDefFunctor k`. -/
theorem isMiniversalHull_unitOrbitPowHullNatTrans :
    IsMiniversalHull (unitOrbitPowHullNatTrans k) := by
  let _ : IsFormallySmoothNatTrans (maxIdealPowNatIso k k).hom :=
    isFormallySmoothNatTrans_of_isIso (maxIdealPowNatIso k k).hom
  have hmin₂ : IsMiniversalHull (toUnitOrbitNatTrans k) :=
    (isMiniversalHull_iff_isHullMorphism (toUnitOrbitNatTrans k)).mpr inferInstance
  let _ : IsFormallySmoothNatTrans (toUnitOrbitNatTrans k) := hmin₂.toIsFormallySmoothNatTrans
  have hsm : IsFormallySmoothNatTrans (unitOrbitPowHullNatTrans k) :=
    isFormallySmoothNatTrans_comp (maxIdealPowNatIso k k).hom (toUnitOrbitNatTrans k)
  refine (isMiniversalHull_iff (unitOrbitPowHullNatTrans k)).mpr ⟨hsm, ?_⟩
  change Function.Bijective
    (schlessingerDifferential ((maxIdealPowNatIso k k).hom ≫ toUnitOrbitNatTrans k))
  rw [schlessingerDifferential_comp]
  exact hmin₂.bijective_differential.comp
    (schlessingerDifferentialEquiv (maxIdealPowNatIso k k)).bijective

/-- `schlessingerHullCNLAlg (unitOrbitDefFunctor k)` is isomorphic in `CNLAlg k k` to `k⟦X₀⟧`. -/
noncomputable def unitOrbitHullCNLEquiv :
    CNLEquiv (mvPowerSeriesCNLAlg k k 1) (schlessingerHullCNLAlg (unitOrbitDefFunctor k)) :=
  let _ : IsMiniversalHull (unitOrbitPowHullNatTrans k) :=
    isMiniversalHull_unitOrbitPowHullNatTrans k
  schlessingerHullEquivOfMiniversal (mvPowerSeriesCNLAlg k k 1) (unitOrbitPowHullNatTrans k)

/-- Explicit `(H4)` failure of `unitOrbitDefFunctor k` along `cubeAlgToDualNumbers k k`
(`k[X]/(X³) ⟶ k[ε]`): the self-fiber-product map is not injective. -/
theorem not_injective_pullback_cubeAlg_unitOrbitDefFunctor :
    ¬ Function.Injective (schlessingerPullbackMap (unitOrbitDefFunctor k)
        (cubeAlgToDualNumbers k k) (cubeAlgToDualNumbers k k)
        isSmallExtension_cubeAlgToDualNumbers.surjective) := by
  intro hinj
  let p := cubeAlgToDualNumbers k k
  have hp_small : IsSmallExtension p := isSmallExtension_cubeAlgToDualNumbers
  let r : (cubeAlg k k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hr : r ∈ maximalIdeal (cubeAlg k k).obj.left :=
    ArtinLocalAlg.augmentation_eq_zero_iff.mp (augmentation_cubeAlg_root k k)
  let r' : (cubeAlg k k).obj.left := (1 + r) * r
  have hp_r : p.hom.left.hom r = (DualNumber.eps : k[ε]) :=
    cubeAlgToDualNumbers_hom_left_hom_root k k
  have hp_sq : p.hom.left.hom r * p.hom.left.hom r = 0 :=
    show (p.hom.left.hom r : k[ε]) * (p.hom.left.hom r : k[ε]) = (0 : k[ε]) from
      (congrArg₂ (fun x y : k[ε] ↦ x * y) hp_r hp_r).trans DualNumber.eps_mul_eps
  have hp_eq : p.hom.left.hom r = p.hom.left.hom r' := by
    change p.hom.left.hom r = p.hom.left.hom ((1 + r) * r)
    rw [map_mul, map_add, map_one, add_mul, one_mul, hp_sq, add_zero]
  let P := ArtinLocalAlg.pullback p p hp_small.surjective
  let z₁ : P.obj.left := ⟨(r, r), rfl⟩
  let z₂ : P.obj.left := ⟨(r, r'), hp_eq⟩
  have hz₁_max : z₁ ∈ maximalIdeal P.obj.left :=
    ArtinLocalAlg.augmentation_eq_zero_iff.mp
      (((DFunLike.congr_fun (augmentation_pullback p p hp_small.surjective) z₁).trans
        (pullbackAugmentation_apply p p z₁)).trans
        (ArtinLocalAlg.augmentation_eq_zero_iff.mpr hr))
  have hz₂_max : z₂ ∈ maximalIdeal P.obj.left :=
    ArtinLocalAlg.augmentation_eq_zero_iff.mp
      (((DFunLike.congr_fun (augmentation_pullback p p hp_small.surjective) z₂).trans
        (pullbackAugmentation_apply p p z₂)).trans
        (ArtinLocalAlg.augmentation_eq_zero_iff.mpr hr))
  let q₁ : (unitOrbitDefFunctor k).obj P := Quotient.mk (unitOrbitSetoid P) ⟨z₁, hz₁_max⟩
  let q₂ : (unitOrbitDefFunctor k).obj P := Quotient.mk (unitOrbitSetoid P) ⟨z₂, hz₂_max⟩
  have hmap_eq :
      schlessingerPullbackMap (unitOrbitDefFunctor k) p p hp_small.surjective q₁ =
        schlessingerPullbackMap (unitOrbitDefFunctor k) p p hp_small.surjective q₂ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_fst,
        unitOrbitDefFunctor_map_mk, unitOrbitDefFunctor_map_mk]
      exact congrArg (Quotient.mk _) (Subtype.ext
        ((pullbackFst_hom_left_hom_apply p p hp_small.surjective z₁).trans
          (pullbackFst_hom_left_hom_apply p p hp_small.surjective z₂).symm))
    · rw [schlessingerPullbackMap_apply_snd, schlessingerPullbackMap_apply_snd,
        unitOrbitDefFunctor_map_mk, unitOrbitDefFunctor_map_mk]
      exact Quotient.sound ⟨r, hr,
        (pullbackSnd_hom_left_hom_apply p p hp_small.surjective z₂).trans
          (congrArg ((1 + r) * ·)
            (pullbackSnd_hom_left_hom_apply p p hp_small.surjective z₁).symm)⟩
  obtain ⟨m, _, hm_eq⟩ := Quotient.exact (s := unitOrbitSetoid P) (hinj hmap_eq)
  have hm₁ : r = (1 + m.1.1) * r := congrArg (fun w : P.obj.left ↦ w.1.1) hm_eq
  have hm₂ : (1 + r) * r = (1 + m.1.2) * r := congrArg (fun w : P.obj.left ↦ w.1.2) hm_eq
  have hm₁_mul : m.1.1 * r = 0 := by linear_combination -hm₁
  have hm_p : p.hom.left.hom m.1.1 = p.hom.left.hom m.1.2 := m.2
  have hm_diff_ker : m.1.2 - m.1.1 ∈ RingHom.ker p.hom.left.hom := by
    rw [RingHom.mem_ker, map_sub, hm_p, sub_self]
  have hdiff_mul : (m.1.2 - m.1.1) * r = 0 := by
    rw [mul_comm, ← Ideal.mem_bot, ← hp_small.maximalIdeal_mul_ker]
    exact Ideal.mul_mem_mul hr hm_diff_ker
  have hm₂_mul : m.1.2 * r = 0 := by linear_combination hdiff_mul + hm₁_mul
  have hr_sq : r * r = 0 := by linear_combination hm₂ + hm₂_mul
  exact cubeAlg_root_mul_self_ne_zero k hr_sq

/-- **Sharpness of `(H4)` for Pro-Representability** (`\label{prop:ml-schlessinger-sharpness}` (1)):
`unitOrbitDefFunctor k` is not pro-representable in `CNLAlg k k`. -/
theorem not_proRepresentable_unitOrbitDefFunctor :
    ¬ ∃ R : CNLAlg k k, Nonempty (proRepFunctor R ≅ unitOrbitDefFunctor k) :=
  fun ⟨R, ⟨iso⟩⟩ ↦
    not_hasSchlessingerH4_unitOrbitDefFunctor k (hasSchlessingerH4_of_proRepresentable R iso)

/-- Complete summary of `\label{prop:ml-schlessinger-sharpness}` (1) on `unitOrbitDefFunctor k`. -/
theorem sharpness_unitOrbitDefFunctor :
    (HasSchlessingerH0 (unitOrbitDefFunctor k) ∧ HasSchlessingerH1 (unitOrbitDefFunctor k) ∧
      HasSchlessingerH2 (unitOrbitDefFunctor k) ∧ HasSchlessingerH3 (unitOrbitDefFunctor k)) ∧
      IsMiniversalHull (unitOrbitPowHullNatTrans k) ∧
      ¬ HasSchlessingerH4 (unitOrbitDefFunctor k) ∧
      ¬ ∃ R : CNLAlg k k, Nonempty (proRepFunctor R ≅ unitOrbitDefFunctor k) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
   isMiniversalHull_unitOrbitPowHullNatTrans k, not_hasSchlessingerH4_unitOrbitDefFunctor k,
   not_proRepresentable_unitOrbitDefFunctor k⟩
end UnitOrbitSharpness

section SqZeroObstructedSharpness
variable (k : Type u) [Field k]
/-- `sqZeroQuotCNLAlg k` (`k⟦X₀⟧ ⧸ (X₀²)`) has `1`-dimensional reduced cotangent space over `k`. -/
theorem finrank_reducedCotangent_sqZeroQuotCNLAlg :
    Module.finrank k (ReducedCotangent k (sqZeroQuotCNLAlg k)) = 1 :=
  (finrank_reducedCotangent_of_proRepresentable (sqZeroQuotCNLAlg k) (sqZeroQuotNatIso k)).trans
    (finrank_tangentSpace_sqZeroMaxIdealDefFunctor k k)

/-- Universal uniqueness of `sqZeroQuotCNLAlg k` (`k⟦X₀⟧ ⧸ (X₀²)`). -/
theorem existsUnique_cnlEquiv_sqZeroMaxIdealDefFunctor (R : CNLAlg k k)
    (iso : proRepFunctor R ≅ sqZeroMaxIdealDefFunctor k k) :
    ∃! e : CNLEquiv R (sqZeroQuotCNLAlg k),
      (natIsoOfCNLEquiv e).hom ≫ iso.hom = (sqZeroQuotNatIso k).hom :=
  existsUnique_cnlEquiv_of_proRepresentable iso (sqZeroQuotNatIso k)

/-- `sqZeroQuotCNLAlg k = k⟦X₀⟧ ⧸ (X₀²)` has Krull dimension `0` in `WithBot ℕ∞`. -/
@[scoped simp] theorem ringKrullDim_sqZeroQuotCNLAlg :
    ringKrullDim (sqZeroQuotCNLAlg k).carrier = 0 := ringKrullDim_field_quotient_X_sq k

/-- `sqZeroQuotCNLAlg k = k⟦X₀⟧ ⧸ (X₀²)` has natural-number Krull dimension `0`. -/
@[scoped simp] theorem krullDimNat_sqZeroQuotCNLAlg :
    krullDimNat (sqZeroQuotCNLAlg k).carrier = 0 := krullDimNat_field_quotient_X_sq k

/-- **Obstructed Pro-Representable Sharpness** (`\label{prop:ml-schlessinger-sharpness}` (2)):
`(H0)`–`(H4)`, `d₁ = 1`, complete `1`-dimensional obstruction theory, and nonzero obstruction along
`cubeAlgToDualNumbers k k`. -/
theorem sharpness_sqZeroMaxIdealDefFunctor :
    (HasSchlessingerH0 (sqZeroMaxIdealDefFunctor k k) ∧
      HasSchlessingerH1 (sqZeroMaxIdealDefFunctor k k) ∧
      HasSchlessingerH2 (sqZeroMaxIdealDefFunctor k k) ∧
      HasSchlessingerH3 (sqZeroMaxIdealDefFunctor k k) ∧
      HasSchlessingerH4 (sqZeroMaxIdealDefFunctor k k)) ∧
      Module.finrank k (TangentSpace (sqZeroMaxIdealDefFunctor k k)) = 1 ∧
      (sqZeroMaxIdealObstructionTheory k k).IsComplete ∧
      (sqZeroMaxIdealObstructionTheory k k).ob (cubeAlgToDualNumbers k k)
        (sqZeroMaxIdealDualNumbersEps k k) ≠ 0 :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
   finrank_tangentSpace_sqZeroMaxIdealDefFunctor k k,
   isComplete_sqZeroMaxIdealObstructionTheory k k, ob_cubeAlgToDualNumbers_eps_ne_zero k k⟩

/-- Universal pro-representing ring `k⟦X₀⟧ ⧸ (X₀²)` and Krull dimension `0` for
`sqZeroMaxIdealDefFunctor k k` (`\label{prop:ml-schlessinger-sharpness}` (2)). -/
theorem sharpness_sqZeroMaxIdealDefFunctor_krullDim :
    Nonempty (proRepFunctor (sqZeroQuotCNLAlg k) ≅ sqZeroMaxIdealDefFunctor k k) ∧
      Module.finrank k k = 1 ∧
      ringKrullDim (sqZeroQuotCNLAlg k).carrier = 0 ∧
      krullDimNat (schlessingerHullCNLAlg (sqZeroMaxIdealDefFunctor k k)).carrier = 0 := by
  obtain ⟨e, _, _⟩ := existsUnique_cnlEquiv_sqZeroMaxIdealDefFunctor k
    (schlessingerHullCNLAlg (sqZeroMaxIdealDefFunctor k k))
    (schlessingerHullNatIso (sqZeroMaxIdealDefFunctor k k))
  refine ⟨⟨sqZeroQuotNatIso k⟩, Module.finrank_self k, ringKrullDim_sqZeroQuotCNLAlg k, ?_⟩
  rw [krullDimNat_eq_of_ringEquiv e.equiv.toRingEquiv, krullDimNat_sqZeroQuotCNLAlg]
end SqZeroObstructedSharpness
end HypothesisSharpness

end SchlessingerHull
