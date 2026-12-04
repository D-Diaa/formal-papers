module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Subcomplex

/-!
# Cochain Lifts and Relative-Chain Splitting for Mayer–Vietoris

Auxiliary chain- and cochain-level constructions used in the compatibility of the Poincaré
duality cap product with the Mayer–Vietoris connecting morphisms:
- `capChain_comp_eq_zero_of_subset`: capping a chain supported in `s ⊆ t` with a cochain
  vanishing on `t` yields zero.
- `exists_cochain_lift_compl_mayerVietorisδ`: explicit cochain lift for the complement
  Mayer–Vietoris connecting morphism `H^p(X, X \ (K ∪ B); L) ⟶ H^{p+1}(X, X \ (K ∩ B); L)`.
- `isSplitMono_singularChainComplexMap_of_injective`: degreewise split monomorphism on
  relative singular chain complexes for injective maps preserving complements.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.36,
  ISBN: `0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.Duality.MayerVietorisCochain

open CategoryTheory Limits MonoidalCategory TopologicalSpace Topology Set Opens Simplicial
open TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- Given a continuous inclusion `s ⊆ t` of subsets of `X` and a cochain `φ : Cₚ(X; R) ⟶ L`
vanishing on `Cₚ(t; R)`, capping any chain supported in `s` with `φ` yields `0`. -/
theorem capChain_comp_eq_zero_of_subset {X : TopCat.{0}} {s t : Set X} (hst : s ⊆ t)
    {R : ModuleCat.{0} ℤ} (L : ModuleCat.{0} ℤ) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ L)
    (hφ : (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal t))) R).f p ≫ φ = 0)
    (c : ((TopCat.toSSet.obj (TopCat.of ↥s)).chainComplex R).X n) :
    (TauCeti.ChainComplex.capChain ℤ (X.alexanderWhitneyDiagonal (ρ_ R).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom) p q n h φ)
      (((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal s))) R).f n) c) = 0 := by
  let incl_s : TopCat.of ↥s ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal s)
  let incl_t : TopCat.of ↥t ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal t)
  let incl_st : TopCat.of ↥s ⟶ TopCat.of ↥t := TopCat.ofHom (ContinuousMap.inclusion hst)
  have hcomp : incl_st ≫ incl_t = incl_s := rfl
  have hφs : (SSet.chainComplexMap (TopCat.toSSet.map incl_s) R).f p ≫ φ = 0 := by
    rw [← hcomp, Functor.map_comp]
    change (((SSet.chainComplexFunctor _).obj R).map _).f p ≫ φ = 0
    rw [Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]
    exact (congrArg (_ ≫ ·) hφ).trans (comp_zero)
  have hnat := TauCeti.ChainComplex.capChain_naturality (k := ℤ)
    (X.alexanderWhitneyDiagonal (ρ_ R).inv) ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ L).hom)
    ((TopCat.of ↥s).alexanderWhitneyDiagonal (ρ_ R).inv)
    ((TopCat.toSSet.obj (TopCat.of ↥s)).chainComplexPairing (ρ_ L).hom)
    (SSet.chainComplexMap (TopCat.toSSet.map incl_s) R)
    (SSet.chainComplexMap (TopCat.toSSet.map incl_s) R)
    (SSet.chainComplexMap (TopCat.toSSet.map incl_s) (𝟙_ (ModuleCat.{0} ℤ)))
    (SSet.chainComplexMap (TopCat.toSSet.map incl_s) L)
    (TopCat.alexanderWhitneyDiagonal_naturality incl_s (ρ_ R).inv)
    (SSet.chainComplexPairing_naturality (TopCat.toSSet.map incl_s) (ρ_ L).hom).symm p q n h φ
  have h0 := ConcreteCategory.congr_hom hnat c
  simp only [ConcreteCategory.comp_apply] at h0
  rw [← h0, hφs, map_zero]
  simp

/-- **Cochain lift for the complement Mayer–Vietoris connecting morphism**: given closed sets
`K, B ⊆ X` and a class `a ∈ Hᵖ(X, X ∖ (K ∪ B); L)`, there exist cocycles `α` representing `a` and
`ζ` representing `δ_compl a ∈ Hᵖ⁺¹(X, X ∖ (K ∩ B); L)`, together with cochains `φ, ψ : Cₚ(X) ⟶ L`
vanishing on `X ∖ K` and `X ∖ B` respectively, such that `φ - ψ = α̃` and `δφ = δψ = ζ̃` on all
singular chains of `X`. -/
theorem exists_cochain_lift_compl_mayerVietorisδ {X : TopCat.{0}} {K B : Set X}
    (hK : IsClosed K) (hB : IsClosed B) (L : ModuleCat.{0} ℤ) (p : ℕ)
    (a : (TopPair.ofSubset (K ∪ B)ᶜ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    let R := ModuleCat.of ℤ (ULift.{0} ℤ)
    ∃ (α : ((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).cycles p)
      (ζ : ((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).cycles (p + 1))
      (φ ψ : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ L),
      (((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).homologyπ p) α = a ∧
      (((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).homologyπ (p + 1)) ζ =
        TopCat.singularCohomologyComplMayerVietorisδ R ℤ L hK hB p (p + 1) rfl a ∧
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal Kᶜ))) R).f p ≫ φ = 0 ∧
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal Bᶜ))) R).f p ≫ ψ = 0 ∧
      φ - ψ = ((TopPair.ofSubset (K ∪ B)ᶜ).singularChainComplexπ R).f p ≫
        (((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).iCycles p α) ∧
      ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ φ =
        ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ R).f (p + 1) ≫
          (((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).iCycles (p + 1) ζ) ∧
      ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ ψ =
        ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplexπ R).f (p + 1) ≫
          (((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).iCycles (p + 1) ζ) := by
  intro R
  have hKU : Kᶜ ⊆ (Set.univ : Set X) := Set.subset_univ _
  have hBU : Bᶜ ⊆ (Set.univ : Set X) := Set.subset_univ _
  have hUo : IsOpen ((Subtype.val : ↥((Set.univ : Set X) ∪ Set.univ) → X) ⁻¹' Set.univ) :=
    isOpen_univ.preimage continuous_subtype_val
  have hKo : IsOpen ((Subtype.val : ↥(Kᶜ ∪ Bᶜ : Set X) → X) ⁻¹' Kᶜ) :=
    hK.isOpen_compl.preimage continuous_subtype_val
  have hBo : IsOpen ((Subtype.val : ↥(Kᶜ ∪ Bᶜ : Set X) → X) ⁻¹' Bᶜ) :=
    hB.isOpen_compl.preimage continuous_subtype_val
  -- Represent `δ_compl a` by a cocycle `ζ` on `(X, X \ (K ∩ B))`.
  obtain ⟨ζ, hζ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (p + 1)
    (TopCat.singularCohomologyComplMayerVietorisδ R ℤ L hK hB p (p + 1) rfl a)
  -- Pull `ζ` back along `unionComplPairIso.hom` and `smallSingularPairToUnion` into `P₄_small`.
  let eU := TopCat.unionComplPairIso K B
  let eI := TopCat.interComplPairIso K B
  let eK := TopCat.univComplPairIso K
  let eB := TopCat.univComplPairIso B
  let jSm := TopCat.smallSingularPairToUnion hKU hBU
  let sqL := TopCat.isPushout_toSmallSingularPair_left hKU hBU
  let sqR := TopCat.isPushout_toSmallSingularPair_right hKU hBU
  have := TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_left
    (Set.inter_subset_inter hKU hBU) hKU Set.inter_subset_left
  have := TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_right
    (Set.inter_subset_inter hKU hBU) hKU Set.inter_subset_left
  have hS := SSetPair.shortExact_mayerVietorisCochainShortComplex R ℤ L sqL sqR
  let aI := TopPair.singularCohomologyMap eI.hom p a
  let ζU := HomologicalComplex.cyclesMap
    (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eU.hom) (p + 1) ζ
  let ζSm := HomologicalComplex.cyclesMap
    (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) jSm) (p + 1) ζU
  have hδSm : (hS.δ p (p + 1) (by simp)) aI =
      (((TopCat.smallSingularPair hKU hBU).chainComplex R).linearYonedaObj ℤ L).homologyπ
        (p + 1) ζSm := by
    have h1 : TopPair.singularCohomologyMap eU.hom (p + 1)
        (TopCat.singularCohomologyComplMayerVietorisδ R ℤ L hK hB p (p + 1) rfl a) =
        TopCat.singularCohomologyPairMayerVietorisδ R ℤ L hKU hBU hUo hUo
          hKo hBo p (p + 1) rfl aI := by
      rw [← ConcreteCategory.comp_apply,
        TopCat.singularCohomologyComplMayerVietorisδ_def R ℤ L hK hB p (p + 1) rfl,
        Category.assoc, Category.assoc, ← TopPair.singularCohomologyMap_comp, eU.hom_inv_id,
        TopPair.singularCohomologyMap_id, Category.comp_id]
      rfl
    have h2 : HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) jSm) (p + 1)
        (TopCat.singularCohomologyPairMayerVietorisδ R ℤ L hKU hBU hUo hUo
          hKo hBo p (p + 1) rfl aI) = (hS.δ p (p + 1) (by simp)) aI := by
      rw [← ConcreteCategory.comp_apply]
      dsimp only [jSm]
      rw [TopCat.singularCohomologyPairMayerVietorisδ_comp_homologyMap R ℤ L hKU hBU
        hUo hUo hKo hBo p (p + 1) rfl, SSetPair.mayerVietorisCochainδ_def R ℤ L sqL sqR p (p + 1)]
    rw [← h2, ← h1, ← hζ]
    have hn1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eU.hom) (p + 1)) ζ
    have hn2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) jSm) (p + 1)) ζU
    simp only [ConcreteCategory.comp_apply] at hn1 hn2
    rw [hn1, hn2]
  obtain ⟨x₂, z₃, hd, hg, hz₃⟩ := hS.moduleCat_exists_d_eq_of_δ_eq p (p + 1) (by simp) aI ζSm hδSm
  -- Transport `z₃` back to `(X, X \ (K ∪ B))` via `eI.inv`.
  let α := HomologicalComplex.cyclesMap
    (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eI.inv) p z₃
  have hα : (((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).homologyπ p) α = a := by
    have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eI.inv) p) z₃
    simp only [ConcreteCategory.comp_apply] at hn
    rw [show (((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).homologyπ p) α =
        TopPair.singularCohomologyMap eI.inv p
          (((TopPair.ofInclusion _).singularCochainComplex R ℤ L).homologyπ p z₃) from hn.symm]
    rw [hz₃]
    change (TopPair.singularCohomologyMap eI.hom p ≫ TopPair.singularCohomologyMap eI.inv p) a = a
    rw [← TopPair.singularCohomologyMap_comp, eI.inv_hom_id, TopPair.singularCohomologyMap_id]
    rfl
  -- Extract components `φ₀ ∈ Cᵖ(univ, X \ K)` and `ψ₀ ∈ Cᵖ(univ, X \ B)` from `x₂`,
  -- and pull them back to `Cᵖ(X)` via `eK.inv` and `eB.inv`.
  let P₂ := TopPair.ofInclusion hKU
  let P₃ := TopPair.ofInclusion hBU
  let C₂ := P₂.singularCochainComplex R ℤ L
  let C₃ := P₃.singularCochainComplex R ℤ L
  let πOf (S : Set X) (k : ℕ) : ((TopCat.toSSet.obj X).chainComplex R).X k ⟶
      ((TopPair.ofSubset S).singularChainComplex R).X k :=
    ((TopPair.ofSubset S).singularChainComplexπ R).f k
  let φ₀ : (P₂.singularChainComplex R).X p ⟶ L :=
    ((biprod.fst (X := C₂) (Y := C₃)).f p) x₂
  let ψ₀ : (P₃.singularChainComplex R).X p ⟶ L :=
    ((biprod.snd (X := C₂) (Y := C₃)).f p) x₂
  let φ : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ L :=
    πOf Kᶜ p ≫ (TopPair.singularChainComplexMap eK.inv R).f p ≫ φ₀
  let ψ : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ L :=
    πOf Bᶜ p ≫ (TopPair.singularChainComplexMap eB.inv R).f p ≫ ψ₀
  let iTop : TopPair.ofInclusion (Set.inter_subset_inter hKU hBU) ⟶ P₂ :=
    TopPair.ofInclusionMap (Set.inter_subset_inter hKU hBU) hKU
      (ContinuousMap.inclusion Set.inter_subset_left) fun _ hx ↦ Set.inter_subset_left hx
  let iLeft : TopPair.ofInclusion (Set.inter_subset_inter hKU hBU) ⟶ P₃ :=
    TopPair.ofInclusionMap (Set.inter_subset_inter hKU hBU) hBU
      (ContinuousMap.inclusion Set.inter_subset_right) fun _ hx ↦ Set.inter_subset_right hx
  let iRight := TopCat.toSmallSingularPair hKU hBU hKU (i := 0)
    (Matrix.cons_val_zero Set.univ ![Set.univ]).superset
    (Matrix.cons_val_zero Kᶜ ![Bᶜ]).superset
  let iBot := TopCat.toSmallSingularPair hKU hBU hBU (i := 1)
    ((Matrix.cons_val_one Set.univ ![Set.univ]).trans
      (Matrix.cons_val_zero Set.univ ![])).superset
    ((Matrix.cons_val_one Kᶜ ![Bᶜ]).trans (Matrix.cons_val_zero Bᶜ ![])).superset
  have hπ_ofSubsetMap : ∀ {S T : Set X} (hST : Set.MapsTo (𝟙 X) S T) (k : ℕ),
      πOf S k ≫ (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X) hST) R).f k =
        πOf T k := by
    intro S T hST k
    have hnat := congrArg (fun m ↦ m.f k)
      (SSetPair.chainComplexπ_naturality R (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hST)))
    simp only [HomologicalComplex.comp_f] at hnat
    have hid : ((SSet.chainComplexMap
        (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hST)).right R).f k :
          ((TopCat.toSSet.obj X).chainComplex R).X k ⟶ _) = 𝟙 _ := by
      have h1 : (SSet.chainComplexMap (TopCat.toSSet.map
          (TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) hST))) R).f k =
          (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) R).f k :=
        congrArg (fun g : X ⟶ X ↦ (SSet.chainComplexMap (TopCat.toSSet.map g) R).f k)
          (TopPair.ofSubsetMap_fst (𝟙 X) hST)
      have h2 : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) R).f k =
          𝟙 (((TopCat.toSSet.obj X).chainComplex R).X k) := by
        simp [SSet.chainComplexMap]
      exact h1.trans h2
    exact hnat.symm.trans ((congrArg (· ≫ πOf T k) hid).trans (Category.id_comp _))
  have hπ_comm : ∀ (S : Set X),
      ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ πOf S p =
        πOf S (p + 1) ≫ ((TopPair.ofSubset S).singularChainComplex R).d (p + 1) p :=
    fun S ↦ (((TopPair.ofSubset S).singularChainComplexπ R).comm (p + 1) p).symm
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ((TopPair.ofSubset (K ∩ B)ᶜ).singularChainComplex R).X (p + 1) ⟶ L,
      ζ' = ((TopPair.ofSubset (K ∩ B)ᶜ).singularCochainComplex R ℤ L).iCycles (p + 1) ζ := ⟨_, rfl⟩
  refine ⟨α, ζ, φ, ψ, hα, hζ, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := SSetPair.chainComplex_condition_f (TopPair.toSSetPair.obj (TopPair.ofSubset Kᶜ)) R p
    change (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Kᶜ)).hom R).f p ≫
      ((TopPair.ofSubset Kᶜ).singularChainComplexπ R).f p ≫
        (TopPair.singularChainComplexMap eK.inv R).f p ≫ φ₀ = 0
    rw [← Category.assoc, ← Category.assoc, h0, zero_comp, zero_comp]
  · have h0 := SSetPair.chainComplex_condition_f (TopPair.toSSetPair.obj (TopPair.ofSubset Bᶜ)) R p
    change (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset Bᶜ)).hom R).f p ≫
      ((TopPair.ofSubset Bᶜ).singularChainComplexπ R).f p ≫
        (TopPair.singularChainComplexMap eB.inv R).f p ≫ ψ₀ = 0
    rw [← Category.assoc, ← Category.assoc, h0, zero_comp, zero_comp]
  · -- Show `φ - ψ = π_{K ∪ B} ≫ iCycles α` from `hg : g(x₂) = iCycles z₃`.
    have hg' : (TopPair.singularChainComplexMap iTop R).f p ≫ φ₀ -
        (TopPair.singularChainComplexMap iLeft R).f p ≫ ψ₀ =
        ((TopPair.ofInclusion (Set.inter_subset_inter hKU hBU)).singularCochainComplex
          R ℤ L).iCycles p z₃ := by
      have htot : (biprod.fst (X := C₂) (Y := C₃) ≫ biprod.inl +
          biprod.snd (X := C₂) (Y := C₃) ≫ biprod.inr) = 𝟙 (C₂ ⊞ C₃) := biprod.total
      have hx₂ : ((biprod.inl (X := C₂) (Y := C₃)).f p) φ₀ +
          ((biprod.inr (X := C₂) (Y := C₃)).f p) ψ₀ = x₂ := by
        have h := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.f p) htot) x₂
        exact h
      have hdecomp := congrArg (fun u ↦ ((SSetPair.mayerVietorisCochainShortComplex R ℤ L
        (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)).g.f p).hom u) hx₂
      rw [hg] at hdecomp
      have hinl : ((biprod.inl (X := C₂) (Y := C₃)).f p ≫
          (SSetPair.mayerVietorisCochainShortComplex R ℤ L
            (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)).g.f p) φ₀ =
          (TopPair.singularChainComplexMap iTop R).f p ≫ φ₀ := by
        have h := congrArg (fun m ↦ m.f p)
          (biprod.inl_desc (X := C₂) (Y := C₃)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) (TopPair.toSSetPair.map iTop))
            (-SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L)
              (TopPair.toSSetPair.map iLeft)))
        rw [← HomologicalComplex.comp_f]
        exact ConcreteCategory.congr_hom h φ₀
      have hinr : ((biprod.inr (X := C₂) (Y := C₃)).f p ≫
          (SSetPair.mayerVietorisCochainShortComplex R ℤ L
            (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)).g.f p) ψ₀ =
          -((TopPair.singularChainComplexMap iLeft R).f p ≫ ψ₀) := by
        have h := congrArg (fun m ↦ m.f p)
          (biprod.inr_desc (X := C₂) (Y := C₃)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) (TopPair.toSSetPair.map iTop))
            (-SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L)
              (TopPair.toSSetPair.map iLeft)))
        rw [← HomologicalComplex.comp_f]
        exact ConcreteCategory.congr_hom h ψ₀
      rw [map_add] at hdecomp
      change ((biprod.inl (X := C₂) (Y := C₃)).f p ≫ _) φ₀ +
          ((biprod.inr (X := C₂) (Y := C₃)).f p ≫ _) ψ₀ = _ at hdecomp
      rw [hinl, hinr] at hdecomp
      rw [sub_eq_add_neg]
      exact hdecomp
    have hαi : ((TopPair.ofSubset (K ∪ B)ᶜ).singularCochainComplex R ℤ L).iCycles p α =
        (TopPair.singularChainComplexMap eI.inv R).f p ≫
          ((TopPair.ofInclusion (Set.inter_subset_inter hKU hBU)).singularCochainComplex
            R ℤ L).iCycles p z₃ :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eI.inv) p) z₃
    change φ - ψ = πOf (K ∪ B)ᶜ p ≫ _
    rw [hαi, ← hg', Preadditive.comp_sub, Preadditive.comp_sub]
    have hL : πOf (K ∪ B)ᶜ p ≫ (TopPair.singularChainComplexMap eI.inv R).f p ≫
        (TopPair.singularChainComplexMap iTop R).f p ≫ φ₀ = φ := by
      have hpair : eI.inv ≫ iTop =
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl Set.subset_union_left) ≫ eK.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _ _ _
          (TopCat.mapsTo_id_compl Set.subset_union_left)
      have hmap : (TopPair.singularChainComplexMap eI.inv R).f p ≫
          (TopPair.singularChainComplexMap iTop R).f p =
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl Set.subset_union_left)) R).f p ≫
          (TopPair.singularChainComplexMap eK.inv R).f p := by
        rw [← HomologicalComplex.comp_f, ← TopPair.singularChainComplexMap_comp, hpair,
          TopPair.singularChainComplexMap_comp, HomologicalComplex.comp_f]
      dsimp only [φ]
      rw [← Category.assoc ((TopPair.singularChainComplexMap eI.inv R).f p), hmap, Category.assoc,
        ← Category.assoc (πOf (K ∪ B)ᶜ p),
        hπ_ofSubsetMap (TopCat.mapsTo_id_compl Set.subset_union_left) p]
    have hR : πOf (K ∪ B)ᶜ p ≫ (TopPair.singularChainComplexMap eI.inv R).f p ≫
        (TopPair.singularChainComplexMap iLeft R).f p ≫ ψ₀ = ψ := by
      have hpair : eI.inv ≫ iLeft =
          TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl Set.subset_union_right) ≫ eB.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _ _ _
          (TopCat.mapsTo_id_compl Set.subset_union_right)
      have hmap : (TopPair.singularChainComplexMap eI.inv R).f p ≫
          (TopPair.singularChainComplexMap iLeft R).f p =
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl Set.subset_union_right)) R).f p ≫
          (TopPair.singularChainComplexMap eB.inv R).f p := by
        rw [← HomologicalComplex.comp_f, ← TopPair.singularChainComplexMap_comp, hpair,
          TopPair.singularChainComplexMap_comp, HomologicalComplex.comp_f]
      dsimp only [ψ]
      rw [← Category.assoc ((TopPair.singularChainComplexMap eI.inv R).f p), hmap, Category.assoc,
        ← Category.assoc (πOf (K ∪ B)ᶜ p),
        hπ_ofSubsetMap (TopCat.mapsTo_id_compl Set.subset_union_right) p]
    exact congrArg₂ (· - ·) hL.symm hR.symm
  · -- Show `d_X ≫ φ = π_{K ∩ B} ≫ iCycles ζ` from `fst(hd)`.
    change ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ φ = πOf (K ∩ B)ᶜ (p + 1) ≫ _
    rw [← hζ']
    have hd₁ := congrArg (((biprod.fst (X := C₂) (Y := C₃)).f (p + 1)).hom) hd
    have hdφ : (P₂.singularChainComplex R).d (p + 1) p ≫ φ₀ =
        (SSetPair.chainComplexMap iRight R).f (p + 1) ≫
          (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
          (TopPair.singularChainComplexMap eU.hom R).f (p + 1) ≫ ζ' := by
      have hcomm : ((C₂ ⊞ C₃).d p (p + 1) ≫ (biprod.fst (X := C₂) (Y := C₃)).f (p + 1)) x₂ =
          (C₂.d p (p + 1)) φ₀ := by
        rw [← HomologicalComplex.Hom.comm]
        rfl
      have hlift : (((SSetPair.mayerVietorisCochainShortComplex R ℤ L
          (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)).f.f (p + 1)) ≫
          (biprod.fst (X := C₂) (Y := C₃)).f (p + 1))
          (((TopCat.smallSingularPair hKU hBU).chainComplex R).linearYonedaObj ℤ L |>.iCycles
            (p + 1) ζSm) =
          (SSetPair.chainComplexMap iRight R).f (p + 1) ≫
            (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
            (TopPair.singularChainComplexMap eU.hom R).f (p + 1) ≫ ζ' := by
        have h := congrArg (fun m ↦ m.f (p + 1))
          (biprod.lift_fst (X := C₂) (Y := C₃)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) iRight)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) iBot))
        rw [← HomologicalComplex.comp_f]
        have h' := ConcreteCategory.congr_hom h
          ((((TopCat.smallSingularPair hKU hBU).chainComplex R).linearYonedaObj ℤ L).iCycles
            (p + 1) ζSm)
        have hζSm := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
          (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) jSm) (p + 1)) ζU
        have hζU := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
          (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eU.hom) (p + 1)) ζ
        simp only [ConcreteCategory.comp_apply] at hζSm hζU
        refine h'.trans ?_
        change (SSetPair.chainComplexMap iRight R).f (p + 1) ≫ _ = _
        rw [hζSm, hζU, ← hζ']
        rfl
      exact hcomm.symm.trans (hd₁.trans hlift)
    have hpair : TopPair.toSSetPair.map eK.inv ≫ iRight ≫ jSm ≫ TopPair.toSSetPair.map eU.hom =
        TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl Set.inter_subset_left)) := by
      have hj : iRight ≫ jSm = TopPair.toSSetPair.map (TopPair.ofInclusionMap hKU
          (Set.union_subset_union hKU hBU) (ContinuousMap.inclusion Set.subset_union_left)
          fun _ hx ↦ Set.subset_union_left hx) :=
        TopCat.toSmallSingularPair_comp_smallSingularPairToUnion hKU hBU hKU (i := 0)
          (Matrix.cons_val_zero Set.univ ![Set.univ]).superset
          (Matrix.cons_val_zero Kᶜ ![Bᶜ]).superset Set.subset_union_left Set.subset_union_left
      rw [← Category.assoc iRight jSm, hj, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg TopPair.toSSetPair.map ?_
      rw [Iso.inv_comp_eq]
      exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _ _ _
        (TopCat.mapsTo_id_compl Set.inter_subset_left)
    have hmap : (TopPair.singularChainComplexMap eK.inv R).f (p + 1) ≫
        (SSetPair.chainComplexMap iRight R).f (p + 1) ≫
        (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
        (TopPair.singularChainComplexMap eU.hom R).f (p + 1) =
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl Set.inter_subset_left)) R).f (p + 1) := by
      have := congrArg (fun f ↦ (SSetPair.chainComplexMap f R).f (p + 1)) hpair
      simpa only [TopPair.singularChainComplexMap, SSetPair.chainComplexMap, Functor.map_comp,
        HomologicalComplex.comp_f, Category.assoc] using this
    calc ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ φ
        = πOf Kᶜ (p + 1) ≫ (TopPair.singularChainComplexMap eK.inv R).f (p + 1) ≫
          (P₂.singularChainComplex R).d (p + 1) p ≫ φ₀ := by
          dsimp only [φ]
          rw [← Category.assoc, hπ_comm Kᶜ, Category.assoc, ← HomologicalComplex.Hom.comm_assoc]
      _ = (πOf Kᶜ (p + 1) ≫ (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl Set.inter_subset_left)) R).f (p + 1)) ≫ ζ' := by
          rw [hdφ, ← hmap]
          simp only [Category.assoc]
      _ = πOf (K ∩ B)ᶜ (p + 1) ≫ ζ' := by
          rw [hπ_ofSubsetMap (TopCat.mapsTo_id_compl Set.inter_subset_left) (p + 1)]
  · -- Show `d_X ≫ ψ = π_{K ∩ B} ≫ iCycles ζ` from `snd(hd)`.
    change ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ ψ = πOf (K ∩ B)ᶜ (p + 1) ≫ _
    rw [← hζ']
    have hd₂ := congrArg (((biprod.snd (X := C₂) (Y := C₃)).f (p + 1)).hom) hd
    have hdψ : (P₃.singularChainComplex R).d (p + 1) p ≫ ψ₀ =
        (SSetPair.chainComplexMap iBot R).f (p + 1) ≫
          (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
          (TopPair.singularChainComplexMap eU.hom R).f (p + 1) ≫ ζ' := by
      have hcomm : ((C₂ ⊞ C₃).d p (p + 1) ≫ (biprod.snd (X := C₂) (Y := C₃)).f (p + 1)) x₂ =
          (C₃.d p (p + 1)) ψ₀ := by
        rw [← HomologicalComplex.Hom.comm]
        rfl
      have hlift : (((SSetPair.mayerVietorisCochainShortComplex R ℤ L
          (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)).f.f (p + 1)) ≫
          (biprod.snd (X := C₂) (Y := C₃)).f (p + 1))
          (((TopCat.smallSingularPair hKU hBU).chainComplex R).linearYonedaObj ℤ L |>.iCycles
            (p + 1) ζSm) =
          (SSetPair.chainComplexMap iBot R).f (p + 1) ≫
            (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
            (TopPair.singularChainComplexMap eU.hom R).f (p + 1) ≫ ζ' := by
        have h := congrArg (fun m ↦ m.f (p + 1))
          (biprod.lift_snd (X := C₂) (Y := C₃)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) iRight)
            (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) iBot))
        rw [← HomologicalComplex.comp_f]
        have h' := ConcreteCategory.congr_hom h
          ((((TopCat.smallSingularPair hKU hBU).chainComplex R).linearYonedaObj ℤ L).iCycles
            (p + 1) ζSm)
        have hζSm := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
          (SSetPair.cochainComplexMap (R := R) (k := ℤ) (M := L) jSm) (p + 1)) ζU
        have hζU := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
          (TopPair.singularCochainComplexMap (R := R) (k := ℤ) (M := L) eU.hom) (p + 1)) ζ
        simp only [ConcreteCategory.comp_apply] at hζSm hζU
        refine h'.trans ?_
        change (SSetPair.chainComplexMap iBot R).f (p + 1) ≫ _ = _
        rw [hζSm, hζU, ← hζ']
        rfl
      exact hcomm.symm.trans (hd₂.trans hlift)
    have hpair : TopPair.toSSetPair.map eB.inv ≫ iBot ≫ jSm ≫ TopPair.toSSetPair.map eU.hom =
        TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl Set.inter_subset_right)) := by
      have hj : iBot ≫ jSm = TopPair.toSSetPair.map (TopPair.ofInclusionMap hBU
          (Set.union_subset_union hKU hBU) (ContinuousMap.inclusion Set.subset_union_right)
          fun _ hx ↦ Set.subset_union_right hx) :=
        TopCat.toSmallSingularPair_comp_smallSingularPairToUnion hKU hBU hBU (i := 1)
          ((Matrix.cons_val_one Set.univ ![Set.univ]).trans
            (Matrix.cons_val_zero Set.univ ![])).superset
          ((Matrix.cons_val_one Kᶜ ![Bᶜ]).trans (Matrix.cons_val_zero Bᶜ ![])).superset
          Set.subset_union_right Set.subset_union_right
      rw [← Category.assoc iBot jSm, hj, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg TopPair.toSSetPair.map ?_
      rw [Iso.inv_comp_eq]
      exact TopPair.ofInclusionMap_inclusion_comp_ofInclusionIsoOfSubset_hom _ _ _ _ _ _
        (TopCat.mapsTo_id_compl Set.inter_subset_right)
    have hmap : (TopPair.singularChainComplexMap eB.inv R).f (p + 1) ≫
        (SSetPair.chainComplexMap iBot R).f (p + 1) ≫
        (SSetPair.chainComplexMap jSm R).f (p + 1) ≫
        (TopPair.singularChainComplexMap eU.hom R).f (p + 1) =
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
          (TopCat.mapsTo_id_compl Set.inter_subset_right)) R).f (p + 1) := by
      have := congrArg (fun f ↦ (SSetPair.chainComplexMap f R).f (p + 1)) hpair
      simpa only [TopPair.singularChainComplexMap, SSetPair.chainComplexMap, Functor.map_comp,
        HomologicalComplex.comp_f, Category.assoc] using this
    calc ((TopCat.toSSet.obj X).chainComplex R).d (p + 1) p ≫ ψ
        = πOf Bᶜ (p + 1) ≫ (TopPair.singularChainComplexMap eB.inv R).f (p + 1) ≫
          (P₃.singularChainComplex R).d (p + 1) p ≫ ψ₀ := by
          dsimp only [ψ]
          rw [← Category.assoc, hπ_comm Bᶜ, Category.assoc, ← HomologicalComplex.Hom.comm_assoc]
      _ = (πOf Bᶜ (p + 1) ≫ (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl Set.inter_subset_right)) R).f (p + 1)) ≫ ζ' := by
          rw [hdψ, ← hmap]
          simp only [Category.assoc]
      _ = πOf (K ∩ B)ᶜ (p + 1) ≫ ζ' := by
          rw [hπ_ofSubsetMap (TopCat.mapsTo_id_compl Set.inter_subset_right) (p + 1)]


/-- For an injective continuous map `j : W ⟶ X` and subsets `A ⊆ W`, `B ⊆ X` with `j ⁻¹' B = A`,
the induced relative singular chain map `C_k(W, A; R) ⟶ C_k(X, B; R)` is a split monomorphism in
each degree `k`. -/
theorem isSplitMono_singularChainComplexMap_of_injective
    {W X : TopCat.{0}} (R : ModuleCat.{0} ℤ) (j : W ⟶ X) (hj : Function.Injective j)
    {A : Set W} {B : Set X} (hAB : j ⁻¹' B = A) (k : ℕ) :
    IsSplitMono ((TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap j (fun _ hx ↦ hAB.symm.subset hx)) R).f k) := by
  classical
  let P₁ : TopPair.{0} := TopPair.ofSubset A
  let P₂ : TopPair.{0} := TopPair.ofSubset B
  let f : P₁ ⟶ P₂ := TopPair.ofSubsetMap j (fun _ hx ↦ hAB.symm.subset hx)
  let π₁ : ((TopCat.toSSet.obj W).chainComplex R).X k ⟶ (P₁.singularChainComplex R).X k :=
    (P₁.singularChainComplexπ R).f k
  let π₂ : ((TopCat.toSSet.obj X).chainComplex R).X k ⟶ (P₂.singularChainComplex R).X k :=
    (P₂.singularChainComplexπ R).f k
  let jS := TopCat.toSSet.map j
  -- Define `r : C_k(X; R) ⟶ C_k(W, A; R)` by pulling back simplices lying in `range j`.
  let r : ((TopCat.toSSet.obj X).chainComplex R).X k ⟶ (P₁.singularChainComplex R).X k :=
    Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R k) fun σ ↦
      if h : ∃ σ' : (TopCat.toSSet.obj W) _⦋k⦌, jS.app _ σ' = σ then
        (TopCat.toSSet.obj W).ιChainComplex h.choose ≫ π₁
      else 0
  have hr_apply (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ r =
        if h : ∃ σ' : (TopCat.toSSet.obj W) _⦋k⦌, jS.app _ σ' = σ then
          (TopCat.toSSet.obj W).ιChainComplex h.choose ≫ π₁
        else 0 :=
    Cofan.IsColimit.fac _ _ σ
  have hjS_inj : Function.Injective (jS.app (Opposite.op ⦋k⦌)) := by
    intro σ₁ σ₂ h
    apply (TopCat.toSSetObjEquiv W _).injective
    ext t
    exact hj (congrArg (fun τ ↦ (TopCat.toSSetObjEquiv X _ τ) t) h)
  -- `r` vanishes on `C_k(B; R)` because any simplex in `range j ∩ B` pulls back into `A`.
  have hB : (SSet.chainComplexMap (TopPair.toSSetPair.obj P₂).hom R).f k ≫ r = 0 := by
    refine Cofan.IsColimit.hom_ext
      ((TopPair.toSSetPair.obj P₂).left.isColimitChainComplexXCofan R k) _ _ fun τ ↦ ?_
    refine (?_ : (TopPair.toSSetPair.obj P₂).left.ιChainComplex τ ≫
      ((SSet.chainComplexMap (TopPair.toSSetPair.obj P₂).hom R).f k ≫ r) = 0).trans
        Limits.comp_zero.symm
    have hι := SSet.ι_chainComplexMap_f _ _ (TopPair.toSSetPair.obj P₂).hom R τ
    let σ : (TopCat.toSSet.obj X) _⦋k⦌ := (TopPair.toSSetPair.obj P₂).hom.app _ τ
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hι).trans ((hr_apply σ).trans ?_))
    split_ifs with h
    · set σ' := h.choose
      have hσ' : jS.app _ σ' = (TopPair.toSSetPair.obj P₂).hom.app _ τ := h.choose_spec
      have hmem : ∀ t, (TopCat.toSSetObjEquiv W _ σ') t ∈ A := fun t ↦ by
        rw [← hAB, Set.mem_preimage]
        have ht : j ((TopCat.toSSetObjEquiv W _ σ') t) =
            ((TopCat.toSSetObjEquiv (TopCat.of ↥B) _ τ) t).1 :=
          congrArg (fun s ↦ (TopCat.toSSetObjEquiv X _ s) t) hσ'
        rw [ht]
        exact ((TopCat.toSSetObjEquiv (TopCat.of ↥B) _ τ) t).2
      let τ' : (TopCat.toSSet.obj (TopCat.of ↥A)) _⦋k⦌ :=
        (TopCat.toSSetObjEquiv (TopCat.of ↥A) _).symm
          ⟨fun t ↦ ⟨(TopCat.toSSetObjEquiv W _ σ') t, hmem t⟩,
            (map_continuous (TopCat.toSSetObjEquiv W _ σ')).subtype_mk hmem⟩
      have hτ' : (TopPair.toSSetPair.obj P₁).hom.app _ τ' = σ' := by
        apply (TopCat.toSSetObjEquiv W _).injective
        ext t
        rfl
      have hfac : ((TopPair.toSSetPair.obj P₁).left.ιChainComplex τ') ≫
            (SSet.chainComplexMap (TopPair.toSSetPair.obj P₁).hom R).f k =
          (TopCat.toSSet.obj W).ιChainComplex σ' :=
        (SSet.ι_chainComplexMap_f _ _ (TopPair.toSSetPair.obj P₁).hom R τ').trans
          (congrArg (TopCat.toSSet.obj W).ιChainComplex hτ')
      exact (congrArg (· ≫ π₁) hfac.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((TopPair.toSSetPair.obj P₁).chainComplex_condition_f R k)).trans
          Limits.comp_zero))
    · rfl
  -- Descend `r` to the relative quotient `C_k(X, B; R) ⟶ C_k(W, A; R)`.
  let ρ : (P₂.singularChainComplex R).X k ⟶ (P₁.singularChainComplex R).X k :=
    ((TopPair.toSSetPair.obj P₂).isColimitCokernelCoforkChainComplexX R k).desc
      (CokernelCofork.ofπ r hB)
  have hρ : π₂ ≫ ρ = r :=
    ((TopPair.toSSetPair.obj P₂).isColimitCokernelCoforkChainComplexX R k).fac _
      WalkingParallelPair.one
  have hπ : π₁ ≫ (TopPair.singularChainComplexMap f R).f k =
      (SSet.chainComplexMap jS R).f k ≫ π₂ := by
    have hnat := TopPair.singularChainComplexπ_pair_naturality f R
    have hfst : TopPair.Hom.fst f = j := TopPair.ofSubsetMap_fst _ _
    rw [hfst] at hnat
    exact (congrArg (fun m ↦ m.f k) hnat).symm
  have hEpi : Epi π₁ := inferInstanceAs (Epi (((TopPair.toSSetPair.obj P₁).chainComplexπ R).f k))
  refine ⟨⟨ρ, (cancel_epi π₁).1 ?_⟩⟩
  rw [Category.comp_id, ← Category.assoc, hπ, Category.assoc, hρ]
  refine Cofan.IsColimit.hom_ext ((TopCat.toSSet.obj W).isColimitChainComplexXCofan R k) _ _
    fun σ' ↦ ?_
  change (TopCat.toSSet.obj W).ιChainComplex σ' ≫ ((SSet.chainComplexMap jS R).f k ≫ r) =
    (TopCat.toSSet.obj W).ιChainComplex σ' ≫ π₁
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, hr_apply]
  have hex : ∃ σ'' : (TopCat.toSSet.obj W) _⦋k⦌, jS.app _ σ'' = jS.app _ σ' := ⟨σ', rfl⟩
  simp only [hex, ↓reduceDIte, hjS_inj hex.choose_spec]


end PaperLib.AlgebraicTopology.Duality.MayerVietorisCochain
