module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence

import TauCeti.Algebra.Homology.Bifunctor.Support
import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# The Universal Coefficient Theorem for Chain Complexes

For a nonnegatively graded chain complex `K` of modules over a commutative ring `k` and a `k`-module
`M`, the degreewise tensor complex `((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K`
receives the **chain universal coefficient comparison map**
`HomologicalComplex.chainUniversalCoefficientMap K M n : K.homology n ⊗ M ⟶ H_n(K ⊗_k M)` sending
`[z] ⊗ m` to `[z ⊗ m]`.

Specializing the algebraic Künneth sequence (`HomologicalComplex.homologyKunnethShortComplex`) to
the pair `(M[0], K)` via the braided single-summand isomorphism `M[0] ⊗ K ≅ K ⊗_k M`
(`HomologicalComplex.singleZeroTensorRightIso`) yields:

1. **Degree zero** (`HomologicalComplex.isIso_chainUniversalCoefficientMap_zero`,
   `HomologicalComplex.chainUniversalCoefficientZeroIso`): without projectivity assumptions on `K`
   or `M`, right exactness of `- ⊗_k M` makes `κ_0(K, M)` an isomorphism, natural in `K` and `M`.
2. **Exactness and naturality in positive degrees**
   (`HomologicalComplex.chainUniversalCoefficientToTor`,
   `HomologicalComplex.chainUniversalCoefficientShortComplex_shortExact`,
   `HomologicalComplex.chainUniversalCoefficientShortComplexMap`): when `Z_q(K)` and `K_q / Z_q(K)`
   are projective for all `q` (which holds automatically when each `K_q` is projective and every
   `k`-module has projective dimension at most `1`), the universal coefficient sequence
   `0 ⟶ H_{m+1}(K) ⊗_k M ⟶ H_{m+1}(K ⊗_k M) ⟶ Tor_1^k(M, H_m(K)) ⟶ 0` is short exact and natural
   in chain maps `φ : K ⟶ K'` and `k`-linear maps `ψ : M ⟶ M'`.
3. **Splitting** (`HomologicalComplex.chainUniversalCoefficientSplitting`,
   `HomologicalComplex.chainUniversalCoefficientBiprodIso`): because `M[0]` has zero differential,
   its cycle inclusions are isomorphisms in every degree, so the universal coefficient short exact
   sequence splits unconditionally in `M`, decomposing `H_{m+1}(K ⊗_k M)` as the direct sum of
   `H_{m+1}(K) ⊗_k M` and `Tor_1^k(M, H_m(K))`.

## Main declarations

* `HomologicalComplex.cyclesUniversalCoefficientMap`,
  `HomologicalComplex.chainUniversalCoefficientMap`: cycle-level and homology-level universal
  coefficient comparison maps `K.homology n ⊗ M ⟶ H_n(K ⊗_k M)`, with naturality in `K` and `M`.
* `HomologicalComplex.singleZeroTensorRightIso`,
  `HomologicalComplex.singleZeroHomologyTensorIso`,
  `HomologicalComplex.singleZeroHomologyTorIso`: canonical braided identifications comparing
  `M[0] ⊗ K`, its Künneth tensor source, and its Künneth `Tor_1` target with `K ⊗_k M`,
  `H_n(K) ⊗_k M`, and `Tor_1^k(M, H_m(K))`.
* `HomologicalComplex.chainUniversalCoefficientToTor`: the universal coefficient `Tor_1` morphism
  `H_{m+1}(K ⊗_k M) ⟶ Tor_1^k(M, H_m(K))`, with naturality in `K` and `M`.
* `HomologicalComplex.isIso_chainUniversalCoefficientMap_zero`,
  `HomologicalComplex.chainUniversalCoefficientZeroIso`: unconditional degree-zero isomorphism.
* `HomologicalComplex.chainUniversalCoefficientShortComplex`,
  `HomologicalComplex.chainUniversalCoefficientShortComplex_shortExact`,
  `HomologicalComplex.chainUniversalCoefficientShortComplexMap`: the short exact universal
  coefficient sequence and its functoriality in both arguments.
* `HomologicalComplex.chainUniversalCoefficientSplitting`,
  `HomologicalComplex.chainUniversalCoefficientBiprodIso`: splitting of the universal coefficient
  short exact sequence and the resulting binary biproduct isomorphism.
* `ModuleCat.algebraTensorRightObj`, `ModuleCat.algebraTorObj`: `S`-module structures on `A ⊗_k S`
  and `Tor_n^k(S, A)` for any commutative `k`-algebra `S`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace CategoryTheory

variable {k : Type u} [CommRing k]

/-- Left-derived tensor functor `Tor_n^k(-, -)` is additive in its first (underived) variable. -/
instance instAdditiveTorModuleCat (n : ℕ) : (Tor (ModuleCat.{u} k) n).Additive where
  map_add {_ _ _ _} := by
    ext Z : 2
    simp only [Tor_map, Functor.map_add, NatTrans.leftDerived_add, NatTrans.app_add]
    rfl

end CategoryTheory

namespace HomologicalComplex

variable {k : Type u} [CommRing k]

section ComparisonMap

variable (K : ChainComplex (ModuleCat.{u} k) ℕ) (M : ModuleCat.{u} k)

/-- Cycle-level universal coefficient map `Z_n(K) ⊗_k M ⟶ Z_n(K ⊗_k M)` sending `z ⊗ m` to the
cycle `z ⊗ m` in `((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K`. -/
def cyclesUniversalCoefficientMap (n : ℕ) :
    K.cycles n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).cycles n :=
  (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).liftCycles
    (K.iCycles n ▷ M) ((ComplexShape.down ℕ).next n) rfl
    (by
      dsimp
      rw [← comp_whiskerRight, K.iCycles_d, MonoidalPreadditive.zero_whiskerRight])

/-- Definitional expansion of `HomologicalComplex.cyclesUniversalCoefficientMap`. -/
lemma cyclesUniversalCoefficientMap_def (n : ℕ) :
    cyclesUniversalCoefficientMap K M n =
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).liftCycles
        (K.iCycles n ▷ M) ((ComplexShape.down ℕ).next n) rfl
        (by
          dsimp
          rw [← comp_whiskerRight, K.iCycles_d, MonoidalPreadditive.zero_whiskerRight]) :=
  (rfl)

/-- Composing `cyclesUniversalCoefficientMap K M n` with the cycle inclusion of `K ⊗_k M` yields
`K.iCycles n ▷ M`. -/
@[reassoc (attr := simp), grind =]
lemma cyclesUniversalCoefficientMap_iCycles (n : ℕ) :
    cyclesUniversalCoefficientMap K M n ≫
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).iCycles n =
    K.iCycles n ▷ M :=
  liftCycles_i _ _ _ _ _

/-- **Chain universal coefficient comparison map**
`κ_n(K, M) : H_n(K) ⊗_k M ⟶ H_n(K ⊗_k M)` sending `[z] ⊗ m` to `[z ⊗ m]` in the degreewise tensor
complex `((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K`. -/
def chainUniversalCoefficientMap (n : ℕ) :
    K.homology n ⊗ M ⟶ (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homology n :=
  Cofork.IsColimit.desc (K.homologyWhiskerRightIsCokernel n M)
    (cyclesUniversalCoefficientMap K M n ≫
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n)
    (by
      by_cases hi : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev n) n
      · rw [zero_comp, ← Category.assoc]
        have hbd : (K.toCycles ((ComplexShape.down ℕ).prev n) n ▷ M) ≫
            cyclesUniversalCoefficientMap K M n =
            (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).toCycles
              ((ComplexShape.down ℕ).prev n) n := by
          rw [← cancel_mono ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).iCycles n)]
          simp [← comp_whiskerRight]
        rw [hbd, toCycles_comp_homologyπ]
      · rw [toCycles_eq_zero _ hi, MonoidalPreadditive.zero_whiskerRight, zero_comp])

/-- Definitional expansion of `HomologicalComplex.chainUniversalCoefficientMap`. -/
lemma chainUniversalCoefficientMap_def (n : ℕ) :
    chainUniversalCoefficientMap K M n =
      Cofork.IsColimit.desc (K.homologyWhiskerRightIsCokernel n M)
        (cyclesUniversalCoefficientMap K M n ≫
          (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n)
        (by
          by_cases hi : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev n) n
          · rw [zero_comp, ← Category.assoc]
            have hbd : (K.toCycles ((ComplexShape.down ℕ).prev n) n ▷ M) ≫
                cyclesUniversalCoefficientMap K M n =
                (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).toCycles
                  ((ComplexShape.down ℕ).prev n) n := by
              rw [← cancel_mono
                ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).iCycles n)]
              simp [← comp_whiskerRight]
            rw [hbd, toCycles_comp_homologyπ]
          · rw [toCycles_eq_zero _ hi, MonoidalPreadditive.zero_whiskerRight, zero_comp]) :=
  (rfl)

/-- Characterization of `HomologicalComplex.chainUniversalCoefficientMap` on homology classes of
cycles: `[z] ⊗ m` maps to `[z ⊗ m]`. -/
@[reassoc (attr := simp), grind =]
lemma homologyπ_whiskerRight_chainUniversalCoefficientMap (n : ℕ) :
    (K.homologyπ n ▷ M) ≫ chainUniversalCoefficientMap K M n =
      cyclesUniversalCoefficientMap K M n ≫
        (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n :=
  Cofork.IsColimit.π_desc' (K.homologyWhiskerRightIsCokernel n M) _ _

/-- Pointwise evaluation of `HomologicalComplex.chainUniversalCoefficientMap` on pure tensors
`[z] ⊗ₜ m` for a cycle `z ∈ Z_n(K)` and `m ∈ M`. -/
@[simp, grind =]
lemma chainUniversalCoefficientMap_tmul (n : ℕ) (z : K.cycles n) (m : M) :
    chainUniversalCoefficientMap K M n (K.homologyπ n z ⊗ₜ[k] m) =
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n
        (cyclesUniversalCoefficientMap K M n (z ⊗ₜ[k] m)) := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (homologyπ_whiskerRight_chainUniversalCoefficientMap K M n))
    (z ⊗ₜ[k] m)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerRight] at h
  exact h

end ComparisonMap

section NaturalityComparison

variable {K K' : ChainComplex (ModuleCat.{u} k) ℕ} {M M' : ModuleCat.{u} k}

/-- Naturality of `HomologicalComplex.cyclesUniversalCoefficientMap` in both the chain complex `K`
and the coefficient module `M`. -/
@[reassoc]
lemma cyclesUniversalCoefficientMap_naturality (φ : K ⟶ K') (ψ : M ⟶ M') (n : ℕ) :
    (cyclesMap φ n ⊗ₘ ψ) ≫ cyclesUniversalCoefficientMap K' M' n =
      cyclesUniversalCoefficientMap K M n ≫
        cyclesMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
          (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') n := by
  rw [← cancel_mono ((((tensorRight M').mapHomologicalComplex (.down ℕ)).obj K').iCycles n)]
  simp only [Category.assoc, cyclesUniversalCoefficientMap_iCycles, cyclesMap_i,
    cyclesUniversalCoefficientMap_iCycles_assoc, comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, tensorHom_def]
  change (cyclesMap φ n ▷ M) ≫ (K'.cycles n ◁ ψ) ≫ (K'.iCycles n ▷ M') =
    (K.iCycles n ▷ M) ≫ (φ.f n ▷ M) ≫ (K'.X n ◁ ψ)
  rw [whisker_exchange, ← comp_whiskerRight_assoc, cyclesMap_i, comp_whiskerRight_assoc]

/-- **Naturality of the chain universal coefficient comparison map** in both chain maps
`φ : K ⟶ K'` and `k`-linear maps `ψ : M ⟶ M'`. -/
@[reassoc]
theorem chainUniversalCoefficientMap_naturality (φ : K ⟶ K') (ψ : M ⟶ M') (n : ℕ) :
    (homologyMap φ n ⊗ₘ ψ) ≫ chainUniversalCoefficientMap K' M' n =
      chainUniversalCoefficientMap K M n ≫
        homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
          (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') n := by
  refine Cofork.IsColimit.hom_ext (K.homologyWhiskerRightIsCokernel n M) ?_
  dsimp only [Cofork.π_ofπ]
  have hπ : (K.homologyπ n ▷ M) ≫ (homologyMap φ n ⊗ₘ ψ) =
      (cyclesMap φ n ⊗ₘ ψ) ≫ (K'.homologyπ n ▷ M') := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, homologyπ_naturality, comp_whiskerRight_assoc,
      ← whisker_exchange, tensorHom_def, Category.assoc]
  rw [reassoc_of% hπ, homologyπ_whiskerRight_chainUniversalCoefficientMap,
    homologyπ_whiskerRight_chainUniversalCoefficientMap_assoc,
    cyclesUniversalCoefficientMap_naturality_assoc, homologyπ_naturality]

/-- Naturality of `HomologicalComplex.chainUniversalCoefficientMap` in the chain complex `K` for a
fixed module `M`. -/
@[reassoc]
theorem chainUniversalCoefficientMap_naturality_left (φ : K ⟶ K') (M : ModuleCat.{u} k) (n : ℕ) :
    (homologyMap φ n ▷ M) ≫ chainUniversalCoefficientMap K' M n =
      chainUniversalCoefficientMap K M n ≫
        homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ) n := by
  simpa [tensorHom_id] using chainUniversalCoefficientMap_naturality φ (𝟙 M) n

/-- Naturality of `HomologicalComplex.chainUniversalCoefficientMap` in the coefficient module `M`
for a fixed chain complex `K`. -/
@[reassoc]
theorem chainUniversalCoefficientMap_naturality_right (K : ChainComplex (ModuleCat.{u} k) ℕ)
    (ψ : M ⟶ M') (n : ℕ) :
    (K.homology n ◁ ψ) ≫ chainUniversalCoefficientMap K M' n =
      chainUniversalCoefficientMap K M n ≫
        homologyMap
          ((NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K) n := by
  simpa [id_tensorHom] using chainUniversalCoefficientMap_naturality (𝟙 K) ψ n

end NaturalityComparison

section DegreeZero

variable (K : ChainComplex (ModuleCat.{u} k) ℕ) (M : ModuleCat.{u} k)

/-- In degree `0`, the cycle comparison map `Z_0(K) ⊗_k M ⟶ Z_0(K ⊗_k M)` is unconditionally an
isomorphism since both outgoing differentials vanish. -/
instance isIso_cyclesUniversalCoefficientMap_zero :
    IsIso (cyclesUniversalCoefficientMap K M 0) := by
  let KM := ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K
  have hK : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 _ rfl (K.shape _ _ (by simp))
  have hKM : IsIso (KM.iCycles 0) :=
    KM.isIso_iCycles 0 _ rfl (KM.shape _ _ (by simp))
  have hw : IsIso (K.iCycles 0 ▷ M) := (tensorRight M).map_isIso (K.iCycles 0)
  have : IsIso (cyclesUniversalCoefficientMap K M 0 ≫ KM.iCycles 0) := by
    rw [cyclesUniversalCoefficientMap_iCycles]
    exact hw
  exact IsIso.of_isIso_comp_right _ (KM.iCycles 0)

/-- **Universal Coefficient Theorem in degree zero**: without projectivity hypotheses on `K` or `M`,
right exactness of `- ⊗_k M` makes `κ_0(K, M) : H_0(K) ⊗_k M ⟶ H_0(K ⊗_k M)` an isomorphism. -/
instance isIso_chainUniversalCoefficientMap_zero :
    IsIso (chainUniversalCoefficientMap K M 0) := by
  let KM := ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K
  have hcKM := KM.homologyIsCokernel ((ComplexShape.down ℕ).prev 0) 0 rfl
  let invMap : KM.homology 0 ⟶ K.homology 0 ⊗ M :=
    Cofork.IsColimit.desc hcKM
      (inv (cyclesUniversalCoefficientMap K M 0) ≫ (K.homologyπ 0 ▷ M))
      (by
        rw [zero_comp]
        have hbd : KM.toCycles ((ComplexShape.down ℕ).prev 0) 0 =
            (K.toCycles ((ComplexShape.down ℕ).prev 0) 0 ▷ M) ≫
              cyclesUniversalCoefficientMap K M 0 := by
          rw [← cancel_mono (KM.iCycles 0)]
          simp [KM, ← comp_whiskerRight]
        rw [hbd, Category.assoc, IsIso.hom_inv_id_assoc, ← comp_whiskerRight,
          toCycles_comp_homologyπ, MonoidalPreadditive.zero_whiskerRight])
  have hinv : KM.homologyπ 0 ≫ invMap =
      inv (cyclesUniversalCoefficientMap K M 0) ≫ (K.homologyπ 0 ▷ M) :=
    Cofork.IsColimit.π_desc' hcKM _ _
  refine ⟨invMap, ?_, ?_⟩
  · refine Cofork.IsColimit.hom_ext (K.homologyWhiskerRightIsCokernel 0 M) ?_
    dsimp only [Cofork.π_ofπ]
    rw [homologyπ_whiskerRight_chainUniversalCoefficientMap_assoc, hinv,
      IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · refine Cofork.IsColimit.hom_ext hcKM ?_
    dsimp only [Cofork.π_ofπ]
    rw [reassoc_of% hinv, homologyπ_whiskerRight_chainUniversalCoefficientMap,
      IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

/-- Bundled `k`-linear isomorphism `H_0(K) ⊗_k M ≅ H_0(K ⊗_k M)` in degree zero, natural in `K`
and `M` via `HomologicalComplex.chainUniversalCoefficientMap_naturality`. -/
def chainUniversalCoefficientZeroIso :
    K.homology 0 ⊗ M ≅ (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homology 0 :=
  asIso (chainUniversalCoefficientMap K M 0)

/-- The forward morphism of `chainUniversalCoefficientZeroIso K M` is
`chainUniversalCoefficientMap K M 0`. -/
@[simp, grind =]
lemma chainUniversalCoefficientZeroIso_hom :
    (chainUniversalCoefficientZeroIso K M).hom = chainUniversalCoefficientMap K M 0 :=
  (rfl)

end DegreeZero

section SingleZeroComparison

variable (K : ChainComplex (ModuleCat.{u} k) ℕ) (M : ModuleCat.{u} k)

/-- Degree-`j` component of the braided identification `(M[0] ⊗ K)_j ≅ K_j ⊗_k M`. -/
private def singleZeroTensorRightXIso (j : ℕ) :
    (HomologicalComplex.tensorObj ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K).X j ≅
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).X j :=
  mapBifunctorSingleSummandIso _ K (curriedTensor (ModuleCat.{u} k)) (.down ℕ) 0 j j
      (zero_add j) (fun p q hpq hne ↦ by
        have hp : p ≠ 0 := by rintro rfl; exact hne ⟨rfl, by simpa using hpq⟩
        exact (tensorRight (K.X q)).map_isZero (isZero_single_obj_X (.down ℕ) 0 M p hp)) ≪≫
    ((singleObjXSelf (.down ℕ) 0 M) ⊗ᵢ Iso.refl (K.X j)) ≪≫
    β_ M (K.X j)

/-- Canonical chain isomorphism `M[0] ⊗ K ≅ ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K`
identifying the bidegree `(0, j)` summand `M ⊗_k K_j` with `K_j ⊗_k M` via tensor symmetry. -/
def singleZeroTensorRightIso :
    HomologicalComplex.tensorObj ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K ≅
      ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K :=
  (Hom.isoOfComponents (fun j ↦ (singleZeroTensorRightXIso K M j).symm) (fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    simp only [singleZeroTensorRightXIso, Iso.symm_hom, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
      Functor.mapHomologicalComplex_obj_d, Category.assoc, mapBifunctorSingleSummandIso_inv]
    rw [show (tensorRight M).map (K.d (j + 1) j) ≫ (β_ M (K.X j)).inv ≫
          ((singleObjXSelf (.down ℕ) 0 M).inv ⊗ₘ 𝟙 (K.X j)) ≫
            ιMapBifunctor ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K
              (curriedTensor (ModuleCat.{u} k)) (.down ℕ) 0 j j (zero_add j) =
        (β_ M (K.X (j + 1))).inv ≫ (M ◁ K.d (j + 1) j) ≫
          ((singleObjXSelf (.down ℕ) 0 M).inv ⊗ₘ 𝟙 (K.X j)) ≫
            ιMapBifunctor ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K
              (curriedTensor (ModuleCat.{u} k)) (.down ℕ) 0 j j (zero_add j) by
      rw [← BraidedCategory.braiding_inv_naturality_left_assoc]; rfl]
    congr 1
    rw [tensorHom_id, tensorHom_id, whisker_exchange_assoc]
    congr 1
    rw [mapBifunctor.d_eq, Preadditive.comp_add, ChainComplex.ιTensorObj_D₁_zero,
      ChainComplex.ιTensorObj_D₂_succ _ _ 0 j j (zero_add (j + 1)), zero_add, pow_zero,
      one_smul])).symm

/-- Restricting `(singleZeroTensorRightIso K M).hom.f j` to the bidegree `(0, j)` summand agrees
with the canonical identification `M[0]_0 ⊗ K_j ≅ M ⊗ K_j` followed by the tensor braiding. -/
@[reassoc (attr := simp), grind =]
lemma ιTensorObj_singleZeroTensorRightIso_hom_f (j : ℕ) :
    ιTensorObj ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K 0 j j (zero_add j) ≫
        (singleZeroTensorRightIso K M).hom.f j =
      ((singleObjXSelf (.down ℕ) 0 M).hom ⊗ₘ 𝟙 (K.X j)) ≫ (β_ M (K.X j)).hom := by
  simp only [singleZeroTensorRightIso, Iso.symm_hom, Hom.isoOfComponents_inv_f, Iso.symm_inv,
    singleZeroTensorRightXIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
    ι_mapBifunctorSingleSummandIso_hom_assoc]

/-- Explicit degree-`j` formula for the inverse `(singleZeroTensorRightIso K M).inv.f j` into the
bidegree `(0, j)` summand of `M[0] ⊗ K`. -/
@[simp, grind =]
lemma singleZeroTensorRightIso_inv_f (j : ℕ) :
    (singleZeroTensorRightIso K M).inv.f j =
      (β_ M (K.X j)).inv ≫ ((singleObjXSelf (.down ℕ) 0 M).inv ⊗ₘ 𝟙 (K.X j)) ≫
        ιTensorObj ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K 0 j j (zero_add j) := by
  simp only [singleZeroTensorRightIso, Iso.symm_inv, Hom.isoOfComponents_hom_f, Iso.symm_hom,
    singleZeroTensorRightXIso, Iso.trans_inv, tensorIso_inv, Iso.refl_inv, Category.assoc,
    mapBifunctorSingleSummandIso_inv]

/-- Naturality of `HomologicalComplex.singleZeroTensorRightIso` in both `K` and `M`. -/
@[reassoc]
lemma singleZeroTensorRightIso_hom_naturality {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} (φ : K ⟶ K') (ψ : M ⟶ M') :
    tensorHom ((single (ModuleCat.{u} k) (.down ℕ) 0).map ψ) φ ≫
        (singleZeroTensorRightIso K' M').hom =
      (singleZeroTensorRightIso K M).hom ≫
        ((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
          (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K' := by
  ext j : 1
  refine mapBifunctor.hom_ext fun p q (hpq : p + q = j) ↦ ?_
  rcases p with _ | p
  · obtain rfl : q = j := by simpa using hpq
    simp only [comp_f, ι_tensorHom_assoc, ιTensorObj_singleZeroTensorRightIso_hom_f,
      ιTensorObj_singleZeroTensorRightIso_hom_f_assoc, Functor.mapHomologicalComplex_map_f,
      NatTrans.mapHomologicalComplex_app_f, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      single_map_f_self, Category.assoc]
    have h1 : ((singleObjXSelf (.down ℕ) 0 M).hom ≫ ψ ≫ (singleObjXSelf (.down ℕ) 0 M').inv ≫
          (singleObjXSelf (.down ℕ) 0 M').hom ⊗ₘ φ.f q) =
        ((singleObjXSelf (.down ℕ) 0 M).hom ⊗ₘ 𝟙 (K.X q)) ≫ (ψ ⊗ₘ φ.f q) := by
      rw [Iso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [reassoc_of% h1]
    congr 1
    rw [BraidedCategory.braiding_naturality, tensorHom_def]
    rfl
  · exact ((tensorRight (K.X q)).map_isZero
      (isZero_single_obj_X (.down ℕ) 0 M (p + 1) (Nat.succ_ne_zero p))).eq_of_src _ _

/-- Canonical isomorphism collapsing the Künneth tensor source
`⨁_{p + q = n} H_p(M[0]) ⊗_k H_q(K)` to its single nonzero `(0, n)` summand `H_n(K) ⊗_k M`. -/
def singleZeroHomologyTensorIso (n : ℕ) :
    GradedObject.Monoidal.tensorObj
      (fun p ↦ ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homology p)
      (fun q ↦ K.homology q) n ≅ K.homology n ⊗ M where
  hom := GradedObject.Monoidal.tensorObjDesc fun p q hpq ↦
    match p, hpq with
    | 0, hpq =>
      ((singleObjHomologySelfIso (.down ℕ) 0 M).hom ⊗ₘ
        eqToHom (congrArg (fun r ↦ K.homology r) (by omega : q = n))) ≫ (β_ M (K.homology n)).hom
    | _ + 1, _ => 0
  inv := (β_ (K.homology n) M).hom ≫
    ((singleObjHomologySelfIso (.down ℕ) 0 M).inv ▷ K.homology n) ≫
    GradedObject.Monoidal.ιTensorObj
      (fun p ↦ ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homology p)
      (fun q ↦ K.homology q) 0 n n (zero_add n)
  hom_inv_id := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    rcases p with _ | p
    · obtain rfl : q = n := by simpa using hpq
      simp only [GradedObject.Monoidal.ι_tensorObjDesc_assoc, eqToHom_refl, tensorHom_id,
        Category.assoc, SymmetricCategory.symmetry_assoc, ← comp_whiskerRight_assoc,
        Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · exact ((tensorRight (K.homology q)).map_isZero
        (isZero_single_obj_homology (.down ℕ) 0 M (p + 1) (Nat.succ_ne_zero p))).eq_of_src _ _
  inv_hom_id := by
    simp only [Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc, eqToHom_refl, tensorHom_id,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      SymmetricCategory.symmetry]

/-- Comparison between `HomologicalComplex.chainUniversalCoefficientMap` and the algebraic Künneth
map `HomologicalComplex.homologyKunneth` of `(M[0], K)` via braiding. -/
@[reassoc]
theorem singleZeroHomologyTensorIso_inv_comp_homologyKunneth (n : ℕ) :
    (singleZeroHomologyTensorIso K M n).inv ≫
      homologyKunneth ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K n ≫
      homologyMap (singleZeroTensorRightIso K M).hom n =
    chainUniversalCoefficientMap K M n := by
  refine Cofork.IsColimit.hom_ext (K.homologyWhiskerRightIsCokernel n M) ?_
  dsimp only [Cofork.π_ofπ]
  rw [homologyπ_whiskerRight_chainUniversalCoefficientMap]
  simp only [singleZeroHomologyTensorIso, Category.assoc, ι_homologyKunneth_assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc]
  rw [← singleObjCyclesSelfIso_inv_homologyπ]
  have h1 : (M ◁ K.homologyπ n) ≫
      (((singleObjCyclesSelfIso (.down ℕ) 0 M).inv ≫
        ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homologyπ 0) ▷ K.homology n) =
    ((singleObjCyclesSelfIso (.down ℕ) 0 M).inv ▷ K.cycles n) ≫
      (((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homologyπ 0 ⊗ₘ K.homologyπ n) := by
    rw [comp_whiskerRight, whisker_exchange_assoc, ← tensorHom_def']
  rw [reassoc_of% h1, homologyπ_tensorHom_homologyCross_assoc, homologyπ_naturality]
  have h2 : (β_ (K.cycles n) M).hom ≫
      ((singleObjCyclesSelfIso (.down ℕ) 0 M).inv ▷ K.cycles n) ≫
      cyclesCross ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K 0 n n (zero_add n) ≫
      cyclesMap (singleZeroTensorRightIso K M).hom n =
    cyclesUniversalCoefficientMap K M n := by
    rw [← cancel_mono ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).iCycles n)]
    simp only [Category.assoc, cyclesMap_i, cyclesCross_iCycles_assoc,
      cyclesUniversalCoefficientMap_iCycles, ιTensorObj_singleZeroTensorRightIso_hom_f]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, ← singleObjCyclesSelfIso_hom,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.id_comp,
      id_tensorHom, BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]
  rw [← Category.assoc _ _ ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n),
    ← Category.assoc _ _ ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n),
    ← Category.assoc _ _ ((((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homologyπ n),
    h2]

/-- Canonical isomorphism collapsing the Künneth `Tor_1` target
`⨁_{p + q = m} Tor_1^k(H_p(M[0]), H_q(K))` to its single nonzero `(0, m)` summand
`Tor_1^k(M, H_m(K))`. -/
def singleZeroHomologyTorIso (m : ℕ) :
    homologyTor ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K m ≅
      ((Tor (ModuleCat.{u} k) 1).obj M).obj (K.homology m) where
  hom := GradedObject.mapBifunctorMapObjDesc fun p q (hpq : p + q = m) ↦
    match p, hpq with
    | 0, hpq =>
      ((Tor (ModuleCat.{u} k) 1).map (singleObjHomologySelfIso (.down ℕ) 0 M).hom).app
        (K.homology q) ≫
        ((Tor (ModuleCat.{u} k) 1).obj M).map
          (eqToHom (congrArg (fun r ↦ K.homology r) (by omega : q = m)))
    | _ + 1, _ => 0
  inv := (((Tor (ModuleCat.{u} k) 1).map
      (singleObjHomologySelfIso (.down ℕ) 0 M).inv).app (K.homology m)) ≫
    GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} k) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homology p)
      (fun q ↦ K.homology q) 0 m m (zero_add m)
  hom_inv_id := by
    refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q hpq ↦ ?_
    rcases p with _ | p
    · obtain rfl : q = m := by simpa using hpq
      rw [GradedObject.ι_mapBifunctorMapObjDesc_assoc]
      dsimp only
      rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id,
        ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
    · have h0 : IsZero (((Tor (ModuleCat.{u} k) 1).obj
          (((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homology (p + 1))).obj (K.homology q)) :=
        ((evaluation _ _).obj (K.homology q)).map_isZero
          ((Tor (ModuleCat.{u} k) 1).map_isZero
            (isZero_single_obj_homology (.down ℕ) 0 M (p + 1) (Nat.succ_ne_zero p)))
      exact h0.eq_of_src _ _
  inv_hom_id := by
    rw [Category.assoc, GradedObject.ι_mapBifunctorMapObjDesc]
    dsimp only
    rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]

/-- Naturality of `HomologicalComplex.singleZeroHomologyTorIso` in both `K` and `M`. -/
@[reassoc]
lemma singleZeroHomologyTorIso_hom_naturality {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{u} k) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ homologyMap ((single (ModuleCat.{u} k) (.down ℕ) 0).map ψ) p)
      (fun q ↦ homologyMap φ q) m ≫ (singleZeroHomologyTorIso K' M' m).hom =
    (singleZeroHomologyTorIso K M m).hom ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (K.homology m) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map (homologyMap φ m) := by
  refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q hpq ↦ ?_
  rcases p with _ | p
  · obtain rfl : q = m := by simpa using hpq
    simp only [singleZeroHomologyTorIso, GradedObject.ι_mapBifunctorMapMap_assoc,
      GradedObject.ι_mapBifunctorMapObjDesc, GradedObject.ι_mapBifunctorMapObjDesc_assoc,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [((Tor (ModuleCat.{u} k) 1).map
      (singleObjHomologySelfIso (.down ℕ) 0 M').hom).naturality (homologyMap φ q)]
    rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
      singleObjHomologySelfIso_hom_naturality, CategoryTheory.Functor.map_comp,
      NatTrans.comp_app_assoc]
  · have h0 : IsZero (((Tor (ModuleCat.{u} k) 1).obj
        (((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).homology (p + 1))).obj (K.homology q)) :=
      ((evaluation _ _).obj (K.homology q)).map_isZero
        ((Tor (ModuleCat.{u} k) 1).map_isZero
          (isZero_single_obj_homology (.down ℕ) 0 M (p + 1) (Nat.succ_ne_zero p)))
    exact h0.eq_of_src _ _

end SingleZeroComparison

section SplitMono

variable (K : ChainComplex (ModuleCat.{u} k) ℕ) (M : ModuleCat.{u} k)
  [∀ q, Projective (cokernel (K.iCycles q))]

/-- `κ_n(K, M)` is a split monomorphism when `K_q / Z_q(K)` is projective for all `q`, with no
projectivity or splitting assumption on `M`. -/
theorem isSplitMono_chainUniversalCoefficientMap (n : ℕ) :
    IsSplitMono (chainUniversalCoefficientMap K M n) := by
  have (p : ℕ) : IsSplitMono (((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).iCycles p) :=
    have : IsIso (((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).iCycles p) :=
      ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M).isIso_iCycles p _ rfl (by simp)
    IsSplitMono.of_iso _
  have := isSplitMono_homologyKunneth ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K n
  rw [← singleZeroHomologyTensorIso_inv_comp_homologyKunneth]
  infer_instance

end SplitMono

section PositiveDegrees

variable (K : ChainComplex (ModuleCat.{u} k) ℕ) (M : ModuleCat.{u} k)
  [∀ q, Projective (cokernel (K.iCycles q))] [∀ q, Projective (K.cycles q)]

/-- **Universal coefficient `Tor` map**
`τ_{m+1}(K, M) : H_{m+1}(K ⊗_k M) ⟶ Tor_1^k(M, H_m(K))`, transported from
`HomologicalComplex.homologyToTor ((single _ _ 0).obj M) K m` across
`HomologicalComplex.singleZeroTensorRightIso` and `HomologicalComplex.singleZeroHomologyTorIso`. -/
def chainUniversalCoefficientToTor (m : ℕ) :
    (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homology (m + 1) ⟶
      ((Tor (ModuleCat.{u} k) 1).obj M).obj (K.homology m) :=
  homologyMap (singleZeroTensorRightIso K M).inv (m + 1) ≫
    homologyToTor ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K m ≫
    (singleZeroHomologyTorIso K M m).hom

/-- Definitional expansion of `HomologicalComplex.chainUniversalCoefficientToTor`. -/
lemma chainUniversalCoefficientToTor_def (m : ℕ) :
    chainUniversalCoefficientToTor K M m =
      homologyMap (singleZeroTensorRightIso K M).inv (m + 1) ≫
        homologyToTor ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K m ≫
        (singleZeroHomologyTorIso K M m).hom :=
  (rfl)

/-- The universal coefficient comparison map followed by the universal coefficient `Tor` map
vanishes. -/
@[reassoc (attr := simp), grind =]
lemma chainUniversalCoefficientMap_comp_toTor (m : ℕ) :
    chainUniversalCoefficientMap K M (m + 1) ≫ chainUniversalCoefficientToTor K M m = 0 := by
  rw [← singleZeroHomologyTensorIso_inv_comp_homologyKunneth, chainUniversalCoefficientToTor_def]
  simp only [Category.assoc, ← homologyMap_comp_assoc, Iso.hom_inv_id, homologyMap_id,
    Category.id_comp, homologyKunneth_comp_homologyToTor_assoc, zero_comp, comp_zero]

/-- **Naturality of the universal coefficient `Tor` map** in both chain maps `φ : K ⟶ K'` and
`k`-linear maps `ψ : M ⟶ M'`. -/
@[reassoc]
theorem chainUniversalCoefficientToTor_naturality {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} [∀ q, Projective (cokernel (K'.iCycles q))]
    [∀ q, Projective (K'.cycles q)] (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') (m + 1) ≫
      chainUniversalCoefficientToTor K' M' m =
    chainUniversalCoefficientToTor K M m ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (K.homology m) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map (homologyMap φ m) := by
  have hinv : (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') ≫
      (singleZeroTensorRightIso K' M').inv =
    (singleZeroTensorRightIso K M).inv ≫
      tensorHom ((single (ModuleCat.{u} k) (.down ℕ) 0).map ψ) φ := by
    rw [← cancel_epi (singleZeroTensorRightIso K M).hom, Iso.hom_inv_id_assoc,
      Category.assoc, ← singleZeroTensorRightIso_hom_naturality_assoc K M φ ψ,
      Iso.hom_inv_id, Category.comp_id]
  rw [chainUniversalCoefficientToTor_def, chainUniversalCoefficientToTor_def,
    ← homologyMap_comp_assoc, hinv, homologyMap_comp_assoc, homologyToTor_naturality_assoc,
    singleZeroHomologyTorIso_hom_naturality K M φ ψ m]
  simp only [Category.assoc]

/-- The **chain universal coefficient short complex**
`H_{m+1}(K) ⊗_k M ⟶ H_{m+1}(K ⊗_k M) ⟶ Tor_1^k(M, H_m(K))`. -/
abbrev chainUniversalCoefficientShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (chainUniversalCoefficientMap K M (m + 1))
    (chainUniversalCoefficientToTor K M m) (chainUniversalCoefficientMap_comp_toTor K M m)

/-- Isomorphism between the algebraic Künneth short complex of `(M[0], K)` and the chain universal
coefficient short complex of `(K, M)`. -/
def homologyKunnethSingleZeroIsoChainUniversalCoefficient (m : ℕ) :
    homologyKunnethShortComplex ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K m ≅
      chainUniversalCoefficientShortComplex K M m :=
  ShortComplex.isoMk (singleZeroHomologyTensorIso K M (m + 1))
    (homologyMapIso (singleZeroTensorRightIso K M) (m + 1))
    (singleZeroHomologyTorIso K M m)
    (by
      rw [← cancel_epi (singleZeroHomologyTensorIso K M (m + 1)).inv, Iso.inv_hom_id_assoc]
      exact (singleZeroHomologyTensorIso_inv_comp_homologyKunneth K M (m + 1)).symm)
    (by
      dsimp only [chainUniversalCoefficientShortComplex]
      rw [chainUniversalCoefficientToTor_def, homologyMapIso_hom, ← homologyMap_comp_assoc,
        Iso.hom_inv_id, homologyMap_id, Category.id_comp])

/-- **Universal Coefficient Theorem for chain complexes (short exactness)**: when `Z_q(K)` and
`K_q / Z_q(K)` are projective `k`-modules for all `q`, the universal coefficient sequence
`0 ⟶ H_{m+1}(K) ⊗_k M ⟶ H_{m+1}(K ⊗_k M) ⟶ Tor_1^k(M, H_m(K)) ⟶ 0` is short exact for every
`m : ℕ` and every `k`-module `M`. -/
theorem chainUniversalCoefficientShortComplex_shortExact (m : ℕ) :
    (chainUniversalCoefficientShortComplex K M m).ShortExact :=
  ShortComplex.shortExact_of_iso
    (homologyKunnethSingleZeroIsoChainUniversalCoefficient K M m)
    (homologyKunnethShortComplex_shortExact ((single (ModuleCat.{u} k) (.down ℕ) 0).obj M) K m)

/-- Monomorphism of `κ_n(K, M)` in every degree `n : ℕ` when `Z_q(K)` and `K_q / Z_q(K)` are
projective. -/
theorem mono_chainUniversalCoefficientMap (n : ℕ) :
    Mono (chainUniversalCoefficientMap K M n) := by
  rcases n with _ | m
  · infer_instance
  · exact (chainUniversalCoefficientShortComplex_shortExact K M m).mono_f

/-- Epimorphism of `τ_{m+1}(K, M)` for every `m : ℕ` when `Z_q(K)` and `K_q / Z_q(K)` are
projective. -/
theorem epi_chainUniversalCoefficientToTor (m : ℕ) :
    Epi (chainUniversalCoefficientToTor K M m) :=
  (chainUniversalCoefficientShortComplex_shortExact K M m).epi_g

/-- Morphism of chain universal coefficient short complexes induced by a chain map `φ : K ⟶ K'`
and a `k`-linear map `ψ : M ⟶ M'`, expressing joint naturality of the universal coefficient short
exact sequence. -/
def chainUniversalCoefficientShortComplexMap {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} [∀ q, Projective (cokernel (K'.iCycles q))]
    [∀ q, Projective (K'.cycles q)] (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    chainUniversalCoefficientShortComplex K M m ⟶
      chainUniversalCoefficientShortComplex K' M' m where
  τ₁ := homologyMap φ (m + 1) ⊗ₘ ψ
  τ₂ := homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
    (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') (m + 1)
  τ₃ := ((Tor (ModuleCat.{u} k) 1).map ψ).app (K.homology m) ≫
    ((Tor (ModuleCat.{u} k) 1).obj M').map (homologyMap φ m)
  comm₁₂ := chainUniversalCoefficientMap_naturality φ ψ (m + 1)
  comm₂₃ := chainUniversalCoefficientToTor_naturality K M φ ψ m

/-- First component `τ₁` of `chainUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma chainUniversalCoefficientShortComplexMap_τ₁ {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} [∀ q, Projective (cokernel (K'.iCycles q))]
    [∀ q, Projective (K'.cycles q)] (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    (chainUniversalCoefficientShortComplexMap K M φ ψ m).τ₁ = homologyMap φ (m + 1) ⊗ₘ ψ :=
  (rfl)

/-- Second component `τ₂` of `chainUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma chainUniversalCoefficientShortComplexMap_τ₂ {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} [∀ q, Projective (cokernel (K'.iCycles q))]
    [∀ q, Projective (K'.cycles q)] (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    (chainUniversalCoefficientShortComplexMap K M φ ψ m).τ₂ =
      homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map φ ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app K') (m + 1) :=
  (rfl)

/-- Third component `τ₃` of `chainUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma chainUniversalCoefficientShortComplexMap_τ₃ {K' : ChainComplex (ModuleCat.{u} k) ℕ}
    {M' : ModuleCat.{u} k} [∀ q, Projective (cokernel (K'.iCycles q))]
    [∀ q, Projective (K'.cycles q)] (φ : K ⟶ K') (ψ : M ⟶ M') (m : ℕ) :
    (chainUniversalCoefficientShortComplexMap K M φ ψ m).τ₃ =
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (K.homology m) ≫
        ((Tor (ModuleCat.{u} k) 1).obj M').map (homologyMap φ m) :=
  (rfl)

/-- **Universal Coefficient Theorem for chain complexes (splitting)**: when `Z_q(K)` and
`K_q / Z_q(K)` are projective `k`-modules for all `q`, the universal coefficient short exact
sequence splits unconditionally for every `k`-module `M`. -/
def chainUniversalCoefficientSplitting (m : ℕ) :
    (chainUniversalCoefficientShortComplex K M m).Splitting :=
  have := isSplitMono_chainUniversalCoefficientMap K M (m + 1)
  .ofExactOfRetraction _ (chainUniversalCoefficientShortComplex_shortExact K M m).exact
    (retraction (chainUniversalCoefficientMap K M (m + 1))) (IsSplitMono.id _)
    (chainUniversalCoefficientShortComplex_shortExact K M m).epi_g

/-- The retraction component `r` of `chainUniversalCoefficientSplitting K M m` is the chosen
retraction of `chainUniversalCoefficientMap K M (m + 1)`. -/
@[simp, grind =]
lemma chainUniversalCoefficientSplitting_r (m : ℕ) :
    (chainUniversalCoefficientSplitting K M m).r =
      retraction (chainUniversalCoefficientMap K M (m + 1))
        (hf := isSplitMono_chainUniversalCoefficientMap K M (m + 1)) :=
  (rfl)

/-- **Direct-sum decomposition of tensored chain homology**: under the hypotheses of the chain
Universal Coefficient Theorem, `H_{m+1}(K ⊗_k M)` decomposes as
`(H_{m+1}(K) ⊗_k M) ⊞ Tor_1^k(M, H_m(K))`. -/
def chainUniversalCoefficientBiprodIso (m : ℕ) :
    (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K).homology (m + 1) ≅
      (K.homology (m + 1) ⊗ M) ⊞ ((Tor (ModuleCat.{u} k) 1).obj M).obj (K.homology m) :=
  (chainUniversalCoefficientSplitting K M m).isoBinaryBiproduct

/-- Under `chainUniversalCoefficientBiprodIso K M m`, the universal coefficient comparison map
`κ_{m+1}(K, M)` corresponds to the first biproduct inclusion `biprod.inl`. -/
@[reassoc (attr := simp), grind =]
lemma chainUniversalCoefficientMap_comp_biprodIso_hom (m : ℕ) :
    chainUniversalCoefficientMap K M (m + 1) ≫
        (chainUniversalCoefficientBiprodIso K M m).hom =
      biprod.inl :=
  (chainUniversalCoefficientSplitting K M m).f_isoBinaryBiproduct_hom

/-- Under `chainUniversalCoefficientBiprodIso K M m`, projection onto the second biproduct summand
recovers `chainUniversalCoefficientToTor K M m`. -/
@[reassoc (attr := simp), grind =]
lemma chainUniversalCoefficientBiprodIso_hom_comp_snd (m : ℕ) :
    (chainUniversalCoefficientBiprodIso K M m).hom ≫ biprod.snd =
      chainUniversalCoefficientToTor K M m :=
  (chainUniversalCoefficientSplitting K M m).isoBinaryBiproduct_hom_snd

end PositiveDegrees

section Hereditary

/-- Over a commutative ring whose modules have projective dimension at most `1`, every degreewise
projective chain complex `K` satisfies the universal coefficient short exact sequence automatically
via instance synthesis of `Projective (K.cycles q)` and `Projective (cokernel (K.iCycles q))`. -/
theorem chainUniversalCoefficientShortComplex_shortExact_of_hereditary
    [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) [∀ q, Projective (K.X q)] (M : ModuleCat.{u} k)
    (m : ℕ) :
    (chainUniversalCoefficientShortComplex K M m).ShortExact :=
  chainUniversalCoefficientShortComplex_shortExact K M m

/-- Over a commutative ring whose modules have projective dimension at most `1`, the universal
coefficient short exact sequence of any degreewise projective chain complex `K` splits. -/
def chainUniversalCoefficientSplittingOfHereditary
    [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) [∀ q, Projective (K.X q)] (M : ModuleCat.{u} k)
    (m : ℕ) :
    (chainUniversalCoefficientShortComplex K M m).Splitting :=
  chainUniversalCoefficientSplitting K M m

end Hereditary

end HomologicalComplex

namespace ModuleCat

section AlgebraStructures

variable {k : Type u} [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- Right `S`-module structure on `A ⊗_k S` induced by multiplication on the right factor `S`,
bundled as an object of `ModuleCat.{u} S`. -/
def algebraTensorRightObj (A : ModuleCat.{u} k) : ModuleCat.{u} S :=
  let T : ModuleCat.{u} k := A ⊗ ModuleCat.of k S
  let φ : S →+* Module.End k T :=
    { toFun s := (A ◁ ModuleCat.ofHom (Algebra.lsmul k k S s)).hom
      map_one' := by
        have h1 : ModuleCat.ofHom (Algebra.lsmul k k S (1 : S)) = 𝟙 (ModuleCat.of k S) := by
          ext a; simp
        rw [h1, whiskerLeft_id]; rfl
      map_mul' s t := by
        have hst : ModuleCat.ofHom (Algebra.lsmul k k S (s * t)) =
            ModuleCat.ofHom (Algebra.lsmul k k S t) ≫ ModuleCat.ofHom (Algebra.lsmul k k S s) := by
          ext a; simp
        rw [hst, whiskerLeft_comp]; rfl
      map_zero' := by
        have h0 : ModuleCat.ofHom (Algebra.lsmul k k S (0 : S)) = 0 := by ext a; simp
        rw [h0, MonoidalPreadditive.whiskerLeft_zero]; rfl
      map_add' s t := by
        have hadd : ModuleCat.ofHom (Algebra.lsmul k k S (s + t)) =
            ModuleCat.ofHom (Algebra.lsmul k k S s) + ModuleCat.ofHom (Algebra.lsmul k k S t) := by
          ext a; simp
        rw [hadd, MonoidalPreadditive.whiskerLeft_add]; rfl }
  @ModuleCat.of S _ T T.isAddCommGroup (Module.compHom T φ)

/-- Left `S`-module structure on `Tor_n^k(S, A)` induced by functoriality of `Tor_n^k(-, A)` along
left multiplication on the `k`-algebra `S`, bundled as an object of `ModuleCat.{u} S`. -/
def algebraTorObj (A : ModuleCat.{u} k) (n : ℕ) : ModuleCat.{u} S :=
  let T : ModuleCat.{u} k := ((Tor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj A
  let φ : S →+* Module.End k T :=
    { toFun s := (((Tor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app A).hom
      map_one' := by
        ext x
        have h1 : ModuleCat.ofHom (Algebra.lsmul k k S (1 : S)) = 𝟙 (ModuleCat.of k S) := by
          ext a; simp
        rw [h1, CategoryTheory.Functor.map_id, NatTrans.id_app]; rfl
      map_mul' s t := by
        ext x
        have hst : ModuleCat.ofHom (Algebra.lsmul k k S (s * t)) =
            ModuleCat.ofHom (Algebra.lsmul k k S t) ≫ ModuleCat.ofHom (Algebra.lsmul k k S s) := by
          ext a; simp
        rw [hst, CategoryTheory.Functor.map_comp, NatTrans.comp_app]; rfl
      map_zero' := by
        ext x
        have h0 : ModuleCat.ofHom (Algebra.lsmul k k S (0 : S)) = 0 := by ext a; simp
        rw [h0, Functor.map_zero, NatTrans.app_zero]; rfl
      map_add' s t := by
        ext x
        have hadd : ModuleCat.ofHom (Algebra.lsmul k k S (s + t)) =
            ModuleCat.ofHom (Algebra.lsmul k k S s) + ModuleCat.ofHom (Algebra.lsmul k k S t) := by
          ext a; simp
        rw [hadd, Functor.map_add, NatTrans.app_add]; rfl }
  @ModuleCat.of S _ T T.isAddCommGroup (Module.compHom T φ)

/-- Canonical additive equivalence `algebraTensorRightObj S A ≃+ ↑(A ⊗ ModuleCat.of k S)` (identity
on underlying elements). -/
def algebraTensorRightObjAddEquiv (A : ModuleCat.{u} k) :
    algebraTensorRightObj S A ≃+ ↑(A ⊗ ModuleCat.of k S) :=
  AddEquiv.refl _

/-- Under `algebraTensorRightObjAddEquiv S A`, scalar multiplication by `s : S` corresponds to
right-whiskered left multiplication `A ◁ lsmul s`. -/
@[simp, grind =]
lemma algebraTensorRightObjAddEquiv_smul (A : ModuleCat.{u} k) (s : S)
    (x : algebraTensorRightObj S A) :
    algebraTensorRightObjAddEquiv S A (s • x) =
      (A ◁ ModuleCat.ofHom (Algebra.lsmul k k S s)) (algebraTensorRightObjAddEquiv S A x) :=
  (rfl)

/-- Canonical additive equivalence
`↑(((Tor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj A) ≃+ algebraTorObj S A n` (identity on
underlying elements). -/
def algebraTorObjAddEquiv (A : ModuleCat.{u} k) (n : ℕ) :
    ↑(((Tor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj A) ≃+ algebraTorObj S A n :=
  AddEquiv.refl _

/-- Under `algebraTorObjAddEquiv S A n`, scalar multiplication by `s : S` corresponds to the
induced map `Tor_n(lsmul s, A)`. -/
@[simp, grind =]
lemma algebraTorObjAddEquiv_smul (A : ModuleCat.{u} k) (n : ℕ) (s : S)
    (x : ((Tor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj A) :
    s • algebraTorObjAddEquiv S A n x =
      algebraTorObjAddEquiv S A n
        ((((Tor (ModuleCat.{u} k) n).map (ModuleCat.ofHom (Algebra.lsmul k k S s))).app A) x) :=
  (rfl)

end AlgebraStructures

end ModuleCat
