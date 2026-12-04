module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Perfect

import Mathlib.CategoryTheory.Abelian.Projective.Extend
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Homology.CochainComplex.ProjectiveResolution
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.RingTheory.Flat.Pi

/-!
# Tor-Amplitude, Derived Base Change, and Characterization of Perfect Complexes

This module develops Tor-amplitude of bounded-above flat cochain complexes and objects of
`DerivedCategory (ModuleCat.{u} R)` over a commutative ring `R`, proves permanence under interval
enlargement, shifts, binary biproducts, distinguished triangles, and ring base change, and proves
flatness in degree zero, strict flat truncation, and strict perfect amplitude `[a, b]`.

## Main declarations

- `CochainComplex.HasFlatTorAmplitude`, `DerivedCategory.HasTorAmplitude`,
  `DerivedCategory.HasFiniteTorAmplitude`: flat and derived Tor-amplitude in `[a, b]`.
- `DerivedCategory.hasTorAmplitude_iff_isZero_of_lt`, `DerivedCategory.hasTorAmplitude_shift_iff`,
  `DerivedCategory.HasTorAmplitude.biprod`: empty-interval collapse, shift law, and biproducts.
- `DerivedCategory.HasTorAmplitude.obj₃_of_distTriang`,
  `DerivedCategory.HasTorAmplitude.obj₂_of_distTriang`,
  `CochainComplex.HasFlatTorAmplitude.map_extendScalars`: triangle bounds and ring base change.
- `DerivedCategory.hasTorAmplitude_singleFunctor_zero_iff_flat`,
  `CochainComplex.hasFlatTorAmplitude_iff_exists_zigzag_strict`,
  `CochainComplex.hasFlatTorAmplitude_iff_exists_strict_iso_Q`: degree-zero flatness and strict
  flat truncation into `[a, b]`.
- `CochainComplex.isPerfect_and_hasTorAmplitude_of_strict_projective`,
  `DerivedDeRham.IsPerfect.hasFiniteTorAmplitude`,
  `DerivedCategory.exists_strict_finite_projective_of_hasTorAmplitude`,
  `DerivedCategory.zmodFourQuotientTwo_not_hasFiniteTorAmplitude`: perfect amplitude `[a, b]` and
  the `ZMod 4` separation witness.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex DerivedCategory Pretriangulated
  ZeroObject
open scoped TensorProduct

universe w u

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- A cochain complex `K` of `R`-modules has flat Tor-amplitude in `[a, b]` if `K` is bounded above,
has flat `R`-module terms in every degree, and has vanishing tensored cohomology `H^i(K ⊗_R M)` for
every `R`-module `M` and every integer `i ∉ [a, b]` (`i < a` or `b < i`). -/
@[expose]
def HasFlatTorAmplitude (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) : Prop :=
  (∃ N : ℤ, K.IsStrictlyLE N) ∧ (∀ n : ℤ, Module.Flat R (K.X n)) ∧
    ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
      IsZero ((((tensorRight M).mapHomologicalComplex (.up ℤ)).obj K).homology i)

/-- Definitional equality unfolding `CochainComplex.HasFlatTorAmplitude`. -/
lemma hasFlatTorAmplitude_def (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    K.HasFlatTorAmplitude a b =
      ((∃ N : ℤ, K.IsStrictlyLE N) ∧ (∀ n : ℤ, Module.Flat R (K.X n)) ∧
        ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
          IsZero ((((tensorRight M).mapHomologicalComplex (.up ℤ)).obj K).homology i)) := rfl

/-- Equivalence unfolding `CochainComplex.HasFlatTorAmplitude` into boundedness above, termwise
flatness, and vanishing tensored cohomology outside `[a, b]`. -/
@[grind =]
lemma hasFlatTorAmplitude_iff (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    K.HasFlatTorAmplitude a b ↔
      (∃ N : ℤ, K.IsStrictlyLE N) ∧ (∀ n : ℤ, Module.Flat R (K.X n)) ∧
        ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
          IsZero ((((tensorRight M).mapHomologicalComplex (.up ℤ)).obj K).homology i) := Iff.rfl

/-- Characterization of `CochainComplex.HasFlatTorAmplitude` via exactness of `K ⊗_R M` outside
`[a, b]`. -/
lemma hasFlatTorAmplitude_iff_exactAt (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    K.HasFlatTorAmplitude a b ↔
      (∃ N : ℤ, K.IsStrictlyLE N) ∧ (∀ n : ℤ, Module.Flat R (K.X n)) ∧
        ∀ (M : ModuleCat.{u} R) (i : ℤ), i < a ∨ b < i →
          (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj K).ExactAt i := by
  simp only [hasFlatTorAmplitude_iff, HomologicalComplex.exactAt_iff_isZero_homology]

end CochainComplex

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- An object `X` of `DerivedCategory (ModuleCat.{u} R)` has Tor-amplitude in `[a, b]` if it is
isomorphic in the derived category to `Q.obj K` for a bounded-above cochain complex `K` of flat
`R`-modules with flat Tor-amplitude in `[a, b]`. -/
@[expose]
def HasTorAmplitude (X : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) : Prop :=
  ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
    K.HasFlatTorAmplitude a b ∧ Nonempty (DerivedCategory.Q.obj K ≅ X)

/-- Definitional equality unfolding `DerivedCategory.HasTorAmplitude`. -/
lemma hasTorAmplitude_def (X : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    HasTorAmplitude X a b = ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
      K.HasFlatTorAmplitude a b ∧ Nonempty (DerivedCategory.Q.obj K ≅ X) := rfl

/-- Equivalence unfolding `DerivedCategory.HasTorAmplitude` into existence of an isomorphic flat
model with flat Tor-amplitude in `[a, b]`. -/
@[grind =]
lemma hasTorAmplitude_iff (X : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    HasTorAmplitude X a b ↔ ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
      K.HasFlatTorAmplitude a b ∧ Nonempty (DerivedCategory.Q.obj K ≅ X) := Iff.rfl

/-- An object `X` of `DerivedCategory (ModuleCat.{u} R)` has finite Tor-amplitude if there exist
integers `a` and `b` such that `X` has Tor-amplitude in `[a, b]`. -/
@[expose]
def HasFiniteTorAmplitude (X : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude X a b

/-- Definitional equality unfolding `DerivedCategory.HasFiniteTorAmplitude`. -/
lemma hasFiniteTorAmplitude_def (X : DerivedCategory (ModuleCat.{u} R)) :
    HasFiniteTorAmplitude X = ∃ a b : ℤ, HasTorAmplitude X a b := rfl

/-- Equivalence unfolding `DerivedCategory.HasFiniteTorAmplitude` into existence of an amplitude
interval `[a, b]`. -/
@[grind =]
lemma hasFiniteTorAmplitude_iff (X : DerivedCategory (ModuleCat.{u} R)) :
    HasFiniteTorAmplitude X ↔ ∃ a b : ℤ, HasTorAmplitude X a b := Iff.rfl

/-- Tor-amplitude in `[a, b]` is invariant under isomorphism in the derived category. -/
theorem HasTorAmplitude.of_iso {X Y : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}
    (hX : HasTorAmplitude X a b) (e : X ≅ Y) : HasTorAmplitude Y a b :=
  let ⟨K, hK, ⟨eK⟩⟩ := hX; ⟨K, hK, ⟨eK ≪≫ e⟩⟩

/-- Tor-amplitude in `[a, b]` is invariant across derived isomorphisms. -/
theorem hasTorAmplitude_congr {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y) (a b : ℤ) :
    HasTorAmplitude X a b ↔ HasTorAmplitude Y a b := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- For fixed `a, b : ℤ`, `HasTorAmplitude · a b` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHasTorAmplitude (a b : ℤ) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : DerivedCategory (ModuleCat.{u} R) ↦ HasTorAmplitude X a b) := ⟨fun e h ↦ h.of_iso e⟩

/-- Any object with Tor-amplitude in `[a, b]` has finite Tor-amplitude. -/
theorem HasTorAmplitude.hasFiniteTorAmplitude {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}
    (hX : HasTorAmplitude X a b) : HasFiniteTorAmplitude X := ⟨a, b, hX⟩

/-- Finite Tor-amplitude is invariant under isomorphism in the derived category. -/
theorem HasFiniteTorAmplitude.of_iso {X Y : DerivedCategory (ModuleCat.{u} R)}
    (hX : HasFiniteTorAmplitude X) (e : X ≅ Y) : HasFiniteTorAmplitude Y :=
  let ⟨a, b, h⟩ := hX; ⟨a, b, h.of_iso e⟩

/-- Finite Tor-amplitude is invariant across derived isomorphisms. -/
theorem hasFiniteTorAmplitude_congr {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y) :
    HasFiniteTorAmplitude X ↔ HasFiniteTorAmplitude Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Finite Tor-amplitude is closed under isomorphisms in the derived category. -/
instance instIsClosedUnderIsomorphismsHasFiniteTorAmplitude :
    ObjectProperty.IsClosedUnderIsomorphisms (HasFiniteTorAmplitude (R := R)) :=
  ⟨fun e h ↦ h.of_iso e⟩

end DerivedCategory

namespace CochainComplex

/-- The localization of a complex with flat Tor-amplitude in `[a, b]` has Tor-amplitude in
`[a, b]`. -/
theorem HasFlatTorAmplitude.hasTorAmplitude {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ} (hK : K.HasFlatTorAmplitude a b) :
    DerivedCategory.HasTorAmplitude (DerivedCategory.Q.obj K) a b :=
  ⟨K, hK, ⟨Iso.refl _⟩⟩

variable {R : Type u} [CommRing R]

private lemma flat_of_isZero {X : ModuleCat.{u} R} (hX : IsZero X) : Module.Flat R X := by
  have : Subsingleton X := ModuleCat.subsingleton_of_isZero hX
  exact ⟨fun P _ _ _ N _ _ _ _ ↦ Subsingleton.elim _ _⟩

private lemma shortExact_map_tensorRight {X : ShortComplex (ModuleCat.{u} R)}
    (hX : X.ShortExact) [Module.Flat R X.X₃] (M : ModuleCat.{u} R) :
    (X.map (tensorRight M)).ShortExact :=
  let hg := (ModuleCat.epi_iff_surjective _).1 hX.epi_g
  let hfg := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hX.exact
  ShortComplex.shortExact_of_iso (X.mapNatIso (BraidedCategory.tensorLeftIsoTensorRight M))
    (.mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (lTensor_exact M hfg hg))
      ((ModuleCat.mono_iff_injective _).2
        (LinearMap.lTensor_injective_of_exact_of_flat X.g.hom hg X.f.hom
          hX.moduleCat_injective_f hfg M))
      ((ModuleCat.epi_iff_surjective _).2 (LinearMap.lTensor_surjective M hg)))

private lemma acyclic_mapHomologicalComplex_tensorRight
    (E : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) [E.IsStrictlyLE n]
    (hflat : ∀ i, Module.Flat R (E.X i)) (hE : E.Acyclic) (M : ModuleCat.{u} R) :
    (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj E).Acyclic := by
  let F := tensorRight M
  have hS (j : ℤ) : ((ShortComplex.mk (E.iCycles j) (E.toCycles j (j + 1))
      (E.iCycles_toCycles j (j + 1))).map F).ShortExact := by
    have : Module.Flat R (E.cycles (j + 1)) := E.flat_cycles_of_exactAt_of_isStrictlyLE n (j + 1)
      (fun k _ ↦ hflat k) (fun k _ ↦ hE k)
    have h := E.cyclesShortComplex_shortExact j (j + 1) (by simp) (hE _)
    rw [cyclesShortComplex_def] at h
    exact shortExact_map_tensorRight h M
  intro i
  rw [exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  have := epi_toCycles_of_exactAt (hE i) (i := i - 1) (by simp)
  let T := ShortComplex.mk (F.map (E.d (i - 1) i)) (F.map (E.toCycles i (i + 1)))
    (by rw [← F.map_comp, ← E.toCycles_i (i - 1) i, Category.assoc, iCycles_toCycles,
      comp_zero, F.map_zero])
  let φ : T ⟶ (ShortComplex.mk (E.iCycles i) (E.toCycles i (i + 1))
      (E.iCycles_toCycles i (i + 1))).map F :=
    { τ₁ := F.map (E.toCycles (i - 1) i), τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by simp [T, ← F.map_comp] }
  let ψ : T ⟶ ((F.mapHomologicalComplex (.up ℤ)).obj E).sc' (i - 1) i (i + 1) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map (E.iCycles (i + 1))
      comm₂₃ := by simp [T, ← F.map_comp] }
  have : Epi φ.τ₁ := (ModuleCat.epi_iff_surjective _).2
    (LinearMap.rTensor_surjective M ((ModuleCat.epi_iff_surjective _).1 inferInstance))
  have : Mono ψ.τ₃ := (hS (i + 1)).mono_f
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (hS i).exact)

/-- Tensoring on the right with any `R`-module `M` preserves quasi-isomorphisms between
bounded-above complexes of flat `R`-modules. -/
theorem quasiIso_mapHomologicalComplex_tensorRight_map
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (nK nL : ℤ) [K.IsStrictlyLE nK] [L.IsStrictlyLE nL]
    (hK : ∀ i, Module.Flat R (K.X i)) (hL : ∀ i, Module.Flat R (L.X i)) (M : ModuleCat.{u} R) :
    QuasiIso (((tensorRight M).mapHomologicalComplex (.up ℤ)).map φ) := by
  let n := max nK nL
  have : K.IsStrictlyLE n := K.isStrictlyLE_of_le nK n (le_max_left _ _)
  have : L.IsStrictlyLE n := L.isStrictlyLE_of_le nL n (le_max_right _ _)
  have := isStrictlyLE_mappingCone φ n n n
  have hFD := acyclic_mapHomologicalComplex_tensorRight (mappingCone φ) n
    (fun i ↦ have := hK (i + 1); have := hL i; flat_mappingCone_X φ i)
    ((quasiIso_iff_acyclic_mappingCone φ).1 inferInstance) M
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun i ↦ (hFD i).of_iso (mappingCone.mapHomologicalComplexIso φ _)

/-- Across a quasi-isomorphism between bounded-above complexes of flat `R`-modules, flat
Tor-amplitude in `[a, b]` is preserved in both directions. -/
theorem hasFlatTorAmplitude_iff_of_quasiIso
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (nK nL : ℤ) [K.IsStrictlyLE nK] [L.IsStrictlyLE nL]
    (hK : ∀ i, Module.Flat R (K.X i)) (hL : ∀ i, Module.Flat R (L.X i)) (a b : ℤ) :
    K.HasFlatTorAmplitude a b ↔ L.HasFlatTorAmplitude a b := by
  have hq (M : ModuleCat.{u} R) :
      QuasiIso (((tensorRight M).mapHomologicalComplex (.up ℤ)).map φ) :=
    quasiIso_mapHomologicalComplex_tensorRight_map φ nK nL hK hL M
  refine ⟨fun ⟨_, _, hvan⟩ ↦ ⟨⟨nL, inferInstance⟩, hL, fun M i hi ↦ ?_⟩,
    fun ⟨_, _, hvan⟩ ↦ ⟨⟨nK, inferInstance⟩, hK, fun M i hi ↦ ?_⟩⟩
  · have := hq M; exact (hvan M i hi).of_iso
      (asIso (HomologicalComplex.homologyMap
        (((tensorRight M).mapHomologicalComplex (.up ℤ)).map φ) i)).symm
  · have := hq M; exact (hvan M i hi).of_iso
      (asIso (HomologicalComplex.homologyMap
        (((tensorRight M).mapHomologicalComplex (.up ℤ)).map φ) i))

/-- Interval monotonicity for `CochainComplex.HasFlatTorAmplitude`: if `a' ≤ a` and `b ≤ b'`,
any complex with flat Tor-amplitude in `[a, b]` has flat Tor-amplitude in `[a', b']`. -/
theorem HasFlatTorAmplitude.mono {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b a' b' : ℤ}
    (hK : K.HasFlatTorAmplitude a b) (ha : a' ≤ a) (hb : b ≤ b') :
    K.HasFlatTorAmplitude a' b' :=
  ⟨hK.1, hK.2.1, fun M i hi ↦ hK.2.2 M i
    (hi.elim (fun h ↦ Or.inl (lt_of_lt_of_le h ha)) (fun h ↦ Or.inr (lt_of_le_of_lt hb h)))⟩

private def tensorRightUnitComplexIso (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((tensorRight (𝟙_ (ModuleCat.{u} R))).mapHomologicalComplex (.up ℤ)).obj K ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ ρ_ (K.X i))
    fun i j _ ↦ (MonoidalCategory.rightUnitor_naturality (K.d i j)).symm

/-- If `K` has flat Tor-amplitude in `[a, b]`, then `H^i(K)` vanishes for `i < a` and `b < i`. -/
theorem HasFlatTorAmplitude.exactAt_of_not_mem {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b i : ℤ}
    (hK : K.HasFlatTorAmplitude a b) (hi : i < a ∨ b < i) : K.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hK.2.2 (𝟙_ (ModuleCat.{u} R)) i hi).of_iso
    (HomologicalComplex.homologyMapIso (tensorRightUnitComplexIso K).symm i)

/-- If `K` has flat Tor-amplitude in `[a, b]`, then `K.IsGE a`. -/
theorem HasFlatTorAmplitude.isGE {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (hK : K.HasFlatTorAmplitude a b) : K.IsGE a :=
  (K.isGE_iff a).2 fun _ hi ↦ hK.exactAt_of_not_mem (Or.inl hi)

/-- If `K` has flat Tor-amplitude in `[a, b]`, then `K.IsLE b`. -/
theorem HasFlatTorAmplitude.isLE {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (hK : K.HasFlatTorAmplitude a b) : K.IsLE b :=
  (K.isLE_iff b).2 fun _ hi ↦ hK.exactAt_of_not_mem (Or.inr hi)

/-- The zero cochain complex has flat Tor-amplitude in every interval `[a, b]`. -/
@[simp]
theorem hasFlatTorAmplitude_zero (a b : ℤ) :
    HasFlatTorAmplitude (0 : CochainComplex (ModuleCat.{u} R) ℤ) a b := by
  let Z : CochainComplex (ModuleCat.{u} R) ℤ := 0
  have hZ : IsZero Z := Limits.isZero_zero _
  exact ⟨⟨0, (Z.isStrictlyLE_iff 0).2 fun i _ ↦ (eval (ModuleCat.{u} R) (.up ℤ) i).map_isZero hZ⟩,
    fun n ↦ flat_of_isZero ((eval (ModuleCat.{u} R) (.up ℤ) n).map_isZero hZ),
    fun M i _ ↦ (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) i).map_isZero
      (((tensorRight M).mapHomologicalComplex (.up ℤ)).map_isZero hZ)⟩

/-- Shifting a complex by `n` shifts its flat Tor-amplitude from `[a, b]` to `[a - n, b - n]`. -/
theorem HasFlatTorAmplitude.shift {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (hK : K.HasFlatTorAmplitude a b) (n : ℤ) : (K⟦n⟧).HasFlatTorAmplitude (a - n) (b - n) := by
  obtain ⟨⟨N, hN⟩, hflat, hvan⟩ := hK
  refine ⟨⟨N - n, K.isStrictlyLE_shift N n (N - n) (by omega)⟩, fun i ↦ ?_, fun M i hi ↦ ?_⟩
  · have := hflat (i + n)
    exact Module.Flat.of_linearEquiv (K.shiftFunctorObjXIso n i (i + n) rfl).toLinearEquiv
  · let F := (tensorRight M).mapHomologicalComplex (.up ℤ)
    let e : (F.obj (K⟦n⟧)).homology i ≅ (F.obj K).homology (i + n) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) i).mapIso
          ((F.commShiftIso n).app K) ≪≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).shiftIso n i (i + n)
          (by omega)).app (F.obj K)
    have hi' : i + n < a ∨ b < i + n :=
      hi.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr (by omega))
    exact (hvan M (i + n) hi').of_iso e

/-- Binary biproduct closure for `CochainComplex.HasFlatTorAmplitude`. -/
theorem HasFlatTorAmplitude.biprod {K₁ K₂ : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (h₁ : K₁.HasFlatTorAmplitude a b) (h₂ : K₂.HasFlatTorAmplitude a b) :
    (K₁ ⊞ K₂).HasFlatTorAmplitude a b := by
  rw [hasFlatTorAmplitude_iff_exactAt] at h₁ h₂ ⊢
  obtain ⟨⟨N₁, hN₁⟩, hflat₁, hex₁⟩ := h₁
  obtain ⟨⟨N₂, hN₂⟩, hflat₂, hex₂⟩ := h₂
  refine ⟨⟨max N₁ N₂, ((K₁ ⊞ K₂).isStrictlyLE_iff _).2 fun i hi ↦ ?_⟩,
    fun i ↦ ?_, fun M i hi ↦ ?_⟩
  · exact ((biprod_isZero_iff _ _).2 ⟨K₁.isZero_of_isStrictlyLE N₁ i (by omega),
      K₂.isZero_of_isStrictlyLE N₂ i (by omega)⟩).of_iso (biprodXIso K₁ K₂ i)
  · have := hflat₁ i; have := hflat₂ i
    have hprod : Module.Flat R (K₁.X i × K₂.X i) := Module.Flat.prod
    let e : ((K₁ ⊞ K₂).X i) ≃ₗ[R] (K₁.X i × K₂.X i) :=
      (biprodXIso K₁ K₂ i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
    exact @Module.Flat.of_linearEquiv R _ _ _ _ _ _ _ hprod e
  · let F := (tensorRight M).mapHomologicalComplex (.up ℤ)
    let _ : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    exact ((HomologicalComplex.exactAt_biprod_iff (F.obj K₁) (F.obj K₂) i).2
      ⟨hex₁ M i hi, hex₂ M i hi⟩).of_iso (F.mapBiprod K₁ K₂).symm

/-- Mapping cone amplitude bound for a chain map `φ : K₁ ⟶ K₂` between complexes with flat
Tor-amplitude in `[a₁, b₁]` and `[a₂, b₂]`. -/
theorem HasFlatTorAmplitude.mappingCone {K₁ K₂ : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : K₁ ⟶ K₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : K₁.HasFlatTorAmplitude a₁ b₁) (h₂ : K₂.HasFlatTorAmplitude a₂ b₂) :
    (CochainComplex.mappingCone φ).HasFlatTorAmplitude (min (a₁ - 1) a₂) (max (b₁ - 1) b₂) := by
  have h₁' := h₁.shift 1
  obtain ⟨⟨N₁, _⟩, hflat₁, _⟩ := h₁
  obtain ⟨⟨N₂, _⟩, hflat₂, hvan₂⟩ := h₂
  refine ⟨⟨max (N₁ - 1) N₂, isStrictlyLE_mappingCone φ N₁ N₂ _⟩,
    fun i ↦ have := hflat₁ (i + 1); have := hflat₂ i; flat_mappingCone_X φ i, fun M i hi ↦ ?_⟩
  let F := (tensorRight M).mapHomologicalComplex (.up ℤ)
  have hSES : ((CochainComplex.mappingCone.triangleRotateShortComplex φ).map F).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      ((CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ n).map
        (tensorRight M)).shortExact
  have hz₁ : IsZero ((F.obj K₂).homology i) := hvan₂ M i
    (hi.elim (fun h ↦ Or.inl (lt_of_lt_of_le h (min_le_right _ _)))
      (fun h ↦ Or.inr (lt_of_le_of_lt (le_max_right _ _) h)))
  have hz₃ : IsZero ((F.obj (K₁⟦(1 : ℤ)⟧)).homology i) := h₁'.2.2 M i
    (hi.elim (fun h ↦ Or.inl (lt_of_lt_of_le h (min_le_left _ _)))
      (fun h ↦ Or.inr (lt_of_le_of_lt (le_max_left _ _) h)))
  exact (hSES.homology_exact₂ i).isZero_X₂ (hz₁.eq_of_src _ _) (hz₃.eq_of_tgt _ _)

/-- **Scalar extension stability of flat Tor-amplitude.** Let `f : R →+* S` be a homomorphism of
commutative rings. If `K` has flat Tor-amplitude in `[a, b]` over `R`, then `S ⊗_R K` has flat
Tor-amplitude in `[a, b]` over `S`. -/
theorem HasFlatTorAmplitude.map_extendScalars {S : Type u} [CommRing S] (f : R →+* S)
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ} (hK : K.HasFlatTorAmplitude a b) :
    HasFlatTorAmplitude
      (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj K) a b := by
  rw [hasFlatTorAmplitude_iff_exactAt] at hK ⊢
  obtain ⟨⟨N, hN⟩, hflat, hex⟩ := hK
  let KS : CochainComplex (ModuleCat.{u} S) ℤ :=
    ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj K
  refine ⟨⟨N, (KS.isStrictlyLE_iff N).2 fun i hi ↦
    (ModuleCat.extendScalars.{u, u, u} f).map_isZero (K.isZero_of_isStrictlyLE N i hi)⟩,
    fun i ↦ ?_, fun M i hi ↦ ?_⟩
  · let _ : Algebra R S := f.toAlgebra
    have := hflat i
    have hflatS : Module.Flat S (S ⊗[R] K.X i) := Module.Flat.baseChange R S (K.X i)
    have e : ((ModuleCat.extendScalars.{u, u, u} f).obj (K.X i)) ≃ₗ[S] (S ⊗[R] K.X i) :=
      (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) (K.X i)).toLinearEquiv
    exact @Module.Flat.of_linearEquiv S _ _ _ _ _ _ _ hflatS e
  · let natIso : ModuleCat.extendScalars.{u, u, u} f ⋙ tensorRight M ⋙
        ModuleCat.restrictScalars.{u} f ≅
        tensorRight ((ModuleCat.restrictScalars.{u} f).obj M) :=
      Functor.isoWhiskerLeft (ModuleCat.extendScalars.{u, u, u} f)
          (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight M).symm
            (ModuleCat.restrictScalars.{u} f)) ≪≫
        (Functor.associator _ _ _).symm ≪≫ ModuleCat.extendScalarsCompTensorLeftIso f M ≪≫
        BraidedCategory.tensorLeftIsoTensorRight ((ModuleCat.restrictScalars.{u} f).obj M)
    let C := ((tensorRight M).mapHomologicalComplex (.up ℤ)).obj KS
    let eC : ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (.up ℤ)).obj C ≅
        ((tensorRight ((ModuleCat.restrictScalars.{u} f).obj M)).mapHomologicalComplex
          (.up ℤ)).obj K :=
      HomologicalComplex.Hom.isoOfComponents (fun k ↦ natIso.app (K.X k))
        fun p q _ ↦ (natIso.hom.naturality (K.d p q)).symm
    exact ((C.sc i).exact_map_iff_of_faithful (ModuleCat.restrictScalars.{u} f)).1
      ((hex ((ModuleCat.restrictScalars.{u} f).obj M) i hi).of_iso eC.symm)

end CochainComplex

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Interval monotonicity for `DerivedCategory.HasTorAmplitude`: if `a' ≤ a` and `b ≤ b'`, every
derived object with Tor-amplitude in `[a, b]` has Tor-amplitude in `[a', b']`. -/
theorem HasTorAmplitude.mono {X : DerivedCategory (ModuleCat.{u} R)} {a b a' b' : ℤ}
    (hX : HasTorAmplitude X a b) (ha : a' ≤ a) (hb : b ≤ b') : HasTorAmplitude X a' b' :=
  let ⟨K, hK, e⟩ := hX; ⟨K, hK.mono ha hb, e⟩

/-- The zero object of `DerivedCategory (ModuleCat.{u} R)` has Tor-amplitude in every interval
`[a, b]`. -/
theorem hasTorAmplitude_of_isZero {X : DerivedCategory (ModuleCat.{u} R)} (hX : IsZero X)
    (a b : ℤ) : HasTorAmplitude X a b :=
  ⟨(0 : CochainComplex (ModuleCat.{u} R) ℤ), CochainComplex.hasFlatTorAmplitude_zero a b,
    ⟨IsZero.iso (DerivedCategory.Q.map_isZero
      (Limits.isZero_zero (CochainComplex (ModuleCat.{u} R) ℤ))) hX⟩⟩

/-- **Empty-interval zero collapse.** When `b < a`, an object `X` of
`DerivedCategory (ModuleCat.{u} R)` has Tor-amplitude in `[a, b]` if and only if `IsZero X`. -/
theorem hasTorAmplitude_iff_isZero_of_lt {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}
    (hba : b < a) : HasTorAmplitude X a b ↔ IsZero X := by
  refine ⟨fun ⟨K, hK, ⟨e⟩⟩ ↦ ?_, fun hX ↦ hasTorAmplitude_of_isZero hX a b⟩
  let Z : CochainComplex (ModuleCat.{u} R) ℤ := 0
  have hZ : IsZero Z := Limits.isZero_zero _
  have hq : QuasiIso (0 : K ⟶ Z) := HomologicalComplex.quasiIso_of_acyclic _
    (fun i ↦ hK.exactAt_of_not_mem (by omega)) (HomologicalComplex.acyclic_of_isZero Z hZ)
  exact ((DerivedCategory.Q.map_isZero hZ).of_iso
    (asIso (DerivedCategory.Q.map (0 : K ⟶ Z)))).of_iso e.symm

/-- Shifting a derived object by `n` shifts Tor-amplitude from `[a, b]` to `[a - n, b - n]`. -/
theorem HasTorAmplitude.shift {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}
    (hX : HasTorAmplitude X a b) (n : ℤ) : HasTorAmplitude (X⟦n⟧) (a - n) (b - n) :=
  let ⟨K, hK, ⟨e⟩⟩ := hX
  ⟨K⟦n⟧, hK.shift n, ⟨(DerivedCategory.Q.commShiftIso n).app K ≪≫ (shiftFunctor _ n).mapIso e⟩⟩

/-- **Shift equivalence for Tor-amplitude.** `X⟦n⟧` has Tor-amplitude in `[a - n, b - n]` if and
only if `X` has Tor-amplitude in `[a, b]`. -/
theorem hasTorAmplitude_shift_sub_iff (X : DerivedCategory (ModuleCat.{u} R)) (a b n : ℤ) :
    HasTorAmplitude (X⟦n⟧) (a - n) (b - n) ↔ HasTorAmplitude X a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift n⟩
  have h' := h.shift (-n)
  rw [sub_neg_eq_add, sub_add_cancel, sub_neg_eq_add, sub_add_cancel] at h'
  exact h'.of_iso ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app X)

/-- Shifting `X` by `n` gives Tor-amplitude in `[a, b]` iff `X` has Tor-amplitude in
`[a + n, b + n]`. -/
@[simp, grind =]
theorem hasTorAmplitude_shift_iff (X : DerivedCategory (ModuleCat.{u} R)) (a b n : ℤ) :
    HasTorAmplitude (X⟦n⟧) a b ↔ HasTorAmplitude X (a + n) (b + n) := by
  simpa [add_sub_cancel_right] using hasTorAmplitude_shift_sub_iff X (a + n) (b + n) n

/-- Shifting `X` by `n` preserves finite Tor-amplitude in both directions. -/
@[simp, grind =]
theorem hasFiniteTorAmplitude_shift_iff (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    HasFiniteTorAmplitude (X⟦n⟧) ↔ HasFiniteTorAmplitude X :=
  ⟨fun ⟨a, b, h⟩ ↦ ⟨a + n, b + n, (hasTorAmplitude_shift_iff X a b n).1 h⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a - n, b - n, h.shift n⟩⟩

/-- **Binary biproduct closure for Tor-amplitude.** If `X₁` and `X₂` have Tor-amplitude in
`[a, b]`, then `X₁ ⊞ X₂` has Tor-amplitude in `[a, b]`. -/
theorem HasTorAmplitude.biprod {X₁ X₂ : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}
    (h₁ : HasTorAmplitude X₁ a b) (h₂ : HasTorAmplitude X₂ a b) :
    HasTorAmplitude (X₁ ⊞ X₂) a b := by
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := h₁; obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := h₂
  let Q₀ : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R) :=
    DerivedCategory.Q
  let _ : PreservesBinaryBiproducts Q₀ := preservesBinaryBiproducts_of_preservesBiproducts Q₀
  exact ⟨K₁ ⊞ K₂, hK₁.biprod hK₂, ⟨Q₀.mapBiprod K₁ K₂ ≪≫ Limits.biprod.mapIso e₁ e₂⟩⟩

private lemma HasTorAmplitude.exists_projective_model
    {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ} (hX : HasTorAmplitude X a b) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ),
      P.IsStrictlyLE N ∧ (∀ i, Projective (P.X i)) ∧ P.HasFlatTorAmplitude a b ∧
      Nonempty (DerivedCategory.Q.obj P ≅ X) := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hX; obtain ⟨N, hN⟩ := hK.1
  obtain ⟨P, π, hπ, hproj, hPN⟩ := CochainComplex.exists_quasiIso_projective K N
  have hflatP (i : ℤ) : Module.Flat R (P.X i) := by
    have := hproj i; have : Module.Projective R (P.X i) := inferInstance; exact .of_projective
  exact ⟨P, N, hPN, hproj,
    (CochainComplex.hasFlatTorAmplitude_iff_of_quasiIso π N N hflatP hK.2.1 a b).2 hK,
    ⟨asIso (DerivedCategory.Q.map π) ≪≫ eK⟩⟩

/-- **Cone Tor-amplitude bound in distinguished triangles.** If `T` is a distinguished triangle in
`DerivedCategory (ModuleCat.{u} R)` such that `T.obj₁` has Tor-amplitude in `[a₁, b₁]` and `T.obj₂`
has Tor-amplitude in `[a₂, b₂]`, then `T.obj₃` has Tor-amplitude in
`[min (a₁ - 1) a₂, max (b₁ - 1) b₂]`. -/
theorem HasTorAmplitude.obj₃_of_distTriang
    {T : Triangle (DerivedCategory (ModuleCat.{u} R))}
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : HasTorAmplitude T.obj₁ a₁ b₁) (h₂ : HasTorAmplitude T.obj₂ a₂ b₂) :
    HasTorAmplitude T.obj₃ (min (a₁ - 1) a₂) (max (b₁ - 1) b₂) := by
  obtain ⟨P₁, N₁, _, hproj₁, hP₁, ⟨e₁⟩⟩ := h₁.exists_projective_model
  obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := h₂
  have : P₁.IsKProjective := CochainComplex.isKProjective_of_projective P₁ N₁
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective P₁ K₂ (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  obtain ⟨eT, -, -⟩ := exists_iso_of_arrow_iso _ _ (mappingCone_triangle_distinguished φ) hT
    (Arrow.isoMk e₁ e₂ (by simp [hφ]))
  exact ⟨CochainComplex.mappingCone φ, hP₁.mappingCone φ hK₂, ⟨Triangle.π₃.mapIso eT⟩⟩

/-- **Extension closure of Tor-amplitude in `[a, b]` along distinguished triangles.** If `T` is a
distinguished triangle in `DerivedCategory (ModuleCat.{u} R)` and `T.obj₁` and `T.obj₃` have
Tor-amplitude in `[a, b]`, then `T.obj₂` has Tor-amplitude in `[a, b]`. -/
theorem HasTorAmplitude.obj₂_of_distTriang
    {T : Triangle (DerivedCategory (ModuleCat.{u} R))}
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    {a b : ℤ} (h₁ : HasTorAmplitude T.obj₁ a b) (h₃ : HasTorAmplitude T.obj₃ a b) :
    HasTorAmplitude T.obj₂ a b := by
  have h₃' : HasTorAmplitude T.invRotate.obj₁ (a + 1) (b + 1) := by
    dsimp [Triangle.invRotate]; rw [hasTorAmplitude_shift_iff]; simpa using h₃
  have hbound := HasTorAmplitude.obj₃_of_distTriang (Pretriangulated.inv_rot_of_distTriang T hT)
    h₃' h₁
  dsimp [Triangle.invRotate] at hbound
  simpa [add_sub_cancel_right] using hbound

/-- Finite Tor-amplitude is closed under the third vertex of a distinguished triangle. -/
instance instIsTriangulatedClosed₃HasFiniteTorAmplitude :
    ObjectProperty.IsTriangulatedClosed₃ (HasFiniteTorAmplitude (R := R)) :=
  ObjectProperty.IsTriangulatedClosed₃.mk' fun _ hT h₁ h₂ ↦ by
    obtain ⟨a₁, b₁, h₁⟩ := h₁; obtain ⟨a₂, b₂, h₂⟩ := h₂
    exact ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, HasTorAmplitude.obj₃_of_distTriang hT h₁ h₂⟩

/-- Finite Tor-amplitude contains the zero object. -/
instance instContainsZeroHasFiniteTorAmplitude :
    ObjectProperty.ContainsZero (HasFiniteTorAmplitude (R := R)) :=
  ⟨⟨0, Limits.isZero_zero _, 0, 0, hasTorAmplitude_of_isZero (Limits.isZero_zero _) 0 0⟩⟩

/-- Finite Tor-amplitude is stable under shifts. -/
instance instIsStableUnderShiftHasFiniteTorAmplitude :
    ObjectProperty.IsStableUnderShift (HasFiniteTorAmplitude (R := R)) ℤ :=
  ⟨fun n ↦ ⟨fun X hX ↦ (hasFiniteTorAmplitude_shift_iff X n).2 hX⟩⟩

/-- Finite Tor-amplitude forms a triangulated subcategory of `DerivedCategory (ModuleCat.{u} R)`. -/
instance instIsTriangulatedHasFiniteTorAmplitude :
    ObjectProperty.IsTriangulated (HasFiniteTorAmplitude (R := R)) :=
  { toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃ }

end DerivedCategory

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Every complex `F` of flat `R`-modules strictly supported in `[a, b]` has flat Tor-amplitude in
`[a, b]`. -/
theorem hasFlatTorAmplitude_of_strict {F : CochainComplex (ModuleCat.{u} R) ℤ} (a b : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b] (hflat : ∀ i, Module.Flat R (F.X i)) :
    F.HasFlatTorAmplitude a b := by
  rw [hasFlatTorAmplitude_iff_exactAt]
  refine ⟨⟨b, inferInstance⟩, hflat, fun M i hi ↦ ?_⟩
  have hzX : IsZero ((((tensorRight M).mapHomologicalComplex (.up ℤ)).obj F).X i) :=
    (tensorRight M).map_isZero
      (hi.elim (fun h ↦ F.isZero_of_isStrictlyGE a i h) (fun h ↦ F.isZero_of_isStrictlyLE b i h))
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact hzX.of_iso
    (HomologicalComplex.XIsoHomologyOfDEqZero _ i (hzX.eq_of_tgt _ _) (hzX.eq_of_src _ _)).symm

private lemma flat_truncLE_of_hasFlatTorAmplitude
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {a m : ℤ} (hK : K.HasFlatTorAmplitude a m) :
    ∀ i, Module.Flat R ((K.truncLE m).X i) := by
  have hex (k : ℤ) (hk : m < k) : K.ExactAt k := hK.exactAt_of_not_mem (Or.inr hk)
  obtain ⟨⟨N, hN⟩, hflat, _⟩ := hK
  intro i
  rcases lt_trichotomy i m with hi | hm | hi
  · have := hflat i; exact Module.Flat.of_linearEquiv (K.truncLEXIso m i hi).toLinearEquiv
  · subst hm
    have : Module.Flat R (K.cycles i) :=
      K.flat_cycles_of_exactAt_of_isStrictlyLE N i (fun k _ ↦ hflat k) hex
    exact Module.Flat.of_linearEquiv (K.truncLEXIsoCycles i).toLinearEquiv
  · exact flat_of_isZero ((K.truncLE m).isZero_of_isStrictlyLE m i hi)

private lemma flat_truncGE_of_hasFlatTorAmplitude
    {K₁ : CochainComplex (ModuleCat.{u} R) ℤ} {a m : ℤ}
    (hK₁ : K₁.HasFlatTorAmplitude a m) :
    ∀ i, Module.Flat R ((K₁.truncGE a).X i) := by
  have hK₁' := (hasFlatTorAmplitude_iff_exactAt K₁ a m).1 hK₁
  have hflat := hK₁'.2.1; have hex := hK₁'.2.2
  intro i
  rcases lt_trichotomy a i with hi | rfl | hi
  · have := hflat i; exact Module.Flat.of_linearEquiv (K₁.truncGEXIso a i hi).toLinearEquiv
  · let d := (K₁.d (a - 1) a).hom; let p := (K₁.pOpcycles a).hom
    have hp_surj : Function.Surjective p :=
      (ModuleCat.epi_iff_surjective (K₁.pOpcycles a)).1 inferInstance
    have hdp_exact : Function.Exact (LinearMap.range d).subtype p := by
      have hsc : (ShortComplex.mk (K₁.d (a - 1) a) (K₁.pOpcycles a) (K₁.d_pOpcycles _ _)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (K₁.opcyclesIsCokernel (a - 1) a (by simp))
      have hfn := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hsc
      rw [LinearMap.exact_iff] at hfn ⊢; rw [← hfn, Submodule.range_subtype]
    have hquot : ∀ ⦃I : Ideal R⦄, I.FG →
        Function.Injective (LinearMap.lTensor (R ⧸ I) (LinearMap.range d).subtype) := by
      intro I _
      rw [LinearMap.lTensor_inj_iff_rTensor_inj]
      let Q : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I)
      have hexQ := hex Q (a - 1) (Or.inl (by omega))
      rw [HomologicalComplex.exactAt_iff' _ (a - 2) (a - 1) a (by simp; omega) (by simp),
        ShortComplex.moduleCat_exact_iff] at hexQ
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective Q d.surjective_rangeRestrict x
      have hy0 : (((tensorRight Q).mapHomologicalComplex (.up ℤ)).obj K₁).d (a - 1) a y = 0 := by
        change (d.rTensor Q) y = 0
        have hcomp : (LinearMap.range d).subtype ∘ₗ d.rangeRestrict = d := by ext; rfl
        rw [← hcomp, LinearMap.rTensor_comp_apply]; exact hx
      obtain ⟨z, hz⟩ := hexQ y hy0
      have hdd : d.rangeRestrict ∘ₗ (K₁.d (a - 2) (a - 1)).hom = 0 := by
        ext w : 1; apply Subtype.ext; exact K₁.d_comp_d_apply (a - 2) (a - 1) a w
      have hz' : ((K₁.d (a - 2) (a - 1)).hom.rTensor Q) z = y := by
        simpa [ModuleCat.hom_whiskerRight] using hz
      rw [← hz', ← LinearMap.rTensor_comp_apply, hdd, LinearMap.rTensor_zero, LinearMap.zero_apply]
    have := hflat a
    have hflat_op : Module.Flat R (K₁.opcycles a) :=
      Module.Flat.of_exact_of_lTensor_quotient_injective (LinearMap.range d).subtype p
        hdp_exact hp_surj hquot
    exact Module.Flat.of_linearEquiv (K₁.truncGEXIsoOpcycles a).toLinearEquiv
  · exact flat_of_isZero ((K₁.truncGE a).isZero_of_isStrictlyGE a i hi)

/-- **Strict flat truncation into `[a, b]` (zig-zag characterization).** A bounded-above complex
`K` of flat `R`-modules has flat Tor-amplitude in `[a, b]` if and only if there exist a
bounded-above flat complex `K₁`, a flat complex `F` strictly concentrated in `[a, b]`, and
quasi-isomorphisms `K₁ ⟶ K` and `K₁ ⟶ F`. -/
theorem hasFlatTorAmplitude_iff_exists_zigzag_strict
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hbound : ∃ N : ℤ, K.IsStrictlyLE N) (hflat : ∀ i, Module.Flat R (K.X i)) :
    K.HasFlatTorAmplitude a b ↔
      ∃ (K₁ F : CochainComplex (ModuleCat.{u} R) ℤ) (N₁ : ℤ) (ι : K₁ ⟶ K) (π : K₁ ⟶ F),
        K₁.IsStrictlyLE N₁ ∧ (∀ i, Module.Flat R (K₁.X i)) ∧
        F.IsStrictlyGE a ∧ F.IsStrictlyLE b ∧ (∀ i, Module.Flat R (F.X i)) ∧
        QuasiIso ι ∧ QuasiIso π := by
  refine ⟨fun hK ↦ ?_, fun ⟨K₁, F, N₁, ι, π, hK₁LE, hflatK₁, hFGE, hFLE, hflatF, hqι, hqπ⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hbound
    have : K.IsLE b := hK.isLE
    let K₁ := K.truncLE b; let F := K₁.truncGE a
    have hflatK₁ : ∀ i, Module.Flat R (K₁.X i) := flat_truncLE_of_hasFlatTorAmplitude hK
    have hK₁amp : K₁.HasFlatTorAmplitude a b :=
      (hasFlatTorAmplitude_iff_of_quasiIso (K.ιTruncLE b) b N hflatK₁ hflat a b).2 hK
    have : K₁.IsGE a := hK₁amp.isGE
    exact ⟨K₁, F, b, K.ιTruncLE b, K₁.πTruncGE a, inferInstance, hflatK₁, inferInstance,
      isStrictlyLE_truncGE K₁ a b, flat_truncGE_of_hasFlatTorAmplitude hK₁amp,
      inferInstance, inferInstance⟩
  · obtain ⟨N, hN⟩ := hbound
    exact (hasFlatTorAmplitude_iff_of_quasiIso ι N₁ N hflatK₁ hflat a b).1
      ((hasFlatTorAmplitude_iff_of_quasiIso π N₁ b hflatK₁ hflatF a b).2
        (hasFlatTorAmplitude_of_strict a b hflatF))

/-- **Strict flat truncation into `[a, b]` (derived-category characterization).** A bounded-above
complex `K` of flat `R`-modules has flat Tor-amplitude in `[a, b]` if and only if there exists a
cochain complex `F` of flat `R`-modules strictly concentrated in `[a, b]` together with an
isomorphism `DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj F`. -/
theorem hasFlatTorAmplitude_iff_exists_strict_iso_Q [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (hbound : ∃ N : ℤ, K.IsStrictlyLE N) (hflat : ∀ i, Module.Flat R (K.X i)) :
    K.HasFlatTorAmplitude a b ↔
      ∃ F : CochainComplex (ModuleCat.{u} R) ℤ,
        F.IsStrictlyGE a ∧ F.IsStrictlyLE b ∧ (∀ i, Module.Flat R (F.X i)) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj F) := by
  refine ⟨fun hK ↦ ?_, fun ⟨F, hFGE, hFLE, hflatF, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨K₁, F, _, ι, π, _, _, hFGE, hFLE, hflatF, hqι, hqπ⟩ :=
      (hasFlatTorAmplitude_iff_exists_zigzag_strict K a b hbound hflat).1 hK
    exact ⟨F, hFGE, hFLE, hflatF,
      ⟨(asIso (DerivedCategory.Q.map ι)).symm ≪≫ asIso (DerivedCategory.Q.map π)⟩⟩
  · obtain ⟨N, hN⟩ := hbound
    obtain ⟨P, π, hπ, hproj, hPN⟩ := exists_quasiIso_projective K N
    have : P.IsKProjective := isKProjective_of_projective P N
    obtain ⟨φ, hφ⟩ := IsKProjective.Q_map_surjective P F (DerivedCategory.Q.map π ≫ e.hom)
    have hIsoφ : IsIso (DerivedCategory.Q.map φ) := by rw [hφ]; infer_instance
    have hqφ : QuasiIso φ :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} R) φ).1 hIsoφ
    have hflatP (i : ℤ) : Module.Flat R (P.X i) := by
      have : Projective (P.X i) := hproj i
      have : Module.Projective R (P.X i) := inferInstance
      exact Module.Flat.of_projective
    exact (hasFlatTorAmplitude_iff_exists_zigzag_strict K a b ⟨N, hN⟩ hflat).2
      ⟨P, F, N, π, φ, hPN, hflatP, hFGE, hFLE, hflatF, hπ, hqφ⟩

/-- Every cochain complex `P` of finitely generated projective `R`-modules strictly concentrated in
`[a, b]` defines a perfect object `Q.obj P` with Tor-amplitude in `[a, b]`. -/
theorem isPerfect_and_hasTorAmplitude_of_strict_projective
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)] :
    TauCeti.DerivedDeRham.IsPerfect R (DerivedCategory.Q.obj P) ∧
      DerivedCategory.HasTorAmplitude (DerivedCategory.Q.obj P) a b :=
  ⟨isPerfect_Q_obj P ((bounded_iff _ _).2 ⟨a, b, inferInstance, inferInstance⟩),
    (hasFlatTorAmplitude_of_strict a b fun _ ↦ .of_projective).hasTorAmplitude⟩

end CochainComplex

namespace DerivedDeRham.IsPerfect

/-- Every perfect object in `DerivedCategory (ModuleCat.{u} R)` has finite Tor-amplitude. -/
theorem hasFiniteTorAmplitude {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {X : DerivedCategory (ModuleCat.{u} R)} (hX : TauCeti.DerivedDeRham.IsPerfect R X) :
    DerivedCategory.HasFiniteTorAmplitude X := by
  obtain ⟨P, a, b, hGE, hLE, _, hproj, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff X).1 hX
  exact ⟨a, b, P, CochainComplex.hasFlatTorAmplitude_of_strict a b
    (fun i ↦ have := hproj i; .of_projective), ⟨e⟩⟩

end DerivedDeRham.IsPerfect

namespace DerivedCategory

section FlatnessAndPerfect

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- An object `X` of `DerivedCategory (ModuleCat.{u} R)` has Tor-amplitude in `[a, b]` if and only
if it is isomorphic in the derived category to `Q.obj F` for a cochain complex `F` of flat
`R`-modules strictly concentrated in `[a, b]`. -/
theorem hasTorAmplitude_iff_exists_strict (X : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    HasTorAmplitude X a b ↔
      ∃ F : CochainComplex (ModuleCat.{u} R) ℤ,
        F.IsStrictlyGE a ∧ F.IsStrictlyLE b ∧ (∀ i, Module.Flat R (F.X i)) ∧
        Nonempty (DerivedCategory.Q.obj F ≅ X) := by
  refine ⟨fun ⟨K, hK, ⟨eK⟩⟩ ↦ ?_, fun ⟨F, hFGE, hFLE, hflatF, ⟨eF⟩⟩ ↦ ?_⟩
  · obtain ⟨F, hFGE, hFLE, hflatF, ⟨eKF⟩⟩ :=
      (CochainComplex.hasFlatTorAmplitude_iff_exists_strict_iso_Q K a b hK.1 hK.2.1).1 hK
    exact ⟨F, hFGE, hFLE, hflatF, ⟨eKF.symm ≪≫ eK⟩⟩
  · exact ⟨F, CochainComplex.hasFlatTorAmplitude_of_strict a b hflatF, ⟨eF⟩⟩

/-- **Degree-zero flatness criterion.** For an `R`-module `F` placed in cohomological degree `0`,
`(singleFunctor (ModuleCat R) 0).obj F` has Tor-amplitude in `[0, 0]` if and only if `F` is a flat
`R`-module. -/
theorem hasTorAmplitude_singleFunctor_zero_iff_flat (F : ModuleCat.{u} R) :
    HasTorAmplitude ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj F) 0 0 ↔
      Module.Flat R F := by
  refine ⟨fun h ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨G, hGGE, hGLE, hflatG, ⟨e⟩⟩ := (hasTorAmplitude_iff_exists_strict _ 0 0).1 h
    let eG : G.X 0 ≅ G.homology 0 := HomologicalComplex.XIsoHomologyOfDEqZero G 0
      ((G.isZero_of_isStrictlyGE 0 ((ComplexShape.up ℤ).prev 0) (by simp)).eq_of_src _ _)
      ((G.isZero_of_isStrictlyLE 0 ((ComplexShape.up ℤ).next 0) (by simp)).eq_of_tgt _ _)
    let eH : G.homology 0 ≅ F :=
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).app G).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).mapIso
          (e ≪≫ (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app F) ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).app _ ≪≫
        HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 F
    have := hflatG 0
    exact Module.Flat.of_linearEquiv (eG ≪≫ eH).toLinearEquiv.symm
  · let S := (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj F
    have hflatS (i : ℤ) : Module.Flat R (S.X i) := by
      by_cases hi : i = 0
      · subst hi
        exact Module.Flat.of_linearEquiv
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).toLinearEquiv
      · exact CochainComplex.flat_of_isZero
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 F i hi)
    exact ⟨S, CochainComplex.hasFlatTorAmplitude_of_strict 0 0 hflatS,
      ⟨((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app F).symm⟩⟩

/-- **Strict perfect amplitude `[a, b]` over Noetherian rings.** Over a Noetherian commutative ring
`R`, if `X` has Tor-amplitude in `[a, b]` and finitely generated cohomology modules `H^i(X)` for
all `i : ℤ`, then `X` is isomorphic in `D(R)` to `Q.obj P` for a cochain complex `P` of finitely
generated projective `R`-modules strictly concentrated in `[a, b]` (in particular, `X` is
perfect). -/
theorem exists_strict_finite_projective_of_hasTorAmplitude [IsNoetherianRing R]
    {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ} (hX : HasTorAmplitude X a b)
    (hfin : ∀ i : ℤ,
      Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X)) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ,
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i : ℤ, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ X) := by
  obtain ⟨F, hFGE, hFLE, hflatF, ⟨eF⟩⟩ := (hasTorAmplitude_iff_exists_strict X a b).1 hX
  have hFfin (i : ℤ) : Module.Finite R (F.homology i) := by
    have := hfin i
    exact Module.Finite.equiv
      (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app F).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso eF).toLinearEquiv.symm
  obtain ⟨P, ψ, hPGE, hPLE, hPproj, hqψ, -⟩ :=
    CochainComplex.exists_quasiIso_finite_projective.{u, u} F a b hflatF hFfin
  exact ⟨P, hPGE, hPLE, hPproj, ⟨asIso (DerivedCategory.Q.map ψ) ≪≫ eF⟩⟩

/-- Over a Noetherian commutative ring `R`, every derived object `X` with Tor-amplitude in `[a, b]`
and degreewise finitely generated cohomology is perfect. -/
theorem isPerfect_of_hasTorAmplitude [IsNoetherianRing R]
    {X : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ} (hX : HasTorAmplitude X a b)
    (hfin : ∀ i : ℤ,
      Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X)) :
    TauCeti.DerivedDeRham.IsPerfect R X :=
  let ⟨P, hPGE, hPLE, hPproj, ⟨eP⟩⟩ := exists_strict_finite_projective_of_hasTorAmplitude hX hfin
  (isPerfect_iff X).2 ⟨P, a, b, hPGE, hPLE, fun i ↦ (hPproj i).1, fun i ↦ (hPproj i).2, ⟨eP⟩⟩

variable (R) in
/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the regular module `R[0]` is a
nonzero object of `D(R)` with Tor-amplitude in `[0, 0]` (hence finite Tor-amplitude). -/
theorem exists_nontrivial_hasTorAmplitude_zero [Nontrivial R] :
    ∃ X : DerivedCategory (ModuleCat.{u} R),
      ¬ IsZero X ∧ HasTorAmplitude X 0 0 ∧ HasFiniteTorAmplitude X := by
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let X := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  have hTA : HasTorAmplitude X 0 0 :=
    (hasTorAmplitude_singleFunctor_zero_iff_flat M).2 (inferInstanceAs (Module.Flat R R))
  refine ⟨X, fun hz ↦ ?_, hTA, hTA.hasFiniteTorAmplitude⟩
  let S := (HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj M
  have hzH : IsZero M :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map_isZero hz).of_iso
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M) ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0).app S ≪≫
        HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M).symm)
  exact one_ne_zero (congrArg (fun f : M ⟶ M ↦ f.hom (1 : R)) (hzH.eq_of_src (𝟙 M) 0))

end FlatnessAndPerfect

section ZModFourSeparation

private abbrev zmod4IdealTwo : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}

private abbrev zmod4ModTwo : ModuleCat.{0} (ZMod 4) :=
  ModuleCat.of (ZMod 4) (ZMod 4 ⧸ zmod4IdealTwo)

private def mulTwoHom : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 4) (ZMod 4) (2 : ZMod 4))

private abbrev zmod4PeriodicChain : ChainComplex (ModuleCat.{0} (ZMod 4)) ℕ where
  X _ := ModuleCat.of (ZMod 4) (ZMod 4)
  d i j := if j + 1 = i then mulTwoHom else 0
  shape _ _ h := ite_eq_right_iff.2 fun h' ↦ absurd h' (by simpa [ComplexShape.down_Rel] using h)
  d_comp_d' i j k hij hjk := by
    obtain rfl : i = j + 1 := (by simpa [ComplexShape.down_Rel] using hij : j + 1 = i).symm
    obtain rfl : j = k + 1 := (by simpa [ComplexShape.down_Rel] using hjk : k + 1 = j).symm
    simp only [↓reduceIte]
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (by decide : ∀ x : ZMod 4, x * 2 * 2 = 0) x

private lemma zmod4PeriodicChain_d_succ (n : ℕ) : zmod4PeriodicChain.d (n + 1) n = mulTwoHom :=
  ite_eq_left_iff.2 fun h ↦ absurd rfl h

private def zmod4AugMap : zmod4PeriodicChain.X 0 ⟶ zmod4ModTwo :=
  ModuleCat.ofHom zmod4IdealTwo.mkQ

private lemma zmod4PeriodicChain_d_comp_aug : zmod4PeriodicChain.d 1 0 ≫ zmod4AugMap = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 4) ↦ ?_
  change zmod4IdealTwo.mkQ ((zmod4PeriodicChain.d 1 0).hom x) = 0
  rw [zmod4PeriodicChain_d_succ 0]
  exact (Submodule.Quotient.mk_eq_zero zmod4IdealTwo).2
    (Ideal.mem_span_singleton.2 ⟨x, mul_comm x 2⟩)

private def zmod4Res : ProjectiveResolution zmod4ModTwo where
  complex := zmod4PeriodicChain
  projective _ := inferInstanceAs (Projective (ModuleCat.of (ZMod 4) (ZMod 4)))
  π := (ChainComplex.toSingle₀Equiv zmod4PeriodicChain zmod4ModTwo).symm
    ⟨zmod4AugMap, zmod4PeriodicChain_d_comp_aug⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      have hf0 : ((ChainComplex.toSingle₀Equiv zmod4PeriodicChain zmod4ModTwo).symm
          ⟨zmod4AugMap, zmod4PeriodicChain_d_comp_aug⟩).f 0 = zmod4AugMap :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero zmod4AugMap zmod4PeriodicChain_d_comp_aug
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun (x : ZMod 4) hx ↦ ?_, ?_⟩
        · have hx0 : zmod4IdealTwo.mkQ x = 0 := by
            change (((ChainComplex.toSingle₀Equiv zmod4PeriodicChain zmod4ModTwo).symm _).f 0).hom
              x = 0 at hx; rwa [hf0] at hx
          obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1
            ((Submodule.Quotient.mk_eq_zero zmod4IdealTwo).1 hx0)
          refine ⟨y, ?_⟩; change (zmod4PeriodicChain.d 1 0).hom y = 2 * y
          rw [zmod4PeriodicChain_d_succ 0]; exact mul_comm y 2
        · dsimp; rw [hf0]; exact (ModuleCat.epi_iff_surjective _).2 zmod4IdealTwo.mkQ_surjective
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro (x : ZMod 4) hx
      have hd : (zmod4PeriodicChain.d (n + 1) n).hom x = 0 := hx
      rw [zmod4PeriodicChain_d_succ] at hd
      obtain ⟨y, hy⟩ : ∃ y : ZMod 4, y * 2 = x :=
        ((by decide : ∀ x : ZMod 4, x * 2 = 0 ↔ ∃ y : ZMod 4, y * 2 = x) x).1 hd
      refine ⟨y, ?_⟩; change (zmod4PeriodicChain.d (n + 2) (n + 1)).hom y = x
      rw [zmod4PeriodicChain_d_succ]; exact hy⟩

private lemma tensorRight_zmod4ModTwo_d_eq_zero (i j : ℤ) :
    (((tensorRight zmod4ModTwo).mapHomologicalComplex (.up ℤ)).obj
      zmod4Res.cochainComplex).d i j = 0 := by
  by_cases hij : i + 1 = j
  · subst hij
    by_cases hi : i + 1 ≤ 0
    · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (by omega : i ≤ 0)
      obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat hi
      obtain rfl : k = l + 1 := by omega
      rw [Functor.mapHomologicalComplex_obj_d,
        zmod4Res.cochainComplex_d i (i + 1) (l + 1) l hk.symm hl.symm,
        Functor.map_comp, Functor.map_comp]
      suffices (tensorRight zmod4ModTwo).map (zmod4Res.complex.d (l + 1) l) = 0 by
        rw [this, zero_comp, comp_zero]
      change (zmod4PeriodicChain.d (l + 1) l) ▷ zmod4ModTwo = 0; rw [zmod4PeriodicChain_d_succ]
      refine ModuleCat.hom_ext <| TensorProduct.ext' fun (x : ZMod 4) y ↦ ?_
      change (LinearMap.toSpanSingleton (ZMod 4) (ZMod 4) (2 : ZMod 4)).rTensor
        (ZMod 4 ⧸ zmod4IdealTwo) (x ⊗ₜ[ZMod 4] y) = 0
      rw [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm x 2,
        ← smul_eq_mul, TensorProduct.smul_tmul]
      obtain ⟨y', rfl⟩ := zmod4IdealTwo.mkQ_surjective y
      have hy : (2 : ZMod 4) • zmod4IdealTwo.mkQ y' = 0 := by
        rw [← map_smul, smul_eq_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.2 ⟨y', rfl⟩
      rw [hy, TensorProduct.tmul_zero]
    · exact ((tensorRight zmod4ModTwo).map_isZero
        (zmod4Res.cochainComplex.isZero_of_isStrictlyLE 0 (i + 1) (by omega))).eq_of_tgt _ _
  · exact HomologicalComplex.shape _ i j hij

private lemma not_isZero_tensorRight_zmod4ModTwo_homology (m : ℕ) :
    ¬ IsZero (((((tensorRight zmod4ModTwo).mapHomologicalComplex (.up ℤ)).obj
      zmod4Res.cochainComplex).homology (-(m : ℤ)))) := by
  let C := ((tensorRight zmod4ModTwo).mapHomologicalComplex (.up ℤ)).obj zmod4Res.cochainComplex
  let e1 : C.X (-(m : ℤ)) ≅ C.homology (-(m : ℤ)) := HomologicalComplex.XIsoHomologyOfDEqZero C _
    (tensorRight_zmod4ModTwo_d_eq_zero _ _) (tensorRight_zmod4ModTwo_d_eq_zero _ _)
  let e2 : C.X (-(m : ℤ)) ≅ zmod4ModTwo :=
    (tensorRight zmod4ModTwo).mapIso (zmod4Res.cochainComplexXIso (-(m : ℤ)) m rfl) ≪≫
      λ_ zmod4ModTwo
  intro hz
  have hzM : IsZero zmod4ModTwo := hz.of_iso (e2.symm ≪≫ e1)
  have h10 : (Submodule.Quotient.mk (1 : ZMod 4) : ZMod 4 ⧸ zmod4IdealTwo) = 0 :=
    congrArg (fun f : zmod4ModTwo ⟶ zmod4ModTwo ↦ f.hom (Submodule.Quotient.mk 1))
      (hzM.eq_of_src (𝟙 zmod4ModTwo) 0)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h10)
  exact (by decide : ∀ c : ZMod 4, (1 : ZMod 4) ≠ 2 * c) c hc

/-- The cyclic `ZMod 4`-module `ZMod 4 ⧸ Ideal.span {2}` is nontrivial. -/
theorem zmodFourQuotientTwo_nontrivial : Nontrivial (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
  ⟨Submodule.Quotient.mk 1, 0, fun h ↦ (Ideal.mem_span_singleton.1
    ((Submodule.Quotient.mk_eq_zero _).1 h)).elim (by decide : ∀ c : ZMod 4, (1 : ZMod 4) ≠ 2 * c)⟩

/-- The cyclic `ZMod 4`-module `ZMod 4 ⧸ Ideal.span {2}` is finitely presented over `ZMod 4`. -/
theorem zmodFourQuotientTwo_finitePresentation :
    Module.FinitePresentation (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
  Module.finitePresentation_of_finite _ _

/-- Placed in cohomological degree `0`, `(ZMod 4 ⧸ Ideal.span {2})[0]` has vanishing cohomology
outside `[0, 0]`. -/
theorem zmodFourQuotientTwo_isZero_homology_of_ne_zero
    [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} (ZMod 4)) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})))) := by
  let M := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})
  let S := (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (.up ℤ) 0).obj M
  have hzX : IsZero (S.X i) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi
  have hzS : IsZero (S.homology i) := hzX.of_iso
    (HomologicalComplex.XIsoHomologyOfDEqZero S i (hzX.eq_of_tgt _ _) (hzX.eq_of_src _ _)).symm
  exact hzS.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{0} (ZMod 4)) i).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} (ZMod 4)) 0).app M) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} (ZMod 4)) i).app S)

/-- **Separation witness over `ZMod 4` (failure of finite Tor-amplitude).** Although
`M = ZMod 4 ⧸ Ideal.span {2}` is nontrivial, finitely presented, and has bounded cohomology in
`[0, 0]`, `M[0]` does not have finite Tor-amplitude in `D(ZMod 4)`. -/
theorem zmodFourQuotientTwo_not_hasFiniteTorAmplitude
    [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    ¬ HasFiniteTorAmplitude ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
      (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))) := by
  rintro ⟨a, b, K, hK, ⟨eK⟩⟩
  have : zmod4Res.cochainComplex.IsKProjective :=
    CochainComplex.isKProjective_of_projective zmod4Res.cochainComplex 0
  have ePK : DerivedCategory.Q.obj zmod4Res.cochainComplex ≅ DerivedCategory.Q.obj K :=
    asIso (DerivedCategory.Q.map zmod4Res.π') ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} (ZMod 4)) 0).app zmod4ModTwo).symm ≪≫
      eK.symm
  obtain ⟨φ, hφ⟩ := CochainComplex.IsKProjective.Q_map_surjective zmod4Res.cochainComplex K ePK.hom
  have hIsoφ : IsIso (DerivedCategory.Q.map φ) := by rw [hφ]; infer_instance
  have : QuasiIso φ :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} (ZMod 4)) φ).1 hIsoφ
  obtain ⟨N, hN⟩ := hK.1
  have hflatP (i : ℤ) : Module.Flat (ZMod 4) (zmod4Res.cochainComplex.X i) := by
    have : Module.Projective (ZMod 4) (zmod4Res.cochainComplex.X i) := inferInstance
    exact .of_projective
  have hPamp : zmod4Res.cochainComplex.HasFlatTorAmplitude a b :=
    (CochainComplex.hasFlatTorAmplitude_iff_of_quasiIso φ 0 N hflatP hK.2.1 a b).2 hK
  let m : ℕ := (max 1 (1 - a)).natAbs
  exact not_isZero_tensorRight_zmod4ModTwo_homology m
    (hPamp.2.2 zmod4ModTwo (-(m : ℤ)) (Or.inl (by omega)))

/-- **Separation witness over `ZMod 4` (failure of perfectness).** Placed in degree `0`,
`ZMod 4 ⧸ Ideal.span {2}` is not perfect in `D(ZMod 4)`. -/
theorem zmodFourQuotientTwo_not_isPerfect [HasDerivedCategory.{w} (ModuleCat.{0} (ZMod 4))] :
    ¬ TauCeti.DerivedDeRham.IsPerfect (ZMod 4)
      ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))) :=
  fun h ↦ zmodFourQuotientTwo_not_hasFiniteTorAmplitude
    (DerivedDeRham.IsPerfect.hasFiniteTorAmplitude h)

end ZModFourSeparation
end DerivedCategory
end
