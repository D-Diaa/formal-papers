module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Triple

import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.CharacteristicMap
import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.Comparison
import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.DiskShifting

/-!
# Extended Integer Pretheories, Filtered Spectral Objects, and Disk–Sphere Shifting

For a topological space `Y` with a monotone filtration `X : ℤ → Set Y` and a `ℤ`-graded homology
pretheory `K` valued in an abelian category `A` satisfying `HasPairSequence`, the relative objects
`K_{-n}(X_v, X_u)` and triple connecting morphisms assemble into an `EInt`-indexed Verdier spectral
object `K.filteredSpectralObject hX` and a functorial homological spectral sequence
`K.filteredHomologicalSpectralSequence hX` (`r₀ = 1`) converging strongly on finite filtrations.
We also construct the `ℤ`-graded extension `HP.extendInt` of any `ℕ`-graded homology pretheory,
degree shifts `K.shiftInt s`, and integer disk–sphere dimension shifting `HₚDiskBoundaryPairIsoInt`.

## Main declarations

- `TopPair.filteredSetEInt`, `TopPair.monotone_filteredSetEInt`: extension of a monotone filtration
  `X : ℤ → Set Y` to `EInt` (`⊥ ↦ ∅`, `(p : ℤ) ↦ X p`, `⊤ ↦ Set.univ`).
- `TopPair.HomologyPretheory.extendInt`, `TopPair.HomologyPretheory.extendIntMap`,
  `TopPair.HomologyPretheory.shiftInt`: functorial extension of `ℕ`-graded pretheories to `ℤ`
  (placing `0` in negative degrees) and integer degree shifts, preserving all Eilenberg–Steenrod
  axioms.
- `TopPair.HomologyPretheory.filteredSpectralObject`,
  `TopPair.HomologyPretheory.filteredSpectralObjectMap`: Verdier spectral object of a filtered
  topological space in an arbitrary abelian category, functorial in pretheory morphisms.
- `TopPair.HomologyPretheory.filteredHomologicalSpectralSequence`,
  `TopPair.HomologyPretheory.filteredHomologicalSpectralSequenceMap`,
  `TopPair.HomologyPretheory.filteredHomologicalSpectralSequenceFirstPageXIso`,
  `TopPair.HomologyPretheory.filteredHomologicalSpectralSequence_first_page_d_eq`,
  `TopPair.HomologyPretheory.filteredAbutmentIso`,
  `TopPair.HomologyPretheory.filteredHomologicalSpectralSequencePageXIsoGradedOfFinite`:
  `E^1` homological spectral sequence of a filtered space, first-page object and differential
  identifications, abutment isomorphism, and strong convergence on finite filtrations.
- `TopPair.HomologyPretheory.HₚDiskBoundaryPairIsoInt`,
  `TopPair.HomologyPretheory.isIso_homₚ_diskBoundaryPair_of_isIso_pUnit`: disk–sphere dimension
  shifting `K_{q + d}(D^d, S^{d - 1}) ≅ K_q(pt)` and comparison on Euclidean disk–boundary pairs.
-/

public section

noncomputable section

open CategoryTheory ComposableArrows Limits ZeroObject Metric Set Topology Topology.RelCWComplex
open CategoryTheory.Abelian TauCeti TauCeti.TopTriple

universe w v u

namespace TopPair

/-! ### Extended filtrations on `EInt` and integer extensions of homology pretheories -/

/-- Extend `X : ℤ → Set Y` to `EInt` by `⊥ ↦ ∅`, `(p : ℤ) ↦ X p`, and `⊤ ↦ Set.univ`. -/
@[expose] def filteredSetEInt {Y : Type*} (X : ℤ → Set Y) : EInt → Set Y :=
  WithBotTop.rec ∅ X Set.univ

/-- Definitional unfolding of `filteredSetEInt`. -/
lemma filteredSetEInt_def {Y : Type*} (X : ℤ → Set Y) (u : EInt) :
    filteredSetEInt X u = WithBotTop.rec ∅ X Set.univ u := rfl

/-- At `⊥`, `filteredSetEInt X` evaluates to `∅`. -/
@[simp, grind =] lemma filteredSetEInt_bot {Y : Type*} (X : ℤ → Set Y) :
    filteredSetEInt X ⊥ = ∅ := rfl

/-- At an integer `(p : EInt)`, `filteredSetEInt X` evaluates to `X p`. -/
@[simp, grind =] lemma filteredSetEInt_coe {Y : Type*} (X : ℤ → Set Y) (p : ℤ) :
    filteredSetEInt X (p : EInt) = X p := rfl

/-- At `⊤`, `filteredSetEInt X` evaluates to `Set.univ`. -/
@[simp, grind =] lemma filteredSetEInt_top {Y : Type*} (X : ℤ → Set Y) :
    filteredSetEInt X ⊤ = Set.univ := rfl

/-- Monotonicity of `filteredSetEInt X` when `X : ℤ → Set Y` is monotone. -/
lemma monotone_filteredSetEInt {Y : Type*} {X : ℤ → Set Y} (hX : Monotone X) :
    Monotone (filteredSetEInt X) := by
  intro a b hab; induction a using WithBotTop.rec with
  | bot => simp
  | top => induction b using WithBotTop.rec with
    | top => simp | bot => simp at hab | coe _ => exact absurd hab (by simp)
  | coe a => induction b using WithBotTop.rec with
    | bot => exact absurd hab (by simp) | top => simp
    | coe b => simpa using hX (WithBotTop.coe_le_coe.mp hab)

namespace HomologyPretheory

section ExtendInt

private lemma preservesColimits_const_zero {C D K : Type*} [Category* C] [Category* D]
    [Category* K] {Z : D} (hZ : IsZero Z) :
    PreservesColimitsOfShape K ((Functor.const C).obj Z) where
  preservesColimit :=
    { preserves _ := ⟨
        { desc s := hZ.to_ s.pt, fac _ _ := hZ.eq_of_src _ _, uniq _ _ _ := hZ.eq_of_src _ _ }⟩ }

variable {A : Type u} [Category.{v} A] [Abelian A]
  (HP : HomologyPretheory.{w} A (ComplexShape.down ℕ))

/-- Canonical `ℤ`-graded extension of an `ℕ`-graded homology pretheory placing `0` on `m < 0`. -/
@[expose] def extendInt : HomologyPretheory.{w} A (ComplexShape.down ℤ) where
  Hₚ | Int.ofNat n => HP.Hₚ n | Int.negSucc _ => (Functor.const TopPair.{w}).obj (0 : A)
  H | Int.ofNat n => HP.H n | Int.negSucc _ => (Functor.const TopCat.{w}).obj (0 : A)
  iso
    | Int.ofNat n => HP.iso n
    | Int.negSucc _ => NatIso.ofComponents (fun _ ↦ Iso.refl (0 : A)) fun _ ↦ by
        change 𝟙 (0 : A) ≫ 𝟙 (0 : A) = 𝟙 (0 : A) ≫ 𝟙 (0 : A); rfl
  δ | Int.ofNat i, Int.ofNat j => HP.δ i j | Int.ofNat _, Int.negSucc _ => 0 | Int.negSucc _, _ => 0
  shape_δ
    | Int.ofNat i, Int.ofNat j, h => HP.shape_δ i j fun hij ↦ h (by
        change (j : ℤ) + 1 = (i : ℤ); have hij' : j + 1 = i := hij; lia)
    | Int.ofNat _, Int.negSucc _, _ => rfl
    | Int.negSucc _, _, _ => rfl

/-- In nonnegative degree `(n : ℤ)`, `HP.extendInt.Hₚ` agrees with `HP.Hₚ n`. -/
@[simp, grind =] lemma extendInt_Hₚ_natCast (n : ℕ) : HP.extendInt.Hₚ (n : ℤ) = HP.Hₚ n := rfl

/-- In nonnegative degree `(n : ℤ)`, the absolute functor of `HP.extendInt` agrees with `HP.H n`. -/
@[simp, grind =] lemma extendInt_H_natCast (n : ℕ) : HP.extendInt.H (n : ℤ) = HP.H n := rfl

/-- In nonnegative degree `(n : ℤ)`, `HP.extendInt.iso` agrees with `HP.iso n`. -/
@[simp] lemma extendInt_iso_natCast (n : ℕ) : HP.extendInt.iso (n : ℤ) = HP.iso n := rfl

/-- In nonnegative degrees `(i : ℤ)` and `(j : ℤ)`, `HP.extendInt.δ` agrees with `HP.δ i j`. -/
@[simp, grind =] lemma extendInt_δ_natCast (i j : ℕ) :
    HP.extendInt.δ (i : ℤ) (j : ℤ) = HP.δ i j := rfl

/-- Relative homology of `HP.extendInt` vanishes in every negative degree `m < 0`. -/
lemma isZero_extendInt_Hₚ_of_neg {m : ℤ} (hm : m < 0) (P : TopPair.{w}) :
    IsZero ((HP.extendInt.Hₚ m).obj P) := by
  cases m with | ofNat _ => lia | negSucc _ => exact isZero_zero A

/-- Absolute homology of `HP.extendInt` vanishes in every negative degree `m < 0`. -/
lemma isZero_extendInt_H_of_neg {m : ℤ} (hm : m < 0) (Y : TopCat.{w}) :
    IsZero ((HP.extendInt.H m).obj Y) := by
  cases m with | ofNat _ => lia | negSucc _ => exact isZero_zero A

/-- `HP.extendInt` preserves homotopy invariance. -/
instance instIsHomotopyInvariantExtendInt [HP.IsHomotopyInvariant] :
    HP.extendInt.IsHomotopyInvariant where
  map_eq_of_homotopy F
    | Int.ofNat n => HP.map_eq_of_homotopy F n
    | Int.negSucc _ => rfl

/-- `HP.extendInt` preserves categorical excision. -/
instance instHasExcisionIsoExtendInt [HP.HasExcisionIso] : HP.extendInt.HasExcisionIso where
  isIso_of_isExcisive _ _ g _
    | Int.ofNat n => HP.isIso_of_isExcisive g n
    | Int.negSucc _ => inferInstanceAs (IsIso (𝟙 (0 : A)))

/-- `HP.extendInt` preserves additivity. -/
instance instIsAdditiveExtendInt [HP.IsAdditive] : HP.extendInt.IsAdditive where
  preserves_coproducts J
    | Int.ofNat n => HP.preserves_coproducts J n
    | Int.negSucc _ => preservesColimits_const_zero (isZero_zero A)

/-- `HP.extendInt` preserves the long exact sequence of topological pairs. -/
instance instHasPairSequenceExtendInt [HP.HasPairSequence] : HP.extendInt.HasPairSequence where
  exact_pair P i j hij := by
    have hrel : j + 1 = i := hij
    cases j with
    | ofNat m =>
      obtain rfl : i = Int.ofNat (m + 1) := by change i = (m : ℤ) + 1; exact hrel.symm
      exact HP.exact_pair P (m + 1) m rfl
    | negSucc m =>
      cases m with
      | zero =>
        obtain rfl : i = 0 := by lia
        have hepi : Epi (HP.hFstToHₚ 0 P) := HP.epi_hFstToHₚ_of_not_rel 0 (by simp) P
        let S := ShortComplex.mk (HP.extendInt.hFstToHₚ 0 P) ((HP.extendInt.δ 0 (-1)).app P)
          (by have h0 : (HP.extendInt.δ 0 (-1)).app P = 0 := rfl; rw [h0, comp_zero])
        exact ((ShortComplex.exact_iff_epi S rfl).mpr hepi).exact_toComposableArrows
      | succ _ =>
        exact (ShortComplex.exact_of_isZero_X₂
          (ShortComplex.mk _ _ ((isZero_zero A).eq_of_tgt _ _))
          (HP.isZero_extendInt_Hₚ_of_neg (by lia) P)).exact_toComposableArrows
  exact_snd P i j hij := by
    have hrel : j + 1 = i := hij
    cases j with
    | ofNat m =>
      obtain rfl : i = Int.ofNat (m + 1) := by change i = (m : ℤ) + 1; exact hrel.symm
      exact HP.exact_snd P (m + 1) m rfl
    | negSucc _ =>
      exact (ShortComplex.exact_of_isZero_X₂
        (ShortComplex.mk _ _ ((isZero_zero A).eq_of_tgt _ _))
        (isZero_zero A)).exact_toComposableArrows
  exact_fst P
    | Int.ofNat n => HP.exact_fst P n
    | Int.negSucc _ =>
      (ShortComplex.exact_of_isZero_X₂
        (ShortComplex.mk _ _ ((isZero_zero A).eq_of_tgt _ _))
        (isZero_zero A)).exact_toComposableArrows
  epi_map_of_not_rel _ i hi := (hi (i - 1) (by change (i - 1) + 1 = i; lia)).elim

/-- `HP.extendInt` preserves `IsExtraordinaryEilenbergSteenrod`. -/
instance instIsExtraordinaryEilenbergSteenrodExtendInt [HP.IsExtraordinaryEilenbergSteenrod] :
    HP.extendInt.IsExtraordinaryEilenbergSteenrod where

/-- Morphism `HP.extendInt ⟶ HP'.extendInt` induced functorially by `Φ : HP ⟶ HP'`. -/
@[expose] def extendIntMap {HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)}
    (Φ : HP ⟶ HP') : HP.extendInt ⟶ HP'.extendInt where
  homₚ | Int.ofNat n => Φ.homₚ n | Int.negSucc _ => 0
  hom | Int.ofNat n => Φ.hom n | Int.negSucc _ => 0
  iso_comm
    | Int.ofNat n => Φ.iso_comm n
    | Int.negSucc _ => by ext; exact (isZero_zero A).eq_of_src _ _
  w
    | Int.ofNat i, Int.ofNat j => Φ.w i j
    | Int.ofNat _, Int.negSucc _ => by ext; exact (isZero_zero A).eq_of_tgt _ _
    | Int.negSucc _, _ => by ext; exact (isZero_zero A).eq_of_src _ _

/-- On nonnegative degree `(n : ℤ)`, the relative component of `HP.extendIntMap Φ` is `Φ.homₚ n`. -/
@[simp, grind =] lemma extendIntMap_homₚ_natCast
    {HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)} (Φ : HP ⟶ HP') (n : ℕ) :
    (HP.extendIntMap Φ).homₚ (n : ℤ) = Φ.homₚ n := rfl

/-- On nonnegative degree `(n : ℤ)`, the absolute component of `HP.extendIntMap Φ` is `Φ.hom n`. -/
@[simp, grind =] lemma extendIntMap_hom_natCast
    {HP' : HomologyPretheory.{w} A (ComplexShape.down ℕ)} (Φ : HP ⟶ HP') (n : ℕ) :
    (HP.extendIntMap Φ).hom (n : ℤ) = Φ.hom n := rfl

/-- Functoriality of `extendIntMap` on the identity morphism. -/
@[simp] lemma extendIntMap_id : HP.extendIntMap (𝟙 HP) = 𝟙 HP.extendInt := by
  refine Hom.ext (funext fun i ↦ NatTrans.ext (funext fun _ ↦ ?_))
    (funext fun i ↦ NatTrans.ext (funext fun _ ↦ ?_)) <;>
  · cases i with | ofNat _ => rfl | negSucc _ => exact (isZero_zero A).eq_of_src _ _

/-- Functoriality of `extendIntMap` on compositions. -/
@[reassoc, simp] lemma extendIntMap_comp
    {HP' HP'' : HomologyPretheory.{w} A (ComplexShape.down ℕ)} (Φ : HP ⟶ HP') (Ψ : HP' ⟶ HP'') :
    HP.extendIntMap (Φ ≫ Ψ) = HP.extendIntMap Φ ≫ HP'.extendIntMap Ψ := by
  refine Hom.ext (funext fun i ↦ NatTrans.ext (funext fun _ ↦ ?_))
    (funext fun i ↦ NatTrans.ext (funext fun Y ↦ ?_))
  · cases i with | ofNat _ => rfl | negSucc _ => exact (isZero_zero A).eq_of_src _ _
  · cases i with
    | ofNat n =>
      exact (rfl : ((HP.extendIntMap (Φ ≫ Ψ)).hom (Int.ofNat n)).app Y = _).trans
        (rfl : ((HP.extendIntMap Φ ≫ HP'.extendIntMap Ψ).hom (Int.ofNat n)).app Y = _).symm
    | negSucc _ => exact (isZero_zero A).eq_of_src _ _

end ExtendInt

section ShiftInt

variable {A : Type u} [Category.{v} A] [Abelian A]
  (K : HomologyPretheory.{w} A (ComplexShape.down ℤ)) (s : ℤ)

/-- Degree shift of a `ℤ`-graded homology pretheory by `s`: `(K.shiftInt s)_m := K_{m - s}`. -/
@[expose] def shiftInt : HomologyPretheory.{w} A (ComplexShape.down ℤ) where
  Hₚ m := K.Hₚ (m - s)
  H m := K.H (m - s)
  iso m := K.iso (m - s)
  δ i j := K.δ (i - s) (j - s)
  shape_δ i j h := K.shape_δ (i - s) (j - s) fun h' ↦ h (by
    change j + 1 = i; have hrel : (j - s) + 1 = i - s := h'; lia)

/-- `K.shiftInt s` preserves homotopy invariance. -/
instance instIsHomotopyInvariantShiftInt [K.IsHomotopyInvariant] :
    (K.shiftInt s).IsHomotopyInvariant := ⟨fun F m ↦ K.map_eq_of_homotopy F (m - s)⟩

/-- `K.shiftInt s` preserves categorical excision. -/
instance instHasExcisionIsoShiftInt [K.HasExcisionIso] : (K.shiftInt s).HasExcisionIso :=
  ⟨fun _ _ g _ m ↦ K.isIso_of_isExcisive g (m - s)⟩

/-- `K.shiftInt s` preserves additivity. -/
instance instIsAdditiveShiftInt [K.IsAdditive] : (K.shiftInt s).IsAdditive :=
  ⟨fun J m ↦ K.preserves_coproducts J (m - s)⟩

/-- `K.shiftInt s` preserves the long exact sequence of topological pairs. -/
instance instHasPairSequenceShiftInt [K.HasPairSequence] : (K.shiftInt s).HasPairSequence where
  exact_pair P i j hij := K.exact_pair P (i - s) (j - s)
    (by change (j - s) + 1 = i - s; have hrel : j + 1 = i := hij; lia)
  exact_snd P i j hij := K.exact_snd P (i - s) (j - s)
    (by change (j - s) + 1 = i - s; have hrel : j + 1 = i := hij; lia)
  exact_fst P m := K.exact_fst P (m - s)
  epi_map_of_not_rel _ i hi := (hi (i - 1) (by change (i - 1) + 1 = i; lia)).elim

/-- `K.shiftInt s` preserves `IsExtraordinaryEilenbergSteenrod`. -/
instance instIsExtraordinaryEilenbergSteenrodShiftInt [K.IsExtraordinaryEilenbergSteenrod] :
    (K.shiftInt s).IsExtraordinaryEilenbergSteenrod where

end ShiftInt

/-! ### Filtered-space Verdier spectral object and `E^1` homological spectral sequence -/

section FilteredSpace

private lemma tripleδ_congr_deg {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))
    {m₀ m₁ m₀' m₁' : ℤ} (h₀ : m₀ = m₀') (h₁ : m₁ = m₁') (T : TopTriple.{w}) :
    (K.tripleδ m₀ m₁).app T =
      eqToHom (by rw [h₀]) ≫ (K.tripleδ m₀' m₁').app T ≫ eqToHom (by rw [h₁]) := by
  subst h₀ h₁; simp

private lemma hom_eq_of_heq {C : Type*} [Category* C] {X₁ Y₁ X₂ Y₂ : C}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : f ≍ g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY.symm := by
  subst hX hY; cases hfg; simp

private lemma homologicalComplex_d_heq {C κ : Type*} [Category* C] [HasZeroMorphisms C]
    {c : ComplexShape κ} (G : HomologicalComplex C c) {x₁ y₁ x₂ y₂ : κ}
    (hx : x₁ = y₁) (hy : x₂ = y₂) : G.d x₁ x₂ ≍ G.d y₁ y₂ := by
  subst hx hy; rfl

private lemma isIso_homₚ_of_eq {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    {K K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} (Φ : K ⟶ K')
    {m m' : ℤ} (hm : m = m') (P : TopPair.{w}) (h : IsIso ((Φ.homₚ m).app P)) :
    IsIso ((Φ.homₚ m').app P) := hm ▸ h

/-- Naturality transfer of `IsIso ((Φ.homₚ n).app _)` along a pair morphism inducing `IsIso` on
`K.Hₚ n` and `K'.Hₚ n`. -/
lemma isIso_homₚ_of_map {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    {K K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} (Φ : K ⟶ K')
    {P Q : TopPair.{w}} (f : P ⟶ Q) (n : ℤ)
    [IsIso ((K.Hₚ n).map f)] [IsIso ((K'.Hₚ n).map f)] :
    IsIso ((Φ.homₚ n).app P) ↔ IsIso ((Φ.homₚ n).app Q) :=
  ⟨fun _ ↦ IsIso.of_isIso_fac_left ((Φ.homₚ n).naturality f),
   fun _ ↦ IsIso.of_isIso_fac_right ((Φ.homₚ n).naturality f).symm⟩

private lemma isIso_EMap_id_id {C ι : Type*} [Category* C] [Category* ι] [Abelian C]
    {X Y : SpectralObject C ι} (φ : X ⟶ Y) {i j : ι} (f : i ⟶ j)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) [IsIso ((φ.hom n₁).app (mk₁ f))] :
    IsIso (SpectralObject.EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂) := by
  have h1 : (X.cyclesIsoH f n₁ n₂ hn₂).inv ≫ SpectralObject.cyclesMapOfHom φ (𝟙 i) f n₁ =
      (φ.hom n₁).app (mk₁ f) ≫ (Y.cyclesIsoH f n₁ n₂ hn₂).inv := by
    rw [X.cyclesIsoH_inv f n₁ n₂ hn₂, Y.cyclesIsoH_inv f n₁ n₂ hn₂]
    exact SpectralObject.toCycles_cyclesMapOfHom φ (𝟙 i) f n₁ f (Category.id_comp f)
  have : IsIso (SpectralObject.cyclesMapOfHom φ (𝟙 i) f n₁) := IsIso.of_isIso_fac_left h1
  have h2 : (X.cyclesIsoH f n₁ n₂ hn₂).hom ≫ (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).inv ≫
      SpectralObject.EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂ =
      SpectralObject.cyclesMapOfHom φ (𝟙 i) f n₁ ≫
        (Y.cyclesIsoH f n₁ n₂ hn₂).hom ≫ (Y.EIsoH f n₀ n₁ n₂ hn₁ hn₂).inv := by
    rw [X.cyclesIsoH_hom_EIsoH_inv_assoc n₀ n₁ n₂ hn₁ hn₂ f,
      SpectralObject.πE_EMap, ← Y.cyclesIsoH_hom_EIsoH_inv n₀ n₁ n₂ hn₁ hn₂ f]
  have : IsIso ((X.cyclesIsoH f n₁ n₂ hn₂).hom ≫ (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).inv ≫
      SpectralObject.EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂) := by rw [h2]; infer_instance
  have := IsIso.of_isIso_comp_left (X.cyclesIsoH f n₁ n₂ hn₂).hom
    ((X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).inv ≫ SpectralObject.EMap φ (𝟙 i) f (𝟙 j) n₀ n₁ n₂ hn₁ hn₂)
  exact IsIso.of_isIso_comp_left (X.EIsoH f n₀ n₁ n₂ hn₁ hn₂).inv _

/-- Canonical isomorphism `TopPair.incl.obj Y ≅ TopPair.ofInclusion (empty_subset univ)`. -/
def topPairInclIsoEmptyUniv (Y : TopCat.{w}) :
    TopPair.incl.obj Y ≅ TopPair.ofInclusion (X := Y) (Set.empty_subset (Set.univ : Set Y)) where
  hom := TopPair.ofHom (TopCat.ofHom ⟨fun y ↦ ⟨y, Set.mem_univ y⟩, continuous_id.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun a ↦ a.elim, continuous_of_discreteTopology⟩) (by ext a; exact a.elim)
  inv := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun a ↦ a.2.elim, continuous_of_discreteTopology⟩) (by ext a; exact a.2.elim)
  hom_inv_id := by ext x : 2 <;> [exact x.elim; rfl]
  inv_hom_id := by ext x : 2 <;> [exact x.2.elim; rfl]

section PairTripleFunctors

variable {Y : TopCat.{w}} {X : ℤ → Set Y}

/-- Functor sending a `1`-arrow `u ≤ v` in `EInt` to `(X_v, X_u)`. -/
@[expose] def filteredPairFunctor (hX : Monotone X) : ComposableArrows EInt 1 ⥤ TopPair.{w} where
  obj S := TopPair.ofInclusion (X := Y) (monotone_filteredSetEInt hX (leOfHom (S.map' 0 1)))
  map φ := TopPair.ofHom
    (TopCat.ofHom (ContinuousMap.inclusion (monotone_filteredSetEInt hX (leOfHom (φ.app 1)))))
    (TopCat.ofHom (ContinuousMap.inclusion (monotone_filteredSetEInt hX (leOfHom (φ.app 0))))) rfl

/-- Functor sending a `2`-arrow `u ≤ v ≤ w` in `EInt` to `(X_w, X_v, X_u)`. -/
@[expose] def filteredTripleFunctor (hX : Monotone X) :
    ComposableArrows EInt 2 ⥤ TopTriple.{w} where
  obj D := TopTriple.ofInclusions (X := Y)
    (monotone_filteredSetEInt hX (leOfHom (D.map' 0 1)))
    (monotone_filteredSetEInt hX (leOfHom (D.map' 1 2)))
  map φ := ⟨homMk₂
    (TopCat.ofHom (ContinuousMap.inclusion (monotone_filteredSetEInt hX (leOfHom (φ.app 0)))))
    (TopCat.ofHom (ContinuousMap.inclusion (monotone_filteredSetEInt hX (leOfHom (φ.app 1)))))
    (TopCat.ofHom (ContinuousMap.inclusion (monotone_filteredSetEInt hX (leOfHom (φ.app 2)))))
    rfl rfl⟩

private lemma innerToTotal_app_filtered (hX : Monotone X) (D : ComposableArrows EInt 2) :
    innerToTotal.app ((filteredTripleFunctor hX).obj D) =
      (filteredPairFunctor hX).map ((mapFunctorArrows EInt 0 1 0 2 2).app D) := by
  ext _ : 2 <;> exact Subtype.ext rfl

private lemma totalToOuter_app_filtered (hX : Monotone X) (D : ComposableArrows EInt 2) :
    totalToOuter.app ((filteredTripleFunctor hX).obj D) =
      (filteredPairFunctor hX).map ((mapFunctorArrows EInt 0 2 1 2 2).app D) := by
  ext _ : 2 <;> exact Subtype.ext rfl

/-- When `s = t`, the inclusion map of `TopPair.ofInclusion hst` is an isomorphism. -/
lemma isIso_ofInclusion_map_of_eq {s t : Set Y} (hst : s ⊆ t) (heq : s = t) :
    IsIso (TopPair.ofInclusion (X := Y) hst).map :=
  ⟨TopCat.ofHom (ContinuousMap.inclusion heq.symm.subset), by ext; rfl, by ext; rfl⟩

variable {A : Type u} [Category.{v} A] [Abelian A]
  (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))

section MorphismLaws

variable [K.HasPairSequence]

/-- Filtered-space Verdier spectral object attached to `K` and a monotone filtration `X`. -/
@[expose] def filteredSpectralObject (hX : Monotone X) : SpectralObject A EInt where
  H n := filteredPairFunctor hX ⋙ K.Hₚ (-n)
  δ' n₀ n₁ _ :=
    { app D := (K.tripleδ (-n₀) (-n₁)).app ((filteredTripleFunctor hX).obj D)
      naturality _ _ φ := (K.tripleδ (-n₀) (-n₁)).naturality ((filteredTripleFunctor hX).map φ) }
  exact₁' n₀ n₁ _ D := by
    dsimp only [Functor.comp_obj, Functor.comp_map]; rw [← innerToTotal_app_filtered hX D]
    exact K.exact_triple_inner (-n₀) (-n₁) (show -n₁ + 1 = -n₀ by lia) _
  exact₂' n D := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← innerToTotal_app_filtered hX D, ← totalToOuter_app_filtered hX D]
    exact K.exact_triple_total (-n) _
  exact₃' n₀ n₁ _ D := by
    dsimp only [Functor.comp_obj, Functor.comp_map]; rw [← totalToOuter_app_filtered hX D]
    exact K.exact_triple_outer (-n₀) (-n₁) (show -n₁ + 1 = -n₀ by lia) _

/-- Object evaluation of `filteredSpectralObject` on an `EInt`-arrow. -/
@[simp, grind =] lemma filteredSpectralObject_H_obj (hX : Monotone X) (n : ℤ)
    {u v : EInt} (f : u ⟶ v) :
    ((K.filteredSpectralObject hX).H n).obj (mk₁ f) =
      (K.Hₚ (-n)).obj (TopPair.ofInclusion (monotone_filteredSetEInt hX (leOfHom f))) := rfl

/-- Connecting morphism `δ` of `filteredSpectralObject` as a triple boundary. -/
@[simp, grind =] lemma filteredSpectralObject_δ (hX : Monotone X)
    {u v u' : EInt} (f : u ⟶ v) (g : v ⟶ u') (n₀ n₁ : ℤ) (hn₁ : n₀ + 1 = n₁) :
    (K.filteredSpectralObject hX).δ f g n₀ n₁ hn₁ =
      (K.tripleδ (-n₀) (-n₁)).app (TopTriple.ofInclusions
        (monotone_filteredSetEInt hX (leOfHom f)) (monotone_filteredSetEInt hX (leOfHom g))) := rfl

/-- Morphism of filtered-space Verdier spectral objects induced functorially by `Φ : K ⟶ K'`. -/
@[expose] def filteredSpectralObjectMap
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) :
    K.filteredSpectralObject hX ⟶ K'.filteredSpectralObject hX where
  hom n := Functor.whiskerLeft (filteredPairFunctor hX) (Φ.homₚ (-n))
  comm n₀ n₁ _ {_ _ _} f g := Hom.tripleδ_comm K Φ (-n₀) (-n₁)
    (TopTriple.ofInclusions (monotone_filteredSetEInt hX (leOfHom f))
      (monotone_filteredSetEInt hX (leOfHom g)))

/-- Component evaluation of `filteredSpectralObjectMap` on an `EInt`-arrow. -/
@[simp, grind =] lemma filteredSpectralObjectMap_hom_app
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) (n : ℤ) {u v : EInt} (f : u ⟶ v) :
    ((K.filteredSpectralObjectMap Φ hX).hom n).app (mk₁ f) =
      (Φ.homₚ (-n)).app (TopPair.ofInclusion (monotone_filteredSetEInt hX (leOfHom f))) := rfl

/-- Functoriality of `filteredSpectralObjectMap` on the identity morphism. -/
@[simp] lemma filteredSpectralObjectMap_id (hX : Monotone X) :
    K.filteredSpectralObjectMap (𝟙 K) hX = 𝟙 _ :=
  SpectralObject.Hom.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))

/-- Functoriality of `filteredSpectralObjectMap` on compositions. -/
@[reassoc, simp] lemma filteredSpectralObjectMap_comp
    {K' K'' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K'.HasPairSequence] [K''.HasPairSequence] (Φ : K ⟶ K') (Ψ : K' ⟶ K'') (hX : Monotone X) :
    K.filteredSpectralObjectMap (Φ ≫ Ψ) hX =
      K.filteredSpectralObjectMap Φ hX ≫ K'.filteredSpectralObjectMap Ψ hX :=
  SpectralObject.Hom.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦ rfl))

/-- Classical homological spectral sequence of a filtered space `X : ℤ → Set Y`, starting at
page `r₀ = 1` with differentials `d^r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}`. -/
@[expose] def filteredHomologicalSpectralSequence (hX : Monotone X) :
    SpectralSequence A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  ((K.filteredSpectralObject hX).spectralSequence SpectralObject.coreE₂Cohomological).reindex 1
    CochainComplex.homologicalFiltrationBidegreeEquiv
    CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff (by lia)

/-- Morphism of filtered homological spectral sequences induced by `Φ : K ⟶ K'`. -/
@[expose] def filteredHomologicalSpectralSequenceMap
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) :
    K.filteredHomologicalSpectralSequence hX ⟶ K'.filteredHomologicalSpectralSequence hX :=
  SpectralSequence.reindexMap 1 CochainComplex.homologicalFiltrationBidegreeEquiv
    CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff (by lia)
    (SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
      (K.filteredSpectralObjectMap Φ hX))

/-- Functoriality of `filteredHomologicalSpectralSequenceMap` on the identity morphism. -/
@[simp] lemma filteredHomologicalSpectralSequenceMap_id (hX : Monotone X) :
    K.filteredHomologicalSpectralSequenceMap (𝟙 K) hX = 𝟙 _ := by
  change (SpectralSequence.reindexFunctor A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 1
    CochainComplex.homologicalFiltrationBidegreeEquiv
    CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff (by lia)).map
    (SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
      (K.filteredSpectralObjectMap (𝟙 K) hX)) = _
  rw [filteredSpectralObjectMap_id, SpectralObject.spectralSequenceMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Functoriality of `filteredHomologicalSpectralSequenceMap` on compositions. -/
@[reassoc, simp] lemma filteredHomologicalSpectralSequenceMap_comp
    {K' K'' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K'.HasPairSequence] [K''.HasPairSequence] (Φ : K ⟶ K') (Ψ : K' ⟶ K'') (hX : Monotone X) :
    K.filteredHomologicalSpectralSequenceMap (Φ ≫ Ψ) hX =
      K.filteredHomologicalSpectralSequenceMap Φ hX ≫
        K'.filteredHomologicalSpectralSequenceMap Ψ hX := by
  change (SpectralSequence.reindexFunctor A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 1
    CochainComplex.homologicalFiltrationBidegreeEquiv
    CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff (by lia)).map
    (SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
      (K.filteredSpectralObjectMap (Φ ≫ Ψ) hX)) = _
  rw [filteredSpectralObjectMap_comp, SpectralObject.spectralSequenceMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- Reindexing identification between page `r ≥ 1` at `(p, q)` of
`K.filteredHomologicalSpectralSequence hX` and page `r + 1` at `(1 - 2p - q, p - 1)`. -/
@[expose] def filteredHomologicalSpectralSequencePageXIso (hX : Monotone X)
    (r r' : ℤ) (hr : 1 ≤ r) (hr' : r + 1 = r') (p q a b : ℤ)
    (ha : a = 1 - 2 * p - q) (hb : b = p - 1) :
    ((K.filteredHomologicalSpectralSequence hX).page r hr).X (p, q) ≅
      (((K.filteredSpectralObject hX).spectralSequence SpectralObject.coreE₂Cohomological).page r'
        (by lia)).X (a, b) :=
  eqToIso (by
    subst hr' ha hb
    dsimp only [filteredHomologicalSpectralSequence]
    rw [SpectralSequence.reindex_page_X, CochainComplex.homologicalFiltrationBidegreeEquiv_apply])

/-- Flexible first-page isomorphism `E^1_{p, q} ≅ K_m(X_p, X_{p'})` (`p' = p - 1`, `m = p + q`). -/
@[expose] def filteredHomologicalSpectralSequenceFirstPageXIso' (hX : Monotone X)
    (p q p' m : ℤ) (hp' : p' = p - 1) (hm : m = p + q) :
    ((K.filteredHomologicalSpectralSequence hX).page 1).X (p, q) ≅
      (K.Hₚ m).obj (TopPair.ofInclusion (hX (show p' ≤ p by lia))) :=
  K.filteredHomologicalSpectralSequencePageXIso hX 1 (1 + 1) le_rfl rfl p q _ _ rfl rfl ≪≫
    (K.filteredSpectralObject hX).spectralSequenceFirstPageXIso
      SpectralObject.coreE₂Cohomological (1 - 2 * p - q, p - 1)
      (p' : EInt) (p : EInt) (by simp [hp']) (by simp) (-m) (by simp [hm]; lia) ≪≫
    eqToIso (by
      rw [filteredSpectralObject_H_obj]
      exact congrArg (fun k ↦ (K.Hₚ k).obj (TopPair.ofInclusion (hX (show p' ≤ p by lia))))
        (neg_neg m))

/-- Canonical first-page isomorphism `E^1_{p, q} ≅ K_{p + q}(X_p, X_{p - 1})`. -/
@[expose] def filteredHomologicalSpectralSequenceFirstPageXIso (hX : Monotone X) (p q : ℤ) :
    ((K.filteredHomologicalSpectralSequence hX).page 1).X (p, q) ≅
      (K.Hₚ (p + q)).obj (TopPair.ofInclusion (hX (show p - 1 ≤ p by lia))) :=
  K.filteredHomologicalSpectralSequenceFirstPageXIso' hX p q (p - 1) (p + q) rfl rfl

/-- Criterion for `Φ : K ⟶ K'` to induce an isomorphism on page `2` of
`(K.filteredSpectralObject hX).spectralSequence` at the image of `(p, q)`. -/
lemma isIso_filteredSpectralSequence_two_f
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) (p q : ℤ)
    (hiso : IsIso ((Φ.homₚ (p + q)).app (TopPair.ofInclusion (hX (show p - 1 ≤ p by lia))))) :
    IsIso (((SpectralObject.spectralSequenceMap SpectralObject.coreE₂Cohomological
      (K.filteredSpectralObjectMap Φ hX)).hom (1 + 1) le_rfl).f
        (CochainComplex.homologicalFiltrationBidegreeEquiv (p, q))) := by
  let ψ := K.filteredSpectralObjectMap Φ hX
  let pq' := CochainComplex.homologicalFiltrationBidegreeEquiv (p, q)
  have h0 : ((p - 1 : ℤ) : EInt) = SpectralObject.coreE₂Cohomological.i₀ (1 + 1) pq' := by
    simp [pq']
  have h1 : ((p - 1 : ℤ) : EInt) = SpectralObject.coreE₂Cohomological.i₁ pq' := by simp [pq']
  have h2 : (p : EInt) = SpectralObject.coreE₂Cohomological.i₂ pq' := by simp [pq']
  have h3 : (p : EInt) = SpectralObject.coreE₂Cohomological.i₃ (1 + 1) pq' := by simp [pq']; lia
  let f : ((p - 1 : ℤ) : EInt) ⟶ (p : EInt) := homOfLE (by simp)
  have : IsIso ((ψ.hom (-(p + q))).app (mk₁ f)) :=
    isIso_homₚ_of_eq Φ (neg_neg (p + q)).symm _ hiso
  have := isIso_EMap_id_id ψ f (-(p + q) - 1) (-(p + q)) (-(p + q) + 1) (by lia) rfl
  rw [SpectralObject.spectralSequenceMap_hom, SpectralObject.spectralSequencePageMap_f,
    SpectralObject.spectralSequencePageXMap_eq SpectralObject.coreE₂Cohomological ψ (1 + 1)
      le_rfl pq' ((p - 1 : ℤ) : EInt) ((p - 1 : ℤ) : EInt) (p : EInt) (p : EInt)
      h0 h1 h2 h3 (-(p + q) - 1) (-(p + q)) (-(p + q) + 1)
      (by
        change -(p + q) = pq'.1 + pq'.2
        simp only [pq', CochainComplex.homologicalFiltrationBidegreeEquiv_apply]; lia)
      (by lia) rfl]
  infer_instance

/-- Criterion for `Φ : K ⟶ K'` to induce an isomorphism on page `1` of
`K.filteredHomologicalSpectralSequence hX` at `(p, q)`. -/
lemma isIso_filteredHomologicalSpectralSequenceMap_one_f
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) (p q : ℤ)
    (hiso : IsIso ((Φ.homₚ (p + q)).app (TopPair.ofInclusion (hX (show p - 1 ≤ p by lia))))) :
    IsIso (((K.filteredHomologicalSpectralSequenceMap Φ hX).hom 1 le_rfl).f (p, q)) := by
  have h2 := K.isIso_filteredSpectralSequence_two_f Φ hX p q hiso
  dsimp only [filteredHomologicalSpectralSequenceMap, filteredHomologicalSpectralSequence]
  rw [SpectralSequence.reindexMap_hom_f]
  exact h2

/-- First-page differential `d^1 : E^1_{p, q} ⟶ E^1_{p - 1, q}` identified with the triple
connecting morphism `K.tripleδ (p + q) (p + q - 1)` of `(X_p, X_{p - 1}, X_{p - 2})`. -/
theorem filteredHomologicalSpectralSequence_first_page_d_eq (hX : Monotone X) (p q : ℤ) :
    ((K.filteredHomologicalSpectralSequence hX).page 1).d (p, q) (p - 1, q) =
      (K.filteredHomologicalSpectralSequenceFirstPageXIso hX p q).hom ≫
        (K.tripleδ (p + q) (p + q - 1)).app
          (TopTriple.ofInclusions (hX (show p - 2 ≤ p - 1 by lia))
            (hX (show p - 1 ≤ p by lia))) ≫
        (K.filteredHomologicalSpectralSequenceFirstPageXIso' hX (p - 1) q (p - 2) (p + q - 1)
          (by lia) (by lia)).inv := by
  let S₀ := K.filteredSpectralObject hX
  have hrel : (ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).Rel
      (1 - 2 * p - q, p - 1) (1 - 2 * (p - 1) - q, p - 1 - 1) := by
    simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; lia
  have hd : ((S₀.spectralSequence SpectralObject.coreE₂Cohomological).page (1 + 1)).d
      (1 - 2 * p - q, p - 1) (1 - 2 * (p - 1) - q, p - 1 - 1) = _ :=
    S₀.spectralSequence_first_page_d_eq SpectralObject.coreE₂Cohomological
      (1 - 2 * p - q, p - 1) (1 - 2 * (p - 1) - q, p - 1 - 1) hrel
      ((p - 2 : ℤ) : EInt) ((p - 1 : ℤ) : EInt) (p : EInt) (by simp; lia) (by simp) (by simp)
      (-(p + q)) (-(p + q - 1)) (by simp; lia) (by lia)
  have hX₁ : ((K.filteredHomologicalSpectralSequence hX).page 1).X (p, q) =
      ((S₀.spectralSequence SpectralObject.coreE₂Cohomological).page (1 + 1)).X
        (1 - 2 * p - q, p - 1) := by
    dsimp only [filteredHomologicalSpectralSequence, S₀]
    rw [SpectralSequence.reindex_page_X, CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
  have hX₂ : ((K.filteredHomologicalSpectralSequence hX).page 1).X (p - 1, q) =
      ((S₀.spectralSequence SpectralObject.coreE₂Cohomological).page (1 + 1)).X
        (1 - 2 * (p - 1) - q, p - 1 - 1) := by
    dsimp only [filteredHomologicalSpectralSequence, S₀]
    rw [SpectralSequence.reindex_page_X, CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
  have hre : ((K.filteredHomologicalSpectralSequence hX).page 1).d (p, q) (p - 1, q) =
      eqToHom hX₁ ≫ ((S₀.spectralSequence SpectralObject.coreE₂Cohomological).page (1 + 1)).d
        (1 - 2 * p - q, p - 1) (1 - 2 * (p - 1) - q, p - 1 - 1) ≫ eqToHom hX₂.symm :=
    hom_eq_of_heq hX₁ hX₂ _ _ ((heq_of_eq (SpectralSequence.reindex_page_d 1
      CochainComplex.homologicalFiltrationBidegreeEquiv
      CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff (by lia)
      (S₀.spectralSequence SpectralObject.coreE₂Cohomological) 1 le_rfl (p, q) (p - 1, q))).trans
      (homologicalComplex_d_heq _
        (CochainComplex.homologicalFiltrationBidegreeEquiv_apply (p, q))
        (CochainComplex.homologicalFiltrationBidegreeEquiv_apply (p - 1, q))))
  have he₁ : (K.filteredHomologicalSpectralSequencePageXIso hX 1 (1 + 1) le_rfl rfl p q
      _ _ rfl rfl).hom = eqToHom hX₁ := rfl
  have he₂ : (K.filteredHomologicalSpectralSequencePageXIso hX 1 (1 + 1) le_rfl rfl (p - 1) q
      _ _ rfl rfl).inv = eqToHom hX₂.symm := rfl
  rw [hre, hd, filteredHomologicalSpectralSequenceFirstPageXIso,
    filteredHomologicalSpectralSequenceFirstPageXIso',
    filteredHomologicalSpectralSequenceFirstPageXIso']
  simp only [S₀, Iso.trans_hom, Iso.trans_inv, he₁, he₂, eqToIso.hom, eqToIso.inv, Category.assoc]
  apply congrArg (eqToHom hX₁ ≫ ·); apply congrArg (_ ≫ ·)
  have hδ := (K.filteredSpectralObject_δ hX
    (homOfLE (WithBotTop.coe_le_coe.mpr (show p - 2 ≤ p - 1 by lia)))
    (homOfLE (WithBotTop.coe_le_coe.mpr (show p - 1 ≤ p by lia)))
    (-(p + q)) (-(p + q - 1)) (by lia)).trans
    (tripleδ_congr_deg K (neg_neg (p + q)) (neg_neg (p + q - 1)) _)
  exact (congrArg (· ≫ _) hδ).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- Canonical abutment isomorphism `(K.filteredSpectralObject hX).abutment (-m) ≅ (K.H m).obj Y`. -/
def filteredAbutmentIso (hX : Monotone X) (m : ℤ) :
    (K.filteredSpectralObject hX).abutment (-m) ≅ (K.H m).obj Y :=
  eqToIso (by
      rw [SpectralObject.abutment, filteredSpectralObject_H_obj]
      exact congrArg (fun k ↦ (K.Hₚ k).obj (TopPair.ofInclusion (Set.empty_subset Set.univ)))
        (neg_neg m)) ≪≫
    ((K.Hₚ m).mapIso (topPairInclIsoEmptyUniv Y)).symm ≪≫ ((K.iso m).app Y).symm

/-- Transfer of `IsIso` from the abutment component of `K.filteredSpectralObjectMap Φ hX` at `-m`
to `(Φ.hom m).app Y`. -/
lemma isIso_hom_of_isIso_filteredAbutment
    {K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)} [K'.HasPairSequence]
    (Φ : K ⟶ K') (hX : Monotone X) (m : ℤ)
    (habut : IsIso (((K.filteredSpectralObjectMap Φ hX).hom (-m)).app
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) :
    IsIso ((Φ.hom m).app Y) := by
  have hp : IsIso ((Φ.homₚ m).app (TopPair.ofInclusion (X := Y) (Set.empty_subset Set.univ))) :=
    isIso_homₚ_of_eq Φ (neg_neg m) _ habut
  have hiso_incl : IsIso ((Φ.homₚ m).app (TopPair.ofTopCat Y)) :=
    (isIso_homₚ_of_map Φ (topPairInclIsoEmptyUniv Y).hom m).mpr hp
  have hcomm : (Φ.hom m).app Y ≫ (K'.iso m).hom.app Y =
      (K.iso m).hom.app Y ≫ (Φ.homₚ m).app (TopPair.ofTopCat Y) :=
    (Hom.iso_comm_app Φ m Y).symm
  have : IsIso ((Φ.hom m).app Y ≫ (K'.iso m).hom.app Y) := by rw [hcomm]; infer_instance
  exact IsIso.of_isIso_comp_right ((Φ.hom m).app Y) ((K'.iso m).hom.app Y)

/-- Vanishing of `H^n(⊥ ≤ i)` on `K.filteredSpectralObject hX` whenever `X a = ∅` and `i ≤ a`. -/
lemma isZero_filteredSpectralObject_H_bot_of_le (hX : Monotone X) {a i : ℤ}
    (ha : X a = ∅) (hia : i ≤ a) (n : ℤ) :
    IsZero (((K.filteredSpectralObject hX).H n).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))) := by
  rw [filteredSpectralObject_H_obj]
  have := isIso_ofInclusion_map_of_eq
    (monotone_filteredSetEInt hX (leOfHom (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt)))))
    (Set.eq_empty_of_subset (hX hia) ha).symm
  exact K.isZero_Hₚ_of_isIso_map (-n) _

/-- Vanishing of `H^n(i ≤ ⊤)` on `K.filteredSpectralObject hX` whenever `X b = Set.univ` and
`b ≤ i`. -/
lemma isZero_filteredSpectralObject_H_top_of_le (hX : Monotone X) {b i : ℤ}
    (hb : X b = Set.univ) (hbi : b ≤ i) (n : ℤ) :
    IsZero (((K.filteredSpectralObject hX).H n).obj
      (mk₁ (homOfLE (le_top : (i : EInt) ≤ ⊤)))) := by
  rw [filteredSpectralObject_H_obj]
  have := isIso_ofInclusion_map_of_eq
    (monotone_filteredSetEInt hX (leOfHom (homOfLE (le_top : (i : EInt) ≤ ⊤))))
    (Set.eq_univ_of_subset (hX hbi) hb)
  exact K.isZero_Hₚ_of_isIso_map (-n) _

/-- When `X a = ∅`, the `a`-th piece of the abutment filtration vanishes in every degree. -/
theorem isZero_filteredAbutmentFiltration (hX : Monotone X) {a : ℤ} (ha : X a = ∅) (n : ℤ) :
    IsZero ((K.filteredSpectralObject hX).abutmentFiltration a n) :=
  SpectralObject.isZero_abutmentFiltration _
    (K.isZero_filteredSpectralObject_H_bot_of_le hX ha le_rfl n)

/-- When `X b = Set.univ`, the embedding `F_b ⟶ abutment` is an isomorphism in every degree. -/
theorem isIso_filteredAbutmentFiltrationι (hX : Monotone X) {b : ℤ} (hb : X b = Set.univ)
    (n : ℤ) : IsIso ((K.filteredSpectralObject hX).abutmentFiltrationι b n) :=
  SpectralObject.isIso_abutmentFiltrationι _
    (K.isZero_filteredSpectralObject_H_top_of_le hX hb le_rfl n)

/-- Strong convergence of `K.filteredHomologicalSpectralSequence hX` for a finite filtration
(`X a = ∅` and `X b = Set.univ`). -/
def filteredHomologicalSpectralSequencePageXIsoGradedOfFinite (hX : Monotone X) {a b : ℤ}
    (ha : X a = ∅) (hb : X b = Set.univ) (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hra : p - r ≤ a) (hrb : b ≤ p + r - 1) :
    ((K.filteredHomologicalSpectralSequence hX).page r hr).X (p, q) ≅
      cokernel ((K.filteredSpectralObject hX).abutmentFiltrationMap (p - 1) (-(p + q))) :=
  K.filteredHomologicalSpectralSequencePageXIso hX r (r + 1) hr rfl p q _ _ rfl rfl ≪≫
    (K.filteredSpectralObject hX).spectralSequencePageXIsoEInfty (r + 1) (by lia)
      (1 - 2 * p - q, p - 1) (-(p + q)) (by dsimp; lia)
      (K.isZero_filteredSpectralObject_H_bot_of_le hX ha (by dsimp; lia) _)
      (K.isZero_filteredSpectralObject_H_top_of_le hX hb (by dsimp; lia) _) ≪≫
    (K.filteredSpectralObject hX).EInftyIsoCokernel (p - 1) (-(p + q))

end MorphismLaws
end PairTripleFunctors
end FilteredSpace

/-! ### Disk–sphere dimension shifting in integer degrees -/

section DiskShifting

/-- Map to `TopCat.of PUnit` from any contractible space induces `IsIso` on `K.H i` (`i : ℤ`). -/
lemma isIso_H_to_pUnit_int {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ)) [K.IsHomotopyInvariant]
    {X : TopCat.{w}} [ContractibleSpace X] (π : X ⟶ TopCat.of PUnit.{w + 1}) (i : ℤ) :
    IsIso ((K.H i).map π) := by
  let e : TopCat.of X ≅ X := TopCat.isoOfHomeo (Homeomorph.refl X)
  have hiso := K.isIso_H_pUnit_of_contractibleSpace (e.hom ≫ π) i
  rw [CategoryTheory.Functor.map_comp] at hiso
  exact IsIso.of_isIso_comp_left ((K.H i).map e.hom) ((K.H i).map π)

private lemma isZero_Hₚ_of_contractible_fst_snd {A : Type u} [Category.{v} A] [Abelian A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))
    [K.IsHomotopyInvariant] [K.HasPairSequence]
    (P : TopPair.{w}) [ContractibleSpace P.fst] [ContractibleSpace P.snd] (i : ℤ) :
    IsZero ((K.Hₚ i).obj P) := by
  let π₁ : P.fst ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let π₂ : P.snd ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have hiso : ∀ m : ℤ, IsIso ((K.H m).map P.map) := fun m ↦ by
    have := isIso_H_to_pUnit_int K π₁ m
    have := isIso_H_to_pUnit_int K π₂ m
    exact IsIso.of_isIso_fac_right
      (by rw [← CategoryTheory.Functor.map_comp, show P.map ≫ π₁ = π₂ by ext])
  have := hiso i; have := hiso (i - 1)
  have hf : K.hFstToHₚ i P = 0 := by
    rw [← cancel_epi ((K.H i).map P.map), comp_zero]; exact (K.exact_fst P i).toIsComplex.zero 0
  have hrel : (ComplexShape.down ℤ).Rel i (i - 1) := by change (i - 1) + 1 = i; lia
  have hδ : (K.δ i (i - 1)).app P = 0 := (cancel_mono ((K.H (i - 1)).map P.map)).mp
    (((K.exact_snd P i (i - 1) hrel).toIsComplex.zero 0).trans zero_comp.symm)
  exact ((K.exact_pair P i (i - 1) hrel).exact 0).isZero_X₂ hf hδ

private lemma isIso_tripleδ_of_contractible_total {A : Type u} [Category.{v} A] [Abelian A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))
    [K.IsHomotopyInvariant] [K.HasPairSequence] (T : TopTriple.{w})
    [ContractibleSpace (totalPair.obj T).fst] [ContractibleSpace (totalPair.obj T).snd]
    (i j : ℤ) (hij : j + 1 = i) : IsIso ((K.tripleδ i j).app T) := by
  have : Mono ((K.tripleδ i j).app T) := ((K.exact_triple_outer i j hij T).exact 0).mono_g
    ((isZero_Hₚ_of_contractible_fst_snd K (totalPair.obj T) i).eq_of_src _ _)
  have : Epi ((K.tripleδ i j).app T) := ((K.exact_triple_inner i j hij T).exact 0).epi_f
    ((isZero_Hₚ_of_contractible_fst_snd K (totalPair.obj T) j).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private def diskOneNegPt : TopCat.diskBoundary.{w} 1 :=
  ULift.up ⟨EuclideanSpace.single 0 (-1), by simp⟩

private def diskOnePosPt : TopCat.diskBoundary.{w} 1 :=
  ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩

private lemma diskBoundary_one_cases (s : TopCat.diskBoundary.{w} 1) :
    s = diskOnePosPt ∨ s = diskOneNegPt := by
  rcases sq_eq_one_iff.mp (TauCeti.sq_diskBoundary_one_eq_one s) with hs | hs
  · exact Or.inl (TauCeti.diskBoundary_one_ext (by simpa [diskOnePosPt] using hs))
  · exact Or.inr (TauCeti.diskBoundary_one_ext (by simpa [diskOneNegPt] using hs))

private lemma diskOnePosPt_ne_negPt : diskOnePosPt.{w} ≠ diskOneNegPt.{w} := fun h ↦ by
  have h0 := congrArg (fun p : TopCat.diskBoundary.{w} 1 ↦ (p.down.1 : EuclideanSpace ℝ _) 0) h
  simp [diskOnePosPt, diskOneNegPt] at h0; linarith

private lemma compl_diskOnePosPt :
    ({diskOnePosPt.{w}} : Set (TopCat.diskBoundary.{w} 1))ᶜ = {diskOneNegPt.{w}} := by
  ext s; rcases diskBoundary_one_cases s with rfl | rfl <;>
    simp [diskOnePosPt_ne_negPt, diskOnePosPt_ne_negPt.symm]

private def diskOneTriple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.disk.{w} 1)
    (A := Set.range (TopCat.diskBoundaryInclusion.{w} 1))
    (B := {TopCat.diskBoundaryInclusion.{w} 1 diskOneNegPt})
    (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)

private def diskBoundaryPairOneIsoOuter :
    TauCeti.diskBoundaryPair.{w} 1 ≅ outerPair.obj diskOneTriple.{w} := by
  let f : TauCeti.diskBoundaryPair.{w} 1 ⟶ outerPair.obj diskOneTriple.{w} :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun s ↦ ⟨TopCat.diskBoundaryInclusion 1 s, ⟨s, rfl⟩⟩,
      (TopCat.diskBoundaryInclusion 1).hom.continuous.subtype_mk _⟩) (by ext; rfl)
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso (𝟙 _))
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd f (fun ⟨_, ⟨s, rfl⟩⟩ ↦ ⟨s, rfl⟩)
  exact asIso f

private def diskBoundaryOneSingletonIsoInner :
    TopPair.ofSubset (X := TopCat.diskBoundary.{w} 1) {diskOneNegPt.{w}} ≅
      innerPair.obj diskOneTriple.{w} := by
  let eTop : TopCat.diskBoundary.{w} 1 ≅
      TopCat.of ↥(Set.range (TopCat.diskBoundaryInclusion.{w} 1)) :=
    TopCat.isoOfHomeo
      (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion.{w} 1).isEmbedding.toHomeomorph
  let f : TopPair.ofSubset (X := TopCat.diskBoundary.{w} 1) {diskOneNegPt.{w}} ⟶
      innerPair.obj diskOneTriple.{w} :=
    TopPair.ofHom eTop.hom
      (TopCat.ofHom ⟨fun s ↦ ⟨TopCat.diskBoundaryInclusion 1 s.1, congrArg _ s.2⟩,
        ((TopCat.diskBoundaryInclusion 1).hom.continuous.comp
          continuous_subtype_val).subtype_mk _⟩)
      (by ext; rfl)
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso eTop.hom)
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd f
    (fun ⟨_, rfl⟩ ↦ ⟨⟨diskOneNegPt, rfl⟩, rfl⟩)
  exact asIso f

private instance instIsExcisiveDiskOneExcision :
    TopPair.IsExcisive (TopPair.excisionMap (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}) := by
  have hpos : IsOpen ({diskOnePosPt.{w}} : Set (TopCat.diskBoundary.{w} 1)) := by
    rw [← compl_compl {diskOnePosPt.{w}}, compl_diskOnePosPt]
    exact isClosed_singleton.isOpen_compl
  have hneg : IsOpen ({diskOneNegPt.{w}} : Set (TopCat.diskBoundary.{w} 1)) := by
    rw [← compl_diskOnePosPt]; exact isClosed_singleton.isOpen_compl
  refine TopPair.isExcisive_excisionMap _ _ ?_
  rw [hpos.interior_eq, hneg.interior_eq]
  ext s; simp only [mem_union, mem_singleton_iff, mem_univ, iff_true]
  exact diskBoundary_one_cases s

private instance instIsEmptyDiskOneInterSnd :
    IsEmpty (TopPair.interPair (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}).snd :=
  ⟨fun ⟨⟨_, hx₁⟩, hx₂⟩ ↦ diskOnePosPt_ne_negPt (hx₁.symm.trans hx₂)⟩

private instance instContractibleDiskOneInterFst :
    ContractibleSpace (TopPair.interPair (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}).fst :=
  have : Subsingleton (TopPair.interPair (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}).fst :=
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  have : Nonempty (TopPair.interPair (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}).fst := ⟨⟨diskOnePosPt, rfl⟩⟩
  inferInstance

private instance instContractibleDiskOneTotalSnd :
    ContractibleSpace (totalPair.obj diskOneTriple.{w}).snd :=
  have : Subsingleton (totalPair.obj diskOneTriple.{w}).snd :=
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  have : Nonempty (totalPair.obj diskOneTriple.{w}).snd := ⟨⟨_, rfl⟩⟩
  inferInstance

private def diskSuccSphereTriple (m : ℕ) : TopTriple.{w} :=
  let Q := TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1)
  TopTriple.of Q.map
    ((TauCeti.sphereCWSkeletonFstIso m).hom ≫ TopCat.diskBoundaryInclusion (m + 2))
    Q.isEmbedding_map
    ((TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion (m + 2)).isEmbedding.comp
      (TopCat.homeoOfIso (TauCeti.sphereCWSkeletonFstIso m)).isEmbedding)

private instance instContractibleDiskSuccTotalSnd (m : ℕ) :
    ContractibleSpace (totalPair.obj (diskSuccSphereTriple.{w} m)).snd :=
  have : Subsingleton (totalPair.obj (diskSuccSphereTriple.{w} m)).snd :=
    TauCeti.instSubsingletonSphereCWSkeletonSnd.{w} m
  have : Nonempty (totalPair.obj (diskSuccSphereTriple.{w} m)).snd :=
    TauCeti.instNonemptySphereCWSkeletonSnd.{w} m
  inferInstance

private def diskBoundaryPairSuccSuccIsoOuter (m : ℕ) :
    TauCeti.diskBoundaryPair.{w} (m + 2) ≅ outerPair.obj (diskSuccSphereTriple.{w} m) := by
  let f : outerPair.obj (diskSuccSphereTriple.{w} m) ⟶ TauCeti.diskBoundaryPair.{w} (m + 2) :=
    TopPair.ofHom (𝟙 _) (TauCeti.sphereCWSkeletonFstIso m).hom (by ext; rfl)
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso (𝟙 _))
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd f
    (TopCat.homeoOfIso (TauCeti.sphereCWSkeletonFstIso m)).surjective
  exact (asIso f).symm

private def diskSuccInnerIsoSkeletonPair (m : ℕ) :
    innerPair.obj (diskSuccSphereTriple.{w} m) ≅
      TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1) where
  hom := TopPair.ofHom (𝟙 _) (𝟙 _) (by ext; rfl)
  inv := TopPair.ofHom (𝟙 _) (𝟙 _) (by ext; rfl)

/-- Disk–sphere dimension shifting for `ℤ`-graded extraordinary homology:
`K_{q + d}(D^d, S^{d - 1}) ≅ K_q(pt)` for every `d : ℕ` and `q : ℤ`. -/
def HₚDiskBoundaryPairIsoInt {A : Type u} [Category.{v} A] [Abelian A]
    (K : HomologyPretheory.{w} A (ComplexShape.down ℤ))
    [K.IsHomotopyInvariant] [K.HasExcisionIso] [K.HasPairSequence] :
    (d : ℕ) → (q : ℤ) →
      (K.Hₚ (q + d)).obj (TauCeti.diskBoundaryPair.{w} d) ≅
        (K.H q).obj (TopCat.of PUnit.{w + 1})
  | 0, q =>
    eqToIso (congrArg (fun k ↦ (K.Hₚ k).obj (TauCeti.diskBoundaryPair.{w} 0)) (Int.add_zero q)) ≪≫
      (K.HₚIsoOfIsEmpty q (TauCeti.diskBoundaryPair.{w} 0)).symm ≪≫
      K.isoPUnitOfContractibleSpace (TopCat.disk.{w} 0) q
  | 1, q => by
    have : ContractibleSpace (totalPair.obj diskOneTriple.{w}).fst :=
      TauCeti.TopCat.contractibleSpace_disk 1
    have := isIso_tripleδ_of_contractible_total K diskOneTriple (q + 1) q rfl
    let gExc := TopPair.excisionMap (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}
    have := K.isIso_of_isExcisive gExc q
    exact eqToIso (congrArg (fun k ↦ (K.Hₚ k).obj (TauCeti.diskBoundaryPair.{w} 1)) (by simp)) ≪≫
      (K.Hₚ (q + 1)).mapIso diskBoundaryPairOneIsoOuter ≪≫
      asIso ((K.tripleδ (q + 1) q).app diskOneTriple) ≪≫
      ((K.Hₚ q).mapIso diskBoundaryOneSingletonIsoInner).symm ≪≫
      (asIso ((K.Hₚ q).map gExc)).symm ≪≫
      (K.HₚIsoOfIsEmpty q _).symm ≪≫
      K.isoPUnitOfContractibleSpace ↥({diskOnePosPt.{w}} : Set (TopCat.diskBoundary.{w} 1)) q
  | m + 2, q => by
    let n : ℤ := q + (m + 1 : ℕ)
    have : ContractibleSpace (totalPair.obj (diskSuccSphereTriple.{w} m)).fst :=
      TauCeti.TopCat.contractibleSpace_disk (m + 2)
    have := isIso_tripleδ_of_contractible_total K (diskSuccSphereTriple m) (n + 1) n rfl
    have := TauCeti.isIso_Hₚ_map_characteristicPairMap (TauCeti.sphereCWSet.{w} m) K (m + 1) n
    exact eqToIso (congrArg (fun k ↦ (K.Hₚ k).obj (TauCeti.diskBoundaryPair.{w} (m + 2)))
        (show q + ((m + 2 : ℕ) : ℤ) = n + 1 by dsimp [n]; lia)) ≪≫
      (K.Hₚ (n + 1)).mapIso (diskBoundaryPairSuccSuccIsoOuter m) ≪≫
      asIso ((K.tripleδ (n + 1) n).app (diskSuccSphereTriple m)) ≪≫
      (K.Hₚ n).mapIso (diskSuccInnerIsoSkeletonPair m) ≪≫
      (asIso ((K.Hₚ n).map
        (TauCeti.characteristicPairMap (TauCeti.sphereCWSet.{w} m) (m + 1)))).symm ≪≫
      (K.Hₚ n).mapIso (TauCeti.sigmaDiskPairIsoSigma _ (m + 1)) ≪≫
      ((K.Hₚ n).mapIso
        (TauCeti.sigmaUniquePairIso _ (TauCeti.diskBoundaryPair.{w} (m + 1)))).symm ≪≫
      HₚDiskBoundaryPairIsoInt K (m + 1) q

private lemma isIso_hom_of_contractibleSpace_int {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    {K K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K.IsHomotopyInvariant] [K'.IsHomotopyInvariant]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1})))
    (X : TopCat.{w}) [ContractibleSpace X] (q : ℤ) : IsIso ((Φ.hom q).app X) := by
  let π : X ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have := isIso_H_to_pUnit_int K π q; have := isIso_H_to_pUnit_int K' π q; have := hpt q
  exact IsIso.of_isIso_fac_right ((Φ.hom q).naturality π).symm

/-- Comparison on Euclidean disk–boundary pairs `(D^d, S^{d - 1})`: if `Φ : K ⟶ K'` induces an
isomorphism on `PUnit` in every integer degree, then `(Φ.homₚ q).app (diskBoundaryPair d)` is an
isomorphism for all `d : ℕ` and `q : ℤ`. -/
theorem isIso_homₚ_diskBoundaryPair_of_isIso_pUnit {A : Type u} [Category.{v} A] [Abelian A]
    {K K' : HomologyPretheory.{w} A (ComplexShape.down ℤ)}
    [K.IsHomotopyInvariant] [K.HasExcisionIso] [K.HasPairSequence]
    [K'.IsHomotopyInvariant] [K'.HasExcisionIso] [K'.HasPairSequence]
    (Φ : K ⟶ K') (hpt : ∀ q : ℤ, IsIso ((Φ.hom q).app (TopCat.of PUnit.{w + 1}))) :
    ∀ (d : ℕ) (q : ℤ), IsIso ((Φ.homₚ q).app (TauCeti.diskBoundaryPair.{w} d))
  | 0, q =>
    (isIso_homₚ_iff_isIso_hom_of_isEmpty Φ (TauCeti.diskBoundaryPair.{w} 0) q).mpr
      (isIso_hom_of_contractibleSpace_int Φ hpt (TopCat.disk.{w} 0) q)
  | 1, q => by
    let gExc := TopPair.excisionMap (X := TopCat.diskBoundary.{w} 1)
      {diskOnePosPt.{w}} {diskOneNegPt.{w}}
    have : ContractibleSpace (totalPair.obj diskOneTriple.{w}).fst :=
      TauCeti.TopCat.contractibleSpace_disk 1
    have := isIso_tripleδ_of_contractible_total K diskOneTriple q (q - 1) (by lia)
    have := isIso_tripleδ_of_contractible_total K' diskOneTriple q (q - 1) (by lia)
    have := K.isIso_of_isExcisive gExc (q - 1); have := K'.isIso_of_isExcisive gExc (q - 1)
    have : IsIso ((Φ.homₚ (q - 1)).app (innerPair.obj diskOneTriple)) :=
      (isIso_homₚ_of_map Φ diskBoundaryOneSingletonIsoInner.hom (q - 1)).mp
        ((isIso_homₚ_of_map Φ gExc (q - 1)).mp
          ((isIso_homₚ_iff_isIso_hom_of_isEmpty Φ _ (q - 1)).mpr
            (isIso_hom_of_contractibleSpace_int Φ hpt _ (q - 1))))
    have : IsIso ((Φ.homₚ q).app (outerPair.obj diskOneTriple)) :=
      IsIso.of_isIso_fac_right (Hom.tripleδ_comm K Φ q (q - 1) diskOneTriple).symm
    exact (isIso_homₚ_of_map Φ diskBoundaryPairOneIsoOuter.hom q).mpr inferInstance
  | m + 2, q => by
    have := isIso_homₚ_diskBoundaryPair_of_isIso_pUnit Φ hpt (m + 1) (q - 1)
    have : ContractibleSpace (totalPair.obj (diskSuccSphereTriple.{w} m)).fst :=
      TauCeti.TopCat.contractibleSpace_disk (m + 2)
    have := isIso_tripleδ_of_contractible_total K (diskSuccSphereTriple m) q (q - 1) (by lia)
    have := isIso_tripleδ_of_contractible_total K' (diskSuccSphereTriple m) q (q - 1) (by lia)
    have := TauCeti.isIso_Hₚ_map_characteristicPairMap (TauCeti.sphereCWSet.{w} m) K (m + 1) (q - 1)
    have := TauCeti.isIso_Hₚ_map_characteristicPairMap
      (TauCeti.sphereCWSet.{w} m) K' (m + 1) (q - 1)
    have : IsIso ((Φ.homₚ (q - 1)).app (innerPair.obj (diskSuccSphereTriple m))) :=
      (isIso_homₚ_of_map Φ (diskSuccInnerIsoSkeletonPair m).hom (q - 1)).mpr
        ((isIso_homₚ_of_map Φ
          (TauCeti.characteristicPairMap (TauCeti.sphereCWSet.{w} m) (m + 1)) (q - 1)).mp
          ((isIso_homₚ_of_map Φ (TauCeti.sigmaDiskPairIsoSigma _ (m + 1)).hom (q - 1)).mpr
            ((isIso_homₚ_of_map Φ (TauCeti.sigmaUniquePairIso _ _).hom (q - 1)).mp inferInstance)))
    have : IsIso ((Φ.homₚ q).app (outerPair.obj (diskSuccSphereTriple m))) :=
      IsIso.of_isIso_fac_right (Hom.tripleδ_comm K Φ q (q - 1) (diskSuccSphereTriple m)).symm
    exact (isIso_homₚ_of_map Φ (diskBoundaryPairSuccSuccIsoOuter m).hom q).mpr inferInstance

end DiskShifting
end HomologyPretheory
end TopPair
