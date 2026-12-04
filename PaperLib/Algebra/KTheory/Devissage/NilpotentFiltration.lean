module

public import PaperLib.Algebra.KTheory.Devissage.Core
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RingEquiv
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Nilpotent Filtrations and Quillen's Dévissage Theorem

Given an abelian category `C` and an object property `P : ObjectProperty C` containing zero objects
and closed under binary products, subobjects, and quotients in `C` (crucially *without* requiring
closure under extensions in `C`), `P.FullSubcategory` inherits an abelian category structure whose
inclusion `P.ι : P.FullSubcategory ⥤ C` is additive and exact. When every object of an essentially
small abelian category `C` admits a finite `P`-filtration, Quillen's dévissage theorem on `K₀`
(Quillen 1973, §5, Theorem 4 and Corollary 1; Srinivas 1996, Ch. 4; Weibel 2013, Ch. II, Theorem
6.3 and Corollary 6.3.1, and Ch. V, Theorem 4.1) asserts that `P.ι` induces an isomorphism of
Grothendieck groups `K₀(P) ≃+ K₀(C)`. Specializing to finitely generated modules over a left
Noetherian ring `R` modulo a nilpotent two-sided ideal `I` yields the nilpotent invariance
isomorphism `G₀(R ⧸ I) ≃+ G₀(R)`.

## Main declarations

* `abelianOfAbelianSubcat`: abelian category structure on `P.FullSubcategory` when `P` contains
  zero objects and is closed under binary products, subobjects, and quotients in `C`.
* `devissageSubcatExactStructure`: canonical Quillen exact structure on `P.FullSubcategory` whose
  conflations are ambient short exact sequences with terms in `P`, with induced homomorphism
  `devissageExactK0Map : ExactK0 (devissageSubcatExactStructure P) →+ AbelianK0 C`.
* `FiltrationChain`: explicit inductive mono-chain presentation of finite `P`-filtrations with
  `FiltrationChain.length`, `FiltrationChain.gradedSum`, realization equivalence
  `hasFiniteSubcatFiltration_iff_nonempty_filtrationChain`, telescoping `gradedSum_eq_of_prop`,
  short-exact restriction/projection `exists_gradedSum_eq_add_of_shortExact`, and chain invariance
  `FiltrationChain.gradedSum_eq`.
* `devissageExactK0Equiv`: Quillen's categorical dévissage isomorphism
  `ExactK0 (devissageSubcatExactStructure P) ≃+ AbelianK0 C` when every object of `C` admits a
  finite `P`-filtration, with inverse `devissageInverse`.
* `annihilatedFGModules` and `annihilatedFGModulesEquiv`: the abelian full subcategory of
  `FGModuleCat R` annihilated by a two-sided ideal `I`, equivalent to `FGModuleCat (R ⧸ I)`.
* `iadicSubmodule` and `hasFiniteSubcatFiltration_annihilatedFGModules`: descending `I`-adic
  filtration `(I ^ k) • ⊤` witnessing finite `I`-annihilated filtrations when `IsNilpotent I`.
* `nilpotentIdealG0Equiv`: nilpotent ideal dévissage isomorphism
  `ExactK0 (TauCeti.finiteModulesExactStructure (R ⧸ I)) ≃+
    ExactK0 (TauCeti.finiteModulesExactStructure R)` over a left Noetherian ring `R`.
* `zmod4TwoIdeal`, `not_isClosedUnderExtensions_annihilatedFGModules_zmod4`,
  `zmod4G0EquivZMod2`, `zmod4G0EquivInt`, `nontrivial_zmod4G0`, and `zmod4G0EquivInt_regular`:
  concrete non-extension-closed witness on `ZMod 4` modulo `(2)` proving
  `G₀(ZMod 4) ≃+ G₀(ZMod 2) ≃+ ℤ` with `[ZMod 4] ↦ 2`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.NilpotentFiltration

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.KTheory

universe w v u

/-! ### Part A: Abelian Full Subcategories and Quillen's Categorical Dévissage Theorem -/

section CategoricalDevissage

variable {C : Type u} [Category.{v} C] [Abelian C]

omit [Abelian C] in
/-- When `C` is essentially small, every full subcategory `P.FullSubcategory` is essentially small
along the fully faithful inclusion `P.ι` (`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem essentiallySmall_fullSubcategory (P : ObjectProperty C) [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} P.FullSubcategory :=
  essentiallySmall_of_fully_faithful P.ι

attribute [local instance] essentiallySmall_fullSubcategory

/-- **Abelian full subcategory structure** (`\label{def:abelian-subcat-and-filtration-chain}`):
if `P : ObjectProperty C` contains zero objects and is closed under binary products, subobjects,
and quotients in an abelian category `C`, then `P.FullSubcategory` is an abelian category in its
own right without requiring `P` to be closed under extensions in `C`. -/
@[expose, instance_reducible]
def abelianOfAbelianSubcat (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] : Abelian P.FullSubcategory := by
  have : P.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  infer_instance

/-- The inclusion `P.ι : P.FullSubcategory ⥤ C` of an abelian full subcategory preserves finite
limits (`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem preservesFiniteLimits_subcat_ι (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] : PreservesFiniteLimits P.ι := by
  let _ : Abelian P.FullSubcategory := abelianOfAbelianSubcat P
  have := fun ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y) => P.preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion `P.ι : P.FullSubcategory ⥤ C` of an abelian full subcategory preserves finite
colimits (`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem preservesFiniteColimits_subcat_ι (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] : PreservesFiniteColimits P.ι := by
  let _ : Abelian P.FullSubcategory := abelianOfAbelianSubcat P
  have := fun ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y) => P.preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

/-- **Canonical Quillen exact structure on an abelian full subcategory**
(`\label{def:abelian-subcat-and-filtration-chain}`): its conflations are short exact sequences in
`P.FullSubcategory`, equivalently ambient short exact sequences in `C` with all three terms in `P`.
-/
@[expose]
def devissageSubcatExactStructure (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] : TauCeti.ExactStructure P.FullSubcategory :=
  let _ : Abelian P.FullSubcategory := abelianOfAbelianSubcat P
  TauCeti.ExactStructure.abelian P.FullSubcategory

/-- A short complex in `P.FullSubcategory` is a conflation of `devissageSubcatExactStructure P`
if and only if its image in `C` is short exact (`\label{lem:abelian-subcat-exact-and-chain-iff}`).
-/
@[simp]
theorem devissageSubcatExactStructure_conflation_iff (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (S : ShortComplex P.FullSubcategory) :
    (devissageSubcatExactStructure P).Conflation S ↔ (S.map P.ι).ShortExact := by
  let _ : Abelian P.FullSubcategory := abelianOfAbelianSubcat P
  have _ : PreservesFiniteLimits P.ι := preservesFiniteLimits_subcat_ι P
  have _ : PreservesFiniteColimits P.ι := preservesFiniteColimits_subcat_ι P
  rw [devissageSubcatExactStructure, TauCeti.ExactStructure.abelian_conflation]
  exact (CategoryTheory.ShortExact.shortExact_map_iff P.ι).symm

/-- The inclusion functor `P.ι : P.FullSubcategory ⥤ C` is conflation-exact from
`devissageSubcatExactStructure P` to `TauCeti.ExactStructure.abelian C`
(`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem isConflationExact_devissageSubcat_ι (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] :
    (devissageSubcatExactStructure P).IsConflationExact
      (TauCeti.ExactStructure.abelian C) P.ι where
  map_conflation {S} hS := by
    rw [devissageSubcatExactStructure_conflation_iff] at hS
    exact (TauCeti.ExactStructure.abelian_conflation (S.map P.ι)).mpr hS

/-- Canonical Grothendieck group homomorphism `(ι_P)_* : K₀(E_P) →+ K₀(C)` induced by the exact
inclusion `P.ι : P.FullSubcategory ⥤ C` (`\label{def:abelian-subcat-and-filtration-chain}`). -/
@[expose]
def devissageExactK0Map (P : ObjectProperty C) [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] :
    TauCeti.ExactK0.{w} (devissageSubcatExactStructure P) →+ TauCeti.AbelianK0.{w} C :=
  (TauCeti.AbelianK0.toExactK0 C).symm.toAddMonoidHom.comp
    (TauCeti.ExactK0.map P.ι (isConflationExact_devissageSubcat_ι P))

/-- Evaluating `devissageExactK0Map P` on an object class `[X]_P` gives `[X.obj]` in `AbelianK0 C`.
-/
@[simp]
theorem devissageExactK0Map_of (P : ObjectProperty C) [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (X : P.FullSubcategory) :
    devissageExactK0Map P (TauCeti.ExactK0.of X) = TauCeti.AbelianK0.of X.obj := by
  simp [devissageExactK0Map]

/-- **Explicit `P`-filtration chain** on an object `X : C`
(`\label{def:abelian-subcat-and-filtration-chain}`), presenting a finite tower of monomorphisms
`0 ≃ F₀ ↣ F₁ ↣ ⋯ ↣ Fₙ = X` whose successive quotients satisfy `P`. -/
inductive FiltrationChain (P : ObjectProperty C) : C → Type (max u v)
  | zero {X : C} (hX : IsZero X) : FiltrationChain P X
  | snoc {F' X Q : C} (prev : FiltrationChain P F') (i : F' ⟶ X) (q : X ⟶ Q)
      (w : i ≫ q = 0) (exact : (ShortComplex.mk i q w).ShortExact)
      (prop_quot : P Q) : FiltrationChain P X

namespace FiltrationChain

/-- Number of filtration steps in an explicit `P`-filtration chain
(`\label{def:abelian-subcat-and-filtration-chain}`). -/
def length {P : ObjectProperty C} : ∀ {X : C}, FiltrationChain P X → ℕ
  | _, .zero _ => 0
  | _, .snoc prev _ _ _ _ _ => prev.length + 1

@[simp]
theorem length_zero {P : ObjectProperty C} {X : C} (hX : IsZero X) :
    (zero (P := P) hX).length = 0 := by
  rfl

@[simp]
theorem length_snoc {P : ObjectProperty C} {F' X Q : C} (prev : FiltrationChain P F')
    (i : F' ⟶ X) (q : X ⟶ Q) (w : i ≫ q = 0) (exact : (ShortComplex.mk i q w).ShortExact)
    (hQ : P Q) :
    (snoc prev i q w exact hQ).length = prev.length + 1 := by
  rfl

/-- Length-`1` filtration chain on an object `X` already satisfying `P`. -/
def ofProp {P : ObjectProperty C} {X : C} (hX : P X) : FiltrationChain P X :=
  snoc (zero (isZero_zero C)) (0 : (0 : C) ⟶ X) (𝟙 X) (zero_comp)
    (ShortComplex.Splitting.ofIsZeroOfIsIso
      (S := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) zero_comp)
      (isZero_zero C) inferInstance).shortExact
    hX

@[simp]
theorem length_ofProp {P : ObjectProperty C} {X : C} (hX : P X) :
    (ofProp hX).length = 1 := by
  rfl

/-- Transport an explicit `P`-filtration chain along an isomorphism `e : X ≅ Y` in `C`. -/
def ofIso {P : ObjectProperty C} :
    ∀ {X Y : C}, (X ≅ Y) → FiltrationChain P X → FiltrationChain P Y
  | _, _, e, .zero hX => .zero (hX.of_iso e.symm)
  | _, _, e, .snoc prev i q w hex hQ =>
      have hw' : (i ≫ e.hom) ≫ e.inv ≫ q = 0 := by
        rw [Category.assoc, e.hom_inv_id_assoc, w]
      have hex' : (ShortComplex.mk (i ≫ e.hom) (e.inv ≫ q) hw').ShortExact :=
        ShortComplex.shortExact_of_iso
          (ShortComplex.isoMk (S₁ := ShortComplex.mk i q w)
            (S₂ := ShortComplex.mk (i ≫ e.hom) (e.inv ≫ q) hw')
            (Iso.refl _) e (Iso.refl _) (by simp) (by simp)) hex
      .snoc prev (i ≫ e.hom) (e.inv ≫ q) hw' hex' hQ

@[simp]
theorem length_ofIso {P : ObjectProperty C} {X Y : C} (e : X ≅ Y) (c : FiltrationChain P X) :
    (c.ofIso e).length = c.length := by
  cases c with
  | zero => rfl
  | snoc => rfl

/-- Concatenate two `P`-filtration chains along a short exact sequence `0 → X₁ → X₂ → X₃ → 0`. -/
def appendShortExact {P : ObjectProperty C} :
    ∀ {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact →
      FiltrationChain P X₁ → FiltrationChain P X₃ → FiltrationChain P X₂
  | _, _, _, f, _, _, hS, c₁, .zero hZero =>
      have hf : IsIso f := (hS.isIso_f_iff).mpr hZero
      c₁.ofIso (@asIso _ _ _ _ f hf)
  | _, _, _, f, g, w, hS, c₁, .snoc prev₃ i₃ q₃ w₃ hex₃ hQ₃ =>
      have sq : IsPullback (pullback.fst g i₃) (pullback.snd g i₃) g i₃ :=
        IsPullback.of_hasPullback g i₃
      have hconf₁ : (TauCeti.ExactStructure.abelian C).Conflation
          (ShortComplex.mk i₃ q₃ w₃) :=
        (TauCeti.ExactStructure.abelian_conflation _).mpr hex₃
      have hconf₂ : (TauCeti.ExactStructure.abelian C).Conflation
          (ShortComplex.mk f g w) :=
        (TauCeti.ExactStructure.abelian_conflation _).mpr hS
      have hpull : (ShortComplex.mk (pullback.fst g i₃) (g ≫ q₃)
          (by rw [← Category.assoc, sq.w, Category.assoc, w₃, comp_zero])).ShortExact :=
        (TauCeti.ExactStructure.abelian_conflation _).mp
          ((TauCeti.ExactStructure.abelian C).conflation_comp_of_isPullback hconf₁ hconf₂ sq)
      have hbase : (ShortComplex.mk
          (TauCeti.baseChangeι (ShortComplex.mk f g w) sq) (pullback.snd g i₃)
          (TauCeti.baseChangeι_snd (ShortComplex.mk f g w) sq)).ShortExact := by
        have hb := (TauCeti.ExactStructure.abelian C).conflation_baseChange hconf₂ sq
        rw [TauCeti.baseChange_def] at hb
        exact (TauCeti.ExactStructure.abelian_conflation _).mp hb
      .snoc (appendShortExact _ hbase c₁ prev₃) (pullback.fst g i₃) (g ≫ q₃) _ hpull hQ₃

/-- Every explicit `P`-filtration chain witnesses `HasFiniteSubcatFiltration P X`
(`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem hasFiniteSubcatFiltration {P : ObjectProperty C} {X : C}
    (c : FiltrationChain P X) : HasFiniteSubcatFiltration P X := by
  induction c with
  | zero hX => exact HasFiniteSubcatFiltration.of_isZero hX
  | snoc _ _ _ _ hex hQ ih =>
      exact HasFiniteSubcatFiltration.of_shortExact hex ih (.of_prop hQ)

/-- **Graded class sum** `σ(F_•) ∈ K₀(E_P)` of an explicit `P`-filtration chain
(`\label{def:abelian-subcat-and-filtration-chain}`). -/
def gradedSum {P : ObjectProperty C} [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] :
    ∀ {X : C}, FiltrationChain P X → TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)
  | _, .zero _ => 0
  | _, .snoc prev _ _ _ _ hQ => prev.gradedSum + TauCeti.ExactK0.of ⟨_, hQ⟩

@[simp]
theorem gradedSum_zero {P : ObjectProperty C} [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (hX : IsZero X) :
    (zero (P := P) hX).gradedSum =
      (0 : TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) := by
  rfl

@[simp]
theorem gradedSum_snoc {P : ObjectProperty C} [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {F' X Q : C} (prev : FiltrationChain P F')
    (i : F' ⟶ X) (q : X ⟶ Q) (w : i ≫ q = 0) (exact : (ShortComplex.mk i q w).ShortExact)
    (hQ : P Q) :
    (snoc prev i q w exact hQ).gradedSum =
      prev.gradedSum +
        (TauCeti.ExactK0.of ⟨Q, hQ⟩ :
          TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) := by
  rfl

@[simp]
theorem gradedSum_ofProp {P : ObjectProperty C} [EssentiallySmall.{w} C] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (hX : P X) :
    (ofProp hX).gradedSum =
      (TauCeti.ExactK0.of ⟨X, hX⟩ :
        TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) := by
  simp [ofProp]

/-- Mapping the graded class sum of a `P`-filtration chain on `X` along `devissageExactK0Map P`
recovers `[X]` in `AbelianK0 C` (`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem devissageExactK0Map_gradedSum {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (c : FiltrationChain P X) :
    devissageExactK0Map P c.gradedSum = TauCeti.AbelianK0.of X := by
  induction c with
  | zero hX =>
      rw [gradedSum_zero, map_zero, TauCeti.AbelianK0.of_eq_zero_of_isZero hX]
  | snoc _ i q w hex _ ih =>
      rw [gradedSum_snoc, map_add, ih, devissageExactK0Map_of]
      exact (TauCeti.AbelianK0.of_eq_add_of_shortExact w hex).symm

/-- **Telescoping inside `P`** (`\label{lem:abelian-subcat-exact-and-chain-iff}`): if `X` already
satisfies `P`, then every `P`-filtration chain on `X` has graded class sum `[X]_P` in `K₀(E_P)`. -/
theorem gradedSum_eq_of_prop {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (c : FiltrationChain P X) (hX : P X) :
    c.gradedSum =
      (TauCeti.ExactK0.of ⟨X, hX⟩ :
        TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) := by
  induction c with
  | zero hZero =>
      rw [gradedSum_zero]
      have hzP : IsZero (⟨_, hX⟩ : P.FullSubcategory) :=
        IsZero.of_full_of_faithful_of_isZero P.ι ⟨_, hX⟩ hZero
      exact (TauCeti.ExactK0.of_eq_zero_of_isZero hzP).symm
  | snoc _ i q w hex hQ ih =>
      have hmono : Mono i := hex.mono_f
      have hF' : P _ := P.prop_of_mono i hX
      rw [gradedSum_snoc, ih hF']
      let iP : (⟨_, hF'⟩ : P.FullSubcategory) ⟶ ⟨_, hX⟩ := ObjectProperty.homMk i
      let qP : (⟨_, hX⟩ : P.FullSubcategory) ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk q
      have hwP : iP ≫ qP = 0 := ObjectProperty.hom_ext _ w
      have hconf : (devissageSubcatExactStructure P).Conflation
          (ShortComplex.mk iP qP hwP) := by
        rw [devissageSubcatExactStructure_conflation_iff]
        exact hex
      exact (TauCeti.ExactK0.of_eq_add_of_conflation hwP hconf).symm

/-- Auxiliary kernel fork limit for the zero morphism into the source of a monomorphism. -/
private def isLimitZeroKernelForkOfMono {M N : C} (m : M ⟶ N) [Mono m] :
    IsLimit (KernelFork.ofι (0 : (0 : C) ⟶ M) (zero_comp : (0 : (0 : C) ⟶ M) ≫ m = 0)) :=
  KernelFork.IsLimit.ofι _ _
    (fun _ _ => 0)
    (fun _ hk => by
      rw [zero_comp]
      exact ((cancel_mono m).mp (by simpa using hk)).symm)
    (fun _ _ b _ => IsZero.eq_of_tgt (isZero_zero C) b 0)

/-- Auxiliary pullback–image diagram lemma: given short exact sequences `0 → A →[u] X →[p] B → 0`
and `0 → F' →[i] X →[q] Q → 0`, intersecting `A` with `F'` via `A' = pullback u i` and projecting
`F'` to `B` via `B' = Abelian.image (i ≫ p)` yields a short exact sequence
`0 → A' → F' → B' → 0` and a short exact sequence of graded quotients
`0 → cokernel u' → Q → cokernel iB → 0`. -/
private theorem pullback_image_quotient_shortExact
    {A X B F' Q : C} {u : A ⟶ X} {p : X ⟶ B} {hup : u ≫ p = 0}
    (hS : (ShortComplex.mk u p hup).ShortExact)
    {i : F' ⟶ X} {q : X ⟶ Q} {hiq : i ≫ q = 0}
    (hex : (ShortComplex.mk i q hiq).ShortExact) :
    ∃ (A' B' QA QB : C)
      (iA : A' ⟶ F') (p' : F' ⟶ B') (w₁ : iA ≫ p' = 0)
      (u' : A' ⟶ A) (qA : A ⟶ QA) (wA : u' ≫ qA = 0)
      (iB : B' ⟶ B) (qB : B ⟶ QB) (wB : iB ≫ qB = 0)
      (fQ : QA ⟶ Q) (gQ : Q ⟶ QB) (wQ : fQ ≫ gQ = 0),
      (ShortComplex.mk iA p' w₁).ShortExact ∧
      (ShortComplex.mk u' qA wA).ShortExact ∧
      (ShortComplex.mk iB qB wB).ShortExact ∧
      (ShortComplex.mk fQ gQ wQ).ShortExact := by
  have _ : Mono u := hS.mono_f
  have _ : Epi p := hS.epi_g
  have _ : Mono i := hex.mono_f
  have _ : Epi q := hex.epi_g
  let A' : C := pullback u i
  let u' : A' ⟶ A := pullback.fst u i
  let iA : A' ⟶ F' := pullback.snd u i
  let B' : C := Abelian.image (i ≫ p)
  let p' : F' ⟶ B' := Abelian.factorThruImage (i ≫ p)
  let iB : B' ⟶ B := Abelian.image.ι (i ≫ p)
  have w₁ : iA ≫ p' = 0 := by
    apply (cancel_mono iB).mp
    rw [Category.assoc, Abelian.image.fac, zero_comp, ← Category.assoc,
      ← pullback.condition, Category.assoc, hup, comp_zero]
  have hKer₁ : IsLimit (KernelFork.ofι iA w₁) :=
    KernelFork.IsLimit.ofι _ _
      (fun {T} (t : T ⟶ F') (ht : t ≫ p' = 0) => by
        have htip : (t ≫ i) ≫ p = 0 := by
          rw [Category.assoc, ← Abelian.image.fac (i ≫ p), ← Category.assoc, ht, zero_comp]
        exact pullback.lift (hS.fIsKernel.lift (KernelFork.ofι (t ≫ i) htip)) t
          (hS.fIsKernel.fac (KernelFork.ofι (t ≫ i) htip) WalkingParallelPair.zero))
      (fun {_} _ _ => pullback.lift_snd _ _ _)
      (fun {_} _ _ _ hb => (cancel_mono iA).mp (hb.trans (pullback.lift_snd _ _ _).symm))
  have hRow₁ : (ShortComplex.mk iA p' w₁).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hKer₁)
      inferInstance inferInstance
  let QA : C := cokernel u'
  let qA : A ⟶ QA := cokernel.π u'
  have wA : u' ≫ qA = 0 := cokernel.condition u'
  have hSeqA : (ShortComplex.mk u' qA wA).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel u') inferInstance inferInstance
  let QB : C := cokernel iB
  let qB : B ⟶ QB := cokernel.π iB
  have wB : iB ≫ qB = 0 := cokernel.condition iB
  have hSeqB : (ShortComplex.mk iB qB wB).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel iB) inferInstance inferInstance
  have hu'q : u' ≫ u ≫ q = 0 := by
    rw [pullback.condition_assoc, hiq, comp_zero]
  let fQ : QA ⟶ Q := cokernel.desc u' (u ≫ q) hu'q
  have hfQ : qA ≫ fQ = u ≫ q := cokernel.π_desc u' (u ≫ q) hu'q
  have hipqB : i ≫ p ≫ qB = 0 := by
    rw [← Category.assoc, ← Abelian.image.fac (i ≫ p), Category.assoc, wB, comp_zero]
  let gQ : Q ⟶ QB := hex.gIsCokernel.desc (CokernelCofork.ofπ (p ≫ qB) hipqB)
  have hgQ : q ≫ gQ = p ≫ qB :=
    hex.gIsCokernel.fac (CokernelCofork.ofπ (p ≫ qB) hipqB) WalkingParallelPair.one
  have wQ : fQ ≫ gQ = 0 := by
    apply (cancel_epi qA).mp
    rw [← Category.assoc, hfQ, Category.assoc, hgQ, ← Category.assoc, hup, zero_comp, comp_zero]
  let L₀ : ShortComplex C := ShortComplex.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0) zero_comp
  let L₁ : ShortComplex C := ShortComplex.mk iA p' w₁
  let L₂ : ShortComplex C := ShortComplex.mk u p hup
  let L₃ : ShortComplex C := ShortComplex.mk fQ gQ wQ
  let v₀₁ : L₀ ⟶ L₁ := 0
  let v₁₂ : L₁ ⟶ L₂ :=
    { τ₁ := u'
      τ₂ := i
      τ₃ := iB
      comm₁₂ := pullback.condition
      comm₂₃ := (Abelian.image.fac (i ≫ p)).symm }
  let v₂₃ : L₂ ⟶ L₃ :=
    { τ₁ := qA
      τ₂ := q
      τ₃ := qB
      comm₁₂ := hfQ
      comm₂₃ := hgQ }
  have w₀₂ : v₀₁ ≫ v₁₂ = 0 := zero_comp
  have w₁₃ : v₁₂ ≫ v₂₃ = 0 := by
    ext
    · exact wA
    · exact hiq
    · exact wB
  let snake : ShortComplex.SnakeInput C :=
    { L₀ := L₀
      L₁ := L₁
      L₂ := L₂
      L₃ := L₃
      v₀₁ := v₀₁
      v₁₂ := v₁₂
      v₂₃ := v₂₃
      w₀₂ := w₀₂
      w₁₃ := w₁₃
      h₀ := ShortComplex.isLimitOfIsLimitπ _
        ((KernelFork.isLimitMapConeEquiv _ _).2 (isLimitZeroKernelForkOfMono u'))
        ((KernelFork.isLimitMapConeEquiv _ _).2 (isLimitZeroKernelForkOfMono i))
        ((KernelFork.isLimitMapConeEquiv _ _).2 (isLimitZeroKernelForkOfMono iB))
      h₃ := ShortComplex.isColimitOfIsColimitπ _
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).2 (cokernelIsCokernel u'))
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).2 hex.gIsCokernel)
        ((CokernelCofork.isColimitMapCoconeEquiv _ _).2 (cokernelIsCokernel iB))
      L₁_exact := hRow₁.exact
      epi_L₁_g := hRow₁.epi_g
      L₂_exact := hS.exact
      mono_L₂_f := hS.mono_f }
  have hepi_gQ : Epi snake.L₃.g := snake.epi_L₃_g
  have hmono_fQ : Mono fQ :=
    (snake.L₂'.exact_iff_mono (IsZero.eq_zero_of_src (isZero_zero C) snake.L₂'.f)).mp
      snake.L₂'_exact
  have hRow₃ : L₃.ShortExact := ShortComplex.ShortExact.mk' snake.L₃_exact hmono_fQ hepi_gQ
  exact ⟨A', B', QA, QB, iA, p', w₁, u', qA, wA, iB, qB, wB, fQ, gQ, wQ,
    hRow₁, hSeqA, hSeqB, hRow₃⟩

/-- **Induced filtration along short exact sequences**
(`\label{lem:filtration-short-exact-and-invariance}`): given any short exact sequence
`0 → A → X → B → 0` in `C` and any explicit `P`-filtration chain `c` on `X`, there exist
explicit `P`-filtration chains `cA` on `A` and `cB` on `B` whose graded class sums satisfy
`c.gradedSum = cA.gradedSum + cB.gradedSum` in `K₀(E_P)`. -/
theorem exists_gradedSum_eq_add_of_shortExact {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (c : FiltrationChain P X) :
    ∀ {A B : C} {u : A ⟶ X} {p : X ⟶ B} (hup : u ≫ p = 0),
      (ShortComplex.mk u p hup).ShortExact →
      ∃ (cA : FiltrationChain P A) (cB : FiltrationChain P B),
        c.gradedSum =
          (cA.gradedSum + cB.gradedSum :
            TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) := by
  induction c with
  | zero hZero =>
      intro A B u p _ hS
      have _ : Mono u := hS.mono_f
      have _ : Epi p := hS.epi_g
      refine ⟨.zero (IsZero.of_mono u hZero), .zero (IsZero.of_epi p hZero), ?_⟩
      simp
  | snoc _ _ _ _ hex hQ ih =>
      intro A B u p hup hS
      obtain ⟨A', B', QA, QB, iA, p', w₁, u', qA, wA, iB, qB, wB, fQ, gQ, wQ,
        hRow₁, hSeqA, hSeqB, hRow₃⟩ := pullback_image_quotient_shortExact hS hex
      obtain ⟨cA', cB', hsum'⟩ := ih w₁ hRow₁
      have _ : Mono fQ := hRow₃.mono_f
      have _ : Epi gQ := hRow₃.epi_g
      have hQA : P QA := P.prop_of_mono fQ hQ
      have hQB : P QB := P.prop_of_epi gQ hQ
      refine ⟨.snoc cA' u' qA wA hSeqA hQA, .snoc cB' iB qB wB hSeqB hQB, ?_⟩
      let fQP : (⟨QA, hQA⟩ : P.FullSubcategory) ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk fQ
      let gQP : (⟨_, hQ⟩ : P.FullSubcategory) ⟶ ⟨QB, hQB⟩ := ObjectProperty.homMk gQ
      have hwQP : fQP ≫ gQP = 0 := ObjectProperty.hom_ext _ wQ
      have hconfQ : (devissageSubcatExactStructure P).Conflation
          (ShortComplex.mk fQP gQP hwQP) := by
        rw [devissageSubcatExactStructure_conflation_iff]
        exact hRow₃
      have hQsplit : (TauCeti.ExactK0.of ⟨_, hQ⟩ :
          TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) =
            TauCeti.ExactK0.of ⟨QA, hQA⟩ + TauCeti.ExactK0.of ⟨QB, hQB⟩ :=
        TauCeti.ExactK0.of_eq_add_of_conflation hwQP hconfQ
      rw [gradedSum_snoc, gradedSum_snoc, gradedSum_snoc, hsum', hQsplit]
      abel

/-- **Invariance of graded class sums** (`\label{lem:filtration-short-exact-and-invariance}`):
any two explicit `P`-filtration chains on the same object `X : C` have identical graded class sums
in `K₀(E_P)`. -/
theorem gradedSum_eq {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (c₁ c₂ : FiltrationChain P X) :
    (c₁.gradedSum : TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) = c₂.gradedSum := by
  induction c₂ with
  | zero hZero =>
      have hPX : P _ := P.prop_of_isZero hZero
      rw [c₁.gradedSum_eq_of_prop hPX, (zero (P := P) hZero).gradedSum_eq_of_prop hPX]
  | snoc _ i₂ q₂ w₂ hex₂ hQ₂ ih =>
      obtain ⟨cF, cQ, hsum⟩ := c₁.exists_gradedSum_eq_add_of_shortExact w₂ hex₂
      rw [hsum, ih cF, cQ.gradedSum_eq_of_prop hQ₂, gradedSum_snoc]

end FiltrationChain

/-- An object `X : C` admits a finite `P`-filtration (`HasFiniteSubcatFiltration P X`) if and only
if the type `FiltrationChain P X` of explicit `P`-filtration chains on `X` is nonempty
(`\label{lem:abelian-subcat-exact-and-chain-iff}`). -/
theorem hasFiniteSubcatFiltration_iff_nonempty_filtrationChain (P : ObjectProperty C) (X : C) :
    HasFiniteSubcatFiltration P X ↔ Nonempty (FiltrationChain P X) := by
  constructor
  · intro hX
    induction hX with
    | of_isZero hz => exact ⟨FiltrationChain.zero hz⟩
    | of_prop hp => exact ⟨FiltrationChain.ofProp hp⟩
    | of_iso e _ ih =>
        obtain ⟨c⟩ := ih
        exact ⟨c.ofIso e⟩
    | @of_shortExact S hS _ _ ih₁ ih₃ =>
        obtain ⟨c₁⟩ := ih₁
        obtain ⟨c₃⟩ := ih₃
        have hS' : (ShortComplex.mk S.f S.g S.zero).ShortExact := hS
        exact ⟨FiltrationChain.appendShortExact S.zero hS' c₁ c₃⟩
  · rintro ⟨c⟩
    exact c.hasFiniteSubcatFiltration

/-- **Canonical dévissage class** `χ_P⁰(X) ∈ K₀(E_P)` of an object `X : C` admitting a finite
`P`-filtration (`\label{thm:quillen-categorical-devissage-k0}`), independent of the chosen
explicit `P`-filtration chain by `FiltrationChain.gradedSum_eq`. -/
def devissageClassOf {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (hX : HasFiniteSubcatFiltration P X) :
    TauCeti.ExactK0.{w} (devissageSubcatExactStructure P) :=
  ((hasFiniteSubcatFiltration_iff_nonempty_filtrationChain P X).mp hX).some.gradedSum

/-- Every explicit `P`-filtration chain on `X` computes `devissageClassOf hX`. -/
theorem devissageClassOf_eq_gradedSum {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (hX : HasFiniteSubcatFiltration P X)
    (c : FiltrationChain P X) :
    (devissageClassOf hX : TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) =
      c.gradedSum :=
  FiltrationChain.gradedSum_eq _ c

/-- On an object `X` satisfying `P`, `devissageClassOf` agrees with its class `[X]_P` in `K₀(E_P)`.
-/
@[simp]
theorem devissageClassOf_of_prop {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {X : C} (hX : HasFiniteSubcatFiltration P X) (hPX : P X) :
    (devissageClassOf hX : TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) =
      TauCeti.ExactK0.of ⟨X, hPX⟩ := by
  rw [devissageClassOf_eq_gradedSum hX (FiltrationChain.ofProp hPX)]
  exact FiltrationChain.gradedSum_ofProp hPX

/-- Short-exact additivity of `devissageClassOf` across any short exact sequence in `C`. -/
theorem devissageClassOf_shortExact {P : ObjectProperty C} [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : HasFiniteSubcatFiltration P S.X₁)
    (h₂ : HasFiniteSubcatFiltration P S.X₂)
    (h₃ : HasFiniteSubcatFiltration P S.X₃) :
    (devissageClassOf h₂ : TauCeti.ExactK0.{w} (devissageSubcatExactStructure P)) =
      devissageClassOf h₁ + devissageClassOf h₃ := by
  obtain ⟨c₂⟩ := (hasFiniteSubcatFiltration_iff_nonempty_filtrationChain P S.X₂).mp h₂
  have hS' : (ShortComplex.mk S.f S.g S.zero).ShortExact := hS
  obtain ⟨c₁, c₃, hsum⟩ := c₂.exists_gradedSum_eq_add_of_shortExact S.zero hS'
  rw [devissageClassOf_eq_gradedSum h₂ c₂, devissageClassOf_eq_gradedSum h₁ c₁,
    devissageClassOf_eq_gradedSum h₃ c₃]
  exact hsum

/-- **Inverse dévissage homomorphism** `χ_P : K₀(C) →+ K₀(E_P)` induced via the universal property
of `AbelianK0 C` when every object of `C` admits a finite `P`-filtration
(`\label{thm:quillen-categorical-devissage-k0}`). -/
def devissageInverse (P : ObjectProperty C) [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) :
    TauCeti.AbelianK0.{w} C →+ TauCeti.ExactK0.{w} (devissageSubcatExactStructure P) :=
  TauCeti.AbelianK0.lift
    { obj := fun X => devissageClassOf (hfilt X)
      map_shortExact := fun {_} hS =>
        devissageClassOf_shortExact hS (hfilt _) (hfilt _) (hfilt _) }

@[simp]
theorem devissageInverse_of (P : ObjectProperty C) [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) (X : C) :
    devissageInverse P hfilt (TauCeti.AbelianK0.of X) = devissageClassOf (hfilt X) :=
  TauCeti.AbelianK0.lift_of _ X

/-- **Quillen's Categorical Dévissage Theorem on `K₀`**
(`\label{thm:quillen-categorical-devissage-k0}`; Quillen 1973, §5, Theorem 4; Weibel 2013, Ch. II,
Theorem 6.3 and Ch. V, Theorem 4.1): if `P : ObjectProperty C` contains zero objects and is closed
under binary products, subobjects, and quotients in an essentially small abelian category `C`, and
every object of `C` admits a finite `P`-filtration, then the exact inclusion `P.ι` induces an
isomorphism of Grothendieck groups `K₀(E_P) ≃+ K₀(C)`. -/
@[expose]
def devissageExactK0Equiv (P : ObjectProperty C) [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) :
    TauCeti.ExactK0.{w} (devissageSubcatExactStructure P) ≃+ TauCeti.AbelianK0.{w} C :=
  AddMonoidHom.toAddEquiv (devissageExactK0Map P) (devissageInverse P hfilt)
    (TauCeti.ExactK0.hom_ext fun Y => by
      rw [AddMonoidHom.comp_apply, devissageExactK0Map_of, devissageInverse_of,
        devissageClassOf_of_prop (hfilt Y.obj) Y.property, AddMonoidHom.id_apply])
    (TauCeti.AbelianK0.hom_ext fun X => by
      obtain ⟨c⟩ := (hasFiniteSubcatFiltration_iff_nonempty_filtrationChain P X).mp (hfilt X)
      rw [AddMonoidHom.comp_apply, devissageInverse_of, devissageClassOf_eq_gradedSum (hfilt X) c,
        c.devissageExactK0Map_gradedSum, AddMonoidHom.id_apply])

@[simp]
theorem devissageExactK0Equiv_of (P : ObjectProperty C) [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X)
    (Y : P.FullSubcategory) :
    devissageExactK0Equiv P hfilt (TauCeti.ExactK0.of Y) = TauCeti.AbelianK0.of Y.obj :=
  devissageExactK0Map_of P Y

@[simp]
theorem devissageExactK0Equiv_symm_of (P : ObjectProperty C) [EssentiallySmall.{w} C]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] (hfilt : ∀ X : C, HasFiniteSubcatFiltration P X) (X : C) :
    (devissageExactK0Equiv P hfilt).symm (TauCeti.AbelianK0.of X) =
      devissageClassOf (hfilt X) :=
  devissageInverse_of P hfilt X

end CategoricalDevissage

/-! ### Part B: Nilpotent Ideal Dévissage for Finitely Generated Modules -/

section NilpotentIdealDevissage

variable {R : Type u} [Ring R]

/-- Object property on `FGModuleCat R` consisting of finitely generated left `R`-modules
annihilated by a left/two-sided ideal `I : Ideal R` (`\label{thm:nilpotent-ideal-devissage-g0}`).
-/
@[expose]
def annihilatedFGModules (I : Ideal R) : ObjectProperty (FGModuleCat.{u} R) :=
  fun M => ∀ r ∈ I, ∀ x : M, r • x = 0

/-- Characterization of membership in `annihilatedFGModules I`. -/
theorem annihilatedFGModules_iff (I : Ideal R) (M : FGModuleCat.{u} R) :
    annihilatedFGModules I M ↔ ∀ r ∈ I, ∀ x : M, r • x = 0 := by
  rfl

/-- Zero modules in `FGModuleCat R` are annihilated by `I`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem containsZero_annihilatedFGModules (I : Ideal R) :
    (annihilatedFGModules I).ContainsZero where
  exists_zero := by
    refine ⟨FGModuleCat.of R PUnit, ?_, fun _ _ _ => Subsingleton.elim _ _⟩
    exact IsZero.of_full_of_faithful_of_isZero (ModuleCat.isFG R).ι
      (FGModuleCat.of R PUnit) (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))

/-- `annihilatedFGModules I` is closed under subobjects in `FGModuleCat R` over a left Noetherian
ring `R` (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem isClosedUnderSubobjects_annihilatedFGModules [IsNoetherianRing R] (I : Ideal R) :
    (annihilatedFGModules I).IsClosedUnderSubobjects where
  prop_of_mono {_ _} f _ hN r hr x := by
    have hmono : Mono ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map f) := inferInstance
    have hinj : Function.Injective f.hom.hom := (ModuleCat.mono_iff_injective f.hom).mp hmono
    apply hinj
    rw [map_smul, map_zero, hN r hr (f.hom.hom x)]

/-- `annihilatedFGModules I` is closed under quotients in `FGModuleCat R` over a left Noetherian
ring `R` (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem isClosedUnderQuotients_annihilatedFGModules [IsNoetherianRing R] (I : Ideal R) :
    (annihilatedFGModules I).IsClosedUnderQuotients where
  prop_of_epi {_ _} f _ hM r hr y := by
    have hepi : Epi ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map f) := inferInstance
    have hsurj : Function.Surjective f.hom.hom := (ModuleCat.epi_iff_surjective f.hom).mp hepi
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← map_smul, hM r hr x, map_zero]

attribute [local instance]
  essentiallySmall_fullSubcategory
  containsZero_annihilatedFGModules
  isClosedUnderSubobjects_annihilatedFGModules
  isClosedUnderQuotients_annihilatedFGModules

/-- `annihilatedFGModules I` is closed under binary products in `FGModuleCat R`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem isClosedUnderBinaryProducts_annihilatedFGModules [IsNoetherianRing R] (I : Ideal R) :
    (annihilatedFGModules I).IsClosedUnderBinaryProducts := by
  refine ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN r hr z => ?_
  let e := FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd M N)
  apply e.injective
  rw [map_smul, map_zero]
  exact Prod.ext (hM r hr (e z).1) (hN r hr (e z).2)

attribute [local instance] isClosedUnderBinaryProducts_annihilatedFGModules

/-- For any two-sided ideal `I : Ideal R`, the quotient ring `R ⧸ I` is finitely generated as a
left `R`-module along `Ideal.Quotient.mk I`. -/
theorem quotientRing_finite (I : Ideal R) [I.IsTwoSided] :
    let _ : Module R (R ⧸ I) := (Ideal.Quotient.mk I).toModule
    Module.Finite R (R ⧸ I) := by
  have hiff := (Ideal.Quotient.mk I).finite_restrictScalars_iff
    Ideal.Quotient.mk_surjective (ModuleCat.of (R ⧸ I) (R ⧸ I))
  exact hiff.mpr (Module.Finite.self (R ⧸ I))

/-- Explicit scalar-restriction functor `FGModuleCat (R ⧸ I) ⥤ FGModuleCat R` along the surjective
quotient homomorphism `Ideal.Quotient.mk I` (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
@[expose]
def quotientRestrictFGModuleFunctor (I : Ideal R) [I.IsTwoSided] :
    FGModuleCat.{u} (R ⧸ I) ⥤ FGModuleCat.{u} R where
  obj M :=
    ⟨(ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M.obj,
      ((Ideal.Quotient.mk I).isFG_restrictScalars_iff
        Ideal.Quotient.mk_surjective M.obj).mpr M.property⟩
  map f := ObjectProperty.homMk ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map f.hom)
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

private theorem additive_quotientRestrictFGModuleFunctor (I : Ideal R) [I.IsTwoSided] :
    (quotientRestrictFGModuleFunctor I).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map_add (f := f.hom) (g := g.hom))

attribute [local instance] additive_quotientRestrictFGModuleFunctor

/-- Canonical `(R ⧸ I)`-module structure on an `I`-annihilated finitely generated `R`-module. -/
@[expose, instance_reducible]
def moduleQuotientOfAnnihilated {I : Ideal R} [I.IsTwoSided]
    (X : (annihilatedFGModules I).FullSubcategory) : Module (R ⧸ I) X.obj :=
  Module.compHom X.obj (Ideal.Quotient.lift I (Module.toAddMonoidEnd R X.obj)
    (fun r hr => AddMonoidHom.ext (X.property r hr)))

/-- Finite-generation proof over `R ⧸ I` for `moduleQuotientOfAnnihilated X`. -/
theorem finiteQuotientOfAnnihilated {I : Ideal R} [I.IsTwoSided]
    (X : (annihilatedFGModules I).FullSubcategory) :
    @Module.Finite (R ⧸ I) X.obj _ _ (moduleQuotientOfAnnihilated X) := by
  let _ : Module (R ⧸ I) X.obj := moduleQuotientOfAnnihilated X
  let N : ModuleCat.{u} (R ⧸ I) := ModuleCat.of (R ⧸ I) X.obj
  have hiff := (Ideal.Quotient.mk I).finite_restrictScalars_iff Ideal.Quotient.mk_surjective N
  let e : X.obj ≃ₗ[R] (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj N :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hiff.mp (Module.Finite.equiv e)

/-- Object component upgrading an `I`-annihilated finitely generated `R`-module to
`FGModuleCat (R ⧸ I)`. -/
@[expose]
def toQuotientFGModuleObj (I : Ideal R) [I.IsTwoSided]
    (X : (annihilatedFGModules I).FullSubcategory) : FGModuleCat.{u} (R ⧸ I) :=
  let _ : Module (R ⧸ I) X.obj := moduleQuotientOfAnnihilated X
  let _ : Module.Finite (R ⧸ I) X.obj := finiteQuotientOfAnnihilated X
  FGModuleCat.of (R ⧸ I) X.obj

/-- Functor upgrading an `I`-annihilated finitely generated `R`-module to `FGModuleCat (R ⧸ I)`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
@[expose]
def toQuotientFGModuleFunctor (I : Ideal R) [I.IsTwoSided] :
    (annihilatedFGModules I).FullSubcategory ⥤ FGModuleCat.{u} (R ⧸ I) where
  obj X := toQuotientFGModuleObj I X
  map {X Y} f :=
    ObjectProperty.homMk (ModuleCat.homEquiv.symm
      ({ toFun := fun (x : (toQuotientFGModuleObj I X).obj) =>
          (show (toQuotientFGModuleObj I Y).obj from f.hom.hom.hom (show X.obj from x))
         map_add' := fun x y => f.hom.hom.hom.map_add (show X.obj from x) (show X.obj from y)
         map_smul' := fun q x => Quotient.inductionOn' q fun r =>
          f.hom.hom.hom.map_smul r (show X.obj from x) } :
        (toQuotientFGModuleObj I X).obj →ₗ[R ⧸ I] (toQuotientFGModuleObj I Y).obj))
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- Every finitely generated `(R ⧸ I)`-module restricted along `Ideal.Quotient.mk I` is
annihilated by `I` (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem annihilated_quotientRestrictObj (I : Ideal R) [I.IsTwoSided]
    (M : FGModuleCat.{u} (R ⧸ I)) :
    annihilatedFGModules I ((quotientRestrictFGModuleFunctor I).obj M) := by
  intro r hr x
  let x' : (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M.obj := x
  change r • x' = 0
  rw [ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r x',
    Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
  rfl

/-- **Equivalence between `FGModuleCat (R ⧸ I)` and `(annihilatedFGModules I).FullSubcategory`**
induced by restriction of scalars along `Ideal.Quotient.mk I`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
@[expose]
def annihilatedFGModulesEquiv (I : Ideal R) [I.IsTwoSided] :
    FGModuleCat.{u} (R ⧸ I) ≌ (annihilatedFGModules I).FullSubcategory where
  functor := (annihilatedFGModules I).lift (quotientRestrictFGModuleFunctor I)
    (annihilated_quotientRestrictObj I)
  inverse := toQuotientFGModuleFunctor I
  unitIso := NatIso.ofComponents
    (fun M =>
      let QM := (toQuotientFGModuleFunctor I).obj
        (((annihilatedFGModules I).lift (quotientRestrictFGModuleFunctor I)
          (annihilated_quotientRestrictObj I)).obj M)
      { hom := ObjectProperty.homMk (ModuleCat.homEquiv.symm
          ({ toFun := fun (x : M.obj) => (show QM.obj from (x : M))
             map_add' := fun _ _ => rfl
             map_smul' := fun q x => Quotient.inductionOn' q fun r =>
              (ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r
                (show (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M.obj from x)).symm } :
            M.obj →ₗ[R ⧸ I] QM.obj))
        inv := ObjectProperty.homMk (ModuleCat.homEquiv.symm
          ({ toFun := fun (x : QM.obj) => (show M.obj from x)
             map_add' := fun _ _ => rfl
             map_smul' := fun q x => Quotient.inductionOn' q fun r =>
              ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r
                (show (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M.obj from x) } :
            QM.obj →ₗ[R ⧸ I] M.obj))
        hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
    (fun _ => FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  counitIso := NatIso.ofComponents
    (fun X =>
      let RX := (quotientRestrictFGModuleFunctor I).obj ((toQuotientFGModuleFunctor I).obj X)
      ObjectProperty.isoMk _
        { hom := ObjectProperty.homMk (ModuleCat.homEquiv.symm
            ({ toFun := fun (x : RX.obj) => (show X.obj.obj from x)
               map_add' := fun _ _ => rfl
               map_smul' := fun r x =>
                ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r
                  (show (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
                    ((toQuotientFGModuleFunctor I).obj X).obj from x) } :
              RX.obj →ₗ[R] X.obj.obj))
          inv := ObjectProperty.homMk (ModuleCat.homEquiv.symm
            ({ toFun := fun (x : X.obj.obj) => (show RX.obj from x)
               map_add' := fun _ _ => rfl
               map_smul' := fun r x =>
                (ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r
                  (show (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
                    ((toQuotientFGModuleFunctor I).obj X).obj from x)).symm } :
              X.obj.obj →ₗ[R] RX.obj))
          hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
          inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
    (fun _ => ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
  functor_unitIso_comp _ :=
    ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem additive_annihilatedFGModulesEquiv_functor (I : Ideal R) [I.IsTwoSided] :
    (annihilatedFGModulesEquiv I).functor.Additive := by
  rw [annihilatedFGModulesEquiv]
  infer_instance

attribute [local instance] additive_annihilatedFGModulesEquiv_functor

/-- Forward conflation-exactness of `annihilatedFGModulesEquiv I`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem isConflationExact_annihilatedFGModulesEquiv_functor [IsNoetherianRing R]
    (I : Ideal R) [I.IsTwoSided] :
    (TauCeti.finiteModulesExactStructure (R ⧸ I)).IsConflationExact
      (devissageSubcatExactStructure (annihilatedFGModules I))
      (annihilatedFGModulesEquiv I).functor where
  map_conflation {S} hS := by
    rw [TauCeti.finiteModulesExactStructure_conflation_iff] at hS
    rw [devissageSubcatExactStructure_conflation_iff]
    have hR := hS.map_of_exact (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I))
    rw [← ShortComplex.map_comp] at hR
    let U := (S.map (annihilatedFGModulesEquiv I).functor).map (annihilatedFGModules I).ι
    have hU : (U.map (ModuleCat.isFG R).ι).ShortExact := by
      have hnat : ((ModuleCat.isFG (R ⧸ I)).ι ⋙
          ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)) ≅
          ((annihilatedFGModulesEquiv I).functor ⋙
            (annihilatedFGModules I).ι ⋙ (ModuleCat.isFG R).ι) :=
        NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
          dsimp [annihilatedFGModulesEquiv, quotientRestrictFGModuleFunctor]
          rw [Category.comp_id, Category.id_comp]
          rfl)
      have hiso : S.map ((ModuleCat.isFG (R ⧸ I)).ι ⋙
          ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)) ≅ U.map (ModuleCat.isFG R).ι := by
        dsimp only [U]
        rw [← ShortComplex.map_comp, ← ShortComplex.map_comp]
        exact S.mapNatIso hnat
      exact ShortComplex.shortExact_of_iso hiso hR
    have hconf : (TauCeti.finiteModulesExactStructure R).Conflation U :=
      (TauCeti.finiteModulesExactStructure_conflation_iff R U).mpr hU
    rw [TauCeti.finiteModulesExactStructure_eq_abelian R,
      TauCeti.ExactStructure.abelian_conflation] at hconf
    exact hconf

/-- Inverse conflation-exactness of `annihilatedFGModulesEquiv I`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem isConflationExact_annihilatedFGModulesEquiv_inverse [IsNoetherianRing R]
    (I : Ideal R) [I.IsTwoSided] :
    (devissageSubcatExactStructure (annihilatedFGModules I)).IsConflationExact
      (TauCeti.finiteModulesExactStructure (R ⧸ I))
      (annihilatedFGModulesEquiv I).inverse where
  map_conflation {S} hS := by
    rw [devissageSubcatExactStructure_conflation_iff] at hS
    rw [TauCeti.finiteModulesExactStructure_conflation_iff]
    let S_R := (S.map (annihilatedFGModules I).ι).map (ModuleCat.isFG R).ι
    have hSR : S_R.ShortExact := by
      have hconv : (TauCeti.ExactStructure.abelian (FGModuleCat.{u} R)).Conflation
          (S.map (annihilatedFGModules I).ι) :=
        (TauCeti.ExactStructure.abelian_conflation _).mpr hS
      rw [← TauCeti.finiteModulesExactStructure_eq_abelian R,
        TauCeti.finiteModulesExactStructure_conflation_iff] at hconv
      exact hconv
    let T := (S.map (annihilatedFGModulesEquiv I).inverse).map (ModuleCat.isFG (R ⧸ I)).ι
    have hinj : Function.Injective T.f.hom := fun x y hxy => by
      have hxy' : S_R.f.hom (show S_R.X₁ from x) = S_R.f.hom (show S_R.X₁ from y) := hxy
      exact hSR.moduleCat_injective_f hxy'
    have hsurj : Function.Surjective T.g.hom := fun z => by
      obtain ⟨x, hx⟩ := hSR.moduleCat_surjective_g (show S_R.X₃ from z)
      exact ⟨(show T.X₂ from x), hx⟩
    have hex : Function.Exact T.f.hom T.g.hom := fun y => by
      have hy := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S_R).mp
        hSR.exact (show S_R.X₂ from y)
      exact ⟨fun hy0 => by
          obtain ⟨x, hx⟩ := hy.mp hy0
          exact ⟨(show T.X₁ from x), hx⟩,
        fun ⟨x, hx⟩ => hy.mpr ⟨(show S_R.X₁ from x), hx⟩⟩
    exact ModuleCat.shortComplex_shortExact T hex hinj hsurj

/-- Exact Grothendieck group isomorphism `G₀(R ⧸ I) ≃+ K₀(E_{annihilatedFGModules I})`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
def annihilatedFGModulesK0Equiv [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided] :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure (R ⧸ I)) ≃+
      TauCeti.ExactK0.{u} (devissageSubcatExactStructure (annihilatedFGModules I)) :=
  TauCeti.ExactK0.mapEquiv (annihilatedFGModulesEquiv I)
    (isConflationExact_annihilatedFGModulesEquiv_functor I)
    (isConflationExact_annihilatedFGModulesEquiv_inverse I)

@[simp]
theorem annihilatedFGModulesK0Equiv_of [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (M : FGModuleCat.{u} (R ⧸ I)) :
    annihilatedFGModulesK0Equiv I (TauCeti.ExactK0.of M) =
      TauCeti.ExactK0.of ((annihilatedFGModulesEquiv I).functor.obj M) :=
  TauCeti.ExactK0.mapEquiv_of _ _ _ M

/-- Descending **`I`-adic submodule filtration** `(I ^ k) • ⊤ ⊆ M` on an `R`-module `M`
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
def iadicSubmodule (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (k : ℕ) :
    Submodule R M :=
  (I ^ k) • (⊤ : Submodule R M)

@[simp]
theorem iadicSubmodule_zero (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    iadicSubmodule I M 0 = ⊤ := by
  rw [iadicSubmodule, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]

theorem iadicSubmodule_eq_bot_of_pow_eq_bot (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] {n : ℕ} (hn : I ^ n = ⊥) :
    iadicSubmodule I M n = ⊥ := by
  rw [iadicSubmodule, hn, Submodule.bot_smul]

theorem smul_mem_iadicSubmodule_succ (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (k : ℕ) {r : R} (hr : r ∈ I) {x : M} (hx : x ∈ iadicSubmodule I M k) :
    r • x ∈ iadicSubmodule I M (k + 1) := by
  cases k with
  | zero =>
      rw [iadicSubmodule, zero_add, Submodule.pow_one]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
  | succ m =>
      rw [iadicSubmodule, Submodule.pow_succ' _ (Nat.succ_ne_zero m), Submodule.mul_smul]
      exact Submodule.smul_mem_smul hr hx

/-- Over a left Noetherian ring `R`, every `M : FGModuleCat R` annihilated by `I ^ n` admits a
finite filtration by `I`-annihilated finitely generated modules. -/
theorem hasFiniteSubcatFiltration_of_iadicSubmodule_eq_bot [IsNoetherianRing R] (I : Ideal R) :
    ∀ (n : ℕ) (M : FGModuleCat.{u} R), iadicSubmodule I M n = ⊥ →
      HasFiniteSubcatFiltration (annihilatedFGModules I) M
  | 0, M, hbot => by
      rw [iadicSubmodule_zero] at hbot
      have _ : Subsingleton M :=
        ⟨fun x y => by
          have hx : x ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_top
          have hy : y ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_top
          simp only [Submodule.mem_bot] at hx hy
          rw [hx, hy]⟩
      have hz : IsZero M :=
        IsZero.of_full_of_faithful_of_isZero (ModuleCat.isFG R).ι M
          (ModuleCat.isZero_of_subsingleton M.obj)
      exact HasFiniteSubcatFiltration.of_isZero hz
  | n + 1, M, hbot => by
      let N : Submodule R M := I • (⊤ : Submodule R M)
      let N_fg : FGModuleCat.{u} R := FGModuleCat.of R N
      let Q_fg : FGModuleCat.{u} R := FGModuleCat.of R (M ⧸ N)
      let i : N_fg ⟶ M := FGModuleCat.ofHom N.subtype
      let p : M ⟶ Q_fg := FGModuleCat.ofHom N.mkQ
      have hip : i ≫ p = 0 := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero N).mpr x.2
      have hS_mod : ((ShortComplex.mk i p hip).map (ModuleCat.isFG R).ι).ShortExact :=
        ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ N)
          N.injective_subtype N.mkQ_surjective
      have hS_fg : (ShortComplex.mk i p hip).ShortExact := by
        have hconf : (TauCeti.finiteModulesExactStructure R).Conflation
            (ShortComplex.mk i p hip) :=
          (TauCeti.finiteModulesExactStructure_conflation_iff R _).mpr hS_mod
        rw [TauCeti.finiteModulesExactStructure_eq_abelian R,
          TauCeti.ExactStructure.abelian_conflation] at hconf
        exact hconf
      have hQ_ann : annihilatedFGModules I Q_fg := by
        intro r hr q
        refine Quotient.inductionOn' q fun x => ?_
        change Submodule.Quotient.mk (r • x) = (0 : M ⧸ N)
        exact (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
      have hN_bot : iadicSubmodule I N_fg n = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        rw [Submodule.mem_bot]
        apply Subtype.ext
        have hmap : (y : M) ∈ Submodule.map N.subtype ((I ^ n) • (⊤ : Submodule R N)) :=
          Submodule.mem_map_of_mem hy
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hmap
        have hmap' : (y : M) ∈ iadicSubmodule I M (n + 1) := by
          rw [iadicSubmodule, Submodule.pow_succ, Submodule.mul_smul]
          exact hmap
        rw [hbot, Submodule.mem_bot] at hmap'
        exact hmap'
      exact HasFiniteSubcatFiltration.of_shortExact hS_fg
        (hasFiniteSubcatFiltration_of_iadicSubmodule_eq_bot I n N_fg hN_bot)
        (HasFiniteSubcatFiltration.of_prop hQ_ann)

/-- Over a left Noetherian ring `R`, if `I : Ideal R` is nilpotent (`IsNilpotent I`), then every
finitely generated `R`-module admits a finite filtration by `I`-annihilated modules
(`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem hasFiniteSubcatFiltration_annihilatedFGModules [IsNoetherianRing R] (I : Ideal R)
    (hI : IsNilpotent I) (M : FGModuleCat.{u} R) :
    HasFiniteSubcatFiltration (annihilatedFGModules I) M := by
  obtain ⟨n, hn⟩ := hI
  rw [Ideal.zero_eq_bot] at hn
  exact hasFiniteSubcatFiltration_of_iadicSubmodule_eq_bot I n M
    (iadicSubmodule_eq_bot_of_pow_eq_bot I M hn)

/-- **Nilpotent Ideal Dévissage Theorem for `G₀`** (`\label{thm:nilpotent-ideal-devissage-g0}`;
Quillen 1973, §5, Corollary 1; Weibel 2013, Ch. II, Corollary 6.3.1): for a left Noetherian ring
`R` and a nilpotent two-sided ideal `I : Ideal R`, restriction of scalars along
`R ↠ R ⧸ I` induces an isomorphism `G₀(R ⧸ I) ≃+ G₀(R)`. -/
def nilpotentIdealG0Equiv [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided] (hI : IsNilpotent I) :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure (R ⧸ I)) ≃+
      TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) :=
  (annihilatedFGModulesK0Equiv I).trans <|
    (devissageExactK0Equiv (annihilatedFGModules I)
      (hasFiniteSubcatFiltration_annihilatedFGModules I hI)).trans <|
      (TauCeti.AbelianK0.toExactK0 (FGModuleCat.{u} R)).trans <|
        TauCeti.ExactK0.ofLEEquiv fun _ => by
          rw [TauCeti.finiteModulesExactStructure_eq_abelian R]

@[simp]
theorem nilpotentIdealG0Equiv_of_restrict [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (hI : IsNilpotent I) (M : FGModuleCat.{u} (R ⧸ I)) :
    nilpotentIdealG0Equiv I hI (TauCeti.ExactK0.of M) =
      TauCeti.ExactK0.of ((quotientRestrictFGModuleFunctor I).obj M) := by
  simp [nilpotentIdealG0Equiv, annihilatedFGModulesEquiv]

theorem nilpotentIdealG0Equiv_of [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (hI : IsNilpotent I) (M : FGModuleCat.{u} (R ⧸ I)) :
    nilpotentIdealG0Equiv I hI (TauCeti.ExactK0.of M) =
      TauCeti.ExactK0.of
        (((Ideal.Quotient.mk I).finiteModulesRestrictScalars (quotientRing_finite I)).obj M) := by
  rw [nilpotentIdealG0Equiv_of_restrict]
  exact TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _
    (((Ideal.Quotient.mk I).finiteModulesRestrictScalarsCompιIso
      (quotientRing_finite I)).app M).symm)

/-- The nilpotent ideal dévissage isomorphism agrees with TauCeti's scalar-restriction map
`(Ideal.Quotient.mk I).finiteModulesK0Restrict` (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem nilpotentIdealG0Equiv_toAddMonoidHom [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    (nilpotentIdealG0Equiv I hI).toAddMonoidHom =
      (Ideal.Quotient.mk I).finiteModulesK0Restrict (quotientRing_finite I) :=
  TauCeti.ExactK0.hom_ext fun M => by
    rw [AddEquiv.coe_toAddMonoidHom, nilpotentIdealG0Equiv_of, RingHom.finiteModulesK0Restrict_of]

/-- Restriction of scalars `G₀(R ⧸ I) →+ G₀(R)` along the quotient by a nilpotent two-sided ideal
of a left Noetherian ring is bijective (`\label{thm:nilpotent-ideal-devissage-g0}`). -/
theorem bijective_finiteModulesK0Restrict_quotient [IsNoetherianRing R] (I : Ideal R)
    [I.IsTwoSided] (hI : IsNilpotent I) :
    Function.Bijective ((Ideal.Quotient.mk I).finiteModulesK0Restrict (quotientRing_finite I)) := by
  rw [← nilpotentIdealG0Equiv_toAddMonoidHom I hI]
  exact (nilpotentIdealG0Equiv I hI).bijective

end NilpotentIdealDevissage

/-! ### Concrete Instantiation: `G₀(ZMod 4) ≃+ G₀(ZMod 2) ≃+ ℤ` -/

section ZMod4Example

attribute [local instance]
  containsZero_annihilatedFGModules
  isClosedUnderSubobjects_annihilatedFGModules
  isClosedUnderQuotients_annihilatedFGModules
  isClosedUnderBinaryProducts_annihilatedFGModules

/-- The principal ideal `(2) ⊆ ZMod 4` (`\label{cor:zmod4-nilpotent-devissage}`). -/
def zmod4TwoIdeal : Ideal (ZMod 4) :=
  Ideal.span {(2 : ZMod 4)}

/-- `(2)² = 0` in `Ideal (ZMod 4)` (`\label{cor:zmod4-nilpotent-devissage}`). -/
theorem zmod4TwoIdeal_sq_eq_bot : zmod4TwoIdeal ^ 2 = ⊥ := by
  rw [zmod4TwoIdeal, Ideal.span_singleton_pow]
  have h2 : ((2 : ZMod 4) ^ 2) = 0 := by decide
  rw [h2, Ideal.span_singleton_eq_bot]

/-- The ideal `(2) ⊆ ZMod 4` is nilpotent (`\label{cor:zmod4-nilpotent-devissage}`). -/
theorem isNilpotent_zmod4TwoIdeal : IsNilpotent zmod4TwoIdeal :=
  ⟨2, by rw [Ideal.zero_eq_bot, zmod4TwoIdeal_sq_eq_bot]⟩

/-- **Non-extension-closure witness** (`\label{cor:zmod4-nilpotent-devissage}`): the abelian full
subcategory `annihilatedFGModules zmod4TwoIdeal` of `FGModuleCat (ZMod 4)` is *not* closed under
extensions in `FGModuleCat (ZMod 4)` (otherwise it would form a Serre class and contain the
regular module `ZMod 4`, where `2 • 1 ≠ 0`). -/
theorem not_isClosedUnderExtensions_annihilatedFGModules_zmod4 :
    ¬ (annihilatedFGModules zmod4TwoIdeal).IsClosedUnderExtensions := by
  intro hext
  let _ : (annihilatedFGModules zmod4TwoIdeal).IsClosedUnderExtensions := hext
  have _ : (annihilatedFGModules zmod4TwoIdeal).IsSerreClass := ⟨⟩
  have hreg_filt : HasFiniteSubcatFiltration (annihilatedFGModules zmod4TwoIdeal)
      (FGModuleCat.of (ZMod 4) (ZMod 4)) :=
    hasFiniteSubcatFiltration_annihilatedFGModules zmod4TwoIdeal isNilpotent_zmod4TwoIdeal _
  have hreg_ann : annihilatedFGModules zmod4TwoIdeal (FGModuleCat.of (ZMod 4) (ZMod 4)) :=
    HasFiniteSubcatFiltration.prop_of_isSerreClass hreg_filt
  have h2_mem : (2 : ZMod 4) ∈ zmod4TwoIdeal := Ideal.mem_span_singleton_self (2 : ZMod 4)
  have h2_zero : (2 : ZMod 4) • (1 : ZMod 4) = 0 := hreg_ann 2 h2_mem 1
  revert h2_zero
  decide

/-- Canonical ring isomorphism `(ZMod 4) ⧸ (2) ≃+* ZMod 2`
(`\label{cor:zmod4-nilpotent-devissage}`). -/
def zmod4QuotTwoRingEquiv : (ZMod 4 ⧸ zmod4TwoIdeal) ≃+* ZMod 2 := by
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
  have hkill : ∀ a : ZMod 4, a ∈ zmod4TwoIdeal → φ a = 0 := by
    intro a ha
    have hle : zmod4TwoIdeal ≤ RingHom.ker φ := by
      rw [zmod4TwoIdeal, Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact (show φ 2 = 0 by decide)
    exact hle ha
  let f : (ZMod 4 ⧸ zmod4TwoIdeal) →+* ZMod 2 := Ideal.Quotient.lift zmod4TwoIdeal φ hkill
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    fin_cases x
    · exact zero_mem zmod4TwoIdeal
    · exact absurd hq (by decide)
    · exact Ideal.mem_span_singleton_self (2 : ZMod 4)
    · exact absurd hq (by decide)
  have hsurj : Function.Surjective f := by
    intro y
    fin_cases y
    · exact ⟨0, map_zero f⟩
    · exact ⟨1, map_one f⟩
  exact RingEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp]
theorem zmod4QuotTwoRingEquiv_mk (x : ZMod 4) :
    zmod4QuotTwoRingEquiv (Ideal.Quotient.mk zmod4TwoIdeal x) =
      ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) x := by
  rfl

/-- Dimension identifies `G₀(ZMod 2)` with `ℤ` (`\label{cor:zmod4-nilpotent-devissage}`). -/
def zmod2G0EquivInt :
    TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 2)) ≃+ ℤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (TauCeti.ExactK0.ofLEEquiv (fun _ => ?_)).trans
    ((TauCeti.AbelianK0.toExactK0 (FGModuleCat.{0} (ZMod 2))).symm.trans
      (TauCeti.AbelianK0.finrankEquiv (ZMod 2)))
  rw [TauCeti.finiteModulesExactStructure_eq_abelian (ZMod 2)]

/-- Dévissage isomorphism `G₀(ZMod 4) ≃+ G₀(ZMod 2)` induced by nilpotent quotient dévissage and
`zmod4QuotTwoRingEquiv` (`\label{cor:zmod4-nilpotent-devissage}`). -/
def zmod4G0EquivZMod2 :
    TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4)) ≃+
      TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 2)) :=
  (nilpotentIdealG0Equiv zmod4TwoIdeal isNilpotent_zmod4TwoIdeal).symm.trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      zmod4QuotTwoRingEquiv).finiteModulesK0Equiv.symm

/-- Composite dévissage isomorphism `G₀(ZMod 4) ≃+ ℤ` (`\label{cor:zmod4-nilpotent-devissage}`). -/
def zmod4G0EquivInt :
    TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4)) ≃+ ℤ :=
  zmod4G0EquivZMod2.trans zmod2G0EquivInt

/-- Nontriviality witness for `G₀(ZMod 4)` (`\label{cor:zmod4-nilpotent-devissage}`). -/
theorem nontrivial_zmod4G0 :
    Nontrivial (TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4))) :=
  zmod4G0EquivInt.symm.injective.nontrivial

/-- Under the composite dévissage isomorphism `zmod4G0EquivInt : G₀(ZMod 4) ≃+ ℤ`, the class of the
regular module `ZMod 4` maps to `2 : ℤ` (`\label{cor:zmod4-nilpotent-devissage}`). -/
theorem zmod4G0EquivInt_regular :
    zmod4G0EquivInt (TauCeti.ExactK0.of (FGModuleCat.of (ZMod 4) (ZMod 4))) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let mulTwo : ZMod 4 →ₗ[ZMod 4] zmod4TwoIdeal :=
    { toFun := fun x => ⟨2 * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add 2 x y)
      map_smul' := fun r x => Subtype.ext (by
        change 2 * (r * x) = r * (2 * x)
        ring) }
  have hsurj_two : Function.Surjective mulTwo := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨x, rfl⟩
  have hker_two : zmod4TwoIdeal = LinearMap.ker mulTwo := by
    refine le_antisymm ?_ ?_
    · change Ideal.span {(2 : ZMod 4)} ≤ LinearMap.ker mulTwo
      rw [Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, LinearMap.mem_ker]
      exact Subtype.ext (by decide)
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx0 : (2 : ZMod 4) * x = 0 := congrArg Subtype.val hx
      fin_cases x
      · exact zero_mem zmod4TwoIdeal
      · exact absurd hx0 (by decide)
      · exact Ideal.mem_span_singleton_self (2 : ZMod 4)
      · exact absurd hx0 (by decide)
  let eqvIdeal : (ZMod 4 ⧸ zmod4TwoIdeal) ≃ₗ[ZMod 4] zmod4TwoIdeal :=
    (Submodule.quotEquivOfEq _ _ hker_two).trans (mulTwo.quotKerEquivOfSurjective hsurj_two)
  have hsplit := TauCeti.exactK0_of_eq_submodule_add_quotient (ZMod 4) zmod4TwoIdeal
  have hisoI : (TauCeti.ExactK0.of (FGModuleCat.of (ZMod 4) zmod4TwoIdeal) :
      TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4))) =
        TauCeti.ExactK0.of (FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ zmod4TwoIdeal)) :=
    TauCeti.ExactK0.of_congr eqvIdeal.symm.toFGModuleCatIso
  let lineQ : FGModuleCat.{0} (ZMod 4 ⧸ zmod4TwoIdeal) :=
    FGModuleCat.of (ZMod 4 ⧸ zmod4TwoIdeal) (ZMod 4 ⧸ zmod4TwoIdeal)
  let line₂ : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (ZMod 2)
  have hisoQ : (TauCeti.ExactK0.of (FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ zmod4TwoIdeal)) :
      TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 4))) =
        nilpotentIdealG0Equiv zmod4TwoIdeal isNilpotent_zmod4TwoIdeal
          (TauCeti.ExactK0.of lineQ) := by
    rw [nilpotentIdealG0Equiv_of_restrict]
    exact TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ZMod 4)
        (S := ZMod 4 ⧸ zmod4TwoIdeal) (ZMod 4 ⧸ zmod4TwoIdeal)).symm)
  have hline : zmod4G0EquivInt
      (TauCeti.ExactK0.of (FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ zmod4TwoIdeal))) = 1 := by
    rw [hisoQ]
    simp only [zmod4G0EquivInt, zmod4G0EquivZMod2, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply,
      ModuleCat.restrictScalarsEquivalenceOfRingEquiv_finiteModulesK0Equiv_symm,
      Equivalence.finiteModulesK0Equiv_of]
    let target₂ := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      zmod4QuotTwoRingEquiv.symm).finiteModulesEquivalence.functor.obj lineQ
    have htarget_obj : target₂.obj =
        (ModuleCat.restrictScalars zmod4QuotTwoRingEquiv.symm.toRingHom).obj lineQ.obj :=
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        zmod4QuotTwoRingEquiv.symm).finiteModulesEquivalence_functor_obj_obj lineQ
    let eqv₂ : ((ModuleCat.restrictScalars zmod4QuotTwoRingEquiv.symm.toRingHom).obj
        lineQ.obj) ≃ₗ[ZMod 2] line₂.obj :=
      { zmod4QuotTwoRingEquiv.toAddEquiv with
        map_smul' := fun c x => by
          rw [ModuleCat.restrictScalars.smul_def]
          change zmod4QuotTwoRingEquiv
            (zmod4QuotTwoRingEquiv.symm c * (show ZMod 4 ⧸ zmod4TwoIdeal from x)) =
              c * zmod4QuotTwoRingEquiv (show ZMod 4 ⧸ zmod4TwoIdeal from x)
          rw [map_mul, RingEquiv.apply_symm_apply] }
    have hiso₂ : (TauCeti.ExactK0.of target₂ :
        TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure (ZMod 2))) =
          TauCeti.ExactK0.of line₂ :=
      TauCeti.ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso htarget_obj ≪≫ eqv₂.toModuleIso))
    rw [hiso₂]
    simp only [zmod2G0EquivInt, AddEquiv.trans_apply, TauCeti.ExactK0.ofLEEquiv_of,
      TauCeti.AbelianK0.toExactK0_symm_of, TauCeti.AbelianK0.finrankEquiv_apply,
      TauCeti.AbelianK0.finrank_of]
    exact congrArg Int.ofNat (Module.finrank_self (ZMod 2))
  rw [hsplit, hisoI, map_add, hline]
  norm_num

end ZMod4Example

end PaperLib.Algebra.KTheory.NilpotentFiltration
