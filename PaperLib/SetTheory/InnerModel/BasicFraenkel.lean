module

public import PaperLib.SetTheory.InnerModel.FraenkelMostowski

/-!
# The Basic Fraenkel Permutation Model

The basic Fraenkel permutation model $\mathcal{V}_{F_0} = \mathcal{V}(\mathrm{Perm}(U),
I_{\mathrm{fin}})$ over a ZFA universe `PaperLib.SetTheory.ZFASet.{u} U` associated to the full
atom permutation group `(⊤ : Subgroup (Equiv.Perm U))` and the finite-support ideal `finIdeal U`
(under standard Lean axioms):

1. **Finite-support ideal and $\mathcal{V}_{F_0}$**: `PaperLib.SetTheory.ZFASet.finIdeal`,
   `PaperLib.SetTheory.ZFASet.isNormalIdeal_finIdeal`,
   `PaperLib.SetTheory.ZFASet.isProperNormalIdeal_finIdeal_iff`,
   `PaperLib.SetTheory.ZFASet.basicFraenkelModel`, closure of `basicFraenkelModel U` under
   membership, permutations, atoms, `atomsSet U`, finite `atomsSubset E`, pure sets, and
   relativized powersets.
2. **Relativized ZFA model predicates**: `PaperLib.SetTheory.ZFASet.IsInfiniteIn`,
   `PaperLib.SetTheory.ZFASet.IsAmorphousIn`, `PaperLib.SetTheory.ZFASet.IsDedekindInfiniteIn`,
   `PaperLib.SetTheory.ZFASet.IsDedekindFiniteIn`,
   `PaperLib.SetTheory.ZFASet.IsStrictLinearOrderZFA`,
   `PaperLib.SetTheory.ZFASet.IsLinearlyOrderableIn`,
   `PaperLib.SetTheory.ZFASet.IsWellOrderableIn`, `PaperLib.SetTheory.ZFASet.twoElementSubsets`,
   `PaperLib.SetTheory.ZFASet.IsChoiceFuncFor`, and `PaperLib.SetTheory.ZFASet.HasChoiceFuncIn`.
3. **Supported subsets and slices of `atomsSet U`**: characterization
   `PaperLib.SetTheory.ZFASet.isSupportedBy_top_atoms_subset_iff` (every `E`-supported subset of
   `atomsSet U` is either contained in `atomsSubset E` or contains all atoms outside `E`), the
   slice identity `PaperLib.SetTheory.ZFASet.supportedSlice_top_atomsSet`, and finiteness of finite
   atom subsets.
4. **Main properties of $\mathcal{V}_{F_0}$**: for infinite `U`, `atomsSet U` in
   `basicFraenkelModel U` is infinite, amorphous (every internal subset is finite or cofinite),
   Dedekind-finite, neither linearly orderable nor well-orderable, and neither
   `twoElementSubsets (atomsSet U)` nor the nonempty powerset of `atomsSet U` admits an internal
   choice function; for finite `U`, `basicFraenkelModel U = Set.univ` and `atomsSet U` is
   internally finite and well-orderable.

## Main definitions

* `PaperLib.SetTheory.ZFASet.finIdeal`, `PaperLib.SetTheory.ZFASet.basicFraenkelModel`.
* `PaperLib.SetTheory.ZFASet.IsInfiniteIn`, `PaperLib.SetTheory.ZFASet.IsAmorphousIn`,
  `PaperLib.SetTheory.ZFASet.IsDedekindInfiniteIn`,
  `PaperLib.SetTheory.ZFASet.IsDedekindFiniteIn`,
  `PaperLib.SetTheory.ZFASet.IsStrictLinearOrderZFA`,
  `PaperLib.SetTheory.ZFASet.IsLinearlyOrderableIn`,
  `PaperLib.SetTheory.ZFASet.IsWellOrderableIn`, `PaperLib.SetTheory.ZFASet.twoElementSubsets`,
  `PaperLib.SetTheory.ZFASet.IsChoiceFuncFor`, `PaperLib.SetTheory.ZFASet.HasChoiceFuncIn`.

## Main results

* `PaperLib.SetTheory.ZFASet.isNormalIdeal_finIdeal`,
  `PaperLib.SetTheory.ZFASet.isProperNormalIdeal_finIdeal_iff`,
  `PaperLib.SetTheory.ZFASet.powersetIn_basicFraenkelModel_mem`.
* `PaperLib.SetTheory.ZFASet.isSupportedBy_top_atoms_subset_iff`,
  `PaperLib.SetTheory.ZFASet.supportedSlice_top_atomsSet`,
  `PaperLib.SetTheory.ZFASet.supportedSlice_top_atomsSet_of_finite`,
  `PaperLib.SetTheory.ZFASet.atomsSubset_isZFAFinite_of_finite`.
* `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_isInfiniteIn`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_mem_powersetIn_atomsSet_iff`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_isAmorphousIn`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_isDedekindFiniteIn`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_not_isLinearlyOrderableIn`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_not_isWellOrderableIn`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_not_hasChoiceFuncIn_twoElementSubsets`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_not_hasChoiceFuncIn_nonempty_powerset`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_eq_univ_of_finite`,
  `PaperLib.SetTheory.ZFASet.basicFraenkel_atomsSet_isZFAFiniteIn_of_finite`.

## References

* A. Fraenkel, *Zu den Grundlagen der Cantor-Zermeloschen Mengenlehre*,
  Math. Ann. 86 (1922), 230–237, doi:10.1007/bf01457986.
* A. Mostowski, *Über die Unabhängigkeit des Wohlordnungssatzes vom Ordnungsprinzip*,
  Fund. Math. 32 (1939), 201–252, doi:10.4064/fm-32-1-201-252.
* T. J. Jech, *The Axiom of Choice*, Chapter 4, North-Holland, Amsterdam (1973),
  doi:10.1016/s0049-237x(08)x7090-9.
* P. Howard and J. E. Rubin, *Consequences of the Axiom of Choice*, American Mathematical Society,
  Providence, RI (1998), doi:10.1090/surv/059.
* L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*,
  Springer, London (2011), doi:10.1007/978-1-4471-2173-2.
-/

public section

universe u

namespace PaperLib.SetTheory

namespace ZFASet

/-! ### 1. Finite-subset ideal and the basic Fraenkel model -/

section FinIdealAndModel

variable {U : Type u}

/-- The ideal `finIdeal U` of all finite subsets of `U`. -/
def finIdeal (U : Type u) : Set (Set U) := {E : Set U | E.Finite}

theorem finIdeal_def (U : Type u) : finIdeal U = {E : Set U | E.Finite} := by rfl

@[simp, grind =] theorem mem_finIdeal_iff {E : Set U} : E ∈ finIdeal U ↔ E.Finite := by rfl

/-- `finIdeal U` is a normal ideal for the full permutation group `⊤ : Subgroup (Equiv.Perm U)`.
-/
theorem isNormalIdeal_finIdeal (U : Type u) :
    IsNormalIdeal (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) where
  empty_mem := Set.finite_empty
  subset_mem hE hFE := hE.subset hFE
  union_mem hE hF := hE.union hF
  singleton_mem _ := Set.finite_singleton _
  image_mem _ hE := hE.image _

/-- `finIdeal U` is a proper normal ideal for `⊤` if and only if `U` is infinite. -/
theorem isProperNormalIdeal_finIdeal_iff {U : Type u} :
    IsProperNormalIdeal (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) ↔ Infinite U := by
  rw [isProperNormalIdeal_iff, mem_finIdeal_iff, Set.finite_univ_iff, not_finite_iff_infinite,
    and_iff_right (isNormalIdeal_finIdeal U)]

/-- When `U` is infinite, `finIdeal U` is a proper normal ideal for `⊤`. -/
theorem isProperNormalIdeal_finIdeal (U : Type u) [Infinite U] :
    IsProperNormalIdeal (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) :=
  isProperNormalIdeal_finIdeal_iff.mpr ‹Infinite U›

/-- The basic Fraenkel permutation model $\mathcal{V}_{F_0} = \mathcal{V}(\mathrm{Perm}(U),
I_{\mathrm{fin}})$ of hereditarily finitely supported ZFA entities. -/
def basicFraenkelModel (U : Type u) : Set (ZFASet.{u} U) :=
  permModel (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U)

theorem basicFraenkelModel_def (U : Type u) :
    basicFraenkelModel U = permModel (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) := by rfl

@[grind =] theorem mem_basicFraenkelModel_iff {x : ZFASet.{u} U} :
    x ∈ basicFraenkelModel U ↔
      IsSymmetric (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) x ∧
        ∀ z ∈ transitiveClosure x, IsSymmetric (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) z := by
  rw [basicFraenkelModel_def, mem_permModel_iff_transitiveClosure]

/-- Recursive `∈`-characterization of membership in `basicFraenkelModel U`. -/
theorem mem_basicFraenkelModel_iff_mem {x : ZFASet.{u} U} :
    x ∈ basicFraenkelModel U ↔
      IsSymmetric (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) x ∧
        ∀ y ∈ x, y ∈ basicFraenkelModel U := by
  rw [basicFraenkelModel_def, mem_permModel_iff]

/-- `basicFraenkelModel U` is transitive along ZFA membership `∈`. -/
theorem mem_basicFraenkelModel_of_mem {x y : ZFASet.{u} U} (hx : x ∈ basicFraenkelModel U)
    (hy : y ∈ x) : y ∈ basicFraenkelModel U :=
  mem_permModel_of_mem hx hy

/-- `basicFraenkelModel U` is invariant under every atom permutation `π : Equiv.Perm U`. -/
theorem smul_mem_basicFraenkelModel (π : Equiv.Perm U) {x : ZFASet.{u} U}
    (hx : x ∈ basicFraenkelModel U) : π • x ∈ basicFraenkelModel U :=
  smul_mem_permModel (isNormalIdeal_finIdeal U) (Subgroup.mem_top π) hx

@[grind =] theorem smul_mem_basicFraenkelModel_iff (π : Equiv.Perm U) {x : ZFASet.{u} U} :
    π • x ∈ basicFraenkelModel U ↔ x ∈ basicFraenkelModel U :=
  smul_mem_permModel_iff (isNormalIdeal_finIdeal U) (Subgroup.mem_top π)

/-- Every atom belongs to `basicFraenkelModel U`. -/
theorem atom_mem_basicFraenkelModel (a : U) : atom a ∈ basicFraenkelModel U :=
  atom_mem_permModel (isNormalIdeal_finIdeal U) a

/-- The set `atomsSet U` of all atoms belongs to `basicFraenkelModel U`. -/
theorem atomsSet_mem_basicFraenkelModel (U : Type u) : atomsSet U ∈ basicFraenkelModel U :=
  atomsSet_mem_permModel (isNormalIdeal_finIdeal U)

/-- Every finite subset `atomsSubset E` of `atomsSet U` belongs to `basicFraenkelModel U`. -/
theorem atomsSubset_mem_basicFraenkelModel {E : Set U} (hE : E.Finite) :
    atomsSubset E ∈ basicFraenkelModel U :=
  atomsSubset_mem_permModel (isNormalIdeal_finIdeal U) (mem_finIdeal_iff.mpr hE)

/-- Every pure set `ofPure z` belongs to `basicFraenkelModel U`. -/
theorem ofPure_mem_basicFraenkelModel (z : ZFSet.{u}) :
    ofPure (U := U) z ∈ basicFraenkelModel U :=
  ofPure_mem_permModel (isNormalIdeal_finIdeal U) z

/-- The empty ZFA set `∅` belongs to `basicFraenkelModel U`. -/
theorem empty_mem_basicFraenkelModel (U : Type u) : (∅ : ZFASet.{u} U) ∈ basicFraenkelModel U :=
  empty_mem_permModel (isNormalIdeal_finIdeal U)

/-- Relativized powerset closure for `basicFraenkelModel U`. -/
theorem powersetIn_basicFraenkelModel_mem {x : ZFASet.{u} U} (hx : x ∈ basicFraenkelModel U) :
    powersetIn (basicFraenkelModel U) x ∈ basicFraenkelModel U :=
  powersetIn_mem_permModel (isNormalIdeal_finIdeal U) hx

/-- Absoluteness of finiteness inside `basicFraenkelModel U`. -/
theorem isZFAFiniteIn_basicFraenkelModel_iff {X : ZFASet.{u} U} (hX : X ∈ basicFraenkelModel U) :
    IsZFAFiniteIn (basicFraenkelModel U) X ↔ IsZFAFinite X :=
  isZFAFiniteIn_permModel_iff (isNormalIdeal_finIdeal U) hX

end FinIdealAndModel

/-! ### 2. Relativized ZFA model predicates -/

section RelativizedPredicates

variable {U : Type u}

/-- Relativized infiniteness inside a class `M`: `X` is a set in `M` that is not internally finite
in `M`. -/
def IsInfiniteIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  X ∈ M ∧ X.IsSet ∧ ¬ IsZFAFiniteIn M X

theorem isInfiniteIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsInfiniteIn M X = (X ∈ M ∧ X.IsSet ∧ ¬ IsZFAFiniteIn M X) := by rfl

@[grind =] theorem isInfiniteIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsInfiniteIn M X ↔ X ∈ M ∧ X.IsSet ∧ ¬ IsZFAFiniteIn M X := by rfl

/-- An internally infinite set in `M` belongs to `M`. -/
theorem IsInfiniteIn.mem {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} (hX : IsInfiniteIn M X) :
    X ∈ M := hX.1

/-- An internally infinite set in `M` is a ZFA set. -/
theorem IsInfiniteIn.isSet {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} (hX : IsInfiniteIn M X) :
    X.IsSet := hX.2.1

/-- An internally infinite set in `M` is not internally finite in `M`. -/
theorem IsInfiniteIn.not_isZFAFiniteIn {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U}
    (hX : IsInfiniteIn M X) : ¬ IsZFAFiniteIn M X := hX.2.2

/-- Relativized amorphicity inside `M`: `X` is internally infinite in `M`, and every subset
`B ∈ powersetIn M X` satisfies that either `B` or `X \ B` is internally finite in `M`. -/
def IsAmorphousIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  IsInfiniteIn M X ∧ ∀ B ∈ powersetIn M X, IsZFAFiniteIn M B ∨ IsZFAFiniteIn M (X \ B)

theorem isAmorphousIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsAmorphousIn M X =
      (IsInfiniteIn M X ∧ ∀ B ∈ powersetIn M X, IsZFAFiniteIn M B ∨ IsZFAFiniteIn M (X \ B)) := by
  rfl

@[grind =] theorem isAmorphousIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsAmorphousIn M X ↔
      IsInfiniteIn M X ∧ ∀ B ∈ powersetIn M X, IsZFAFiniteIn M B ∨ IsZFAFiniteIn M (X \ B) := by
  rfl

/-- Every set amorphous in `M` is infinite in `M`. -/
theorem IsAmorphousIn.isInfiniteIn {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U}
    (hX : IsAmorphousIn M X) : IsInfiniteIn M X := hX.1

/-- Every internal subset of an amorphous set in `M` is finite or cofinite in `M`. -/
theorem IsAmorphousIn.finite_or_sdiff_finite {M : Set (ZFASet.{u} U)} {X B : ZFASet.{u} U}
    (hX : IsAmorphousIn M X) (hB : B ∈ powersetIn M X) :
    IsZFAFiniteIn M B ∨ IsZFAFiniteIn M (X \ B) := hX.2 B hB

/-- Relativized Dedekind-infiniteness inside `M`: `X` is a set in `M` admitting an internal
injection `ofPure ZFSet.omega ↪ X` in `M`. -/
def IsDedekindInfiniteIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  X ∈ M ∧ X.IsSet ∧ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f

theorem isDedekindInfiniteIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsDedekindInfiniteIn M X =
      (X ∈ M ∧ X.IsSet ∧ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f) := by rfl

@[grind =] theorem isDedekindInfiniteIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsDedekindInfiniteIn M X ↔
      X ∈ M ∧ X.IsSet ∧ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f := by rfl

/-- Relativized Dedekind-finiteness inside `M`: `X` is a set in `M` admitting no internal
injection `ofPure ZFSet.omega ↪ X` in `M`. -/
def IsDedekindFiniteIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  X ∈ M ∧ X.IsSet ∧ ¬ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f

theorem isDedekindFiniteIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsDedekindFiniteIn M X =
      (X ∈ M ∧ X.IsSet ∧ ¬ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f) := by rfl

@[grind =] theorem isDedekindFiniteIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsDedekindFiniteIn M X ↔
      X ∈ M ∧ X.IsSet ∧ ¬ ∃ f ∈ M, IsZFAInjection (ofPure ZFSet.omega) X f := by rfl

/-- A set `X ∈ M` is Dedekind-finite in `M` if and only if it is not Dedekind-infinite in `M`. -/
theorem isDedekindFiniteIn_iff_not_isDedekindInfiniteIn {M : Set (ZFASet.{u} U)}
    {X : ZFASet.{u} U} :
    IsDedekindFiniteIn M X ↔ X ∈ M ∧ X.IsSet ∧ ¬ IsDedekindInfiniteIn M X := by
  rw [isDedekindFiniteIn_iff, isDedekindInfiniteIn_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ⟨_, _, h⟩ ↦ h3 h⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 ⟨h1, h2, h⟩⟩⟩

/-- Any ZFA set admitting an internal injection into a ZFA-finite set is itself ZFA-finite. -/
theorem IsZFAInjection.isZFAFinite_dom {A B f : ZFASet.{u} U} (hf : IsZFAInjection A B f)
    (hA : A.IsSet) (hB : IsZFAFinite B) : IsZFAFinite A := by
  have hBfin : {z : ZFASet.{u} U | z ∈ B}.Finite := (isZFAFinite_iff_finite.mp hB).2
  have : Finite {z : ZFASet.{u} U | z ∈ B} := hBfin.to_subtype
  let g : {x : ZFASet.{u} U | x ∈ A} → {y : ZFASet.{u} U | y ∈ B} :=
    fun x ↦ ⟨zfaApp f x.1, hf.isZFAFunc.zfaApp_mem x.2⟩
  have hg : Function.Injective g := fun x₁ x₂ hEq ↦ by
    have hApp : zfaApp f x₁.1 = zfaApp f x₂.1 := congrArg Subtype.val hEq
    exact Subtype.ext ((hf.zfaApp_inj_iff x₁.2 x₂.2).mp hApp)
  have : Finite {x : ZFASet.{u} U | x ∈ A} := Finite.of_injective g hg
  exact isZFAFinite_iff_finite.mpr ⟨hA, Set.toFinite {x : ZFASet.{u} U | x ∈ A}⟩

/-- Every internally finite set in `M` is Dedekind-finite in `M`. -/
theorem IsZFAFiniteIn.isDedekindFiniteIn {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U}
    (hX : IsZFAFiniteIn M X) : IsDedekindFiniteIn M X := by
  obtain ⟨hXM, hXSet, n, b, _, hb⟩ := isZFAFiniteIn_iff.mp hX
  refine ⟨hXM, hXSet, fun ⟨f, _, hf⟩ ↦ ?_⟩
  exact not_isZFAFinite_omega
    (hf.isZFAFinite_dom (isSet_ofPure _) (isZFAFinite_iff.mpr ⟨hXSet, n, b, hb⟩))

/-- Every Dedekind-infinite set in `M` is infinite in `M`. -/
theorem IsDedekindInfiniteIn.isInfiniteIn {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U}
    (hX : IsDedekindInfiniteIn M X) : IsInfiniteIn M X :=
  ⟨hX.1, hX.2.1, fun hfin ↦ hfin.isDedekindFiniteIn.2.2 hX.2.2⟩

/-- Internal strict linear ordering `R` on a ZFA element `X`, represented as an irreflexive,
transitive, trichotomous relation `R ⊆ prod X X`. -/
def IsStrictLinearOrderZFA (X R : ZFASet.{u} U) : Prop :=
  R.IsSet ∧ (∀ p ∈ R, p ∈ prod X X) ∧ (∀ x ∈ X, pair x x ∉ R) ∧
    (∀ x y z, pair x y ∈ R → pair y z ∈ R → pair x z ∈ R) ∧
    (∀ x ∈ X, ∀ y ∈ X, x = y ∨ pair x y ∈ R ∨ pair y x ∈ R)

theorem isStrictLinearOrderZFA_def (X R : ZFASet.{u} U) :
    IsStrictLinearOrderZFA X R =
      (R.IsSet ∧ (∀ p ∈ R, p ∈ prod X X) ∧ (∀ x ∈ X, pair x x ∉ R) ∧
        (∀ x y z, pair x y ∈ R → pair y z ∈ R → pair x z ∈ R) ∧
        (∀ x ∈ X, ∀ y ∈ X, x = y ∨ pair x y ∈ R ∨ pair y x ∈ R)) := by rfl

@[grind =] theorem isStrictLinearOrderZFA_iff {X R : ZFASet.{u} U} :
    IsStrictLinearOrderZFA X R ↔
      R.IsSet ∧ (∀ p ∈ R, p ∈ prod X X) ∧ (∀ x ∈ X, pair x x ∉ R) ∧
        (∀ x y z, pair x y ∈ R → pair y z ∈ R → pair x z ∈ R) ∧
        (∀ x ∈ X, ∀ y ∈ X, x = y ∨ pair x y ∈ R ∨ pair y x ∈ R) := by rfl

/-- Strict linear orderings are invariant under the permutation action on `(X, R)`. -/
@[simp, grind =] theorem isStrictLinearOrderZFA_smul_iff {π : Equiv.Perm U}
    {X R : ZFASet.{u} U} :
    IsStrictLinearOrderZFA (π • X) (π • R) ↔ IsStrictLinearOrderZFA X R := by
  have hdir : ∀ (σ : Equiv.Perm U) {A S : ZFASet.{u} U},
      IsStrictLinearOrderZFA A S → IsStrictLinearOrderZFA (σ • A) (σ • S) := by
    intro σ A S ⟨hSet, hsub, hirr, htrans, htri⟩
    refine ⟨hSet.smul σ, fun p hp ↦ ?_, fun x hx hxx ↦ ?_, fun x y z hxy hyz ↦ ?_,
      fun x hx y hy ↦ ?_⟩
    · rw [← smul_prod, mem_smul_iff]
      exact hsub _ (mem_smul_iff.mp hp)
    · rw [pair_mem_smul_iff] at hxx
      exact hirr (σ⁻¹ • x) (mem_smul_iff.mp hx) hxx
    · rw [pair_mem_smul_iff] at hxy hyz ⊢
      exact htrans _ _ _ hxy hyz
    · rcases htri (σ⁻¹ • x) (mem_smul_iff.mp hx) (σ⁻¹ • y) (mem_smul_iff.mp hy) with
          hEq | hlt | hgt
      · exact Or.inl (smul_injective σ⁻¹ hEq)
      · exact Or.inr (Or.inl (pair_mem_smul_iff.mpr hlt))
      · exact Or.inr (Or.inr (pair_mem_smul_iff.mpr hgt))
  refine ⟨fun h ↦ ?_, hdir π⟩
  simpa using hdir π⁻¹ h

/-- Relativized linear orderability inside `M`: `X` is a set in `M` admitting an internal strict
linear order `R ∈ M`. -/
def IsLinearlyOrderableIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R

theorem isLinearlyOrderableIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsLinearlyOrderableIn M X = (X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R) := by rfl

@[grind =] theorem isLinearlyOrderableIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsLinearlyOrderableIn M X ↔ X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R := by rfl

/-- Relativized well-orderability inside `M`: `X` is a set in `M` admitting an internal strict
linear order `R ∈ M` such that every nonempty internal subset `S ∈ powersetIn M X` has an
`R`-least element. -/
def IsWellOrderableIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : Prop :=
  X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R ∧
    ∀ S ∈ powersetIn M X, S ≠ ∅ → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → pair m y ∈ R

theorem isWellOrderableIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    IsWellOrderableIn M X =
      (X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R ∧
        ∀ S ∈ powersetIn M X, S ≠ ∅ → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → pair m y ∈ R) := by rfl

@[grind =] theorem isWellOrderableIn_iff {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U} :
    IsWellOrderableIn M X ↔
      X ∈ M ∧ X.IsSet ∧ ∃ R ∈ M, IsStrictLinearOrderZFA X R ∧
        ∀ S ∈ powersetIn M X, S ≠ ∅ → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → pair m y ∈ R := by rfl

/-- Every set well-orderable in `M` is linearly orderable in `M`. -/
theorem IsWellOrderableIn.isLinearlyOrderableIn {M : Set (ZFASet.{u} U)} {X : ZFASet.{u} U}
    (hX : IsWellOrderableIn M X) : IsLinearlyOrderableIn M X :=
  let ⟨hXM, hXSet, R, hRM, hR, _⟩ := hX
  ⟨hXM, hXSet, R, hRM, hR⟩

/-- The ZFA set `twoElementSubsets X` of all 2-element unordered pairs `{a, b}` of distinct
members `a ≠ b` of `X`. -/
def twoElementSubsets (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powerset X) fun p ↦ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ p = {a, b}

theorem twoElementSubsets_def (X : ZFASet.{u} U) :
    twoElementSubsets X = sep (powerset X) fun p ↦ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ p = {a, b} := by
  rfl

@[simp] theorem isSet_twoElementSubsets (X : ZFASet.{u} U) : (twoElementSubsets X).IsSet :=
  isSet_sep _ _

@[simp] theorem not_isAtom_twoElementSubsets (X : ZFASet.{u} U) :
    ¬ (twoElementSubsets X).IsAtom := isSet_iff_not_isAtom.mp (isSet_twoElementSubsets X)

@[grind =] theorem mem_twoElementSubsets_iff {X p : ZFASet.{u} U} :
    p ∈ twoElementSubsets X ↔ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ p = {a, b} := by
  rw [twoElementSubsets_def, mem_sep_iff, mem_powerset_iff, and_iff_right_iff_imp]
  rintro ⟨a, ha, b, hb, _, rfl⟩
  refine ⟨isSet_insert a {b}, fun w hw ↦ ?_⟩
  rw [← upair_eq] at hw
  rcases mem_upair_iff.mp hw with rfl | rfl
  · exact ha
  · exact hb

@[simp, grind =] theorem smul_twoElementSubsets (π : Equiv.Perm U) (X : ZFASet.{u} U) :
    π • twoElementSubsets X = twoElementSubsets (π • X) := by
  refine ext_of_isSet ((isSet_twoElementSubsets X).smul π) (isSet_twoElementSubsets _) fun p ↦ ?_
  rw [mem_smul_iff, mem_twoElementSubsets_iff, mem_twoElementSubsets_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab, hEq⟩
    refine ⟨π • a, smul_mem_smul_iff.mpr ha, π • b, smul_mem_smul_iff.mpr hb,
      fun h ↦ hab (smul_injective π h), ?_⟩
    rw [← smul_upair, ← hEq, smul_inv_smul]
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨π⁻¹ • a, mem_smul_iff.mp ha, π⁻¹ • b, mem_smul_iff.mp hb,
      fun h ↦ hab (smul_injective π⁻¹ h), by rw [smul_upair]⟩

/-- For any normal ideal `(G, I)` and `X ∈ permModel G I`, `twoElementSubsets X` belongs to
`permModel G I`. -/
theorem twoElementSubsets_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    twoElementSubsets X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff_transitiveClosure.mp hX).1
  refine mem_permModel_iff.mpr
    ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rw [smul_twoElementSubsets, hXE.smul_eq hπ]
  · obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_twoElementSubsets_iff.mp hp
    exact upair_mem_permModel hI (mem_permModel_of_mem hX ha) (mem_permModel_of_mem hX hb)

/-- The set `twoElementSubsets (atomsSet U)` of 2-element sets of atoms belongs to
`basicFraenkelModel U`. -/
theorem twoElementSubsets_atomsSet_mem_basicFraenkel (U : Type u) :
    twoElementSubsets (atomsSet U) ∈ basicFraenkelModel U :=
  twoElementSubsets_mem_permModel (isNormalIdeal_finIdeal U) (atomsSet_mem_basicFraenkelModel U)

/-- Predicate asserting that `c` is an internal ZFA choice function for the family `F`:
`c : F → ⋃₀ F` is an internal function with `zfaApp c S ∈ S` for every `S ∈ F`. -/
def IsChoiceFuncFor (F c : ZFASet.{u} U) : Prop :=
  IsZFAFunc F (sUnion F) c ∧ ∀ S ∈ F, zfaApp c S ∈ S

theorem isChoiceFuncFor_def (F c : ZFASet.{u} U) :
    IsChoiceFuncFor F c = (IsZFAFunc F (sUnion F) c ∧ ∀ S ∈ F, zfaApp c S ∈ S) := by rfl

@[grind =] theorem isChoiceFuncFor_iff {F c : ZFASet.{u} U} :
    IsChoiceFuncFor F c ↔ IsZFAFunc F (sUnion F) c ∧ ∀ S ∈ F, zfaApp c S ∈ S := by rfl

/-- An internal choice function `c` for `F` is an internal ZFA function `F → sUnion F`. -/
theorem IsChoiceFuncFor.isZFAFunc {F c : ZFASet.{u} U} (hc : IsChoiceFuncFor F c) :
    IsZFAFunc F (sUnion F) c := hc.1

/-- An internal choice function `c` selects a member `zfaApp c S ∈ S` for each `S ∈ F`. -/
theorem IsChoiceFuncFor.zfaApp_mem {F c S : ZFASet.{u} U} (hc : IsChoiceFuncFor F c)
    (hS : S ∈ F) : zfaApp c S ∈ S := hc.2 S hS

/-- Relativized existence of an internal choice function `c ∈ M` for `F` inside `M`. -/
def HasChoiceFuncIn (M : Set (ZFASet.{u} U)) (F : ZFASet.{u} U) : Prop :=
  ∃ c ∈ M, IsChoiceFuncFor F c

theorem hasChoiceFuncIn_def (M : Set (ZFASet.{u} U)) (F : ZFASet.{u} U) :
    HasChoiceFuncIn M F = (∃ c ∈ M, IsChoiceFuncFor F c) := by rfl

@[grind =] theorem hasChoiceFuncIn_iff {M : Set (ZFASet.{u} U)} {F : ZFASet.{u} U} :
    HasChoiceFuncIn M F ↔ ∃ c ∈ M, IsChoiceFuncFor F c := by rfl

end RelativizedPredicates

/-! ### 3. `E`-supported subsets and slices of `atomsSet U` -/

section SupportedSubsetsAndSlices

variable {U : Type u}

/-- A ZFA subset `B` of `atomsSet U` is `E`-supported relative to `⊤ : Subgroup (Equiv.Perm U)`
if and only if either `B` is contained in `atomsSubset E` or `B` contains every atom outside `E`.
This holds unconditionally for every `E : Set U` without requiring `E.Finite`. -/
theorem isSupportedBy_top_atoms_subset_iff {E : Set U} {B : ZFASet.{u} U} (hB : B.IsSet)
    (hsub : ∀ z ∈ B, z ∈ atomsSet U) :
    IsSupportedBy (⊤ : Subgroup (Equiv.Perm U)) E B ↔
      (∀ u : U, atom u ∈ B → u ∈ E) ∨ (∀ u : U, u ∉ E → atom u ∈ B) := by
  classical
  refine ⟨fun hsup ↦ ?_, fun hcase ↦ isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨⟨a, haB, haE⟩, ⟨b, hbE, hbB⟩⟩ := hnot
    have hswap : Equiv.swap a b ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E := by
      refine mem_fixSubgroup_iff.mpr ⟨Subgroup.mem_top _, fun u huE ↦
        Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩
      · exact fun h ↦ haE (h ▸ huE)
      · exact fun h ↦ hbE (h ▸ huE)
    have hmem : Equiv.swap a b • atom a ∈ Equiv.swap a b • B := smul_mem_smul_iff.mpr haB
    rw [hsup.smul_eq hswap, smul_atom, Equiv.swap_apply_left] at hmem
    exact hbB hmem
  · have hπfix : ∀ u ∈ E, π u = u := (mem_fixSubgroup_iff.mp hπ).2
    have hfix : ∀ u ∈ E, π⁻¹ u = u := fun u hu ↦ by
      simpa using (congrArg (⇑π⁻¹) (hπfix u hu)).symm
    have hnotE_iff : ∀ {σ : Equiv.Perm U} {u : U},
        (∀ v ∈ E, σ v = v) → (σ u ∈ E ↔ u ∈ E) := by
      intro σ u hσ
      refine ⟨fun hσu ↦ ?_, fun hu ↦ by rw [hσ u hu]; exact hu⟩
      have hEq : σ (σ u) = σ u := hσ (σ u) hσu
      rw [σ.injective hEq] at hσu
      exact hσu
    refine ext_of_isSet (hB.smul π) hB fun z ↦ ?_
    rw [mem_smul_iff]
    rcases hcase with hIn | hOut
    · refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨u, hzu⟩ := mem_atomsSet_iff.mp (hsub (π⁻¹ • z) hz)
        have huB : atom u ∈ B := hzu ▸ hz
        have huE : u ∈ E := hIn u huB
        have hzEq : z = atom u := by
          have := congrArg (π • ·) hzu
          simpa [smul_atom, hπfix u huE] using this
        rwa [hzEq]
      · obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp (hsub z hz)
        have huE : u ∈ E := hIn u hz
        rwa [smul_atom, hfix u huE]
    · refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨u, hzu⟩ := mem_atomsSet_iff.mp (hsub (π⁻¹ • z) hz)
        have hzEq : z = atom (π u) := by
          have := congrArg (π • ·) hzu
          simpa [smul_atom] using this
        by_cases huE : u ∈ E
        · rw [hzEq, hπfix u huE, ← hzu]
          exact hz
        · rw [hzEq]
          exact hOut (π u) fun hmem ↦ huE ((hnotE_iff hπfix).mp hmem)
      · obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp (hsub z hz)
        by_cases huE : u ∈ E
        · rwa [smul_atom, hfix u huE]
        · rw [smul_atom]
          exact hOut (π⁻¹ u) fun hmem ↦ huE ((hnotE_iff hfix).mp hmem)

/-- When the complement `(Eᶜ : Set U)` is nontrivial (has at least two elements), the
`E`-supported slice of `atomsSet U` relative to `⊤` equals `atomsSubset E`. -/
theorem supportedSlice_top_atomsSet {E : Set U} (hEc : (Eᶜ : Set U).Nontrivial) :
    supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (atomsSet U) = atomsSubset E := by
  classical
  refine ext_of_isSet (isSet_supportedSlice _ _ _) (isSet_atomsSubset _) fun x ↦ ?_
  rw [mem_supportedSlice_iff, mem_atomsSet_iff, mem_atomsSubset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, rfl⟩, hsup⟩
    refine ⟨u, ?_, rfl⟩
    by_contra huE
    obtain ⟨v, hvE, hvu⟩ := hEc.exists_ne u
    have hswap : Equiv.swap u v ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E := by
      refine mem_fixSubgroup_iff.mpr ⟨Subgroup.mem_top _, fun w hwE ↦
        Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩
      · exact fun h ↦ huE (h ▸ hwE)
      · exact fun h ↦ hvE (h ▸ hwE)
    have hfix := hsup.smul_eq hswap
    rw [smul_atom, Equiv.swap_apply_left, atom_inj] at hfix
    exact hvu hfix
  · rintro ⟨u, huE, rfl⟩
    refine ⟨⟨u, rfl⟩, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩
    rw [smul_atom, (mem_fixSubgroup_iff.mp hπ).2 u huE]

/-- For infinite `U` and finite `E : Set U`, the `E`-supported slice of `atomsSet U` relative to
`⊤` equals `atomsSubset E`. -/
theorem supportedSlice_top_atomsSet_of_finite [Infinite U] {E : Set U} (hE : E.Finite) :
    supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (atomsSet U) = atomsSubset E :=
  supportedSlice_top_atomsSet
    (Set.compl_eq_univ_sdiff E ▸ (Set.infinite_univ.sdiff hE).nontrivial)

/-- Every finite subset `E : Set U` gives an internally finite ZFA set `atomsSubset E`. -/
theorem atomsSubset_isZFAFinite_of_finite {E : Set U} (hE : E.Finite) :
    IsZFAFinite (atomsSubset E) := by
  refine isZFAFinite_iff_finite.mpr ⟨isSet_atomsSubset E, (hE.image atom).subset fun z hz ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_atomsSubset_iff.mp hz
  exact ⟨u, hu, rfl⟩

/-- For every finite `E : Set U`, the `E`-supported slice of `atomsSet U` relative to `⊤` is
internally ZFA-finite. -/
theorem isZFAFinite_supportedSlice_top_atomsSet {E : Set U} (hE : E.Finite) :
    IsZFAFinite (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (atomsSet U)) := by
  by_cases hEc : (Eᶜ : Set U).Nontrivial
  · rw [supportedSlice_top_atomsSet hEc]
    exact atomsSubset_isZFAFinite_of_finite hE
  · have hSub : (Eᶜ : Set U).Subsingleton := fun _ ha _ hb ↦
      by_contra fun hab ↦ hEc ⟨_, ha, _, hb, hab⟩
    have hUniv : (Set.univ : Set U).Finite := by
      rw [← Set.union_compl_self E]
      exact hE.union hSub.finite
    have hAtomsFin : IsZFAFinite (atomsSet U) := by
      rw [← atomsSubset_univ]
      exact atomsSubset_isZFAFinite_of_finite hUniv
    exact hAtomsFin.subset (isSet_supportedSlice _ _ _) fun z hz ↦
      (mem_supportedSlice_iff.mp hz).1

end SupportedSubsetsAndSlices

/-! ### 4. Main properties of the basic Fraenkel model -/

section MainTheorems

variable {U : Type u}

/-- When `U` is infinite, `atomsSet U` is not internally finite in the ambient ZFA universe. -/
theorem not_isZFAFinite_atomsSet [Infinite U] : ¬ IsZFAFinite (atomsSet U) := by
  intro hfin
  have hSetFin : {z : ZFASet.{u} U | z ∈ atomsSet U}.Finite :=
    (isZFAFinite_iff_finite.mp hfin).2
  have : Finite {z : ZFASet.{u} U | z ∈ atomsSet U} := hSetFin.to_subtype
  have hinj : Function.Injective (fun u : U ↦
      (⟨atom u, atom_mem_atomsSet u⟩ : {z : ZFASet.{u} U | z ∈ atomsSet U})) :=
    fun _ _ h ↦ atom_injective (congrArg Subtype.val h)
  exact (not_finite_iff_infinite.mpr ‹Infinite U›) (Finite.of_injective _ hinj)

/-- For infinite `U`, `atomsSet U` is internally infinite in `basicFraenkelModel U`. -/
theorem basicFraenkel_atomsSet_isInfiniteIn [Infinite U] :
    IsInfiniteIn (basicFraenkelModel U) (atomsSet U) := by
  refine ⟨atomsSet_mem_basicFraenkelModel U, isSet_atomsSet, fun hfin ↦ ?_⟩
  exact not_isZFAFinite_atomsSet
    ((isZFAFiniteIn_basicFraenkelModel_iff (atomsSet_mem_basicFraenkelModel U)).mp hfin)

/-- Characterization of subsets of `atomsSet U` inside `basicFraenkelModel U`: a ZFA entity `B`
belongs to `powersetIn (basicFraenkelModel U) (atomsSet U)` if and only if `B` is a set of atoms
that is either finite or cofinite in `atomsSet U`. -/
theorem basicFraenkel_mem_powersetIn_atomsSet_iff {B : ZFASet.{u} U} :
    B ∈ powersetIn (basicFraenkelModel U) (atomsSet U) ↔
      B.IsSet ∧ (∀ z ∈ B, z ∈ atomsSet U) ∧ (IsZFAFinite B ∨ IsZFAFinite (atomsSet U \ B)) := by
  rw [mem_powersetIn_iff]
  refine ⟨fun ⟨⟨hB, hsub⟩, hBM⟩ ↦ ⟨hB, hsub, ?_⟩, fun ⟨hB, hsub, hfin⟩ ↦ ⟨⟨hB, hsub⟩, ?_⟩⟩
  · obtain ⟨E, hE, hsup⟩ := isSymmetric_iff.mp (mem_basicFraenkelModel_iff.mp hBM).1
    rw [mem_finIdeal_iff] at hE
    rcases (isSupportedBy_top_atoms_subset_iff hB hsub).mp hsup with hIn | hOut
    · refine Or.inl ((atomsSubset_isZFAFinite_of_finite hE).subset hB fun z hz ↦ ?_)
      obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp (hsub z hz)
      exact atom_mem_atomsSubset_iff.mpr (hIn u hz)
    · refine Or.inr
        ((atomsSubset_isZFAFinite_of_finite hE).subset (isSet_sdiff _ _) fun z hz ↦ ?_)
      obtain ⟨hzA, hzB⟩ := mem_sdiff_iff.mp hz
      obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp hzA
      refine atom_mem_atomsSubset_iff.mpr ?_
      by_contra huE
      exact hzB (hOut u huE)
  · have hmemM : ∀ z ∈ B, z ∈ basicFraenkelModel U := fun z hz ↦ by
      obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp (hsub z hz)
      exact atom_mem_basicFraenkelModel u
    rcases hfin with hBfin | hCfin
    · exact hBfin.mem_permModel (isNormalIdeal_finIdeal U) hmemM
    · have hCmem : atomsSet U \ B ∈ basicFraenkelModel U :=
        hCfin.mem_permModel (isNormalIdeal_finIdeal U) fun z hz ↦
          mem_basicFraenkelModel_of_mem
            (atomsSet_mem_basicFraenkelModel U) (mem_sdiff_iff.mp hz).1
      have hBEq : B = atomsSet U \ (atomsSet U \ B) :=
        ext_of_isSet hB (isSet_sdiff _ _) fun z ↦ by
          rw [mem_sdiff_iff, mem_sdiff_iff]
          exact ⟨fun hz ↦ ⟨hsub z hz, fun ⟨_, h⟩ ↦ h hz⟩,
            fun ⟨_, h⟩ ↦ by_contra fun hzB ↦ h ⟨‹z ∈ atomsSet U›, hzB⟩⟩
      rw [hBEq]
      exact sdiff_mem_permModel
        (isNormalIdeal_finIdeal U) (atomsSet_mem_basicFraenkelModel U) hCmem

/-- For infinite `U`, `atomsSet U` is amorphous in `basicFraenkelModel U`: infinite in the model,
yet every internal subset of `atomsSet U` in the model is finite or cofinite in the model. -/
theorem basicFraenkel_atomsSet_isAmorphousIn [Infinite U] :
    IsAmorphousIn (basicFraenkelModel U) (atomsSet U) := by
  refine ⟨basicFraenkel_atomsSet_isInfiniteIn, fun B hB ↦ ?_⟩
  have hBM : B ∈ basicFraenkelModel U := (mem_powersetIn_iff.mp hB).2
  rcases (basicFraenkel_mem_powersetIn_atomsSet_iff.mp hB).2.2 with hBfin | hCfin
  · exact Or.inl ((isZFAFiniteIn_basicFraenkelModel_iff hBM).mpr hBfin)
  · have hCM : atomsSet U \ B ∈ basicFraenkelModel U :=
      sdiff_mem_permModel (isNormalIdeal_finIdeal U) (atomsSet_mem_basicFraenkelModel U) hBM
    exact Or.inr ((isZFAFiniteIn_basicFraenkelModel_iff hCM).mpr hCfin)

/-- The set `atomsSet U` of all atoms is Dedekind-finite in `basicFraenkelModel U` (for every
`U : Type u`). -/
theorem basicFraenkel_atomsSet_isDedekindFiniteIn :
    IsDedekindFiniteIn (basicFraenkelModel U) (atomsSet U) := by
  refine ⟨atomsSet_mem_basicFraenkelModel U, isSet_atomsSet, fun ⟨f, hfM, hf⟩ ↦ ?_⟩
  obtain ⟨E, hE, hsup⟩ := isSymmetric_iff.mp (mem_basicFraenkelModel_iff.mp hfM).1
  rw [mem_finIdeal_iff] at hE
  obtain ⟨hfFunc, hfInj⟩ := isZFAInjection_iff.mp hf
  obtain ⟨hfSet, hfSub, hfUniq⟩ := isZFAFunc_iff.mp hfFunc
  have hfSlice : IsZFAInjection (ofPure (U := U) ZFSet.omega)
      (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (atomsSet U)) f := by
    rw [isZFAInjection_iff, isZFAFunc_iff]
    refine ⟨⟨hfSet, fun p hp ↦ ?_, hfUniq⟩, hfInj⟩
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp (hfSub p hp)
    have hyEq : zfaApp f x = y := (hfFunc.pair_mem_iff hx).mp hp
    have hxSlice : x ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (ofPure ZFSet.omega) :=
      mem_supportedSlice_iff.mpr ⟨hx, isSupportedBy_iff.mpr fun π _ ↦
        ((isPure_ofPure ZFSet.omega).mem hx).smul_eq π⟩
    exact pair_mem_prod_iff.mpr
      ⟨hx, hyEq ▸ hsup.zfaApp_mem_supportedSlice hfFunc hxSlice⟩
  exact not_isZFAFinite_omega
    (hfSlice.isZFAFinite_dom (isSet_ofPure _) (isZFAFinite_supportedSlice_top_atomsSet hE))

/-- For infinite `U`, `atomsSet U` admits no internal strict linear ordering in
`basicFraenkelModel U`. -/
theorem basicFraenkel_atomsSet_not_isLinearlyOrderableIn [Infinite U] :
    ¬ IsLinearlyOrderableIn (basicFraenkelModel U) (atomsSet U) := by
  classical
  rintro ⟨_, _, R, hRM, hR⟩
  obtain ⟨E, hE, hsup⟩ := isSymmetric_iff.mp (mem_basicFraenkelModel_iff.mp hRM).1
  rw [mem_finIdeal_iff] at hE
  obtain ⟨a, haE, b, hbE, hab⟩ := (Set.infinite_univ.sdiff hE).nontrivial
  have hswap : Equiv.swap a b ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E := by
    refine mem_fixSubgroup_iff.mpr ⟨Subgroup.mem_top _, fun u huE ↦
      Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩
    · exact fun h ↦ haE.2 (h ▸ huE)
    · exact fun h ↦ hbE.2 (h ▸ huE)
  have hRfix : Equiv.swap a b • R = R := hsup.smul_eq hswap
  have hne : (atom a : ZFASet.{u} U) ≠ atom b := fun h ↦ hab (atom_injective h)
  rcases hR.2.2.2.2 (atom a) (atom_mem_atomsSet a) (atom b) (atom_mem_atomsSet b) with
      hEq | hlt | hgt
  · exact hne hEq
  · have hgt : pair (atom b) (atom a) ∈ R := by
      have hm : Equiv.swap a b • pair (atom a) (atom b) ∈ Equiv.swap a b • R :=
        smul_mem_smul_iff.mpr hlt
      rwa [hRfix, smul_pair, smul_atom, smul_atom, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hm
    exact hR.2.2.1 (atom a) (atom_mem_atomsSet a) (hR.2.2.2.1 _ _ _ hlt hgt)
  · have hlt : pair (atom a) (atom b) ∈ R := by
      have hm : Equiv.swap a b • pair (atom b) (atom a) ∈ Equiv.swap a b • R :=
        smul_mem_smul_iff.mpr hgt
      rwa [hRfix, smul_pair, smul_atom, smul_atom, Equiv.swap_apply_right,
        Equiv.swap_apply_left] at hm
    exact hR.2.2.1 (atom a) (atom_mem_atomsSet a) (hR.2.2.2.1 _ _ _ hlt hgt)

/-- For infinite `U`, `atomsSet U` admits no internal well-ordering in `basicFraenkelModel U`. -/
theorem basicFraenkel_atomsSet_not_isWellOrderableIn [Infinite U] :
    ¬ IsWellOrderableIn (basicFraenkelModel U) (atomsSet U) := fun hwo ↦
  basicFraenkel_atomsSet_not_isLinearlyOrderableIn hwo.isLinearlyOrderableIn

/-- For infinite `U`, any family `F` containing all 2-element subsets of `atomsSet U` admits no
internal choice function in `basicFraenkelModel U`. -/
theorem basicFraenkel_not_hasChoiceFuncIn_of_twoElementSubsets [Infinite U] {F : ZFASet.{u} U}
    (hF : ∀ S ∈ twoElementSubsets (atomsSet U), S ∈ F) :
    ¬ HasChoiceFuncIn (basicFraenkelModel U) F := by
  classical
  rintro ⟨c, hcM, hc⟩
  obtain ⟨E, hE, hsup⟩ := isSymmetric_iff.mp (mem_basicFraenkelModel_iff.mp hcM).1
  rw [mem_finIdeal_iff] at hE
  obtain ⟨a, haE, b, hbE, hab⟩ := (Set.infinite_univ.sdiff hE).nontrivial
  let S : ZFASet.{u} U := {atom a, atom b}
  have hS_two : S ∈ twoElementSubsets (atomsSet U) :=
    mem_twoElementSubsets_iff.mpr ⟨atom a, atom_mem_atomsSet a, atom b, atom_mem_atomsSet b,
      fun h ↦ hab (atom_injective h), rfl⟩
  have hS_mem : S ∈ F := hF S hS_two
  have hswap : Equiv.swap a b ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E := by
    refine mem_fixSubgroup_iff.mpr ⟨Subgroup.mem_top _, fun u huE ↦
      Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩
    · exact fun h ↦ haE.2 (h ▸ huE)
    · exact fun h ↦ hbE.2 (h ▸ huE)
  have hcfix : Equiv.swap a b • c = c := hsup.smul_eq hswap
  have hSfix : Equiv.swap a b • S = S := by
    dsimp only [S]
    rw [smul_upair, smul_atom, smul_atom, Equiv.swap_apply_left, Equiv.swap_apply_right,
      upair_comm]
  have hAppFix : Equiv.swap a b • zfaApp c S = zfaApp c S := by
    rw [smul_zfaApp hc.isZFAFunc.isZFAPartialFunc, hcfix, hSfix]
  have hAppMem : zfaApp c S = atom a ∨ zfaApp c S = atom b := by
    have hmem : zfaApp c S ∈ upair (atom a) (atom b) := by
      rw [upair_eq]
      exact hc.zfaApp_mem hS_mem
    exact mem_upair_iff.mp hmem
  rcases hAppMem with hEq | hEq
  · rw [hEq, smul_atom, Equiv.swap_apply_left, atom_inj] at hAppFix
    exact hab hAppFix.symm
  · rw [hEq, smul_atom, Equiv.swap_apply_right, atom_inj] at hAppFix
    exact hab hAppFix

/-- For infinite `U`, `twoElementSubsets (atomsSet U)` admits no internal choice function in
`basicFraenkelModel U`. -/
theorem basicFraenkel_not_hasChoiceFuncIn_twoElementSubsets [Infinite U] :
    ¬ HasChoiceFuncIn (basicFraenkelModel U) (twoElementSubsets (atomsSet U)) :=
  basicFraenkel_not_hasChoiceFuncIn_of_twoElementSubsets fun _ hS ↦ hS

/-- The family `powersetIn (basicFraenkelModel U) (atomsSet U) \ {∅}` of nonempty internal subsets
of `atomsSet U` belongs to `basicFraenkelModel U`, and each of its members is a nonempty ZFA set
in `basicFraenkelModel U`. -/
theorem nonempty_powersetIn_atomsSet_mem_basicFraenkel (U : Type u) :
    powersetIn (basicFraenkelModel U) (atomsSet U) \ {∅} ∈ basicFraenkelModel U ∧
      ∀ S ∈ powersetIn (basicFraenkelModel U) (atomsSet U) \ {∅},
        S ∈ basicFraenkelModel U ∧ S.IsSet ∧ S ≠ ∅ := by
  refine ⟨sdiff_mem_permModel (isNormalIdeal_finIdeal U)
      (powersetIn_basicFraenkelModel_mem (atomsSet_mem_basicFraenkelModel U))
      (singleton_mem_permModel (isNormalIdeal_finIdeal U) (empty_mem_basicFraenkelModel U)),
    fun S hS ↦ ?_⟩
  obtain ⟨hSpow, hSne⟩ := mem_sdiff_iff.mp hS
  obtain ⟨⟨hSSet, _⟩, hSM⟩ := mem_powersetIn_iff.mp hSpow
  exact ⟨hSM, hSSet, fun hEq ↦ hSne (mem_singleton_iff.mpr hEq)⟩

/-- For infinite `U`, the nonempty powerset `powersetIn (basicFraenkelModel U) (atomsSet U) \ {∅}`
admits no internal choice function in `basicFraenkelModel U`. -/
theorem basicFraenkel_not_hasChoiceFuncIn_nonempty_powerset [Infinite U] :
    ¬ HasChoiceFuncIn (basicFraenkelModel U)
        (powersetIn (basicFraenkelModel U) (atomsSet U) \ {∅}) := by
  refine basicFraenkel_not_hasChoiceFuncIn_of_twoElementSubsets fun S hS ↦ ?_
  obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_twoElementSubsets_iff.mp hS
  have hPairIn : ({a, b} : ZFASet.{u} U) ∈ basicFraenkelModel U :=
    upair_mem_permModel (isNormalIdeal_finIdeal U)
      (mem_basicFraenkelModel_of_mem (atomsSet_mem_basicFraenkelModel U) ha)
      (mem_basicFraenkelModel_of_mem (atomsSet_mem_basicFraenkelModel U) hb)
  refine mem_sdiff_iff.mpr ⟨mem_powersetIn_iff.mpr ⟨⟨isSet_insert a {b}, fun z hz ↦ ?_⟩, hPairIn⟩,
    fun hEmpty ↦ ?_⟩
  · rw [← upair_eq] at hz
    rcases mem_upair_iff.mp hz with rfl | rfl <;> assumption
  · have hEq : ({a, b} : ZFASet.{u} U) = ∅ := mem_singleton_iff.mp hEmpty
    have haMem : a ∈ ({a, b} : ZFASet.{u} U) := by
      rw [← upair_eq]; exact mem_upair_iff.mpr (Or.inl rfl)
    rw [hEq] at haMem
    exact notMem_empty a haMem

/-- Sharpness for finite `U`: when `U` is finite, `Set.univ ∈ finIdeal U`, so
`basicFraenkelModel U` collapses to the entire ambient universe `Set.univ`. -/
theorem basicFraenkel_eq_univ_of_finite [Finite U] :
    basicFraenkelModel U = (Set.univ : Set (ZFASet.{u} U)) := by
  ext x
  have hsym : ∀ z : ZFASet.{u} U, IsSymmetric (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U) z :=
    fun z ↦ isSymmetric_iff.mpr ⟨Set.univ, mem_finIdeal_iff.mpr Set.finite_univ,
      isSupportedBy_iff.mpr fun π hπ ↦ by
        have h1 : π = 1 := Equiv.ext fun u ↦ (mem_fixSubgroup_iff.mp hπ).2 u trivial
        rw [h1, one_smul]⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_basicFraenkelModel_iff.mpr ⟨hsym x, fun z _ ↦ hsym z⟩⟩

/-- When `U` is finite, `atomsSet U` is internally finite in `basicFraenkelModel U`. -/
theorem basicFraenkel_atomsSet_isZFAFiniteIn_of_finite [Finite U] :
    IsZFAFiniteIn (basicFraenkelModel U) (atomsSet U) := by
  rw [isZFAFiniteIn_basicFraenkelModel_iff (atomsSet_mem_basicFraenkelModel U),
    ← atomsSubset_univ]
  exact atomsSubset_isZFAFinite_of_finite Set.finite_univ

/-- Non-vacuity of `IsWellOrderableIn`: when `U` is finite, `atomsSet U` is well-orderable (and
hence linearly orderable) in `basicFraenkelModel U`. -/
theorem basicFraenkel_atomsSet_isWellOrderableIn_of_finite [Finite U] :
    IsWellOrderableIn (basicFraenkelModel U) (atomsSet U) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin U
  let R : ZFASet.{u} U := sep (prod (atomsSet U) (atomsSet U)) fun p ↦
    ∃ a b : U, p = pair (atom a) (atom b) ∧ e a < e b
  have hRM : R ∈ basicFraenkelModel U := by rw [basicFraenkel_eq_univ_of_finite]; trivial
  have hR_mem_iff : ∀ a b : U, pair (atom a) (atom b) ∈ R ↔ e a < e b := fun a b ↦ by
    dsimp only [R]
    rw [mem_sep_iff, pair_mem_prod_iff]
    refine ⟨fun ⟨_, a', b', hEq, hlt⟩ ↦ ?_, fun hlt ↦
      ⟨⟨atom_mem_atomsSet a, atom_mem_atomsSet b⟩, a, b, rfl, hlt⟩⟩
    obtain ⟨haEq, hbEq⟩ := pair_injective hEq
    cases atom_injective haEq
    cases atom_injective hbEq
    exact hlt
  refine ⟨atomsSet_mem_basicFraenkelModel U, isSet_atomsSet, R, hRM,
    ⟨isSet_sep _ _, fun p hp ↦ (mem_sep_iff.mp hp).1, fun x hx hxx ↦ ?_,
      fun x y z hxy hyz ↦ ?_, fun x hx y hy ↦ ?_⟩, fun S hS hSne ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mem_atomsSet_iff.mp hx
    exact lt_irrefl _ ((hR_mem_iff a a).mp hxx)
  · obtain ⟨_, a, b, hEq₁, hlt₁⟩ := mem_sep_iff.mp hxy
    obtain ⟨_, b', c, hEq₂, hlt₂⟩ := mem_sep_iff.mp hyz
    obtain ⟨rfl, rfl⟩ := pair_injective hEq₁
    obtain ⟨hbEq, rfl⟩ := pair_injective hEq₂
    cases atom_injective hbEq
    exact (hR_mem_iff a c).mpr (lt_trans hlt₁ hlt₂)
  · obtain ⟨a, rfl⟩ := mem_atomsSet_iff.mp hx
    obtain ⟨b, rfl⟩ := mem_atomsSet_iff.mp hy
    rcases lt_trichotomy (e a) (e b) with hlt | hEq | hgt
    · exact Or.inr (Or.inl ((hR_mem_iff a b).mpr hlt))
    · exact Or.inl (congrArg atom (e.injective hEq))
    · exact Or.inr (Or.inr ((hR_mem_iff b a).mpr hgt))
  · obtain ⟨⟨hSSet, hSsub⟩, _⟩ := mem_powersetIn_iff.mp hS
    have hexAtom : ∃ z, z ∈ S := by
      by_contra hnone
      push Not at hnone
      exact hSne (eq_empty_of_isSet_of_forall_notMem hSSet hnone)
    obtain ⟨z₀, hz₀⟩ := hexAtom
    obtain ⟨u₀, rfl⟩ := mem_atomsSet_iff.mp (hSsub z₀ hz₀)
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, atom (e.symm ⟨k, hk⟩) ∈ S
    have hexP : ∃ k : ℕ, P k := ⟨(e u₀).1, (e u₀).2, by simpa using hz₀⟩
    let k₀ : ℕ := Nat.find hexP
    have hk₀_spec : P k₀ := Nat.find_spec hexP
    let m : ZFASet.{u} U := atom (e.symm ⟨k₀, hk₀_spec.1⟩)
    refine ⟨m, hk₀_spec.2, fun y hyS hyne ↦ ?_⟩
    obtain ⟨v, rfl⟩ := mem_atomsSet_iff.mp (hSsub y hyS)
    have hPv : P (e v).1 := ⟨(e v).2, by simpa using hyS⟩
    have hle : k₀ ≤ (e v).1 := Nat.find_min' hexP hPv
    have hne_idx : k₀ ≠ (e v).1 := fun hEq ↦ by
      apply hyne
      change atom v = atom (e.symm ⟨k₀, hk₀_spec.1⟩)
      congr 1
      apply e.injective
      apply Fin.ext
      simpa using hEq.symm
    exact (hR_mem_iff (e.symm ⟨k₀, hk₀_spec.1⟩) v).mpr
      (by simpa [Fin.lt_def] using lt_of_le_of_ne hle hne_idx)

/-- Non-vacuity of `IsDedekindInfiniteIn`: `ofPure ZFSet.omega` is Dedekind-infinite in
`basicFraenkelModel U`. -/
theorem basicFraenkel_isDedekindInfiniteIn_omega (U : Type u) :
    IsDedekindInfiniteIn (basicFraenkelModel U) (ofPure (U := U) ZFSet.omega) :=
  ⟨ofPure_mem_basicFraenkelModel ZFSet.omega, isSet_ofPure _, zfaId (ofPure ZFSet.omega),
    zfaId_mem_permModel (isNormalIdeal_finIdeal U) (ofPure_mem_basicFraenkelModel ZFSet.omega),
    (isZFABijection_zfaId _).isZFAInjection⟩

/-- Concrete universe-polymorphic witness for the basic Fraenkel model: taking `U = ULift.{u} ℕ`
simultaneously exhibits properness of `finIdeal`, amorphicity and Dedekind-finiteness of
`atomsSet U`, failure of linear orderability and well-orderability of `atomsSet U`, and failure of
choice on both `twoElementSubsets (atomsSet U)` and the nonempty powerset of `atomsSet U`. -/
private theorem basicFraenkel_uliftNat_witness :
    IsProperNormalIdeal (⊤ : Subgroup (Equiv.Perm (ULift.{u} ℕ))) (finIdeal (ULift.{u} ℕ)) ∧
      atomsSet (ULift.{u} ℕ) ∈ basicFraenkelModel (ULift.{u} ℕ) ∧
      IsAmorphousIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      IsDedekindFiniteIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      ¬ IsLinearlyOrderableIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      ¬ IsWellOrderableIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      twoElementSubsets (atomsSet (ULift.{u} ℕ)) ∈ basicFraenkelModel (ULift.{u} ℕ) ∧
      ¬ HasChoiceFuncIn (basicFraenkelModel (ULift.{u} ℕ))
          (twoElementSubsets (atomsSet (ULift.{u} ℕ))) ∧
      (powersetIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) \ {∅} ∈
          basicFraenkelModel (ULift.{u} ℕ)) ∧
      ¬ HasChoiceFuncIn (basicFraenkelModel (ULift.{u} ℕ))
          (powersetIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) \ {∅}) :=
  ⟨isProperNormalIdeal_finIdeal (ULift.{u} ℕ),
    atomsSet_mem_basicFraenkelModel (ULift.{u} ℕ),
    basicFraenkel_atomsSet_isAmorphousIn,
    basicFraenkel_atomsSet_isDedekindFiniteIn,
    basicFraenkel_atomsSet_not_isLinearlyOrderableIn,
    basicFraenkel_atomsSet_not_isWellOrderableIn,
    twoElementSubsets_atomsSet_mem_basicFraenkel (ULift.{u} ℕ),
    basicFraenkel_not_hasChoiceFuncIn_twoElementSubsets,
    (nonempty_powersetIn_atomsSet_mem_basicFraenkel (ULift.{u} ℕ)).1,
    basicFraenkel_not_hasChoiceFuncIn_nonempty_powerset⟩

end MainTheorems

end ZFASet

end PaperLib.SetTheory
