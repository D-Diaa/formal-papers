module

public import PaperLib.Algebra.NonAssociative.MultiaryQuasigroup.Basic
public import PaperLib.Combinatorics.LatinSquare.Orthogonality

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Orthogonality of Multiary Operations and Latin Hypercube Transversals

Foundational theory of orthogonal `m`-tuples and `m`-sets of `m`-ary operations and Latin
transversals of multiary groupoids and Latin hypercubes:

1. **Orthogonal tuples and orthogonal sets (`evalTuple`, `IsOrthogonalTuple`,
   `IsOrthogonalTuple.equiv`, `IsOrthogonalTuple.pairwise_ne`, `IsOrthogonalTuple.injective`,
   `IsOrthogonalTuple.comp_perm`, `IsOrthogonalSet`, `isOrthogonalSet_range_iff`)**: joint
   evaluation map `\Phi_g : (Fin m → X) → (Fin m → X)`, automatic pairwise distinctness and
   injectivity over `[Nontrivial X]`, index-permutation invariance, and set-based characterization.
2. **Coordinate-bijective, symbol-bijective, and cardinality Latin transversals
   (`IsCoordinateTransversal`, `IsSymbolBijectiveLatinTransversal`,
   `IsCardinalityLatinTransversal`,
   `isSymbolBijectiveLatinTransversal_iff_isCardinalityLatinTransversal`,
   `isCardinalityLatinTransversal_iff_ncard`)**: general and finite-carrier characterizations of
   Latin transversals in multiary Cayley tables, including equivalence on `[Finite X]` and
   cardinality formulation via `Set.ncard`.
3. **Binary `m = 2` `LatinSquare` bridges (`isOrthogonalTuple_finTwo_iff`,
   `isSymbolBijectiveLatinTransversal_graph_iff`)**: exact correspondence with
   `AreOrthogonalArrays` and `IsLatinTransversal` from
   `PaperLib.Combinatorics.LatinSquare.Orthogonality`.
4. **`[Nontrivial]` separation witnesses on `ZMod 3` (`isOrthogonalTuple_zmodThreeLinear`,
   `not_isOrthogonalTuple_zmodThreeSame`, `isSymbolBijectiveLatinTransversal_zmodThreeAdd`,
   `not_isSymbolBijectiveLatinTransversal_zmodThreeAdd`)**.

## Main declarations

- `PaperLib.MultiaryOp.evalTuple`, `PaperLib.MultiaryOp.evalTuple_proj`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple`, `PaperLib.MultiaryOp.isOrthogonalTuple_proj`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple.equiv`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple.pairwise_ne`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple.injective`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple.comp_perm`,
  `PaperLib.MultiaryOp.isOrthogonalTuple_comp_perm_iff`,
  `PaperLib.MultiaryOp.IsOrthogonalSet`, `PaperLib.MultiaryOp.isOrthogonalSet_range_iff`,
  `PaperLib.MultiaryOp.IsOrthogonalTuple.isOrthogonalSet_range`: orthogonal tuples and sets.
- `PaperLib.MultiaryOp.IsCoordinateTransversal`,
  `PaperLib.MultiaryOp.IsSymbolBijectiveLatinTransversal`,
  `PaperLib.MultiaryOp.IsCardinalityLatinTransversal`,
  `PaperLib.MultiaryOp.isSymbolBijectiveLatinTransversal_iff_isCardinalityLatinTransversal`,
  `PaperLib.MultiaryOp.isCardinalityLatinTransversal_iff_ncard`: Latin hypercube transversals.
- `PaperLib.MultiaryOp.isOrthogonalTuple_finTwo_iff`,
  `PaperLib.MultiaryOp.isSymbolBijectiveLatinTransversal_graph_iff`: binary `m = 2` bridges to
  `AreOrthogonalArrays` and `IsLatinTransversal`.
- `PaperLib.MultiaryOp.isOrthogonalTuple_zmodThreeLinear`,
  `PaperLib.MultiaryOp.not_isOrthogonalTuple_zmodThreeSame`,
  `PaperLib.MultiaryOp.isSymbolBijectiveLatinTransversal_zmodThreeAdd`,
  `PaperLib.MultiaryOp.not_isSymbolBijectiveLatinTransversal_zmodThreeAdd`: `[Nontrivial]`
  witnesses on `ZMod 3`.
-/

public section

namespace PaperLib

namespace MultiaryOp

/-! ### Orthogonal tuples and orthogonal sets of `m`-ary operations -/

section OrthogonalTuplesAndSets

/-- Joint evaluation map `\Phi_g : (Fin m → X) → (Fin m → X)` associated with an `m`-tuple of
`m`-ary operations `g : Fin m → (Fin m → X) → X`. -/
@[expose] def evalTuple {m : ℕ} {X : Type*} (g : Fin m → (Fin m → X) → X) (a : Fin m → X) :
    Fin m → X :=
  fun i ↦ g i a

@[simp, grind =] theorem evalTuple_apply {m : ℕ} {X : Type*}
    (g : Fin m → (Fin m → X) → X) (a : Fin m → X) (i : Fin m) :
    evalTuple g a i = g i a := rfl

/-- The joint evaluation map of the coordinate projections `fun i a ↦ a i` is the identity. -/
theorem evalTuple_proj {m : ℕ} {X : Type*} :
    evalTuple (fun (i : Fin m) (a : Fin m → X) ↦ a i) = id := rfl

/-- An `m`-tuple `g : Fin m → (Fin m → X) → X` is orthogonal when its joint evaluation map
`evalTuple g : (Fin m → X) → (Fin m → X)` is a bijection. -/
@[expose] def IsOrthogonalTuple {m : ℕ} {X : Type*} (g : Fin m → (Fin m → X) → X) : Prop :=
  Function.Bijective (evalTuple g)

@[grind =] theorem isOrthogonalTuple_iff {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} :
    IsOrthogonalTuple g ↔ Function.Bijective (evalTuple g) := Iff.rfl

/-- The tuple of coordinate projections `fun i a ↦ a i` is always orthogonal. -/
theorem isOrthogonalTuple_proj {m : ℕ} {X : Type*} :
    IsOrthogonalTuple (fun (i : Fin m) (a : Fin m → X) ↦ a i) := by
  rw [isOrthogonalTuple_iff, evalTuple_proj]
  exact Function.bijective_id

/-- The bijection `(Fin m → X) ≃ (Fin m → X)` induced by an orthogonal `m`-tuple `g`. -/
noncomputable def IsOrthogonalTuple.equiv {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) :
    (Fin m → X) ≃ (Fin m → X) :=
  Equiv.ofBijective (evalTuple g) hg

@[simp] theorem IsOrthogonalTuple.equiv_apply {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) (a : Fin m → X) :
    hg.equiv a = evalTuple g a := by rfl

@[simp] theorem IsOrthogonalTuple.evalTuple_equiv_symm {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) (b : Fin m → X) :
    evalTuple g (hg.equiv.symm b) = b :=
  hg.equiv.apply_symm_apply b

@[simp] theorem IsOrthogonalTuple.equiv_symm_evalTuple {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) (a : Fin m → X) :
    hg.equiv.symm (evalTuple g a) = a :=
  hg.equiv.symm_apply_apply a

/-- Over a nontrivial carrier `X`, the entries of an orthogonal `m`-tuple `g` are pairwise
distinct. -/
theorem IsOrthogonalTuple.pairwise_ne {m : ℕ} {X : Type*} [Nontrivial X]
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) :
    Pairwise fun i j ↦ g i ≠ g j := by
  intro i j hij hEq
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  let b : Fin m → X := fun k ↦ if k = i then u else v
  obtain ⟨a, ha⟩ := hg.surjective b
  have hi : g i a = u := by
    have ha_i := congrFun ha i
    simpa [b] using ha_i
  have hj : g j a = v := by
    have ha_j := congrFun ha j
    simpa [b, hij.symm] using ha_j
  exact huv (hi.symm.trans ((congrFun hEq a).trans hj))

/-- Over a nontrivial carrier `X`, an orthogonal `m`-tuple `g` is injective. -/
theorem IsOrthogonalTuple.injective {m : ℕ} {X : Type*} [Nontrivial X]
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) :
    Function.Injective g :=
  fun _ _ hEq ↦ by_contra fun hij ↦ hg.pairwise_ne hij hEq

/-- Permuting the tuple index of an orthogonal `m`-tuple preserves orthogonality. -/
theorem IsOrthogonalTuple.comp_perm {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) (σ : Equiv.Perm (Fin m)) :
    IsOrthogonalTuple (g ∘ σ) := by
  let π : (Fin m → X) ≃ (Fin m → X) :=
    { toFun := fun b i ↦ b (σ i)
      invFun := fun b i ↦ b (σ.symm i)
      left_inv := fun b ↦ funext fun i ↦ congrArg b (σ.apply_symm_apply i)
      right_inv := fun b ↦ funext fun i ↦ congrArg b (σ.symm_apply_apply i) }
  have hcomp : evalTuple (g ∘ σ) = π ∘ evalTuple g := rfl
  rw [isOrthogonalTuple_iff, hcomp]
  exact π.bijective.comp hg

/-- Orthogonality of `g ∘ σ` implies orthogonality of `g` for any permutation `σ`. -/
theorem IsOrthogonalTuple.of_isOrthogonalTuple_comp_perm {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} {σ : Equiv.Perm (Fin m)}
    (hg : IsOrthogonalTuple (g ∘ σ)) : IsOrthogonalTuple g := by
  have heq : (g ∘ σ) ∘ σ.symm = g := funext fun i ↦ congrArg g (σ.apply_symm_apply i)
  rw [← heq]
  exact hg.comp_perm σ.symm

/-- Permuting the tuple index preserves and reflects orthogonality. -/
theorem isOrthogonalTuple_comp_perm_iff {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (σ : Equiv.Perm (Fin m)) :
    IsOrthogonalTuple (g ∘ σ) ↔ IsOrthogonalTuple g :=
  ⟨IsOrthogonalTuple.of_isOrthogonalTuple_comp_perm, fun hg ↦ hg.comp_perm σ⟩

/-- A subset `S ⊆ (Fin m → X) → X` is an orthogonal `m`-set when it is the range of some
injective orthogonal `m`-tuple. -/
def IsOrthogonalSet {m : ℕ} {X : Type*} (S : Set ((Fin m → X) → X)) : Prop :=
  ∃ g : Fin m → (Fin m → X) → X, Function.Injective g ∧ Set.range g = S ∧ IsOrthogonalTuple g

@[grind =] theorem isOrthogonalSet_iff {m : ℕ} {X : Type*}
    {S : Set ((Fin m → X) → X)} :
    IsOrthogonalSet S ↔
      ∃ g : Fin m → (Fin m → X) → X,
        Function.Injective g ∧ Set.range g = S ∧ IsOrthogonalTuple g := Iff.rfl

/-- The range of an injective `m`-tuple `g` is an orthogonal `m`-set iff `g` is orthogonal. -/
theorem isOrthogonalSet_range_iff {m : ℕ} {X : Type*}
    {g : Fin m → (Fin m → X) → X} (hinj : Function.Injective g) :
    IsOrthogonalSet (Set.range g) ↔ IsOrthogonalTuple g := by
  constructor
  · rintro ⟨g', hg'_inj, hg'_range, hg'_ort⟩
    let e₁ : Fin m ≃ Set.range g :=
      Equiv.ofBijective (Set.rangeFactorization g)
        ⟨fun i j h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    let e₂ : Fin m ≃ Set.range g :=
      Equiv.ofBijective (fun i ↦ ⟨g' i, hg'_range ▸ Set.mem_range_self i⟩)
        ⟨fun i j h ↦ hg'_inj (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
          rw [← hg'_range] at hy
          obtain ⟨i, hi⟩ := hy
          exact ⟨i, Subtype.ext hi⟩⟩
    let σ : Equiv.Perm (Fin m) := e₁.trans e₂.symm
    have hcomp : g = g' ∘ σ := funext fun i ↦
      (congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))).symm
    rw [hcomp]
    exact hg'_ort.comp_perm σ
  · intro hg
    exact ⟨g, hinj, rfl, hg⟩

/-- Over a nontrivial carrier `X`, the range of any orthogonal `m`-tuple `g` is an orthogonal
`m`-set. -/
theorem IsOrthogonalTuple.isOrthogonalSet_range {m : ℕ} {X : Type*} [Nontrivial X]
    {g : Fin m → (Fin m → X) → X} (hg : IsOrthogonalTuple g) :
    IsOrthogonalSet (Set.range g) :=
  ⟨g, hg.injective, rfl, hg⟩

end OrthogonalTuplesAndSets

/-! ### Coordinate-bijective, symbol-bijective, and cardinality Latin transversals -/

section Transversals

/-- A subset `T ⊆ (Fin m → X)` is a coordinate-bijective transversal when every restricted
coordinate projection `t ↦ t.1 k` (`k : Fin m`) is a bijection `T → X`. -/
def IsCoordinateTransversal {m : ℕ} {X : Type*} (T : Set (Fin m → X)) : Prop :=
  ∀ k : Fin m, Function.Bijective (fun t : T ↦ t.1 k)

@[grind =] theorem isCoordinateTransversal_iff {m : ℕ} {X : Type*}
    {T : Set (Fin m → X)} :
    IsCoordinateTransversal T ↔ ∀ k : Fin m, Function.Bijective (fun t : T ↦ t.1 k) := Iff.rfl

/-- A subset `T ⊆ (Fin m → X)` is a symbol-bijective Latin transversal of `(X, f)` when `T` is
a coordinate-bijective transversal and the restriction `t ↦ f t.1` is a bijection `T → X`. -/
def IsSymbolBijectiveLatinTransversal {m : ℕ} {X : Type*}
    (f : (Fin m → X) → X) (T : Set (Fin m → X)) : Prop :=
  IsCoordinateTransversal T ∧ Function.Bijective (fun t : T ↦ f t.1)

@[grind =] theorem isSymbolBijectiveLatinTransversal_iff {m : ℕ} {X : Type*}
    {f : (Fin m → X) → X} {T : Set (Fin m → X)} :
    IsSymbolBijectiveLatinTransversal f T ↔
      IsCoordinateTransversal T ∧ Function.Bijective (fun t : T ↦ f t.1) := Iff.rfl

/-- A subset `T ⊆ (Fin m → X)` is a cardinality-distinctness Latin transversal of `(X, f)` when
`T` is equipotent to `X`, every restricted coordinate projection `t ↦ t.1 k` is injective, and
`t ↦ f t.1` is injective. -/
def IsCardinalityLatinTransversal {m : ℕ} {X : Type*}
    (f : (Fin m → X) → X) (T : Set (Fin m → X)) : Prop :=
  Nonempty (T ≃ X) ∧ (∀ k : Fin m, Function.Injective (fun t : T ↦ t.1 k)) ∧
    Function.Injective (fun t : T ↦ f t.1)

@[grind =] theorem isCardinalityLatinTransversal_iff {m : ℕ} {X : Type*}
    {f : (Fin m → X) → X} {T : Set (Fin m → X)} :
    IsCardinalityLatinTransversal f T ↔
      Nonempty (T ≃ X) ∧ (∀ k : Fin m, Function.Injective (fun t : T ↦ t.1 k)) ∧
        Function.Injective (fun t : T ↦ f t.1) := Iff.rfl

/-- On a finite carrier `X`, symbol-bijective Latin transversals coincide with
cardinality-distinctness Latin transversals for every arity `m`. -/
theorem isSymbolBijectiveLatinTransversal_iff_isCardinalityLatinTransversal
    {m : ℕ} {X : Type*} [Finite X] {f : (Fin m → X) → X} {T : Set (Fin m → X)} :
    IsSymbolBijectiveLatinTransversal f T ↔ IsCardinalityLatinTransversal f T := by
  rw [isSymbolBijectiveLatinTransversal_iff, isCardinalityLatinTransversal_iff]
  constructor
  · rintro ⟨hcoord, hf⟩
    exact ⟨⟨Equiv.ofBijective _ hf⟩, fun k ↦ (hcoord k).injective, hf.injective⟩
  · rintro ⟨⟨e⟩, hcoord_inj, hf_inj⟩
    have bij_of_inj : ∀ φ : T → X, Function.Injective φ → Function.Bijective φ := fun φ hφ ↦ by
      have hcomp : φ = (φ ∘ e.symm) ∘ e := funext fun t ↦ congrArg φ (e.symm_apply_apply t).symm
      rw [hcomp]
      exact (Finite.injective_iff_bijective.mp (hφ.comp e.symm.injective)).comp e.bijective
    exact ⟨fun k ↦ bij_of_inj _ (hcoord_inj k), bij_of_inj _ hf_inj⟩

/-- On a finite carrier `X`, `T` is a cardinality-distinctness Latin transversal of `(X, f)`
if and only if `T.ncard = Nat.card X`, every coordinate projection on `T` is injective, and
`(f '' T).ncard = Nat.card X`. -/
theorem isCardinalityLatinTransversal_iff_ncard {m : ℕ} {X : Type*} [Finite X]
    {f : (Fin m → X) → X} {T : Set (Fin m → X)} :
    IsCardinalityLatinTransversal f T ↔
      T.ncard = Nat.card X ∧ (∀ k : Fin m, Function.Injective (fun t : T ↦ t.1 k)) ∧
        (f '' T).ncard = Nat.card X := by
  have hTfin : T.Finite := Set.toFinite T
  have : Finite T := hTfin.to_subtype
  have hImgFin : (f '' T).Finite := Set.toFinite (f '' T)
  have : Finite (f '' T) := hImgFin.to_subtype
  rw [isCardinalityLatinTransversal_iff]
  constructor
  · rintro ⟨⟨e⟩, hcoord, hf⟩
    have hTcard : T.ncard = Nat.card X := by
      rw [← Nat.card_coe_set_eq T, Nat.card_congr e]
    refine ⟨hTcard, hcoord, ?_⟩
    let φ : T → f '' T := fun t ↦ ⟨f t.1, Set.mem_image_of_mem f t.2⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun t₁ t₂ hEq ↦ hf (Subtype.ext_iff.mp hEq),
       fun ⟨_, t, ht, rfl⟩ ↦ ⟨⟨t, ht⟩, rfl⟩⟩
    rw [← Nat.card_coe_set_eq (f '' T), ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
      Nat.card_coe_set_eq T, hTcard]
  · rintro ⟨hTcard, hcoord, himg⟩
    have hcard_eq : Nat.card T = Nat.card X := by
      rw [Nat.card_coe_set_eq T, hTcard]
    have hnonempty : Nonempty (T ≃ X) := Finite.card_eq.mp hcard_eq
    let φ : T → f '' T := fun t ↦ ⟨f t.1, Set.mem_image_of_mem f t.2⟩
    have hφ_surj : Function.Surjective φ := fun ⟨_, t, ht, rfl⟩ ↦ ⟨⟨t, ht⟩, rfl⟩
    have hcard_img : Nat.card T = Nat.card (f '' T) := by
      rw [Nat.card_coe_set_eq T, Nat.card_coe_set_eq (f '' T), hTcard, himg]
    obtain ⟨eImg⟩ := Finite.card_eq.mp hcard_img
    have hφ_bij : Function.Bijective φ := by
      have hcomp : φ = (φ ∘ eImg.symm) ∘ eImg :=
        funext fun t ↦ congrArg φ (eImg.symm_apply_apply t).symm
      rw [hcomp]
      exact ⟨(Finite.injective_iff_surjective.mpr (hφ_surj.comp eImg.symm.surjective)).comp
        eImg.injective, (hφ_surj.comp eImg.symm.surjective).comp eImg.surjective⟩
    exact ⟨hnonempty, hcoord, fun t₁ t₂ hEq ↦ hφ_bij.injective (Subtype.ext hEq)⟩

end Transversals

/-! ### Binary `m = 2` bridges to `LatinSquare.Orthogonality` -/

section BinaryBridge

private lemma finTwo_eq_vec {X : Type*} (a : Fin 2 → X) : ![a 0, a 1] = a := by
  ext i; fin_cases i <;> rfl

/-- A pair `![g₀, g₁]` of binary operations is an orthogonal `2`-tuple if and only if
`finTwoOp g₀` and `finTwoOp g₁` are orthogonal arrays (`AreOrthogonalArrays`). -/
theorem isOrthogonalTuple_finTwo_iff {X : Type*} {g₀ g₁ : (Fin 2 → X) → X} :
    IsOrthogonalTuple ![g₀, g₁] ↔ AreOrthogonalArrays (finTwoOp g₀) (finTwoOp g₁) := by
  let e : (X × X) ≃ (Fin 2 → X) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun a ↦ (a 0, a 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := finTwo_eq_vec }
  have hcomp : (fun p : X × X ↦ (finTwoOp g₀ p.1 p.2, finTwoOp g₁ p.1 p.2)) =
      e.symm ∘ evalTuple ![g₀, g₁] ∘ e := by
    ext p <;> rfl
  rw [areOrthogonalArrays_iff, isOrthogonalTuple_iff, hcomp]
  constructor
  · intro h
    exact (e.symm.bijective.comp h).comp e.bijective
  · intro h
    have h' : evalTuple ![g₀, g₁] =
        e ∘ (e.symm ∘ evalTuple ![g₀, g₁] ∘ e) ∘ e.symm := by
      ext a i
      change evalTuple ![g₀, g₁] a i = e (e.symm (evalTuple ![g₀, g₁] (e (e.symm a)))) i
      rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [h']
    exact (e.bijective.comp h).comp e.symm.bijective

/-- The graph `Set.range fun x ↦ ![x, c x]` is a symbol-bijective Latin transversal of a binary
operation `f : (Fin 2 → X) → X` if and only if `IsLatinTransversal (finTwoOp f) c`. -/
theorem isSymbolBijectiveLatinTransversal_graph_iff {X : Type*}
    {f : (Fin 2 → X) → X} {c : X → X} :
    IsSymbolBijectiveLatinTransversal f (Set.range fun x : X ↦ ![x, c x]) ↔
      IsLatinTransversal (finTwoOp f) c := by
  let T : Set (Fin 2 → X) := Set.range fun x : X ↦ ![x, c x]
  let e : X ≃ T :=
    { toFun := fun x ↦ ⟨![x, c x], ⟨x, rfl⟩⟩
      invFun := fun t ↦ t.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, x, hx⟩ ↦ Subtype.ext (by
        cases hx
        rfl) }
  have h0 : (fun t : T ↦ t.1 0) = id ∘ e.symm := rfl
  have h1 : (fun t : T ↦ t.1 1) = c ∘ e.symm := by
    ext ⟨_, x, hx⟩
    cases hx
    rfl
  have hf : (fun t : T ↦ f t.1) = (fun x ↦ finTwoOp f x (c x)) ∘ e.symm := by
    ext ⟨_, x, hx⟩
    cases hx
    rfl
  rw [isSymbolBijectiveLatinTransversal_iff, isCoordinateTransversal_iff, Fin.forall_fin_two,
    isLatinTransversal_iff]
  change (Function.Bijective (fun t : T ↦ t.1 0) ∧ Function.Bijective (fun t : T ↦ t.1 1)) ∧
      Function.Bijective (fun t : T ↦ f t.1) ↔ _
  rw [h0, h1, hf]
  have hcomp_iff : ∀ {φ : X → X}, Function.Bijective (φ ∘ e.symm) ↔ Function.Bijective φ := by
    intro φ
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp e.symm.bijective⟩
    have hφ : φ = (φ ∘ e.symm) ∘ e := funext fun x ↦ congrArg φ (e.symm_apply_apply x).symm
    rw [hφ]
    exact h.comp e.bijective
  rw [hcomp_iff, hcomp_iff, hcomp_iff, and_iff_right Function.bijective_id]

end BinaryBridge

/-! ### `[Nontrivial]` separation witnesses on `ZMod 3` -/

section Witnesses

private lemma zmodThree_add_inv_0 (x y : ZMod 3) : 2 * (x + y) + 2 * (x + 2 * y) = x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma zmodThree_add_inv_1 (x y : ZMod 3) : 2 * (x + y) + (x + 2 * y) = y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma zmodThree_inv_add_0 (u v : ZMod 3) : (2 * u + 2 * v) + (2 * u + v) = u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma zmodThree_inv_add_1 (u v : ZMod 3) :
    (2 * u + 2 * v) + 2 * (2 * u + v) = v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Positive witness: `![x + y, x + 2 * y]` is an orthogonal `2`-tuple on the nontrivial
carrier `ZMod 3`. -/
theorem isOrthogonalTuple_zmodThreeLinear :
    IsOrthogonalTuple
      ![fun a : Fin 2 → ZMod 3 ↦ a 0 + a 1, fun a : Fin 2 → ZMod 3 ↦ a 0 + 2 * a 1] := by
  rw [isOrthogonalTuple_iff, Function.bijective_iff_has_inverse]
  refine ⟨fun b ↦ ![2 * b 0 + 2 * b 1, 2 * b 0 + b 1], fun a ↦ ?_, fun b ↦ ?_⟩
  · ext i
    fin_cases i
    · exact zmodThree_add_inv_0 (a 0) (a 1)
    · exact zmodThree_add_inv_1 (a 0) (a 1)
  · ext i
    fin_cases i
    · exact zmodThree_inv_add_0 (b 0) (b 1)
    · exact zmodThree_inv_add_1 (b 0) (b 1)

/-- Negative witness: a repeated binary operation `![x + y, x + y]` is not an orthogonal
`2`-tuple on `ZMod 3`. -/
theorem not_isOrthogonalTuple_zmodThreeSame :
    ¬ IsOrthogonalTuple
      ![fun a : Fin 2 → ZMod 3 ↦ a 0 + a 1, fun a : Fin 2 → ZMod 3 ↦ a 0 + a 1] := by
  have : Nontrivial (ZMod 3) := inferInstance
  intro h
  have h01 : (0 : Fin 2) = 1 := h.injective rfl
  revert h01
  decide

/-- Positive Latin transversal witness on `ZMod 3`: the main diagonal `{(x, x) | x ∈ ZMod 3}` is a
symbol-bijective Latin transversal of binary addition on `ZMod 3`. -/
theorem isSymbolBijectiveLatinTransversal_zmodThreeAdd :
    IsSymbolBijectiveLatinTransversal (fun a : Fin 2 → ZMod 3 ↦ a 0 + a 1)
      (Set.range fun x : ZMod 3 ↦ ![x, x]) := by
  rw [isSymbolBijectiveLatinTransversal_graph_iff, isLatinTransversal_iff]
  refine ⟨Function.bijective_id, Function.bijective_iff_has_inverse.mpr ⟨fun z ↦ 2 * z, ?_, ?_⟩⟩
  · intro x; fin_cases x <;> rfl
  · intro z; fin_cases z <;> rfl

/-- Negative Latin transversal witness on `ZMod 3`: the antidiagonal `{(x, -x) | x ∈ ZMod 3}` is
not a symbol-bijective Latin transversal of binary addition on `ZMod 3`. -/
theorem not_isSymbolBijectiveLatinTransversal_zmodThreeAdd :
    ¬ IsSymbolBijectiveLatinTransversal (fun a : Fin 2 → ZMod 3 ↦ a 0 + a 1)
      (Set.range fun x : ZMod 3 ↦ ![x, -x]) := by
  rw [isSymbolBijectiveLatinTransversal_graph_iff, isLatinTransversal_iff]
  intro h
  have h01 : (0 : ZMod 3) = 1 := h.2.injective (by decide)
  revert h01
  decide

end Witnesses

end MultiaryOp

end PaperLib
