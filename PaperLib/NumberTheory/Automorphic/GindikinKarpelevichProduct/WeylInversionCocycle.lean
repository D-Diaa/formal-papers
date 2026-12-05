module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Reduced
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A

/-!
# Weyl Inversion Combinatorics and Normalized Intertwining Cocycles

We formalize the Weyl-group inversion set combinatorics on a `RootPairing` and the multiplicative
`1`-cocycle reduction of unramified Gindikin–Karpelevich products and Langlands–Shahidi normalized
intertwining operators under standard Lean axioms.

Given a finite-index `RootPairing ι R M N` over a characteristic-zero commutative ring `R` equipped
with a base `b : P.Base`, we define the positive-root finset `posRootFinset P b` and the Weyl
inversion finset `weylInversionFinset P b w` (`Φ⁺(w) = {α ∈ Φ⁺ | w(α) ∉ Φ⁺}`). We prove the
disjoint-union decomposition `Φ⁺(w₁ * w₂) = Φ⁺(w₂) ⊔ w₂⁻¹(Φ⁺(w₁))` and length additivity
`#Φ⁺(w₁ * w₂) = #Φ⁺(w₁) + #Φ⁺(w₂)` if and only if no root inverted by `w₂` is flipped back into
`Φ⁺` by `w₁`.

From this combinatorial cocycle we derive:
1. The exact multiplicative `1`-cocycle law for `gkWeylProduct P b rootFactor evalCoroot` across
   non-cancelling pairs `(w₁, w₂)` and its evaluation over `posRootFinset P b` at `w₀`.
2. The **Intertwining Operator Spherical Eigenvalue Theorem** by induction along reduced reflection
   words `wordProdIdx P ω`, deducing `M w χ (f₀ χ) = gkWeylProduct ... w χ • f₀ (w • χ)` for every
   Weyl element `w` of a finite reduced crystallographic root pairing.
3. The **Langlands–Shahidi Normalization Theorem**: dividing `M(w, χ)` by a non-vanishing scalar
   cocycle `r(w, χ)` satisfying the rank-one involution relation upgrades the reduced-step cocycle
   to an unconditional full-group cocycle `N(w₁ * w₂, χ) = N(w₁, w₂ • χ) ∘ N(w₂, χ)` across all
   `w₁, w₂ ∈ W`, including length-reducing cancellations `s_i * s_i = 1`.
4. Concrete realizations on a non-scalar two-`K`-type model `Fin 2 → ℂ` and on the simply connected
   integral root pairings of types `A₁` (`SL₂`, `#Φ⁺ = 1`) and `A₂` (`SL₃`, `#Φ⁺ = 3`, explicit
   longest word `s₀ * s₁ * s₀` with rational Gindikin–Karpelevich value `275 / 81`), plus a
   compiled sharpness theorem proving failure of the unnormalized cocycle at `s₀ * s₀ = 1`.

## Main declarations

- `posRootFinset`, `weylInversionFinset`, `wordProdIdx`, `weylInversionFinset_one`
- `weylInversionFinset_eq_posRootFinset_iff`, `disjoint_weylInversionFinset_map`,
  `weylInversionFinset_mul_eq_union`, `card_weylInversionFinset_mul_eq_add_iff`
- `gkWeylProduct`, `gkWeylProduct_mul`, `gkWeylProduct_of_longest`,
  `intertwining_spherical_wordProdIdx`, `intertwining_spherical_eigenvalue`
- `normalizedIntertwining`, `normalizedIntertwining_mul`,
  `normalizedIntertwining_spherical_eigenvalue`, `normalizedIntertwining_spherical_fixed`
- `twoKTypeIntertwining`, `sl2RootPairing`, `sl3RootPairing`, `gkWeylProduct_sl3Longest_eval`,
  `exists_sl2_sl3_gk_witness`, `not_forall_gkWeylProduct_unconditional_cocycle`

## References

- S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR **145** (1962), 252–255.
- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs **1**, Yale University Press,
  1971.
- W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, §3.
- F. Shahidi, *On certain `L`-functions*, Amer. J. Math. **103** (1981), 297–355, §2.
-/

@[expose] public section

namespace AutomorphicForm.GindikinKarpelevich.WeylCocycle

/-! ### Positive roots, Weyl inversion finsets, and reflection words on a `RootPairing` -/

section WordProd

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Product in `P.weylGroup` of the reflections attached to a list `ω : List ι` of root indices. -/
noncomputable def wordProdIdx (P : RootPairing ι R M N) (ω : List ι) : P.weylGroup :=
  (ω.map (RootPairing.weylGroup.ofIdx P)).prod

@[simp]
theorem wordProdIdx_nil (P : RootPairing ι R M N) : wordProdIdx P ([] : List ι) = 1 := rfl

@[simp]
theorem wordProdIdx_cons (P : RootPairing ι R M N) (i : ι) (ω : List ι) :
    wordProdIdx P (i :: ω) = RootPairing.weylGroup.ofIdx P i * wordProdIdx P ω := by
  simp [wordProdIdx]

@[simp]
theorem wordProdIdx_append (P : RootPairing ι R M N) (ω₁ ω₂ : List ι) :
    wordProdIdx P (ω₁ ++ ω₂) = wordProdIdx P ω₁ * wordProdIdx P ω₂ := by
  simp [wordProdIdx]

/-- Compatibility of `wordProdIdx` with `TauCeti.wordProd` along `Subtype.val : b.support → ι`. -/
theorem wordProdIdx_map_coe (P : RootPairing ι R M N) (b : P.Base) (l : List b.support) :
    wordProdIdx P (l.map Subtype.val) = TauCeti.wordProd P b l := by
  rw [wordProdIdx, List.map_map, RootPairing.Base.wordProd_def]
  rfl

private lemma weylGroupToPerm_reflectionPerm_self (P : RootPairing ι R M N)
    (w : P.weylGroup) (α : ι) :
    P.weylGroupToPerm w (P.reflectionPerm α α) =
      P.reflectionPerm (P.weylGroupToPerm w α) (P.weylGroupToPerm w α) := by
  rw [RootPairing.weylGroupToPerm_apply]
  exact (w : P.Aut).toHom.indexEquiv_reflectionPerm α α

end WordProd

section RootInversions

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

/-- The finset `Φ⁺(P, b)` of positive root indices relative to `b : P.Base`. -/
def posRootFinset [Fintype ι] [DecidablePred b.IsPos] : Finset ι :=
  Finset.univ.filter b.IsPos

@[simp] theorem mem_posRootFinset [Fintype ι] [DecidablePred b.IsPos] {α : ι} :
    α ∈ posRootFinset P b ↔ b.IsPos α := by simp [posRootFinset]

/-- `posRootFinset P b` coincides with `TauCeti.posRootsFinset P b`. -/
theorem posRootFinset_eq_posRootsFinset [Fintype ι] [DecidablePred b.IsPos] :
    posRootFinset P b = TauCeti.posRootsFinset P b :=
  (TauCeti.posRootsFinset_eq_filter P b).symm

/-- The Weyl inversion finset `Φ⁺(w) = {α ∈ Φ⁺ | w(α) ∉ Φ⁺}` of `w : P.weylGroup`. -/
noncomputable def weylInversionFinset [Fintype ι] [DecidablePred b.IsPos]
    (w : P.weylGroup) : Finset ι :=
  (posRootFinset P b).filter (fun α ↦ ¬ b.IsPos (P.weylGroupToPerm w α))

@[simp] theorem mem_weylInversionFinset [Fintype ι] [DecidablePred b.IsPos]
    {w : P.weylGroup} {α : ι} :
    α ∈ weylInversionFinset P b w ↔ b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w α) := by
  simp [weylInversionFinset]

/-- `weylInversionFinset P b w` coincides with `TauCeti.inversionsFinset P b w`. -/
theorem weylInversionFinset_eq_inversionsFinset [Fintype ι] [DecidablePred b.IsPos]
    (w : P.weylGroup) : weylInversionFinset P b w = TauCeti.inversionsFinset P b w := by
  ext α
  rw [mem_weylInversionFinset, TauCeti.mem_inversionsFinset, TauCeti.mem_inversions]

/-- Every Weyl inversion set is a subset of `posRootFinset P b`. -/
theorem weylInversionFinset_subset_posRootFinset [Fintype ι] [DecidablePred b.IsPos]
    (w : P.weylGroup) : weylInversionFinset P b w ⊆ posRootFinset P b :=
  Finset.filter_subset _ _

/-- The identity Weyl-group element has empty inversion finset. -/
@[simp] theorem weylInversionFinset_one [Fintype ι] [DecidablePred b.IsPos] :
    weylInversionFinset P b 1 = ∅ := by
  ext α
  simp

/-- The identity Weyl-group element has zero inversions. -/
theorem card_weylInversionFinset_one [Fintype ι] [DecidablePred b.IsPos] :
    (weylInversionFinset P b 1).card = 0 := by
  rw [weylInversionFinset_one, Finset.card_empty]

/-- Characterization of Weyl elements whose inversion set is all of `posRootFinset P b`. -/
theorem weylInversionFinset_eq_posRootFinset_iff [Fintype ι] [DecidablePred b.IsPos]
    (w₀ : P.weylGroup) :
    weylInversionFinset P b w₀ = posRootFinset P b ↔
      ∀ α ∈ posRootFinset P b, ¬ b.IsPos (P.weylGroupToPerm w₀ α) := by
  rw [weylInversionFinset, Finset.filter_eq_self]

/-- Any Weyl element `w₀` mapping every positive root outside `b.IsPos` has full inversion set. -/
theorem weylInversionFinset_eq_posRootFinset [Fintype ι] [DecidablePred b.IsPos]
    {w₀ : P.weylGroup} (hw₀ : ∀ α ∈ posRootFinset P b, ¬ b.IsPos (P.weylGroupToPerm w₀ α)) :
    weylInversionFinset P b w₀ = posRootFinset P b :=
  (weylInversionFinset_eq_posRootFinset_iff P b w₀).mpr hw₀

/-- A simple reflection `s_i` (`i ∈ b.support`) has singleton inversion finset `{i}`. -/
theorem weylInversionFinset_ofIdx [Fintype ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    [DecidablePred b.IsPos] {i : ι} (hi : i ∈ b.support) :
    weylInversionFinset P b (RootPairing.weylGroup.ofIdx P i) = {i} := by
  classical
  rw [weylInversionFinset_eq_inversionsFinset]
  exact TauCeti.inversionsFinset_ofIdx P b hi

/-- A simple reflection `s_i` (`i ∈ b.support`) has inversion cardinality `1`. -/
theorem card_weylInversionFinset_ofIdx [Fintype ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [DecidablePred b.IsPos] {i : ι} (hi : i ∈ b.support) :
    (weylInversionFinset P b (RootPairing.weylGroup.ofIdx P i)).card = 1 := by
  rw [weylInversionFinset_ofIdx P b hi, Finset.card_singleton]

/-- At `TauCeti.longestElement P b`, the Weyl inversion finset equals `posRootFinset P b`. -/
@[simp] theorem weylInversionFinset_longestElement [Fintype ι] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [DecidablePred b.IsPos] :
    weylInversionFinset P b (TauCeti.longestElement P b) = posRootFinset P b := by
  rw [weylInversionFinset_eq_posRootFinset_iff]
  intro α hα
  rw [mem_posRootFinset, ← TauCeti.mem_posRoots] at hα
  exact (TauCeti.mem_negRoots P b _).mp (TauCeti.mapsTo_posRoots_negRoots_longestElement P b hα)

private lemma isPos_reflectionPerm_self_iff_not (α : ι) :
    b.IsPos (P.reflectionPerm α α) ↔ ¬ b.IsPos α := by
  rw [TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots, TauCeti.mem_negRoots]

/-- `weylInversionFinset P b w₂` and `w₂⁻¹(weylInversionFinset P b w₁)` are unconditionally
disjoint for all `w₁, w₂ : P.weylGroup`. -/
theorem disjoint_weylInversionFinset_map [Fintype ι] [DecidablePred b.IsPos]
    (w₁ w₂ : P.weylGroup) :
    Disjoint (weylInversionFinset P b w₂)
      ((weylInversionFinset P b w₁).map
        ⟨P.weylGroupToPerm w₂⁻¹, (P.weylGroupToPerm w₂⁻¹).injective⟩) := by
  rw [Finset.disjoint_left]
  intro α hα₂ hα₁
  obtain ⟨β, hβ, hβα⟩ := Finset.mem_map.mp hα₁
  have hw₂ : P.weylGroupToPerm w₂ α = β := by
    rw [← hβα]
    change (P.weylGroupToPerm w₂ * P.weylGroupToPerm w₂⁻¹) β = β
    rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]
  have hposβ : b.IsPos β := ((mem_weylInversionFinset P b).mp hβ).1
  have hnegα : ¬ b.IsPos (P.weylGroupToPerm w₂ α) := ((mem_weylInversionFinset P b).mp hα₂).2
  rw [hw₂] at hnegα
  exact hnegα hposβ

/-- Unconditional inclusion `Φ⁺(w₁ * w₂) ⊆ Φ⁺(w₂) ∪ w₂⁻¹(Φ⁺(w₁))`. -/
theorem weylInversionFinset_mul_subset [Fintype ι] [DecidableEq ι] [DecidablePred b.IsPos]
    (w₁ w₂ : P.weylGroup) :
    weylInversionFinset P b (w₁ * w₂) ⊆
      weylInversionFinset P b w₂ ∪
        (weylInversionFinset P b w₁).map
          ⟨P.weylGroupToPerm w₂⁻¹, (P.weylGroupToPerm w₂⁻¹).injective⟩ := by
  intro α hα
  rcases (mem_weylInversionFinset P b).mp hα with ⟨hposα, hneg12⟩
  rw [Finset.mem_union]
  by_cases hw₂α : b.IsPos (P.weylGroupToPerm w₂ α)
  · right
    rw [Finset.mem_map]
    refine ⟨P.weylGroupToPerm w₂ α, (mem_weylInversionFinset P b).mpr ⟨hw₂α, ?_⟩, ?_⟩
    · simpa [map_mul, Equiv.Perm.mul_apply] using hneg12
    · change (P.weylGroupToPerm w₂⁻¹ * P.weylGroupToPerm w₂) α = α
      rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.coe_one, id_eq]
  · left
    exact (mem_weylInversionFinset P b).mpr ⟨hposα, hw₂α⟩

/-- Subadditivity of Weyl inversion cardinalities `#Φ⁺(w₁ * w₂) ≤ #Φ⁺(w₁) + #Φ⁺(w₂)`. -/
theorem card_weylInversionFinset_mul_le [Fintype ι] [DecidablePred b.IsPos]
    (w₁ w₂ : P.weylGroup) :
    (weylInversionFinset P b (w₁ * w₂)).card ≤
      (weylInversionFinset P b w₁).card + (weylInversionFinset P b w₂).card := by
  classical
  have hsub := Finset.card_le_card (weylInversionFinset_mul_subset P b w₁ w₂)
  rw [Finset.card_union_of_disjoint (disjoint_weylInversionFinset_map P b w₁ w₂),
    Finset.card_map, add_comm] at hsub
  exact hsub

/-- **Length-additive disjoint-union cocycle theorem on `RootPairing`**: when no root flipped
negative by `w₂` is flipped back positive by `w₁`, `Φ⁺(w₁ * w₂) = Φ⁺(w₂) ∪ w₂⁻¹(Φ⁺(w₁))`. -/
theorem weylInversionFinset_mul_eq_union [Fintype ι] [DecidableEq ι] [DecidablePred b.IsPos]
    {w₁ w₂ : P.weylGroup}
    (hnocancel : ∀ α ∈ weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    weylInversionFinset P b (w₁ * w₂) =
      weylInversionFinset P b w₂ ∪
        (weylInversionFinset P b w₁).map
          ⟨P.weylGroupToPerm w₂⁻¹, (P.weylGroupToPerm w₂⁻¹).injective⟩ := by
  apply Finset.Subset.antisymm (weylInversionFinset_mul_subset P b w₁ w₂)
  intro α hα
  rcases Finset.mem_union.mp hα with hα₂ | hα₁
  · exact (mem_weylInversionFinset P b).mpr
      ⟨((mem_weylInversionFinset P b).mp hα₂).1, hnocancel α hα₂⟩
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.mp hα₁
    rcases (mem_weylInversionFinset P b).mp hβ with ⟨hposβ, hnegw₁β⟩
    change P.weylGroupToPerm w₂⁻¹ β ∈ weylInversionFinset P b (w₁ * w₂)
    set α₀ : ι := P.weylGroupToPerm w₂⁻¹ β
    have hw₂α₀ : P.weylGroupToPerm w₂ α₀ = β := by
      change (P.weylGroupToPerm w₂ * P.weylGroupToPerm w₂⁻¹) β = β
      rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]
    have hneg12 : ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α₀) := by
      rw [map_mul, Equiv.Perm.mul_apply, hw₂α₀]
      exact hnegw₁β
    have hposα₀ : b.IsPos α₀ := by
      by_contra hnotpos
      set γ : ι := P.reflectionPerm α₀ α₀
      have hposγ : b.IsPos γ := (isPos_reflectionPerm_self_iff_not P b α₀).mpr hnotpos
      have hw₂γ : P.weylGroupToPerm w₂ γ = P.reflectionPerm β β := by
        rw [weylGroupToPerm_reflectionPerm_self, hw₂α₀]
      have hnegw₂γ : ¬ b.IsPos (P.weylGroupToPerm w₂ γ) := by
        rw [hw₂γ, isPos_reflectionPerm_self_iff_not, not_not]
        exact hposβ
      have hγ12 : ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) γ) :=
        hnocancel γ ((mem_weylInversionFinset P b).mpr ⟨hposγ, hnegw₂γ⟩)
      have hposγ12 : b.IsPos (P.weylGroupToPerm (w₁ * w₂) γ) := by
        rw [map_mul, Equiv.Perm.mul_apply, hw₂γ, weylGroupToPerm_reflectionPerm_self,
          isPos_reflectionPerm_self_iff_not]
        exact hnegw₁β
      exact hγ12 hposγ12
    exact (mem_weylInversionFinset P b).mpr ⟨hposα₀, hneg12⟩

/-- Cardinality additivity `#Φ⁺(w₁ * w₂) = #Φ⁺(w₁) + #Φ⁺(w₂)` under non-cancellation. -/
theorem card_weylInversionFinset_mul [Fintype ι] [DecidablePred b.IsPos] {w₁ w₂ : P.weylGroup}
    (hnocancel : ∀ α ∈ weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    (weylInversionFinset P b (w₁ * w₂)).card =
      (weylInversionFinset P b w₁).card + (weylInversionFinset P b w₂).card := by
  classical
  rw [weylInversionFinset_mul_eq_union P b hnocancel,
    Finset.card_union_of_disjoint (disjoint_weylInversionFinset_map P b w₁ w₂),
    Finset.card_map, add_comm]

/-- Equivalence between inversion-cardinality additivity and non-cancellation on `(w₁, w₂)`. -/
theorem card_weylInversionFinset_mul_eq_add_iff [Fintype ι] [DecidablePred b.IsPos]
    (w₁ w₂ : P.weylGroup) :
    (weylInversionFinset P b (w₁ * w₂)).card =
        (weylInversionFinset P b w₁).card + (weylInversionFinset P b w₂).card ↔
      ∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α) := by
  classical
  refine ⟨fun hcard α hα₂ ↦ ?_, card_weylInversionFinset_mul P b⟩
  let uFinset : Finset ι := weylInversionFinset P b w₂ ∪
    (weylInversionFinset P b w₁).map ⟨P.weylGroupToPerm w₂⁻¹, (P.weylGroupToPerm w₂⁻¹).injective⟩
  have huCard : uFinset.card = (weylInversionFinset P b (w₁ * w₂)).card := by
    rw [Finset.card_union_of_disjoint (disjoint_weylInversionFinset_map P b w₁ w₂),
      Finset.card_map, add_comm, hcard]
  have heq : weylInversionFinset P b (w₁ * w₂) = uFinset :=
    Finset.eq_of_subset_of_card_le (weylInversionFinset_mul_subset P b w₁ w₂) huCard.le
  have hmem : α ∈ weylInversionFinset P b (w₁ * w₂) := by
    rw [heq]
    exact Finset.mem_union_left _ hα₂
  exact ((mem_weylInversionFinset P b).mp hmem).2

/-- Single simple-reflection non-cancellation criterion: for `i ∈ b.support`, `(s_i, w)` has no
cancellation if and only if `i ∉ weylInversionFinset P b w⁻¹`. -/
theorem nocancel_ofIdx_mul_iff [Fintype ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    [DecidablePred b.IsPos] {i : ι} (hi : i ∈ b.support) (w : P.weylGroup) :
    (∀ α ∈ weylInversionFinset P b w,
      ¬ b.IsPos (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i * w) α)) ↔
        i ∉ weylInversionFinset P b w⁻¹ := by
  have hposi : b.IsPos i := b.isPos_of_mem_support hi
  rw [mem_weylInversionFinset, not_and, not_not]
  refine ⟨fun h _ ↦ ?_, fun hposinv α hα ↦ ?_⟩
  · by_contra hneginv
    set α : ι := P.reflectionPerm (P.weylGroupToPerm w⁻¹ i) (P.weylGroupToPerm w⁻¹ i)
    have hposα : b.IsPos α := (isPos_reflectionPerm_self_iff_not P b _).mpr hneginv
    have hwα : P.weylGroupToPerm w α = P.reflectionPerm i i := by
      rw [weylGroupToPerm_reflectionPerm_self]
      have hcancel : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ i) = i := by
        change (P.weylGroupToPerm w * P.weylGroupToPerm w⁻¹) i = i
        rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, id_eq]
      rw [hcancel]
    have hnegwα : ¬ b.IsPos (P.weylGroupToPerm w α) := by
      rw [hwα, isPos_reflectionPerm_self_iff_not, not_not]
      exact hposi
    have hsiw : P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i * w) α = i := by
      rw [RootPairing.weylGroupToPerm_ofIdx_mul_apply, hwα, P.reflectionPerm_self]
    have hnot := h α ((mem_weylInversionFinset P b).mpr ⟨hposα, hnegwα⟩)
    rw [hsiw] at hnot
    exact hnot hposi
  · have hpos_winv_i : b.IsPos (P.weylGroupToPerm w⁻¹ i) := hposinv hposi
    rcases (mem_weylInversionFinset P b).mp hα with ⟨hposα, hnegwα⟩
    set δ : ι := P.reflectionPerm (P.weylGroupToPerm w α) (P.weylGroupToPerm w α)
    have hposδ : b.IsPos δ := (isPos_reflectionPerm_self_iff_not P b _).mpr hnegwα
    have hδne : δ ≠ i := by
      intro hδi
      have hinv_δ : P.reflectionPerm δ δ = P.weylGroupToPerm w α :=
        TauCeti.reflectionPerm_self_involutive P (P.weylGroupToPerm w α)
      have hwα : P.weylGroupToPerm w α = P.reflectionPerm i i := by rw [← hinv_δ, hδi]
      have hαeq : α = P.reflectionPerm (P.weylGroupToPerm w⁻¹ i) (P.weylGroupToPerm w⁻¹ i) := by
        have hstep : P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w α) = α := by
          change (P.weylGroupToPerm w⁻¹ * P.weylGroupToPerm w) α = α
          rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.coe_one, id_eq]
        rw [← hstep, hwα, weylGroupToPerm_reflectionPerm_self]
      rw [hαeq, isPos_reflectionPerm_self_iff_not] at hposα
      exact hposα hpos_winv_i
    have hpos_siδ : b.IsPos (P.reflectionPerm i δ) := hposδ.reflectionPerm hi hδne
    have hrel : P.reflectionPerm i δ =
        P.reflectionPerm (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i * w) α)
          (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i * w) α) := by
      rw [← P.weylGroupToPerm_ofIdx_apply i δ, weylGroupToPerm_reflectionPerm_self,
        P.weylGroupToPerm_ofIdx_apply, ← RootPairing.weylGroupToPerm_ofIdx_mul_apply]
    rw [hrel, isPos_reflectionPerm_self_iff_not] at hpos_siδ
    exact hpos_siδ

/-- Word-length upper bound `#Φ⁺(wordProdIdx P ω) ≤ ω.length` for any word `ω` in `b.support`. -/
theorem card_weylInversionFinset_wordProdIdx_le [Fintype ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [DecidablePred b.IsPos] {ω : List ι} (hω : ∀ i ∈ ω, i ∈ b.support) :
    (weylInversionFinset P b (wordProdIdx P ω)).card ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons j ω' ih =>
    have hj : j ∈ b.support := hω j List.mem_cons_self
    have hle := card_weylInversionFinset_mul_le P b
      (RootPairing.weylGroup.ofIdx P j) (wordProdIdx P ω')
    rw [← wordProdIdx_cons, card_weylInversionFinset_ofIdx P b hj] at hle
    have htail := ih (fun i hi ↦ hω i (List.mem_cons_of_mem j hi))
    rw [List.length_cons]
    omega

/-- If `i :: ω` is a reduced simple-reflection word, then `ω` is also reduced and the step
`(s_i, wordProdIdx P ω)` satisfies the non-cancellation condition. -/
theorem reduced_wordProdIdx_cons [Fintype ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    [DecidablePred b.IsPos] {i : ι} {ω : List ι}
    (hi : i ∈ b.support) (hω : ∀ j ∈ ω, j ∈ b.support)
    (hred : (weylInversionFinset P b (wordProdIdx P (i :: ω))).card = (i :: ω).length) :
    (weylInversionFinset P b (wordProdIdx P ω)).card = ω.length ∧
      ∀ α ∈ weylInversionFinset P b (wordProdIdx P ω),
        ¬ b.IsPos
          (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i * wordProdIdx P ω) α) := by
  have hle_mul := card_weylInversionFinset_mul_le P b
    (RootPairing.weylGroup.ofIdx P i) (wordProdIdx P ω)
  have hcard_i := card_weylInversionFinset_ofIdx P b hi
  have hle_tail := card_weylInversionFinset_wordProdIdx_le P b hω
  rw [wordProdIdx_cons, List.length_cons] at hred
  have htail_eq : (weylInversionFinset P b (wordProdIdx P ω)).card = ω.length := by omega
  have hadd_eq :
      (weylInversionFinset P b (RootPairing.weylGroup.ofIdx P i * wordProdIdx P ω)).card =
        (weylInversionFinset P b (RootPairing.weylGroup.ofIdx P i)).card +
          (weylInversionFinset P b (wordProdIdx P ω)).card := by omega
  exact ⟨htail_eq, (card_weylInversionFinset_mul_eq_add_iff P b _ _).mp hadd_eq⟩

end RootInversions

/-! ### Gindikin–Karpelevich Weyl product and spherical eigenvalue theorem -/

section GindikinKarpelevichDefs

/-- Unramified rank-one Euler factor `(1 - q_α⁻¹ * z) / (1 - z)` of Gindikin–Karpelevich. -/
noncomputable def unramifiedEulerQuotient {ι : Type*} (qInv : ι → ℂ) (α : ι) (z : ℂ) : ℂ :=
  (1 - qInv α * z) / (1 - z)

/-- Multiplicative Satake coroot evaluation `u ^ ⟨x, α^∨⟩` on an integral weight module `M`. -/
noncomputable def weightZPowCorootEval {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (u : ℂ) (x : M) (α : ι) : ℂ :=
  u ^ (P.coroot' α x)

@[simp]
theorem weightZPowCorootEval_smul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (u : ℂ) (w : P.weylGroup) (x : M) (α : ι) :
    weightZPowCorootEval P u (w • x) α =
      weightZPowCorootEval P u x (P.weylGroupToPerm w⁻¹ α) := by
  simp only [weightZPowCorootEval]
  congr 1
  exact RootPairing.coroot'_smul P (w : P.Aut) α x

/-- Linear coroot evaluation `⟨x, α^∨⟩` into `ℂ` on the weight module `M` of `P`. -/
def weightLinearCorootEval {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Algebra R ℂ] (x : M) (α : ι) : ℂ :=
  algebraMap R ℂ (P.coroot' α x)

@[simp]
theorem weightLinearCorootEval_smul {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Algebra R ℂ] (w : P.weylGroup) (x : M) (α : ι) :
    weightLinearCorootEval P (w • x) α =
      weightLinearCorootEval P x (P.weylGroupToPerm w⁻¹ α) := by
  simp only [weightLinearCorootEval]
  congr 1
  exact RootPairing.coroot'_smul P (w : P.Aut) α x

end GindikinKarpelevichDefs

section GindikinKarpelevichCocycle

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]

/-- The Gindikin–Karpelevich product `c(w, χ) = ∏_{α ∈ Φ⁺(w)} rootFactor α (evalCoroot χ α)`
over the Weyl inversion finset of `w : P.weylGroup`. -/
noncomputable def gkWeylProduct {X : Type*} (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    (w : P.weylGroup) (χ : X) : ℂ :=
  ∏ α ∈ weylInversionFinset P b w, rootFactor α (evalCoroot χ α)

@[simp] theorem gkWeylProduct_one {X : Type*} (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    (χ : X) : gkWeylProduct P b rootFactor evalCoroot 1 χ = 1 := by
  rw [gkWeylProduct, weylInversionFinset_one, Finset.prod_empty]

@[simp] theorem gkWeylProduct_ofIdx [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    {X : Type*} (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    {i : ι} (hi : i ∈ b.support) (χ : X) :
    gkWeylProduct P b rootFactor evalCoroot (RootPairing.weylGroup.ofIdx P i) χ =
      rootFactor i (evalCoroot χ i) := by
  rw [gkWeylProduct, weylInversionFinset_ofIdx P b hi, Finset.prod_singleton]

/-- Localized multiplicative `1`-cocycle law for `gkWeylProduct` across a non-cancelling pair. -/
theorem gkWeylProduct_mul_of_orbit {X : Type*} [MulAction P.weylGroup X]
    (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ) {w₁ w₂ : P.weylGroup} {χ : X}
    (heval : ∀ β ∈ weylInversionFinset P b w₁,
      evalCoroot (w₂ • χ) β = evalCoroot χ (P.weylGroupToPerm w₂⁻¹ β))
    (hfactor : ∀ β ∈ weylInversionFinset P b w₁, ∀ z : ℂ,
      rootFactor (P.weylGroupToPerm w₂⁻¹ β) z = rootFactor β z)
    (hnocancel : ∀ α ∈ weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    gkWeylProduct P b rootFactor evalCoroot (w₁ * w₂) χ =
      gkWeylProduct P b rootFactor evalCoroot w₁ (w₂ • χ) *
        gkWeylProduct P b rootFactor evalCoroot w₂ χ := by
  classical
  rw [gkWeylProduct, weylInversionFinset_mul_eq_union P b hnocancel,
    Finset.prod_union (disjoint_weylInversionFinset_map P b w₁ w₂), Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk]
  have hmap : ∏ β ∈ weylInversionFinset P b w₁,
      rootFactor (P.weylGroupToPerm w₂⁻¹ β) (evalCoroot χ (P.weylGroupToPerm w₂⁻¹ β)) =
        gkWeylProduct P b rootFactor evalCoroot w₁ (w₂ • χ) := by
    rw [gkWeylProduct]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [hfactor β hβ, ← heval β hβ]
  rw [hmap, ← gkWeylProduct, mul_comm]

/-- **Exact multiplicative `1`-cocycle law** for `gkWeylProduct` on non-cancelling pairs `(w₁, w₂)`
when `evalCoroot` is `W`-equivariant and `rootFactor` is `W`-invariant on root orbits. -/
theorem gkWeylProduct_mul {X : Type*} [MulAction P.weylGroup X]
    (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
      evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
    (hfactor : ∀ (g : P.weylGroup) (α : ι) (z : ℂ),
      rootFactor (P.weylGroupToPerm g α) z = rootFactor α z)
    {w₁ w₂ : P.weylGroup} (χ : X)
    (hnocancel : ∀ α ∈ weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    gkWeylProduct P b rootFactor evalCoroot (w₁ * w₂) χ =
      gkWeylProduct P b rootFactor evalCoroot w₁ (w₂ • χ) *
        gkWeylProduct P b rootFactor evalCoroot w₂ χ :=
  gkWeylProduct_mul_of_orbit P b rootFactor evalCoroot
    (fun β _ ↦ heval w₂ χ β) (fun β _ z ↦ hfactor w₂⁻¹ β z) hnocancel

/-- At any element `w₀` inverting all of `posRootFinset P b`, `gkWeylProduct` equals the full
Gindikin–Karpelevich product over all positive roots. -/
theorem gkWeylProduct_of_longest {X : Type*} (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    {w₀ : P.weylGroup} (hw₀ : ∀ α ∈ posRootFinset P b, ¬ b.IsPos (P.weylGroupToPerm w₀ α))
    (χ : X) :
    gkWeylProduct P b rootFactor evalCoroot w₀ χ =
      ∏ α ∈ posRootFinset P b, rootFactor α (evalCoroot χ α) := by
  rw [gkWeylProduct, weylInversionFinset_eq_posRootFinset P b hw₀]

/-- At `TauCeti.longestElement P b`, `gkWeylProduct` equals the product over `posRootFinset P b`. -/
theorem gkWeylProduct_longestElement [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    {X : Type*} (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ) (χ : X) :
    gkWeylProduct P b rootFactor evalCoroot (TauCeti.longestElement P b) χ =
      ∏ α ∈ posRootFinset P b, rootFactor α (evalCoroot χ α) := by
  rw [gkWeylProduct, weylInversionFinset_longestElement]

section SphericalEigenvalue

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
  {X V : Type*} [MulAction P.weylGroup X] [AddCommGroup V] [Module ℂ V]
  (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
  (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (f₀ : X → V)
  (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
    evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
  (hfactor : ∀ (g : P.weylGroup) (α : ι) (z : ℂ),
    rootFactor (P.weylGroupToPerm g α) z = rootFactor α z)
  (hM_one : ∀ θ : X, M 1 θ (f₀ θ) = f₀ θ)
  (hM_mul : ∀ (w₁ w₂ : P.weylGroup) (θ : X),
    (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
      M (w₁ * w₂) θ = (M w₁ (w₂ • θ)).comp (M w₂ θ))
  (hM_simple : ∀ i ∈ b.support, ∀ θ : X,
    M (RootPairing.weylGroup.ofIdx P i) θ (f₀ θ) =
      rootFactor i (evalCoroot θ i) • f₀ (RootPairing.weylGroup.ofIdx P i • θ))

include heval hfactor hM_one hM_mul hM_simple

/-- **Intertwining Operator Spherical Eigenvalue Theorem (reduced-word form)**: along any reduced
word `ω : List ι` in `b.support`, an intertwining family `M` acts on `f₀ χ` by `gkWeylProduct`. -/
theorem intertwining_spherical_wordProdIdx {ω : List ι} (hω : ∀ i ∈ ω, i ∈ b.support)
    (hred : (weylInversionFinset P b (wordProdIdx P ω)).card = ω.length) (χ : X) :
    M (wordProdIdx P ω) χ (f₀ χ) =
      gkWeylProduct P b rootFactor evalCoroot (wordProdIdx P ω) χ •
        f₀ (wordProdIdx P ω • χ) := by
  induction ω generalizing χ with
  | nil => rw [wordProdIdx_nil, gkWeylProduct_one, one_smul, one_smul, hM_one]
  | cons i ω' ih =>
    have hi : i ∈ b.support := hω i List.mem_cons_self
    have hω' : ∀ j ∈ ω', j ∈ b.support := fun j hj ↦ hω j (List.mem_cons_of_mem i hj)
    obtain ⟨hred', hnoc⟩ := reduced_wordProdIdx_cons P b hi hω' hred
    set u : P.weylGroup := wordProdIdx P ω'
    set s : P.weylGroup := RootPairing.weylGroup.ofIdx P i
    rw [wordProdIdx_cons, hM_mul s u χ hnoc, LinearMap.comp_apply, ih hω' hred' χ, map_smul,
      hM_simple i hi (u • χ), smul_smul, ← mul_smul, mul_comm,
      ← gkWeylProduct_ofIdx P b rootFactor evalCoroot hi (u • χ),
      ← gkWeylProduct_mul P b rootFactor evalCoroot heval hfactor χ hnoc]

/-- **Intertwining Operator Spherical Eigenvalue Theorem (all `w : P.weylGroup`)**: every element
`w` of the Weyl group of a finite crystallographic reduced `RootPairing` admits a reduced simple
reflection word, so `M w χ (f₀ χ) = gkWeylProduct ... w χ • f₀ (w • χ)`. -/
theorem intertwining_spherical_eigenvalue (w : P.weylGroup) (χ : X) :
    M w χ (f₀ χ) = gkWeylProduct P b rootFactor evalCoroot w χ • f₀ (w • χ) := by
  obtain ⟨l, rfl, hlen⟩ := TauCeti.exists_wordProd_eq_and_length_eq_ncard_inversions P b w
  rw [← wordProdIdx_map_coe P b l]
  apply intertwining_spherical_wordProdIdx P b rootFactor evalCoroot M f₀ heval hfactor
    hM_one hM_mul hM_simple
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.2
  · rw [wordProdIdx_map_coe, List.length_map, weylInversionFinset_eq_inversionsFinset,
      TauCeti.card_inversionsFinset, hlen]

/-- Spherical eigenvalue evaluation at any longest element `w₀` inverting all positive roots:
`M w₀ χ (f₀ χ) = (∏ α ∈ posRootFinset P b, rootFactor α (evalCoroot χ α)) • f₀ (w₀ • χ)`. -/
theorem intertwining_spherical_of_longest
    {w₀ : P.weylGroup} (hw₀ : ∀ α ∈ posRootFinset P b, ¬ b.IsPos (P.weylGroupToPerm w₀ α))
    (χ : X) :
    M w₀ χ (f₀ χ) =
      (∏ α ∈ posRootFinset P b, rootFactor α (evalCoroot χ α)) • f₀ (w₀ • χ) := by
  rw [intertwining_spherical_eigenvalue P b rootFactor evalCoroot M f₀ heval hfactor
    hM_one hM_mul hM_simple w₀ χ, gkWeylProduct_of_longest P b rootFactor evalCoroot hw₀ χ]

end SphericalEigenvalue

end GindikinKarpelevichCocycle

/-! ### Langlands–Shahidi normalized intertwining operator `N(w, χ) = r(w, χ)⁻¹ • M(w, χ)` -/

section NormalizedIntertwiningDefs

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The Langlands–Shahidi normalized intertwining operator
`N(w, χ) = (r w χ)⁻¹ • M w χ : V →ₗ[ℂ] V`. -/
noncomputable def normalizedIntertwining {P : RootPairing ι R M N} {X V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (r : P.weylGroup → X → ℂ)
    (w : P.weylGroup) (χ : X) : V →ₗ[ℂ] V :=
  (r w χ)⁻¹ • M w χ

@[simp]
theorem normalizedIntertwining_apply {P : RootPairing ι R M N} {X V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (r : P.weylGroup → X → ℂ)
    (w : P.weylGroup) (χ : X) (v : V) :
    normalizedIntertwining M r w χ v = (r w χ)⁻¹ • M w χ v := rfl

/-- `N(1, χ) = id` when `M(1, χ) = id` and `r(1, χ) = 1`. -/
theorem normalizedIntertwining_one {P : RootPairing ι R M N} {X V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (r : P.weylGroup → X → ℂ)
    {χ : X} (hM₁ : M 1 χ = LinearMap.id) (hr₁ : r 1 χ = 1) :
    normalizedIntertwining M r 1 χ = LinearMap.id := by
  rw [normalizedIntertwining, hr₁, inv_one, one_smul, hM₁]

end NormalizedIntertwiningDefs

section NormalizedIntertwiningCocycle

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section OrbitCocycle

variable (P : RootPairing ι R M N) (b : P.Base)
  [Fintype ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [DecidablePred b.IsPos]
  {X : Type*} [MulAction P.weylGroup X]

/-- Non-vanishing of a reduced-step scalar cocycle `r` on simple reflections along a Weyl orbit
`W • χ` propagates to `r w (g • χ) ≠ 0` for all `w, g : P.weylGroup`. -/
theorem normalizingFactor_ne_zero_orbit (r : P.weylGroup → X → ℂ) {χ : X}
    (hr_one : ∀ g : P.weylGroup, r 1 (g • χ) = 1)
    (hr_mul : ∀ (w₁ w₂ g : P.weylGroup),
      (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        r (w₁ * w₂) (g • χ) = r w₁ ((w₂ * g) • χ) * r w₂ (g • χ))
    (hr_simple_ne : ∀ i ∈ b.support, ∀ g : P.weylGroup,
      r (RootPairing.weylGroup.ofIdx P i) (g • χ) ≠ 0)
    (w g : P.weylGroup) : r w (g • χ) ≠ 0 := by
  obtain ⟨l, rfl, hlen⟩ := TauCeti.exists_wordProd_eq_and_length_eq_ncard_inversions P b w
  rw [← wordProdIdx_map_coe P b l]
  have hmem : ∀ i ∈ l.map Subtype.val, i ∈ b.support := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.2
  have hred : (weylInversionFinset P b (wordProdIdx P (l.map Subtype.val))).card =
      (l.map Subtype.val).length := by
    rw [wordProdIdx_map_coe, List.length_map, weylInversionFinset_eq_inversionsFinset,
      TauCeti.card_inversionsFinset, hlen]
  set ω : List ι := l.map Subtype.val
  clear_value ω
  clear l hlen
  induction ω generalizing g with
  | nil =>
    rw [wordProdIdx_nil, hr_one g]
    exact one_ne_zero
  | cons i ω' ih =>
    have hi : i ∈ b.support := hmem i List.mem_cons_self
    have hω' : ∀ j ∈ ω', j ∈ b.support := fun j hj ↦ hmem j (List.mem_cons_of_mem i hj)
    obtain ⟨hred', hnoc⟩ := reduced_wordProdIdx_cons P b hi hω' hred
    rw [wordProdIdx_cons, hr_mul _ _ g hnoc]
    exact mul_ne_zero (hr_simple_ne i hi (wordProdIdx P ω' * g)) (ih g hω' hred')

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (r : P.weylGroup → X → ℂ)

/-- Single-reflection cocycle step `N(s_i * w, g • χ) = N(s_i, (w * g) • χ) ∘ N(w, g • χ)` across
both length-increasing and length-reducing (`s_i * s_i = 1`) cases. -/
theorem normalizedIntertwining_ofIdx_mul {χ : X}
    (hM_mul : ∀ (w₁ w₂ g : P.weylGroup),
      (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        M (w₁ * w₂) (g • χ) = (M w₁ ((w₂ * g) • χ)).comp (M w₂ (g • χ)))
    (hr_one : ∀ g : P.weylGroup, r 1 (g • χ) = 1)
    (hr_mul : ∀ (w₁ w₂ g : P.weylGroup),
      (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        r (w₁ * w₂) (g • χ) = r w₁ ((w₂ * g) • χ) * r w₂ (g • χ))
    (hr_simple_ne : ∀ j ∈ b.support, ∀ g : P.weylGroup,
      r (RootPairing.weylGroup.ofIdx P j) (g • χ) ≠ 0)
    (hinv : ∀ j ∈ b.support, ∀ g : P.weylGroup,
      (M (RootPairing.weylGroup.ofIdx P j) ((RootPairing.weylGroup.ofIdx P j * g) • χ)).comp
        (M (RootPairing.weylGroup.ofIdx P j) (g • χ)) =
        (r (RootPairing.weylGroup.ofIdx P j) ((RootPairing.weylGroup.ofIdx P j * g) • χ) *
          r (RootPairing.weylGroup.ofIdx P j) (g • χ)) • LinearMap.id)
    {i : ι} (hi : i ∈ b.support) (w g : P.weylGroup) :
    normalizedIntertwining M r (RootPairing.weylGroup.ofIdx P i * w) (g • χ) =
      (normalizedIntertwining M r (RootPairing.weylGroup.ofIdx P i) ((w * g) • χ)).comp
        (normalizedIntertwining M r w (g • χ)) := by
  set s : P.weylGroup := RootPairing.weylGroup.ofIdx P i
  by_cases hmem : i ∈ weylInversionFinset P b w⁻¹
  · set u : P.weylGroup := s * w
    have hsu : s * u = w := by rw [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]
    have hnotmem_u : i ∉ weylInversionFinset P b u⁻¹ := by
      have hneg_winv : ¬ b.IsPos (P.weylGroupToPerm w⁻¹ i) :=
        ((mem_weylInversionFinset P b).mp hmem).2
      have huinv : u⁻¹ = w⁻¹ * s := by rw [mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq]
      have hpos_uinv : b.IsPos (P.weylGroupToPerm u⁻¹ i) := by
        rw [huinv, RootPairing.weylGroupToPerm_mul_ofIdx_apply,
          weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff_not]
        exact hneg_winv
      rw [mem_weylInversionFinset]
      exact fun hc ↦ hc.2 hpos_uinv
    have hnoc_su := (nocancel_ofIdx_mul_iff P b hi u).mpr hnotmem_u
    have hMw : M w (g • χ) = (M s ((u * g) • χ)).comp (M u (g • χ)) := by
      rw [← hsu]
      exact hM_mul s u g hnoc_su
    have hrw : r w (g • χ) = r s ((u * g) • χ) * r u (g • χ) := by
      rw [← hsu]
      exact hr_mul s u g hnoc_su
    have hwg : (w * g) • χ = (s * (u * g)) • χ := by rw [← mul_assoc, hsu]
    have hcomp_M : (M s ((w * g) • χ)).comp (M w (g • χ)) =
        (r s ((w * g) • χ) * r s ((u * g) • χ)) • M u (g • χ) := by
      rw [hMw, hwg, ← LinearMap.comp_assoc, hinv i hi (u * g),
        LinearMap.smul_comp, LinearMap.id_comp]
    have hrs1 : r s ((w * g) • χ) ≠ 0 := hr_simple_ne i hi (w * g)
    have hrs2 : r s ((u * g) • χ) ≠ 0 := hr_simple_ne i hi (u * g)
    have hru : r u (g • χ) ≠ 0 :=
      normalizingFactor_ne_zero_orbit P b r hr_one hr_mul hr_simple_ne u g
    ext v
    simp only [normalizedIntertwining_apply, LinearMap.comp_apply, map_smul]
    have hv := LinearMap.congr_fun hcomp_M v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
    rw [hv, smul_smul, smul_smul, hrw]
    congr 1
    field_simp [hrs1, hrs2, hru]
  · have hnoc := (nocancel_ofIdx_mul_iff P b hi w).mpr hmem
    ext v
    simp only [normalizedIntertwining_apply, LinearMap.comp_apply, map_smul,
      hM_mul s w g hnoc, hr_mul s w g hnoc]
    rw [smul_smul, mul_inv_rev]

section FullOrbitLaws

variable {χ : X}
  (hM_one : ∀ g : P.weylGroup, M 1 (g • χ) = LinearMap.id)
  (hM_mul : ∀ (w₁ w₂ g : P.weylGroup),
    (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
      M (w₁ * w₂) (g • χ) = (M w₁ ((w₂ * g) • χ)).comp (M w₂ (g • χ)))
  (hr_one : ∀ g : P.weylGroup, r 1 (g • χ) = 1)
  (hr_mul : ∀ (w₁ w₂ g : P.weylGroup),
    (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
      r (w₁ * w₂) (g • χ) = r w₁ ((w₂ * g) • χ) * r w₂ (g • χ))
  (hr_simple_ne : ∀ j ∈ b.support, ∀ g : P.weylGroup,
    r (RootPairing.weylGroup.ofIdx P j) (g • χ) ≠ 0)
  (hinv : ∀ j ∈ b.support, ∀ g : P.weylGroup,
    (M (RootPairing.weylGroup.ofIdx P j) ((RootPairing.weylGroup.ofIdx P j * g) • χ)).comp
      (M (RootPairing.weylGroup.ofIdx P j) (g • χ)) =
      (r (RootPairing.weylGroup.ofIdx P j) ((RootPairing.weylGroup.ofIdx P j * g) • χ) *
        r (RootPairing.weylGroup.ofIdx P j) (g • χ)) • LinearMap.id)

include hM_one hM_mul hr_one hr_mul hr_simple_ne hinv

/-- **Langlands–Shahidi Unconditional Full-Group Cocycle Theorem (orbit-localized form)**:
`N(w₁ * w₂, χ) = N(w₁, w₂ • χ) ∘ N(w₂, χ)` across ALL `w₁, w₂ : P.weylGroup`. -/
theorem normalizedIntertwining_mul_of_orbit (w₁ w₂ : P.weylGroup) :
    normalizedIntertwining M r (w₁ * w₂) χ =
      (normalizedIntertwining M r w₁ (w₂ • χ)).comp (normalizedIntertwining M r w₂ χ) := by
  suffices hgen : ∀ (l : List b.support) (u₂ g : P.weylGroup),
      normalizedIntertwining M r (TauCeti.wordProd P b l * u₂) (g • χ) =
        (normalizedIntertwining M r (TauCeti.wordProd P b l) ((u₂ * g) • χ)).comp
          (normalizedIntertwining M r u₂ (g • χ)) by
    obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w₁
    simpa only [one_smul, mul_one] using hgen l w₂ 1
  intro l
  induction l with
  | nil =>
    intro u₂ g
    rw [TauCeti.wordProd_nil, one_mul,
      normalizedIntertwining_one M r (hM_one (u₂ * g)) (hr_one (u₂ * g)), LinearMap.id_comp]
  | cons j l' ih =>
    intro u₂ g
    have hstep := normalizedIntertwining_ofIdx_mul P b M r hM_mul hr_one hr_mul hr_simple_ne hinv
      j.2 (TauCeti.wordProd P b l') (u₂ * g)
    rw [← mul_assoc (TauCeti.wordProd P b l') u₂ g] at hstep
    rw [TauCeti.wordProd_cons, mul_assoc,
      normalizedIntertwining_ofIdx_mul P b M r hM_mul hr_one hr_mul hr_simple_ne hinv j.2
        (TauCeti.wordProd P b l' * u₂) g,
      ih u₂ g, ← LinearMap.comp_assoc, ← hstep]

/-- Normalized simple-reflection involution identity `N(s_i, s_i • χ) ∘ N(s_i, χ) = id`. -/
theorem normalizedIntertwining_ofIdx_comp_self {i : ι} (hi : i ∈ b.support) :
    (normalizedIntertwining M r (RootPairing.weylGroup.ofIdx P i)
        (RootPairing.weylGroup.ofIdx P i • χ)).comp
      (normalizedIntertwining M r (RootPairing.weylGroup.ofIdx P i) χ) = LinearMap.id := by
  have hstep := normalizedIntertwining_ofIdx_mul P b M r hM_mul hr_one hr_mul hr_simple_ne hinv
    hi (RootPairing.weylGroup.ofIdx P i) 1
  rw [RootPairing.weylGroup.ofIdx_mul_self, mul_one, one_smul] at hstep
  rw [← hstep]
  have h1 := hM_one 1
  have hr1 := hr_one 1
  rw [one_smul] at h1 hr1
  exact normalizedIntertwining_one M r h1 hr1

/-- Group-inverse identity `N(w⁻¹, w • χ) ∘ N(w, χ) = id` for every `w : P.weylGroup`. -/
theorem normalizedIntertwining_inv_comp (w : P.weylGroup) :
    (normalizedIntertwining M r w⁻¹ (w • χ)).comp (normalizedIntertwining M r w χ) =
      LinearMap.id := by
  rw [← normalizedIntertwining_mul_of_orbit P b M r hM_one hM_mul hr_one hr_mul hr_simple_ne hinv,
    inv_mul_cancel]
  have h1 := hM_one 1
  have hr1 := hr_one 1
  rw [one_smul] at h1 hr1
  exact normalizedIntertwining_one M r h1 hr1

end FullOrbitLaws

/-- **Langlands–Shahidi Unconditional Full-Group Cocycle Theorem (global form)**:
`N(w₁ * w₂, χ) = N(w₁, w₂ • χ) ∘ N(w₂, χ)` for all `w₁, w₂ : P.weylGroup` and `χ : X`. -/
theorem normalizedIntertwining_mul
    (hM_one : ∀ θ : X, M 1 θ = LinearMap.id)
    (hM_mul : ∀ (w₁ w₂ : P.weylGroup) (θ : X),
      (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        M (w₁ * w₂) θ = (M w₁ (w₂ • θ)).comp (M w₂ θ))
    (hr_one : ∀ θ : X, r 1 θ = 1)
    (hr_mul : ∀ (w₁ w₂ : P.weylGroup) (θ : X),
      (∀ α ∈ weylInversionFinset P b w₂, ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) →
        r (w₁ * w₂) θ = r w₁ (w₂ • θ) * r w₂ θ)
    (hr_simple_ne : ∀ j ∈ b.support, ∀ θ : X, r (RootPairing.weylGroup.ofIdx P j) θ ≠ 0)
    (hinv : ∀ j ∈ b.support, ∀ θ : X,
      (M (RootPairing.weylGroup.ofIdx P j) (RootPairing.weylGroup.ofIdx P j • θ)).comp
        (M (RootPairing.weylGroup.ofIdx P j) θ) =
        (r (RootPairing.weylGroup.ofIdx P j) (RootPairing.weylGroup.ofIdx P j • θ) *
          r (RootPairing.weylGroup.ofIdx P j) θ) • LinearMap.id)
    (w₁ w₂ : P.weylGroup) (χ : X) :
    normalizedIntertwining M r (w₁ * w₂) χ =
      (normalizedIntertwining M r w₁ (w₂ • χ)).comp (normalizedIntertwining M r w₂ χ) :=
  normalizedIntertwining_mul_of_orbit P b M r
    (fun g ↦ hM_one (g • χ))
    (fun u₁ u₂ g h ↦ by
      rw [mul_smul]
      exact hM_mul u₁ u₂ (g • χ) h)
    (fun g ↦ hr_one (g • χ))
    (fun u₁ u₂ g h ↦ by
      rw [mul_smul]
      exact hr_mul u₁ u₂ (g • χ) h)
    (fun j hj g ↦ hr_simple_ne j hj (g • χ))
    (fun j hj g ↦ by
      rw [mul_smul]
      exact hinv j hj (g • χ))
    w₁ w₂

end OrbitCocycle

/-- Spherical vector eigenvalue of `N(w, χ)` when `r(w, χ) = gkWeylProduct P b normFactor ...`:
`N(w, χ)(f₀ χ) = (∏_{α ∈ Φ⁺(w)} rootFactor α (...) / normFactor α (...)) • f₀ (w • χ)`. -/
theorem normalizedIntertwining_spherical_eigenvalue (P : RootPairing ι R M N) (b : P.Base)
    [Fintype ι] [DecidablePred b.IsPos] {X V : Type*} [MulAction P.weylGroup X]
    [AddCommGroup V] [Module ℂ V]
    (rootFactor normFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (f₀ : X → V) {w : P.weylGroup} {χ : X}
    (hMsph : M w χ (f₀ χ) = gkWeylProduct P b rootFactor evalCoroot w χ • f₀ (w • χ)) :
    normalizedIntertwining M (gkWeylProduct P b normFactor evalCoroot) w χ (f₀ χ) =
      (∏ α ∈ weylInversionFinset P b w,
        (rootFactor α (evalCoroot χ α) / normFactor α (evalCoroot χ α))) • f₀ (w • χ) := by
  rw [normalizedIntertwining_apply, hMsph, smul_smul, gkWeylProduct, gkWeylProduct,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm]

/-- In the Casselman–Langlands unramified normalization `r = gkWeylProduct P b rootFactor ...`
with `r w χ ≠ 0`, `N(w, χ)` sends the spherical vector `f₀ χ` directly to `f₀ (w • χ)`. -/
theorem normalizedIntertwining_spherical_fixed (P : RootPairing ι R M N) (b : P.Base)
    [Fintype ι] [DecidablePred b.IsPos] {X V : Type*} [MulAction P.weylGroup X]
    [AddCommGroup V] [Module ℂ V]
    (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ)
    (M : P.weylGroup → X → (V →ₗ[ℂ] V)) (f₀ : X → V) {w : P.weylGroup} {χ : X}
    (hMsph : M w χ (f₀ χ) = gkWeylProduct P b rootFactor evalCoroot w χ • f₀ (w • χ))
    (hne : gkWeylProduct P b rootFactor evalCoroot w χ ≠ 0) :
    normalizedIntertwining M (gkWeylProduct P b rootFactor evalCoroot) w χ (f₀ χ) = f₀ (w • χ) := by
  rw [normalizedIntertwining_apply, hMsph, smul_smul, inv_mul_cancel₀ hne, one_smul]

end NormalizedIntertwiningCocycle

/-! ### Non-scalar two-`K`-type intertwining model, concrete `A₁`/`A₂` witnesses, and sharpness -/

section ConcreteWitnesses

local instance instIsReducedTypeA (n : ℕ) :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).IsReduced :=
  RootPairing.isReduced_of_pairing_comm _
    TauCeti.DynkinType.pairing_typeASimplyConnectedRootDatum_comm

attribute [local instance] Classical.propDecidable

/-- Ramified (Iwahori/Steinberg `K`-type) rank-one Euler factor `(z - q_α⁻¹) / (1 - z)`. -/
noncomputable def ramifiedEulerQuotient {ι : Type*} (qInv : ι → ℂ) (α : ι) (z : ℂ) : ℂ :=
  (z - qInv α) / (1 - z)

/-- Spherical standard basis vector `e₀ = (1, 0)` of `Fin 2 → ℂ`. -/
def sphericalBasisVec : Fin 2 → ℂ := ![1, 0]

/-- Ramified `K`-type basis vector `e₁ = (0, 1)` of `Fin 2 → ℂ`. -/
def ramifiedBasisVec : Fin 2 → ℂ := ![0, 1]

/-- Concrete two-`K`-type intertwining operator family on `Fin 2 → ℂ`, acting by the unramified
Gindikin–Karpelevich product on coordinate `0` and by the ramified product on coordinate `1`. -/
noncomputable def twoKTypeIntertwining {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (qInv : ι → ℂ) (evalCoroot : X → ι → ℂ)
    (w : P.weylGroup) (χ : X) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![gkWeylProduct P b (unramifiedEulerQuotient qInv) evalCoroot w χ * v 0,
    gkWeylProduct P b (ramifiedEulerQuotient qInv) evalCoroot w χ * v 1]
  map_add' v₁ v₂ := by
    ext k
    fin_cases k
    · simp [mul_add]
    · simp [mul_add]
  map_smul' c v := by
    ext k
    fin_cases k
    · simp [mul_left_comm]
    · simp [mul_left_comm]

@[simp]
theorem twoKTypeIntertwining_apply_zero {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (qInv : ι → ℂ) (evalCoroot : X → ι → ℂ)
    (w : P.weylGroup) (χ : X) (v : Fin 2 → ℂ) :
    twoKTypeIntertwining P b qInv evalCoroot w χ v 0 =
      gkWeylProduct P b (unramifiedEulerQuotient qInv) evalCoroot w χ * v 0 := rfl

@[simp]
theorem twoKTypeIntertwining_apply_one {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (qInv : ι → ℂ) (evalCoroot : X → ι → ℂ)
    (w : P.weylGroup) (χ : X) (v : Fin 2 → ℂ) :
    twoKTypeIntertwining P b qInv evalCoroot w χ v 1 =
      gkWeylProduct P b (ramifiedEulerQuotient qInv) evalCoroot w χ * v 1 := rfl

/-- Key rank-one algebraic identity matching the product of ramified factors at `z⁻¹` and `z` with
the product of unramified Gindikin–Karpelevich factors for every `z ≠ 0`. -/
theorem ramifiedEulerQuotient_inv_mul_eq {ι : Type*} (qInv : ι → ℂ) (α : ι) {z : ℂ} (hz : z ≠ 0) :
    ramifiedEulerQuotient qInv α z⁻¹ * ramifiedEulerQuotient qInv α z =
      unramifiedEulerQuotient qInv α z⁻¹ * unramifiedEulerQuotient qInv α z := by
  simp only [ramifiedEulerQuotient, unramifiedEulerQuotient]
  by_cases hz1 : z = 1
  · subst hz1
    simp
  · have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hzinv1 : 1 - z⁻¹ ≠ 0 := fun hc ↦ hz1 (inv_eq_one.mp (sub_eq_zero.mp hc).symm)
    field_simp [hz, h1z, hzinv1]

/-- The two-`K`-type intertwining operator satisfies the reduced-step cocycle across all
non-cancelling pairs `(w₁, w₂)`. -/
theorem twoKTypeIntertwining_mul {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    [MulAction P.weylGroup X] (qInv : ι → ℂ) (evalCoroot : X → ι → ℂ)
    (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
      evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
    (hq : ∀ (g : P.weylGroup) (α : ι), qInv (P.weylGroupToPerm g α) = qInv α)
    {w₁ w₂ : P.weylGroup} (χ : X)
    (hnocancel : ∀ α ∈ weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    twoKTypeIntertwining P b qInv evalCoroot (w₁ * w₂) χ =
      (twoKTypeIntertwining P b qInv evalCoroot w₁ (w₂ • χ)).comp
        (twoKTypeIntertwining P b qInv evalCoroot w₂ χ) := by
  have hunr : ∀ (g : P.weylGroup) (α : ι) (z : ℂ),
      unramifiedEulerQuotient qInv (P.weylGroupToPerm g α) z = unramifiedEulerQuotient qInv α z :=
    fun g α z ↦ by simp only [unramifiedEulerQuotient, hq g α]
  have hram : ∀ (g : P.weylGroup) (α : ι) (z : ℂ),
      ramifiedEulerQuotient qInv (P.weylGroupToPerm g α) z = ramifiedEulerQuotient qInv α z :=
    fun g α z ↦ by simp only [ramifiedEulerQuotient, hq g α]
  apply LinearMap.ext
  intro v
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, LinearMap.comp_apply, twoKTypeIntertwining_apply_zero,
      gkWeylProduct_mul P b (unramifiedEulerQuotient qInv) evalCoroot heval hunr χ hnocancel,
      mul_assoc]
  · simp only [Fin.mk_one, LinearMap.comp_apply, twoKTypeIntertwining_apply_one,
      gkWeylProduct_mul P b (ramifiedEulerQuotient qInv) evalCoroot heval hram χ hnocancel,
      mul_assoc]

/-- On `M` over `ℤ` with `weightZPowCorootEval P u` (`u ≠ 0`), `twoKTypeIntertwining` satisfies
the exact rank-one involution identity on all of `Fin 2 → ℂ`. -/
theorem twoKTypeIntertwining_involution {ι M N : Type*} [Fintype ι]
    [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [P.IsReduced] (b : P.Base) [DecidablePred b.IsPos]
    (qInv : ι → ℂ) {u : ℂ} (hu : u ≠ 0) {i : ι} (hi : i ∈ b.support) (x : M) :
    (twoKTypeIntertwining P b qInv (weightZPowCorootEval P u)
        (RootPairing.weylGroup.ofIdx P i) (RootPairing.weylGroup.ofIdx P i • x)).comp
      (twoKTypeIntertwining P b qInv (weightZPowCorootEval P u)
        (RootPairing.weylGroup.ofIdx P i) x) =
      (gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u)
          (RootPairing.weylGroup.ofIdx P i) (RootPairing.weylGroup.ofIdx P i • x) *
        gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u)
          (RootPairing.weylGroup.ofIdx P i) x) • LinearMap.id := by
  have hz_ne : weightZPowCorootEval P u x i ≠ 0 := zpow_ne_zero _ hu
  have hz_refl : weightZPowCorootEval P u (RootPairing.weylGroup.ofIdx P i • x) i =
      (weightZPowCorootEval P u x i)⁻¹ := by
    simp only [weightZPowCorootEval, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.coroot'_reflection_self, zpow_neg]
  apply LinearMap.ext
  intro v
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, LinearMap.comp_apply, twoKTypeIntertwining_apply_zero,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp only [Fin.mk_one, LinearMap.comp_apply, twoKTypeIntertwining_apply_one,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      gkWeylProduct_ofIdx P b _ _ hi, hz_refl]
    rw [← mul_assoc, ramifiedEulerQuotient_inv_mul_eq qInv i hz_ne]

/-- After normalizing by `gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval
  P u)`,
`twoKTypeIntertwining` satisfies the unconditional full-group cocycle across ALL `w₁, w₂ ∈ W`. -/
theorem normalized_twoKTypeIntertwining_mul {ι M N : Type*} [Fintype ι]
    [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) [P.IsReduced] (b : P.Base) [DecidablePred b.IsPos]
    (qInv : ι → ℂ) {u : ℂ} (hu : u ≠ 0)
    (hq : ∀ (g : P.weylGroup) (α : ι), qInv (P.weylGroupToPerm g α) = qInv α) {x : M}
    (hr_ne : ∀ j ∈ b.support, ∀ g : P.weylGroup,
      gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u)
        (RootPairing.weylGroup.ofIdx P j) (g • x) ≠ 0)
    (w₁ w₂ : P.weylGroup) :
    normalizedIntertwining
        (twoKTypeIntertwining P b qInv (weightZPowCorootEval P u))
        (gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u))
        (w₁ * w₂) x =
      (normalizedIntertwining
          (twoKTypeIntertwining P b qInv (weightZPowCorootEval P u))
          (gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u))
          w₁ (w₂ • x)).comp
        (normalizedIntertwining
          (twoKTypeIntertwining P b qInv (weightZPowCorootEval P u))
          (gkWeylProduct P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u))
          w₂ x) := by
  have hunr : ∀ (g : P.weylGroup) (α : ι) (z : ℂ),
      unramifiedEulerQuotient qInv (P.weylGroupToPerm g α) z = unramifiedEulerQuotient qInv α z :=
    fun g α z ↦ by simp only [unramifiedEulerQuotient, hq g α]
  apply normalizedIntertwining_mul_of_orbit P b
  · intro g
    apply LinearMap.ext
    intro v
    ext k
    fin_cases k
    · simp
    · simp
  · intro u₁ u₂ g hnoc
    rw [mul_smul]
    exact twoKTypeIntertwining_mul P b qInv (weightZPowCorootEval P u)
      (weightZPowCorootEval_smul P u) hq (g • x) hnoc
  · exact fun g ↦ gkWeylProduct_one P b _ _ (g • x)
  · intro u₁ u₂ g hnoc
    rw [mul_smul]
    exact gkWeylProduct_mul P b (unramifiedEulerQuotient qInv) (weightZPowCorootEval P u)
      (weightZPowCorootEval_smul P u) hunr (g • x) hnoc
  · exact hr_ne
  · intro j hj g
    rw [mul_smul]
    exact twoKTypeIntertwining_involution P b qInv hu hj (g • x)

/-- Pinned simply connected integral root pairing of type `A₁` (`SL₂`). -/
abbrev sl2RootPairing : RootPairing (Fin (1 * (1 + 1))) ℤ (Fin 1 → ℤ) (Fin 1 → ℤ) :=
  TauCeti.DynkinType.typeASimplyConnectedRootDatum 1

/-- Bourbaki base of `sl2RootPairing` (`A₁`). -/
def sl2Base : sl2RootPairing.Base := TauCeti.DynkinType.typeASimplyConnectedBase 1

/-- Unique simple reflection `s₀` of `sl2RootPairing`. -/
noncomputable def sl2SimpleRefl : sl2RootPairing.weylGroup :=
  RootPairing.weylGroup.ofIdx sl2RootPairing (TauCeti.DynkinType.typeASimpleIndex 1 0)

/-- Explicit longest element `w₀ = s₀` of `sl2RootPairing`. -/
noncomputable def sl2Longest : sl2RootPairing.weylGroup := sl2SimpleRefl

/-- Pinned simply connected integral root pairing of type `A₂` (`SL₃`). -/
abbrev sl3RootPairing : RootPairing (Fin (2 * (2 + 1))) ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) :=
  TauCeti.DynkinType.typeASimplyConnectedRootDatum 2

/-- Bourbaki base of `sl3RootPairing` (`A₂`). -/
def sl3Base : sl3RootPairing.Base := TauCeti.DynkinType.typeASimplyConnectedBase 2

/-- First simple reflection `s₀` of `sl3RootPairing`. -/
noncomputable def sl3Refl0 : sl3RootPairing.weylGroup :=
  RootPairing.weylGroup.ofIdx sl3RootPairing (TauCeti.DynkinType.typeASimpleIndex 2 0)

/-- Second simple reflection `s₁` of `sl3RootPairing`. -/
noncomputable def sl3Refl1 : sl3RootPairing.weylGroup :=
  RootPairing.weylGroup.ofIdx sl3RootPairing (TauCeti.DynkinType.typeASimpleIndex 2 1)

/-- Explicit longest element `w₀ = s₀ * s₁ * s₀` of `sl3RootPairing`. -/
noncomputable def sl3Longest : sl3RootPairing.weylGroup := sl3Refl0 * sl3Refl1 * sl3Refl0

private lemma typeASimpleIndex_mem_base (n : ℕ) (i : Fin n) :
    TauCeti.DynkinType.typeASimpleIndex n i ∈
      (TauCeti.DynkinType.typeASimplyConnectedBase n).support := by
  rw [TauCeti.DynkinType.mem_typeASimplyConnectedBase_support,
    TauCeti.DynkinType.typeASimpleIndex_val]
  exact i.isLt

/-- `sl2RootPairing` has exactly `1` positive root. -/
theorem card_posRootFinset_sl2 :
    (posRootFinset sl2RootPairing sl2Base).card = 1 := by
  rw [posRootFinset_eq_posRootsFinset, TauCeti.card_posRootsFinset,
    TauCeti.DynkinType.ncard_posRoots_typeASimplyConnectedRootDatum]
  decide

/-- The explicit longest element `sl2Longest = s₀` of `A₁` has full inversion finset. -/
theorem weylInversionFinset_sl2Longest :
    weylInversionFinset sl2RootPairing sl2Base sl2Longest =
      posRootFinset sl2RootPairing sl2Base := by
  have hmem := typeASimpleIndex_mem_base 1 0
  have hcard : (weylInversionFinset sl2RootPairing sl2Base sl2Longest).card =
      (posRootFinset sl2RootPairing sl2Base).card := by
    rw [sl2Longest, sl2SimpleRefl, card_weylInversionFinset_ofIdx sl2RootPairing sl2Base hmem,
      card_posRootFinset_sl2]
  exact Finset.eq_of_subset_of_card_le
    (weylInversionFinset_subset_posRootFinset sl2RootPairing sl2Base sl2Longest) hcard.ge

/-- `sl3RootPairing` has exactly `3` positive roots. -/
theorem card_posRootFinset_sl3 :
    (posRootFinset sl3RootPairing sl3Base).card = 3 := by
  rw [posRootFinset_eq_posRootsFinset, TauCeti.card_posRootsFinset,
    TauCeti.DynkinType.ncard_posRoots_typeASimplyConnectedRootDatum]
  decide

private lemma coroot_apply_typeASimpleIndex (n : ℕ) (i : Fin n) (x : Fin n → ℤ) :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).coroot'
      (TauCeti.DynkinType.typeASimpleIndex n i) x = x i := by
  change (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).toLinearMap x
      ((TauCeti.DynkinType.typeASimplyConnectedRootDatum n).coroot
        (TauCeti.DynkinType.typeASimpleIndex n i)) = x i
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex, dotProduct_single, mul_one]

private lemma sl3Refl0_smul_apply (x : Fin 2 → ℤ) : sl3Refl0 • x = ![-x 0, x 0 + x 1] := by
  rw [sl3Refl0, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, coroot_apply_typeASimpleIndex,
    TauCeti.DynkinType.root_typeASimpleIndex]
  ext k
  fin_cases k
  · simp [CartanMatrix.A_two]
    ring
  · simp [CartanMatrix.A_two]
    ring

private lemma sl3Refl1_smul_apply (x : Fin 2 → ℤ) : sl3Refl1 • x = ![x 0 + x 1, -x 1] := by
  rw [sl3Refl1, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, coroot_apply_typeASimpleIndex,
    TauCeti.DynkinType.root_typeASimpleIndex]
  ext k
  fin_cases k
  · simp [CartanMatrix.A_two]
  · simp [CartanMatrix.A_two]
    ring

private lemma sl3Longest_smul_vec (a b : ℤ) : sl3Longest • ![a, b] = ![-b, -a] := by
  rw [sl3Longest, mul_smul, mul_smul, sl3Refl0_smul_apply, sl3Refl1_smul_apply,
    sl3Refl0_smul_apply]
  ext k
  fin_cases k
  · simp
  · simp

/-- The explicit longest element `sl3Longest = s₀ * s₁ * s₀` of `A₂` has full inversion finset
`posRootFinset sl3RootPairing sl3Base`. -/
theorem weylInversionFinset_sl3Longest :
    weylInversionFinset sl3RootPairing sl3Base sl3Longest =
      posRootFinset sl3RootPairing sl3Base := by
  let α₀ : Fin 6 := TauCeti.DynkinType.typeASimpleIndex 2 0
  let α₁ : Fin 6 := TauCeti.DynkinType.typeASimpleIndex 2 1
  have hα₀_mem : α₀ ∈ sl3Base.support := typeASimpleIndex_mem_base 2 0
  have hα₁_mem : α₁ ∈ sl3Base.support := typeASimpleIndex_mem_base 2 1
  have hroot₀ : sl3RootPairing.root α₀ = ![2, -1] := by
    rw [show α₀ = _ from rfl, TauCeti.DynkinType.root_typeASimpleIndex]
    ext k
    fin_cases k
    · simp [CartanMatrix.A_two]
    · simp [CartanMatrix.A_two]
  have hroot₁ : sl3RootPairing.root α₁ = ![-1, 2] := by
    rw [show α₁ = _ from rfl, TauCeti.DynkinType.root_typeASimpleIndex]
    ext k
    fin_cases k
    · simp [CartanMatrix.A_two]
    · simp [CartanMatrix.A_two]
  have hw₀_α₀ : sl3RootPairing.weylGroupToPerm sl3Longest α₀ =
      sl3RootPairing.reflectionPerm α₁ α₁ := by
    apply sl3RootPairing.root.injective
    rw [← sl3RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, hroot₀, hroot₁, sl3Longest_smul_vec]
    ext k
    fin_cases k
    · norm_num
    · norm_num
  have hw₀_α₁ : sl3RootPairing.weylGroupToPerm sl3Longest α₁ =
      sl3RootPairing.reflectionPerm α₀ α₀ := by
    apply sl3RootPairing.root.injective
    rw [← sl3RootPairing.weylGroup_apply_root, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, hroot₀, hroot₁, sl3Longest_smul_vec]
    ext k
    fin_cases k
    · norm_num
    · norm_num
  have hsub : ↑sl3Base.support ⊆ TauCeti.inversions sl3RootPairing sl3Base sl3Longest := by
    intro k hk
    have hklt : (k : ℕ) < 2 := TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp hk
    have h0 : (α₀ : ℕ) = 0 := TauCeti.DynkinType.typeASimpleIndex_val (0 : Fin 2)
    have h1 : (α₁ : ℕ) = 1 := TauCeti.DynkinType.typeASimpleIndex_val (1 : Fin 2)
    have hcases : k = α₀ ∨ k = α₁ := by
      rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with hk0 | hk1
      · exact Or.inl (Fin.ext (hk0.trans h0.symm))
      · exact Or.inr (Fin.ext (hk1.trans h1.symm))
    rw [TauCeti.mem_inversions]
    rcases hcases with rfl | rfl
    · refine ⟨sl3Base.isPos_of_mem_support hα₀_mem, ?_⟩
      rw [hw₀_α₀, isPos_reflectionPerm_self_iff_not, not_not]
      exact sl3Base.isPos_of_mem_support hα₁_mem
    · refine ⟨sl3Base.isPos_of_mem_support hα₁_mem, ?_⟩
      rw [hw₀_α₁, isPos_reflectionPerm_self_iff_not, not_not]
      exact sl3Base.isPos_of_mem_support hα₀_mem
  have hinv_set := TauCeti.inversions_eq_posRoots_of_support_subset hsub
  ext β
  rw [mem_weylInversionFinset, ← TauCeti.mem_inversions, hinv_set, TauCeti.mem_posRoots,
    mem_posRootFinset]

/-- Explicit evaluation of the `3`-factor Gindikin–Karpelevich product on `A₂` (`SL₃`) at
`sl3Longest = s₀ * s₁ * s₀`, `q⁻¹ = 1/3`, `u = 1/2`, and regular weight `![1, 1] : Fin 2 → ℤ`,
yielding `275 / 81`. -/
theorem gkWeylProduct_sl3Longest_eval :
    gkWeylProduct sl3RootPairing sl3Base
        (unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
        (weightZPowCorootEval sl3RootPairing (1 / 2 : ℂ))
        sl3Longest (![1, 1] : Fin 2 → ℤ) = (275 / 81 : ℂ) := by
  have hα₀_mem := typeASimpleIndex_mem_base 2 0
  have hα₁_mem := typeASimpleIndex_mem_base 2 1
  have hc0 : (weylInversionFinset sl3RootPairing sl3Base sl3Refl0).card = 1 :=
    card_weylInversionFinset_ofIdx sl3RootPairing sl3Base hα₀_mem
  have hc1 : (weylInversionFinset sl3RootPairing sl3Base sl3Refl1).card = 1 :=
    card_weylInversionFinset_ofIdx sl3RootPairing sl3Base hα₁_mem
  have hc_long : (weylInversionFinset sl3RootPairing sl3Base sl3Longest).card = 3 := by
    rw [weylInversionFinset_sl3Longest, card_posRootFinset_sl3]
  have hle_top := card_weylInversionFinset_mul_le sl3RootPairing sl3Base
    sl3Refl0 (sl3Refl1 * sl3Refl0)
  have hle_mid := card_weylInversionFinset_mul_le sl3RootPairing sl3Base sl3Refl1 sl3Refl0
  have hlong_assoc : sl3Refl0 * (sl3Refl1 * sl3Refl0) = sl3Longest :=
    (mul_assoc sl3Refl0 sl3Refl1 sl3Refl0).symm
  rw [hlong_assoc] at hle_top
  have hmid_card : (weylInversionFinset sl3RootPairing sl3Base (sl3Refl1 * sl3Refl0)).card = 2 := by
    omega
  have hnoc_top := (card_weylInversionFinset_mul_eq_add_iff sl3RootPairing sl3Base
    sl3Refl0 (sl3Refl1 * sl3Refl0)).mp (by rw [hlong_assoc, hc_long, hc0, hmid_card])
  have hnoc_mid := (card_weylInversionFinset_mul_eq_add_iff sl3RootPairing sl3Base
    sl3Refl1 sl3Refl0).mp (by rw [hmid_card, hc1, hc0])
  have hunr : ∀ (g : sl3RootPairing.weylGroup) (α : Fin 6) (z : ℂ),
      unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)) (sl3RootPairing.weylGroupToPerm g α) z =
        unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)) α z := fun _ _ _ ↦ rfl
  rw [← hlong_assoc,
    gkWeylProduct_mul sl3RootPairing sl3Base _ _ (weightZPowCorootEval_smul _ _) hunr _ hnoc_top,
    gkWeylProduct_mul sl3RootPairing sl3Base _ _ (weightZPowCorootEval_smul _ _) hunr _ hnoc_mid,
    mul_smul, sl3Refl0_smul_apply, sl3Refl1_smul_apply, sl3Refl0, sl3Refl1,
    gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hα₀_mem,
    gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hα₁_mem,
    gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hα₀_mem]
  simp only [weightZPowCorootEval, coroot_apply_typeASimpleIndex, unramifiedEulerQuotient,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma unramifiedEulerQuotient_third_half_zpow_ne_zero {m : ℤ} (hm : m ≠ 0) :
    unramifiedEulerQuotient (fun _ : Fin 6 ↦ (1 / 3 : ℂ)) 0 ((1 / 2 : ℂ) ^ m) ≠ 0 := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    simp only [unramifiedEulerQuotient, hk, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have hpow_ge : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    have hpow_ne_three : 2 ^ (k + 1) ≠ 3 := by
      rcases k with _ | k'
      · decide
      · have h4 : 2 ^ 2 ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hc1 : (1 : ℂ) - ((2 : ℂ) ^ (k + 1)) ≠ 0 := fun hc ↦ by
      have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        push_cast
        exact (sub_eq_zero.mp hc).symm
      have hnat := Nat.cast_injective heq
      omega
    have hc2 : (1 : ℂ) - (3 : ℂ)⁻¹ * ((2 : ℂ) ^ (k + 1)) ≠ 0 := fun hc ↦ by
      have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((3 : ℕ) : ℂ) := by
        push_cast
        linear_combination -3 * hc
      exact hpow_ne_three (Nat.cast_injective heq)
    exact div_ne_zero hc2 hc1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    simp only [unramifiedEulerQuotient, hk, zpow_natCast, one_div, inv_pow]
    have hpow_ge : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
    have hpow_ne_zero : ((2 : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hc1 : (1 : ℂ) - ((2 : ℂ) ^ (k + 1))⁻¹ ≠ 0 := fun hc ↦ by
      have heq : ((2 ^ (k + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        push_cast
        exact inv_eq_one.mp (sub_eq_zero.mp hc).symm
      have hnat := Nat.cast_injective heq
      omega
    have hc2 : (1 : ℂ) - (3 : ℂ)⁻¹ * ((2 : ℂ) ^ (k + 1))⁻¹ ≠ 0 := fun hc ↦ by
      have hcast : ((3 * 2 ^ (k + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        push_cast
        field_simp [hpow_ne_zero] at hc
        linear_combination hc
      have hnat := Nat.cast_injective hcast
      omega
    exact div_ne_zero hc2 hc1

private lemma sl3_coroot_regular_ones (β : Fin 6) :
    sl3RootPairing.coroot' β (![1, 1] : Fin 2 → ℤ) ≠ 0 := by
  let p := (TauCeti.DynkinType.typeAIndexEquiv 2).symm β
  have hpβ : TauCeti.DynkinType.typeAIndexEquiv 2 p = β := Equiv.apply_symm_apply _ β
  change sl3RootPairing.toLinearMap (![1, 1] : Fin 2 → ℤ) (sl3RootPairing.coroot β) ≠ 0
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum, ← hpβ]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, TauCeti.DynkinType.coroot_typeAIndexEquiv]
  have hsum : ∀ a : Fin 3,
      (if a ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0) +
        (if a ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0) = 2 - (a : ℤ) := by
    rintro ⟨av, hav⟩
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one]
    omega
  have heq :
      ((if p.val.1 ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0) -
          (if p.val.2 ≤ (0 : Fin 2).castSucc then (1 : ℤ) else 0)) +
        ((if p.val.1 ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0) -
          (if p.val.2 ≤ (1 : Fin 2).castSucc then (1 : ℤ) else 0)) =
        (p.val.2 : ℤ) - (p.val.1 : ℤ) := by
    linarith [hsum p.val.1, hsum p.val.2]
  rw [heq]
  have hne : (p.val.1 : ℕ) ≠ (p.val.2 : ℕ) := fun h ↦ p.property (Fin.ext h)
  omega

/-- Unconditional joint non-vacuity witness on `sl2RootPairing` (`A₁`) and `sl3RootPairing` (`A₂`)
establishing positive-root cardinalities `1` and `3`, explicit longest-element value `275 / 81`,
non-scalar action of `twoKTypeIntertwining` on `Fin 2 → ℂ`, and the full-group cocycle of its
Langlands–Shahidi normalization across all `w₁, w₂ ∈ W(A₂)`. -/
theorem exists_sl2_sl3_gk_witness :
    let q₃ : Fin 6 → ℂ := fun _ ↦ (1 / 3 : ℂ)
    let ev₃ := weightZPowCorootEval sl3RootPairing (1 / 2 : ℂ)
    let χ₃ : Fin 2 → ℤ := ![1, 1]
    let M₃ := twoKTypeIntertwining sl3RootPairing sl3Base q₃ ev₃
    let r₃ := gkWeylProduct sl3RootPairing sl3Base (unramifiedEulerQuotient q₃) ev₃
    (posRootFinset sl2RootPairing sl2Base).card = 1 ∧
      (posRootFinset sl3RootPairing sl3Base).card = 3 ∧
      r₃ sl3Longest χ₃ = (275 / 81 : ℂ) ∧
      (M₃ sl3Refl0 χ₃ sphericalBasisVec 0 = (5 / 3 : ℂ) ∧
        M₃ sl3Refl0 χ₃ ramifiedBasisVec 1 = (1 / 3 : ℂ)) ∧
      ∀ w₁ w₂ : sl3RootPairing.weylGroup,
        normalizedIntertwining M₃ r₃ (w₁ * w₂) χ₃ =
          (normalizedIntertwining M₃ r₃ w₁ (w₂ • χ₃)).comp
            (normalizedIntertwining M₃ r₃ w₂ χ₃) := by
  have hα₀_mem : TauCeti.DynkinType.typeASimpleIndex 2 0 ∈ sl3Base.support :=
    typeASimpleIndex_mem_base 2 0
  refine ⟨card_posRootFinset_sl2, card_posRootFinset_sl3, gkWeylProduct_sl3Longest_eval, ?_, ?_⟩
  · constructor
    · simp only [twoKTypeIntertwining_apply_zero, sphericalBasisVec, Matrix.cons_val_zero, mul_one,
        sl3Refl0, gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hα₀_mem,
        weightZPowCorootEval, coroot_apply_typeASimpleIndex, unramifiedEulerQuotient]
      norm_num
    · simp only [twoKTypeIntertwining_apply_one, ramifiedBasisVec, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, sl3Refl0,
        gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hα₀_mem,
        weightZPowCorootEval, coroot_apply_typeASimpleIndex, ramifiedEulerQuotient]
      norm_num
  · intro w₁ w₂
    apply normalized_twoKTypeIntertwining_mul sl3RootPairing sl3Base
      (fun _ ↦ (1 / 3 : ℂ)) (by norm_num) (fun _ _ ↦ rfl)
    intro j hj g
    rw [gkWeylProduct_ofIdx sl3RootPairing sl3Base _ _ hj, weightZPowCorootEval_smul]
    exact unramifiedEulerQuotient_third_half_zpow_ne_zero
      (sl3_coroot_regular_ones (sl3RootPairing.weylGroupToPerm g⁻¹ j))

/-- For any reflection `s_i` (`i : ι`), `s_i * s_i = 1` has empty Weyl inversion finset. -/
theorem weylInversionFinset_ofIdx_mul_self {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos] (i : ι) :
    weylInversionFinset P b
      (RootPairing.weylGroup.ofIdx P i * RootPairing.weylGroup.ofIdx P i) = ∅ := by
  rw [RootPairing.weylGroup.ofIdx_mul_self, weylInversionFinset_one]

/-- For any reflection `s_i` (`i : ι`), `gkWeylProduct` at `s_i * s_i` equals `1`. -/
theorem gkWeylProduct_ofIdx_mul_self {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ) (i : ι) (χ : X) :
    gkWeylProduct P b rootFactor evalCoroot
      (RootPairing.weylGroup.ofIdx P i * RootPairing.weylGroup.ofIdx P i) χ = 1 := by
  rw [RootPairing.weylGroup.ofIdx_mul_self, gkWeylProduct_one]

/-- **Sharpness of the disjoint-inversion hypothesis (general reflection square)**: for any root
index `i`, the unnormalized multiplicative cocycle identity at `(s_i, s_i)` fails whenever
`gkWeylProduct ... s_i (s_i • χ) * gkWeylProduct ... s_i χ ≠ 1`. -/
theorem gkWeylProduct_ofIdx_mul_self_ne_mul {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    [MulAction P.weylGroup X]
    (rootFactor : ι → ℂ → ℂ) (evalCoroot : X → ι → ℂ) (i : ι) (χ : X)
    (hne : gkWeylProduct P b rootFactor evalCoroot
        (RootPairing.weylGroup.ofIdx P i) (RootPairing.weylGroup.ofIdx P i • χ) *
      gkWeylProduct P b rootFactor evalCoroot (RootPairing.weylGroup.ofIdx P i) χ ≠ 1) :
    gkWeylProduct P b rootFactor evalCoroot
        (RootPairing.weylGroup.ofIdx P i * RootPairing.weylGroup.ofIdx P i) χ ≠
      gkWeylProduct P b rootFactor evalCoroot
          (RootPairing.weylGroup.ofIdx P i) (RootPairing.weylGroup.ofIdx P i • χ) *
        gkWeylProduct P b rootFactor evalCoroot (RootPairing.weylGroup.ofIdx P i) χ := by
  rw [gkWeylProduct_ofIdx_mul_self]
  exact hne.symm

/-- **Compiled sharpness theorem on `sl2RootPairing` (`A₁`)**: the unnormalized Gindikin–Karpelevich
cocycle equation `c(w₁ * w₂, χ) = c(w₁, w₂ • χ) * c(w₂, χ)` does NOT hold unconditionally across
all `w₁, w₂ ∈ W(A₁)`, failing at `w₁ = w₂ = sl2SimpleRefl` (`1 ≠ -5 / 9`). -/
theorem not_forall_gkWeylProduct_unconditional_cocycle :
    ¬ ∀ (w₁ w₂ : sl2RootPairing.weylGroup) (χ : Fin 1 → ℤ),
      gkWeylProduct sl2RootPairing sl2Base (unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
          (weightZPowCorootEval sl2RootPairing (1 / 2 : ℂ)) (w₁ * w₂) χ =
        gkWeylProduct sl2RootPairing sl2Base (unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
            (weightZPowCorootEval sl2RootPairing (1 / 2 : ℂ)) w₁ (w₂ • χ) *
          gkWeylProduct sl2RootPairing sl2Base (unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
            (weightZPowCorootEval sl2RootPairing (1 / 2 : ℂ)) w₂ χ := by
  intro hall
  have hspec := hall sl2SimpleRefl sl2SimpleRefl (![1] : Fin 1 → ℤ)
  have hα₀_mem : TauCeti.DynkinType.typeASimpleIndex 1 0 ∈ sl2Base.support :=
    typeASimpleIndex_mem_base 1 0
  rw [sl2SimpleRefl, gkWeylProduct_ofIdx_mul_self,
    gkWeylProduct_ofIdx sl2RootPairing sl2Base _ _ hα₀_mem,
    gkWeylProduct_ofIdx sl2RootPairing sl2Base _ _ hα₀_mem] at hspec
  simp only [weightZPowCorootEval, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.coroot'_reflection_self,
    coroot_apply_typeASimpleIndex, unramifiedEulerQuotient, Matrix.cons_val_zero] at hspec
  norm_num at hspec

end ConcreteWitnesses

end AutomorphicForm.GindikinKarpelevich.WeylCocycle

end
