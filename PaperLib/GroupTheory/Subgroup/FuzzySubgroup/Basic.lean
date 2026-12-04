module

public import PaperLib.Logic.ManyValued.FuzzySet
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Lattice-Valued Fuzzy Set Calculus and Rosenfeld–Liu $L$-Subgroups

This module develops the lattice-theoretic calculus of $L$-fuzzy sets needed for algebraic
fuzzification, together with the foundational theory of Rosenfeld–Liu $L$-subgroups and normal
$L$-subgroups of arbitrary multiplicative groups:

1. **Complete distributivity and pullback–pushforward calculus**: pointwise
   `CompletelyDistribLattice` structure on `FuzzySet.LFuzzySet L X`, preimage `comap` and its
   Galois connection `gc_map_comap` with Zadeh's pushforward `map`, extremal bounds `tip` and
   `tail` with bounded weak-cut order characterization `le_iff_forall_weakCut_le_tip`, fuzzy points
   `point`, and crisp characteristic $L$-fuzzy sets `charFun`.
2. **Set product on magmas, semigroups, and groups**: convolution product `setProd` of $L$-fuzzy
   sets on `[Mul S]`, associativity `setProd_assoc` on `[Semigroup S]` over completely distributive
   lattices, and exact fuzzy-point translation formulas `setProd_point_left`,
   `setProd_point_right`, and `setProd_point_point` on `[Group G]`.
3. **Rosenfeld–Liu $L$-subgroups and normal $L$-subgroups**: `IsSubgroup` and `IsNormalSubgroup`
   over `[SemilatticeInf L] [Group G]`, nonempty weak-cut subgroups `IsSubgroup.weakCutSubgroup`,
   level-cut characterizations `isSubgroup_iff_weakCut` and `isNormalSubgroup_iff_weakCut`,
   homomorphic pushforward `IsSubgroup.map` and pullback `IsSubgroup.comap`, closure under
   arbitrary infima, characteristic-function characterizations, and non-abelian separation
   witnesses on `Equiv.Perm (Fin 3)` over `Bool`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.FuzzySet.LFuzzySet.instCompletelyDistribLattice`: pointwise
  `CompletelyDistribLattice` structure on `FuzzySet.LFuzzySet L X`.
- `PaperLib.FuzzySet.LFuzzySet.comap`: pullback (preimage) of an $L$-fuzzy set along a map.
- `PaperLib.FuzzySet.LFuzzySet.tip`, `PaperLib.FuzzySet.LFuzzySet.tail`: upper and lower extremal
  membership bounds of an $L$-fuzzy set over a complete lattice.
- `PaperLib.FuzzySet.LFuzzySet.point`: fuzzy point supported at `x` with membership grade `a`.
- `PaperLib.FuzzySet.LFuzzySet.charFun`: crisp characteristic $L$-fuzzy set of a subset.
- `PaperLib.FuzzySet.LFuzzySet.setProd`: convolution set product of $L$-fuzzy sets on `[Mul S]`.
- `PaperLib.FuzzySet.LFuzzySet.IsSubgroup`,
  `PaperLib.FuzzySet.LFuzzySet.IsSubgroup.weakCutSubgroup`: Rosenfeld–Liu $L$-subgroups and their
  crisp weak-cut subgroups.
- `PaperLib.FuzzySet.LFuzzySet.IsNormalSubgroup`: conjugation-invariant normal $L$-subgroups.

## Main results

- `PaperLib.FuzzySet.LFuzzySet.gc_map_comap`,
  `PaperLib.FuzzySet.LFuzzySet.le_iff_forall_weakCut_le_tip`: adjunction between Zadeh's
  pushforward `map` and pullback `comap`, and bounded weak-cut order characterization.
- `PaperLib.FuzzySet.LFuzzySet.setProd_assoc`,
  `PaperLib.FuzzySet.LFuzzySet.setProd_point_left`,
  `PaperLib.FuzzySet.LFuzzySet.setProd_point_right`,
  `PaperLib.FuzzySet.LFuzzySet.setProd_point_point`: semigroup associativity over completely
  distributive lattices and fuzzy-point translation formulas.
- `PaperLib.FuzzySet.LFuzzySet.isSubgroup_iff_weakCut`,
  `PaperLib.FuzzySet.LFuzzySet.IsSubgroup.map`,
  `PaperLib.FuzzySet.LFuzzySet.IsSubgroup.comap`,
  `PaperLib.FuzzySet.LFuzzySet.isSubgroup_sInf`,
  `PaperLib.FuzzySet.LFuzzySet.isSubgroup_charFun_iff`: level-cut characterization, homomorphic
  image and preimage invariance, intersection closure, and crisp subgroup indicator bridge.
- `PaperLib.FuzzySet.LFuzzySet.isNormalSubgroup_iff_conj_eq`,
  `PaperLib.FuzzySet.LFuzzySet.IsNormalSubgroup.weakCutSubgroup_normal`,
  `PaperLib.FuzzySet.LFuzzySet.isNormalSubgroup_iff_weakCut`,
  `PaperLib.FuzzySet.LFuzzySet.exists_isSubgroup_and_not_isNormalSubgroup_perm_fin_three`,
  `PaperLib.FuzzySet.LFuzzySet.exists_isNormalSubgroup_and_ne_perm_fin_three`: conjugation
  invariance, normal level-cut characterization, and non-abelian separation witnesses on
  `Equiv.Perm (Fin 3)` over `Bool`.

## References

- J. A. Goguen, *L-fuzzy sets*, Journal of Mathematical Analysis and Applications 18 (1967),
  145–174, doi:10.1016/0022-247x(67)90189-8.
- W.-J. Liu, *Fuzzy invariant subgroups and fuzzy ideals*, Fuzzy Sets and Systems 8 (1982),
  133–139, doi:10.1016/0165-0114(82)90003-3.
- N. Ajmal and K. V. Thomas, *The lattices of fuzzy subgroups and fuzzy normal subgroups*,
  Information Sciences 76 (1994), 1–11, doi:10.1016/0020-0255(94)90064-7.
- J. N. Mordeson and D. S. Malik, *Fuzzy Commutative Algebra* (1998), World Scientific, Singapore,
  doi:10.1142/3929, ISBN 981-02-3628-X.
- J. N. Mordeson, K. R. Bhutani, and A. Rosenfeld, *Fuzzy Group Theory* (2005), Studies in
  Fuzziness and Soft Computing 182, Springer-Verlag, Berlin, doi:10.1007/b12359,
  ISBN 978-3-540-25072-2.

## Tags

L-fuzzy set, completely distributive lattice, L-subgroup, normal L-subgroup, weak alpha-cut
-/

public section

namespace PaperLib.FuzzySet.LFuzzySet

open _root_.FuzzySet _root_.FuzzySet.LFuzzySet

/-! ### 1. Complete distributivity, pullback, extremal bounds, fuzzy points, and crisp sets -/

section SetCalculus

variable {L X Y Z : Type*}

/-- Pointwise completely distributive lattice structure on `LFuzzySet L X` when `L` is a completely
distributive lattice. -/
instance instCompletelyDistribLattice [CompletelyDistribLattice L] :
    CompletelyDistribLattice (LFuzzySet L X) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq f := LFuzzySet.ext <| funext fun x ↦ by
        simp only [LFuzzySet.iInf_apply, LFuzzySet.iSup_apply, iInf_iSup_eq] }

/-- Pullback (preimage) of an $L$-fuzzy set `ν : LFuzzySet L Y` along `f : X → Y`, defined
pointwise by `comap f ν x = ν (f x)`. -/
@[expose] def comap (f : X → Y) (ν : LFuzzySet L Y) : LFuzzySet L X := ⟨fun x ↦ ν (f x)⟩

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.comap`. -/
lemma comap_def (f : X → Y) (ν : LFuzzySet L Y) : comap f ν = ⟨fun x ↦ ν (f x)⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.comap`. -/
@[simp, grind =]
lemma comap_apply (f : X → Y) (ν : LFuzzySet L Y) (x : X) : comap f ν x = ν (f x) := rfl

/-- Identity law for `PaperLib.FuzzySet.LFuzzySet.comap`: pulling back along `id` leaves `ν`
unchanged. -/
@[simp, grind =]
theorem comap_id (ν : LFuzzySet L X) : comap id ν = ν := rfl

/-- Contravariant composition law for `PaperLib.FuzzySet.LFuzzySet.comap`:
`comap (g ∘ f) ν = comap f (comap g ν)`. -/
theorem comap_comp (f : X → Y) (g : Y → Z) (ν : LFuzzySet L Z) :
    comap (g ∘ f) ν = comap f (comap g ν) := rfl

/-- Over any type `L` with `≤`, weak $\alpha$-cuts commute with pullback via crisp preimage:
`(comap f ν).weakCut l = f ⁻¹' (ν.weakCut l)`. -/
@[simp, grind =]
theorem weakCut_comap [LE L] (f : X → Y) (ν : LFuzzySet L Y) (l : L) :
    (comap f ν).weakCut l = f ⁻¹' (ν.weakCut l) :=
  Set.ext fun x ↦ by simp only [mem_weakCut_iff, Set.mem_preimage, comap_apply]

/-- Over a complete lattice `L`, Zadeh's pushforward `map f` is left adjoint to pullback `comap f`:
`μ.map f ≤ ν ↔ μ ≤ comap f ν`. -/
theorem gc_map_comap [CompleteLattice L] (f : X → Y) :
    GaloisConnection (map (L := L) f) (comap f) := by
  intro μ ν
  simp only [le_iff, map_apply, comap_apply]
  refine ⟨fun h x ↦ ?_, fun h y ↦ sSup_le ?_⟩
  · have hmem : μ x ∈ μ '' (f ⁻¹' {f x}) := ⟨x, rfl, rfl⟩
    exact (le_sSup hmem).trans (h (f x))
  · rintro _ ⟨x, rfl, rfl⟩
    exact h x

/-- The upper bound (`tip`, or height) `⨆ x : X, μ x` of an $L$-fuzzy set `μ` over a complete
lattice `L`. -/
@[expose] def tip [CompleteLattice L] (μ : LFuzzySet L X) : L := ⨆ x : X, μ x

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.tip`. -/
lemma tip_def [CompleteLattice L] (μ : LFuzzySet L X) : tip μ = ⨆ x : X, μ x := rfl

/-- The lower bound (`tail`, or plinth) `⨅ x : X, μ x` of an $L$-fuzzy set `μ` over a complete
lattice `L`. -/
@[expose] def tail [CompleteLattice L] (μ : LFuzzySet L X) : L := ⨅ x : X, μ x

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.tail`. -/
lemma tail_def [CompleteLattice L] (μ : LFuzzySet L X) : tail μ = ⨅ x : X, μ x := rfl

/-- Every membership grade `μ x` is bounded above by `tip μ`. -/
theorem le_tip [CompleteLattice L] (μ : LFuzzySet L X) (x : X) : μ x ≤ tip μ :=
  le_iSup (fun x ↦ μ x) x

/-- Every membership grade `μ x` is bounded below by `tail μ`. -/
theorem tail_le [CompleteLattice L] (μ : LFuzzySet L X) (x : X) : tail μ ≤ μ x :=
  iInf_le (fun x ↦ μ x) x

/-- Universal property of `PaperLib.FuzzySet.LFuzzySet.tip`: `tip μ ≤ a` if and only if `μ x ≤ a`
for all `x`. -/
@[grind =]
lemma tip_le_iff [CompleteLattice L] {μ : LFuzzySet L X} {a : L} :
    tip μ ≤ a ↔ ∀ x : X, μ x ≤ a := iSup_le_iff

/-- Universal property of `PaperLib.FuzzySet.LFuzzySet.tail`: `a ≤ tail μ` if and only if
`a ≤ μ x` for all `x`. -/
@[grind =]
lemma le_tail_iff [CompleteLattice L] {a : L} {μ : LFuzzySet L X} :
    a ≤ tail μ ↔ ∀ x : X, a ≤ μ x := le_iInf_iff

/-- Monotonicity of `PaperLib.FuzzySet.LFuzzySet.tip` with respect to the pointwise order on
`LFuzzySet L X`. -/
@[gcongr]
theorem tip_mono [CompleteLattice L] {μ₁ μ₂ : LFuzzySet L X} (h : μ₁ ≤ μ₂) :
    tip μ₁ ≤ tip μ₂ := iSup_mono h

/-- Monotonicity of `PaperLib.FuzzySet.LFuzzySet.tail` with respect to the pointwise order on
`LFuzzySet L X`. -/
@[gcongr]
theorem tail_mono [CompleteLattice L] {μ₁ μ₂ : LFuzzySet L X} (h : μ₁ ≤ μ₂) :
    tail μ₁ ≤ tail μ₂ := iInf_mono h

/-- Over a nonempty universe `X`, `tail μ ≤ tip μ` for every $L$-fuzzy set `μ`. -/
theorem tail_le_tip [CompleteLattice L] [Nonempty X] (μ : LFuzzySet L X) : tail μ ≤ tip μ :=
  let ⟨x⟩ := ‹Nonempty X›
  (tail_le μ x).trans (le_tip μ x)

/-- Bounded weak-cut characterization of the pointwise order on `LFuzzySet L X`: `η ≤ ν` holds if
and only if `η.weakCut t ⊆ ν.weakCut t` for all thresholds `t ≤ tip η`. -/
theorem le_iff_forall_weakCut_le_tip [CompleteLattice L] {η ν : LFuzzySet L X} :
    η ≤ ν ↔ ∀ t ≤ tip η, η.weakCut t ⊆ ν.weakCut t :=
  ⟨fun h _ _ x hx ↦ (mem_weakCut_iff.mp hx).trans (h x),
    fun h x ↦ mem_weakCut_iff.mp (h (η x) (le_tip η x) (mem_weakCut_iff.mpr le_rfl))⟩

/-- The fuzzy point $x_a$ supported at `x : X` with membership grade `a : L`, defined as
`levelSet a {x}`. -/
@[expose] def point [CompleteLattice L] (a : L) (x : X) : LFuzzySet L X := levelSet a {x}

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.point`. -/
lemma point_def [CompleteLattice L] (a : L) (x : X) : point a x = levelSet a {x} := rfl

/-- Evaluating the fuzzy point `point a x` at its support `x` yields `a`. -/
@[simp, grind =]
lemma point_apply_self [CompleteLattice L] (a : L) (x : X) : point a x x = a := by
  rw [point_def, levelSet_apply_of_mem a (Set.mem_singleton x)]

/-- Evaluating `point a x` at any `y ≠ x` yields `⊥`. -/
lemma point_apply_of_ne [CompleteLattice L] (a : L) {x y : X} (h : y ≠ x) : point a x y = ⊥ := by
  rw [point_def, levelSet_apply_of_notMem a (by simpa only [Set.mem_singleton_iff] using h)]

/-- Explicit `ite` evaluation formula for `point a x` when `X` has decidable equality. -/
lemma point_apply_ite [CompleteLattice L] [DecidableEq X] (a : L) (x y : X) :
    point a x y = if y = x then a else ⊥ := by
  split_ifs with h
  · rw [h, point_apply_self]
  · exact point_apply_of_ne a h

/-- A fuzzy point of grade `⊥` is the bottom $L$-fuzzy set `⊥`. -/
@[simp, grind =]
lemma point_bot [CompleteLattice L] (x : X) : point (⊥ : L) x = ⊥ := by
  ext y; classical rw [point_apply_ite, bot_apply, ite_self]

/-- Monotonicity of `point a x` in the grade `a : L`. -/
lemma point_mono [CompleteLattice L] {a₁ a₂ : L} (ha : a₁ ≤ a₂) (x : X) :
    point a₁ x ≤ point a₂ x := by
  intro y; classical simp only [point_apply_ite]; split_ifs; exacts [ha, le_rfl]

/-- Universal property of fuzzy points: `point a x ≤ μ` if and only if `a ≤ μ x`. -/
@[grind =]
theorem point_le_iff [CompleteLattice L] {a : L} {x : X} {μ : LFuzzySet L X} :
    point a x ≤ μ ↔ a ≤ μ x := by
  refine ⟨fun h ↦ by simpa only [point_apply_self] using h x, fun h y ↦ ?_⟩
  classical
  rw [point_apply_ite]
  split_ifs with hy
  · exact hy ▸ h
  · exact bot_le

/-- Zadeh's pushforward maps fuzzy points to fuzzy points: `(point a x).map f = point a (f x)`. -/
theorem map_point [CompleteLattice L] (f : X → Y) (a : L) (x : X) :
    (point a x).map f = point a (f x) :=
  eq_of_forall_ge_iff fun ν ↦ by
    rw [(gc_map_comap f).le_iff_le, point_le_iff, comap_apply, point_le_iff]

/-- The characteristic $L$-fuzzy set `charFun s` of a crisp subset `s : Set X`, taking grade `⊤`
on `s` and `⊥` outside `s`. -/
@[expose] def charFun [CompleteLattice L] (s : Set X) : LFuzzySet L X := levelSet ⊤ s

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.charFun`. -/
lemma charFun_def [CompleteLattice L] (s : Set X) : charFun (L := L) s = levelSet ⊤ s := rfl

/-- On elements `x ∈ s`, `charFun s` evaluates to `⊤`. -/
lemma charFun_apply_of_mem [CompleteLattice L] {s : Set X} {x : X} (hx : x ∈ s) :
    charFun (L := L) s x = ⊤ := levelSet_apply_of_mem ⊤ hx

/-- On elements `x ∉ s`, `charFun s` evaluates to `⊥`. -/
lemma charFun_apply_of_notMem [CompleteLattice L] {s : Set X} {x : X} (hx : x ∉ s) :
    charFun (L := L) s x = ⊥ := levelSet_apply_of_notMem ⊤ hx

/-- Explicit `ite` evaluation formula for `charFun s` under decidable membership. -/
lemma charFun_apply_ite [CompleteLattice L] (s : Set X) [DecidablePred (· ∈ s)] (x : X) :
    charFun (L := L) s x = if x ∈ s then ⊤ else ⊥ := by
  split_ifs with hx
  · exact charFun_apply_of_mem hx
  · exact charFun_apply_of_notMem hx

/-- The characteristic $L$-fuzzy set of `Set.univ` is `⊤`. -/
@[simp, grind =]
theorem charFun_univ [CompleteLattice L] : charFun (L := L) (Set.univ : Set X) = ⊤ := by
  ext x; rw [charFun_apply_of_mem (Set.mem_univ x), top_apply]

/-- The characteristic $L$-fuzzy set of `∅` is `⊥`. -/
@[simp, grind =]
theorem charFun_empty [CompleteLattice L] : charFun (L := L) (∅ : Set X) = ⊥ := by
  ext x; rw [charFun_apply_of_notMem (Set.notMem_empty x), bot_apply]

/-- Monotonicity of `charFun` with respect to subset inclusion. -/
@[gcongr]
theorem charFun_mono [CompleteLattice L] {s t : Set X} (h : s ⊆ t) :
    charFun (L := L) s ≤ charFun t := by
  intro x; classical simp only [charFun_apply_ite]
  split_ifs with hxs hxt
  · exact le_rfl
  · exact absurd (h hxs) hxt
  · exact bot_le
  · exact le_rfl

/-- Over a nontrivial complete lattice `L`, `charFun s ≤ charFun t` if and only if `s ⊆ t`. -/
theorem charFun_le_charFun_iff [CompleteLattice L] [Nontrivial L] {s t : Set X} :
    charFun (L := L) s ≤ charFun t ↔ s ⊆ t := by
  refine ⟨fun h x hxs ↦ ?_, charFun_mono⟩
  by_contra hxt
  have htb : (⊤ : L) ≤ ⊥ := by
    simpa only [charFun_apply_of_mem hxs, charFun_apply_of_notMem hxt] using h x
  exact bot_ne_top (top_unique htb)

/-- Over a nontrivial complete lattice `L`, `charFun` embeds `Set X` injectively into
`LFuzzySet L X`. -/
theorem charFun_injective [CompleteLattice L] [Nontrivial L] :
    Function.Injective (charFun (L := L) (X := X)) :=
  fun _ _ h ↦ Set.Subset.antisymm (charFun_le_charFun_iff.mp h.le) (charFun_le_charFun_iff.mp h.ge)

/-- Over a nontrivial complete lattice `L`, `charFun s = charFun t` if and only if `s = t`. -/
@[simp, grind =]
theorem charFun_eq_iff [CompleteLattice L] [Nontrivial L] {s t : Set X} :
    charFun (L := L) s = charFun t ↔ s = t :=
  (charFun_injective (L := L) (X := X)).eq_iff

/-- Over a nontrivial complete lattice `L`, the weak `⊤`-cut of `charFun s` recovers `s`. -/
@[simp, grind =]
lemma weakCut_charFun_top [CompleteLattice L] [Nontrivial L] (s : Set X) :
    (charFun (L := L) s).weakCut ⊤ = s := by
  ext x
  rw [mem_weakCut_iff]
  by_cases hx : x ∈ s
  · simp [charFun_apply_of_mem hx, hx]
  · simp [charFun_apply_of_notMem hx, hx, top_ne_bot]

end SetCalculus

/-! ### 2. Set product of $L$-fuzzy sets on magmas, semigroups, and groups -/

section SetProd

variable {L S G : Type*}

/-- Convolution set product `setProd μ η` of two $L$-fuzzy sets on a multiplicative type `S`,
defined by `(setProd μ η) x = ⨆ (y : S) (z : S) (_ : y * z = x), μ y ⊓ η z`. -/
@[expose] def setProd [CompleteLattice L] [Mul S] (μ η : LFuzzySet L S) : LFuzzySet L S where
  memGrade x := ⨆ (y : S) (z : S) (_ : y * z = x), μ y ⊓ η z

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.setProd`. -/
lemma setProd_def [CompleteLattice L] [Mul S] (μ η : LFuzzySet L S) :
    setProd μ η = ⟨fun x ↦ ⨆ (y : S) (z : S) (_ : y * z = x), μ y ⊓ η z⟩ := rfl

/-- Pointwise evaluation of `PaperLib.FuzzySet.LFuzzySet.setProd`. -/
@[grind =]
lemma setProd_apply [CompleteLattice L] [Mul S] (μ η : LFuzzySet L S) (x : S) :
    setProd μ η x = ⨆ (y : S) (z : S) (_ : y * z = x), μ y ⊓ η z := rfl

/-- Whenever `y * z = x`, the meet `μ y ⊓ η z` is bounded above by `setProd μ η x`. -/
theorem le_setProd_apply [CompleteLattice L] [Mul S] {μ η : LFuzzySet L S} {y z x : S}
    (h : y * z = x) : μ y ⊓ η z ≤ setProd μ η x :=
  le_iSup₂_of_le y z (le_iSup_of_le h le_rfl)

/-- Monotonicity of `PaperLib.FuzzySet.LFuzzySet.setProd` in both arguments. -/
@[gcongr]
theorem setProd_mono [CompleteLattice L] [Mul S] {μ₁ μ₂ η₁ η₂ : LFuzzySet L S}
    (hμ : μ₁ ≤ μ₂) (hη : η₁ ≤ η₂) : setProd μ₁ η₁ ≤ setProd μ₂ η₂ :=
  fun _ ↦ iSup₂_le fun y z ↦ iSup_le fun h ↦ (inf_le_inf (hμ y) (hη z)).trans (le_setProd_apply h)

/-- Associativity of `PaperLib.FuzzySet.LFuzzySet.setProd` on a semigroup `S` when `L` is a
completely distributive lattice. -/
theorem setProd_assoc [CompletelyDistribLattice L] [Semigroup S] (μ η ν : LFuzzySet L S) :
    setProd (setProd μ η) ν = setProd μ (setProd η ν) := by
  ext x
  refine le_antisymm ?_ ?_
  · rw [setProd_apply]
    refine iSup₂_le fun u c ↦ iSup_le fun huc ↦ ?_
    rw [setProd_apply]
    simp only [iSup_inf_eq]
    refine iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_
    rw [inf_assoc]
    exact (inf_le_inf_left (μ a) (le_setProd_apply rfl)).trans
      (le_setProd_apply (by rw [← mul_assoc, hab, huc]))
  · rw [setProd_apply]
    refine iSup₂_le fun a v ↦ iSup_le fun hav ↦ ?_
    rw [setProd_apply]
    simp only [inf_iSup_eq]
    refine iSup₂_le fun b c ↦ iSup_le fun hbc ↦ ?_
    rw [← inf_assoc]
    exact (inf_le_inf_right (ν c) (le_setProd_apply rfl)).trans
      (le_setProd_apply (by rw [mul_assoc, hbc, hav]))

/-- Left multiplication by a fuzzy point `point a x` in a group `G`:
`setProd (point a x) η z = a ⊓ η (x⁻¹ * z)`. -/
@[simp, grind =]
theorem setProd_point_left [CompleteLattice L] [Group G] (a : L) (x : G) (η : LFuzzySet L G)
    (z : G) : setProd (point a x) η z = a ⊓ η (x⁻¹ * z) := by
  refine le_antisymm ?_ ?_
  · rw [setProd_apply]
    refine iSup₂_le fun y w ↦ iSup_le fun hyw ↦ ?_
    by_cases hy : y = x
    · have hw : w = x⁻¹ * z := eq_inv_mul_of_mul_eq (hy ▸ hyw)
      rw [hy, hw, point_apply_self]
    · rw [point_apply_of_ne a hy, bot_inf_eq]
      exact bot_le
  · simpa only [point_apply_self] using
      (le_setProd_apply (μ := point a x) (η := η) (mul_inv_cancel_left x z))

/-- Right multiplication by a fuzzy point `point a x` in a group `G`:
`setProd η (point a x) z = a ⊓ η (z * x⁻¹)`. -/
@[simp, grind =]
theorem setProd_point_right [CompleteLattice L] [Group G] (η : LFuzzySet L G) (a : L) (x : G)
    (z : G) : setProd η (point a x) z = a ⊓ η (z * x⁻¹) := by
  refine le_antisymm ?_ ?_
  · rw [setProd_apply]
    refine iSup₂_le fun y w ↦ iSup_le fun hyw ↦ ?_
    by_cases hw : w = x
    · have hy : y = z * x⁻¹ := eq_mul_inv_of_mul_eq (hw ▸ hyw)
      rw [hw, hy, point_apply_self, inf_comm]
    · rw [point_apply_of_ne a hw, inf_bot_eq]
      exact bot_le
  · rw [inf_comm]
    simpa only [point_apply_self] using
      (le_setProd_apply (μ := η) (η := point a x) (inv_mul_cancel_right z x))

/-- The set product of two fuzzy points `point a x` and `point b y` in a group `G` is the fuzzy
point `point (a ⊓ b) (x * y)`. -/
@[simp, grind =]
theorem setProd_point_point [CompleteLattice L] [Group G] (a b : L) (x y : G) :
    setProd (point a x) (point b y) = point (a ⊓ b) (x * y) := by
  ext z
  classical
  rw [setProd_point_left]
  by_cases h : x⁻¹ * z = y
  · have hz : z = x * y := eq_mul_of_inv_mul_eq h
    rw [h, point_apply_self, hz, point_apply_self]
  · have hz : z ≠ x * y := fun h' ↦ h (by rw [h', inv_mul_cancel_left])
    rw [point_apply_of_ne b h, point_apply_of_ne (a ⊓ b) hz, inf_bot_eq]

end SetProd

/-! ### 3. Rosenfeld–Liu $L$-subgroups of a group -/

section IsSubgroup

variable {L G H : Type*}

/-- A Rosenfeld–Liu $L$-subgroup of a group `G` over a meet-semilattice `L`: an $L$-fuzzy set
`μ : LFuzzySet L G` closed under multiplication (`μ x ⊓ μ y ≤ μ (x * y)`) and invariant under
inversion (`μ x⁻¹ = μ x`). -/
structure IsSubgroup [SemilatticeInf L] [Group G] (μ : LFuzzySet L G) : Prop where
  /-- Supermultiplicativity of membership grades: `μ x ⊓ μ y ≤ μ (x * y)`. -/
  inf_le_mul : ∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)
  /-- Inversion invariance of membership grades: `μ x⁻¹ = μ x`. -/
  inv_eq : ∀ x : G, μ x⁻¹ = μ x

/-- Explicit conjunction unfolding of `PaperLib.FuzzySet.LFuzzySet.IsSubgroup`. -/
lemma isSubgroup_def [SemilatticeInf L] [Group G] (μ : LFuzzySet L G) :
    IsSubgroup μ ↔ (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x⁻¹ = μ x :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Implicit-argument characterization of `PaperLib.FuzzySet.LFuzzySet.IsSubgroup` (kept untagged
so `simp` preserves `IsSubgroup μ`). -/
lemma isSubgroup_iff [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} :
    IsSubgroup μ ↔ (∀ x y : G, μ x ⊓ μ y ≤ μ (x * y)) ∧ ∀ x : G, μ x⁻¹ = μ x :=
  isSubgroup_def μ

namespace IsSubgroup

/-- For any $L$-subgroup `μ`, `μ x ≤ μ x⁻¹`. -/
theorem inv_le [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ) (x : G) :
    μ x ≤ μ x⁻¹ := (hμ.inv_eq x).ge

/-- Every $L$-subgroup attains its maximum membership grade at the group identity `1`:
`μ x ≤ μ 1` for all `x : G`. -/
theorem le_one [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ) (x : G) :
    μ x ≤ μ 1 :=
  calc
    μ x = μ x ⊓ μ x⁻¹ := by rw [hμ.inv_eq, inf_idem]
    _ ≤ μ (x * x⁻¹) := hμ.inf_le_mul x x⁻¹
    _ = μ 1 := by rw [mul_inv_cancel]

/-- Over a complete lattice `L`, the `tip` of an $L$-subgroup `μ` equals `μ 1`. -/
theorem tip_eq_one [CompleteLattice L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ) :
    tip μ = μ 1 :=
  le_antisymm (tip_le_iff.mpr hμ.le_one) (le_tip μ 1)

/-- Combined division inequality for an $L$-subgroup: `μ x ⊓ μ y ≤ μ (x * y⁻¹)`. -/
theorem mul_inv_le [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ)
    (x y : G) : μ x ⊓ μ y ≤ μ (x * y⁻¹) := by
  simpa only [hμ.inv_eq y] using hμ.inf_le_mul x y⁻¹

/-- Conjugation lower bound for an $L$-subgroup: `μ z ⊓ μ x ≤ μ (z * x * z⁻¹)`. -/
theorem conj_ge [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ)
    (z x : G) : μ z ⊓ μ x ≤ μ (z * x * z⁻¹) :=
  calc
    μ z ⊓ μ x = (μ z ⊓ μ x) ⊓ μ z := by rw [inf_right_comm, inf_idem]
    _ ≤ μ (z * x) ⊓ μ z := inf_le_inf_right (μ z) (hμ.inf_le_mul z x)
    _ ≤ μ (z * x * z⁻¹) := hμ.mul_inv_le (z * x) z

/-- Every nonempty weak $\alpha$-cut `μ.weakCut a` of an $L$-subgroup `μ` forms a crisp subgroup of
`G`. -/
@[expose] def weakCutSubgroup [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ)
    (a : L) (hne : (μ.weakCut a).Nonempty) : Subgroup G where
  carrier := μ.weakCut a
  mul_mem' hx hy := mem_weakCut_iff.mpr <|
    (le_inf (mem_weakCut_iff.mp hx) (mem_weakCut_iff.mp hy)).trans (hμ.inf_le_mul _ _)
  one_mem' :=
    let ⟨x₀, hx₀⟩ := hne
    mem_weakCut_iff.mpr ((mem_weakCut_iff.mp hx₀).trans (hμ.le_one x₀))
  inv_mem' {x} hx := mem_weakCut_iff.mpr ((hμ.inv_eq x).symm ▸ mem_weakCut_iff.mp hx)

/-- The underlying set of `hμ.weakCutSubgroup a hne` is `μ.weakCut a`. -/
@[simp, norm_cast]
lemma coe_weakCutSubgroup [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsSubgroup μ)
    (a : L) (hne : (μ.weakCut a).Nonempty) :
    ((hμ.weakCutSubgroup a hne : Subgroup G) : Set G) = μ.weakCut a := rfl

/-- Membership in `hμ.weakCutSubgroup a hne` is equivalent to `a ≤ μ x`. -/
@[simp, grind =]
lemma mem_weakCutSubgroup_iff [SemilatticeInf L] [Group G] {μ : LFuzzySet L G}
    (hμ : IsSubgroup μ) (a : L) (hne : (μ.weakCut a).Nonempty) {x : G} :
    x ∈ hμ.weakCutSubgroup a hne ↔ a ≤ μ x := Iff.rfl

/-- Homomorphic image of an $L$-subgroup: over a completely distributive lattice `L`, pushing an
$L$-subgroup `μ` forward along a group homomorphism `f : G →* H` yields an $L$-subgroup of `H`. -/
theorem map [CompletelyDistribLattice L] [Group G] [Group H] {μ : LFuzzySet L G}
    (hμ : IsSubgroup μ) (f : G →* H) : IsSubgroup (μ.map f) where
  inf_le_mul y₁ y₂ := by
    rw [map_apply, map_apply, map_apply, sSup_inf_sSup]
    refine iSup₂_le ?_
    rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    have hfx : f (x₁ * x₂) = y₁ * y₂ := by rw [map_mul, hx₁, hx₂]
    exact (hμ.inf_le_mul x₁ x₂).trans (le_sSup ⟨x₁ * x₂, hfx, rfl⟩)
  inv_eq y := by
    have hle : ∀ z : H, (μ.map f) z ≤ (μ.map f) z⁻¹ := fun z ↦ by
      rw [map_apply, map_apply]
      refine sSup_le ?_
      rintro _ ⟨x, rfl, rfl⟩
      rw [← hμ.inv_eq x]
      exact le_sSup ⟨x⁻¹, map_inv f x, rfl⟩
    have hle' := hle y⁻¹
    rw [inv_inv] at hle'
    exact le_antisymm hle' (hle y)

/-- Homomorphic preimage of an $L$-subgroup: pulling an $L$-subgroup `ν` of `H` back along a group
homomorphism `f : G →* H` yields an $L$-subgroup of `G`. -/
theorem comap [SemilatticeInf L] [Group G] [Group H] {ν : LFuzzySet L H}
    (hν : IsSubgroup ν) (f : G →* H) : IsSubgroup (comap f ν) where
  inf_le_mul x y := by simpa only [comap_apply, map_mul] using hν.inf_le_mul (f x) (f y)
  inv_eq x := by simpa only [comap_apply, map_inv] using hν.inv_eq (f x)

end IsSubgroup

/-- Level-subgroup characterization of Rosenfeld–Liu $L$-subgroups: `μ` is an $L$-subgroup of `G`
if and only if every nonempty weak $\alpha$-cut `μ.weakCut a` is the carrier of a subgroup of
`G`. -/
theorem isSubgroup_iff_weakCut [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} :
    IsSubgroup μ ↔
      ∀ a : L, (μ.weakCut a).Nonempty → ∃ H : Subgroup G, (H : Set G) = μ.weakCut a := by
  refine ⟨fun hμ a hne ↦ ⟨hμ.weakCutSubgroup a hne, hμ.coe_weakCutSubgroup a hne⟩, fun h ↦ ?_⟩
  have hinv_le : ∀ x : G, μ x ≤ μ x⁻¹ := fun x ↦ by
    obtain ⟨K, hK⟩ := h (μ x) ⟨x, mem_weakCut_iff.mpr le_rfl⟩
    have hxK : x ∈ K := SetLike.mem_coe.mp (hK.symm ▸ mem_weakCut_iff.mpr le_rfl)
    exact mem_weakCut_iff.mp (hK ▸ SetLike.mem_coe.mpr (K.inv_mem hxK))
  refine ⟨fun x y ↦ ?_, fun x ↦ le_antisymm (by simpa only [inv_inv] using hinv_le x⁻¹) (hinv_le x)⟩
  obtain ⟨K, hK⟩ := h (μ x ⊓ μ y) ⟨x, mem_weakCut_iff.mpr inf_le_left⟩
  have hxK : x ∈ K := SetLike.mem_coe.mp (hK.symm ▸ mem_weakCut_iff.mpr inf_le_left)
  have hyK : y ∈ K := SetLike.mem_coe.mp (hK.symm ▸ mem_weakCut_iff.mpr inf_le_right)
  exact mem_weakCut_iff.mp (hK ▸ SetLike.mem_coe.mpr (K.mul_mem hxK hyK))

/-- Every constant $L$-fuzzy set on `G` is an $L$-subgroup. -/
theorem isSubgroup_const [SemilatticeInf L] [Group G] (a : L) :
    IsSubgroup (⟨fun _ ↦ a⟩ : LFuzzySet L G) :=
  ⟨fun _ _ ↦ le_of_eq (inf_idem a), fun _ ↦ rfl⟩

/-- The top $L$-fuzzy set `⊤` on `G` is an $L$-subgroup. -/
@[simp]
theorem isSubgroup_top [CompleteLattice L] [Group G] : IsSubgroup (⊤ : LFuzzySet L G) :=
  isSubgroup_const ⊤

/-- The bottom $L$-fuzzy set `⊥` on `G` is an $L$-subgroup. -/
@[simp]
theorem isSubgroup_bot [CompleteLattice L] [Group G] : IsSubgroup (⊥ : LFuzzySet L G) :=
  isSubgroup_const ⊥

/-- Arbitrary `sInf` intersection of $L$-subgroups of `G` is an $L$-subgroup of `G`. -/
theorem isSubgroup_sInf [CompleteLattice L] [Group G] {S : Set (LFuzzySet L G)}
    (hS : ∀ μ ∈ S, IsSubgroup μ) : IsSubgroup (sInf S) where
  inf_le_mul x y := by
    rw [LFuzzySet.sInf_apply, LFuzzySet.sInf_apply, LFuzzySet.sInf_apply]
    refine le_sInf ?_
    rintro _ ⟨μ, hμS, rfl⟩
    have hmem : ∀ z : G, μ z ∈ (fun ν : LFuzzySet L G ↦ ν z) '' S := fun z ↦ ⟨μ, hμS, rfl⟩
    exact (inf_le_inf (sInf_le (hmem x)) (sInf_le (hmem y))).trans ((hS μ hμS).inf_le_mul x y)
  inv_eq x := by
    rw [LFuzzySet.sInf_apply, LFuzzySet.sInf_apply]
    congr 1; ext a; simp only [Set.mem_image]
    exact exists_congr fun μ ↦ and_congr_right fun hμS ↦ by rw [(hS μ hμS).inv_eq x]

/-- Arbitrary indexed infimum `⨅ i, μ i` of $L$-subgroups of `G` is an $L$-subgroup of `G`. -/
theorem isSubgroup_iInf {ι : Sort*} [CompleteLattice L] [Group G] {μ : ι → LFuzzySet L G}
    (hμ : ∀ i, IsSubgroup (μ i)) : IsSubgroup (⨅ i, μ i) :=
  isSubgroup_sInf <| by rintro _ ⟨i, rfl⟩; exact hμ i

/-- The characteristic $L$-fuzzy set `charFun (H : Set G)` of any subgroup `H : Subgroup G` is an
$L$-subgroup of `G`. -/
theorem isSubgroup_charFun [CompleteLattice L] [Group G] (H : Subgroup G) :
    IsSubgroup (charFun (L := L) (H : Set G)) where
  inf_le_mul x y := by
    by_cases hx : x ∈ H
    · by_cases hy : y ∈ H
      · rw [charFun_apply_of_mem hx, charFun_apply_of_mem hy,
          charFun_apply_of_mem (H.mul_mem hx hy), top_inf_eq]
      · rw [charFun_apply_of_notMem hy, inf_bot_eq]; exact bot_le
    · rw [charFun_apply_of_notMem hx, bot_inf_eq]; exact bot_le
  inv_eq x := by
    by_cases hx : x ∈ H
    · rw [charFun_apply_of_mem (H.inv_mem hx), charFun_apply_of_mem hx]
    · have hx' : x⁻¹ ∉ H := fun h ↦ hx (inv_inv x ▸ H.inv_mem h)
      rw [charFun_apply_of_notMem hx', charFun_apply_of_notMem hx]

/-- Over a nontrivial complete lattice `L`, the characteristic $L$-fuzzy set of a nonempty subset
`s : Set G` is an $L$-subgroup if and only if `s` is the carrier of a subgroup of `G`. -/
theorem isSubgroup_charFun_iff [CompleteLattice L] [Nontrivial L] [Group G] {s : Set G}
    (hs : s.Nonempty) :
    IsSubgroup (charFun (L := L) s) ↔ ∃ H : Subgroup G, (H : Set G) = s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : ((charFun (L := L) s).weakCut ⊤).Nonempty := by rwa [weakCut_charFun_top]
    exact ⟨h.weakCutSubgroup ⊤ hne, by rw [h.coe_weakCutSubgroup, weakCut_charFun_top]⟩
  · rintro ⟨H, rfl⟩
    exact isSubgroup_charFun H

end IsSubgroup

/-! ### 4. Normal $L$-subgroups and non-abelian witnesses on `Equiv.Perm (Fin 3)` -/

section IsNormalSubgroup

variable {L G H : Type*}

/-- A normal $L$-subgroup of a group `G` over a meet-semilattice `L`: a Rosenfeld–Liu $L$-subgroup
`μ : LFuzzySet L G` satisfying commutation invariance `μ (x * y) = μ (y * x)` for all `x, y : G`. -/
structure IsNormalSubgroup [SemilatticeInf L] [Group G] (μ : LFuzzySet L G) : Prop
    extends IsSubgroup μ where
  /-- Commutation invariance of membership grades: `μ (x * y) = μ (y * x)`. -/
  mul_comm_eq : ∀ x y : G, μ (x * y) = μ (y * x)

/-- Explicit unfolding of `PaperLib.FuzzySet.LFuzzySet.IsNormalSubgroup`. -/
lemma isNormalSubgroup_def [SemilatticeInf L] [Group G] (μ : LFuzzySet L G) :
    IsNormalSubgroup μ ↔ IsSubgroup μ ∧ ∀ x y : G, μ (x * y) = μ (y * x) :=
  ⟨fun h ↦ ⟨h.toIsSubgroup, h.mul_comm_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Implicit-argument characterization of `PaperLib.FuzzySet.LFuzzySet.IsNormalSubgroup` (kept
untagged so `simp` preserves `IsNormalSubgroup μ`). -/
lemma isNormalSubgroup_iff [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} :
    IsNormalSubgroup μ ↔ IsSubgroup μ ∧ ∀ x y : G, μ (x * y) = μ (y * x) :=
  isNormalSubgroup_def μ

namespace IsNormalSubgroup

/-- Conjugation invariance of a normal $L$-subgroup: `μ (y * x * y⁻¹) = μ x` for all `y, x : G`. -/
theorem conj_eq [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} (hμ : IsNormalSubgroup μ)
    (y x : G) : μ (y * x * y⁻¹) = μ x :=
  calc
    μ (y * x * y⁻¹) = μ (y⁻¹ * (y * x)) := hμ.mul_comm_eq (y * x) y⁻¹
    _ = μ x := by rw [inv_mul_cancel_left]

/-- Every nonempty weak $\alpha$-cut subgroup `hμ.toIsSubgroup.weakCutSubgroup a hne` of a normal
$L$-subgroup `μ` is a normal subgroup of `G`. -/
theorem weakCutSubgroup_normal [SemilatticeInf L] [Group G] {μ : LFuzzySet L G}
    (hμ : IsNormalSubgroup μ) (a : L) (hne : (μ.weakCut a).Nonempty) :
    (hμ.toIsSubgroup.weakCutSubgroup a hne).Normal :=
  ⟨fun n hn g ↦ by rw [IsSubgroup.mem_weakCutSubgroup_iff, hμ.conj_eq g n]; exact hn⟩

/-- Pulling a normal $L$-subgroup `ν` of `H` back along a group homomorphism `f : G →* H` yields a
normal $L$-subgroup of `G`. -/
theorem comap [SemilatticeInf L] [Group G] [Group H] {ν : LFuzzySet L H}
    (hν : IsNormalSubgroup ν) (f : G →* H) : IsNormalSubgroup (comap f ν) where
  toIsSubgroup := hν.toIsSubgroup.comap f
  mul_comm_eq x y := by simpa only [comap_apply, map_mul] using hν.mul_comm_eq (f x) (f y)

end IsNormalSubgroup

/-- Characterization of normal $L$-subgroups by conjugation invariance: `μ` is a normal
$L$-subgroup of `G` if and only if `μ` is an $L$-subgroup and `μ (y * x * y⁻¹) = μ x` for all
`y, x : G`. -/
theorem isNormalSubgroup_iff_conj_eq [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} :
    IsNormalSubgroup μ ↔ IsSubgroup μ ∧ ∀ y x : G, μ (y * x * y⁻¹) = μ x := by
  refine ⟨fun h ↦ ⟨h.toIsSubgroup, h.conj_eq⟩, fun ⟨hμ, hconj⟩ ↦ ⟨hμ, fun x y ↦ ?_⟩⟩
  calc
    μ (x * y) = μ (y * (x * y) * y⁻¹) := (hconj y (x * y)).symm
    _ = μ (y * x * y * y⁻¹) := by rw [← mul_assoc y x y]
    _ = μ (y * x) := by rw [mul_inv_cancel_right]

/-- Level-subgroup characterization of normal $L$-subgroups: `μ` is a normal $L$-subgroup of `G` if
and only if `μ` is an $L$-subgroup and every nonempty weak $\alpha$-cut `μ.weakCut a` is the
carrier of a normal subgroup of `G`. -/
theorem isNormalSubgroup_iff_weakCut [SemilatticeInf L] [Group G] {μ : LFuzzySet L G} :
    IsNormalSubgroup μ ↔
      IsSubgroup μ ∧
        ∀ a : L, (μ.weakCut a).Nonempty →
          ∃ H : Subgroup G, H.Normal ∧ (H : Set G) = μ.weakCut a := by
  refine ⟨fun hμ ↦ ⟨hμ.toIsSubgroup, fun a hne ↦
    ⟨hμ.toIsSubgroup.weakCutSubgroup a hne, hμ.weakCutSubgroup_normal a hne,
      hμ.toIsSubgroup.coe_weakCutSubgroup a hne⟩⟩, fun ⟨hμ, hcut⟩ ↦ ?_⟩
  have hconj_le : ∀ g z : G, μ z ≤ μ (g * z * g⁻¹) := fun g z ↦ by
    obtain ⟨K, hKN, hK⟩ := hcut (μ z) ⟨z, mem_weakCut_iff.mpr le_rfl⟩
    have hzK : z ∈ K := SetLike.mem_coe.mp (hK.symm ▸ mem_weakCut_iff.mpr le_rfl)
    exact mem_weakCut_iff.mp (hK ▸ SetLike.mem_coe.mpr (hKN.conj_mem z hzK g))
  refine isNormalSubgroup_iff_conj_eq.mpr ⟨hμ, fun y x ↦ le_antisymm ?_ (hconj_le y x)⟩
  have hle := hconj_le y⁻¹ (y * x * y⁻¹)
  have hrhs : y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹ = x := by
    rw [inv_inv, mul_assoc y x y⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  rwa [hrhs] at hle

/-- Every constant $L$-fuzzy set on `G` is a normal $L$-subgroup. -/
theorem isNormalSubgroup_const [SemilatticeInf L] [Group G] (a : L) :
    IsNormalSubgroup (⟨fun _ ↦ a⟩ : LFuzzySet L G) :=
  ⟨isSubgroup_const a, fun _ _ ↦ rfl⟩

/-- The top $L$-fuzzy set `⊤` on `G` is a normal $L$-subgroup. -/
@[simp]
theorem isNormalSubgroup_top [CompleteLattice L] [Group G] :
    IsNormalSubgroup (⊤ : LFuzzySet L G) :=
  isNormalSubgroup_const ⊤

/-- The bottom $L$-fuzzy set `⊥` on `G` is a normal $L$-subgroup. -/
@[simp]
theorem isNormalSubgroup_bot [CompleteLattice L] [Group G] :
    IsNormalSubgroup (⊥ : LFuzzySet L G) :=
  isNormalSubgroup_const ⊥

/-- Arbitrary `sInf` intersection of normal $L$-subgroups of `G` is a normal $L$-subgroup of `G`. -/
theorem isNormalSubgroup_sInf [CompleteLattice L] [Group G] {S : Set (LFuzzySet L G)}
    (hS : ∀ μ ∈ S, IsNormalSubgroup μ) : IsNormalSubgroup (sInf S) where
  toIsSubgroup := isSubgroup_sInf fun μ hμ ↦ (hS μ hμ).toIsSubgroup
  mul_comm_eq x y := by
    rw [LFuzzySet.sInf_apply, LFuzzySet.sInf_apply]
    congr 1; ext a; simp only [Set.mem_image]
    exact exists_congr fun μ ↦ and_congr_right fun hμS ↦ by rw [(hS μ hμS).mul_comm_eq x y]

/-- Arbitrary indexed infimum `⨅ i, μ i` of normal $L$-subgroups of `G` is a normal $L$-subgroup of
`G`. -/
theorem isNormalSubgroup_iInf {ι : Sort*} [CompleteLattice L] [Group G] {μ : ι → LFuzzySet L G}
    (hμ : ∀ i, IsNormalSubgroup (μ i)) : IsNormalSubgroup (⨅ i, μ i) :=
  isNormalSubgroup_sInf <| by rintro _ ⟨i, rfl⟩; exact hμ i

/-- The characteristic $L$-fuzzy set `charFun (H : Set G)` of any normal subgroup `H : Subgroup G`
is a normal $L$-subgroup of `G`. -/
theorem isNormalSubgroup_charFun [CompleteLattice L] [Group G] (H : Subgroup G) [hN : H.Normal] :
    IsNormalSubgroup (charFun (L := L) (H : Set G)) := by
  refine isNormalSubgroup_iff_conj_eq.mpr ⟨isSubgroup_charFun H, fun y x ↦ ?_⟩
  by_cases hx : x ∈ H
  · rw [charFun_apply_of_mem (hN.conj_mem x hx y), charFun_apply_of_mem hx]
  · have hyx : y * x * y⁻¹ ∉ H := fun h ↦ hx <| by
      have h' := hN.conj_mem (y * x * y⁻¹) h y⁻¹
      rwa [inv_inv, mul_assoc y x y⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at h'
    rw [charFun_apply_of_notMem hyx, charFun_apply_of_notMem hx]

private lemma isSubgroup_decideMem [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)] :
    IsSubgroup (⟨fun g ↦ decide (g ∈ H)⟩ : LFuzzySet Bool G) where
  inf_le_mul x y := by
    change (decide (x ∈ H) ⊓ decide (y ∈ H)) ≤ decide (x * y ∈ H)
    by_cases hx : x ∈ H
    · by_cases hy : y ∈ H
      · simp [hx, hy, H.mul_mem hx hy]
      · simp [hy]
    · simp [hx]
  inv_eq x := by simp [inv_mem_iff]

/-- Non-abelian separation witness on `Equiv.Perm (Fin 3)` over `Bool`: the `Bool`-valued
indicator of the cyclic subgroup generated by `Equiv.swap 0 1` is a `Bool`-subgroup that is not a
normal `Bool`-subgroup. -/
theorem exists_isSubgroup_and_not_isNormalSubgroup_perm_fin_three :
    ∃ μ : LFuzzySet Bool (Equiv.Perm (Fin 3)), IsSubgroup μ ∧ ¬ IsNormalSubgroup μ := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let K : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {g | g 2 = 2}
      mul_mem' {g₁ g₂} hg₁ hg₂ := by
        change (g₁ * g₂) 2 = 2
        rw [Equiv.Perm.mul_apply, hg₂, hg₁]
      one_mem' := rfl
      inv_mem' {g} hg := g.injective <| by
        have h1 : (g * g⁻¹) 2 = 2 := by rw [mul_inv_cancel]; rfl
        rw [Equiv.Perm.mul_apply] at h1
        exact h1.trans hg.symm }
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers σ
  refine ⟨⟨fun g ↦ decide (g ∈ H)⟩, isSubgroup_decideMem H, fun hN ↦ ?_⟩
  have hσK : σ ∈ K := by change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
  have hHK : H ≤ K := Subgroup.zpowers_le.mpr hσK
  have hconj_not_K : τ * σ * τ⁻¹ ∉ K := by
    change ((τ * σ * τ⁻¹ : Equiv.Perm (Fin 3)) 2) ≠ 2
    decide
  have hconj_not_H : τ * σ * τ⁻¹ ∉ H := fun h ↦ hconj_not_K (hHK h)
  have hσH : σ ∈ H := Subgroup.mem_zpowers σ
  have heq : decide (τ * σ * τ⁻¹ ∈ H) = decide (σ ∈ H) := hN.conj_eq τ σ
  simp [hconj_not_H, hσH] at heq

/-- Non-abelian non-constant normal witness on `Equiv.Perm (Fin 3)` over `Bool`: the `Bool`-valued
indicator of `alternatingGroup (Fin 3)` is a normal `Bool`-subgroup taking distinct truth values. -/
theorem exists_isNormalSubgroup_and_ne_perm_fin_three :
    ∃ μ : LFuzzySet Bool (Equiv.Perm (Fin 3)), IsNormalSubgroup μ ∧ ∃ x y, μ x ≠ μ y := by
  classical
  let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  let μ : LFuzzySet Bool (Equiv.Perm (Fin 3)) := ⟨fun g ↦ decide (g ∈ A)⟩
  have hAN : A.Normal := inferInstance
  have hμN : IsNormalSubgroup μ := by
    refine isNormalSubgroup_iff_conj_eq.mpr ⟨isSubgroup_decideMem A, fun y x ↦ ?_⟩
    change decide (y * x * y⁻¹ ∈ A) = decide (x ∈ A)
    congr 1
    exact propext ⟨fun h ↦ by
      have h' := hAN.conj_mem (y * x * y⁻¹) h y⁻¹
      rwa [inv_inv, mul_assoc y x y⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at h',
      fun h ↦ hAN.conj_mem x h y⟩
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ A := A.one_mem
  have hswap : Equiv.swap (0 : Fin 3) 1 ∉ A := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
    decide
  exact ⟨μ, hμN, 1, Equiv.swap 0 1, by simp [μ, h1, hswap]⟩

end IsNormalSubgroup

end PaperLib.FuzzySet.LFuzzySet
