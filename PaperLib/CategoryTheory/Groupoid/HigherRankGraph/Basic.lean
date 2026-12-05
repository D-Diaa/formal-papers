module

public import PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Ideal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Degree Functors, Size Functors, and Kumjian–Pask Higher-Rank Graphs

This module develops the grading and unique-factorization theory of higher-rank graphs
($k$-graphs) in the sense of Kumjian and Pask (2000), building on the categorical cancellation,
atom, and equidivisibility foundations in
`PaperLib.CategoryTheory.Groupoid.HigherRankGraph.Ideal`:

1. **Degree functors, size functors, and $\mathbb{N}^k$ grading**: extracting and constructing
   additive degree maps `Functor.degree` and `Functor.ofDegree` for functors
   `F : C ⥤ SingleObj (Multiplicative M)` into the single-object category of an additive monoid,
   their bundled equivalence `Functor.degreeEquiv`, rank-$1$ identification
   `Functor.finOneDegreeEquivNat`, isomorphism-detecting size functors (`IsSizeFunctor`), and
   coordinate order, $\ell^1$-length (`l1Norm`), and standard basis decompositions on `Fin k → ℕ`.
2. **Degree-`(m, n)` factorizations and Kumjian–Pask higher-rank `k`-graphs**: bundled
   composable factorizations `DegreeFactorization F a m n`, the higher-rank $k$-graph typeclass
   `IsHigherRankGraph F`, the canonical witness `IsHigherRankGraph.factorization`, all five
   fundamental structural theorems (degree-zero morphisms are identities, all isomorphisms are
   identities, every $k$-graph degree functor is a size functor, two-sided cancellation, and
   characterization of categorical atoms as morphisms of standard basis degree `Pi.single i 1`),
   and equidivisibility of $1$-graphs (`IsHigherRankGraph.toIsEquidivisibleCategory`).
3. **Canonical higher-rank `k`-graph constructions**: the single-object monoid $k$-graph
   `SingleObj (Multiplicative (Fin k → ℕ))`, the Cartesian product $(k_1 + k_2)$-graph
   `prodDegreeFunctor F₁ F₂`, the free word monoid $1$-graph `freeMonoidDegreeFunctor α`, and
   the non-commutative word-pair $2$-graph `wordPairDegreeFunctor α β`.

## Main declarations

- `PaperLib.CategoryTheory.Functor.degree`, `PaperLib.CategoryTheory.Functor.ofDegree`,
  `PaperLib.CategoryTheory.Functor.degreeEquiv`,
  `PaperLib.CategoryTheory.Functor.finOneDegreeEquivNat`: additive degree maps associated to
  functors `C ⥤ SingleObj (Multiplicative M)` and their equivalences.
- `PaperLib.CategoryTheory.IsSizeFunctor`, `PaperLib.CategoryTheory.isSizeFunctor_iff`,
  `PaperLib.CategoryTheory.degree_eq_zero_iff`, `PaperLib.CategoryTheory.degree_isIso_comp`,
  `PaperLib.CategoryTheory.degree_comp_isIso`,
  `PaperLib.CategoryTheory.isSizeFunctor_finOneDegreeEquivNat_iff`: size functors whose kernel is
  precisely the class of isomorphisms.
- `PaperLib.CategoryTheory.HigherRankGraph.natPi_le_iff_exists_add`,
  `PaperLib.CategoryTheory.HigherRankGraph.l1Norm`,
  `PaperLib.CategoryTheory.HigherRankGraph.exists_single_one_add_of_ne_zero`,
  `PaperLib.CategoryTheory.HigherRankGraph.exists_eq_single_one_iff_l1Norm_eq_one`,
  `PaperLib.CategoryTheory.HigherRankGraph.eq_single_one_iff`,
  `PaperLib.CategoryTheory.HigherRankGraph.add_eq_single_one_iff`: coordinate order,
  $\ell^1$-norm, and standard basis decompositions on `Fin k → ℕ`.
- `PaperLib.CategoryTheory.DegreeFactorization`, `PaperLib.CategoryTheory.IsHigherRankGraph`,
  `PaperLib.CategoryTheory.isHigherRankGraph_iff`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.factorization`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.factorization_unique`: degree-`(m, n)`
  factorizations and Kumjian–Pask higher-rank $k$-graphs.
- `PaperLib.CategoryTheory.IsHigherRankGraph.degree_eq_zero_iff_eq_id`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.isIso_iff_eq_id`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.instIsSizeFunctor`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.isLeftCancellativeCategory`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.isRightCancellativeCategory`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.isCancellativeCategory`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.isAtom_iff`,
  `PaperLib.CategoryTheory.IsHigherRankGraph.toIsEquidivisibleCategory`,
  `PaperLib.CategoryTheory.not_isEquidivisibleCategory_singleObj_fin_nat`: structural properties
  of higher-rank $k$-graphs and equidivisibility of $1$-graphs versus rank `k ≥ 2`.
- `PaperLib.CategoryTheory.instIsHigherRankGraphIdSingleObj`,
  `PaperLib.CategoryTheory.prodDegreeFunctor`,
  `PaperLib.CategoryTheory.instIsHigherRankGraphProdDegreeFunctor`,
  `PaperLib.CategoryTheory.freeMonoidDegreeFunctor`,
  `PaperLib.CategoryTheory.instIsHigherRankGraphFreeMonoidDegreeFunctor`,
  `PaperLib.CategoryTheory.wordPairDegreeFunctor`,
  `PaperLib.CategoryTheory.instIsHigherRankGraphWordPairDegreeFunctor`,
  `PaperLib.CategoryTheory.exists_hom_comp_ne_wordPair`: canonical monoid, product, free-word,
  and non-commutative word-pair $k$-graphs.

## References

- A. Kumjian and D. Pask, *Higher rank graph C*-algebras*, New York J. Math. 6 (2000), 1–20,
  `arXiv:math/0007029`, DOI `10.48550/arxiv.math/0007029`.
- I. Raeburn, A. Sims, and T. Yeend, *Higher-rank graphs and their C*-algebras*,
  Proc. Edinb. Math. Soc. 46 (2003), 99–115, DOI `10.1017/s0013091501000645`.
- G. Robertson and T. Steger, *Affine buildings, tiling systems and higher rank Cuntz-Krieger
  algebras*, J. Reine Angew. Math. 513 (1999), 115–144, DOI `10.1515/crll.1999.057`.
-/

public section

universe w v v₁ v₂ u u₁ u₂

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

/-! ### 1. Degree functors, size functors, and $\mathbb{N}^k$ grading -/

section DegreeFunctors

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
  {M : Type w} [AddMonoid M]
/-- The additive degree $\delta(a) \in M$ of a morphism `a : X ⟶ Y` under a functor
`F : C ⥤ SingleObj (Multiplicative M)`. -/
@[expose] def Functor.degree (F : C ⥤ SingleObj (Multiplicative M)) {X Y : C} (a : X ⟶ Y) : M :=
  Multiplicative.toAdd (show Multiplicative M from F.map a)

/-- Definitional formula for `PaperLib.CategoryTheory.Functor.degree`. -/
theorem Functor.degree_def (F : C ⥤ SingleObj (Multiplicative M)) {X Y : C} (a : X ⟶ Y) :
    Functor.degree F a = Multiplicative.toAdd (show Multiplicative M from F.map a) := rfl

/-- Every identity morphism has degree `0`. -/
@[simp, grind =] theorem Functor.degree_id (F : C ⥤ SingleObj (Multiplicative M)) (X : C) :
    Functor.degree F (𝟙 X) = 0 := by
  rw [Functor.degree_def, F.map_id, SingleObj.id_as_one, toAdd_one]

/-- Every `eqToHom` morphism has degree `0`. -/
@[simp] theorem Functor.degree_eqToHom (F : C ⥤ SingleObj (Multiplicative M)) {X Y : C}
    (h : X = Y) : Functor.degree F (eqToHom h) = 0 := by
  subst h; simp

/-- Under diagrammatical composition `f ≫ g` ($g \circ f$ in functional order), `Functor.degree F`
satisfies $\delta(g \circ f) = \delta(g) + \delta(f)$. -/
@[simp, grind =] theorem Functor.degree_comp (F : C ⥤ SingleObj (Multiplicative M)) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.degree F (f ≫ g) = Functor.degree F g + Functor.degree F f := by
  rw [Functor.degree_def, F.map_comp, SingleObj.comp_as_mul, toAdd_mul]; rfl

/-- On `SingleObj (Multiplicative M)`, the identity functor has degree `Multiplicative.toAdd`. -/
@[simp] theorem Functor.id_singleObj_degree {X Y : SingleObj (Multiplicative M)} (a : X ⟶ Y) :
    Functor.degree (𝟭 (SingleObj (Multiplicative M))) a =
      Multiplicative.toAdd (show Multiplicative M from a) := rfl

/-- Two functors into `SingleObj (Multiplicative M)` are equal if they assign the same degree to
every morphism. -/
theorem Functor.degree_ext {F G : C ⥤ SingleObj (Multiplicative M)}
    (h : ∀ ⦃X Y : C⦄ (a : X ⟶ Y), Functor.degree F a = Functor.degree G a) : F = G :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ a ↦ by
    have ha : (show Multiplicative M from F.map a) = (show Multiplicative M from G.map a) :=
      Multiplicative.toAdd.injective (h a)
    simpa using ha

/-- Construct a degree functor `C ⥤ SingleObj (Multiplicative M)` from an additive degree map
`d` on morphisms satisfying `d (𝟙 X) = 0` and `d (f ≫ g) = d g + d f`. -/
@[expose] def Functor.ofDegree (d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → M) (hid : ∀ X : C, d (𝟙 X) = 0)
    (hcomp : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g + d f) :
    C ⥤ SingleObj (Multiplicative M) where
  obj _ := SingleObj.star (Multiplicative M)
  map f := Multiplicative.ofAdd (d f)
  map_id X := by simp [SingleObj.id_as_one, hid]
  map_comp f g := by simp [SingleObj.comp_as_mul, hcomp, ofAdd_add]

/-- Definitional formula for `PaperLib.CategoryTheory.Functor.ofDegree`. -/
theorem Functor.ofDegree_def (d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → M) (hid : ∀ X : C, d (𝟙 X) = 0)
    (hcomp : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g + d f) :
    Functor.ofDegree d hid hcomp =
      { obj := fun _ ↦ SingleObj.star (Multiplicative M)
        map := fun f ↦ Multiplicative.ofAdd (d f)
        map_id := fun X ↦ by simp [SingleObj.id_as_one, hid]
        map_comp := fun f g ↦ by simp [SingleObj.comp_as_mul, hcomp, ofAdd_add] } := rfl

@[simp, grind =] theorem Functor.degree_ofDegree (d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → M)
    (hid : ∀ X : C, d (𝟙 X) = 0)
    (hcomp : ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g + d f)
    {X Y : C} (a : X ⟶ Y) :
    Functor.degree (Functor.ofDegree d hid hcomp) a = d a := rfl

@[simp] theorem Functor.ofDegree_degree (F : C ⥤ SingleObj (Multiplicative M)) :
    Functor.ofDegree (fun _ _ a ↦ Functor.degree F a) (Functor.degree_id F)
        (fun _ _ _ f g ↦ Functor.degree_comp F f g) =
      F :=
  Functor.degree_ext fun _ _ _ ↦ rfl

variable (C M) in
/-- Equivalence between functors `C ⥤ SingleObj (Multiplicative M)` and bundled additive degree
maps on morphisms of `C`. -/
@[expose] def Functor.degreeEquiv :
    (C ⥤ SingleObj (Multiplicative M)) ≃
      {d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → M //
        (∀ X : C, d (𝟙 X) = 0) ∧
          ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g + d f} where
  toFun F :=
    ⟨fun _ _ a ↦ Functor.degree F a, Functor.degree_id F,
      fun _ _ _ f g ↦ Functor.degree_comp F f g⟩
  invFun d := Functor.ofDegree d.1 d.2.1 d.2.2
  left_inv F := Functor.ofDegree_degree F
  right_inv _ := Subtype.ext rfl

@[simp] theorem Functor.degreeEquiv_apply_coe (F : C ⥤ SingleObj (Multiplicative M)) {X Y : C}
    (a : X ⟶ Y) : (Functor.degreeEquiv C M F).1 a = Functor.degree F a := rfl

@[simp] theorem Functor.degreeEquiv_symm_degree
    (d : {d : ∀ ⦃X Y : C⦄, (X ⟶ Y) → M //
      (∀ X : C, d (𝟙 X) = 0) ∧
        ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d g + d f})
    {X Y : C} (a : X ⟶ Y) :
    Functor.degree ((Functor.degreeEquiv C M).symm d) a = d.1 a := rfl

/-- Precomposing a degree functor `F` with `G : D ⥤ C` evaluates `Functor.degree F` on
`G.map a`. -/
@[simp, grind =] theorem Functor.degree_comp_functor (G : D ⥤ C)
    (F : C ⥤ SingleObj (Multiplicative M)) {X Y : D} (a : X ⟶ Y) :
    Functor.degree (G ⋙ F) a = Functor.degree F (G.map a) := rfl

variable (C) in
/-- Canonical equivalence between `(Fin 1 → ℕ)`-valued degree functors and `ℕ`-valued degree
functors on `C`. -/
@[expose] def Functor.finOneDegreeEquivNat :
    (C ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))) ≃ (C ⥤ SingleObj (Multiplicative ℕ)) where
  toFun F := Functor.ofDegree (fun _ _ a ↦ Functor.degree F a 0)
    (fun _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
  invFun G := Functor.ofDegree (fun _ _ a _ ↦ Functor.degree G a)
    (fun _ ↦ by ext; simp) (fun _ _ _ _ _ ↦ by ext; simp)
  left_inv F := Functor.degree_ext fun _ _ a ↦ by ext i; rw [Fin.eq_zero i]; simp
  right_inv G := Functor.degree_ext fun _ _ _ ↦ by simp

@[simp, grind =] theorem Functor.finOneDegreeEquivNat_degree
    (F : C ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))) {X Y : C} (a : X ⟶ Y) :
    Functor.degree (Functor.finOneDegreeEquivNat C F) a = Functor.degree F a 0 := rfl

@[simp, grind =] theorem Functor.finOneDegreeEquivNat_symm_degree
    (G : C ⥤ SingleObj (Multiplicative ℕ)) {X Y : C} (a : X ⟶ Y) (i : Fin 1) :
    Functor.degree ((Functor.finOneDegreeEquivNat C).symm G) a i = Functor.degree G a := rfl

/-! #### Size functors -/

/-- A degree functor `F : C ⥤ SingleObj (Multiplicative M)` is a *size functor* if its degree-zero
morphisms are precisely the isomorphisms of `C`. -/
class IsSizeFunctor (F : C ⥤ SingleObj (Multiplicative M)) : Prop where
  /-- A morphism has degree zero if and only if it is an isomorphism. -/
  degree_eq_zero_iff_isIso : ∀ ⦃X Y : C⦄ (a : X ⟶ Y), Functor.degree F a = 0 ↔ IsIso a

/-- Unfolded characterization of `PaperLib.CategoryTheory.IsSizeFunctor`. -/
theorem isSizeFunctor_iff (F : C ⥤ SingleObj (Multiplicative M)) :
    IsSizeFunctor F ↔ ∀ ⦃X Y : C⦄ (a : X ⟶ Y), Functor.degree F a = 0 ↔ IsIso a :=
  ⟨fun h ↦ h.degree_eq_zero_iff_isIso, fun h ↦ ⟨h⟩⟩

/-- Under a size functor, every isomorphism has degree `0`. -/
theorem IsSizeFunctor.degree_eq_zero_of_isIso {F : C ⥤ SingleObj (Multiplicative M)}
    [IsSizeFunctor F] {X Y : C} (a : X ⟶ Y) [h : IsIso a] : Functor.degree F a = 0 :=
  (IsSizeFunctor.degree_eq_zero_iff_isIso a).mpr h

/-- Under a size functor, any morphism of degree `0` is an isomorphism. -/
theorem IsSizeFunctor.isIso_of_degree_eq_zero {F : C ⥤ SingleObj (Multiplicative M)}
    [IsSizeFunctor F] {X Y : C} {a : X ⟶ Y} (ha : Functor.degree F a = 0) : IsIso a :=
  (IsSizeFunctor.degree_eq_zero_iff_isIso a).mp ha

@[simp, grind =] theorem degree_eq_zero_iff {F : C ⥤ SingleObj (Multiplicative M)} [IsSizeFunctor F]
    {X Y : C} {a : X ⟶ Y} : Functor.degree F a = 0 ↔ IsIso a :=
  IsSizeFunctor.degree_eq_zero_iff_isIso a

/-- Pre-composing with an isomorphism in diagrammatical order ($a \circ g$ in functional order)
leaves the degree under a size functor unchanged. -/
theorem degree_isIso_comp {F : C ⥤ SingleObj (Multiplicative M)} [IsSizeFunctor F]
    {X Y Z : C} (g : X ⟶ Y) [IsIso g] (a : Y ⟶ Z) :
    Functor.degree F (g ≫ a) = Functor.degree F a := by
  rw [Functor.degree_comp F, IsSizeFunctor.degree_eq_zero_of_isIso g, add_zero]

/-- Post-composing with an isomorphism in diagrammatical order ($g \circ a$ in functional order)
leaves the degree under a size functor unchanged. -/
theorem degree_comp_isIso {F : C ⥤ SingleObj (Multiplicative M)} [IsSizeFunctor F]
    {X Y Z : C} (a : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    Functor.degree F (a ≫ g) = Functor.degree F a := by
  rw [Functor.degree_comp F, IsSizeFunctor.degree_eq_zero_of_isIso g, zero_add]

/-- `Functor.finOneDegreeEquivNat` preserves and reflects `IsSizeFunctor`. -/
theorem isSizeFunctor_finOneDegreeEquivNat_iff
    (F : C ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))) :
    IsSizeFunctor (Functor.finOneDegreeEquivNat C F) ↔ IsSizeFunctor F := by
  simp only [isSizeFunctor_iff, Functor.finOneDegreeEquivNat_degree]
  refine ⟨fun h X Y a ↦ ?_, fun h X Y a ↦ ?_⟩
  · rw [← h a]
    exact ⟨fun ha ↦ congrFun ha 0, fun ha ↦ funext fun i ↦ Fin.eq_zero i ▸ ha⟩
  · rw [← h a]
    exact ⟨fun ha ↦ funext fun i ↦ Fin.eq_zero i ▸ ha, fun ha ↦ congrFun ha 0⟩

theorem isSizeFunctor_finOneDegreeEquivNat_symm_iff
    (G : C ⥤ SingleObj (Multiplicative ℕ)) :
    IsSizeFunctor ((Functor.finOneDegreeEquivNat C).symm G) ↔ IsSizeFunctor G := by
  rw [← isSizeFunctor_finOneDegreeEquivNat_iff, Equiv.apply_symm_apply]

end DegreeFunctors

/-! #### Coordinate order, $\ell^1$-length, and standard basis vectors in $\mathbb{N}^k$ -/

namespace HigherRankGraph

/-- Coordinatewise order on `Fin k → ℕ` coincides with additive divisibility `∃ p, m + p = n`. -/
theorem natPi_le_iff_exists_add {k : ℕ} {m n : Fin k → ℕ} :
    m ≤ n ↔ ∃ p : Fin k → ℕ, m + p = n := by
  refine ⟨fun h ↦ ⟨n - m, funext fun i ↦ Nat.add_sub_of_le (h i)⟩, ?_⟩
  rintro ⟨p, rfl⟩ i
  exact Nat.le_add_right (m i) (p i)

/-- The $\ell^1$-length $|m|_1 = \sum_{i=1}^k m_i$ of a degree tuple `m : Fin k → ℕ`. -/
@[expose] def l1Norm {k : ℕ} (m : Fin k → ℕ) : ℕ := ∑ i, m i

/-- Definitional formula for `PaperLib.CategoryTheory.HigherRankGraph.l1Norm`. -/
theorem l1Norm_def {k : ℕ} (m : Fin k → ℕ) : l1Norm m = ∑ i, m i := rfl

@[simp, grind =] theorem l1Norm_zero (k : ℕ) : l1Norm (0 : Fin k → ℕ) = 0 := by simp [l1Norm_def]

@[simp, grind =] theorem l1Norm_add {k : ℕ} (m n : Fin k → ℕ) :
    l1Norm (m + n) = l1Norm m + l1Norm n := by
  simp [l1Norm_def, Finset.sum_add_distrib]

@[simp, grind =] theorem l1Norm_eq_zero_iff {k : ℕ} {m : Fin k → ℕ} : l1Norm m = 0 ↔ m = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ congrFun h i⟩

@[simp, grind =] theorem l1Norm_single {k : ℕ} (i : Fin k) (c : ℕ) :
    l1Norm (Pi.single i c) = c := by
  rw [l1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every nonzero tuple `m : Fin k → ℕ` decomposes as `Pi.single i 1 + p` for some coordinate `i`
and remainder `p : Fin k → ℕ`. -/
theorem exists_single_one_add_of_ne_zero {k : ℕ} {m : Fin k → ℕ} (hm : m ≠ 0) :
    ∃ (i : Fin k) (p : Fin k → ℕ), m = Pi.single i 1 + p := by
  obtain ⟨i, hi⟩ : ∃ i : Fin k, m i ≠ 0 := by
    by_contra! h0
    exact hm (funext h0)
  have hle : Pi.single i 1 ≤ m := fun j ↦ by
    by_cases hji : j = i
    · rw [hji, Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr hi
    · rw [Pi.single_eq_of_ne hji]; exact Nat.zero_le _
  obtain ⟨p, hp⟩ := natPi_le_iff_exists_add.mp hle
  exact ⟨i, p, hp.symm⟩

/-- A tuple `m : Fin k → ℕ` is a standard basis vector `Pi.single i 1` if and only if
`l1Norm m = 1`. -/
theorem exists_eq_single_one_iff_l1Norm_eq_one {k : ℕ} {m : Fin k → ℕ} :
    (∃ i : Fin k, m = Pi.single i 1) ↔ l1Norm m = 1 := by
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨i, rfl⟩; exact l1Norm_single i 1
  · have hm : m ≠ 0 := fun h0 ↦ by simp [h0] at h1
    obtain ⟨i, p, rfl⟩ := exists_single_one_add_of_ne_zero hm
    have hp0 : l1Norm p = 0 := by rw [l1Norm_add, l1Norm_single] at h1; omega
    rw [l1Norm_eq_zero_iff.mp hp0, add_zero]
    exact ⟨i, rfl⟩

/-- Coordinatewise characterization of `m = Pi.single i 1` via `l1Norm m = 1` and `m i = 1`. -/
theorem eq_single_one_iff {k : ℕ} {m : Fin k → ℕ} {i : Fin k} :
    m = Pi.single i 1 ↔ l1Norm m = 1 ∧ m i = 1 := by
  refine ⟨?_, fun ⟨hl1, hmi⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨l1Norm_single i 1, Pi.single_eq_same i 1⟩
  · obtain ⟨j, rfl⟩ := exists_eq_single_one_iff_l1Norm_eq_one.mpr hl1
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Pi.single_eq_of_ne hij] at hmi; omega

/-- Any additive splitting `b + c = Pi.single i 1` in `Fin k → ℕ` forces one summand to be `0`
and the other to be `Pi.single i 1`. -/
theorem add_eq_single_one_iff {k : ℕ} {b c : Fin k → ℕ} {i : Fin k} :
    b + c = Pi.single i 1 ↔ (b = Pi.single i 1 ∧ c = 0) ∨ (b = 0 ∧ c = Pi.single i 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hl1 : l1Norm b + l1Norm c = 1 := by
      simpa only [l1Norm_add, l1Norm_single] using congrArg l1Norm h
    rcases Nat.eq_zero_or_pos (l1Norm c) with hc0 | hcpos
    · have hc : c = 0 := l1Norm_eq_zero_iff.mp hc0
      subst hc; exact Or.inl ⟨by simpa using h, rfl⟩
    · have hb : b = 0 := l1Norm_eq_zero_iff.mp (by omega)
      subst hb; exact Or.inr ⟨rfl, by simpa using h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end HigherRankGraph

/-! ### 2. Degree-`(m, n)` factorizations and Kumjian–Pask higher-rank `k`-graphs -/

section DegreeFactorizationAndHigherRankGraph

open HigherRankGraph

/-- A *degree-`(m, n)` factorization* of a morphism `a : A ⟶ B` with respect to a degree functor
`F : C ⥤ SingleObj (Multiplicative M)` consists of an intermediate object `mid : C` and morphisms
`left : mid ⟶ B` and `right : A ⟶ mid` satisfying `right ≫ left = a` ($a = \mathrm{left} \circ
\mathrm{right}$ in functional order), `Functor.degree F left = m`, and
`Functor.degree F right = n`. -/
structure DegreeFactorization {C : Type u} [Category.{v} C] {M : Type w} [AddMonoid M]
    (F : C ⥤ SingleObj (Multiplicative M)) {A B : C} (a : A ⟶ B) (m n : M) where
  /-- Intermediate object through which `a` factors. -/
  mid : C
  /-- Left factor in functional order (`mid ⟶ B`), of degree `m`. -/
  left : mid ⟶ B
  /-- Right factor in functional order (`A ⟶ mid`), of degree `n`. -/
  right : A ⟶ mid
  /-- Composable factorization identity `right ≫ left = a`. -/
  fac : right ≫ left = a
  /-- The functional-left factor `left` has degree `m`. -/
  degree_left : Functor.degree F left = m
  /-- The functional-right factor `right` has degree `n`. -/
  degree_right : Functor.degree F right = n

section DegreeFactorizationAPI

variable {C : Type u} [Category.{v} C] {M : Type w} [AddMonoid M]
  {F : C ⥤ SingleObj (Multiplicative M)} {A B : C} {a : A ⟶ B} {m n : M}
/-- Existence of a `DegreeFactorization F a m n` forces `Functor.degree F a = m + n`. -/
theorem DegreeFactorization.degree_eq_add (d : DegreeFactorization F a m n) :
    Functor.degree F a = m + n := by
  rw [← d.fac, Functor.degree_comp F, d.degree_left, d.degree_right]

/-- Equality criterion for `DegreeFactorization` from an equality of intermediate objects and
`eqToHom`-transported factor equalities. -/
theorem DegreeFactorization.ext_of_mid_eq {d₁ d₂ : DegreeFactorization F a m n}
    (hmid : d₁.mid = d₂.mid) (hleft : d₁.left = eqToHom hmid ≫ d₂.left)
    (hright : d₁.right = d₂.right ≫ eqToHom hmid.symm) : d₁ = d₂ := by
  rcases d₁ with ⟨mid₁, left₁, right₁, _, _, _⟩
  rcases d₂ with ⟨mid₂, left₂, right₂, _, _, _⟩
  dsimp only at hmid hleft hright
  subst hmid
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hleft hright
  subst hleft hright; rfl

/-- Two degree-`(m, n)` factorizations are equal if and only if their `left` and `right` arrows
coincide in `Arrow C`. -/
theorem DegreeFactorization.ext_iff {d₁ d₂ : DegreeFactorization F a m n} :
    d₁ = d₂ ↔
      Arrow.mk d₁.left = Arrow.mk d₂.left ∧ Arrow.mk d₁.right = Arrow.mk d₂.right := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  obtain ⟨hmid, _, hleft⟩ := (Arrow.mk_eq_mk_iff d₁.left d₂.left).mp hl
  obtain ⟨_, _, hright⟩ := (Arrow.mk_eq_mk_iff d₁.right d₂.right).mp hr
  exact DegreeFactorization.ext_of_mid_eq hmid (by simpa using hleft) (by simpa using hright)

@[ext] theorem DegreeFactorization.ext {d₁ d₂ : DegreeFactorization F a m n}
    (hleft : Arrow.mk d₁.left = Arrow.mk d₂.left)
    (hright : Arrow.mk d₁.right = Arrow.mk d₂.right) : d₁ = d₂ :=
  DegreeFactorization.ext_iff.mpr ⟨hleft, hright⟩

/-- Trivial `(0, Functor.degree F a)` factorization `a = 𝟙 B ∘ a` (`a ≫ 𝟙 B = a`). -/
@[expose] def DegreeFactorization.idLeft (F : C ⥤ SingleObj (Multiplicative M)) {A B : C}
    (a : A ⟶ B) : DegreeFactorization F a 0 (Functor.degree F a) :=
  ⟨B, 𝟙 B, a, Category.comp_id a, Functor.degree_id F B, rfl⟩

/-- Trivial `(Functor.degree F a, 0)` factorization `a = a ∘ 𝟙 A` (`𝟙 A ≫ a = a`). -/
@[expose] def DegreeFactorization.idRight (F : C ⥤ SingleObj (Multiplicative M)) {A B : C}
    (a : A ⟶ B) : DegreeFactorization F a (Functor.degree F a) 0 :=
  ⟨A, a, 𝟙 A, Category.id_comp a, rfl, Functor.degree_id F A⟩

end DegreeFactorizationAPI

/-- A *Kumjian–Pask higher-rank `k`-graph* (`k`-graph) is a category `C` equipped with a degree
functor `F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))` satisfying the unique factorization
property: whenever `Functor.degree F a = m + n`, there is a unique degree-`(m, n)` factorization
of `a`. -/
class IsHigherRankGraph {C : Type u} [Category.{v} C] {k : ℕ}
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) : Prop where
  /-- Every degree decomposition `Functor.degree F a = m + n` lifts to a unique
  `DegreeFactorization`. -/
  unique_factorization : ∀ ⦃A B : C⦄ (a : A ⟶ B) (m n : Fin k → ℕ),
    Functor.degree F a = m + n → Nonempty (Unique (DegreeFactorization F a m n))

section KumjianPaskProperties

variable {C : Type u} [Category.{v} C] {k : ℕ}
/-- Explicit existence-and-uniqueness characterization of
`PaperLib.CategoryTheory.IsHigherRankGraph`. -/
theorem isHigherRankGraph_iff (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) :
    IsHigherRankGraph F ↔
      ∀ ⦃A B : C⦄ (a : A ⟶ B) (m n : Fin k → ℕ),
        Functor.degree F a = m + n → ∃! _ : DegreeFactorization F a m n, True := by
  refine ⟨fun h A B a m n ha ↦ ?_, fun h ↦ ⟨fun A B a m n ha ↦ ?_⟩⟩
  · obtain ⟨u⟩ := h.unique_factorization a m n ha
    exact ⟨u.default, trivial, fun d _ ↦ u.uniq d⟩
  · obtain ⟨d, -, hd⟩ := h a m n ha
    exact ⟨{ default := d, uniq := fun d' ↦ hd d' trivial }⟩

/-- In a higher-rank `k`-graph, `DegreeFactorization F a m n` is a subsingleton for all `m, n`. -/
@[expose] instance IsHigherRankGraph.instSubsingletonDegreeFactorization
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) (m n : Fin k → ℕ) :
    Subsingleton (DegreeFactorization F a m n) :=
  ⟨fun d₁ d₂ ↦
    let ⟨u⟩ := IsHigherRankGraph.unique_factorization a m n d₁.degree_eq_add
    (u.uniq d₁).trans (u.uniq d₂).symm⟩

/-- The unique degree-`(m, n)` factorization of `a : A ⟶ B` in a higher-rank `k`-graph when
`Functor.degree F a = m + n`. -/
@[expose] noncomputable def IsHigherRankGraph.factorization
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) (m n : Fin k → ℕ) (h : Functor.degree F a = m + n) :
    DegreeFactorization F a m n :=
  (Classical.choice (IsHigherRankGraph.unique_factorization a m n h)).default

@[simp] theorem IsHigherRankGraph.factorization_fac
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) (m n : Fin k → ℕ) (h : Functor.degree F a = m + n) :
    (IsHigherRankGraph.factorization F a m n h).right ≫
      (IsHigherRankGraph.factorization F a m n h).left = a :=
  (IsHigherRankGraph.factorization F a m n h).fac

@[simp] theorem IsHigherRankGraph.factorization_degree_left
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) (m n : Fin k → ℕ) (h : Functor.degree F a = m + n) :
    Functor.degree F (IsHigherRankGraph.factorization F a m n h).left = m :=
  (IsHigherRankGraph.factorization F a m n h).degree_left

@[simp] theorem IsHigherRankGraph.factorization_degree_right
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) (m n : Fin k → ℕ) (h : Functor.degree F a = m + n) :
    Functor.degree F (IsHigherRankGraph.factorization F a m n h).right = n :=
  (IsHigherRankGraph.factorization F a m n h).degree_right

/-- Uniqueness of `IsHigherRankGraph.factorization`: every `d : DegreeFactorization F a m n`
equals `IsHigherRankGraph.factorization F a m n h`. -/
theorem IsHigherRankGraph.factorization_unique
    {F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))} [IsHigherRankGraph F]
    {A B : C} {a : A ⟶ B} {m n : Fin k → ℕ} (h : Functor.degree F a = m + n)
    (d : DegreeFactorization F a m n) :
    d = IsHigherRankGraph.factorization F a m n h :=
  Subsingleton.elim d _

private lemma hom_eq_of_arrow_mk_eq {X Y : C} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) :
    f = g := by
  obtain ⟨_, _, hfg⟩ := (Arrow.mk_eq_mk_iff f g).mp h
  simpa using hfg

/-- **Kumjian–Pask Property (1)**: in a higher-rank `k`-graph, a morphism `a : A ⟶ B` has degree
`0` if and only if it coincides with `𝟙 A` in `Arrow C`. -/
theorem IsHigherRankGraph.degree_eq_zero_iff_eq_id
    {F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))} [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) :
    Functor.degree F a = 0 ↔ Arrow.mk a = Arrow.mk (𝟙 A) := by
  refine ⟨fun ha ↦ ?_, fun h ↦ ?_⟩
  · let d₁ : DegreeFactorization F a 0 0 :=
      ⟨B, 𝟙 B, a, Category.comp_id a, Functor.degree_id F B, ha⟩
    let d₂ : DegreeFactorization F a 0 0 :=
      ⟨A, a, 𝟙 A, Category.id_comp a, ha, Functor.degree_id F A⟩
    exact (DegreeFactorization.ext_iff.mp (Subsingleton.elim d₁ d₂)).2
  · obtain ⟨_, hBA, ha⟩ := (Arrow.mk_eq_mk_iff a (𝟙 A)).mp h
    subst hBA
    simp only [eqToHom_refl, Category.comp_id] at ha
    subst ha; exact Functor.degree_id F _

/-- Variant of `IsHigherRankGraph.degree_eq_zero_iff_eq_id` via `eqToHom`. -/
theorem IsHigherRankGraph.degree_eq_zero_iff_exists_eqToHom
    {F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))} [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) :
    Functor.degree F a = 0 ↔ ∃ h : A = B, a = eqToHom h := by
  rw [IsHigherRankGraph.degree_eq_zero_iff_eq_id, Arrow.mk_eq_mk_iff]
  refine ⟨fun ⟨_, hB, ha⟩ ↦ ⟨hB.symm, by subst hB; simpa using ha⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by simp⟩

/-- Same-object specialization of `IsHigherRankGraph.degree_eq_zero_iff_eq_id`: an endomorphism
`a : A ⟶ A` in a higher-rank `k`-graph has degree `0` if and only if `a = 𝟙 A`. -/
theorem IsHigherRankGraph.degree_eq_zero_iff_eq_id_same
    {F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))} [IsHigherRankGraph F]
    {A : C} (a : A ⟶ A) :
    Functor.degree F a = 0 ↔ a = 𝟙 A := by
  rw [IsHigherRankGraph.degree_eq_zero_iff_exists_eqToHom]
  exact ⟨fun ⟨_, ha⟩ ↦ by simpa using ha, fun ha ↦ ⟨rfl, by simpa using ha⟩⟩

/-- **Kumjian–Pask Property (2)**: every isomorphism in a higher-rank `k`-graph is an identity
morphism. -/
theorem IsHigherRankGraph.isIso_iff_eq_id
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) :
    IsIso a ↔ Arrow.mk a = Arrow.mk (𝟙 A) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have hsum : Functor.degree F (inv a) + Functor.degree F a = 0 := by
      rw [← Functor.degree_comp F, IsIso.hom_inv_id, Functor.degree_id F]
    have ha0 : Functor.degree F a = 0 := funext fun i ↦ by
      have hi : Functor.degree F (inv a) i + Functor.degree F a i = 0 := by
        simpa using congrFun hsum i
      change Functor.degree F a i = 0; omega
    exact (IsHigherRankGraph.degree_eq_zero_iff_eq_id a).mp ha0
  · obtain ⟨_, hBA, ha⟩ := (Arrow.mk_eq_mk_iff a (𝟙 A)).mp h
    subst hBA
    simp only [eqToHom_refl, Category.comp_id] at ha
    subst ha; infer_instance

/-- Variant of `IsHigherRankGraph.isIso_iff_eq_id` via `eqToHom`. -/
theorem IsHigherRankGraph.isIso_iff_exists_eqToHom
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) :
    IsIso a ↔ ∃ h : A = B, a = eqToHom h :=
  (IsHigherRankGraph.isIso_iff_eq_id F a).trans
    ((IsHigherRankGraph.degree_eq_zero_iff_eq_id (F := F) a).symm.trans
      (IsHigherRankGraph.degree_eq_zero_iff_exists_eqToHom (F := F) a))

/-- An endomorphism `a : A ⟶ A` in a higher-rank `k`-graph is an isomorphism if and only if
`a = 𝟙 A`. -/
theorem IsHigherRankGraph.isIso_iff_eq_id_same
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A : C} (a : A ⟶ A) :
    IsIso a ↔ a = 𝟙 A :=
  (IsHigherRankGraph.isIso_iff_eq_id F a).trans
    ((IsHigherRankGraph.degree_eq_zero_iff_eq_id (F := F) a).symm.trans
      (IsHigherRankGraph.degree_eq_zero_iff_eq_id_same (F := F) a))

/-- **Kumjian–Pask Property (3)**: the degree functor of any higher-rank `k`-graph is a size
functor. -/
@[expose] instance (priority := 100) IsHigherRankGraph.instIsSizeFunctor
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F] :
    IsSizeFunctor F where
  degree_eq_zero_iff_isIso _ _ a :=
    (IsHigherRankGraph.degree_eq_zero_iff_eq_id (F := F) a).trans
      (IsHigherRankGraph.isIso_iff_eq_id F a).symm

/-- **Kumjian–Pask Property (4a)**: every higher-rank `k`-graph is left cancellative. -/
theorem IsHigherRankGraph.isLeftCancellativeCategory
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F] :
    IsLeftCancellativeCategory C where
  left_cancel _ Y _ a x y hxy := by
    have hdeg : Functor.degree F x = Functor.degree F y :=
      add_left_cancel (a := Functor.degree F a) (by
        simpa only [Functor.degree_comp F] using congrArg (Functor.degree F) hxy)
    let d₁ : DegreeFactorization F (x ≫ a) (Functor.degree F a) (Functor.degree F x) :=
      ⟨Y, a, x, rfl, rfl, rfl⟩
    let d₂ : DegreeFactorization F (x ≫ a) (Functor.degree F a) (Functor.degree F x) :=
      ⟨Y, a, y, hxy.symm, rfl, hdeg.symm⟩
    exact hom_eq_of_arrow_mk_eq (DegreeFactorization.ext_iff.mp (Subsingleton.elim d₁ d₂)).2

/-- **Kumjian–Pask Property (4b)**: every higher-rank `k`-graph is right cancellative. -/
theorem IsHigherRankGraph.isRightCancellativeCategory
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F] :
    IsRightCancellativeCategory C where
  right_cancel _ Y _ x y b hxy := by
    have hdeg : Functor.degree F x = Functor.degree F y :=
      add_right_cancel (b := Functor.degree F b) (by
        simpa only [Functor.degree_comp F] using congrArg (Functor.degree F) hxy)
    let d₁ : DegreeFactorization F (b ≫ x) (Functor.degree F x) (Functor.degree F b) :=
      ⟨Y, x, b, rfl, rfl, rfl⟩
    let d₂ : DegreeFactorization F (b ≫ x) (Functor.degree F x) (Functor.degree F b) :=
      ⟨Y, y, b, hxy.symm, hdeg.symm, rfl⟩
    exact hom_eq_of_arrow_mk_eq (DegreeFactorization.ext_iff.mp (Subsingleton.elim d₁ d₂)).1

/-- **Kumjian–Pask Property (4)**: every higher-rank `k`-graph is two-sided cancellative. -/
theorem IsHigherRankGraph.isCancellativeCategory
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F] :
    IsCancellativeCategory C :=
  isCancellativeCategory_iff.mpr
    ⟨IsHigherRankGraph.isLeftCancellativeCategory F,
      IsHigherRankGraph.isRightCancellativeCategory F⟩

/-- **Kumjian–Pask Property (5)**: the atoms of a higher-rank `k`-graph are precisely the
morphisms of standard basis degree `Pi.single i 1`. -/
theorem IsHigherRankGraph.isAtom_iff
    (F : C ⥤ SingleObj (Multiplicative (Fin k → ℕ))) [IsHigherRankGraph F]
    {A B : C} (a : A ⟶ B) :
    IsAtom a ↔ ∃ i : Fin k, Functor.degree F a = Pi.single i 1 := by
  rw [PaperLib.CategoryTheory.isAtom_iff]
  refine ⟨fun ⟨hni, hfac⟩ ↦ ?_, ?_⟩
  · have hne0 : Functor.degree F a ≠ 0 := by rwa [ne_eq, degree_eq_zero_iff]
    obtain ⟨i, p, hdeg⟩ := exists_single_one_add_of_ne_zero hne0
    let d := IsHigherRankGraph.factorization F a (Pi.single i 1) p hdeg
    rcases hfac d.left d.right d.fac.symm with hleft | hright
    · have hl0 : Functor.degree F d.left = 0 := IsSizeFunctor.degree_eq_zero_of_isIso d.left
      have h10 : (1 : ℕ) = 0 := by simpa [d.degree_left] using congrArg l1Norm hl0
      omega
    · have hp0 : p = 0 := by
        rw [← d.degree_right, IsSizeFunctor.degree_eq_zero_of_isIso d.right]
      exact ⟨i, by rw [hdeg, hp0, add_zero]⟩
  · rintro ⟨i, ha⟩
    refine ⟨?_, fun Z b c hbc ↦ ?_⟩
    · rw [← degree_eq_zero_iff (F := F), ha]
      intro h0
      have h10 : (1 : ℕ) = 0 := by simpa using congrArg l1Norm h0
      omega
    · have hsum : Functor.degree F b + Functor.degree F c = Pi.single i 1 := by
        rw [← Functor.degree_comp F, ← hbc, ha]
      rcases add_eq_single_one_iff.mp hsum with ⟨-, hc0⟩ | ⟨hb0, -⟩
      · exact Or.inr (IsSizeFunctor.isIso_of_degree_eq_zero hc0)
      · exact Or.inl (IsSizeFunctor.isIso_of_degree_eq_zero hb0)

/-! #### Equidivisibility of $1$-graphs -/

private lemma oneGraph_equidivisible_aux
    (F : C ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))) [IsHigherRankGraph F]
    {W X₁ X₂ Y : C} (a : X₁ ⟶ Y) (b : W ⟶ X₁) (c : X₂ ⟶ Y) (d : W ⟶ X₂)
    (hcomm : b ≫ a = d ≫ c) (hle : Functor.degree F c 0 ≤ Functor.degree F a 0) :
    ∃ u : X₁ ⟶ X₂, a = u ≫ c ∧ d = b ≫ u := by
  have hadd0 :
      Functor.degree F a 0 + Functor.degree F b 0 =
        Functor.degree F c 0 + Functor.degree F d 0 := by
    simpa only [Functor.degree_comp F, Pi.add_apply] using
      congrFun (congrArg (Functor.degree F) hcomm) 0
  let p : Fin 1 → ℕ := fun _ ↦ Functor.degree F a 0 - Functor.degree F c 0
  have ha_deg : Functor.degree F a = Functor.degree F c + p := funext fun i ↦ by
    rw [Fin.eq_zero i]; dsimp [p]; omega
  have hd_deg : p + Functor.degree F b = Functor.degree F d := funext fun i ↦ by
    rw [Fin.eq_zero i]; dsimp [p]; omega
  let facA := IsHigherRankGraph.factorization F a (Functor.degree F c) p ha_deg
  let d₁ : DegreeFactorization F (d ≫ c) (Functor.degree F c) (Functor.degree F d) :=
    { mid := facA.mid
      left := facA.left
      right := b ≫ facA.right
      fac := by rw [Category.assoc, facA.fac, hcomm]
      degree_left := facA.degree_left
      degree_right := by rw [Functor.degree_comp F, facA.degree_right, hd_deg] }
  let d₂ : DegreeFactorization F (d ≫ c) (Functor.degree F c) (Functor.degree F d) :=
    ⟨X₂, c, d, rfl, rfl, rfl⟩
  obtain ⟨hl, hr⟩ := DegreeFactorization.ext_iff.mp (Subsingleton.elim d₁ d₂)
  obtain ⟨hmid, _, hleft⟩ := (Arrow.mk_eq_mk_iff facA.left c).mp hl
  obtain ⟨_, _, hright⟩ := (Arrow.mk_eq_mk_iff (b ≫ facA.right) d).mp hr
  refine ⟨facA.right ≫ eqToHom hmid, ?_, ?_⟩
  · have hleft' : facA.left = eqToHom hmid ≫ c := by simpa using hleft
    exact (by rw [Category.assoc, ← hleft', facA.fac] : (facA.right ≫ eqToHom hmid) ≫ c = a).symm
  · have hright' : b ≫ facA.right = d ≫ eqToHom hmid.symm := by simpa using hright
    rw [← Category.assoc, hright', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Every higher-rank $1$-graph `(C, F)` is an equidivisible category. -/
theorem IsHigherRankGraph.toIsEquidivisibleCategory
    (F : C ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))) [IsHigherRankGraph F] :
    IsEquidivisibleCategory C := by
  rw [isEquidivisibleCategory_iff]
  intro W X₁ X₂ Y a b c d hcomm
  rcases le_total (Functor.degree F c 0) (Functor.degree F a 0) with hca | hac
  · exact Or.inl (oneGraph_equidivisible_aux F a b c d hcomm hca)
  · exact Or.inr (oneGraph_equidivisible_aux F c d a b hcomm.symm hac)

end KumjianPaskProperties

/-- For `k ≥ 2`, the single-object monoid $k$-graph `SingleObj (Multiplicative (Fin k → ℕ))` is not
equidivisible, since the standard basis generators `e₀` and `e₁` satisfy `e₀ + e₁ = e₁ + e₀` with
no mediating tuple in either direction. -/
theorem not_isEquidivisibleCategory_singleObj_fin_nat {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsEquidivisibleCategory (SingleObj (Multiplicative (Fin k → ℕ))) := by
  intro hEq
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by injection h with h01; omega
  let S := SingleObj.star (Multiplicative (Fin k → ℕ))
  let δ := 𝟭 (SingleObj (Multiplicative (Fin k → ℕ)))
  let e₀ : S ⟶ S := (Multiplicative.ofAdd (Pi.single i₀ 1 : Fin k → ℕ) : Multiplicative (Fin k → ℕ))
  let e₁ : S ⟶ S := (Multiplicative.ofAdd (Pi.single i₁ 1 : Fin k → ℕ) : Multiplicative (Fin k → ℕ))
  have hcomm : e₁ ≫ e₀ = e₀ ≫ e₁ :=
    Multiplicative.toAdd.injective (by
      change Functor.degree δ (e₁ ≫ e₀) = Functor.degree δ (e₀ ≫ e₁)
      rw [Functor.degree_comp δ, Functor.degree_comp δ, add_comm])
  rcases hEq.equidivisible e₀ e₁ e₁ e₀ hcomm with ⟨u, hu, -⟩ | ⟨v, hv, -⟩
  · have h1 : (0 : ℕ) = 1 + Functor.degree δ u i₁ := by
      have h' := congrFun (congrArg (Functor.degree δ) hu) i₁
      rw [Functor.degree_comp δ, Pi.add_apply] at h'
      change (Pi.single i₀ 1 : Fin k → ℕ) i₁ =
          (Pi.single i₁ 1 : Fin k → ℕ) i₁ + Functor.degree δ u i₁ at h'
      simpa [Pi.single_eq_of_ne hi₀₁.symm] using h'
    omega
  · have h0 : (0 : ℕ) = 1 + Functor.degree δ v i₀ := by
      have h' := congrFun (congrArg (Functor.degree δ) hv) i₀
      rw [Functor.degree_comp δ, Pi.add_apply] at h'
      change (Pi.single i₁ 1 : Fin k → ℕ) i₀ =
          (Pi.single i₀ 1 : Fin k → ℕ) i₀ + Functor.degree δ v i₀ at h'
      simpa [Pi.single_eq_of_ne hi₀₁] using h'
    omega

end DegreeFactorizationAndHigherRankGraph

/-! ### 3. Canonical higher-rank `k`-graph constructions -/

section CanonicalConstructions

/-! #### 3.1. Single-object monoid $k$-graph $B\mathbb{N}^k$ -/

/-- For every `k : ℕ`, the single-object monoid category `SingleObj (Multiplicative (Fin k → ℕ))`
equipped with its identity degree functor is a higher-rank `k`-graph. -/
@[expose] instance instIsHigherRankGraphIdSingleObj (k : ℕ) :
    IsHigherRankGraph (𝟭 (SingleObj (Multiplicative (Fin k → ℕ)))) where
  unique_factorization _ _ a m n ha := by
    refine ⟨{
      default :=
        { mid := SingleObj.star (Multiplicative (Fin k → ℕ))
          left := (Multiplicative.ofAdd m : Multiplicative (Fin k → ℕ))
          right := (Multiplicative.ofAdd n : Multiplicative (Fin k → ℕ))
          fac := Multiplicative.toAdd.injective (by
            change m + n = Functor.degree (𝟭 (SingleObj (Multiplicative (Fin k → ℕ)))) a
            exact ha.symm)
          degree_left := rfl
          degree_right := rfl }
      uniq := fun d ↦ by
        have hleft : (show Multiplicative (Fin k → ℕ) from d.left) = Multiplicative.ofAdd m :=
          Multiplicative.toAdd.injective d.degree_left
        have hright : (show Multiplicative (Fin k → ℕ) from d.right) = Multiplicative.ofAdd n :=
          Multiplicative.toAdd.injective d.degree_right
        exact DegreeFactorization.ext_of_mid_eq rfl
          (by rw [eqToHom_refl, Category.id_comp]; exact hleft)
          (by rw [eqToHom_refl, Category.comp_id]; exact hright) }⟩

/-! #### 3.2. Cartesian product $(k_1 + k_2)$-graph -/

section ProductGraph

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] {k₁ k₂ : ℕ}
/-- The product degree functor `C₁ × C₂ ⥤ SingleObj (Multiplicative (Fin (k₁ + k₂) → ℕ))` obtained
by concatenating the degree tuples of `F₁` and `F₂` via `Fin.append`. -/
@[expose] def prodDegreeFunctor
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ))) :
    C₁ × C₂ ⥤ SingleObj (Multiplicative (Fin (k₁ + k₂) → ℕ)) :=
  Functor.ofDegree (C := C₁ × C₂)
    (fun _ _ a ↦ Fin.append (Functor.degree F₁ a.1) (Functor.degree F₂ a.2))
    (fun _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp)
    (fun _ _ _ _ _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp)

/-- Definitional formula for `PaperLib.CategoryTheory.prodDegreeFunctor`. -/
theorem prodDegreeFunctor_def
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ))) :
    prodDegreeFunctor F₁ F₂ =
      (Functor.ofDegree
        (fun _ _ a ↦ Fin.append (Functor.degree F₁ a.1) (Functor.degree F₂ a.2))
        (fun _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp)
        (fun _ _ _ _ _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp) :
          C₁ × C₂ ⥤ SingleObj (Multiplicative (Fin (k₁ + k₂) → ℕ))) := rfl

@[simp, grind =] theorem prodDegreeFunctor_degree
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ)))
    {X Y : C₁ × C₂} (a : X ⟶ Y) :
    Functor.degree (prodDegreeFunctor F₁ F₂) a =
      Fin.append (Functor.degree F₁ a.1) (Functor.degree F₂ a.2) := rfl

theorem prodDegreeFunctor_degree_castAdd
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ)))
    {X Y : C₁ × C₂} (a : X ⟶ Y) (i : Fin k₁) :
    Functor.degree (prodDegreeFunctor F₁ F₂) a (Fin.castAdd k₂ i) =
      Functor.degree F₁ a.1 i := by simp

theorem prodDegreeFunctor_degree_natAdd
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ)))
    {X Y : C₁ × C₂} (a : X ⟶ Y) (j : Fin k₂) :
    Functor.degree (prodDegreeFunctor F₁ F₂) a (Fin.natAdd k₁ j) =
      Functor.degree F₂ a.2 j := by simp

/-- The Cartesian product of two `(Fin k → ℕ)`-valued size functors is a size functor. -/
@[expose] instance instIsSizeFunctorProdDegreeFunctor
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ)))
    [IsSizeFunctor F₁] [IsSizeFunctor F₂] :
    IsSizeFunctor (prodDegreeFunctor F₁ F₂) where
  degree_eq_zero_iff_isIso _ _ a := by
    rw [prodDegreeFunctor_degree, isIso_prod_iff, ← degree_eq_zero_iff (F := F₁),
      ← degree_eq_zero_iff (F := F₂)]
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · simpa using congrFun h (Fin.castAdd k₂ i)
    · simpa using congrFun h (Fin.natAdd k₁ j)
    · ext idx; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) idx <;> simp [h₁, h₂]

/-- The Cartesian product `(C₁ × C₂, prodDegreeFunctor F₁ F₂)` of a `k₁`-graph and a `k₂`-graph
is a higher-rank `(k₁ + k₂)`-graph. -/
@[expose] instance instIsHigherRankGraphProdDegreeFunctor
    (F₁ : C₁ ⥤ SingleObj (Multiplicative (Fin k₁ → ℕ)))
    (F₂ : C₂ ⥤ SingleObj (Multiplicative (Fin k₂ → ℕ)))
    [IsHigherRankGraph F₁] [IsHigherRankGraph F₂] :
    IsHigherRankGraph (prodDegreeFunctor F₁ F₂) where
  unique_factorization _ _ a m n ha := by
    let m₁ : Fin k₁ → ℕ := fun i ↦ m (Fin.castAdd k₂ i)
    let m₂ : Fin k₂ → ℕ := fun j ↦ m (Fin.natAdd k₁ j)
    let n₁ : Fin k₁ → ℕ := fun i ↦ n (Fin.castAdd k₂ i)
    let n₂ : Fin k₂ → ℕ := fun j ↦ n (Fin.natAdd k₁ j)
    have ha₁ : Functor.degree F₁ a.1 = m₁ + n₁ := funext fun i ↦ by
      simpa [m₁, n₁] using congrFun ha (Fin.castAdd k₂ i)
    have ha₂ : Functor.degree F₂ a.2 = m₂ + n₂ := funext fun j ↦ by
      simpa [m₂, n₂] using congrFun ha (Fin.natAdd k₁ j)
    let d₁ := IsHigherRankGraph.factorization F₁ a.1 m₁ n₁ ha₁
    let d₂ := IsHigherRankGraph.factorization F₂ a.2 m₂ n₂ ha₂
    refine ⟨{
      default :=
        { mid := (d₁.mid, d₂.mid)
          left := (d₁.left, d₂.left)
          right := (d₁.right, d₂.right)
          fac := Prod.ext d₁.fac d₂.fac
          degree_left := by
            rw [prodDegreeFunctor_degree, d₁.degree_left, d₂.degree_left]
            exact Fin.append_castAdd_natAdd
          degree_right := by
            rw [prodDegreeFunctor_degree, d₁.degree_right, d₂.degree_right]
            exact Fin.append_castAdd_natAdd }
      uniq := fun d ↦ by
        rcases d with ⟨⟨mid₁, mid₂⟩, ⟨left₁, left₂⟩, ⟨right₁, right₂⟩, fac, dleft, dright⟩
        dsimp only at left₁ left₂ right₁ right₂ fac dleft dright
        let p₁ : DegreeFactorization F₁ a.1 m₁ n₁ :=
          { mid := mid₁
            left := left₁
            right := right₁
            fac := congrArg _root_.Prod.fst fac
            degree_left := funext fun i ↦ by
              simpa [m₁] using congrFun dleft (Fin.castAdd k₂ i)
            degree_right := funext fun i ↦ by
              simpa [n₁] using congrFun dright (Fin.castAdd k₂ i) }
        let p₂ : DegreeFactorization F₂ a.2 m₂ n₂ :=
          { mid := mid₂
            left := left₂
            right := right₂
            fac := congrArg _root_.Prod.snd fac
            degree_left := funext fun j ↦ by
              simpa [m₂] using congrFun dleft (Fin.natAdd k₁ j)
            degree_right := funext fun j ↦ by
              simpa [n₂] using congrFun dright (Fin.natAdd k₁ j) }
        obtain ⟨hl₁, hr₁⟩ := DegreeFactorization.ext_iff.mp
          (IsHigherRankGraph.factorization_unique ha₁ p₁)
        obtain ⟨hl₂, hr₂⟩ := DegreeFactorization.ext_iff.mp
          (IsHigherRankGraph.factorization_unique ha₂ p₂)
        obtain ⟨hm₁, _, hleft₁⟩ := (Arrow.mk_eq_mk_iff left₁ d₁.left).mp hl₁
        obtain ⟨_, _, hright₁⟩ := (Arrow.mk_eq_mk_iff right₁ d₁.right).mp hr₁
        obtain ⟨hm₂, _, hleft₂⟩ := (Arrow.mk_eq_mk_iff left₂ d₂.left).mp hl₂
        obtain ⟨_, _, hright₂⟩ := (Arrow.mk_eq_mk_iff right₂ d₂.right).mp hr₂
        subst hm₁ hm₂
        refine DegreeFactorization.ext_of_mid_eq rfl (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · simpa using hleft₁
        · simpa using hleft₂
        · simpa using hright₁
        · simpa using hright₂ }⟩

end ProductGraph

/-! #### 3.3. Free word monoid $1$-graph and non-commutative word-pair $2$-graph -/

section FreeMonoidAndWordPair

/-- Word-length degree functor `SingleObj (FreeMonoid α) ⥤ SingleObj (Multiplicative (Fin 1 → ℕ))`
sending each word `w : FreeMonoid α` to `fun _ ↦ w.toList.length`. -/
@[expose] def freeMonoidDegreeFunctor (α : Type u) :
    SingleObj (FreeMonoid α) ⥤ SingleObj (Multiplicative (Fin 1 → ℕ)) :=
  Functor.ofDegree (C := SingleObj (FreeMonoid α))
    (fun _ _ w _ ↦ (show FreeMonoid α from w).toList.length)
    (fun _ ↦ rfl)
    (fun _ _ _ _ _ ↦ funext fun _ ↦ List.length_append)

/-- Definitional formula for `PaperLib.CategoryTheory.freeMonoidDegreeFunctor`. -/
theorem freeMonoidDegreeFunctor_def (α : Type u) :
    freeMonoidDegreeFunctor α =
      Functor.ofDegree (C := SingleObj (FreeMonoid α))
        (fun _ _ w _ ↦ (show FreeMonoid α from w).toList.length)
        (fun _ ↦ rfl)
        (fun _ _ _ _ _ ↦ funext fun _ ↦ List.length_append) := rfl

@[simp, grind =] theorem freeMonoidDegreeFunctor_degree (α : Type u)
    {X Y : SingleObj (FreeMonoid α)} (w : X ⟶ Y) (i : Fin 1) :
    Functor.degree (freeMonoidDegreeFunctor α) w i =
      (show FreeMonoid α from w).toList.length := rfl

/-- The free word monoid category `(SingleObj (FreeMonoid α), freeMonoidDegreeFunctor α)` is a
higher-rank $1$-graph via unique prefix-suffix splitting of lists. -/
@[expose] instance instIsHigherRankGraphFreeMonoidDegreeFunctor (α : Type u) :
    IsHigherRankGraph (freeMonoidDegreeFunctor α) where
  unique_factorization _ _ w m n hw := by
    let wl : List α := (show FreeMonoid α from w).toList
    have hlen : wl.length = m 0 + n 0 := congrFun hw 0
    refine ⟨{
      default :=
        { mid := SingleObj.star (FreeMonoid α)
          left := (FreeMonoid.ofList (wl.take (m 0)) : FreeMonoid α)
          right := (FreeMonoid.ofList (wl.drop (m 0)) : FreeMonoid α)
          fac := FreeMonoid.ext (List.take_append_drop (m 0) wl)
          degree_left := funext fun i ↦ by
            rw [Fin.eq_zero i, freeMonoidDegreeFunctor_degree, FreeMonoid.toList_ofList,
              List.length_take, hlen]
            omega
          degree_right := funext fun i ↦ by
            rw [Fin.eq_zero i, freeMonoidDegreeFunctor_degree, FreeMonoid.toList_ofList,
              List.length_drop, hlen]
            omega }
      uniq := fun d ↦ by
        let ul : List α := (show FreeMonoid α from d.left).toList
        let vl : List α := (show FreeMonoid α from d.right).toList
        have happ : ul ++ vl = wl := congrArg FreeMonoid.toList d.fac
        have hul : ul.length = m 0 := congrFun d.degree_left 0
        have hleft_eq : (show FreeMonoid α from d.left) = FreeMonoid.ofList (wl.take (m 0)) :=
          FreeMonoid.ext (by rw [← happ, ← hul, FreeMonoid.toList_ofList, List.take_left])
        have hright_eq : (show FreeMonoid α from d.right) = FreeMonoid.ofList (wl.drop (m 0)) :=
          FreeMonoid.ext (by rw [← happ, ← hul, FreeMonoid.toList_ofList, List.drop_left])
        exact DegreeFactorization.ext_of_mid_eq rfl (by simpa using hleft_eq)
          (by simpa using hright_eq) }⟩

/-- For any nontrivial alphabet `α`, `SingleObj (FreeMonoid α)` has non-commuting morphisms. -/
theorem exists_hom_comp_ne_freeMonoid (α : Type u) [Nontrivial α] :
    ∃ u v : SingleObj.star (FreeMonoid α) ⟶ SingleObj.star (FreeMonoid α), u ≫ v ≠ v ≫ u := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨(FreeMonoid.of x : FreeMonoid α), (FreeMonoid.of y : FreeMonoid α), fun h ↦ hxy ?_⟩
  have hlist : [y, x] = [x, y] := congrArg FreeMonoid.toList h
  exact (List.cons.inj hlist).1.symm

/-- Length-pair degree functor
`SingleObj (FreeMonoid α × FreeMonoid β) ⥤ SingleObj (Multiplicative (Fin 2 → ℕ))` sending
`(w₁, w₂)` to `(w₁.toList.length, w₂.toList.length)`. -/
@[expose] def wordPairDegreeFunctor (α : Type u₁) (β : Type u₂) :
    SingleObj (FreeMonoid α × FreeMonoid β) ⥤ SingleObj (Multiplicative (Fin 2 → ℕ)) :=
  Functor.ofDegree (C := SingleObj (FreeMonoid α × FreeMonoid β))
    (fun _ _ w ↦ Fin.append
      (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).1.toList.length)
      (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).2.toList.length))
    (fun _ ↦ by
      ext i
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl)
    (fun _ _ _ _ _ ↦ by
      ext i
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
      · rw [Fin.append_left, Pi.add_apply, Fin.append_left, Fin.append_left]
        exact List.length_append
      · rw [Fin.append_right, Pi.add_apply, Fin.append_right, Fin.append_right]
        exact List.length_append)

/-- Definitional formula for `PaperLib.CategoryTheory.wordPairDegreeFunctor`. -/
theorem wordPairDegreeFunctor_def (α : Type u₁) (β : Type u₂) :
    wordPairDegreeFunctor α β =
      Functor.ofDegree (C := SingleObj (FreeMonoid α × FreeMonoid β))
        (fun _ _ w ↦ Fin.append
          (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).1.toList.length)
          (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).2.toList.length))
        (fun _ ↦ by
          ext i
          refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
          · rw [Fin.append_left]; rfl
          · rw [Fin.append_right]; rfl)
        (fun _ _ _ _ _ ↦ by
          ext i
          refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
          · rw [Fin.append_left, Pi.add_apply, Fin.append_left, Fin.append_left]
            exact List.length_append
          · rw [Fin.append_right, Pi.add_apply, Fin.append_right, Fin.append_right]
            exact List.length_append) := rfl

/-- Explicit formula for `Functor.degree (wordPairDegreeFunctor α β)` via `Fin.append`. -/
theorem wordPairDegreeFunctor_degree (α : Type u₁) (β : Type u₂)
    {X Y : SingleObj (FreeMonoid α × FreeMonoid β)} (w : X ⟶ Y) :
    Functor.degree (wordPairDegreeFunctor α β) w =
      Fin.append
        (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).1.toList.length)
        (fun _ : Fin 1 ↦ (show FreeMonoid α × FreeMonoid β from w).2.toList.length) := rfl

@[simp, grind =] theorem wordPairDegreeFunctor_degree_zero (α : Type u₁) (β : Type u₂)
    {X Y : SingleObj (FreeMonoid α × FreeMonoid β)} (w : X ⟶ Y) :
    Functor.degree (wordPairDegreeFunctor α β) w 0 =
      (show FreeMonoid α × FreeMonoid β from w).1.toList.length := by
  rw [wordPairDegreeFunctor_degree]
  exact Fin.append_left _ _ (0 : Fin 1)

@[simp, grind =] theorem wordPairDegreeFunctor_degree_one (α : Type u₁) (β : Type u₂)
    {X Y : SingleObj (FreeMonoid α × FreeMonoid β)} (w : X ⟶ Y) :
    Functor.degree (wordPairDegreeFunctor α β) w 1 =
      (show FreeMonoid α × FreeMonoid β from w).2.toList.length := by
  rw [wordPairDegreeFunctor_degree]
  exact Fin.append_right _ _ (0 : Fin 1)

/-- The word-pair category `(SingleObj (FreeMonoid α × FreeMonoid β), wordPairDegreeFunctor α β)`
is a higher-rank $2$-graph, obtained from `prodDegreeFunctor` applied to the $1$-graphs
`freeMonoidDegreeFunctor α` and `freeMonoidDegreeFunctor β`. -/
@[expose] instance instIsHigherRankGraphWordPairDegreeFunctor (α : Type u₁) (β : Type u₂) :
    IsHigherRankGraph (wordPairDegreeFunctor α β) where
  unique_factorization _ _ w m n hw := by
    let P := prodDegreeFunctor (freeMonoidDegreeFunctor α) (freeMonoidDegreeFunctor β)
    let S := (SingleObj.star (FreeMonoid α), SingleObj.star (FreeMonoid β))
    let w' : S ⟶ S :=
      ((show FreeMonoid α × FreeMonoid β from w).1, (show FreeMonoid α × FreeMonoid β from w).2)
    have hw' : Functor.degree P w' = m + n := hw
    let dP := IsHigherRankGraph.factorization P w' m n hw'
    refine ⟨{
      default :=
        { mid := SingleObj.star (FreeMonoid α × FreeMonoid β)
          left := ((show FreeMonoid α from dP.left.1), (show FreeMonoid β from dP.left.2))
          right := ((show FreeMonoid α from dP.right.1), (show FreeMonoid β from dP.right.2))
          fac := Prod.ext (congrArg _root_.Prod.fst dP.fac) (congrArg _root_.Prod.snd dP.fac)
          degree_left := dP.degree_left
          degree_right := dP.degree_right }
      uniq := fun d ↦ by
        let p : DegreeFactorization P w' m n :=
          { mid := S
            left := ((show FreeMonoid α from d.left.1), (show FreeMonoid β from d.left.2))
            right := ((show FreeMonoid α from d.right.1), (show FreeMonoid β from d.right.2))
            fac := Prod.ext (congrArg _root_.Prod.fst d.fac) (congrArg _root_.Prod.snd d.fac)
            degree_left := d.degree_left
            degree_right := d.degree_right }
        obtain ⟨hl, hr⟩ := DegreeFactorization.ext_iff.mp
          (IsHigherRankGraph.factorization_unique hw' p)
        have hl' : p.left = dP.left := hom_eq_of_arrow_mk_eq hl
        have hr' : p.right = dP.right := hom_eq_of_arrow_mk_eq hr
        have hleft_eq : (show FreeMonoid α × FreeMonoid β from d.left) =
            ((show FreeMonoid α from dP.left.1), (show FreeMonoid β from dP.left.2)) :=
          Prod.ext (congrArg _root_.Prod.fst hl') (congrArg _root_.Prod.snd hl')
        have hright_eq : (show FreeMonoid α × FreeMonoid β from d.right) =
            ((show FreeMonoid α from dP.right.1), (show FreeMonoid β from dP.right.2)) :=
          Prod.ext (congrArg _root_.Prod.fst hr') (congrArg _root_.Prod.snd hr')
        exact DegreeFactorization.ext_of_mid_eq rfl
          (by rw [eqToHom_refl, Category.id_comp]; exact hleft_eq)
          (by rw [eqToHom_refl, Category.comp_id]; exact hright_eq) }⟩

/-- When the first alphabet `α` has at least two distinct letters, the word-pair $2$-graph
`SingleObj (FreeMonoid α × FreeMonoid β)` is non-commutative. -/
theorem exists_hom_comp_ne_wordPair_left (α : Type u₁) (β : Type u₂) [Nontrivial α] :
    ∃ u v : SingleObj.star (FreeMonoid α × FreeMonoid β) ⟶
      SingleObj.star (FreeMonoid α × FreeMonoid β), u ≫ v ≠ v ≫ u := by
  obtain ⟨u₁, v₁, huv⟩ := exists_hom_comp_ne_freeMonoid α
  refine ⟨((show FreeMonoid α from u₁), (1 : FreeMonoid β)),
    ((show FreeMonoid α from v₁), (1 : FreeMonoid β)), fun h ↦ huv ?_⟩
  exact congrArg _root_.Prod.fst h

/-- When the second alphabet `β` has at least two distinct letters, the word-pair $2$-graph
`SingleObj (FreeMonoid α × FreeMonoid β)` is non-commutative. -/
theorem exists_hom_comp_ne_wordPair_right (α : Type u₁) (β : Type u₂) [Nontrivial β] :
    ∃ u v : SingleObj.star (FreeMonoid α × FreeMonoid β) ⟶
      SingleObj.star (FreeMonoid α × FreeMonoid β), u ≫ v ≠ v ≫ u := by
  obtain ⟨u₂, v₂, huv⟩ := exists_hom_comp_ne_freeMonoid β
  refine ⟨((1 : FreeMonoid α), (show FreeMonoid β from u₂)),
    ((1 : FreeMonoid α), (show FreeMonoid β from v₂)), fun h ↦ huv ?_⟩
  exact congrArg _root_.Prod.snd h

/-- Whenever `α` or `β` has at least two distinct letters, the word-pair $2$-graph
`SingleObj (FreeMonoid α × FreeMonoid β)` is non-commutative. -/
theorem exists_hom_comp_ne_wordPair {α : Type u₁} {β : Type u₂}
    (h : Nontrivial α ∨ Nontrivial β) :
    ∃ u v : SingleObj.star (FreeMonoid α × FreeMonoid β) ⟶
      SingleObj.star (FreeMonoid α × FreeMonoid β), u ≫ v ≠ v ≫ u := by
  rcases h with hα | hβ
  · exact exists_hom_comp_ne_wordPair_left α β
  · exact exists_hom_comp_ne_wordPair_right α β

end FreeMonoidAndWordPair

end CanonicalConstructions

end PaperLib.CategoryTheory
