module

public import PaperLib.Combinatorics.Quiver.Homology
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Combinatorics.Quiver.PathWeight

import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.PNat.Basic
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Periodic Quivers, Quotient Coverings, Metric Balls, and the Translation Homomorphism

This module develops the foundational theory of positively weighted quivers and periodic quivers:
1. Positive arrow weights `PaperLib.Quiver.PosWeight`, weighted path lengths
   `PaperLib.Quiver.Path.posWeight`, and the extended-natural-number directed quiver distance
   `PaperLib.Quiver.dist`.
2. Equivariant additive group actions `PaperLib.Quiver.IsEquivariantAddAction` on vertices and
   total arrows, translation prefunctors `PaperLib.Quiver.vaddPrefunctor`, and weight invariance
   `PaperLib.Quiver.IsWeightInvariant`.
3. Quotient quivers `PaperLib.Quiver.AddQuotient`, the total-arrow equivalence
   `PaperLib.Quiver.totalAddQuotientEquiv`, the quotient projection
   `PaperLib.Quiver.quotientPrefunctor`, and the induced positive weight
   `PaperLib.Quiver.quotientWeight`.
4. Periodic quivers `PaperLib.Quiver.IsPeriodic` (covering both rank `n = 0` and rank `n > 0`),
   the free abelian isomorphism `PaperLib.Quiver.IsPeriodic.exists_addEquiv_fin_int`, the covering
   property `PaperLib.Quiver.quotientPrefunctor_isCovering`, local star and metric-ball finiteness
   (`PaperLib.Quiver.finite_metricBall`, `PaperLib.Quiver.IsPeriodic.finite_metricBall`), orbit
   differences `PaperLib.Quiver.IsPeriodic.orbitDiff`, and the canonical cycle-space translation
   homomorphism `PaperLib.Quiver.IsPeriodic.chainTranslationHom` with uniqueness
   `PaperLib.Quiver.IsPeriodic.eq_chainTranslationHom_of_forall_path`.

## Main declarations

* `PaperLib.Quiver.PosWeight`, `PaperLib.Quiver.Path.posWeight`,
  `PaperLib.Quiver.Path.length_le_posWeight`, `PaperLib.Quiver.dist`,
  `PaperLib.Quiver.dist_self`, `PaperLib.Quiver.dist_le_iff`, `PaperLib.Quiver.dist_eq_top_iff`,
  `PaperLib.Quiver.exists_path_posWeight_eq_of_dist_lt_top`, `PaperLib.Quiver.dist_triangle`.
* `PaperLib.Quiver.IsEquivariantAddAction`, `PaperLib.Quiver.vaddHom`,
  `PaperLib.Quiver.vaddPrefunctor`, `PaperLib.Quiver.IsWeightInvariant`.
* `PaperLib.Quiver.AddQuotient`, `PaperLib.Quiver.totalAddQuotientEquiv`,
  `PaperLib.Quiver.quotientPrefunctor`, `PaperLib.Quiver.quotientWeight`,
  `PaperLib.Quiver.posWeight_mapPath`, `PaperLib.Prefunctor.posWeight_mapPath`.
* `PaperLib.Quiver.IsPeriodic`, `PaperLib.Quiver.IsPeriodic.exists_addEquiv_fin_int`,
  `PaperLib.Quiver.quotientPrefunctor_isCovering`, `PaperLib.Quiver.IsPeriodic.finite_star`,
  `PaperLib.Quiver.finite_metricBall`, `PaperLib.Quiver.IsPeriodic.finite_metricBall`,
  `PaperLib.Quiver.IsPeriodic.orbitDiff`, `PaperLib.Quiver.IsPeriodic.chainTranslationHom`,
  `PaperLib.Quiver.IsPeriodic.chainTranslationHom_mapPath`,
  `PaperLib.Quiver.IsPeriodic.eq_chainTranslationHom_of_forall_path`.

## References

* T. Sunada, *Topological Crystallography*, Springer, Tokyo, 2012.
  DOI: 10.1007/978-4-431-54177-6.
* M. Kotani and T. Sunada, *Standard realizations of crystal lattices via harmonic maps*,
  Trans. Amer. Math. Soc. 353 (2001), 1–20. DOI: 10.1090/s0002-9947-00-02632-5.
* J. L. Gross, *Voltage graphs*, Discrete Math. 9 (1974), 239–246.
  DOI: 10.1016/0012-365x(74)90006-5.
* C. Godsil, *Periodic graphs*, Electron. J. Combin. 18 (2011), P23.
  DOI: 10.37236/510.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, Berlin, 2017.
  DOI: 10.1007/978-3-662-53622-3.
-/

public section

universe uL u v u₁ v₁ u₂ v₂

/-! ### 1. Positive arrow weights and weighted quiver distance -/

namespace PaperLib.Quiver

open _root_.Quiver

/-- A positive integer arrow weight on a quiver `V`. -/
abbrev PosWeight (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+

end PaperLib.Quiver

namespace PaperLib.Quiver.Path

open _root_.Quiver _root_.Quiver.Path

section PosWeight

variable {V : Type u} [Quiver.{v} V]

/-- The total positive integer weight of a directed path `p`. -/
@[expose] def posWeight (w : PaperLib.Quiver.PosWeight V) {a b : V}
    (p : _root_.Quiver.Path a b) : ℕ :=
  p.addWeight (fun {_ _} e ↦ (w e : ℕ))

/-- Defining equation for `PaperLib.Quiver.Path.posWeight`. -/
lemma posWeight_def (w : PaperLib.Quiver.PosWeight V) {a b : V}
    (p : _root_.Quiver.Path a b) :
    posWeight w p = p.addWeight (fun {_ _} e ↦ (w e : ℕ)) := rfl

/-- The stationary path has zero `posWeight`. -/
@[simp, grind =] theorem posWeight_nil (w : PaperLib.Quiver.PosWeight V) (a : V) :
    posWeight w (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = 0 :=
  addWeight_nil _ a

/-- Extending a path by an arrow adds the arrow's weight to `posWeight`. -/
@[simp, grind =] theorem posWeight_cons (w : PaperLib.Quiver.PosWeight V) {a b c : V}
    (p : _root_.Quiver.Path a b) (e : b ⟶ c) :
    posWeight w (p.cons e) = posWeight w p + w e :=
  addWeight_cons _ p e

/-- A single-arrow path has `posWeight` equal to the arrow's weight. -/
@[simp] theorem posWeight_toPath (w : PaperLib.Quiver.PosWeight V) {a b : V} (e : a ⟶ b) :
    posWeight w e.toPath = w e := by
  simp [Hom.toPath]

/-- Concatenating paths adds their `posWeight`s. -/
@[simp, grind =] theorem posWeight_comp (w : PaperLib.Quiver.PosWeight V) {a b c : V}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    posWeight w (p.comp q) = posWeight w p + posWeight w q :=
  addWeight_comp _ p q

/-- Casting a path along endpoint equalities preserves `posWeight`. -/
@[simp] theorem posWeight_cast (w : PaperLib.Quiver.PosWeight V) {a a' b b' : V}
    (ha : a = a') (hb : b = b') (p : _root_.Quiver.Path a b) :
    posWeight w (p.cast ha hb) = posWeight w p := by
  subst ha hb; rfl

/-- Because every arrow has weight at least `1`, the length of any path is at most its
`posWeight`. -/
theorem length_le_posWeight (w : PaperLib.Quiver.PosWeight V) {a b : V}
    (p : _root_.Quiver.Path a b) :
    p.length ≤ posWeight w p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [length_cons, posWeight_cons]
    exact Nat.add_le_add ih (w e).pos

/-- A closed path has zero `posWeight` if and only if it is `Quiver.Path.nil`. -/
@[simp] theorem posWeight_eq_zero_iff (w : PaperLib.Quiver.PosWeight V) {a : V}
    (p : _root_.Quiver.Path a a) :
    posWeight w p = 0 ↔ p = _root_.Quiver.Path.nil := by
  refine ⟨fun h ↦ p.eq_nil_of_length_zero ?_, fun h ↦ by subst h; simp⟩
  have hle := length_le_posWeight w p
  omega

/-- Any path with zero `posWeight` has equal endpoints. -/
theorem eq_of_posWeight_eq_zero (w : PaperLib.Quiver.PosWeight V) {a b : V}
    (p : _root_.Quiver.Path a b) (hp : posWeight w p = 0) : a = b :=
  p.eq_of_length_zero (Nat.eq_zero_of_le_zero (hp ▸ length_le_posWeight w p))

end PosWeight

end PaperLib.Quiver.Path

namespace PaperLib.Prefunctor

open _root_.Quiver _root_.Prefunctor

/-- Pushing a path along a prefunctor `F : V ⥤q W` computes the pulled-back positive weight. -/
@[simp] theorem posWeight_mapPath {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]
    (F : V ⥤q W) (w : PaperLib.Quiver.PosWeight W) {a b : V} (p : _root_.Quiver.Path a b) :
    PaperLib.Quiver.Path.posWeight w (F.mapPath p) =
      PaperLib.Quiver.Path.posWeight (fun _ _ e ↦ w (F.map e)) p :=
  F.addWeight_mapPath (fun {a b} (e : a ⟶ b) ↦ (w e : ℕ)) p

end PaperLib.Prefunctor

namespace PaperLib.Quiver

open _root_.Quiver

section Dist

variable {V : Type u} [Quiver.{v} V] (w : PosWeight V)

/-- Directed weighted distance `PaperLib.Quiver.dist w x y : ℕ∞` from `x` to `y` as the infimum of
`PaperLib.Quiver.Path.posWeight w p` over all paths `p : Quiver.Path x y` (taking value `⊤` when
`y` is not reachable from `x`). -/
@[expose] noncomputable def dist (x y : V) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ p : _root_.Quiver.Path x y, (Path.posWeight w p : ℕ∞) = d}

/-- Defining equation for `PaperLib.Quiver.dist`. -/
lemma dist_def (x y : V) :
    dist w x y = sInf {d : ℕ∞ | ∃ p : _root_.Quiver.Path x y, (Path.posWeight w p : ℕ∞) = d} := rfl

variable {w}

/-- Any path `p : Quiver.Path x y` bounds `dist w x y` from above by `posWeight w p`. -/
theorem dist_le {x y : V} (p : _root_.Quiver.Path x y) :
    dist w x y ≤ (Path.posWeight w p : ℕ∞) :=
  sInf_le ⟨p, rfl⟩

/-- The directed weighted distance from a vertex to itself is `0`. -/
@[simp] theorem dist_self (x : V) : dist w x x = 0 :=
  le_antisymm (by simpa using dist_le (w := w) (_root_.Quiver.Path.nil : _root_.Quiver.Path x x))
    zero_le

/-- Two vertices are at distance `0` if and only if they are equal. -/
@[simp] theorem dist_eq_zero_iff {x y : V} : dist w x y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [dist_def, ENat.sInf_eq_zero] at h
    obtain ⟨p, hp⟩ := h
    exact Path.eq_of_posWeight_eq_zero w p (Nat.cast_injective hp)
  · rintro rfl; exact dist_self x

/-- The directed weighted distance equals `⊤` if and only if `y` is not reachable from `x`. -/
theorem dist_eq_top_iff {x y : V} : dist w x y = ⊤ ↔ ¬ Reachable x y := by
  rw [dist_def, sInf_eq_top]
  constructor
  · rintro h ⟨p⟩
    exact ENat.natCast_ne_top (Path.posWeight w p) (h _ ⟨p, rfl⟩)
  · rintro h _ ⟨p, rfl⟩
    exact absurd ⟨p⟩ h

/-- The directed weighted distance is finite (`≠ ⊤`) if and only if `y` is reachable from `x`. -/
theorem dist_ne_top_iff_reachable {x y : V} : dist w x y ≠ ⊤ ↔ Reachable x y := by
  rw [ne_eq, dist_eq_top_iff, not_not]

/-- If `dist w x y < ⊤`, then there exists a path from `x` to `y` realizing `dist w x y`. -/
theorem exists_path_posWeight_eq_of_dist_lt_top {x y : V} (h : dist w x y < ⊤) :
    ∃ p : _root_.Quiver.Path x y, (Path.posWeight w p : ℕ∞) = dist w x y := by
  have hne : dist w x y ≠ ⊤ := h.ne
  obtain ⟨p₀⟩ := dist_ne_top_iff_reachable.mp hne
  exact csInf_mem
    (s := {d : ℕ∞ | ∃ p : _root_.Quiver.Path x y, (Path.posWeight w p : ℕ∞) = d}) ⟨_, p₀, rfl⟩

/-- Finite upper bound characterization: `dist w x y ≤ n` iff some path `p : Quiver.Path x y` has
`PaperLib.Quiver.Path.posWeight w p ≤ n`. -/
theorem dist_le_iff {x y : V} {n : ℕ} :
    dist w x y ≤ (n : ℕ∞) ↔ ∃ p : _root_.Quiver.Path x y, Path.posWeight w p ≤ n := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ :=
      exists_path_posWeight_eq_of_dist_lt_top (lt_of_le_of_lt h (ENat.natCast_lt_top n))
    exact ⟨p, Nat.cast_le.mp (hp.symm ▸ h)⟩
  · rintro ⟨p, hp⟩
    exact (dist_le p).trans (Nat.cast_le.mpr hp)

/-- General `ℕ∞` upper bound characterization for `PaperLib.Quiver.dist`. -/
theorem dist_le_enat_iff {x y : V} {d : ℕ∞} :
    dist w x y ≤ d ↔ d = ⊤ ∨ ∃ p : _root_.Quiver.Path x y, (Path.posWeight w p : ℕ∞) ≤ d := by
  cases d with
  | top => simp
  | coe n => simp [dist_le_iff]

/-- **Triangle inequality** for directed weighted quiver distance. -/
theorem dist_triangle (x y z : V) : dist w x z ≤ dist w x y + dist w y z := by
  by_cases hxy : dist w x y = ⊤
  · simp [hxy]
  by_cases hyz : dist w y z = ⊤
  · simp [hyz]
  obtain ⟨p, hp⟩ := exists_path_posWeight_eq_of_dist_lt_top (lt_top_iff_ne_top.mpr hxy)
  obtain ⟨q, hq⟩ := exists_path_posWeight_eq_of_dist_lt_top (lt_top_iff_ne_top.mpr hyz)
  rw [← hp, ← hq, ← Nat.cast_add, ← Path.posWeight_comp]
  exact dist_le (p.comp q)

end Dist

/-! ### 2. Equivariant additive actions and weight invariance -/

section EquivariantAction

/-- An additive action of `L` on both vertices `V` and total arrows `Quiver.Total V` is
*equivariant* if scalar translation commutes with source (`left`) and target (`right`). -/
class IsEquivariantAddAction (L : Type uL) (V : Type u) [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] : Prop where
  /-- Translation commutes with source projection on total arrows. -/
  vadd_left : ∀ (u : L) (e : Total V), (u +ᵥ e).left = u +ᵥ e.left
  /-- Translation commutes with target projection on total arrows. -/
  vadd_right : ∀ (u : L) (e : Total V), (u +ᵥ e).right = u +ᵥ e.right

attribute [simp] IsEquivariantAddAction.vadd_left IsEquivariantAddAction.vadd_right

private lemma apply_homOfEq {V : Type u} [Quiver.{v} V] {α : Sort*}
    (f : ∀ ⦃a b : V⦄, (a ⟶ b) → α) {a a' b b' : V} (ha : a = a') (hb : b = b')
    (e : a ⟶ b) : f (homOfEq e ha hb) = f e := by
  subst ha hb; rfl

/-- Translate an arrow `e : a ⟶ b` by `u : L` to an arrow `(u +ᵥ a) ⟶ (u +ᵥ b)`. -/
@[expose] def vaddHom {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) {a b : V} (e : a ⟶ b) : (u +ᵥ a) ⟶ (u +ᵥ b) :=
  homOfEq (u +ᵥ (⟨a, b, e⟩ : Total V)).hom
    (IsEquivariantAddAction.vadd_left u ⟨a, b, e⟩)
    (IsEquivariantAddAction.vadd_right u ⟨a, b, e⟩)

/-- Viewing `vaddHom u e` as a total arrow recovers `u +ᵥ ⟨a, b, e⟩`. -/
@[simp] theorem total_mk_vaddHom {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) {a b : V} (e : a ⟶ b) :
    (⟨u +ᵥ a, u +ᵥ b, vaddHom u e⟩ : Total V) = u +ᵥ ⟨a, b, e⟩ := by
  refine Total.ext (IsEquivariantAddAction.vadd_left u ⟨a, b, e⟩).symm
    (IsEquivariantAddAction.vadd_right u ⟨a, b, e⟩).symm ?_
  exact homOfEq_heq _ _ _

/-- Translating an arrow by `0` recovers the original arrow after casting endpoints. -/
theorem vaddHom_zero {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {a b : V} (e : a ⟶ b) :
    homOfEq (vaddHom (0 : L) e) (zero_vadd L a) (zero_vadd L b) = e := by
  have h : (⟨(0 : L) +ᵥ a, (0 : L) +ᵥ b, vaddHom (0 : L) e⟩ : Total V) = ⟨a, b, e⟩ := by
    rw [total_mk_vaddHom, zero_vadd]
  have hheq : vaddHom (0 : L) e ≍ e := (Total.mk.inj h).2.2
  exact eq_of_heq ((homOfEq_heq (zero_vadd L a) (zero_vadd L b) (vaddHom (0 : L) e)).trans hheq)

/-- Translating an arrow by `u + v` matches translating by `v` and then by `u`. -/
theorem vaddHom_add {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u v : L) {a b : V} (e : a ⟶ b) :
    homOfEq (vaddHom (u + v) e) (add_vadd u v a) (add_vadd u v b) =
      vaddHom u (vaddHom v e) := by
  have h : (⟨(u + v) +ᵥ a, (u + v) +ᵥ b, vaddHom (u + v) e⟩ : Total V) =
      ⟨u +ᵥ (v +ᵥ a), u +ᵥ (v +ᵥ b), vaddHom u (vaddHom v e)⟩ := by
    rw [total_mk_vaddHom, total_mk_vaddHom, total_mk_vaddHom, add_vadd]
  have hheq : vaddHom (u + v) e ≍ vaddHom u (vaddHom v e) := (Total.mk.inj h).2.2
  exact eq_of_heq ((homOfEq_heq (add_vadd u v a) (add_vadd u v b) _).trans hheq)

/-- The translation prefunctor `(u +ᵥ ·) : V ⥤q V` associated to `u : L`. -/
@[expose] def vaddPrefunctor {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) : V ⥤q V where
  obj x := u +ᵥ x
  map e := vaddHom u e

/-- On vertices, `vaddPrefunctor u` acts by `u +ᵥ ·`. -/
@[simp] theorem vaddPrefunctor_obj {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) (x : V) : (vaddPrefunctor u).obj x = u +ᵥ x := rfl

/-- On arrows, `vaddPrefunctor u` acts by `vaddHom u`. -/
@[simp] theorem vaddPrefunctor_map {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) {a b : V} (e : a ⟶ b) : (vaddPrefunctor u).map e = vaddHom u e := rfl

/-- On total arrows, `vaddPrefunctor u` acts as `u +ᵥ ·`. -/
@[simp] theorem mapTotal_vaddPrefunctor {L : Type uL} {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) (e : Total V) : (vaddPrefunctor (V := V) u).mapTotal e = u +ᵥ e := by
  cases e; simp [_root_.Prefunctor.mapTotal]

/-- A positive weight `w : PosWeight V` is *invariant* under an `L`-action if every translated
total arrow `(u +ᵥ e).hom` has the same weight as `e.hom`. -/
@[expose] def IsWeightInvariant (L : Type uL) {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L (Total V)] (w : PosWeight V) : Prop :=
  ∀ (u : L) (e : Total V), w (u +ᵥ e).hom = w e.hom

/-- Defining equation for `PaperLib.Quiver.IsWeightInvariant`. -/
lemma isWeightInvariant_def (L : Type uL) {V : Type u} [AddMonoid L] [Quiver.{v} V]
    [AddAction L (Total V)] (w : PosWeight V) :
    IsWeightInvariant L w = ∀ (u : L) (e : Total V), w (u +ᵥ e).hom = w e.hom := rfl

/-- A weight `w` is `L`-invariant iff `w (u +ᵥ e).hom = w e.hom` for all `u` and `e`. -/
@[grind =] theorem isWeightInvariant_iff {L : Type uL} {V : Type u} [AddMonoid L]
    [Quiver.{v} V] [AddAction L (Total V)] {w : PosWeight V} :
    IsWeightInvariant L w ↔ ∀ (u : L) (e : Total V), w (u +ᵥ e).hom = w e.hom := Iff.rfl

/-- An invariant weight is preserved by `vaddHom u`. -/
theorem IsWeightInvariant.vaddHom {L : Type uL} {V : Type u} [AddMonoid L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {w : PosWeight V} (hw : IsWeightInvariant L w) (u : L) {a b : V} (e : a ⟶ b) :
    w (PaperLib.Quiver.vaddHom u e) = w e := by
  rw [PaperLib.Quiver.vaddHom, apply_homOfEq (fun {x y} f ↦ w f)]
  exact hw u ⟨a, b, e⟩

/-- An invariant weight preserves path weights under `vaddPrefunctor u`. -/
@[simp] theorem IsWeightInvariant.posWeight_vaddPrefunctor {L : Type uL} {V : Type u}
    [AddMonoid L] [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)]
    [IsEquivariantAddAction L V] {w : PosWeight V} (hw : IsWeightInvariant L w) (u : L)
    {a b : V} (p : _root_.Quiver.Path a b) :
    Path.posWeight w ((vaddPrefunctor u).mapPath p) = Path.posWeight w p := by
  rw [PaperLib.Prefunctor.posWeight_mapPath]
  congr 1 with x y e
  exact hw.vaddHom u e

/-- An invariant weight preserves directed weighted distances under `u +ᵥ ·`. -/
theorem IsWeightInvariant.dist_vadd {L : Type uL} {V : Type u} [AddGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {w : PosWeight V} (hw : IsWeightInvariant L w) (u : L) (x y : V) :
    dist w (u +ᵥ x) (u +ᵥ y) = dist w x y := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro d ⟨p, rfl⟩
    rw [← hw.posWeight_vaddPrefunctor u p]
    exact dist_le ((vaddPrefunctor u).mapPath p)
  · refine le_sInf ?_
    rintro d ⟨p, rfl⟩
    let q : _root_.Quiver.Path x y :=
      ((vaddPrefunctor (-u)).mapPath p).cast
        (by dsimp only [vaddPrefunctor_obj]; rw [neg_vadd_vadd])
        (by dsimp only [vaddPrefunctor_obj]; rw [neg_vadd_vadd])
    have hq : Path.posWeight w q = Path.posWeight w p := by
      dsimp only [q]
      rw [Path.posWeight_cast _ _ _ ((vaddPrefunctor (-u)).mapPath p),
        hw.posWeight_vaddPrefunctor]
    rw [← hq]
    exact dist_le q

end EquivariantAction

/-! ### 3. Quotient quivers and covering projections -/

section AddQuotient

/-- The quotient vertex type `V / L` of an additive group action on `V`. -/
@[ext]
structure AddQuotient (L : Type uL) (V : Type u) [AddGroup L] [AddAction L V] : Type u where
  /-- Construct a quotient vertex from an orbit class. -/
  of ::
  /-- The underlying orbit class in `AddAction.orbitRel.Quotient L V`. -/
  toQuotient : AddAction.orbitRel.Quotient L V

/-- Equivalence between `PaperLib.Quiver.AddQuotient L V` and `AddAction.orbitRel.Quotient L V`. -/
@[expose] def addQuotientEquiv (L : Type uL) (V : Type u) [AddGroup L] [AddAction L V] :
    AddQuotient L V ≃ AddAction.orbitRel.Quotient L V where
  toFun := AddQuotient.toQuotient
  invFun := AddQuotient.of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Image of `AddQuotient` under `addQuotientEquiv` is its underlying quotient class. -/
@[simp] theorem addQuotientEquiv_apply {L : Type uL} {V : Type u} [AddGroup L] [AddAction L V]
    (q : AddQuotient L V) : addQuotientEquiv L V q = q.toQuotient := rfl

/-- Inverse image of a quotient class under `addQuotientEquiv` is `AddQuotient.of`. -/
@[simp] theorem addQuotientEquiv_symm_apply {L : Type uL} {V : Type u} [AddGroup L]
    [AddAction L V] (q : AddAction.orbitRel.Quotient L V) :
    (addQuotientEquiv L V).symm q = AddQuotient.of q := rfl

/-- `PaperLib.Quiver.AddQuotient L V` is finite whenever the vertex orbit space is finite. -/
instance instFiniteAddQuotient {L : Type uL} {V : Type u} [AddGroup L] [AddAction L V]
    [Finite (AddAction.orbitRel.Quotient L V)] : Finite (AddQuotient L V) :=
  Finite.of_equiv (AddAction.orbitRel.Quotient L V) (addQuotientEquiv L V).symm

/-- Induced source vertex of an orbit class of total arrows. -/
@[expose] def AddQuotient.edgeLeft {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (e : AddAction.orbitRel.Quotient L (Total V)) : AddQuotient L V :=
  Quotient.liftOn e (fun f ↦ AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) f.left))
    fun f g ⟨u, hu⟩ ↦ congrArg AddQuotient.of <| Quotient.sound
      ⟨u, by rw [← hu, IsEquivariantAddAction.vadd_left]⟩

/-- Induced target vertex of an orbit class of total arrows. -/
@[expose] def AddQuotient.edgeRight {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (e : AddAction.orbitRel.Quotient L (Total V)) : AddQuotient L V :=
  Quotient.liftOn e (fun f ↦ AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) f.right))
    fun f g ⟨u, hu⟩ ↦ congrArg AddQuotient.of <| Quotient.sound
      ⟨u, by rw [← hu, IsEquivariantAddAction.vadd_right]⟩

/-- Source vertex of a quotient arrow class represented by `f : Total V`. -/
@[simp] theorem AddQuotient.edgeLeft_mk {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] (f : Total V) :
    AddQuotient.edgeLeft (Quotient.mk (AddAction.orbitRel L (Total V)) f) =
      AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) f.left) := rfl

/-- Target vertex of a quotient arrow class represented by `f : Total V`. -/
@[simp] theorem AddQuotient.edgeRight_mk {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] (f : Total V) :
    AddQuotient.edgeRight (Quotient.mk (AddAction.orbitRel L (Total V)) f) =
      AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) f.right) := rfl

/-- The quotient quiver structure on `PaperLib.Quiver.AddQuotient L V`. -/
instance instQuiverAddQuotient {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] :
    Quiver.{max u v} (AddQuotient L V) where
  Hom q₁ q₂ :=
    {e : AddAction.orbitRel.Quotient L (Total V) //
      AddQuotient.edgeLeft e = q₁ ∧ AddQuotient.edgeRight e = q₂}

/-- Canonical equivalence between total arrows of `PaperLib.Quiver.AddQuotient L V` and
`L`-orbits of total arrows of `V`. -/
@[expose] def totalAddQuotientEquiv (L : Type uL) (V : Type u) [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] :
    Total (AddQuotient L V) ≃ AddAction.orbitRel.Quotient L (Total V) where
  toFun e := e.hom.1
  invFun e := ⟨AddQuotient.edgeLeft e, AddQuotient.edgeRight e, ⟨e, rfl, rfl⟩⟩
  left_inv := fun ⟨_, _, ⟨e, h₁, h₂⟩⟩ ↦ by subst h₁ h₂; rfl
  right_inv _ := rfl

/-- Applying `totalAddQuotientEquiv` extracts the underlying total-arrow orbit class. -/
@[simp] theorem totalAddQuotientEquiv_apply {L : Type uL} {V : Type u} [AddGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (e : Total (AddQuotient L V)) : totalAddQuotientEquiv L V e = e.hom.1 := rfl

/-- Inverse of `totalAddQuotientEquiv` constructs a total arrow in `AddQuotient L V`. -/
@[simp] theorem totalAddQuotientEquiv_symm_apply {L : Type uL} {V : Type u} [AddGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (e : AddAction.orbitRel.Quotient L (Total V)) :
    (totalAddQuotientEquiv L V).symm e =
      ⟨AddQuotient.edgeLeft e, AddQuotient.edgeRight e, ⟨e, rfl, rfl⟩⟩ := rfl

/-- `Quiver.Total (PaperLib.Quiver.AddQuotient L V)` is finite whenever total-arrow orbits are
finite. -/
instance instFiniteTotalAddQuotient {L : Type uL} {V : Type u} [AddGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    [Finite (AddAction.orbitRel.Quotient L (Total V))] :
    Finite (Total (AddQuotient L V)) :=
  Finite.of_equiv (AddAction.orbitRel.Quotient L (Total V)) (totalAddQuotientEquiv L V).symm

/-- The canonical quotient prefunctor `V ⥤q PaperLib.Quiver.AddQuotient L V`. -/
@[expose] def quotientPrefunctor (L : Type uL) (V : Type u) [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] :
    V ⥤q AddQuotient L V where
  obj x := AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) x)
  map {a b} e := ⟨Quotient.mk (AddAction.orbitRel L (Total V)) ⟨a, b, e⟩, rfl, rfl⟩

/-- `quotientPrefunctor` sends `x` to its orbit class. -/
@[simp] theorem quotientPrefunctor_obj {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] (x : V) :
    (quotientPrefunctor L V).obj x =
      AddQuotient.of (Quotient.mk (AddAction.orbitRel L V) x) := rfl

/-- `quotientPrefunctor` sends `e : a ⟶ b` to its total-arrow orbit class. -/
@[simp] theorem quotientPrefunctor_map_val {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {a b : V} (e : a ⟶ b) :
    ((quotientPrefunctor L V).map e).1 =
      Quotient.mk (AddAction.orbitRel L (Total V)) ⟨a, b, e⟩ := rfl

/-- The quotient projection `quotientPrefunctor` is surjective on vertices. -/
theorem quotientPrefunctor_obj_surjective (L : Type uL) (V : Type u) [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] :
    Function.Surjective (quotientPrefunctor L V).obj := fun ⟨q⟩ ↦
  Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- Translating a vertex by `u : L` preserves its image under `quotientPrefunctor`. -/
theorem quotientPrefunctor_obj_vadd {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) (x : V) :
    (quotientPrefunctor L V).obj (u +ᵥ x) = (quotientPrefunctor L V).obj x :=
  congrArg AddQuotient.of <| Quotient.sound ⟨u, rfl⟩

/-- Two vertices lie in the same `quotientPrefunctor` fiber iff one is an `L`-translate of the
other. -/
theorem quotientPrefunctor_obj_eq_iff {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V] {x y : V} :
    (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y ↔ ∃ u : L, u +ᵥ x = y := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Quotient.exact (congrArg AddQuotient.toQuotient h)
    exact ⟨-u, neg_vadd_eq_iff.mpr hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact (quotientPrefunctor_obj_vadd u x).symm

/-- Pushing a translated total arrow along `quotientPrefunctor` leaves it unchanged. -/
@[simp] theorem mapTotal_quotientPrefunctor_vadd {L : Type uL} {V : Type u} [AddGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (u : L) (e : Total V) :
    (quotientPrefunctor L V).mapTotal (u +ᵥ e) = (quotientPrefunctor L V).mapTotal e := by
  apply totalAddQuotientEquiv L V |>.injective
  simp only [totalAddQuotientEquiv_apply, _root_.Prefunctor.mapTotal_hom,
    quotientPrefunctor_map_val]
  exact Quotient.sound ⟨u, rfl⟩

/-- An `L`-invariant positive weight `w` on `V` descends to a positive weight
`quotientWeight w hw` on `AddQuotient L V`. -/
@[expose] def quotientWeight {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (w : PosWeight V) (hw : IsWeightInvariant L w) : PosWeight (AddQuotient L V) :=
  fun _ _ e ↦ Quotient.liftOn e.1 (fun f ↦ w f.hom) fun f g ⟨u, hu⟩ ↦ by
    rw [← hu, hw u g]

/-- On an image arrow, `quotientWeight` agrees with `w`. -/
@[simp] theorem quotientWeight_map {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (w : PosWeight V) (hw : IsWeightInvariant L w) {a b : V} (e : a ⟶ b) :
    quotientWeight w hw ((quotientPrefunctor L V).map e) = w e := rfl

/-- Pushing a path along `quotientPrefunctor` preserves `posWeight`. -/
@[simp] theorem posWeight_mapPath {L : Type uL} {V : Type u} [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (w : PosWeight V) (hw : IsWeightInvariant L w) {a b : V} (p : _root_.Quiver.Path a b) :
    Path.posWeight (quotientWeight w hw) ((quotientPrefunctor L V).mapPath p) =
      Path.posWeight w p := by
  rw [PaperLib.Prefunctor.posWeight_mapPath]
  congr 1

/-- **Quotient covering theorem**: whenever `L` acts freely on vertices (`IsCancelVAdd L V`) and
equivariantly on total arrows, `PaperLib.Quiver.quotientPrefunctor L V` is a quiver covering. -/
theorem quotientPrefunctor_isCovering (L : Type uL) (V : Type u) [AddGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    [IsCancelVAdd L V] : (quotientPrefunctor L V).IsCovering := by
  refine ⟨fun u ↦ ⟨fun ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ h ↦ ?_, fun ⟨q, ebar⟩ ↦ ?_⟩,
    fun v ↦ ⟨fun ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ h ↦ ?_, fun ⟨q, ebar⟩ ↦ ?_⟩⟩
  · have hq : Quotient.mk (AddAction.orbitRel L (Total V)) ⟨u, b₁, e₁⟩ =
        Quotient.mk (AddAction.orbitRel L (Total V)) ⟨u, b₂, e₂⟩ :=
      congrArg (fun s : Star ((quotientPrefunctor L V).obj u) ↦ s.2.1) h
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hg_left : g +ᵥ u = u := by
      have := congrArg Total.left hg
      simpa using this
    obtain rfl : g = 0 := IsCancelVAdd.eq_zero_of_vadd hg_left
    dsimp only at hg
    rw [zero_vadd] at hg
    obtain ⟨_, hb, he⟩ := Total.mk.inj hg
    subst hb
    rw [eq_of_heq he]
  · obtain ⟨e_val, hleft, hright⟩ := ebar
    induction e_val using Quotient.inductionOn with | h f =>
    obtain ⟨g, hg⟩ := (quotientPrefunctor_obj_eq_iff (L := L) (V := V)).mp hleft
    let f' : Total V := g +ᵥ f
    have hf'_left : f'.left = u := by simp [f', hg]
    let e' : u ⟶ f'.right := homOfEq f'.hom hf'_left rfl
    refine ⟨⟨f'.right, e'⟩, ?_⟩
    have hq' : (quotientPrefunctor L V).obj f'.right = q := by
      rw [← hright]; exact congrArg AddQuotient.of (Quotient.sound ⟨g, by simp [f']⟩)
    obtain rfl : q = (quotientPrefunctor L V).obj f'.right := hq'.symm
    dsimp only [_root_.Prefunctor.star]
    refine congrArg (Sigma.mk ((quotientPrefunctor L V).obj f'.right)) (Subtype.ext ?_)
    simp only [quotientPrefunctor_map_val]
    exact Quotient.sound ⟨g, Total.ext hf'_left rfl (homOfEq_heq hf'_left rfl f'.hom).symm⟩
  · have hq : Quotient.mk (AddAction.orbitRel L (Total V)) ⟨a₁, v, e₁⟩ =
        Quotient.mk (AddAction.orbitRel L (Total V)) ⟨a₂, v, e₂⟩ :=
      congrArg (fun s : Costar ((quotientPrefunctor L V).obj v) ↦ s.2.1) h
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hg_right : g +ᵥ v = v := by
      have := congrArg Total.right hg
      simpa using this
    obtain rfl : g = 0 := IsCancelVAdd.eq_zero_of_vadd hg_right
    dsimp only at hg
    rw [zero_vadd] at hg
    obtain ⟨ha, _, he⟩ := Total.mk.inj hg
    subst ha
    rw [eq_of_heq he]
  · obtain ⟨e_val, hleft, hright⟩ := ebar
    induction e_val using Quotient.inductionOn with | h f =>
    obtain ⟨g, hg⟩ := (quotientPrefunctor_obj_eq_iff (L := L) (V := V)).mp hright
    let f' : Total V := g +ᵥ f
    have hf'_right : f'.right = v := by simp [f', hg]
    let e' : f'.left ⟶ v := homOfEq f'.hom rfl hf'_right
    refine ⟨⟨f'.left, e'⟩, ?_⟩
    have hq' : (quotientPrefunctor L V).obj f'.left = q := by
      rw [← hleft]; exact congrArg AddQuotient.of (Quotient.sound ⟨g, by simp [f']⟩)
    obtain rfl : q = (quotientPrefunctor L V).obj f'.left := hq'.symm
    dsimp only [_root_.Prefunctor.costar]
    refine congrArg (Sigma.mk ((quotientPrefunctor L V).obj f'.left)) (Subtype.ext ?_)
    simp only [quotientPrefunctor_map_val]
    exact Quotient.sound ⟨g, Total.ext rfl hf'_right (homOfEq_heq rfl hf'_right f'.hom).symm⟩

end AddQuotient

/-! ### 4. Periodic quivers, metric-ball finiteness, and the translation homomorphism -/

section Periodic

/-- A quiver `V` with positive arrow weight `w` and an additive `L`-action is *periodic* if
`L` is a finitely generated torsion-free abelian group acting equivariantly, weight-invariantly,
freely on vertices and total arrows, and with finite vertex and arrow quotients. Note that this
allows rank `0` as well as positive ranks. -/
class IsPeriodic (L : Type uL) (V : Type u) [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] (w : PosWeight V) : Prop extends
    IsEquivariantAddAction L V where
  /-- Arrow weights are preserved by `L`-translation. -/
  isWeightInvariant : IsWeightInvariant L w
  /-- The `L`-action on vertices is free (cancellative). -/
  isCancelVAdd_vertex : IsCancelVAdd L V
  /-- The `L`-action on total arrows is free (cancellative). -/
  isCancelVAdd_total : IsCancelVAdd L (Total V)
  /-- The vertex quotient `V / L` is finite. -/
  finite_quotient_vertex : Finite (AddAction.orbitRel.Quotient L V)
  /-- The total-arrow quotient `Total V / L` is finite. -/
  finite_quotient_total : Finite (AddAction.orbitRel.Quotient L (Total V))
  /-- The translation group `L` is finitely generated. -/
  addGroup_fg : AddGroup.FG L
  /-- The translation group `L` is torsion-free. -/
  isAddTorsionFree : IsAddTorsionFree L

/-- In any row-finite quiver (`∀ x, Finite (Star x)`), there are only finitely many paths of
length at most `n` starting at a fixed vertex `x₀`. -/
theorem finite_pathStar_length_le {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Star x)]
    (n : ℕ) (x₀ : V) : Finite {s : PathStar x₀ // s.2.length ≤ n} := by
  induction n generalizing x₀ with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨fun ⟨⟨y₁, p₁⟩, hp₁⟩ ⟨⟨y₂, p₂⟩, hp₂⟩ ↦ ?_⟩
    obtain rfl : x₀ = y₁ := p₁.eq_of_length_zero (Nat.eq_zero_of_le_zero hp₁)
    obtain rfl : x₀ = y₂ := p₂.eq_of_length_zero (Nat.eq_zero_of_le_zero hp₂)
    obtain rfl : p₁ = _root_.Quiver.Path.nil :=
      p₁.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero hp₁)
    obtain rfl : p₂ = _root_.Quiver.Path.nil :=
      p₂.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero hp₂)
    rfl
  | succ n ih =>
    have (e : Star x₀) := ih e.1
    refine Finite.of_surjective
      (α := Unit ⊕ Σ e : Star x₀, {s : PathStar e.1 // s.2.length ≤ n})
      (Sum.elim (fun _ ↦ ⟨⟨x₀, _root_.Quiver.Path.nil⟩, Nat.zero_le _⟩)
        fun ⟨⟨c, e⟩, ⟨⟨y, p'⟩, hp'⟩⟩ ↦
          ⟨⟨y, e.toPath.comp p'⟩, by
            change (e.toPath.comp p').length ≤ n + 1
            change p'.length ≤ n at hp'
            rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath]
            omega⟩)
      ?_
    rintro ⟨⟨y, p⟩, hp⟩
    by_cases hlen : p.length = 0
    · obtain rfl : x₀ = y := p.eq_of_length_zero hlen
      obtain rfl : p = _root_.Quiver.Path.nil := p.eq_nil_of_length_zero hlen
      exact ⟨.inl (), rfl⟩
    · obtain ⟨c, e, p', hp_eq, _⟩ := (_root_.Quiver.Path.length_ne_zero_iff_eq_comp p).mp hlen
      subst hp_eq
      exact ⟨.inr ⟨⟨c, e⟩, ⟨⟨y, p'⟩, by
        change p'.length ≤ n
        change (e.toPath.comp p').length ≤ n + 1 at hp
        rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath] at hp
        omega⟩⟩, rfl⟩

/-- **Metric-ball finiteness for row-finite weighted quivers**: if every vertex has finite
outgoing star, every closed `PaperLib.Quiver.dist`-ball of finite radius `n` is finite. -/
theorem finite_metricBall {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Star x)]
    (w : PosWeight V) (x₀ : V) (n : ℕ) :
    {y : V | dist w x₀ y ≤ (n : ℕ∞)}.Finite := by
  have := finite_pathStar_length_le (V := V) n x₀
  refine (Set.finite_range fun s : {s : PathStar x₀ // s.2.length ≤ n} ↦ s.1.1).subset ?_
  intro y hy
  obtain ⟨p, hp⟩ := dist_le_iff.mp hy
  exact ⟨⟨⟨y, p⟩, (Path.length_le_posWeight w p).trans hp⟩, rfl⟩

end Periodic

end PaperLib.Quiver

namespace PaperLib.Quiver.IsPeriodic

open _root_.Quiver

/-- The translation group `L` of a periodic quiver is isomorphic to `Fin n → ℤ` for some
`n : ℕ` (allowing `n = 0`). -/
theorem exists_addEquiv_fin_int {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w] :
    ∃ n : ℕ, Nonempty (L ≃+ (Fin n → ℤ)) := by
  have : AddGroup.FG L := hp.addGroup_fg
  have : IsAddTorsionFree L := hp.isAddTorsionFree
  obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp (AddGroup.fg_iff_mul_fg.mp ‹AddGroup.FG L›)
  obtain ⟨n, _, ⟨e⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hs
  exact ⟨n, ⟨AddEquiv.toMultiplicative.symm e⟩⟩

/-- In a periodic quiver, `quotientPrefunctor L V` is a quiver covering. -/
theorem quotientPrefunctor_isCovering {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w] :
    (quotientPrefunctor L V).IsCovering := by
  have : IsCancelVAdd L V := hp.isCancelVAdd_vertex
  exact PaperLib.Quiver.quotientPrefunctor_isCovering L V

/-- Every vertex of a periodic quiver has finite outgoing star `Quiver.Star x`. -/
theorem finite_star {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w]
    (x : V) : Finite (Star x) := by
  have : Finite (AddAction.orbitRel.Quotient L (Total V)) := hp.finite_quotient_total
  have hcov := quotientPrefunctor_isCovering (L := L) (V := V) (w := w)
  have hStarQ : Finite (Star ((quotientPrefunctor L V).obj x)) :=
    Finite.of_injective (fun s : Star ((quotientPrefunctor L V).obj x) ↦
        (⟨(quotientPrefunctor L V).obj x, s.1, s.2⟩ : Total (AddQuotient L V)))
      fun s₁ s₂ h ↦ by
        rcases s₁ with ⟨b₁, e₁⟩
        rcases s₂ with ⟨b₂, e₂⟩
        obtain ⟨_, hb, he⟩ := Total.mk.inj h
        dsimp only at hb he
        subst hb
        cases eq_of_heq he
        rfl
  exact Finite.of_equiv _ (Equiv.ofBijective _ (hcov.star_bijective x)).symm

/-- Every vertex of a periodic quiver has finite incoming costar `Quiver.Costar x`. -/
theorem finite_costar {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w]
    (x : V) : Finite (Costar x) := by
  have : Finite (AddAction.orbitRel.Quotient L (Total V)) := hp.finite_quotient_total
  have hcov := quotientPrefunctor_isCovering (L := L) (V := V) (w := w)
  have hCostarQ : Finite (Costar ((quotientPrefunctor L V).obj x)) :=
    Finite.of_injective (fun s : Costar ((quotientPrefunctor L V).obj x) ↦
        (⟨s.1, (quotientPrefunctor L V).obj x, s.2⟩ : Total (AddQuotient L V)))
      fun s₁ s₂ h ↦ by
        rcases s₁ with ⟨a₁, e₁⟩
        rcases s₂ with ⟨a₂, e₂⟩
        obtain ⟨ha, _, he⟩ := Total.mk.inj h
        dsimp only at ha he
        subst ha
        cases eq_of_heq he
        rfl
  exact Finite.of_equiv _ (Equiv.ofBijective _ (hcov.costar_bijective x)).symm

/-- Every closed `PaperLib.Quiver.dist`-ball of finite radius `n` in a periodic quiver is
finite. -/
theorem finite_metricBall {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w]
    (x₀ : V) (n : ℕ) : {y : V | dist w x₀ y ≤ (n : ℕ∞)}.Finite := by
  have (x : V) : Finite (Star x) := finite_star (L := L) (w := w) x
  exact PaperLib.Quiver.finite_metricBall w x₀ n

section OrbitDiff

variable {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
  [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w]

/-- The unique translation element `u : L` satisfying `u +ᵥ x = y` when `x` and `y` lie in the
same `L`-orbit. -/
noncomputable def orbitDiff {x y : V}
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) : L :=
  Classical.choose ((quotientPrefunctor_obj_eq_iff (L := L) (V := V)).mp h)

/-- Translating `x` by `orbitDiff h` yields `y`. -/
@[simp] theorem orbitDiff_vadd {x y : V}
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    orbitDiff (w := w) h +ᵥ x = y :=
  Classical.choose_spec ((quotientPrefunctor_obj_eq_iff (L := L) (V := V)).mp h)

/-- Uniqueness characterization of `orbitDiff`. -/
theorem orbitDiff_eq_iff {x y : V}
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) {u : L} :
    orbitDiff (w := w) h = u ↔ u +ᵥ x = y := by
  have : IsCancelVAdd L V := hp.isCancelVAdd_vertex
  refine ⟨fun hu ↦ hu ▸ orbitDiff_vadd (w := w) h, fun hu ↦ ?_⟩
  exact IsCancelVAdd.right_cancel (orbitDiff (w := w) h) u x
    ((orbitDiff_vadd (w := w) h).trans hu.symm)

/-- Self-orbit difference vanishes. -/
@[simp] theorem orbitDiff_self (x : V) :
    orbitDiff (w := w) (rfl : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj x) =
      0 :=
  (orbitDiff_eq_iff (w := w) rfl).mpr (zero_vadd L x)

/-- Reversing an orbit equality negates `orbitDiff`. -/
theorem orbitDiff_symm {x y : V}
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    orbitDiff (w := w) h.symm = -orbitDiff (w := w) h :=
  (orbitDiff_eq_iff (w := w) h.symm).mpr (neg_vadd_eq_iff.mpr (orbitDiff_vadd (w := w) h).symm)

/-- Transitivity of orbit equalities adds `orbitDiff`. -/
theorem orbitDiff_trans {x y z : V}
    (h₁ : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y)
    (h₂ : (quotientPrefunctor L V).obj y = (quotientPrefunctor L V).obj z) :
    orbitDiff (w := w) (h₁.trans h₂) = orbitDiff (w := w) h₁ + orbitDiff (w := w) h₂ :=
  (orbitDiff_eq_iff (w := w) (h₁.trans h₂)).mpr <| by
    rw [add_comm, add_vadd, orbitDiff_vadd (w := w) h₁, orbitDiff_vadd (w := w) h₂]

/-- Orbit difference from `u +ᵥ x` to `x` equals `-u`. -/
@[simp] theorem orbitDiff_vadd_left (u : L) (x : V) :
    orbitDiff (w := w) (quotientPrefunctor_obj_vadd (V := V) u x) = -u :=
  (orbitDiff_eq_iff (w := w) _).mpr (neg_vadd_vadd u x)

/-- Orbit difference from `x` to `u +ᵥ x` equals `u`. -/
@[simp] theorem orbitDiff_vadd_right (u : L) (x : V) :
    orbitDiff (w := w) (quotientPrefunctor_obj_vadd (V := V) u x).symm = u :=
  (orbitDiff_eq_iff (w := w) _).mpr rfl

/-- Orbit difference is invariant under simultaneous `L`-translation (since `L` is abelian). -/
theorem orbitDiff_vadd_eq (u : L) {x y : V}
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    orbitDiff (w := w) (by simpa [quotientPrefunctor_obj_vadd] using h :
      (quotientPrefunctor L V).obj (u +ᵥ x) = (quotientPrefunctor L V).obj (u +ᵥ y)) =
      orbitDiff (w := w) h :=
  (orbitDiff_eq_iff (w := w) _).mpr <| by
    rw [← add_vadd, add_comm (orbitDiff (w := w) h) u, add_vadd, orbitDiff_vadd (w := w) h]

end OrbitDiff

section ChainTranslationHom

private noncomputable def sectionRep {L : Type uL} {V : Type u} [AddCommGroup L]
    [AddAction L V] (q : AddQuotient L V) : V :=
  q.toQuotient.out

private lemma quotientPrefunctor_sectionRep {L : Type uL} {V : Type u} [AddCommGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    (q : AddQuotient L V) : (quotientPrefunctor L V).obj (sectionRep (L := L) q) = q := by
  cases q with | of q₀ =>
  exact congrArg AddQuotient.of (Quotient.out_eq q₀)

private lemma exists_unique_total_lift {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (x₀ : V) (e : Total (AddQuotient L V))
    (hx₀ : (quotientPrefunctor L V).obj x₀ = e.left) :
    ∃! f : Total V, f.left = x₀ ∧ (quotientPrefunctor L V).mapTotal f = e := by
  have hcov := quotientPrefunctor_isCovering (L := L) (V := V) (w := w)
  rcases e with ⟨q₁, q₂, ebar⟩
  dsimp only at hx₀
  subst hx₀
  obtain ⟨⟨y, g⟩, hg⟩ := (hcov.star_bijective x₀).surjective ⟨q₂, ebar⟩
  refine ⟨⟨x₀, y, g⟩, ⟨rfl, ?_⟩, ?_⟩
  · have hq₂ : (quotientPrefunctor L V).obj y = q₂ := congrArg Sigma.fst hg
    obtain rfl : q₂ = (quotientPrefunctor L V).obj y := hq₂.symm
    refine Total.ext rfl rfl ?_
    have hval : ((quotientPrefunctor L V).map g).1 = ebar.1 :=
      congrArg (fun s : Star ((quotientPrefunctor L V).obj x₀) ↦ s.2.1) hg
    exact heq_of_eq (Subtype.ext hval)
  · rintro ⟨a, b, f⟩ ⟨rfl, hmap⟩
    have hstar : (quotientPrefunctor L V).star a ⟨b, f⟩ =
        (quotientPrefunctor L V).star a ⟨y, g⟩ := by
      have hr : (quotientPrefunctor L V).obj b = (quotientPrefunctor L V).obj y :=
        (congrArg Total.right hmap).trans (congrArg Sigma.fst hg).symm
      dsimp only [_root_.Prefunctor.star]
      refine Sigma.ext hr ?_
      have hv1 : ((quotientPrefunctor L V).map f).1 = ebar.1 :=
        congrArg (fun t : Total (AddQuotient L V) ↦ t.hom.1) hmap
      have hv2 : ((quotientPrefunctor L V).map g).1 = ebar.1 :=
        congrArg (fun s : Star ((quotientPrefunctor L V).obj a) ↦ s.2.1) hg
      exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hr])).mpr (hv1.trans hv2.symm)
    obtain ⟨rfl, hf⟩ := Sigma.mk.inj ((hcov.star_bijective a).injective hstar)
    rw [eq_of_heq hf]

private noncomputable def liftEdge {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (e : Total (AddQuotient L V)) : Total V :=
  Classical.choose
    (exists_unique_total_lift (w := w) (sectionRep (L := L) e.left) e
      (quotientPrefunctor_sectionRep (L := L) e.left)).exists

private lemma liftEdge_left {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (e : Total (AddQuotient L V)) :
    (liftEdge (w := w) e).left = sectionRep (L := L) e.left :=
  (Classical.choose_spec
    (exists_unique_total_lift (w := w) (sectionRep (L := L) e.left) e
      (quotientPrefunctor_sectionRep (L := L) e.left)).exists).1

private lemma mapTotal_liftEdge {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (e : Total (AddQuotient L V)) :
    (quotientPrefunctor L V).mapTotal (liftEdge (w := w) e) = e :=
  (Classical.choose_spec
    (exists_unique_total_lift (w := w) (sectionRep (L := L) e.left) e
      (quotientPrefunctor_sectionRep (L := L) e.left)).exists).2

private lemma liftEdge_unique {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    {e : Total (AddQuotient L V)} {f : Total V}
    (hf_left : f.left = sectionRep (L := L) e.left)
    (hf_map : (quotientPrefunctor L V).mapTotal f = e) :
    f = liftEdge (w := w) e :=
  (exists_unique_total_lift (w := w) (sectionRep (L := L) e.left) e
    (quotientPrefunctor_sectionRep (L := L) e.left)).unique ⟨hf_left, hf_map⟩
      ⟨liftEdge_left (w := w) e, mapTotal_liftEdge (w := w) e⟩

private noncomputable def edgeDefect {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (e : Total (AddQuotient L V)) : L :=
  orbitDiff (w := w) <|
    (quotientPrefunctor_sectionRep (L := L) e.right).trans
      (congrArg Total.right (mapTotal_liftEdge (w := w) e)).symm

private lemma edgeDefect_mapTotal {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (f : Total V) :
    edgeDefect (w := w) ((quotientPrefunctor L V).mapTotal f) =
      orbitDiff (w := w)
          (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj f.right)) -
        orbitDiff (w := w)
          (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj f.left)) := by
  let gx := orbitDiff (w := w)
    (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj f.left))
  let gy := orbitDiff (w := w)
    (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj f.right))
  have hgx : gx +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj f.left) = f.left :=
    orbitDiff_vadd (w := w) _
  have hgy : gy +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj f.right) = f.right :=
    orbitDiff_vadd (w := w) _
  have hleft : ((-gx) +ᵥ f).left =
      sectionRep (L := L) ((quotientPrefunctor L V).mapTotal f).left := by
    rw [IsEquivariantAddAction.vadd_left, _root_.Prefunctor.mapTotal_left]
    conv_lhs => rw [← hgx, neg_vadd_vadd]
  have hmap : (quotientPrefunctor L V).mapTotal ((-gx) +ᵥ f) =
      (quotientPrefunctor L V).mapTotal f :=
    mapTotal_quotientPrefunctor_vadd (-gx) f
  have hlift := liftEdge_unique (w := w) hleft hmap
  refine (orbitDiff_eq_iff (w := w) _).mpr ?_
  calc
    (gy - gx) +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).mapTotal f).right
      = (-gx + gy) +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj f.right) := by
          rw [sub_eq_add_neg, add_comm gy (-gx)]; rfl
    _ = (-gx) +ᵥ (gy +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj f.right)) := by
          rw [add_vadd]
    _ = (-gx) +ᵥ f.right := by rw [hgy]
    _ = ((-gx) +ᵥ f).right := (IsEquivariantAddAction.vadd_right (-gx) f).symm
    _ = (liftEdge (w := w) ((quotientPrefunctor L V).mapTotal f)).right := by rw [hlift]

private noncomputable def chainDefectHom {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w] :
    (Total (AddQuotient L V) →₀ ℤ) →+ L :=
  (Finsupp.linearCombination ℤ (edgeDefect (w := w))).toAddMonoidHom

private lemma chainDefectHom_single {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (e : Total (AddQuotient L V)) (c : ℤ) :
    chainDefectHom (w := w) (Finsupp.single e c) = c • edgeDefect (w := w) e := by
  simp [chainDefectHom]

private lemma chainDefectHom_symmPathChain {L : Type uL} {V : Type u} [AddCommGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    {a b : Symmetrify V} (p : _root_.Quiver.Path a b) :
    chainDefectHom (w := w) (symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p)) =
      orbitDiff (w := w)
          (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj (@id V b))) -
        orbitDiff (w := w)
          (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj (@id V a))) := by
  induction p with
  | nil => simp
  | @cons c d q e ih =>
    change chainDefectHom (w := w)
        (symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath q) +
          symmHomChain ((quotientPrefunctor L V).symmetrify.map e)) = _
    rw [map_add, ih]
    cases e with
    | inl f =>
      have hf : symmHomChain ((quotientPrefunctor L V).symmetrify.map (Sum.inl f)) =
          Finsupp.single ((quotientPrefunctor L V).mapTotal ⟨@id V c, @id V d, f⟩) 1 := rfl
      rw [hf, chainDefectHom_single, one_zsmul, edgeDefect_mapTotal (w := w) ⟨@id V c, @id V d, f⟩]
      abel
    | inr f =>
      have hf : symmHomChain ((quotientPrefunctor L V).symmetrify.map (Sum.inr f)) =
          -Finsupp.single ((quotientPrefunctor L V).mapTotal ⟨@id V d, @id V c, f⟩) 1 := rfl
      rw [hf, map_neg, chainDefectHom_single, one_zsmul,
        edgeDefect_mapTotal (w := w) ⟨@id V d, @id V c, f⟩]
      abel

/-- The canonical translation homomorphism `μ : cycleSpace (AddQuotient L V) →+ L` on the
integral cycle space of the quotient quiver. -/
noncomputable def chainTranslationHom {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w] :
    cycleSpace (AddQuotient L V) →+ L :=
  (chainDefectHom (w := w)).comp (cycleSpace (AddQuotient L V)).subtype.toAddMonoidHom

/-- The quotient projection of a symmetrized walk between two vertices in the same `L`-orbit
defines an element of `cycleSpace (AddQuotient L V)`. -/
theorem symmPathChain_quotient_mem_cycleSpace {L : Type uL} {V : Type u} [AddCommGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {x y : V} (p : _root_.Quiver.Path (Symmetrify.of.obj x) (Symmetrify.of.obj y))
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p) ∈
      cycleSpace (AddQuotient L V) := by
  rw [mem_cycleSpace_iff, boundaryMap_symmPathChain]
  change Finsupp.single ((quotientPrefunctor L V).obj y) 1 -
      Finsupp.single ((quotientPrefunctor L V).obj x) 1 = 0
  rw [h, sub_self]

/-- The quotient projection of a directed walk between two vertices in the same `L`-orbit
defines an element of `cycleSpace (AddQuotient L V)`. -/
theorem dirPathChain_quotient_mem_cycleSpace {L : Type uL} {V : Type u} [AddCommGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] [IsEquivariantAddAction L V]
    {x y : V} (p : _root_.Quiver.Path x y)
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    symmPathChain (Symmetrify.of.mapPath ((quotientPrefunctor L V).mapPath p)) ∈
      cycleSpace (AddQuotient L V) := by
  rw [mem_cycleSpace_iff, boundaryMap_symmPathChain]
  change Finsupp.single ((quotientPrefunctor L V).obj y) 1 -
      Finsupp.single ((quotientPrefunctor L V).obj x) 1 = 0
  rw [h, sub_self]

/-- Evaluation of `chainTranslationHom` on the quotient projection of any symmetrized walk
joining two vertices in the same `L`-orbit. -/
theorem chainTranslationHom_symmMapPath {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [hp : IsPeriodic L V w]
    {x y : V} (p : _root_.Quiver.Path (Symmetrify.of.obj x) (Symmetrify.of.obj y))
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    chainTranslationHom (w := w)
        ⟨symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p),
          symmPathChain_quotient_mem_cycleSpace p h⟩ =
      orbitDiff (w := w) h := by
  change chainDefectHom (w := w) (symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p)) = _
  rw [chainDefectHom_symmPathChain (w := w) p]
  refine ((orbitDiff_eq_iff (w := w) h).mpr ?_).symm
  let gx := orbitDiff (w := w)
    (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj x))
  let gy := orbitDiff (w := w)
    (quotientPrefunctor_sectionRep (L := L) ((quotientPrefunctor L V).obj y))
  have hgx : gx +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj x) = x :=
    orbitDiff_vadd (w := w) _
  have hgy : gy +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj y) = y :=
    orbitDiff_vadd (w := w) _
  have hrep : sectionRep (L := L) ((quotientPrefunctor L V).obj y) =
      sectionRep (L := L) ((quotientPrefunctor L V).obj x) := congrArg sectionRep h.symm
  calc
    (gy - gx) +ᵥ x = (gy - gx) +ᵥ (gx +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj x)) := by
      rw [hgx]
    _ = gy +ᵥ sectionRep (L := L) ((quotientPrefunctor L V).obj x) := by
      rw [← add_vadd, sub_add_cancel]
    _ = y := by rw [← hrep, hgy]

private lemma symmetrify_mapPath_of_mapPath {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂}
    [Quiver.{v₂} W] (F : V ⥤q W) {a b : V} (p : _root_.Quiver.Path a b) :
    F.symmetrify.mapPath (Symmetrify.of.mapPath p) = Symmetrify.of.mapPath (F.mapPath p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [_root_.Prefunctor.mapPath_cons, _root_.Prefunctor.mapPath_cons,
      _root_.Prefunctor.mapPath_cons, ih]
    rfl

/-- Evaluation of `chainTranslationHom` on the quotient projection of any directed walk
`p : Quiver.Path x y` with `quotientPrefunctor.obj x = quotientPrefunctor.obj y`. -/
theorem chainTranslationHom_mapPath {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
    [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    {x y : V} (p : _root_.Quiver.Path x y)
    (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y) :
    chainTranslationHom (w := w)
        ⟨symmPathChain (Symmetrify.of.mapPath ((quotientPrefunctor L V).mapPath p)),
          dirPathChain_quotient_mem_cycleSpace p h⟩ =
      orbitDiff (w := w) h := by
  have heq : symmPathChain (Symmetrify.of.mapPath ((quotientPrefunctor L V).mapPath p)) =
      symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath (Symmetrify.of.mapPath p)) :=
    congrArg symmPathChain (symmetrify_mapPath_of_mapPath (quotientPrefunctor L V) p).symm
  have hmem : (⟨symmPathChain (Symmetrify.of.mapPath ((quotientPrefunctor L V).mapPath p)),
        dirPathChain_quotient_mem_cycleSpace p h⟩ : cycleSpace (AddQuotient L V)) =
      ⟨symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath (Symmetrify.of.mapPath p)),
        symmPathChain_quotient_mem_cycleSpace (Symmetrify.of.mapPath p) h⟩ :=
    Subtype.ext heq
  rw [hmem, chainTranslationHom_symmMapPath (w := w) (Symmetrify.of.mapPath p) h]

private def symmReachSetoid (W : Type u) [Quiver.{v} W] : Setoid W where
  r a b := Nonempty (_root_.Quiver.Path (Symmetrify.of.obj a) (Symmetrify.of.obj b))
  iseqv := ⟨fun _ ↦ ⟨.nil⟩, fun ⟨p⟩ ↦ ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.comp q⟩⟩

private noncomputable def symmBase {W : Type u} [Quiver.{v} W] (a : W) : W :=
  (Quotient.mk (symmReachSetoid W) a).out

private lemma symmBase_eq_of_hom {W : Type u} [Quiver.{v} W] {a b : W} (e : a ⟶ b) :
    symmBase a = symmBase b := by
  dsimp [symmBase]
  exact congrArg Quotient.out (Quotient.sound ⟨(Symmetrify.of.map e).toPath⟩)

private noncomputable def symmTreePath {W : Type u} [Quiver.{v} W] (a : W) :
    _root_.Quiver.Path (Symmetrify.of.obj (symmBase a)) (Symmetrify.of.obj a) :=
  Classical.choice (Quotient.exact (Quotient.out_eq (Quotient.mk (symmReachSetoid W) a)))

private noncomputable def fundamentalWalk {W : Type u} [Quiver.{v} W] (e : Total W) :
    _root_.Quiver.Path (Symmetrify.of.obj (symmBase e.left))
      (Symmetrify.of.obj (symmBase e.left)) :=
  (symmTreePath e.left).comp
    ((Symmetrify.of.map e.hom).toPath.comp
      ((symmTreePath e.right).reverse.cast rfl
        (congrArg Symmetrify.of.obj (symmBase_eq_of_hom e.hom).symm)))

private lemma symmPathChain_cast {W : Type u} [Quiver.{v} W] {a a' b b' : Symmetrify W}
    (ha : a = a') (hb : b = b') (p : _root_.Quiver.Path a b) :
    symmPathChain (p.cast ha hb) = symmPathChain p := by
  subst ha hb; rfl

private lemma cycleSpace_eq_sum_fundamentalWalk {W : Type u} [Quiver.{v} W]
    (z : Total W →₀ ℤ) (hz : z ∈ cycleSpace W) :
    z = ∑ e ∈ z.support, z e • symmPathChain (fundamentalWalk e) := by
  let g : (W →₀ ℤ) →ₗ[ℤ] (Total W →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun a : W ↦ symmPathChain (symmTreePath a)
  have hfund : ∀ e : Total W,
      symmPathChain (fundamentalWalk e) =
        Finsupp.single e 1 - g (boundaryMap W (Finsupp.single e 1)) := fun e ↦ by
    simp only [fundamentalWalk, symmPathChain_comp, symmPathChain_toPath, symmPathChain_cast,
      symmPathChain_reverse, symmHomChain_inl, boundaryMap_single, map_sub, g,
      Finsupp.linearCombination_single, one_smul]
    abel
  have hz_sum : ∑ e ∈ z.support, z e • Finsupp.single e (1 : ℤ) = z := by
    conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  calc
    z = ∑ e ∈ z.support, z e • Finsupp.single e 1 := hz_sum.symm
    _ = ∑ e ∈ z.support, z e • Finsupp.single e 1 -
        g (boundaryMap W (∑ e ∈ z.support, z e • Finsupp.single e 1)) := by
      rw [hz_sum, mem_cycleSpace_iff.mp hz, map_zero, sub_zero]
    _ = ∑ e ∈ z.support, z e • (Finsupp.single e 1 - g (boundaryMap W (Finsupp.single e 1))) := by
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_zsmul, map_zsmul, smul_sub]
    _ = ∑ e ∈ z.support, z e • symmPathChain (fundamentalWalk e) :=
      Finset.sum_congr rfl fun e _ ↦ by rw [← hfund e]

/-- **Uniqueness of `chainTranslationHom`**: any additive group homomorphism
`ψ : cycleSpace (AddQuotient L V) →+ L` agreeing with `orbitDiff` on the quotient projections
of all symmetrized walks joining same-orbit vertices coincides with `chainTranslationHom`. -/
theorem eq_chainTranslationHom_of_forall_path {L : Type uL} {V : Type u} [AddCommGroup L]
    [Quiver.{v} V] [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]
    (ψ : cycleSpace (AddQuotient L V) →+ L)
    (hψ : ∀ {x y : V} (p : _root_.Quiver.Path (Symmetrify.of.obj x) (Symmetrify.of.obj y))
      (h : (quotientPrefunctor L V).obj x = (quotientPrefunctor L V).obj y),
      ψ ⟨symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p),
          symmPathChain_quotient_mem_cycleSpace p h⟩ = orbitDiff (w := w) h) :
    ψ = chainTranslationHom (w := w) := by
  ext ⟨z, hz⟩
  have hcov := (quotientPrefunctor_isCovering (L := L) (V := V) (w := w)).symmetrify
  have hdecomp := cycleSpace_eq_sum_fundamentalWalk z hz
  have hsub : (⟨z, hz⟩ : cycleSpace (AddQuotient L V)) =
      ∑ e ∈ z.support, z e •
        ⟨symmPathChain (fundamentalWalk e), symmPathChain_mem_cycleSpace (fundamentalWalk e)⟩ := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hdecomp
  rw [hsub, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_zsmul, map_zsmul]
  congr 1
  obtain ⟨x₀, hx₀⟩ := quotientPrefunctor_obj_surjective L V (symmBase e.left)
  let q_walk : _root_.Quiver.Path ((quotientPrefunctor L V).symmetrify.obj (Symmetrify.of.obj x₀))
      (Symmetrify.of.obj (symmBase e.left)) :=
    (fundamentalWalk e).cast (congrArg Symmetrify.of.obj hx₀.symm) rfl
  obtain ⟨⟨y', p⟩, hp⟩ := (hcov.pathStar_bijective (Symmetrify.of.obj x₀)).2 ⟨_, q_walk⟩
  have hy'_symm : (quotientPrefunctor L V).symmetrify.obj y' =
      Symmetrify.of.obj (symmBase e.left) :=
    congrArg Sigma.fst hp
  let y : V := y'
  let p' : _root_.Quiver.Path (Symmetrify.of.obj x₀) (Symmetrify.of.obj y) := p
  have hy' : (quotientPrefunctor L V).obj y = symmBase e.left := hy'_symm
  have hxy : (quotientPrefunctor L V).obj x₀ = (quotientPrefunctor L V).obj y :=
    hx₀.trans hy'.symm
  have hchain : symmPathChain (fundamentalWalk e) =
      symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p') := by
    have hq_eq : (quotientPrefunctor L V).symmetrify.mapPath p' ≍ q_walk := (Sigma.mk.inj hp).2
    have hp_cast :
        ((quotientPrefunctor L V).symmetrify.mapPath p').cast rfl hy'_symm = q_walk :=
      eq_of_heq ((_root_.Quiver.Path.cast_heq rfl hy'_symm _).trans hq_eq)
    have h1 : symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p') =
        symmPathChain q_walk :=
      (symmPathChain_cast (W := AddQuotient L V) rfl hy'_symm
        ((quotientPrefunctor L V).symmetrify.mapPath p')).symm.trans
        (congrArg symmPathChain hp_cast)
    have h2 : symmPathChain q_walk = symmPathChain (fundamentalWalk e) :=
      symmPathChain_cast (W := AddQuotient L V) (congrArg Symmetrify.of.obj hx₀.symm) rfl
        (fundamentalWalk e)
    exact (h1.trans h2).symm
  have hmem_eq :
      (⟨symmPathChain (fundamentalWalk e), symmPathChain_mem_cycleSpace (fundamentalWalk e)⟩ :
        cycleSpace (AddQuotient L V)) =
      ⟨symmPathChain ((quotientPrefunctor L V).symmetrify.mapPath p'),
        symmPathChain_quotient_mem_cycleSpace p' hxy⟩ := Subtype.ext hchain
  rw [hmem_eq, hψ p' hxy, chainTranslationHom_symmMapPath p' hxy]

end ChainTranslationHom

end PaperLib.Quiver.IsPeriodic
