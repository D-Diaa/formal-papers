module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock

import Mathlib.Data.Fintype.Prod

/-!
# Wang Tiles, Wang Shifts, Aperiodicity, and 2×2 Arc-Consistency Pruning

Develops Wang tiles over vertical (east/west) and horizontal (north/south) color alphabets `V`
and `H`, valid tilings `ℤ × ℤ → ι` and matching configurations `ℤ × ℤ → WangTile V H`, indexed
and protoset Wang shifts (`wangShift`, `wangProtosetShift`), finite-type domino and protoset
presentations, equivalences inducing topological conjugacies, `2 × 2` arc-consistency pruning,
aperiodic and minimal subshifts, and concrete witnesses under standard Lean axioms.

## Main definitions

* `PaperLib.SymbolicDynamics.FullShift.WangTile`, `WangTile.right`, `WangTile.top`,
  `WangTile.left`, `WangTile.bottom`, `WangTile.equivProd`, `WangTile.tupleEquiv`: two-alphabet
  Wang tiles with finiteness and Hausdorff/discrete topological instances.
* `PaperLib.SymbolicDynamics.FullShift.WangTile.IsTiling`,
  `PaperLib.SymbolicDynamics.FullShift.IsMatchingWangConfig`: edge-matching predicates for
  indexed tilings and tile configurations.
* `PaperLib.SymbolicDynamics.FullShift.wangShift`, `wangProtosetShift`,
  `wangProtosetShiftEquivWangShift`: indexed and protoset Wang shifts and their conjugacy.
* `PaperLib.SymbolicDynamics.FullShift.WangTile.horizDominoPattern`, `vertDominoPattern`,
  `horizMismatchPatterns`, `vertMismatchPatterns`: domino patterns and mismatch sets.
* `PaperLib.SymbolicDynamics.FullShift.WangTile.Equiv`, `WangTile.Equiv.toSubshiftEquiv`:
  tile-and-color bijections and induced `SubshiftEquiv` conjugacies.
* `PaperLib.SymbolicDynamics.FullShift.Block2x2`, `WangTile.valid2x2`, `WangTile.prune2x2Step`:
  `2 × 2` blocks, valid `2 × 2` blocks, and arc-consistency pruning step.
* `PaperLib.SymbolicDynamics.FullShift.IsAperiodicSubshift`, `IsAperiodicProtoset`,
  `IsMinimalSubshift`: shift freeness, aperiodic finite protosets, and minimal subshifts.
* `PaperLib.SymbolicDynamics.FullShift.checkerTiles`, `checkerConfig`, `checkerFlipEquiv`,
  `incompatibleOneTile`, `deadEndTwoTiles`, `translationTiles`: positive and negative witnesses.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.wangShift_hasWindow`, `wangShift_isOfFiniteType`,
  `wangProtosetShift_eq_inf_ofForbidden`, `wangProtosetShift_isOfFiniteType`: finite-window and
  subshift-of-finite-type characterizations for indexed and protoset Wang shifts.
* `PaperLib.SymbolicDynamics.FullShift.WangTile.Equiv.coe_toSubshiftEquiv_eq_slidingBlockCode`:
  realization of Wang-tile equivalences as `1`-block sliding-block conjugacies.
* `PaperLib.SymbolicDynamics.FullShift.block2x2_mem_iterate_prune2x2Step`,
  `wangShift_eq_bot_of_iterate_prune2x2Step_eq_empty`: preservation of realizable `2 × 2` blocks
  under iterated pruning and emptiness certificate.
* `PaperLib.SymbolicDynamics.FullShift.IsAperiodicSubshift.mono`, `not_isAperiodicProtoset_empty`,
  `isMinimalSubshift_iff_nonempty_forall`, `IsMinimalSubshift.eq_of_le`: monotonicity, emptiness,
  and minimality characterizations.

## References

* H. Wang, *Proving theorems by pattern recognition — II*, Bell System Tech. J. **40** (1961),
  1–41, doi:10.1002/j.1538-7305.1961.tb03975.x.
* R. Berger, *The undecidability of the domino problem*, Mem. Amer. Math. Soc. **66** (1966),
  doi:10.1090/memo/0066.
* R. M. Robinson, *Undecidability and nonperiodicity for tilings of the plane*, Invent. Math.
  **12** (1971), no. 3, 177–209, doi:10.1007/bf01418780.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, doi:10.1017/9781108899727.
* N. Pytheas Fogg, *Substitutions in Dynamics, Arithmetics and Combinatorics*, Lecture Notes in
  Math. **1794**, Springer, 2002, doi:10.1007/b13861.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer, 2010,
  doi:10.1007/978-3-642-14034-1.
* M. Baake and U. Grimm, *Aperiodic Order. Vol. 1: A Mathematical Invitation*, Cambridge
  University Press, 2013, doi:10.1017/cbo9781139025256.
* S. Labbé, *A self-similar aperiodic set of 19 Wang tiles*, Geom. Dedicata **201** (2019),
  81–109, doi:10.1007/s10711-018-0384-8.
* E. Jeandel and M. Rao, *An aperiodic set of 11 Wang tiles*, Adv. Comb. (2021),
  doi:10.19086/aic.18614.
* S. Labbé, *Substitutive structure of Jeandel–Rao aperiodic tilings*, Discrete Comput. Geom.
  **65** (2021), 800–855.

## Tags

symbolic dynamics, Wang tiles, Wang shift, subshift of finite type, aperiodic protoset,
minimal subshift, arc-consistency pruning
-/

public section

open Set _root_.SymbolicDynamics.FullShift

universe u v

namespace PaperLib.SymbolicDynamics.FullShift

/-! ### Wang tiles, equivalences, finiteness, and topology -/

/-- A **Wang tile** with vertical (east/west) edge colors in `V` and horizontal (north/south) edge
colors in `H`. -/
@[ext]
structure WangTile (V : Type u) (H : Type v) where
  /-- Color on the east (right) vertical edge. -/
  east : V
  /-- Color on the north (top) horizontal edge. -/
  north : H
  /-- Color on the west (left) vertical edge. -/
  west : V
  /-- Color on the south (bottom) horizontal edge. -/
  south : H
  deriving @[expose] DecidableEq

namespace WangTile

variable {V : Type u} {H : Type v}

/-- Alias for the east (right) vertical edge color of a Wang tile. -/
abbrev right (t : WangTile V H) : V := t.east

/-- Alias for the north (top) horizontal edge color of a Wang tile. -/
abbrev top (t : WangTile V H) : H := t.north

/-- Alias for the west (left) vertical edge color of a Wang tile. -/
abbrev left (t : WangTile V H) : V := t.west

/-- Alias for the south (bottom) horizontal edge color of a Wang tile. -/
abbrev bottom (t : WangTile V H) : H := t.south

/-- Equivalence identifying `WangTile V H` with the 4-tuple `(east, north, west, south)`. -/
@[expose]
def equivProd {V : Type u} {H : Type v} : WangTile V H ≃ V × H × V × H where
  toFun t := (t.east, t.north, t.west, t.south)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[grind =]
theorem equivProd_apply (t : WangTile V H) :
    equivProd t = (t.east, t.north, t.west, t.south) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : V × H × V × H) :
    (equivProd : WangTile V H ≃ V × H × V × H).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Equivalence identifying `WangTile V H` with `((right, top), (left, bottom))`. -/
@[expose]
def tupleEquiv (V : Type u) (H : Type v) : WangTile V H ≃ (V × H) × (V × H) where
  toFun t := ((t.east, t.north), (t.west, t.south))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

@[grind =]
theorem tupleEquiv_apply (t : WangTile V H) :
    tupleEquiv V H t = ((t.east, t.north), (t.west, t.south)) := rfl

@[simp, grind =]
theorem tupleEquiv_symm_apply (p : (V × H) × (V × H)) :
    (tupleEquiv V H).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := rfl

/-- Finite vertical and horizontal color sets yield a finite Wang tile type. -/
instance instFinite [Finite V] [Finite H] : Finite (WangTile V H) :=
  Finite.of_equiv _ (tupleEquiv V H).symm

/-- Finite color types yield a `Fintype` structure on `WangTile V H` via `tupleEquiv`. -/
instance instFintype [Fintype V] [Fintype H] : Fintype (WangTile V H) :=
  Fintype.ofEquiv _ (tupleEquiv V H).symm

/-- Inhabited vertical and horizontal color types yield an `Inhabited (WangTile V H)`. -/
instance instInhabited [Inhabited V] [Inhabited H] : Inhabited (WangTile V H) :=
  ⟨⟨default, default, default, default⟩⟩

/-- Product-induced topology on `WangTile V H` via `tupleEquiv`. -/
noncomputable instance instTopologicalSpace [TopologicalSpace V] [TopologicalSpace H] :
    TopologicalSpace (WangTile V H) :=
  TopologicalSpace.induced (tupleEquiv V H) inferInstance

/-- If `V` and `H` are Hausdorff, then `WangTile V H` is Hausdorff. -/
instance instT2Space [TopologicalSpace V] [TopologicalSpace H] [T2Space V] [T2Space H] :
    T2Space (WangTile V H) :=
  T2Space.of_injective_continuous (tupleEquiv V H).injective continuous_induced_dom

/-- If `V` and `H` carry the discrete topology, then `WangTile V H` is discrete. -/
instance instDiscreteTopology [TopologicalSpace V] [TopologicalSpace H]
    [DiscreteTopology V] [DiscreteTopology H] : DiscreteTopology (WangTile V H) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro t
  have hpre : tupleEquiv V H ⁻¹' {tupleEquiv V H t} = {t} := by
    ext s
    simp [WangTile.ext_iff, tupleEquiv_apply, and_assoc]
  rw [← hpre]
  exact isOpen_induced_iff.mpr ⟨{tupleEquiv V H t}, isOpen_discrete _, rfl⟩

/-- The `east` color projection on `WangTile V H` is continuous. -/
@[fun_prop]
theorem continuous_east [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.east : WangTile V H → V) :=
  continuous_fst.comp (continuous_fst.comp (continuous_induced_dom (f := tupleEquiv V H)))

/-- The `north` color projection on `WangTile V H` is continuous. -/
@[fun_prop]
theorem continuous_north [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.north : WangTile V H → H) :=
  continuous_snd.comp (continuous_fst.comp (continuous_induced_dom (f := tupleEquiv V H)))

/-- The `west` color projection on `WangTile V H` is continuous. -/
@[fun_prop]
theorem continuous_west [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.west : WangTile V H → V) :=
  continuous_fst.comp (continuous_snd.comp (continuous_induced_dom (f := tupleEquiv V H)))

/-- The `south` color projection on `WangTile V H` is continuous. -/
@[fun_prop]
theorem continuous_south [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.south : WangTile V H → H) :=
  continuous_snd.comp (continuous_snd.comp (continuous_induced_dom (f := tupleEquiv V H)))

/-- The `right` color projection on `WangTile V H` is continuous. -/
@[fun_prop] theorem continuous_right [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.right : WangTile V H → V) := continuous_east

/-- The `top` color projection on `WangTile V H` is continuous. -/
@[fun_prop] theorem continuous_top [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.top : WangTile V H → H) := continuous_north

/-- The `left` color projection on `WangTile V H` is continuous. -/
@[fun_prop] theorem continuous_left [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.left : WangTile V H → V) := continuous_west

/-- The `bottom` color projection on `WangTile V H` is continuous. -/
@[fun_prop] theorem continuous_bottom [TopologicalSpace V] [TopologicalSpace H] :
    Continuous (WangTile.bottom : WangTile V H → H) := continuous_south

/-! ### Valid Wang tilings -/

/-- A configuration `f : (ℤ × ℤ) → ι` is a **valid Wang tiling** for `tiles : ι → WangTile V H`
if adjacent tiles match on every east–west and north–south shared edge. -/
def IsTiling {ι V H : Type*} (tiles : ι → WangTile V H) (f : (ℤ × ℤ) → ι) : Prop :=
  ∀ n : ℤ × ℤ,
    (tiles (f n)).east = (tiles (f (n + (1, 0)))).west ∧
    (tiles (f n)).north = (tiles (f (n + (0, 1)))).south

/-- Definitional expansion of `WangTile.IsTiling`. -/
theorem isTiling_def {ι V H : Type*} (tiles : ι → WangTile V H) (f : (ℤ × ℤ) → ι) :
    IsTiling tiles f = ∀ n : ℤ × ℤ,
      (tiles (f n)).east = (tiles (f (n + (1, 0)))).west ∧
      (tiles (f n)).north = (tiles (f (n + (0, 1)))).south := by rfl

/-- Characterization of `WangTile.IsTiling` by horizontal and vertical edge matching. -/
@[grind =]
theorem isTiling_iff {ι V H : Type*} {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι} :
    IsTiling tiles f ↔ ∀ n : ℤ × ℤ,
      (tiles (f n)).east = (tiles (f (n + (1, 0)))).west ∧
      (tiles (f n)).north = (tiles (f (n + (0, 1)))).south := by rfl

/-- Horizontal edge-matching extracted from `WangTile.IsTiling`. -/
theorem IsTiling.east_eq {ι V H : Type*} {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι}
    (hf : IsTiling tiles f) (n : ℤ × ℤ) :
    (tiles (f n)).east = (tiles (f (n + (1, 0)))).west :=
  (hf n).1

/-- Vertical edge-matching extracted from `WangTile.IsTiling`. -/
theorem IsTiling.north_eq {ι V H : Type*} {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι}
    (hf : IsTiling tiles f) (n : ℤ × ℤ) :
    (tiles (f n)).north = (tiles (f (n + (0, 1)))).south :=
  (hf n).2

/-- Shifting a valid Wang tiling by any `g : ℤ × ℤ` produces a valid Wang tiling. -/
theorem IsTiling.shift {ι V H : Type*} {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι}
    (hf : IsTiling tiles f) (g : ℤ × ℤ) : IsTiling tiles (shift g f) := by
  intro n
  simpa only [shift_apply, add_assoc] using hf (g + n)

/-- Shifting preserves `WangTile.IsTiling` in both directions. -/
theorem isTiling_shift_iff {ι V H : Type*} {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι}
    (g : ℤ × ℤ) : IsTiling tiles (shift g f) ↔ IsTiling tiles f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift g⟩
  simpa only [← shift_add, add_neg_cancel, shift_zero] using h.shift (-g)

/-- A constant configuration `fun _ ↦ a` is a valid tiling iff tile `a` has matching
east/west and north/south colors. -/
theorem isTiling_const_iff {ι V H : Type*} {tiles : ι → WangTile V H} {a : ι} :
    IsTiling tiles (fun _ ↦ a) ↔
      (tiles a).east = (tiles a).west ∧ (tiles a).north = (tiles a).south := by
  simp [isTiling_iff]

end WangTile

section MatchingConfigs

variable {V : Type u} {H : Type v}

/-- A configuration `x : ℤ × ℤ → WangTile V H` is a matching Wang tiling if adjacent tiles share
matching edge colors horizontally and vertically everywhere on `ℤ × ℤ`. -/
class IsMatchingWangConfig (x : ℤ × ℤ → WangTile V H) : Prop where
  /-- Adjacent horizontal tiles have matching east and west colors. -/
  east_eq_west : ∀ n : ℤ × ℤ, (x n).east = (x (n + (1, 0))).west
  /-- Adjacent vertical tiles have matching north and south colors. -/
  north_eq_south : ∀ n : ℤ × ℤ, (x n).north = (x (n + (0, 1))).south

/-- Alias for `IsMatchingWangConfig.east_eq_west` using `right` and `left`. -/
theorem IsMatchingWangConfig.right_eq_left {x : ℤ × ℤ → WangTile V H}
    (hx : IsMatchingWangConfig x) (n : ℤ × ℤ) :
    (x n).right = (x (n + (1, 0))).left :=
  hx.east_eq_west n

/-- Alias for `IsMatchingWangConfig.north_eq_south` using `top` and `bottom`. -/
theorem IsMatchingWangConfig.top_eq_bottom {x : ℤ × ℤ → WangTile V H}
    (hx : IsMatchingWangConfig x) (n : ℤ × ℤ) :
    (x n).top = (x (n + (0, 1))).bottom :=
  hx.north_eq_south n

/-- Characterization of `IsMatchingWangConfig` by pointwise horizontal and vertical matching. -/
theorem isMatchingWangConfig_iff {x : ℤ × ℤ → WangTile V H} :
    IsMatchingWangConfig x ↔
      ∀ n : ℤ × ℤ, (x n).east = (x (n + (1, 0))).west ∧ (x n).north = (x (n + (0, 1))).south :=
  ⟨fun h n ↦ ⟨h.east_eq_west n, h.north_eq_south n⟩,
   fun h ↦ ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩⟩

/-- `IsMatchingWangConfig x` coincides with `WangTile.IsTiling id x`. -/
theorem isMatchingWangConfig_iff_isTiling {x : ℤ × ℤ → WangTile V H} :
    IsMatchingWangConfig x ↔ WangTile.IsTiling id x := by
  rw [isMatchingWangConfig_iff, WangTile.isTiling_iff]
  rfl

/-- Shifting a matching Wang configuration preserves `IsMatchingWangConfig`. -/
theorem IsMatchingWangConfig.shift {x : ℤ × ℤ → WangTile V H} (hx : IsMatchingWangConfig x)
    (k : ℤ × ℤ) : IsMatchingWangConfig (shift k x) where
  east_eq_west n := by simpa [shift_apply, add_assoc] using hx.east_eq_west (k + n)
  north_eq_south n := by simpa [shift_apply, add_assoc] using hx.north_eq_south (k + n)

/-- The set of matching Wang configurations is closed in `ℤ × ℤ → WangTile V H` when `V` and `H`
are Hausdorff. -/
theorem isClosed_setOf_isMatchingWangConfig [TopologicalSpace V] [TopologicalSpace H]
    [T2Space V] [T2Space H] :
    IsClosed {x : ℤ × ℤ → WangTile V H | IsMatchingWangConfig x} := by
  have heq : {x : ℤ × ℤ → WangTile V H | IsMatchingWangConfig x} =
      ⋂ n : ℤ × ℤ,
        ({x | (x n).east = (x (n + (1, 0))).west} ∩
          {x | (x n).north = (x (n + (0, 1))).south}) := by
    ext x
    simp [isMatchingWangConfig_iff]
  rw [heq]
  refine isClosed_iInter fun n ↦ IsClosed.inter ?_ ?_
  · exact isClosed_eq (WangTile.continuous_east.comp (continuous_apply n))
      (WangTile.continuous_west.comp (continuous_apply (n + (1, 0))))
  · exact isClosed_eq (WangTile.continuous_north.comp (continuous_apply n))
      (WangTile.continuous_south.comp (continuous_apply (n + (0, 1))))

end MatchingConfigs

/-! ### Indexed and protoset Wang shifts and finite-type presentations -/

section WangShift

/-- The set of valid Wang tilings for `tiles` is closed in `(ℤ × ℤ) → ι` when `ι` is discrete. -/
theorem isClosed_setOf_isTiling {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (tiles : ι → WangTile V H) :
    IsClosed {f : (ℤ × ℤ) → ι | WangTile.IsTiling tiles f} := by
  have heq : {f : (ℤ × ℤ) → ι | WangTile.IsTiling tiles f} =
      ⋂ n : ℤ × ℤ, (fun f : (ℤ × ℤ) → ι ↦ (f n, f (n + (1, 0)), f (n + (0, 1)))) ⁻¹'
        {t : ι × ι × ι |
          (tiles t.1).east = (tiles t.2.1).west ∧ (tiles t.1).north = (tiles t.2.2).south} := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, WangTile.isTiling_iff]
  rw [heq]
  exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage
    ((continuous_apply n).prodMk ((continuous_apply (n + (1, 0))).prodMk
      (continuous_apply (n + (0, 1)))))

/-- The **indexed Wang shift** associated to `tiles : ι → WangTile V H`, consisting of all valid
plane tilings in `(ℤ × ℤ) → ι`. -/
def wangShift {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (tiles : ι → WangTile V H) : Subshift ι (ℤ × ℤ) where
  carrier := {f : (ℤ × ℤ) → ι | WangTile.IsTiling tiles f}
  isClosed := isClosed_setOf_isTiling tiles
  mapsTo g _ hf := hf.shift g

/-- Definitional expansion of `wangShift`. -/
theorem wangShift_def {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (tiles : ι → WangTile V H) :
    (wangShift tiles : Set ((ℤ × ℤ) → ι)) =
      {f : (ℤ × ℤ) → ι | WangTile.IsTiling tiles f} := by rfl

@[simp, grind =]
theorem mem_wangShift_iff {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    {tiles : ι → WangTile V H} {f : (ℤ × ℤ) → ι} :
    f ∈ wangShift tiles ↔ WangTile.IsTiling tiles f := by rfl

/-- The **protoset Wang shift** `Ω_T` of a finite protoset `T : Finset (WangTile V H)` as a
subshift of `ℤ × ℤ → WangTile V H`. -/
def wangProtosetShift {V : Type u} {H : Type v} [TopologicalSpace V] [TopologicalSpace H]
    [T2Space V] [T2Space H] (T : Finset (WangTile V H)) :
    Subshift (WangTile V H) (ℤ × ℤ) where
  carrier := {x : ℤ × ℤ → WangTile V H | (∀ n : ℤ × ℤ, x n ∈ T) ∧ IsMatchingWangConfig x}
  isClosed := by
    have hpi : IsClosed {x : ℤ × ℤ → WangTile V H | ∀ n : ℤ × ℤ, x n ∈ T} := by
      have hset : {x : ℤ × ℤ → WangTile V H | ∀ n : ℤ × ℤ, x n ∈ T} =
          Set.pi Set.univ (fun _ ↦ (T : Set (WangTile V H))) := by
        ext x
        simp
      rw [hset]
      exact isClosed_set_pi fun _ _ ↦ T.finite_toSet.isClosed
    exact hpi.inter isClosed_setOf_isMatchingWangConfig
  mapsTo k x hx := ⟨fun n ↦ hx.1 (k + n), hx.2.shift k⟩

/-- Definitional expansion of `wangProtosetShift`. -/
theorem wangProtosetShift_def {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [T2Space V] [T2Space H]
    (T : Finset (WangTile V H)) :
    (wangProtosetShift T : Set (ℤ × ℤ → WangTile V H)) =
      {x : ℤ × ℤ → WangTile V H | (∀ n : ℤ × ℤ, x n ∈ T) ∧ IsMatchingWangConfig x} := by rfl

/-- Membership characterization for `wangProtosetShift T`. -/
@[grind =]
theorem mem_wangProtosetShift_iff {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [T2Space V] [T2Space H]
    {T : Finset (WangTile V H)} {x : ℤ × ℤ → WangTile V H} :
    x ∈ wangProtosetShift T ↔ (∀ n : ℤ × ℤ, x n ∈ T) ∧ IsMatchingWangConfig x := by rfl

/-- Enlarging the finite protoset enlarges `wangProtosetShift`. -/
theorem wangProtosetShift_mono {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [T2Space V] [T2Space H]
    {T₁ T₂ : Finset (WangTile V H)} (h : T₁ ⊆ T₂) :
    wangProtosetShift T₁ ≤ wangProtosetShift T₂ :=
  fun _ hx ↦ ⟨fun n ↦ h (hx.1 n), hx.2⟩

@[simp]
theorem wangProtosetShift_empty {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [T2Space V] [T2Space H] :
    wangProtosetShift (∅ : Finset (WangTile V H)) = ⊥ := by
  ext x
  simp [mem_wangProtosetShift_iff]

/-- Topological conjugacy between the indexed Wang shift on `↥(T : Set (WangTile V H))` and the
protoset Wang shift `wangProtosetShift T` over discrete color spaces. -/
noncomputable def wangProtosetShiftEquivWangShift {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (T : Finset (WangTile V H)) :
    SubshiftEquiv (wangShift (Subtype.val : ↥(T : Set (WangTile V H)) → WangTile V H))
      (wangProtosetShift T) :=
  let toEquiv :
      wangShift (Subtype.val : ↥(T : Set (WangTile V H)) → WangTile V H) ≃
        wangProtosetShift T :=
    { toFun := fun x ↦
        ⟨fun n ↦ (x.1 n).1,
          mem_wangProtosetShift_iff.mpr
            ⟨fun n ↦ (x.1 n).2, isMatchingWangConfig_iff_isTiling.mpr (mem_wangShift_iff.mp x.2)⟩⟩
      invFun := fun y ↦
        ⟨fun n ↦ ⟨y.1 n, (mem_wangProtosetShift_iff.mp y.2).1 n⟩,
          mem_wangShift_iff.mpr
            (isMatchingWangConfig_iff_isTiling.mp (mem_wangProtosetShift_iff.mp y.2).2)⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl }
  have hcont : Continuous toEquiv :=
    (continuous_pi fun n ↦
      continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)).subtype_mk _
  have hcont_symm : Continuous toEquiv.symm :=
    (continuous_pi fun n ↦
      ((continuous_apply n).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  SubshiftEquiv.ofEquiv toEquiv hcont hcont_symm fun _ _ ↦ rfl

@[grind =]
theorem coe_wangProtosetShiftEquivWangShift_apply {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (T : Finset (WangTile V H))
    (x : wangShift (Subtype.val : ↥(T : Set (WangTile V H)) → WangTile V H)) (n : ℤ × ℤ) :
    ((wangProtosetShiftEquivWangShift T x : wangProtosetShift T) :
      ℤ × ℤ → WangTile V H) n = (x.1 n).1 := by rfl

@[grind =]
theorem coe_wangProtosetShiftEquivWangShift_symm_apply {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (T : Finset (WangTile V H)) (y : wangProtosetShift T) (n : ℤ × ℤ) :
    (((wangProtosetShiftEquivWangShift T).symm y :
      wangShift (Subtype.val : ↥(T : Set (WangTile V H)) → WangTile V H)) :
      ℤ × ℤ → ↥(T : Set (WangTile V H))) n =
      ⟨y.1 n, (mem_wangProtosetShift_iff.mp y.2).1 n⟩ := by rfl

end WangShift

namespace WangTile

section DominoPatterns

variable {ι : Type*} [Inhabited ι]

/-- Horizontal `2`-tile domino pattern on `{(0, 0), (1, 0)} ⊆ ℤ × ℤ` placing `a` at `(0, 0)` and
`b` at `(1, 0)`. -/
def horizDominoPattern (a b : ι) : Pattern ι (ℤ × ℤ) where
  config u := if u = (0, 0) then a else if u = (1, 0) then b else default
  support := {(0, 0), (1, 0)}
  condition u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [hu.1, hu.2]

/-- Definitional expansion of `WangTile.horizDominoPattern`. -/
theorem horizDominoPattern_def (a b : ι) :
    horizDominoPattern a b =
      ⟨fun u ↦ if u = (0, 0) then a else if u = (1, 0) then b else default,
        {(0, 0), (1, 0)}, fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [hu.1, hu.2]⟩ := by rfl

@[simp, grind =]
theorem horizDominoPattern_support (a b : ι) :
    (horizDominoPattern a b).support = ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) := by rfl

@[simp, grind =]
theorem horizDominoPattern_config (a b : ι) (u : ℤ × ℤ) :
    (horizDominoPattern a b).config u =
      if u = (0, 0) then a else if u = (1, 0) then b else default := by rfl

/-- A horizontal domino pattern `(a, b)` occurs at `n` iff `f n = a` and `f (n + (1, 0)) = b`. -/
@[grind =]
theorem occursInAt_horizDominoPattern_iff {a b : ι} {f : (ℤ × ℤ) → ι} {n : ℤ × ℤ} :
    (horizDominoPattern a b).occursInAt f n ↔ f n = a ∧ f (n + (1, 0)) = b := by
  have hn0 : n + (0, 0) = n := add_zero n
  simp only [Pattern.occursInAt_iff, horizDominoPattern_support, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, hn0, horizDominoPattern_config,
    ↓reduceIte, show ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) by decide]

/-- Vertical `2`-tile domino pattern on `{(0, 0), (0, 1)} ⊆ ℤ × ℤ` placing `a` at `(0, 0)` and
`b` at `(0, 1)`. -/
def vertDominoPattern (a b : ι) : Pattern ι (ℤ × ℤ) where
  config u := if u = (0, 0) then a else if u = (0, 1) then b else default
  support := {(0, 0), (0, 1)}
  condition u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [hu.1, hu.2]

/-- Definitional expansion of `WangTile.vertDominoPattern`. -/
theorem vertDominoPattern_def (a b : ι) :
    vertDominoPattern a b =
      ⟨fun u ↦ if u = (0, 0) then a else if u = (0, 1) then b else default,
        {(0, 0), (0, 1)}, fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [hu.1, hu.2]⟩ := by rfl

@[simp, grind =]
theorem vertDominoPattern_support (a b : ι) :
    (vertDominoPattern a b).support = ({(0, 0), (0, 1)} : Finset (ℤ × ℤ)) := by rfl

@[simp, grind =]
theorem vertDominoPattern_config (a b : ι) (u : ℤ × ℤ) :
    (vertDominoPattern a b).config u =
      if u = (0, 0) then a else if u = (0, 1) then b else default := by rfl

/-- A vertical domino pattern `(a, b)` occurs at `n` iff `f n = a` and `f (n + (0, 1)) = b`. -/
@[grind =]
theorem occursInAt_vertDominoPattern_iff {a b : ι} {f : (ℤ × ℤ) → ι} {n : ℤ × ℤ} :
    (vertDominoPattern a b).occursInAt f n ↔ f n = a ∧ f (n + (0, 1)) = b := by
  have hn0 : n + (0, 0) = n := add_zero n
  simp only [Pattern.occursInAt_iff, vertDominoPattern_support, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, hn0, vertDominoPattern_config,
    ↓reduceIte, show ((0 : ℤ), (1 : ℤ)) ≠ (0, 0) by decide]

/-- Set of mismatched horizontal domino patterns forbidden by `tiles`. -/
def horizMismatchPatterns {V H : Type*} (tiles : ι → WangTile V H) :
    Set (Pattern ι (ℤ × ℤ)) :=
  (fun p : ι × ι ↦ horizDominoPattern p.1 p.2) '' {p : ι × ι | (tiles p.1).east ≠ (tiles p.2).west}

/-- Definitional expansion of `WangTile.horizMismatchPatterns`. -/
theorem horizMismatchPatterns_def {V H : Type*} (tiles : ι → WangTile V H) :
    horizMismatchPatterns tiles =
      (fun p : ι × ι ↦ horizDominoPattern p.1 p.2) ''
        {p : ι × ι | (tiles p.1).east ≠ (tiles p.2).west} := by rfl

/-- Membership characterization for `WangTile.horizMismatchPatterns`. -/
@[grind =]
theorem mem_horizMismatchPatterns_iff {V H : Type*} {tiles : ι → WangTile V H}
    {q : Pattern ι (ℤ × ℤ)} :
    q ∈ horizMismatchPatterns tiles ↔
      ∃ a b : ι, (tiles a).east ≠ (tiles b).west ∧ horizDominoPattern a b = q := by
  simp [horizMismatchPatterns_def]

/-- Set of mismatched vertical domino patterns forbidden by `tiles`. -/
def vertMismatchPatterns {V H : Type*} (tiles : ι → WangTile V H) :
    Set (Pattern ι (ℤ × ℤ)) :=
  (fun p : ι × ι ↦ vertDominoPattern p.1 p.2) ''
    {p : ι × ι | (tiles p.1).north ≠ (tiles p.2).south}

/-- Definitional expansion of `WangTile.vertMismatchPatterns`. -/
theorem vertMismatchPatterns_def {V H : Type*} (tiles : ι → WangTile V H) :
    vertMismatchPatterns tiles =
      (fun p : ι × ι ↦ vertDominoPattern p.1 p.2) ''
        {p : ι × ι | (tiles p.1).north ≠ (tiles p.2).south} := by rfl

/-- Membership characterization for `WangTile.vertMismatchPatterns`. -/
@[grind =]
theorem mem_vertMismatchPatterns_iff {V H : Type*} {tiles : ι → WangTile V H}
    {q : Pattern ι (ℤ × ℤ)} :
    q ∈ vertMismatchPatterns tiles ↔
      ∃ a b : ι, (tiles a).north ≠ (tiles b).south ∧ vertDominoPattern a b = q := by
  simp [vertMismatchPatterns_def]

end DominoPatterns

end WangTile

section WangShiftSFT

variable {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [Inhabited ι]

/-- Forbidden-pattern presentation of `wangShift tiles` by mismatched horizontal and vertical
domino patterns. -/
theorem wangShift_eq_ofForbidden_domino (tiles : ι → WangTile V H) :
    wangShift tiles =
      Subshift.ofForbidden
        (WangTile.horizMismatchPatterns tiles ∪ WangTile.vertMismatchPatterns tiles) := by
  ext f
  rw [mem_wangShift_iff, WangTile.isTiling_iff, Subshift.mem_ofForbidden_iff]
  refine ⟨fun hf q hq n hoc ↦ ?_, fun hf n ↦ ?_⟩
  · rcases hq with hq | hq
    · obtain ⟨a, b, hne, rfl⟩ := WangTile.mem_horizMismatchPatterns_iff.mp hq
      obtain ⟨ha, hb⟩ := WangTile.occursInAt_horizDominoPattern_iff.mp hoc
      exact hne (ha ▸ hb ▸ (hf n).1)
    · obtain ⟨a, b, hne, rfl⟩ := WangTile.mem_vertMismatchPatterns_iff.mp hq
      obtain ⟨ha, hb⟩ := WangTile.occursInAt_vertDominoPattern_iff.mp hoc
      exact hne (ha ▸ hb ▸ (hf n).2)
  · refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · exact hf (WangTile.horizDominoPattern (f n) (f (n + (1, 0))))
        (Or.inl (WangTile.mem_horizMismatchPatterns_iff.mpr ⟨_, _, hne, rfl⟩)) n
        (WangTile.occursInAt_horizDominoPattern_iff.mpr ⟨rfl, rfl⟩)
    · exact hf (WangTile.vertDominoPattern (f n) (f (n + (0, 1))))
        (Or.inr (WangTile.mem_vertMismatchPatterns_iff.mpr ⟨_, _, hne, rfl⟩)) n
        (WangTile.occursInAt_vertDominoPattern_iff.mpr ⟨rfl, rfl⟩)

/-- Every indexed Wang shift over an inhabited discrete tile set admits the `3`-site window
`{(0, 0), (1, 0), (0, 1)}`. -/
theorem wangShift_hasWindow (tiles : ι → WangTile V H) :
    (wangShift tiles).HasWindow ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) := by
  refine ⟨WangTile.horizMismatchPatterns tiles ∪ WangTile.vertMismatchPatterns tiles,
    fun q hq ↦ ?_, wangShift_eq_ofForbidden_domino tiles⟩
  rcases hq with hq | hq
  · obtain ⟨a, b, _, rfl⟩ := WangTile.mem_horizMismatchPatterns_iff.mp hq
    rw [WangTile.horizDominoPattern_support]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> simp
  · obtain ⟨a, b, _, rfl⟩ := WangTile.mem_vertMismatchPatterns_iff.mp hq
    rw [WangTile.vertDominoPattern_support]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> simp

/-- Every indexed Wang shift over a finite inhabited discrete tile set is a **subshift of finite
type**, presented by the finite set of mismatched horizontal and vertical domino patterns. -/
theorem wangShift_isOfFiniteType [Finite ι] (tiles : ι → WangTile V H) :
    (wangShift tiles).IsOfFiniteType := by
  have hH : (WangTile.horizMismatchPatterns tiles).Finite :=
    (Set.toFinite _).image _
  have hV : (WangTile.vertMismatchPatterns tiles).Finite :=
    (Set.toFinite _).image _
  have hfin : (WangTile.horizMismatchPatterns tiles ∪ WangTile.vertMismatchPatterns tiles).Finite :=
    hH.union hV
  refine ⟨hfin.toFinset, ?_⟩
  simpa only [Set.Finite.coe_toFinset] using wangShift_eq_ofForbidden_domino tiles

end WangShiftSFT

section WangProtosetShiftSFT

/-- Decomposition of `wangProtosetShift T` as the meet of the full matching shift `wangShift id`
and the subshift forbidding singleton patterns on `{(0, 0)}` outside `T`. -/
theorem wangProtosetShift_eq_inf_ofForbidden {V : Type u} {H : Type v}
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    [Inhabited V] [Inhabited H] (T : Finset (WangTile V H)) :
    wangProtosetShift T =
      wangShift (id : WangTile V H → WangTile V H) ⊓
        Subshift.ofForbidden
          ((fun t : WangTile V H ↦ Pattern.fromConfig (fun _ : ℤ × ℤ ↦ t) {(0, 0)}) ''
            {t : WangTile V H | t ∉ T}) := by
  ext x
  rw [mem_wangProtosetShift_iff, Subshift.mem_inf, mem_wangShift_iff,
    ← isMatchingWangConfig_iff_isTiling, Subshift.mem_ofForbidden_iff,
    and_comm (a := IsMatchingWangConfig x)]
  refine and_congr_left fun _ ↦ ?_
  simp only [mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hocc : ∀ (t : WangTile V H) (n : ℤ × ℤ),
      (Pattern.fromConfig (fun _ : ℤ × ℤ ↦ t) {(0, 0)}).occursInAt x n ↔ x n = t := by
    intro t n
    have hn0 : n + (0, 0) = n := add_zero n
    rw [Pattern.occursInAt_iff, Pattern.fromConfig_support]
    simp only [Finset.mem_singleton, forall_eq, hn0,
      Pattern.fromConfig_config_of_mem _ _ (Finset.mem_singleton_self _)]
  simp only [hocc]
  exact ⟨fun h t ht n heq ↦ ht (heq ▸ h n),
    fun h n ↦ by_contra fun hn ↦ h (x n) hn n rfl⟩

/-- Every Wang shift over a finite protoset `T` with finite inhabited discrete color alphabets is
a **subshift of finite type**. -/
theorem wangProtosetShift_isOfFiniteType {V : Type u} {H : Type v}
    [Finite V] [Finite H] [Inhabited V] [Inhabited H]
    [TopologicalSpace V] [TopologicalSpace H] [DiscreteTopology V] [DiscreteTopology H]
    (T : Finset (WangTile V H)) :
    (wangProtosetShift T).IsOfFiniteType := by
  classical
  rw [wangProtosetShift_eq_inf_ofForbidden]
  have hS : (wangShift (id : WangTile V H → WangTile V H)).IsOfFiniteType :=
    wangShift_isOfFiniteType id
  have hfin : ((fun t : WangTile V H ↦ Pattern.fromConfig (fun _ : ℤ × ℤ ↦ t) {(0, 0)}) ''
      {t : WangTile V H | t ∉ T}).Finite :=
    (Set.toFinite _).image _
  refine hS.inf ⟨hfin.toFinset, ?_⟩
  simp only [Set.Finite.coe_toFinset]

end WangProtosetShiftSFT

/-! ### Equivalences of Wang tile sets and topological conjugacies -/

namespace WangTile

/-- An equivalence (isomorphism) of Wang tile sets `tiles₁ : ι₁ → WangTile V₁ H₁` and
`tiles₂ : ι₂ → WangTile V₂ H₂`, bundling bijections on tile indices, east–west edge colors, and
north–south edge colors compatible with all four sides. -/
@[ext]
structure Equiv {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*} (tiles₁ : ι₁ → WangTile V₁ H₁)
    (tiles₂ : ι₂ → WangTile V₂ H₂) where
  /-- Bijection between the tile index sets. -/
  tileEquiv : ι₁ ≃ ι₂
  /-- Bijection between horizontal (east and west) edge colors. -/
  ewColorEquiv : V₁ ≃ V₂
  /-- Bijection between vertical (north and south) edge colors. -/
  nsColorEquiv : H₁ ≃ H₂
  /-- Preservation of east edge colors. -/
  map_east : ∀ i : ι₁, (tiles₂ (tileEquiv i)).east = ewColorEquiv (tiles₁ i).east
  /-- Preservation of north edge colors. -/
  map_north : ∀ i : ι₁, (tiles₂ (tileEquiv i)).north = nsColorEquiv (tiles₁ i).north
  /-- Preservation of west edge colors. -/
  map_west : ∀ i : ι₁, (tiles₂ (tileEquiv i)).west = ewColorEquiv (tiles₁ i).west
  /-- Preservation of south edge colors. -/
  map_south : ∀ i : ι₁, (tiles₂ (tileEquiv i)).south = nsColorEquiv (tiles₁ i).south

namespace Equiv

/-- Identity equivalence of a Wang tile set with itself. -/
@[expose]
def refl {ι V H : Type*} (tiles : ι → WangTile V H) : Equiv tiles tiles where
  tileEquiv := _root_.Equiv.refl ι
  ewColorEquiv := _root_.Equiv.refl V
  nsColorEquiv := _root_.Equiv.refl H
  map_east _ := rfl
  map_north _ := rfl
  map_west _ := rfl
  map_south _ := rfl

@[simp]
theorem refl_tileEquiv {ι V H : Type*} (tiles : ι → WangTile V H) :
    (refl tiles).tileEquiv = _root_.Equiv.refl ι := rfl

@[simp]
theorem refl_ewColorEquiv {ι V H : Type*} (tiles : ι → WangTile V H) :
    (refl tiles).ewColorEquiv = _root_.Equiv.refl V := rfl

@[simp]
theorem refl_nsColorEquiv {ι V H : Type*} (tiles : ι → WangTile V H) :
    (refl tiles).nsColorEquiv = _root_.Equiv.refl H := rfl

/-- Every Wang tile set admits the identity equivalence `Equiv.refl`. -/
instance instInhabited {ι V H : Type*} (tiles : ι → WangTile V H) :
    Inhabited (Equiv tiles tiles) := ⟨refl tiles⟩

/-- Inverse equivalence of Wang tile sets. -/
def symm {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) : Equiv tiles₂ tiles₁ where
  tileEquiv := e.tileEquiv.symm
  ewColorEquiv := e.ewColorEquiv.symm
  nsColorEquiv := e.nsColorEquiv.symm
  map_east j := by
    symm
    rw [_root_.Equiv.symm_apply_eq, ← e.map_east, e.tileEquiv.apply_symm_apply]
  map_north j := by
    symm
    rw [_root_.Equiv.symm_apply_eq, ← e.map_north, e.tileEquiv.apply_symm_apply]
  map_west j := by
    symm
    rw [_root_.Equiv.symm_apply_eq, ← e.map_west, e.tileEquiv.apply_symm_apply]
  map_south j := by
    symm
    rw [_root_.Equiv.symm_apply_eq, ← e.map_south, e.tileEquiv.apply_symm_apply]

@[simp]
theorem symm_tileEquiv {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) : e.symm.tileEquiv = e.tileEquiv.symm := by rfl

@[simp]
theorem symm_ewColorEquiv {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) : e.symm.ewColorEquiv = e.ewColorEquiv.symm := by rfl

@[simp]
theorem symm_nsColorEquiv {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) : e.symm.nsColorEquiv = e.nsColorEquiv.symm := by rfl

@[simp]
theorem symm_symm {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) : e.symm.symm = e := by ext <;> rfl

/-- Composition of equivalences of Wang tile sets. -/
def trans {ι₁ ι₂ ι₃ V₁ H₁ V₂ H₂ V₃ H₃ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    {tiles₃ : ι₃ → WangTile V₃ H₃}
    (e₁ : Equiv tiles₁ tiles₂) (e₂ : Equiv tiles₂ tiles₃) : Equiv tiles₁ tiles₃ where
  tileEquiv := e₁.tileEquiv.trans e₂.tileEquiv
  ewColorEquiv := e₁.ewColorEquiv.trans e₂.ewColorEquiv
  nsColorEquiv := e₁.nsColorEquiv.trans e₂.nsColorEquiv
  map_east i := by simp [e₁.map_east, e₂.map_east]
  map_north i := by simp [e₁.map_north, e₂.map_north]
  map_west i := by simp [e₁.map_west, e₂.map_west]
  map_south i := by simp [e₁.map_south, e₂.map_south]

@[simp]
theorem trans_tileEquiv {ι₁ ι₂ ι₃ V₁ H₁ V₂ H₂ V₃ H₃ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    {tiles₃ : ι₃ → WangTile V₃ H₃}
    (e₁ : Equiv tiles₁ tiles₂) (e₂ : Equiv tiles₂ tiles₃) :
    (e₁.trans e₂).tileEquiv = e₁.tileEquiv.trans e₂.tileEquiv := by rfl

@[simp]
theorem trans_ewColorEquiv {ι₁ ι₂ ι₃ V₁ H₁ V₂ H₂ V₃ H₃ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    {tiles₃ : ι₃ → WangTile V₃ H₃}
    (e₁ : Equiv tiles₁ tiles₂) (e₂ : Equiv tiles₂ tiles₃) :
    (e₁.trans e₂).ewColorEquiv = e₁.ewColorEquiv.trans e₂.ewColorEquiv := by rfl

@[simp]
theorem trans_nsColorEquiv {ι₁ ι₂ ι₃ V₁ H₁ V₂ H₂ V₃ H₃ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    {tiles₃ : ι₃ → WangTile V₃ H₃}
    (e₁ : Equiv tiles₁ tiles₂) (e₂ : Equiv tiles₂ tiles₃) :
    (e₁.trans e₂).nsColorEquiv = e₁.nsColorEquiv.trans e₂.nsColorEquiv := by rfl

/-- Applying a Wang tile equivalence pointwise preserves valid tilings in both directions. -/
theorem isTiling_comp_iff {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) (f : (ℤ × ℤ) → ι₁) :
    IsTiling tiles₂ (fun n ↦ e.tileEquiv (f n)) ↔ IsTiling tiles₁ f := by
  simp only [isTiling_iff, e.map_east, e.map_west, e.map_north, e.map_south,
    e.ewColorEquiv.apply_eq_iff_eq, e.nsColorEquiv.apply_eq_iff_eq]

/-- Topological conjugacy `SubshiftEquiv (wangShift tiles₁) (wangShift tiles₂)` induced by a
Wang tile equivalence `e : WangTile.Equiv tiles₁ tiles₂` via coordinatewise tile relabeling. -/
def toSubshiftEquiv {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) :
    SubshiftEquiv (wangShift tiles₁) (wangShift tiles₂) :=
  let toEquiv : wangShift tiles₁ ≃ wangShift tiles₂ :=
    { toFun := fun x ↦
        ⟨fun n ↦ e.tileEquiv (x.1 n), (e.isTiling_comp_iff x.1).mpr x.2⟩
      invFun := fun y ↦
        ⟨fun n ↦ e.tileEquiv.symm (y.1 n), (e.symm.isTiling_comp_iff y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun n ↦ e.tileEquiv.symm_apply_apply (x.1 n)
      right_inv := fun y ↦ Subtype.ext <| funext fun n ↦ e.tileEquiv.apply_symm_apply (y.1 n) }
  have hcont : Continuous toEquiv :=
    (continuous_pi fun n ↦ continuous_of_discreteTopology.comp
      ((continuous_apply n).comp continuous_subtype_val)).subtype_mk _
  have hcont_symm : Continuous toEquiv.symm :=
    (continuous_pi fun n ↦ continuous_of_discreteTopology.comp
      ((continuous_apply n).comp continuous_subtype_val)).subtype_mk _
  SubshiftEquiv.ofEquiv toEquiv hcont hcont_symm fun _ _ ↦ rfl

@[simp, grind =]
theorem coe_toSubshiftEquiv_apply {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) (x : wangShift tiles₁) (n : ℤ × ℤ) :
    ((e.toSubshiftEquiv x : wangShift tiles₂) : (ℤ × ℤ) → ι₂) n = e.tileEquiv (x.1 n) := by rfl

@[simp, grind =]
theorem coe_toSubshiftEquiv_symm_apply {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) (y : wangShift tiles₂) (n : ℤ × ℤ) :
    ((e.toSubshiftEquiv.symm y : wangShift tiles₁) : (ℤ × ℤ) → ι₁) n =
      e.tileEquiv.symm (y.1 n) := by rfl

@[simp]
theorem toSubshiftEquiv_refl {ι V H : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (tiles : ι → WangTile V H) :
    (refl tiles).toSubshiftEquiv = SubshiftEquiv.refl (wangShift tiles) := by ext x n; rfl

@[simp]
theorem toSubshiftEquiv_symm {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) :
    e.symm.toSubshiftEquiv = e.toSubshiftEquiv.symm := by ext y n; rfl

@[simp]
theorem toSubshiftEquiv_trans {ι₁ ι₂ ι₃ V₁ H₁ V₂ H₂ V₃ H₃ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    [TopologicalSpace ι₃] [DiscreteTopology ι₃]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    {tiles₃ : ι₃ → WangTile V₃ H₃}
    (e₁ : Equiv tiles₁ tiles₂) (e₂ : Equiv tiles₂ tiles₃) :
    (e₁.trans e₂).toSubshiftEquiv = e₁.toSubshiftEquiv.trans e₂.toSubshiftEquiv := by ext x n; rfl

/-- The conjugacy `e.toSubshiftEquiv` acts on configurations as the `1`-block sliding-block code
induced by `e.tileEquiv`. -/
theorem coe_toSubshiftEquiv_eq_slidingBlockCode {ι₁ ι₂ V₁ H₁ V₂ H₂ : Type*}
    [TopologicalSpace ι₁] [DiscreteTopology ι₁]
    [TopologicalSpace ι₂] [DiscreteTopology ι₂]
    {tiles₁ : ι₁ → WangTile V₁ H₁} {tiles₂ : ι₂ → WangTile V₂ H₂}
    (e : Equiv tiles₁ tiles₂) (x : wangShift tiles₁) :
    (e.toSubshiftEquiv x : (ℤ × ℤ) → ι₂) =
      slidingBlockCode ({0} : Finset (ℤ × ℤ))
        (fun w ↦ e.tileEquiv (w ⟨0, Finset.mem_singleton_self 0⟩)) x.1 := by ext n; simp

end Equiv

end WangTile

/-! ### 2×2 blocks and arc-consistency pruning engine -/

/-- A `2 × 2` block of tile indices in `ι` occupying `{0, 1} × {0, 1}` at `(0, 0)`, `(1, 0)`,
`(0, 1)`, and `(1, 1)`. -/
@[ext]
structure Block2x2 (ι : Type*) where
  /-- Tile at bottom-left `(0, 0)`. -/
  b00 : ι
  /-- Tile at bottom-right `(1, 0)`. -/
  b10 : ι
  /-- Tile at top-left `(0, 1)`. -/
  b01 : ι
  /-- Tile at top-right `(1, 1)`. -/
  b11 : ι
  deriving @[expose] DecidableEq

namespace Block2x2

/-- Equivalence identifying `Block2x2 ι` with `ι × ι × ι × ι`. -/
@[expose]
def equivProd {ι : Type*} : Block2x2 ι ≃ ι × ι × ι × ι where
  toFun b := (b.b00, b.b10, b.b01, b.b11)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[grind =]
theorem equivProd_apply {ι : Type*} (b : Block2x2 ι) :
    equivProd b = (b.b00, b.b10, b.b01, b.b11) := rfl

@[simp, grind =]
theorem equivProd_symm_apply {ι : Type*} (p : ι × ι × ι × ι) :
    equivProd.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Finite tile sets induce finite `Block2x2 ι` types via `Block2x2.equivProd`. -/
instance instFintype {ι : Type*} [Fintype ι] : Fintype (Block2x2 ι) :=
  Fintype.ofEquiv _ (equivProd (ι := ι)).symm

end Block2x2

namespace WangTile

/-- Finite set of all `2 × 2` tile blocks matching the four internal E/W and N/S edges. -/
@[expose]
def valid2x2 {ι V H : Type*} [Fintype ι] [DecidableEq V] [DecidableEq H]
    (tiles : ι → WangTile V H) : Finset (Block2x2 ι) :=
  Finset.univ.filter fun b : Block2x2 ι ↦
    (tiles b.b00).east = (tiles b.b10).west ∧
    (tiles b.b01).east = (tiles b.b11).west ∧
    (tiles b.b00).north = (tiles b.b01).south ∧
    (tiles b.b10).north = (tiles b.b11).south

/-- Definitional expansion of `WangTile.valid2x2`. -/
theorem valid2x2_def {ι V H : Type*} [Fintype ι] [DecidableEq V] [DecidableEq H]
    (tiles : ι → WangTile V H) :
    valid2x2 tiles = Finset.univ.filter fun b : Block2x2 ι ↦
      (tiles b.b00).east = (tiles b.b10).west ∧
      (tiles b.b01).east = (tiles b.b11).west ∧
      (tiles b.b00).north = (tiles b.b01).south ∧
      (tiles b.b10).north = (tiles b.b11).south := rfl

/-- Membership characterization for `WangTile.valid2x2`. -/
@[grind =]
theorem mem_valid2x2_iff {ι V H : Type*} [Fintype ι] [DecidableEq V] [DecidableEq H]
    {tiles : ι → WangTile V H} {b : Block2x2 ι} :
    b ∈ valid2x2 tiles ↔
      (tiles b.b00).east = (tiles b.b10).west ∧
      (tiles b.b01).east = (tiles b.b11).west ∧
      (tiles b.b00).north = (tiles b.b01).south ∧
      (tiles b.b10).north = (tiles b.b11).south := by
  simp [valid2x2_def]

/-- One step of `2 × 2` arc-consistency pruning on `S : Finset (Block2x2 ι)`, keeping `b ∈ S`
if and only if `S` contains right, left, up, and down overlapping `2 × 2` neighbor blocks. -/
@[expose]
def prune2x2Step {ι : Type*} [DecidableEq ι] (S : Finset (Block2x2 ι)) :
    Finset (Block2x2 ι) :=
  S.filter fun b ↦
    (∃ r ∈ S, r.b00 = b.b10 ∧ r.b01 = b.b11) ∧
    (∃ l ∈ S, l.b10 = b.b00 ∧ l.b11 = b.b01) ∧
    (∃ u ∈ S, u.b00 = b.b01 ∧ u.b10 = b.b11) ∧
    (∃ d ∈ S, d.b01 = b.b00 ∧ d.b11 = b.b10)

/-- Definitional expansion of `WangTile.prune2x2Step`. -/
theorem prune2x2Step_def {ι : Type*} [DecidableEq ι] (S : Finset (Block2x2 ι)) :
    prune2x2Step S = S.filter fun b ↦
      (∃ r ∈ S, r.b00 = b.b10 ∧ r.b01 = b.b11) ∧
      (∃ l ∈ S, l.b10 = b.b00 ∧ l.b11 = b.b01) ∧
      (∃ u ∈ S, u.b00 = b.b01 ∧ u.b10 = b.b11) ∧
      (∃ d ∈ S, d.b01 = b.b00 ∧ d.b11 = b.b10) := rfl

/-- Membership characterization for `WangTile.prune2x2Step`. -/
@[grind =]
theorem mem_prune2x2Step_iff {ι : Type*} [DecidableEq ι]
    {S : Finset (Block2x2 ι)} {b : Block2x2 ι} :
    b ∈ prune2x2Step S ↔
      b ∈ S ∧
      (∃ r ∈ S, r.b00 = b.b10 ∧ r.b01 = b.b11) ∧
      (∃ l ∈ S, l.b10 = b.b00 ∧ l.b11 = b.b01) ∧
      (∃ u ∈ S, u.b00 = b.b01 ∧ u.b10 = b.b11) ∧
      (∃ d ∈ S, d.b01 = b.b00 ∧ d.b11 = b.b10) := by
  simp [prune2x2Step_def]

/-- Pruning never introduces new blocks outside `S`. -/
theorem prune2x2Step_subset {ι : Type*} [DecidableEq ι] (S : Finset (Block2x2 ι)) :
    prune2x2Step S ⊆ S :=
  fun _ hb ↦ (mem_prune2x2Step_iff.mp hb).1

/-- Pruning is monotone with respect to `Finset` inclusion. -/
theorem prune2x2Step_mono {ι : Type*} [DecidableEq ι] {S T : Finset (Block2x2 ι)}
    (hST : S ⊆ T) : prune2x2Step S ⊆ prune2x2Step T := by
  intro b hb
  rcases mem_prune2x2Step_iff.mp hb with
    ⟨hbS, ⟨r, hrS, hr⟩, ⟨l, hlS, hl⟩, ⟨u, huS, hu⟩, ⟨d, hdS, hd⟩⟩
  exact mem_prune2x2Step_iff.mpr
    ⟨hST hbS, ⟨r, hST hrS, hr⟩, ⟨l, hST hlS, hl⟩, ⟨u, hST huS, hu⟩, ⟨d, hST hdS, hd⟩⟩

@[simp]
theorem prune2x2Step_empty {ι : Type*} [DecidableEq ι] :
    prune2x2Step (∅ : Finset (Block2x2 ι)) = ∅ := by
  ext b
  simp [mem_prune2x2Step_iff]

/-- Iterated `2 × 2` pruning remains contained in the initial block set `S`. -/
theorem iterate_prune2x2Step_subset {ι : Type*} [DecidableEq ι]
    (S : Finset (Block2x2 ι)) (k : ℕ) :
    prune2x2Step^[k] S ⊆ S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (prune2x2Step_subset _).trans ih

/-- Iterated `2 × 2` pruning is antitone in the step count `k`. -/
theorem iterate_prune2x2Step_antitone {ι : Type*} [DecidableEq ι]
    (S : Finset (Block2x2 ι)) {m n : ℕ} (hmn : m ≤ n) :
    prune2x2Step^[n] S ⊆ prune2x2Step^[m] S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_prune2x2Step_subset (prune2x2Step^[m] S) k

/-- Iterating `prune2x2Step` reaches a fixed point within `S.card` steps. -/
theorem prune2x2Step_iterate_card_eq {ι : Type*} [DecidableEq ι] (S : Finset (Block2x2 ι)) :
    prune2x2Step (prune2x2Step^[S.card] S) = prune2x2Step^[S.card] S := by
  by_contra hne
  have hlt : ∀ k ≤ S.card,
      prune2x2Step (prune2x2Step^[k] S) ≠ prune2x2Step^[k] S →
        (prune2x2Step^[k + 1] S).card < (prune2x2Step^[k] S).card := by
    intro k _ hk
    rw [Function.iterate_succ_apply']
    exact Finset.card_lt_card
      ⟨prune2x2Step_subset _, fun hsub ↦ hk (Finset.Subset.antisymm (prune2x2Step_subset _) hsub)⟩
  have hdrop : ∀ k ≤ S.card + 1, (prune2x2Step^[k] S).card + k ≤ S.card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_ne : prune2x2Step (prune2x2Step^[k] S) ≠ prune2x2Step^[k] S := by
        intro heq
        apply hne
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hk)
        rw [hd, add_comm, Function.iterate_add_apply]
        have hfix : ∀ t : ℕ, prune2x2Step^[t] (prune2x2Step^[k] S) = prune2x2Step^[k] S := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, heq]
        rw [hfix d, heq]
      have hcard := hlt k (by omega) hk_ne
      have ih' := ih (by omega)
      omega
  have := hdrop (S.card + 1) le_rfl
  omega

/-- Every `2 × 2` subblock of a valid Wang tiling belongs to `valid2x2 tiles`. -/
theorem IsTiling.block2x2_mem_valid2x2 {ι V H : Type*} [Fintype ι] [DecidableEq V] [DecidableEq H]
    {tiles : ι → WangTile V H} {x : (ℤ × ℤ) → ι} (hx : IsTiling tiles x) (i j : ℤ) :
    (⟨x (i, j), x (i + 1, j), x (i, j + 1), x (i + 1, j + 1)⟩ : Block2x2 ι) ∈
      valid2x2 tiles := by
  refine mem_valid2x2_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simpa [Prod.mk_add_mk] using hx.east_eq (i, j)
  · simpa [Prod.mk_add_mk] using hx.east_eq (i, j + 1)
  · simpa [Prod.mk_add_mk] using hx.north_eq (i, j)
  · simpa [Prod.mk_add_mk] using hx.north_eq (i + 1, j)

/-- Every `2 × 2` subblock of a valid Wang tiling survives arbitrarily many `2 × 2`
arc-consistency pruning steps. -/
theorem IsTiling.block2x2_mem_iterate_prune2x2Step {ι V H : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq H]
    {tiles : ι → WangTile V H} {x : (ℤ × ℤ) → ι} (hx : IsTiling tiles x)
    (k : ℕ) (i j : ℤ) :
    (⟨x (i, j), x (i + 1, j), x (i, j + 1), x (i + 1, j + 1)⟩ : Block2x2 ι) ∈
      prune2x2Step^[k] (valid2x2 tiles) := by
  induction k generalizing i j with
  | zero => exact hx.block2x2_mem_valid2x2 i j
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine mem_prune2x2Step_iff.mpr ⟨ih i j, ?_, ?_, ?_, ?_⟩
    · exact ⟨_, ih (i + 1) j, rfl, rfl⟩
    · refine ⟨_, ih (i - 1) j, ?_, ?_⟩ <;> simp
    · exact ⟨_, ih i (j + 1), rfl, rfl⟩
    · refine ⟨_, ih i (j - 1), ?_, ?_⟩ <;> simp

end WangTile

/-- For any configuration `x ∈ wangShift tiles`, any site `(i, j) : ℤ × ℤ`, and any pruning
depth `k : ℕ`, the `2 × 2` block at `(i, j)` remains in `prune2x2Step^[k] (valid2x2 tiles)`. -/
theorem block2x2_mem_iterate_prune2x2Step {ι V H : Type*}
    [TopologicalSpace ι] [DiscreteTopology ι]
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq H]
    {tiles : ι → WangTile V H} {x : (ℤ × ℤ) → ι} (hx : x ∈ wangShift tiles)
    (i j : ℤ) (k : ℕ) :
    (⟨x (i, j), x (i + 1, j), x (i, j + 1), x (i + 1, j + 1)⟩ : Block2x2 ι) ∈
      WangTile.prune2x2Step^[k] (WangTile.valid2x2 tiles) :=
  (mem_wangShift_iff.mp hx).block2x2_mem_iterate_prune2x2Step k i j

/-- If `2 × 2` arc-consistency pruning reaches `∅` in `k` steps, then `wangShift tiles` is
empty (`⊥`). -/
theorem wangShift_eq_bot_of_iterate_prune2x2Step_eq_empty {ι V H : Type*}
    [TopologicalSpace ι] [DiscreteTopology ι]
    [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq H]
    {tiles : ι → WangTile V H} {k : ℕ}
    (hk : WangTile.prune2x2Step^[k] (WangTile.valid2x2 tiles) = ∅) :
    wangShift tiles = ⊥ := by
  rw [← Subshift.coe_eq_empty]
  ext x
  simp only [SetLike.mem_coe, mem_empty_iff_false, iff_false]
  intro hx
  have hmem := block2x2_mem_iterate_prune2x2Step hx 0 0 k
  rw [hk] at hmem
  exact Finset.notMem_empty _ hmem

/-! ### Aperiodic and minimal subshifts -/

section AperiodicMinimal

/-- A subshift `X` is aperiodic if the shift action is free on `X`: no nonzero element fixes any
configuration in `X`. -/
class IsAperiodicSubshift {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    (X : Subshift A G) : Prop where
  /-- Only `0 : G` fixes any point of `X` under the shift action. -/
  eq_zero_of_shift_eq : ∀ x ∈ X, ∀ g : G, shift g x = x → g = 0

/-- Characterization of `IsAperiodicSubshift X` as freeness of the shift action on `X`. -/
theorem isAperiodicSubshift_iff {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    {X : Subshift A G} :
    IsAperiodicSubshift X ↔ ∀ x ∈ X, ∀ g : G, shift g x = x → g = 0 :=
  ⟨fun h ↦ h.eq_zero_of_shift_eq, fun h ↦ ⟨h⟩⟩

/-- Every subshift contained in an aperiodic subshift is aperiodic. -/
theorem IsAperiodicSubshift.mono {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    {X Y : Subshift A G} (hYX : Y ≤ X) (hX : IsAperiodicSubshift X) :
    IsAperiodicSubshift Y :=
  ⟨fun x hx g hg ↦ hX.eq_zero_of_shift_eq x (hYX hx) g hg⟩

@[simp]
theorem isAperiodicSubshift_bot {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G] :
    IsAperiodicSubshift (⊥ : Subshift A G) := by
  refine ⟨fun x hx ↦ ?_⟩
  simp at hx

/-- A finite Wang tile protoset `T` is aperiodic if `wangProtosetShift T` is nonempty and
aperiodic. -/
class IsAperiodicProtoset {V : Type u} {H : Type v} [TopologicalSpace V] [TopologicalSpace H]
    [T2Space V] [T2Space H] (T : Finset (WangTile V H)) : Prop where
  /-- The protoset Wang shift `wangProtosetShift T` admits at least one valid tiling. -/
  nonempty : (wangProtosetShift T : Set (ℤ × ℤ → WangTile V H)).Nonempty
  /-- The protoset Wang shift `wangProtosetShift T` is aperiodic. -/
  aperiodic : IsAperiodicSubshift (wangProtosetShift T)

/-- Characterization of `IsAperiodicProtoset T` via nonemptiness and aperiodicity of
`wangProtosetShift T`. -/
theorem isAperiodicProtoset_iff {V : Type u} {H : Type v} [TopologicalSpace V]
    [TopologicalSpace H] [T2Space V] [T2Space H] {T : Finset (WangTile V H)} :
    IsAperiodicProtoset T ↔
      (wangProtosetShift T : Set (ℤ × ℤ → WangTile V H)).Nonempty ∧
        IsAperiodicSubshift (wangProtosetShift T) :=
  ⟨fun h ↦ ⟨h.nonempty, h.aperiodic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp]
theorem not_isAperiodicProtoset_empty {V : Type u} {H : Type v} [TopologicalSpace V]
    [TopologicalSpace H] [T2Space V] [T2Space H] :
    ¬ IsAperiodicProtoset (∅ : Finset (WangTile V H)) := by
  rw [isAperiodicProtoset_iff]
  simp

/-- A subshift `X` is minimal if it is nonempty and contains no proper nonempty subshift. -/
class IsMinimalSubshift {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    (X : Subshift A G) : Prop where
  /-- The subshift `X` is nonempty. -/
  nonempty : (X : Set (G → A)).Nonempty
  /-- Every subshift contained in `X` is either `⊥` or `X`. -/
  eq_bot_or_eq_of_le : ∀ Y : Subshift A G, Y ≤ X → Y = ⊥ ∨ Y = X

/-- Characterization of `IsMinimalSubshift X` via nonemptiness and dichotomy `Y = ⊥ ∨ Y = X`. -/
theorem isMinimalSubshift_iff {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    {X : Subshift A G} :
    IsMinimalSubshift X ↔
      (X : Set (G → A)).Nonempty ∧ ∀ Y : Subshift A G, Y ≤ X → Y = ⊥ ∨ Y = X :=
  ⟨fun h ↦ ⟨h.nonempty, h.eq_bot_or_eq_of_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `IsMinimalSubshift X` stating that every nonempty subshift contained in `X`
equals `X`. -/
theorem isMinimalSubshift_iff_nonempty_forall {A : Type u} {G : Type v}
    [TopologicalSpace A] [AddMonoid G] {X : Subshift A G} :
    IsMinimalSubshift X ↔
      (X : Set (G → A)).Nonempty ∧
        ∀ Y : Subshift A G, (Y : Set (G → A)).Nonempty → Y ≤ X → Y = X := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun Y hYne hYX ↦ ?_⟩, fun ⟨hne, hmin⟩ ↦ ⟨hne, fun Y hYX ↦ ?_⟩⟩
  · rcases h.eq_bot_or_eq_of_le Y hYX with rfl | rfl
    · simp at hYne
    · rfl
  · rcases (Y : Set (G → A)).eq_empty_or_nonempty with hYempty | hYne
    · exact Or.inl (Subshift.coe_eq_empty.mp hYempty)
    · exact Or.inr (hmin Y hYne hYX)

/-- Every nonempty subshift contained in a minimal subshift `X` equals `X`. -/
theorem IsMinimalSubshift.eq_of_le {A : Type u} {G : Type v} [TopologicalSpace A] [AddMonoid G]
    {X Y : Subshift A G} (hX : IsMinimalSubshift X) (hYX : Y ≤ X)
    (hYne : (Y : Set (G → A)).Nonempty) : Y = X := by
  rcases hX.eq_bot_or_eq_of_le Y hYX with rfl | rfl
  · simp at hYne
  · rfl

end AperiodicMinimal

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- A `2`-tile checkerboard Wang tile set on `Bool` with colors in `Bool`:
`false` has `(E, N, W, S) = (true, true, false, false)` and `true` has `(false, false, true, true)`.
Neither tile can tile horizontally or vertically beside itself, yet together they tile `ℤ × ℤ`. -/
@[expose]
def checkerTiles : Bool → WangTile Bool Bool
  | false => ⟨true, true, false, false⟩
  | true => ⟨false, false, true, true⟩

/-- Definitional expansion of `checkerTiles`. -/
theorem checkerTiles_def (b : Bool) :
    checkerTiles b = if b then ⟨false, false, true, true⟩ else ⟨true, true, false, false⟩ := by
  cases b <;> rfl

@[simp, grind =]
theorem checkerTiles_false : checkerTiles false = ⟨true, true, false, false⟩ := rfl

@[simp, grind =]
theorem checkerTiles_true : checkerTiles true = ⟨false, false, true, true⟩ := rfl

/-- Periodic checkerboard configuration on `ℤ × ℤ` witnessing nonemptiness of
`wangShift checkerTiles`. -/
@[expose]
def checkerConfig (p : ℤ × ℤ) : Bool :=
  decide ((p.1 + p.2) % 2 = 0)

/-- Definitional expansion of `checkerConfig`. -/
theorem checkerConfig_def (p : ℤ × ℤ) :
    checkerConfig p = decide ((p.1 + p.2) % 2 = 0) := rfl

/-- Pointwise formula for `checkerConfig`. -/
@[grind =]
theorem checkerConfig_apply (p : ℤ × ℤ) :
    checkerConfig p = decide ((p.1 + p.2) % 2 = 0) := rfl

/-- `checkerConfig` is a valid tiling in `wangShift checkerTiles`. -/
theorem checkerConfig_mem_wangShift : checkerConfig ∈ wangShift checkerTiles := by
  rw [mem_wangShift_iff, WangTile.isTiling_iff]
  intro p
  have hstep : checkerConfig (p + (1, 0)) = !checkerConfig p ∧
      checkerConfig (p + (0, 1)) = !checkerConfig p := by
    simp only [checkerConfig_apply, Prod.fst_add, Prod.snd_add]
    by_cases h : (p.1 + p.2) % 2 = 0
    · have h1 : (p.1 + 1 + p.2) % 2 ≠ 0 := by omega
      have h2 : (p.1 + (p.2 + 1)) % 2 ≠ 0 := by omega
      simp [h, h1, h2]
    · have h1 : (p.1 + 1 + p.2) % 2 = 0 := by omega
      have h2 : (p.1 + (p.2 + 1)) % 2 = 0 := by omega
      simp [h, h1, h2]
  rcases hstep with ⟨hx, hy⟩
  rw [hx, hy]
  cases checkerConfig p <;> simp

/-- Positive witness: `wangShift checkerTiles` is a nonempty proper subshift of finite type. -/
theorem exists_proper_wangShift_isOfFiniteType :
    ⊥ < wangShift checkerTiles ∧ wangShift checkerTiles < ⊤ ∧
      (wangShift checkerTiles).IsOfFiniteType := by
  refine ⟨bot_lt_iff_ne_bot.mpr (Subshift.coe_nonempty.mp ⟨_, checkerConfig_mem_wangShift⟩),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_, wangShift_isOfFiniteType checkerTiles⟩
  have hconst : (fun _ : ℤ × ℤ ↦ false) ∈ wangShift checkerTiles := by
    rw [htop]
    exact Subshift.mem_top _
  have h0 := (mem_wangShift_iff.mp hconst).east_eq (0, 0)
  simp at h0

/-- Negative witness for `IsAperiodicSubshift`: `wangShift checkerTiles` is not aperiodic since
`checkerConfig` is `(2, 0)`-periodic. -/
theorem not_isAperiodicSubshift_wangShift_checkerTiles :
    ¬ IsAperiodicSubshift (wangShift checkerTiles) := by
  intro h
  have hper : shift ((2 : ℤ), (0 : ℤ)) checkerConfig = checkerConfig := by
    ext p
    simp only [shift_apply, checkerConfig_apply, Prod.fst_add, Prod.snd_add]
    congr 1
    exact propext (by omega)
  have hzero := h.eq_zero_of_shift_eq checkerConfig checkerConfig_mem_wangShift (2, 0) hper
  simp at hzero

/-- Non-identity self-equivalence of `checkerTiles` obtained by swapping both tiles and colors. -/
@[expose]
def checkerFlipEquiv : WangTile.Equiv checkerTiles checkerTiles where
  tileEquiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  ewColorEquiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  nsColorEquiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  map_east b := by cases b <;> rfl
  map_north b := by cases b <;> rfl
  map_west b := by cases b <;> rfl
  map_south b := by cases b <;> rfl

/-- The conjugacy induced by `checkerFlipEquiv` is distinct from `SubshiftEquiv.refl`. -/
theorem checkerFlipEquiv_toSubshiftEquiv_ne_refl :
    checkerFlipEquiv.toSubshiftEquiv ≠ SubshiftEquiv.refl (wangShift checkerTiles) := by
  intro h
  have h0 := congrArg (fun e ↦ ((e ⟨checkerConfig, checkerConfig_mem_wangShift⟩ :
    wangShift checkerTiles) : (ℤ × ℤ) → Bool) (0, 0)) h
  simp [checkerFlipEquiv] at h0

/-- An incompatible `1`-tile Wang tile set on `Unit` with `east = true ≠ false = west`. -/
@[expose]
def incompatibleOneTile : Unit → WangTile Bool Bool :=
  fun _ ↦ ⟨true, false, false, false⟩

/-- Definitional expansion of `incompatibleOneTile`. -/
theorem incompatibleOneTile_def (u : Unit) :
    incompatibleOneTile u = ⟨true, false, false, false⟩ := rfl

/-- Pointwise evaluation of `incompatibleOneTile`. -/
@[grind =]
theorem incompatibleOneTile_apply (u : Unit) :
    incompatibleOneTile u = ⟨true, false, false, false⟩ := rfl

/-- Negative witness: `wangShift incompatibleOneTile` is empty (`⊥`). -/
theorem wangShift_incompatibleOneTile_eq_bot : wangShift incompatibleOneTile = ⊥ := by
  rw [← Subshift.coe_eq_empty]
  ext x
  simp only [SetLike.mem_coe, mem_empty_iff_false, iff_false]
  intro hx
  have h0 := (mem_wangShift_iff.mp hx).east_eq (0, 0)
  simp [incompatibleOneTile_apply] at h0

/-- A `2`-tile Wang tile set on `Fin 2` with colors in `Fin 3` admitting a valid `2 × 2` block
`⟨0, 1, 0, 1⟩`, yet having no global tiling because `1` has no valid right neighbor and `0` has no
valid left neighbor. -/
@[expose]
def deadEndTwoTiles : Fin 2 → WangTile (Fin 3) (Fin 3) :=
  fun i ↦ if i = 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 1, 0⟩

/-- Definitional expansion of `deadEndTwoTiles`. -/
theorem deadEndTwoTiles_def (i : Fin 2) :
    deadEndTwoTiles i = if i = 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 1, 0⟩ := rfl

@[simp, grind =]
theorem deadEndTwoTiles_zero : deadEndTwoTiles 0 = ⟨1, 0, 0, 0⟩ := rfl

@[simp, grind =]
theorem deadEndTwoTiles_one : deadEndTwoTiles 1 = ⟨2, 0, 1, 0⟩ := rfl

/-- `deadEndTwoTiles` admits the valid `2 × 2` block `⟨0, 1, 0, 1⟩`. -/
theorem valid2x2_deadEndTwoTiles_nonempty :
    (WangTile.valid2x2 deadEndTwoTiles).Nonempty :=
  ⟨⟨0, 1, 0, 1⟩, by decide⟩

/-- One step of `2 × 2` arc-consistency pruning eliminates all blocks of `deadEndTwoTiles`. -/
theorem prune2x2Step_valid2x2_deadEndTwoTiles :
    WangTile.prune2x2Step (WangTile.valid2x2 deadEndTwoTiles) = ∅ := by
  decide

/-- Negative witness via the `2 × 2` pruning engine: `wangShift deadEndTwoTiles = ⊥` even though
`valid2x2 deadEndTwoTiles` is nonempty. -/
theorem wangShift_deadEndTwoTiles_eq_bot : wangShift deadEndTwoTiles = ⊥ :=
  wangShift_eq_bot_of_iterate_prune2x2Step_eq_empty (k := 1)
    prune2x2Step_valid2x2_deadEndTwoTiles

/-- Positive witness for `IsMinimalSubshift`: the singleton monochromatic protoset
`{⟨(), (), (), ()⟩}` has a minimal Wang shift consisting solely of the constant configuration. -/
theorem isMinimalSubshift_monochromaticProtoset :
    IsMinimalSubshift (wangProtosetShift ({⟨(), (), (), ()⟩} : Finset (WangTile Unit Unit))) := by
  let t₀ : WangTile Unit Unit := ⟨(), (), (), ()⟩
  have hconst : (fun _ : ℤ × ℤ ↦ t₀) ∈ wangProtosetShift ({t₀} : Finset (WangTile Unit Unit)) := by
    rw [mem_wangProtosetShift_iff, isMatchingWangConfig_iff]
    exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨⟨_, hconst⟩, fun Y hYX ↦ ?_⟩
  rcases (Y : Set (ℤ × ℤ → WangTile Unit Unit)).eq_empty_or_nonempty with hY | ⟨y, hy⟩
  · exact Or.inl (Subshift.coe_eq_empty.mp hY)
  · right
    refine le_antisymm hYX fun z _ ↦ ?_
    have hyz : y = z := funext fun _ ↦ by ext
    exact hyz ▸ hy

/-- Infinite translation Wang tile family indexed by `ℤ × ℤ`, where tile `t` has colors
`(t + (1, 0), t + (0, 1), t, t)`. -/
def translationTiles : (ℤ × ℤ) → WangTile (ℤ × ℤ) (ℤ × ℤ) :=
  fun t ↦ ⟨t + (1, 0), t + (0, 1), t, t⟩

/-- Definitional expansion of `translationTiles`. -/
theorem translationTiles_def (t : ℤ × ℤ) :
    translationTiles t = ⟨t + (1, 0), t + (0, 1), t, t⟩ := by rfl

private theorem z2_add_step_eq (f : ℤ → ℤ × ℤ) (d : ℤ × ℤ)
    (hf : ∀ k : ℤ, f (k + 1) = f k + d) (k : ℤ) :
    f k = f 0 + (k * d.1, k * d.2) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [hf, ih]
    ext <;> simp [Int.add_mul, add_assoc]
  | pred m ih =>
    have h := hf (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega] at h
    rw [eq_sub_of_add_eq h.symm, ih]
    ext <;> simp [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, add_assoc]

/-- Positive nonempty witness for `IsAperiodicSubshift`: `wangShift translationTiles` is nonempty
and aperiodic. -/
theorem isAperiodicSubshift_wangShift_translationTiles :
    (wangShift translationTiles : Set (ℤ × ℤ → ℤ × ℤ)).Nonempty ∧
      IsAperiodicSubshift (wangShift translationTiles) := by
  refine ⟨⟨id, fun n ↦ ⟨rfl, rfl⟩⟩, ⟨fun x hx g hg ↦ ?_⟩⟩
  have hx1 : ∀ n : ℤ × ℤ, x (n + (1, 0)) = x n + (1, 0) := fun n ↦ by
    simpa [translationTiles] using ((mem_wangShift_iff.mp hx).east_eq n).symm
  have hx2 : ∀ n : ℤ × ℤ, x (n + (0, 1)) = x n + (0, 1) := fun n ↦ by
    simpa [translationTiles] using ((mem_wangShift_iff.mp hx).north_eq n).symm
  have ha : ∀ a : ℤ, x (a, 0) = x (0, 0) + (a, 0) := fun a ↦ by
    simpa using z2_add_step_eq (fun k ↦ x (k, 0)) (1, 0)
      (fun k ↦ by simpa [Prod.mk_add_mk] using hx1 (k, 0)) a
  have hb : ∀ a b : ℤ, x (a, b) = x (a, 0) + (0, b) := fun a b ↦ by
    simpa using z2_add_step_eq (fun k ↦ x (a, k)) (0, 1)
      (fun k ↦ by simpa [Prod.mk_add_mk] using hx2 (a, k)) b
  have h0 : shift g x (0, 0) = x (0, 0) := congrFun hg (0, 0)
  rw [shift_apply, show g + (0, 0) = g from add_zero g] at h0
  rcases g with ⟨ga, gb⟩
  have hsum : ((ga, (0 : ℤ)) + (0, gb)) = (ga, gb) := by ext <;> simp
  rw [hb ga gb, ha ga, add_assoc, hsum] at h0
  exact add_eq_left.mp h0

end Witnesses

end PaperLib.SymbolicDynamics.FullShift
