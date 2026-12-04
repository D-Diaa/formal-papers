module

public import PaperLib.Order.Frame.CompletelyRegularIdeal
public import PaperLib.Logic.NonClassical.EsakiaCategory
public import Mathlib.Topology.Separation.CompletelyRegular

import PaperLib.Logic.NonClassical.EsakiaDuality
import PaperLib.Order.Frame.CompactRegular
import PaperLib.Order.Frame.Point
import PaperLib.Order.Frame.Regular
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Topology.Category.CompHaus.Frm
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Hom.Esakia
import Mathlib.Topology.Order.Priestley
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# Pointfree Complete Regularity, Stone--Čech Compactification, and Esakia Duality

This module establishes the pointfree theory of completely regular frames, the Banaschewski--Mulvey
localic Stone--Čech compactification via completely regular ideals, spatiality and categorical
duality for compact regular frames, and Esakia duality with correspondence theorems for classical,
Gödel--Dummett, and Jankov--De Morgan intermediate intuitionistic logics.

## Main declarations

- `Topology.PackingSuslinLocale.IsCompletelyRegularFrame`: complete regularity predicate on frames,
  with equivalences `isCompletelyRegularFrame_def`, `isCompletelyRegularFrame_iff`,
  `IsCompletelyRegularFrame.isRegularFrame`, `isCompletelyRegularFrame_of_compact_regular`,
  `isCompletelyRegularFrame_of_completeBooleanAlgebra`, `IsCompletelyRegularFrame.of_orderIso`,
  and the pointfree Urysohn characterization
  `isCompletelyRegularFrame_opens_iff_completelyRegularSpace` /
  `isCompletelyRegularFrame_opens_of_t35Space`.
- `Topology.PackingSuslinLocale.counitHom_eq_bot_iff`,
  `Topology.PackingSuslinLocale.isCompletelyRegularFrame_iff_counitHom_surjective`,
  `Topology.PackingSuslinLocale.stoneCechOrderIsoOfCompactRegular`,
  `Topology.PackingSuslinLocale.completelyRegularFrame_stoneCech_compact`: density, surjectivity,
  idempotence on compact regular frames, and the Banaschewski--Mulvey Stone--Čech compactification
  universal property connected to `Locale.krFrmCoreflectionAdj`.
- `Topology.PackingSuslinLocale.regularCompactFrame_isSpatial_points`,
  `Topology.PackingSuslinLocale.exists_nontrivial_completelyRegularFrame_not_isSpatial`:
  spatiality of compact regular frames, `KRFrmCat ≌ CompHausᵒᵖ`, and the non-spatial atomless
  Boolean example `TopologicalSpace.Opens.regularOpensSublocale ℚ`.
- `Topology.PackingSuslinLocale.esakiaDuality_heytingAlgebra_priestley`,
  `Topology.PackingSuslinLocale.esakia_boolean_iff_discrete_order`,
  `Topology.PackingSuslinLocale.esakia_goedelDummett_iff_linear_upsets`,
  `Topology.PackingSuslinLocale.esakia_jankovDeMorgan_iff_directed_upsets`:
  Esakia duality and intermediate intuitionistic logic correspondence theorems for `CPC`, `LC`,
  and `KC`, together with dual formulations on compact Esakia spaces.
- Concrete examples for `Bool`, `Fin 3`, and `TopologicalSpace.Opens.regularOpensSublocale ℚ`.
-/

public section

namespace Topology.PackingSuslinLocale

universe u

open CategoryTheory Order
open scoped EsakiaIso

/-! ### Section 1: Completely Regular Frames and Pointfree Urysohn Characterization -/

/-- A frame `L` is completely regular if every element `a : L` is the supremum of all elements
completely below it (`Order.CompletelyBelow x a`). -/
def IsCompletelyRegularFrame (L : Type*) [Order.Frame L] : Prop :=
  ∀ a : L, sSup {x : L | Order.CompletelyBelow x a} = a

/-- Definitional unfolding of `IsCompletelyRegularFrame`. -/
theorem isCompletelyRegularFrame_def {L : Type*} [Order.Frame L] :
    IsCompletelyRegularFrame L = (∀ a : L, sSup {x : L | Order.CompletelyBelow x a} = a) := by
  rfl

/-- Characterization of `IsCompletelyRegularFrame` by the defining supremum identity. -/
theorem isCompletelyRegularFrame_iff {L : Type*} [Order.Frame L] :
    IsCompletelyRegularFrame L ↔ ∀ a : L, sSup {x : L | Order.CompletelyBelow x a} = a := by
  rfl

/-- Every element of a completely regular frame equals the supremum of the elements completely
below it. -/
theorem IsCompletelyRegularFrame.sSup_completelyBelow {L : Type*} [Order.Frame L]
    (hL : IsCompletelyRegularFrame L) (a : L) :
    sSup {x : L | Order.CompletelyBelow x a} = a := by
  exact hL a

/-- In any frame, `sSup {x | CompletelyBelow x a} ≤ a`, so complete regularity is equivalent to the
reverse inequality `a ≤ sSup {x | CompletelyBelow x a}` for every `a`. -/
theorem isCompletelyRegularFrame_iff_le_sSup {L : Type*} [Order.Frame L] :
    IsCompletelyRegularFrame L ↔ ∀ a : L, a ≤ sSup {x : L | Order.CompletelyBelow x a} := by
  rw [isCompletelyRegularFrame_iff]
  refine ⟨fun h a ↦ (h a).symm.le, fun h a ↦ le_antisymm ?_ (h a)⟩
  exact sSup_le fun _ hx ↦ hx.le

/-- Every completely regular frame is regular. -/
theorem IsCompletelyRegularFrame.isRegularFrame {L : Type*} [Order.Frame L]
    (hL : IsCompletelyRegularFrame L) : Order.IsRegularFrame L := by
  rw [Order.isRegularFrame_iff]
  intro a
  refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le)
  calc a = sSup {x : L | Order.CompletelyBelow x a} := (hL.sSup_completelyBelow a).symm
    _ ≤ sSup {x : L | Order.RatherBelow x a} :=
        sSup_le_sSup fun _ hx ↦ hx.ratherBelow

/-- Every compact regular frame is completely regular, via pointfree Urysohn interpolation
(`Order.RatherBelow.completelyBelow`). -/
theorem isCompletelyRegularFrame_of_compact_regular {L : Type*} [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] : IsCompletelyRegularFrame L := by
  rw [isCompletelyRegularFrame_iff_le_sSup]
  intro a
  calc a = sSup {x : L | Order.RatherBelow x a} := Order.IsRegularFrame.eq_sSup_ratherBelow a
    _ ≤ sSup {x : L | Order.CompletelyBelow x a} :=
        sSup_le_sSup fun _ hx ↦ hx.completelyBelow

/-- Every complete Boolean algebra is a completely regular frame. -/
theorem isCompletelyRegularFrame_of_completeBooleanAlgebra {B : Type*}
    [CompleteBooleanAlgebra B] : IsCompletelyRegularFrame B := by
  rw [isCompletelyRegularFrame_iff_le_sSup]
  intro a
  refine le_sSup ?_
  change Order.CompletelyBelow a a
  rw [Order.completelyBelow_def]
  refine ⟨fun _ ↦ a, rfl, rfl, fun _ _ _ _ _ ↦ ?_⟩
  rw [Order.ratherBelow_iff]
  exact compl_sup_eq_top

/-- An order isomorphism of frames preserves the rather-below relation. -/
private theorem orderIso_map_ratherBelow {L M : Type*} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) {a b : L} (h : Order.RatherBelow a b) : Order.RatherBelow (e a) (e b) := by
  let f : FrameHom L M :=
    { toFun := e
      map_inf' := e.map_inf
      map_top' := e.map_top
      map_sSup' := fun s ↦ by rw [e.map_sSup, sSup_image] }
  exact f.map_ratherBelow h

/-- An order isomorphism of frames preserves the completely-below relation. -/
theorem orderIso_map_completelyBelow {L M : Type*} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) {a b : L} (h : Order.CompletelyBelow a b) :
    Order.CompletelyBelow (e a) (e b) := by
  rw [Order.completelyBelow_def] at h ⊢
  obtain ⟨g, h0, h1, hstep⟩ := h
  exact ⟨fun q ↦ e (g q), by simp [h0], by simp [h1],
    fun _ _ hp hpq hq ↦ orderIso_map_ratherBelow e (hstep hp hpq hq)⟩

/-- Complete regularity of frames is preserved under order isomorphisms. -/
theorem IsCompletelyRegularFrame.of_orderIso {L M : Type*} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) (hL : IsCompletelyRegularFrame L) : IsCompletelyRegularFrame M := by
  rw [isCompletelyRegularFrame_iff_le_sSup]
  intro b
  let a : L := e.symm b
  have ha : e a = b := e.apply_symm_apply b
  calc b = e a := ha.symm
    _ = e (sSup {x : L | Order.CompletelyBelow x a}) := by
        rw [hL.sSup_completelyBelow a]
    _ = sSup (e '' {x : L | Order.CompletelyBelow x a}) := by rw [e.map_sSup, sSup_image]
    _ ≤ sSup {y : M | Order.CompletelyBelow y b} := by
        refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact le_sSup (ha ▸ orderIso_map_completelyBelow e hx)

/-- From any continuous function `f : X → ℝ` taking value `1` on `Uᶜ`, the sublevel open
`{y | f y < 1 / 2}` is completely below `U` in `TopologicalSpace.Opens X`, witnessed by an explicit
rational interpolating scale `ℚ → Opens X`. -/
theorem completelyBelow_opens_of_continuous_zero_one {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} {f : X → ℝ} (hf : Continuous f)
    (hU : Set.EqOn f 1 (U : Set X)ᶜ) :
    Order.CompletelyBelow
      (⟨{y : X | f y < (1 : ℝ) / 2}, isOpen_lt hf continuous_const⟩ : TopologicalSpace.Opens X)
      U := by
  classical
  let scale : ℚ → TopologicalSpace.Opens X := fun q ↦
    if hq : q < 1 then
      ⟨{y : X | f y < (1 + (q : ℝ)) / 2}, isOpen_lt hf continuous_const⟩
    else U
  rw [Order.completelyBelow_def]
  refine ⟨scale, ?_, ?_, ?_⟩
  · ext y
    have h01 : (0 : ℚ) < 1 := by norm_num
    simp [scale, h01]
  · ext y
    simp [scale]
  · intro p q hp hpq hq
    rw [TopologicalSpace.Opens.ratherBelow_iff]
    have hp1 : p < 1 := lt_of_lt_of_le hpq hq
    have hscale_p : (scale p : Set X) = {y : X | f y < (1 + (p : ℝ)) / 2} := by
      simp [scale, hp1]
    have hcl_sub : closure (scale p : Set X) ⊆ {y : X | f y ≤ (1 + (p : ℝ)) / 2} := by
      rw [hscale_p]
      exact closure_minimal (fun y (hy : f y < (1 + (p : ℝ)) / 2) ↦ le_of_lt hy)
        (isClosed_le hf continuous_const)
    intro y hy
    have hfy : f y ≤ (1 + (p : ℝ)) / 2 := hcl_sub hy
    by_cases hq1 : q < 1
    · have hscale_q : (scale q : Set X) = {z : X | f z < (1 + (q : ℝ)) / 2} := by
        simp [scale, hq1]
      rw [hscale_q]
      change f y < (1 + (q : ℝ)) / 2
      have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      linarith
    · have hscale_q : (scale q : Set X) = (U : Set X) := by simp [scale, hq1]
      rw [hscale_q]
      by_contra hyU
      have hfy1 : f y = 1 := hU hyU
      have hp1R : (p : ℝ) < 1 := by exact_mod_cast hp1
      linarith

/-- In a normal topological space, Urysohn's lemma (`exists_continuous_zero_one_of_isClosed`)
produces for any closed subset `s ⊆ U` an open neighborhood `V` of `s` completely below `U`. -/
theorem exists_completelyBelow_opens_of_normalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {s : Set X} {U : TopologicalSpace.Opens X} (hs : IsClosed s)
    (hsU : s ⊆ (U : Set X)) :
    ∃ V : TopologicalSpace.Opens X, s ⊆ (V : Set X) ∧ Order.CompletelyBelow V U := by
  have hdisj : Disjoint s (U : Set X)ᶜ := Set.disjoint_compl_right_iff_subset.mpr hsU
  obtain ⟨f, hfs, hfU, _⟩ :=
    exists_continuous_zero_one_of_isClosed hs U.isOpen.isClosed_compl hdisj
  let V : TopologicalSpace.Opens X := ⟨{y : X | f y < (1 : ℝ) / 2}, isOpen_lt f.continuous
    continuous_const⟩
  refine ⟨V, fun x hx ↦ ?_, completelyBelow_opens_of_continuous_zero_one f.continuous hfU⟩
  change f x < (1 : ℝ) / 2
  rw [hfs hx]
  norm_num

/-- Auxiliary scale-to-function construction: a rational interpolating scale `g : ℚ → Opens X`
yields a continuous function `X → unitInterval` vanishing on `g 0` and equal to `1` outside
`g 1`. -/
private theorem exists_continuous_unitInterval_of_completelyBelow {X : Type*} [TopologicalSpace X]
    {V U : TopologicalSpace.Opens X} (hVU : Order.CompletelyBelow V U) :
    ∃ f : X → unitInterval,
      Continuous f ∧ Set.EqOn f 0 (V : Set X) ∧ Set.EqOn f 1 (U : Set X)ᶜ := by
  rw [Order.completelyBelow_def] at hVU
  obtain ⟨g, hg0, hg1, hgstep⟩ := hVU
  have hg_mono : ∀ ⦃p q : ℚ⦄, 0 ≤ p → p ≤ q → q ≤ 1 → (g p : Set X) ⊆ (g q : Set X) := by
    intro p q hp hpq hq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact Set.Subset.rfl
    · exact subset_closure.trans ((TopologicalSpace.Opens.ratherBelow_iff).mp (hgstep hp hlt hq))
  let S : X → Set ℝ := fun y ↦
    {t : ℝ | ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ y ∈ g r ∧ t = (r : ℝ)} ∪ {1}
  let φ : X → ℝ := fun y ↦ sInf (S y)
  have hS_bdd : ∀ y, BddBelow (S y) := fun y ↦ ⟨0, by
    rintro t (⟨r, hr0, _, _, rfl⟩ | rfl)
    · exact_mod_cast hr0
    · norm_num⟩
  have hS_ne : ∀ y, (S y).Nonempty := fun y ↦ ⟨1, Or.inr rfl⟩
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦ le_csInf (hS_ne y) fun t ht ↦ by
    rcases ht with ⟨r, hr0, _, _, rfl⟩ | rfl
    · exact_mod_cast hr0
    · norm_num
  have hφ_le_one : ∀ y, φ y ≤ 1 := fun y ↦ csInf_le (hS_bdd y) (Or.inr rfl)
  have hφ_lt_iff : ∀ (a : ℝ), a ≤ 1 → ∀ y,
      φ y < a ↔ ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ (r : ℝ) < a ∧ y ∈ g r := by
    intro a ha y
    constructor
    · intro hlt
      obtain ⟨t, ht, hta⟩ := (csInf_lt_iff (hS_bdd y) (hS_ne y)).mp hlt
      rcases ht with ⟨r, hr0, hr1, hyr, rfl⟩ | rfl
      · exact ⟨r, hr0, hr1, hta, hyr⟩
      · linarith
    · rintro ⟨r, hr0, hr1, hra, hyr⟩
      exact lt_of_le_of_lt (csInf_le (hS_bdd y) (Or.inl ⟨r, hr0, hr1, hyr, rfl⟩)) hra
  have hφ_gt_iff : ∀ (a : ℝ), 0 ≤ a → a < 1 → ∀ y,
      a < φ y ↔ ∃ r : ℚ, 0 ≤ r ∧ r < 1 ∧ a < (r : ℝ) ∧ y ∉ closure (g r : Set X) := by
    intro a ha0 ha1 y
    constructor
    · intro hlt
      have ham : a < min (φ y) 1 := lt_min hlt ha1
      obtain ⟨r, har, hrm⟩ := exists_rat_btwn ham
      obtain ⟨s, hrs, hsm⟩ := exists_rat_btwn hrm
      have hr0 : (0 : ℚ) ≤ r := by
        have : (0 : ℝ) ≤ (r : ℝ) := le_trans ha0 har.le
        exact_mod_cast this
      have hrsQ : r < s := by exact_mod_cast hrs
      have hs1 : s < 1 := by
        have : (s : ℝ) < 1 := lt_of_lt_of_le hsm (min_le_right _ _)
        exact_mod_cast this
      have hr1 : r < 1 := lt_trans hrsQ hs1
      refine ⟨r, hr0, hr1, har, fun hycl ↦ ?_⟩
      have hys : y ∈ g s :=
        (TopologicalSpace.Opens.ratherBelow_iff).mp (hgstep hr0 hrsQ hs1.le) hycl
      have hφ_le_s : φ y ≤ (s : ℝ) :=
        csInf_le (hS_bdd y) (Or.inl ⟨s, (le_trans hr0 hrsQ.le), hs1.le, hys, rfl⟩)
      have hs_lt_φ : (s : ℝ) < φ y := lt_of_lt_of_le hsm (min_le_left _ _)
      linarith
    · rintro ⟨r, hr0, hr1, har, hycl⟩
      have hr_le_φ : (r : ℝ) ≤ φ y := by
        refine le_csInf (hS_ne y) ?_
        rintro t (⟨q, hq0, hq1, hyq, rfl⟩ | rfl)
        · by_contra hlt
          push Not at hlt
          have hqr : q ≤ r := le_of_lt (by exact_mod_cast hlt)
          exact hycl (subset_closure (hg_mono hq0 hqr hr1.le hyq))
        · exact_mod_cast hr1.le
      exact lt_of_lt_of_le har hr_le_φ
  have hφ_cont : Continuous φ := by
    rw [OrderTopology.topology_eq_generate_intervals (α := ℝ), Preorder.topology,
      continuous_generateFrom_iff]
    rintro _ ⟨a, rfl | rfl⟩
    · by_cases ha0 : a < 0
      · have heq : φ ⁻¹' Set.Ioi a = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ lt_of_lt_of_le ha0 (hφ_nonneg y)
        rw [heq]
        exact isOpen_univ
      · push Not at ha0
        by_cases ha1 : a < 1
        · have heq : φ ⁻¹' Set.Ioi a =
              ⋃ r : {r : ℚ // 0 ≤ r ∧ r < 1 ∧ a < (r : ℝ)}, (closure (g r.1 : Set X))ᶜ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_compl_iff,
              Subtype.exists]
            rw [hφ_gt_iff a ha0 ha1 y]
            constructor
            · rintro ⟨r, hr0, hr1, har, hycl⟩
              exact ⟨r, ⟨hr0, hr1, har⟩, hycl⟩
            · rintro ⟨r, ⟨hr0, hr1, har⟩, hycl⟩
              exact ⟨r, hr0, hr1, har, hycl⟩
          rw [heq]
          exact isOpen_iUnion fun r ↦ isClosed_closure.isOpen_compl
        · push Not at ha1
          have heq : φ ⁻¹' Set.Ioi a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
            have := hφ_le_one y
            simp only [Set.mem_preimage, Set.mem_Ioi] at hy
            linarith
          rw [heq]
          exact isOpen_empty
    · by_cases ha : a ≤ 1
      · have heq : φ ⁻¹' Set.Iio a =
            ⋃ r : {r : ℚ // 0 ≤ r ∧ r ≤ 1 ∧ (r : ℝ) < a}, (g r.1 : Set X) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Subtype.exists]
          rw [hφ_lt_iff a ha y]
          constructor
          · rintro ⟨r, hr0, hr1, hra, hyr⟩
            exact ⟨r, ⟨hr0, hr1, hra⟩, hyr⟩
          · rintro ⟨r, ⟨hr0, hr1, hra⟩, hyr⟩
            exact ⟨r, hr0, hr1, hra, hyr⟩
        rw [heq]
        exact isOpen_iUnion fun r ↦ (g r.1).isOpen
      · push Not at ha
        have heq : φ ⁻¹' Set.Iio a = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ lt_of_le_of_lt (hφ_le_one y) ha
        rw [heq]
        exact isOpen_univ
  refine ⟨fun y ↦ ⟨φ y, hφ_nonneg y, hφ_le_one y⟩, hφ_cont.subtype_mk _, ?_, ?_⟩
  · intro y hy
    apply Subtype.ext
    change φ y = 0
    refine le_antisymm ?_ (hφ_nonneg y)
    have hy0 : y ∈ g 0 := hg0.symm ▸ hy
    exact csInf_le (hS_bdd y) (Or.inl ⟨0, le_rfl, zero_le_one, hy0, by norm_num⟩)
  · intro y hyU
    apply Subtype.ext
    change φ y = 1
    refine le_antisymm (hφ_le_one y) (le_csInf (hS_ne y) ?_)
    rintro t (⟨r, hr0, hr1, hyr, rfl⟩ | rfl)
    · exfalso
      have hy1 : y ∈ g 1 := hg_mono hr0 hr1 le_rfl hyr
      exact hyU (hg1 ▸ hy1)
    · exact le_rfl

/-- Pointfree Urysohn characterization of completely regular topological spaces: the frame of opens
`TopologicalSpace.Opens X` is completely regular if and only if `X` is a completely regular
topological space. -/
theorem isCompletelyRegularFrame_opens_iff_completelyRegularSpace {X : Type*}
    [TopologicalSpace X] :
    IsCompletelyRegularFrame (TopologicalSpace.Opens X) ↔ CompletelyRegularSpace X := by
  constructor
  · intro hcr
    rw [completelyRegularSpace_iff_isOpen]
    intro x U hU hx
    let Uo : TopologicalSpace.Opens X := ⟨U, hU⟩
    have hsup : sSup {V : TopologicalSpace.Opens X | Order.CompletelyBelow V Uo} = Uo :=
      hcr.sSup_completelyBelow Uo
    have hxsup : x ∈ sSup {V : TopologicalSpace.Opens X | Order.CompletelyBelow V Uo} :=
      hsup.symm ▸ hx
    rw [TopologicalSpace.Opens.mem_sSup] at hxsup
    obtain ⟨V, hVU, hxV⟩ := hxsup
    obtain ⟨f, hfcont, hfV, hfU⟩ := exists_continuous_unitInterval_of_completelyBelow hVU
    exact ⟨f, hfcont, hfV hxV, hfU⟩
  · intro hcr
    rw [isCompletelyRegularFrame_iff_le_sSup]
    intro U x hx
    obtain ⟨f, hfcont, hfx, hfU⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x U U.isOpen hx
    let g : X → ℝ := fun y ↦ (f y : ℝ)
    have hgcont : Continuous g := continuous_subtype_val.comp hfcont
    have hgU : Set.EqOn g 1 (U : Set X)ᶜ := fun y hy ↦ by
      change ((f y : unitInterval) : ℝ) = 1
      rw [hfU hy]
      rfl
    have hcb := completelyBelow_opens_of_continuous_zero_one (U := U) hgcont hgU
    rw [TopologicalSpace.Opens.mem_sSup]
    refine ⟨⟨{y : X | g y < (1 : ℝ) / 2}, isOpen_lt hgcont continuous_const⟩, hcb, ?_⟩
    change ((f x : unitInterval) : ℝ) < (1 : ℝ) / 2
    rw [hfx]
    norm_num

/-- For every Tychonoff (`T35Space`) topological space `X`, its frame of open sets
`TopologicalSpace.Opens X` is a completely regular frame. -/
theorem isCompletelyRegularFrame_opens_of_t35Space {X : Type*} [TopologicalSpace X]
    [T35Space X] : IsCompletelyRegularFrame (TopologicalSpace.Opens X) :=
  isCompletelyRegularFrame_opens_iff_completelyRegularSpace.mpr inferInstance

/-! ### Section 2: Banaschewski--Mulvey Localic Stone--Čech Compactification (`β L`) -/

/-- The Stone--Čech counit `counitHom L : FrameHom (CompletelyRegularIdeal L) L` is dense:
its kernel is trivial (`counitHom L I = ⊥ ↔ I = ⊥`). -/
theorem counitHom_eq_bot_iff {L : Type u} [Order.Frame L]
    {I : Order.CompletelyRegularIdeal L} :
    Order.CompletelyRegularIdeal.counitHom L I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [Order.CompletelyRegularIdeal.counitHom_apply] at h
    ext x
    rw [Order.CompletelyRegularIdeal.mem_bot]
    constructor
    · intro hx
      exact le_bot_iff.mp (h ▸ le_sSup (SetLike.mem_coe.mpr hx))
    · rintro rfl
      exact I.bot_mem
  · rintro rfl
    exact map_bot (Order.CompletelyRegularIdeal.counitHom L)

/-- On a completely regular frame `L`, `counitHom L` evaluates every completely regular principal
ideal `crPrincipal a` back to `a`. -/
theorem counitHom_crPrincipal {L : Type u} [Order.Frame L] (hL : IsCompletelyRegularFrame L)
    (a : L) :
    Order.CompletelyRegularIdeal.counitHom L (Order.CompletelyRegularIdeal.crPrincipal a) = a := by
  rw [Order.CompletelyRegularIdeal.counitHom_apply]
  have hset : (Order.CompletelyRegularIdeal.crPrincipal a : Set L) =
      {x : L | Order.CompletelyBelow x a} := by
    ext x
    exact Order.CompletelyRegularIdeal.mem_crPrincipal
  rw [hset]
  exact hL.sSup_completelyBelow a

/-- A frame `L` is completely regular if and only if the Banaschewski--Mulvey Stone--Čech counit
`counitHom L : FrameHom (CompletelyRegularIdeal L) L` is surjective. -/
theorem isCompletelyRegularFrame_iff_counitHom_surjective {L : Type u} [Order.Frame L] :
    IsCompletelyRegularFrame L ↔
      Function.Surjective (Order.CompletelyRegularIdeal.counitHom L) := by
  constructor
  · intro hcr a
    exact ⟨Order.CompletelyRegularIdeal.crPrincipal a, counitHom_crPrincipal hcr a⟩
  · intro hsurj
    rw [isCompletelyRegularFrame_iff_le_sSup]
    intro a
    obtain ⟨I, hI⟩ := hsurj a
    rw [Order.CompletelyRegularIdeal.counitHom_apply] at hI
    rw [← hI]
    refine sSup_le fun x hx ↦ le_sSup ?_
    obtain ⟨y, hyI, hxy⟩ := I.exists_completelyBelow hx
    have hya : y ≤ sSup (I : Set L) := le_sSup (SetLike.mem_coe.mpr hyI)
    exact hxy.mono le_rfl hya

/-- The underlying `FrameHom` of the categorical coreflection counit
`Locale.krFrmCoreflectionAdj.counit.app (Frm.of L)` coincides with
`Order.CompletelyRegularIdeal.counitHom L`. -/
theorem krFrmCoreflectionAdj_counit_hom (L : Type u) [Order.Frame L] :
    (Locale.krFrmCoreflectionAdj.{u}.counit.app (Frm.of L)).hom =
      Order.CompletelyRegularIdeal.counitHom L := by
  ext I
  change Order.CompletelyRegularIdeal.counitHom L I = Order.CompletelyRegularIdeal.counitHom L I
  rfl

/-- For a compact regular frame `L`, `liftCompactRegular (FrameHom.id L)` is a left inverse to
`counitHom L`. -/
private theorem liftCompactRegular_id_comp_counitHom (L : Type u) [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] :
    (Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L)).comp
        (Order.CompletelyRegularIdeal.counitHom L) =
      FrameHom.id (Order.CompletelyRegularIdeal L) := by
  have hcomp :
      (Order.CompletelyRegularIdeal.counitHom L).comp
        ((Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L)).comp
          (Order.CompletelyRegularIdeal.counitHom L)) =
      Order.CompletelyRegularIdeal.counitHom L := by
    ext J
    exact DFunLike.congr_fun
      (Order.CompletelyRegularIdeal.counitHom_comp_liftCompactRegular (FrameHom.id L))
      (Order.CompletelyRegularIdeal.counitHom L J)
  have huniq1 := Order.CompletelyRegularIdeal.liftCompactRegular_unique
    (Order.CompletelyRegularIdeal.counitHom L)
    ((Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L)).comp
      (Order.CompletelyRegularIdeal.counitHom L)) hcomp
  have huniq2 := Order.CompletelyRegularIdeal.liftCompactRegular_unique
    (Order.CompletelyRegularIdeal.counitHom L)
    (FrameHom.id (Order.CompletelyRegularIdeal L)) (by ext J; rfl)
  exact huniq1.trans huniq2.symm

/-- For a compact regular frame `L`, the Stone--Čech compactification `CompletelyRegularIdeal L` is
order-isomorphic to `L` via `counitHom L` and `liftCompactRegular (FrameHom.id L)`. -/
noncomputable def stoneCechOrderIsoOfCompactRegular (L : Type u) [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] :
    Order.CompletelyRegularIdeal L ≃o L where
  toFun := Order.CompletelyRegularIdeal.counitHom L
  invFun := Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L)
  left_inv I := DFunLike.congr_fun (liftCompactRegular_id_comp_counitHom L) I
  right_inv a :=
    DFunLike.congr_fun
      (Order.CompletelyRegularIdeal.counitHom_comp_liftCompactRegular (FrameHom.id L)) a
  map_rel_iff' {I J} := by
    constructor
    · intro h
      have hmono := OrderHomClass.mono
        (Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L)) h
      have hid := liftCompactRegular_id_comp_counitHom L
      have hI := DFunLike.congr_fun hid I
      have hJ := DFunLike.congr_fun hid J
      simp only [FrameHom.comp_apply, FrameHom.id_apply] at hI hJ
      rw [← hI, ← hJ]
      exact hmono
    · intro h
      exact OrderHomClass.mono (Order.CompletelyRegularIdeal.counitHom L) h

/-- Definitional formula for `stoneCechOrderIsoOfCompactRegular`. -/
theorem stoneCechOrderIsoOfCompactRegular_def (L : Type u) [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] :
    ⇑(stoneCechOrderIsoOfCompactRegular L) = ⇑(Order.CompletelyRegularIdeal.counitHom L) := by
  rfl

/-- Application lemma for `stoneCechOrderIsoOfCompactRegular`. -/
@[simp] theorem stoneCechOrderIsoOfCompactRegular_apply (L : Type u) [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] (I : Order.CompletelyRegularIdeal L) :
    stoneCechOrderIsoOfCompactRegular L I = Order.CompletelyRegularIdeal.counitHom L I := by
  rfl

/-- Inverse application lemma for `stoneCechOrderIsoOfCompactRegular`. -/
@[simp] theorem stoneCechOrderIsoOfCompactRegular_symm_apply (L : Type u) [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] (a : L) :
    (stoneCechOrderIsoOfCompactRegular L).symm a =
      Order.CompletelyRegularIdeal.liftCompactRegular (FrameHom.id L) a := by
  rfl

/-- **Banaschewski--Mulvey Localic Stone--Čech Compactification Theorem.**
For every completely regular frame `L`:
1. `Order.CompletelyRegularIdeal L` is compact, regular, and completely regular;
2. `Order.CompletelyRegularIdeal.counitHom L` is dense (`counitHom L I = ⊥ ↔ I = ⊥`) and
   surjective (corresponding to a dense localic embedding `L ↪ β L`);
3. For every compact regular frame `M` and every `f : FrameHom M L`, there exists a unique
   `g : FrameHom M (Order.CompletelyRegularIdeal L)` satisfying `(counitHom L).comp g = f`;
4. This universal property realizes the coreflection adjunction
   `Locale.krFrmCoreflectionAdj : KRFrmProp.ι ⊣ krFrmCoreflector` whose counit at `Frm.of L` has
   underlying frame homomorphism `counitHom L`. -/
theorem completelyRegularFrame_stoneCech_compact {L : Type u} [Order.Frame L]
    (hL : IsCompletelyRegularFrame L) :
    Order.IsCompactFrame (Order.CompletelyRegularIdeal L) ∧
    Order.IsRegularFrame (Order.CompletelyRegularIdeal L) ∧
    IsCompletelyRegularFrame (Order.CompletelyRegularIdeal L) ∧
    (∀ I : Order.CompletelyRegularIdeal L,
      Order.CompletelyRegularIdeal.counitHom L I = ⊥ ↔ I = ⊥) ∧
    Function.Surjective (Order.CompletelyRegularIdeal.counitHom L) ∧
    (∀ {M : Type u} [Order.Frame M] [Order.IsCompactFrame M] [Order.IsRegularFrame M]
      (f : FrameHom M L),
      ∃! g : FrameHom M (Order.CompletelyRegularIdeal L),
        (Order.CompletelyRegularIdeal.counitHom L).comp g = f) ∧
    (Locale.krFrmCoreflectionAdj.{u}.counit.app (Frm.of L)).hom =
      Order.CompletelyRegularIdeal.counitHom L := by
  refine ⟨inferInstance, inferInstance, isCompletelyRegularFrame_of_compact_regular,
    fun _ ↦ counitHom_eq_bot_iff,
    isCompletelyRegularFrame_iff_counitHom_surjective.mp hL, ?_,
    krFrmCoreflectionAdj_counit_hom L⟩
  intro M _ _ _ f
  exact ⟨Order.CompletelyRegularIdeal.liftCompactRegular f,
    Order.CompletelyRegularIdeal.counitHom_comp_liftCompactRegular f,
    fun g hg ↦ Order.CompletelyRegularIdeal.liftCompactRegular_unique f g hg⟩

/-! ### Section 3: Spatiality of Compact Regular Frames and Categorical Anti-Equivalence -/

/-- **Spatiality of Compact Regular Frames and Compact Hausdorff Duality.**
Every compact regular frame `L` is spatial (`Order.IsSpatial L`), its point space `Locale.PT L` is
compact and Hausdorff, `L ≃o TopologicalSpace.Opens (Locale.PT L)`, and the category
`Locale.KRFrmCat.{u}` of compact regular frames is dually equivalent to `CompHaus.{u}`
(`Locale.KRFrmCat.{u} ≌ CompHaus.{u}ᵒᵖ`). -/
theorem regularCompactFrame_isSpatial_points {L : Type u} [Order.Frame L]
    [Order.IsCompactFrame L] [Order.IsRegularFrame L] :
    Order.IsSpatial L ∧
    CompactSpace (Locale.PT L) ∧
    T2Space (Locale.PT L) ∧
    Nonempty (L ≃o TopologicalSpace.Opens (Locale.PT L)) ∧
    Nonempty (Locale.KRFrmCat.{u} ≌ CompHaus.{u}ᵒᵖ) := by
  have hsp : Order.IsSpatial L := Order.IsCompactFrame.isSpatial_of_isRegularFrame
  exact ⟨hsp,
    Locale.PT.compactSpace_of_isCompactFrame_of_isRegularFrame,
    Locale.PT.t2Space_of_isRegularFrame,
    ⟨Locale.spatialOpenOrderIso L⟩,
    ⟨Locale.kRFrmEquivCompHausOp.{u}⟩⟩

/-- For any compact Hausdorff space `X`, its frame of opens `TopologicalSpace.Opens X` is compact,
regular, and completely regular. -/
theorem compHaus_opens_compact_completelyRegular {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    Order.IsCompactFrame (TopologicalSpace.Opens X) ∧
    Order.IsRegularFrame (TopologicalSpace.Opens X) ∧
    IsCompletelyRegularFrame (TopologicalSpace.Opens X) := by
  have hcomp : Order.IsCompactFrame (TopologicalSpace.Opens X) :=
    TopologicalSpace.Opens.isCompactFrame_iff_compactSpace.mpr inferInstance
  have hreg : Order.IsRegularFrame (TopologicalSpace.Opens X) :=
    TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  exact ⟨hcomp, hreg, isCompletelyRegularFrame_of_compact_regular⟩

/-- For any completely regular frame `L`, its localic Stone--Čech compactification
`Order.CompletelyRegularIdeal L` is spatial with compact Hausdorff point space
`Locale.PT (Order.CompletelyRegularIdeal L)`. -/
theorem stoneCech_isSpatial_compact_t2 {L : Type u} [Order.Frame L] :
    Order.IsSpatial (Order.CompletelyRegularIdeal L) ∧
    CompactSpace (Locale.PT (Order.CompletelyRegularIdeal L)) ∧
    T2Space (Locale.PT (Order.CompletelyRegularIdeal L)) ∧
    Nonempty (Order.CompletelyRegularIdeal L ≃o
      TopologicalSpace.Opens (Locale.PT (Order.CompletelyRegularIdeal L))) := by
  obtain ⟨hsp, hc, ht2, hiso, _⟩ :=
    regularCompactFrame_isSpatial_points (L := Order.CompletelyRegularIdeal L)
  exact ⟨hsp, hc, ht2, hiso⟩

/-- The regular open sublocale `TopologicalSpace.Opens.regularOpensSublocale ℚ` is a nontrivial
completely regular (indeed complete Boolean) frame with empty point space, hence neither spatial
nor compact. In particular, compactness cannot be dropped in
`regularCompactFrame_isSpatial_points`. -/
theorem exists_nontrivial_completelyRegularFrame_not_isSpatial :
    ∃ (L : Type) (_ : Order.Frame L) (_ : Nontrivial L),
      IsCompletelyRegularFrame L ∧
      IsEmpty (Locale.PT L) ∧
      ¬ Order.IsSpatial L ∧
      ¬ Order.IsCompactFrame L := by
  let _ := TopologicalSpace.Opens.instIsEmptyPTRegularOpensSublocaleRat
  have hcr : IsCompletelyRegularFrame (TopologicalSpace.Opens.regularOpensSublocale ℚ) :=
    isCompletelyRegularFrame_of_completeBooleanAlgebra
  have hreg : Order.IsRegularFrame (TopologicalSpace.Opens.regularOpensSublocale ℚ) :=
    hcr.isRegularFrame
  have hnotsp : ¬ Order.IsSpatial (TopologicalSpace.Opens.regularOpensSublocale ℚ) :=
    TopologicalSpace.Opens.not_isSpatial_regularOpensSublocale_rat
  have hnotcomp : ¬ Order.IsCompactFrame (TopologicalSpace.Opens.regularOpensSublocale ℚ) := by
    intro hcomp
    exact hnotsp Order.IsCompactFrame.isSpatial_of_isRegularFrame
  exact ⟨TopologicalSpace.Opens.regularOpensSublocale ℚ, inferInstance, inferInstance,
    hcr, inferInstance, hnotsp, hnotcomp⟩

/-! ### Section 4: Esakia Duality and Intermediate Intuitionistic Logic Correspondences -/

/-- **Esakia Duality for Heyting Algebras and Compact Esakia (Priestley) Spaces.**
Bundles:
1. the categorical anti-equivalence `HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}` (`esakiaDuality`);
2. object-level representation `H ≃o ClopenUpperSet (HeytingSpectrum H)` with compact Esakia
   spectrum `HeytingSpectrum H`;
3. space-level representation `X ≃ₑ HeytingSpectrum (ClopenUpperSet X)` for every compact Esakia
   space `X`;
4. morphism characterization: a continuous monotone map `f : X →Co Y` satisfies the Esakia
   p-morphism (bounded morphism) condition iff `ClopenUpperSet.comap f` preserves Heyting
   implication `⇨`. -/
theorem esakiaDuality_heytingAlgebra_priestley :
    Nonempty (HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}) ∧
    (∀ (H : Type u) [HeytingAlgebra H],
      Nonempty (H ≃o ClopenUpperSet (HeytingSpectrum H)) ∧
      CompactSpace (HeytingSpectrum H) ∧
      EsakiaSpace (HeytingSpectrum H)) ∧
    (∀ (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X],
      Nonempty (X ≃ₑ HeytingSpectrum (ClopenUpperSet X))) ∧
    (∀ (X Y : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
      [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y] (f : X →Co Y),
      (∀ ⦃x : X⦄ ⦃y' : Y⦄, f x ≤ y' → ∃ x' : X, x ≤ x' ∧ f x' = y') ↔
        ∀ U V : ClopenUpperSet Y,
          ClopenUpperSet.comap f (U ⇨ V) =
            ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V) := by
  refine ⟨⟨esakiaDuality.{u}⟩, ?_, ?_, ?_⟩
  · intro H _
    exact ⟨⟨HeytingSpectrum.clopenUpperSetEquiv H⟩, inferInstance, inferInstance⟩
  · intro X _ _ _ _
    exact ⟨EsakiaSpace.evalEsakiaIso X⟩
  · intro X Y _ _ _ _ _ _ _ _ f
    exact EsakiaSpace.exists_map_eq_of_map_le_iff_comap_himp f

/-- Helper: an element `c : H` of a Heyting algebra equals `⊤` iff it belongs to every point of
`HeytingSpectrum H`. -/
private theorem eq_top_iff_forall_mem_heytingSpectrum {H : Type*} [HeytingAlgebra H] {c : H} :
    c = ⊤ ↔ ∀ P : HeytingSpectrum H, c ∈ P := by
  constructor
  · rintro rfl P
    exact P.top_mem
  · intro h
    refine top_unique ?_
    rw [Order.PFilter.le_iff_forall_isPrime_mem]
    intro P hP _
    exact h ⟨P, hP⟩

/-- **Esakia Correspondence for Classical Logic (`CPC`).**
A Heyting algebra `H` satisfies the law of excluded middle (`∀ a, a ⊔ aᶜ = ⊤`, i.e., is Boolean)
if and only if the specialization order on its Esakia dual `HeytingSpectrum H` is discrete
(`∀ P Q, P ≤ Q → P = Q`, i.e., a Stone space). -/
theorem esakia_boolean_iff_discrete_order {H : Type*} [HeytingAlgebra H] :
    (∀ a : H, a ⊔ aᶜ = ⊤) ↔ ∀ P Q : HeytingSpectrum H, P ≤ Q → P = Q := by
  constructor
  · intro hEM P Q hPQ
    apply HeytingSpectrum.ext
    intro a
    refine ⟨fun ha ↦ hPQ ha, fun haQ ↦ ?_⟩
    have htop : a ⊔ aᶜ ∈ P := by
      rw [hEM a]
      exact P.top_mem
    rcases (HeytingSpectrum.sup_mem_iff).mp htop with haP | hacP
    · exact haP
    · exfalso
      have hacQ : aᶜ ∈ Q := hPQ hacP
      have hbot : a ⊓ aᶜ ∈ Q := (HeytingSpectrum.inf_mem_iff).mpr ⟨haQ, hacQ⟩
      rw [inf_compl_eq_bot] at hbot
      exact Q.bot_notMem hbot
  · intro hdisc a
    rw [eq_top_iff_forall_mem_heytingSpectrum]
    intro P
    rw [HeytingSpectrum.sup_mem_iff]
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · right
      rw [← himp_bot, HeytingSpectrum.himp_mem_iff]
      intro Q hPQ haQ
      have hEq : P = Q := hdisc P Q hPQ
      exact False.elim (ha (hEq ▸ haQ))

/-- **Esakia Correspondence for Gödel--Dummett Logic (`LC`).**
A Heyting algebra `H` satisfies the prelinearity axiom `(a ⇨ b) ⊔ (b ⇨ a) = ⊤` if and only if
every principal upset `↑P` in its Esakia dual `HeytingSpectrum H` is linearly ordered. -/
theorem esakia_goedelDummett_iff_linear_upsets {H : Type*} [HeytingAlgebra H] :
    (∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) ↔
      ∀ P Q R : HeytingSpectrum H, P ≤ Q → P ≤ R → Q ≤ R ∨ R ≤ Q := by
  constructor
  · intro hLC P Q R hPQ hPR
    by_contra hnot
    push Not at hnot
    obtain ⟨hnQR, hnRQ⟩ := hnot
    have hexQ : ∃ a : H, a ∈ Q ∧ a ∉ R := by
      by_contra hall
      push Not at hall
      exact hnQR hall
    have hexR : ∃ b : H, b ∈ R ∧ b ∉ Q := by
      by_contra hall
      push Not at hall
      exact hnRQ hall
    obtain ⟨a, haQ, haR⟩ := hexQ
    obtain ⟨b, hbR, hbQ⟩ := hexR
    have htop : (a ⇨ b) ⊔ (b ⇨ a) ∈ P := by
      rw [hLC a b]
      exact P.top_mem
    rcases (HeytingSpectrum.sup_mem_iff).mp htop with hab | hba
    · exact hbQ ((HeytingSpectrum.himp_mem_iff P a b).mp hab Q hPQ haQ)
    · exact haR ((HeytingSpectrum.himp_mem_iff P b a).mp hba R hPR hbR)
  · intro hlin a b
    rw [eq_top_iff_forall_mem_heytingSpectrum]
    intro P
    by_contra hnot
    rw [HeytingSpectrum.sup_mem_iff] at hnot
    push Not at hnot
    obtain ⟨Q, hPQ, haQ, hbQ⟩ := (HeytingSpectrum.himp_notMem_iff P a b).mp hnot.1
    obtain ⟨R, hPR, hbR, haR⟩ := (HeytingSpectrum.himp_notMem_iff P b a).mp hnot.2
    rcases hlin P Q R hPQ hPR with hQR | hRQ
    · exact haR (hQR haQ)
    · exact hbQ (hRQ hbR)

/-- **Esakia Correspondence for Jankov--De Morgan Logic (`KC`, Weak Excluded Middle).**
A Heyting algebra `H` satisfies Jankov's axiom `aᶜ ⊔ aᶜᶜ = ⊤` if and only if every principal upset
`↑P` in its Esakia dual `HeytingSpectrum H` is upward-directed. -/
theorem esakia_jankovDeMorgan_iff_directed_upsets {H : Type*} [HeytingAlgebra H] :
    (∀ a : H, aᶜ ⊔ aᶜᶜ = ⊤) ↔
      ∀ P Q R : HeytingSpectrum H, P ≤ Q → P ≤ R → ∃ S : HeytingSpectrum H, Q ≤ S ∧ R ≤ S := by
  constructor
  · intro hKC P Q R hPQ hPR
    let F : Order.PFilter H :=
      ⟨{ carrier := OrderDual.ofDual ⁻¹' {x : H | ∃ q ∈ Q, ∃ r ∈ R, q ⊓ r ≤ x}
         lower' := fun x y hxy ⟨q, hq, r, hr, hqr⟩ ↦
           ⟨q, hq, r, hr, hqr.trans (OrderDual.ofDual_le_ofDual.mpr hxy)⟩
         nonempty' := ⟨OrderDual.toDual (⊤ : H), ⊤, Q.top_mem, ⊤, R.top_mem, le_top⟩
         directed' := fun x ⟨q₁, hq₁, r₁, hr₁, h₁⟩ y ⟨q₂, hq₂, r₂, hr₂, h₂⟩ ↦ by
           refine ⟨OrderDual.toDual ((q₁ ⊓ q₂) ⊓ (r₁ ⊓ r₂)),
             ⟨q₁ ⊓ q₂, (HeytingSpectrum.inf_mem_iff).mpr ⟨hq₁, hq₂⟩,
               r₁ ⊓ r₂, (HeytingSpectrum.inf_mem_iff).mpr ⟨hr₁, hr₂⟩, le_rfl⟩, ?_, ?_⟩
           · exact OrderDual.ofDual_le_ofDual.mp
               ((inf_le_inf inf_le_left inf_le_left).trans h₁)
           · exact OrderDual.ofDual_le_ofDual.mp
               ((inf_le_inf inf_le_right inf_le_right).trans h₂) }⟩
    have hmemF : ∀ x : H, x ∈ F ↔ ∃ q ∈ Q, ∃ r ∈ R, q ⊓ r ≤ x := fun _ ↦ Iff.rfl
    have hbot_notMem : (⊥ : H) ∉ F := by
      rw [hmemF]
      rintro ⟨q, hq, r, hr, hqr⟩
      have hr_le_qc : r ≤ qᶜ := by
        rw [← himp_bot, le_himp_iff]
        exact inf_comm r q ▸ hqr
      have hqcR : qᶜ ∈ R := R.mem_of_le hr_le_qc hr
      have htop : qᶜ ⊔ qᶜᶜ ∈ P := by
        rw [hKC q]
        exact P.top_mem
      rcases (HeytingSpectrum.sup_mem_iff).mp htop with hqcP | hqccP
      · have hqcQ : qᶜ ∈ Q := hPQ hqcP
        have hbotQ : q ⊓ qᶜ ∈ Q := (HeytingSpectrum.inf_mem_iff).mpr ⟨hq, hqcQ⟩
        rw [inf_compl_eq_bot] at hbotQ
        exact Q.bot_notMem hbotQ
      · have hqccR : qᶜᶜ ∈ R := hPR hqccP
        have hbotR : qᶜ ⊓ qᶜᶜ ∈ R := (HeytingSpectrum.inf_mem_iff).mpr ⟨hqcR, hqccR⟩
        rw [inf_compl_eq_bot] at hbotR
        exact R.bot_notMem hbotR
    have htop_himp : (⊤ : H) ⇨ ⊥ ∉ F := by
      simpa [top_himp] using hbot_notMem
    obtain ⟨S, hSprime, hFS, _, _⟩ :=
      (Order.PFilter.himp_notMem_iff_exists_isPrime F ⊤ ⊥).mp htop_himp
    refine ⟨⟨S, hSprime⟩, ?_, ?_⟩
    · intro q hq
      exact hFS ((hmemF q).mpr ⟨q, hq, ⊤, R.top_mem, by simp⟩)
    · intro r hr
      exact hFS ((hmemF r).mpr ⟨⊤, Q.top_mem, r, hr, by simp⟩)
  · intro hdir a
    rw [eq_top_iff_forall_mem_heytingSpectrum]
    intro P
    by_contra hnot
    rw [HeytingSpectrum.sup_mem_iff] at hnot
    push Not at hnot
    have ha_not : a ⇨ ⊥ ∉ P := by simpa [himp_bot] using hnot.1
    have hac_not : aᶜ ⇨ ⊥ ∉ P := by simpa [himp_bot] using hnot.2
    obtain ⟨Q, hPQ, haQ, _⟩ := (HeytingSpectrum.himp_notMem_iff P a ⊥).mp ha_not
    obtain ⟨R, hPR, hacR, _⟩ := (HeytingSpectrum.himp_notMem_iff P aᶜ ⊥).mp hac_not
    obtain ⟨S, hQS, hRS⟩ := hdir P Q R hPQ hPR
    have hbotS : a ⊓ aᶜ ∈ S := (HeytingSpectrum.inf_mem_iff).mpr ⟨hQS haQ, hRS hacR⟩
    rw [inf_compl_eq_bot] at hbotS
    exact S.bot_notMem hbotS

/-- Space-side Esakia correspondence for `CPC`: a compact Esakia space `X` has discrete order iff
its dual Heyting algebra `ClopenUpperSet X` is Boolean. -/
theorem esakiaSpace_discrete_order_iff_clopenUpperSet_boolean {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] :
    (∀ x y : X, x ≤ y → x = y) ↔ ∀ U : ClopenUpperSet X, U ⊔ Uᶜ = ⊤ := by
  rw [esakia_boolean_iff_discrete_order]
  let e := EsakiaSpace.evalOrderIso X
  constructor
  · intro h P Q hPQ
    have hle : e.symm P ≤ e.symm Q := e.symm.monotone hPQ
    exact e.symm.injective (h (e.symm P) (e.symm Q) hle)
  · intro h x y hxy
    exact e.injective (h (e x) (e y) (e.monotone hxy))

/-- Space-side Esakia correspondence for `LC`: a compact Esakia space `X` has linearly ordered
upsets iff `ClopenUpperSet X` satisfies Gödel--Dummett prelinearity. -/
theorem esakiaSpace_linear_upsets_iff_clopenUpperSet_goedelDummett {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] :
    (∀ x y z : X, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y) ↔
      ∀ U V : ClopenUpperSet X, (U ⇨ V) ⊔ (V ⇨ U) = ⊤ := by
  rw [esakia_goedelDummett_iff_linear_upsets]
  let e := EsakiaSpace.evalOrderIso X
  constructor
  · intro h P Q R hPQ hPR
    rcases h (e.symm P) (e.symm Q) (e.symm R) (e.symm.monotone hPQ) (e.symm.monotone hPR) with
      hQR | hRQ
    · left
      simpa using e.monotone hQR
    · right
      simpa using e.monotone hRQ
  · intro h x y z hxy hxz
    rcases h (e x) (e y) (e z) (e.monotone hxy) (e.monotone hxz) with hyz | hzy
    · exact Or.inl (e.map_rel_iff.mp hyz)
    · exact Or.inr (e.map_rel_iff.mp hzy)

/-- Space-side Esakia correspondence for `KC`: a compact Esakia space `X` has upward-directed
upsets iff `ClopenUpperSet X` satisfies Jankov--De Morgan weak excluded middle. -/
theorem esakiaSpace_directed_upsets_iff_clopenUpperSet_jankovDeMorgan {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] :
    (∀ x y z : X, x ≤ y → x ≤ z → ∃ w : X, y ≤ w ∧ z ≤ w) ↔
      ∀ U : ClopenUpperSet X, Uᶜ ⊔ Uᶜᶜ = ⊤ := by
  rw [esakia_jankovDeMorgan_iff_directed_upsets]
  let e := EsakiaSpace.evalOrderIso X
  constructor
  · intro h P Q R hPQ hPR
    obtain ⟨w, hQw, hRw⟩ :=
      h (e.symm P) (e.symm Q) (e.symm R) (e.symm.monotone hPQ) (e.symm.monotone hPR)
    refine ⟨e w, ?_, ?_⟩
    · simpa using e.monotone hQw
    · simpa using e.monotone hRw
  · intro h x y z hxy hxz
    obtain ⟨S, hyS, hzS⟩ := h (e x) (e y) (e z) (e.monotone hxy) (e.monotone hxz)
    refine ⟨e.symm S, ?_, ?_⟩
    · simpa using e.symm.monotone hyS
    · simpa using e.symm.monotone hzS

/-! ### Section 5: Concrete Examples -/

/-- The two-element Boolean frame `Bool` is compact, regular, and completely regular. -/
theorem isCompletelyRegularFrame_bool : IsCompletelyRegularFrame Bool :=
  isCompletelyRegularFrame_of_completeBooleanAlgebra

/-- `Bool` is a compact, regular, and completely regular frame with isomorphic Stone--Čech
compactification and nonempty discrete Esakia spectrum. -/
theorem bool_stoneCech_and_esakia_witness :
    Order.IsCompactFrame Bool ∧
    Order.IsRegularFrame Bool ∧
    IsCompletelyRegularFrame Bool ∧
    Nonempty (Order.CompletelyRegularIdeal Bool ≃o Bool) ∧
    Nonempty (HeytingSpectrum Bool) ∧
    (∀ P Q : HeytingSpectrum Bool, P ≤ Q → P = Q) := by
  have hcomp : Order.IsCompactFrame Bool := Order.isCompactFrame_bool
  have hreg : Order.IsRegularFrame Bool := Order.isRegularFrame_bool
  have hdisc : ∀ P Q : HeytingSpectrum Bool, P ≤ Q → P = Q :=
    esakia_boolean_iff_discrete_order.mp fun a ↦ sup_compl_eq_top
  have hpt : Nonempty (HeytingSpectrum Bool) := by
    let F : Order.PFilter Bool := Order.PFilter.principal true
    have hnot : (⊤ : Bool) ⇨ ⊥ ∉ F := by
      rw [top_himp, Order.PFilter.mem_principal]
      decide
    obtain ⟨S, hSprime, _, _, _⟩ :=
      (Order.PFilter.himp_notMem_iff_exists_isPrime F ⊤ ⊥).mp hnot
    exact ⟨⟨S, hSprime⟩⟩
  exact ⟨hcomp, hreg, isCompletelyRegularFrame_bool,
    ⟨stoneCechOrderIsoOfCompactRegular Bool⟩, hpt, hdisc⟩

/-- The three-element chain `Fin 3` is a spatial frame. -/
theorem isSpatial_fin_three : Order.IsSpatial (Fin 3) := by
  let pt0 : Locale.PT (Fin 3) :=
    { toFun := fun x ↦ (0 : Fin 3) < x
      map_inf' := fun x y ↦ propext lt_inf_iff
      map_top' := propext ⟨fun _ ↦ trivial, fun _ ↦ by decide⟩
      map_sSup' := fun S ↦ propext <| by
        rw [sSup_image]
        simp only [iSup_Prop_eq]
        constructor
        · intro h
          by_contra hnot
          push Not at hnot
          have hle : sSup S ≤ 0 := sSup_le fun s hs ↦ hnot s hs
          exact not_le_of_gt h hle
        · rintro ⟨s, hs, hs0⟩
          exact lt_of_lt_of_le hs0 (le_sSup hs) }
  let pt1 : Locale.PT (Fin 3) :=
    { toFun := fun x ↦ (1 : Fin 3) < x
      map_inf' := fun x y ↦ propext lt_inf_iff
      map_top' := propext ⟨fun _ ↦ trivial, fun _ ↦ by decide⟩
      map_sSup' := fun S ↦ propext <| by
        rw [sSup_image]
        simp only [iSup_Prop_eq]
        constructor
        · intro h
          by_contra hnot
          push Not at hnot
          have hle : sSup S ≤ 1 := sSup_le fun s hs ↦ hnot s hs
          exact not_le_of_gt h hle
        · rintro ⟨s, hs, hs1⟩
          exact lt_of_lt_of_le hs1 (le_sSup hs) }
  rw [Order.isSpatial_iff]
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact False.elim (huv (by decide))
  · exact False.elim (huv (by decide))
  · exact False.elim (huv (by decide))
  · exact ⟨pt0, by change (0 : Fin 3) < 1; decide, by change ¬ (0 : Fin 3) < 0; decide⟩
  · exact False.elim (huv (by decide))
  · exact False.elim (huv (by decide))
  · exact ⟨pt0, by change (0 : Fin 3) < 2; decide, by change ¬ (0 : Fin 3) < 0; decide⟩
  · exact ⟨pt1, by change (1 : Fin 3) < 2; decide, by change ¬ (1 : Fin 3) < 1; decide⟩
  · exact False.elim (huv (by decide))

/-- `Fin 3` is a compact spatial frame that is neither regular nor completely regular. -/
theorem not_isCompletelyRegularFrame_fin_three : ¬ IsCompletelyRegularFrame (Fin 3) := fun h ↦
  Order.not_isRegularFrame_fin_three h.isRegularFrame

/-- The three-element Heyting chain `Fin 3` satisfies Gödel--Dummett prelinearity. -/
private theorem fin3_goedelDummett : ∀ a b : Fin 3, (a ⇨ b) ⊔ (b ⇨ a) = ⊤ := by
  decide

/-- The three-element Heyting chain `Fin 3` satisfies Jankov--De Morgan weak excluded middle. -/
private theorem fin3_jankovDeMorgan : ∀ a : Fin 3, aᶜ ⊔ aᶜᶜ = ⊤ := by
  decide

/-- `Fin 3` is a compact spatial non-completely-regular frame, and as a Heyting algebra it
separates `CPC` from `LC` and `KC` (its Esakia dual has linear and directed upsets while being
strictly non-discrete). -/
theorem fin3_sharpness_witness :
    Order.IsCompactFrame (Fin 3) ∧
    Order.IsSpatial (Fin 3) ∧
    ¬ IsCompletelyRegularFrame (Fin 3) ∧
    (∀ P Q R : HeytingSpectrum (Fin 3), P ≤ Q → P ≤ R → Q ≤ R ∨ R ≤ Q) ∧
    (∀ P Q R : HeytingSpectrum (Fin 3), P ≤ Q → P ≤ R →
      ∃ S : HeytingSpectrum (Fin 3), Q ≤ S ∧ R ≤ S) ∧
    (∃ P Q : HeytingSpectrum (Fin 3), P < Q) ∧
    ¬ (∀ P Q : HeytingSpectrum (Fin 3), P ≤ Q → P = Q) := by
  have hlin := esakia_goedelDummett_iff_linear_upsets.mp fin3_goedelDummett
  have hdir := esakia_jankovDeMorgan_iff_directed_upsets.mp fin3_jankovDeMorgan
  have hlt := EsakiaSpace.exists_lt_heytingSpectrum_fin3
  have hnotdisc : ¬ (∀ P Q : HeytingSpectrum (Fin 3), P ≤ Q → P = Q) := by
    intro hdisc
    obtain ⟨P, Q, hPQ⟩ := hlt
    exact hPQ.ne (hdisc P Q hPQ.le)
  exact ⟨Order.isCompactFrame_fin_three, isSpatial_fin_three,
    not_isCompletelyRegularFrame_fin_three, hlin, hdir, hlt, hnotdisc⟩

end Topology.PackingSuslinLocale

end
