module

public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.CompleteLattice.KappaDistributive.Defs
public import PaperLib.Topology.Order.WebSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.MetricSpace.Basic

/-!
# Continuous Meet-Semilattices, Locally Compact Open Frames, and Finite Web Spaces

This module develops the topological and order-theoretic bridges connecting continuous binary
specialization meets, local compactness of open-set frames, finite-index $\kappa$-distributivity,
and $\kappa$-web spaces:

- `PaperLib.TopologicalSpace.iterMeet`: iterated left-associated specialization meet of $n + 1$
  points induced by a binary meet operation $\mu : Y \times Y \to Y$, together with continuity
  (`PaperLib.TopologicalSpace.continuous_iterMeet`), idempotence on constant tuples in $T_0$ spaces
  (`PaperLib.TopologicalSpace.iterMeet_const`), lower-bound bounds in `Specialization Y`
  (`PaperLib.TopologicalSpace.iterMeet_le`), and local open-neighborhood stability
  (`PaperLib.TopologicalSpace.exists_isOpen_iterMeet_subset`).
- `PaperLib.TopologicalSpace.Opens.wayBelow_interior_of_isCompact`,
  `PaperLib.TopologicalSpace.Opens.isContinuousPreorder_of_forall_compact_nhd`, and
  `PaperLib.TopologicalSpace.Opens.isContinuousPreorder_of_locallyCompactSpace`: compact-inclusion
  criterion for the way-below relation in `Opens Y` and continuity of the open-set frame `Opens Y`
  on every locally compact space.
- `PaperLib.TopologicalSpace.Opens.isKappaDistributive_of_continuous_meet` and
  `PaperLib.TopologicalSpace.isKappaWebSpace_of_continuous_meet`: every $T_0$ space whose
  specialization order admits a continuous binary meet operation has a $\kappa$-distributive
  open-set frame `Opens Y` and is a $\kappa$-web space for every integer $\kappa \ge 2$.
- Examples: for every meet-semilattice $\alpha$ and integer $\kappa \ge 2$, the upper-set space
  `Topology.WithUpperSet α` is a $\kappa$-web space
  (`PaperLib.TopologicalSpace.isKappaWebSpace_withUpperSet`) and its open-set frame is
  $\kappa$-distributive (`PaperLib.TopologicalSpace.isKappaDistributive_opens_withUpperSet`),
  specializing to `Bool` (`PaperLib.TopologicalSpace.isKappaWebSpace_withUpperSet_bool`,
  `PaperLib.TopologicalSpace.isKappaDistributive_opens_withUpperSet_bool`); conversely, no $T_1$
  space with a non-isolated point is a $\kappa$-web space for $\kappa \ge 3$
  (`PaperLib.TopologicalSpace.not_isKappaWebSpace_of_not_isOpen_singleton`), and in particular `ℝ`
  is not a $3$-web space (`PaperLib.TopologicalSpace.not_isKappaWebSpace_three_real`).

## Main declarations

- `PaperLib.TopologicalSpace.iterMeet`, `PaperLib.TopologicalSpace.iterMeet_zero`,
  `PaperLib.TopologicalSpace.iterMeet_succ`, `PaperLib.TopologicalSpace.continuous_iterMeet`,
  `PaperLib.TopologicalSpace.iterMeet_const`, `PaperLib.TopologicalSpace.iterMeet_le`,
  `PaperLib.TopologicalSpace.exists_isOpen_iterMeet_subset`
- `PaperLib.TopologicalSpace.Opens.wayBelow_interior_of_isCompact`,
  `PaperLib.TopologicalSpace.Opens.isContinuousPreorder_of_forall_compact_nhd`,
  `PaperLib.TopologicalSpace.Opens.isContinuousPreorder_of_locallyCompactSpace`
- `PaperLib.TopologicalSpace.Opens.isKappaDistributive_of_continuous_meet`,
  `PaperLib.TopologicalSpace.isKappaWebSpace_of_continuous_meet`
- `PaperLib.TopologicalSpace.isKappaWebSpace_withUpperSet`,
  `PaperLib.TopologicalSpace.isKappaDistributive_opens_withUpperSet`,
  `PaperLib.TopologicalSpace.isKappaWebSpace_withUpperSet_bool`,
  `PaperLib.TopologicalSpace.isKappaDistributive_opens_withUpperSet_bool`,
  `PaperLib.TopologicalSpace.not_isKappaWebSpace_of_not_isOpen_singleton`,
  `PaperLib.TopologicalSpace.not_isKappaWebSpace_three_real`
-/

public section

universe u

open Set _root_.TopologicalSpace
open scoped Cardinal Topology

namespace PaperLib.TopologicalSpace

private lemma exists_surjective_fin_of_card_lt {α : Type u} {A : Set α} (hne : A.Nonempty)
    {n : ℕ} (hcard : (#A : WithTop Cardinal.{u}) < ((n + 2 : ℕ) : WithTop Cardinal.{u})) :
    ∃ g : Fin (n + 1) → A, Function.Surjective g := by
  classical
  have hlt_card : #A < ((n + 2 : ℕ) : Cardinal.{u}) := by
    rwa [← WithTop.coe_natCast, WithTop.coe_lt_coe] at hcard
  have hfin : A.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hlt_card.trans Cardinal.natCast_lt_aleph0)
  have hfin_sub : Finite A := hfin
  let hft : Fintype A := Fintype.ofFinite A
  have hle_nat : Fintype.card A ≤ n + 1 := by
    have hcard_eq : #A = (Fintype.card A : Cardinal.{u}) := Cardinal.mk_fintype A
    rw [hcard_eq, Nat.cast_lt] at hlt_card
    omega
  have hpos : 0 < Fintype.card A := by
    have hne_sub : Nonempty A := hne.to_subtype
    exact Fintype.card_pos
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  refine ⟨fun i ↦ e.symm ⟨min i.val (Fintype.card A - 1), by omega⟩, fun a ↦ ?_⟩
  refine ⟨⟨(e a).val, by omega⟩, ?_⟩
  have hmin : min (e a).val (Fintype.card A - 1) = (e a).val :=
    Nat.min_eq_left (Nat.le_pred_of_lt (e a).isLt)
  ext
  simp [hmin]

/-! ### Iterated Specialization Meet -/

section IterMeet

/-- Iterated left-associated specialization meet of $n + 1$ points in $Y$ induced by a binary
operation $\mu : Y \times Y \to Y$. -/
@[expose] def iterMeet {Y : Type*} (μ : Y × Y → Y) : ∀ n : ℕ, (Fin (n + 1) → Y) → Y
  | 0, f => f 0
  | k + 1, f => μ (iterMeet μ k (f ∘ Fin.castSucc), f (Fin.last (k + 1)))

/-- Base evaluation identity for `PaperLib.TopologicalSpace.iterMeet` at `0`. -/
@[simp, grind =]
theorem iterMeet_zero {Y : Type*} (μ : Y × Y → Y) (f : Fin 1 → Y) :
    iterMeet μ 0 f = f 0 :=
  rfl

/-- Recursive step evaluation identity for `PaperLib.TopologicalSpace.iterMeet` at `k + 1`. -/
@[simp, grind =]
theorem iterMeet_succ {Y : Type*} (μ : Y × Y → Y) (k : ℕ) (f : Fin (k + 2) → Y) :
    iterMeet μ (k + 1) f = μ (iterMeet μ k (f ∘ Fin.castSucc), f (Fin.last (k + 1))) :=
  rfl

/-- If $\mu : Y \times Y \to Y$ is continuous, then every iterated meet `iterMeet μ n` is
continuous on the product space `Fin (n + 1) → Y`. -/
theorem continuous_iterMeet {Y : Type*} [TopologicalSpace Y] {μ : Y × Y → Y}
    (hμ : Continuous μ) (n : ℕ) : Continuous (iterMeet μ n) := by
  induction n with
  | zero => exact continuous_apply (0 : Fin 1)
  | succ k ih =>
    exact hμ.comp ((ih.comp (continuous_pi fun i ↦ continuous_apply i.castSucc)).prodMk
      (continuous_apply (Fin.last (k + 1))))

/-- In a $T_0$ space whose specialization order has binary meets computed by $\mu$, every iterated
meet evaluates to $x$ on the constant tuple `fun _ ↦ x`. -/
theorem iterMeet_const {Y : Type*} [TopologicalSpace Y] [T0Space Y] {μ : Y × Y → Y}
    (hglb : ∀ x y : Y,
      IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
        (Specialization.toEquiv (μ (x, y))))
    (n : ℕ) (x : Y) :
    iterMeet μ n (fun _ ↦ x) = x := by
  have hidem : ∀ a : Y, μ (a, a) = a := fun a ↦ by
    have h1 : IsGLB ({Specialization.toEquiv a} : Set (Specialization Y))
        (Specialization.toEquiv (μ (a, a))) := by
      simpa using hglb a a
    have h2 : IsGLB ({Specialization.toEquiv a} : Set (Specialization Y))
        (Specialization.toEquiv a) := isGLB_singleton
    exact Specialization.toEquiv.injective (h1.unique h2)
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterMeet_succ]
    change μ (iterMeet μ k (fun _ ↦ x), x) = x
    rw [ih, hidem x]

/-- Every iterated meet `iterMeet μ n f` lies below every entry `f i` in the specialization
preorder `Specialization Y`. -/
theorem iterMeet_le {Y : Type*} [TopologicalSpace Y] {μ : Y × Y → Y}
    (hglb : ∀ x y : Y,
      IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
        (Specialization.toEquiv (μ (x, y))))
    (n : ℕ) (f : Fin (n + 1) → Y) (i : Fin (n + 1)) :
    Specialization.toEquiv (iterMeet μ n f) ≤ Specialization.toEquiv (f i) := by
  induction n with
  | zero =>
    rw [Fin.eq_zero i, iterMeet_zero]
  | succ k ih =>
    rw [iterMeet_succ]
    refine Fin.lastCases ?_ ?_ i
    · exact (hglb _ _).1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · intro j
      exact le_trans ((hglb _ _).1 (Set.mem_insert _ _)) (ih (f ∘ Fin.castSucc) j)

/-- In a $T_0$ space with a continuous binary specialization meet $\mu$, every point $x$ in an open
set $U$ admits an open neighborhood $V \subseteq U$ closed under $(n + 1)$-ary meets into $U$. -/
theorem exists_isOpen_iterMeet_subset {Y : Type*} [TopologicalSpace Y] [T0Space Y]
    {μ : Y × Y → Y}
    (hglb : ∀ x y : Y,
      IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
        (Specialization.toEquiv (μ (x, y))))
    (hcont : Continuous μ) {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U) (n : ℕ) :
    ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ f : Fin (n + 1) → Y, (∀ i, f i ∈ V) → iterMeet μ n f ∈ U := by
  have hpre : IsOpen ((iterMeet μ n) ⁻¹' U) := hU.preimage (continuous_iterMeet hcont n)
  have hconst : (fun _ : Fin (n + 1) ↦ x) ∈ (iterMeet μ n) ⁻¹' U := by
    simpa [Set.mem_preimage, iterMeet_const hglb n x] using hx
  obtain ⟨I, w, hw, hpi⟩ := isOpen_pi_iff.mp hpre (fun _ ↦ x) hconst
  refine ⟨U ∩ ⋂ i : I, w i.1,
    hU.inter (isOpen_iInter_of_finite fun i : I ↦ (hw i.1 i.2).1),
    ⟨hx, Set.mem_iInter.mpr fun i ↦ (hw i.1 i.2).2⟩, Set.inter_subset_left, fun f hf ↦ ?_⟩
  exact hpi fun i hi ↦ Set.mem_iInter.mp (hf i).2 ⟨i, hi⟩

end IterMeet

/-! ### Continuous Open-Set Frames from Local Compactness -/

namespace Opens

section ContinuousOpens

variable {Y : Type*} [TopologicalSpace Y]

private lemma exists_upper_bound_finset_of_directedOn {P : Type*} [Preorder P] {S : Set P}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (t : Finset P) (ht : (t : Set P) ⊆ S) :
    ∃ D ∈ S, ∀ V ∈ t, V ≤ D := by
  classical
  revert ht
  induction t using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨D, hD⟩ := hne
    exact ⟨D, hD, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    intro has
    have haS : a ∈ S := has (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    have hsS : (s : Set P) ⊆ S := fun V hV ↦
      has (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hV))
    obtain ⟨D₀, hD₀S, hD₀⟩ := ih hsS
    obtain ⟨D, hDS, haD, hD₀D⟩ := hdir a haS D₀ hD₀S
    refine ⟨D, hDS, fun V hV ↦ ?_⟩
    rcases Finset.mem_insert.mp hV with rfl | hVs
    · exact haD
    · exact (hD₀ V hVs).trans hD₀D

/-- If $C \subseteq U$ is a compact subset contained in an open set $U : \mathrm{Opens}\ Y$, then
`Opens.interior C` is way below $U$ in the open-set frame `Opens Y`. -/
theorem wayBelow_interior_of_isCompact {C : Set Y} {U : _root_.TopologicalSpace.Opens Y}
    (hC : IsCompact C) (hCU : C ⊆ (U : Set Y)) :
    _root_.Order.WayBelow (_root_.TopologicalSpace.Opens.interior C) U := by
  rw [_root_.Order.wayBelow_iff_sSup]
  intro S hne hdir hUS
  have hCcov : C ⊆ ⋃ V ∈ S, (V : Set Y) :=
    hCU.trans (SetLike.coe_subset_coe.mpr hUS |>.trans
      (_root_.TopologicalSpace.Opens.coe_sSup).le)
  obtain ⟨t, htS, htfin, hCt⟩ := hC.elim_finite_subcover_image (fun V _ ↦ V.isOpen) hCcov
  obtain ⟨D, hDS, hDt⟩ :=
    exists_upper_bound_finset_of_directedOn hne hdir htfin.toFinset (by simpa using htS)
  refine ⟨D, hDS, ?_⟩
  intro x hx
  have hxC : x ∈ C := interior_subset hx
  obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (hCt hxC)
  exact hDt V (htfin.mem_toFinset.mpr hVt) hxV

/-- If every point $x$ of an open set $U$ admits a compact subset $C$ with
$x \in \mathrm{interior}\ C$ and $C \subseteq U$, then `Opens Y` is a continuous preorder. -/
theorem isContinuousPreorder_of_forall_compact_nhd
    (h : ∀ U : _root_.TopologicalSpace.Opens Y, ∀ x ∈ U,
      ∃ C : Set Y, IsCompact C ∧ x ∈ _root_.interior C ∧ C ⊆ (U : Set Y)) :
    _root_.Order.IsContinuousPreorder (_root_.TopologicalSpace.Opens Y) where
  nonempty_wayBelow U := ⟨⊥, _root_.Order.bot_wayBelow U⟩
  directedOn_wayBelow U _ h₁ _ h₂ := ⟨_, h₁.sup_left h₂, le_sup_left, le_sup_right⟩
  isLUB_wayBelow U :=
    ⟨fun _ hV ↦ hV.le, fun W hW x hxU ↦ by
      obtain ⟨C, hC, hxint, hCU⟩ := h U x hxU
      exact hW (wayBelow_interior_of_isCompact hC hCU) hxint⟩

/-- For any locally compact topological space $Y$, the open-set frame `Opens Y` is a continuous
preorder (`Order.IsContinuousPreorder (Opens Y)`). -/
theorem isContinuousPreorder_of_locallyCompactSpace [LocallyCompactSpace Y] :
    _root_.Order.IsContinuousPreorder (_root_.TopologicalSpace.Opens Y) :=
  isContinuousPreorder_of_forall_compact_nhd fun U _ hxU ↦ exists_compact_subset U.isOpen hxU

end ContinuousOpens

/-! ### $\kappa$-Distributivity of `Opens Y` from a Continuous Binary Meet -/

section FiniteDistributivity

/-- If $Y$ is a $T_0$ space whose specialization order has binary meets with continuous meet
operation $\mu : Y \times Y \to Y$, then the open-set frame `Opens Y` is $\kappa$-distributive for
every integer $\kappa \ge 2$. -/
theorem isKappaDistributive_of_continuous_meet {Y : Type u} [TopologicalSpace Y] [T0Space Y]
    {μ : Y × Y → Y}
    (hglb : ∀ x y : Y,
      IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
        (Specialization.toEquiv (μ (x, y))))
    (hcont : Continuous μ) {κ : ℕ} (hκ : 2 ≤ κ) :
    PaperLib.Order.IsKappaDistributive (_root_.TopologicalSpace.Opens Y)
      (κ : WithTop Cardinal.{u}) := by
  classical
  rw [PaperLib.Order.isKappaDistributive_iff]
  intro U
  have h2 : (2 : WithTop Cardinal.{u}) ≤ (κ : WithTop Cardinal.{u}) :=
    WithTop.coe_le_coe.mpr (by exact_mod_cast hκ)
  refine le_antisymm (PaperLib.Order.sSup_kappaWayBelow_le h2 U) fun x hxU ↦ ?_
  let n : ℕ := κ - 2
  have hκeq : κ = n + 2 := by omega
  obtain ⟨Vset, hVopen, hxV, _, hVmeet⟩ :=
    exists_isOpen_iterMeet_subset hglb hcont U.isOpen hxU n
  let V : _root_.TopologicalSpace.Opens Y := ⟨Vset, hVopen⟩
  have hVwb : V ∈ PaperLib.Order.kappaWayBelow (κ : WithTop Cardinal.{u}) U := by
    rw [PaperLib.Order.mem_kappaWayBelow_iff]
    intro A hA hUA
    rw [PaperLib.Order.mem_kappaCover_iff] at hA
    have hAne : A.Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty] at hbot
      subst hbot
      have hUbot : U ≤ ⊥ := by simpa using hUA
      exact hUbot hxU
    rw [hκeq] at hA
    obtain ⟨g, hg⟩ := exists_surjective_fin_of_card_lt hAne hA
    by_contra hnone
    push Not at hnone
    have hpick : ∀ a : A, ∃ y ∈ V, y ∉ a.1 := fun a ↦ Set.not_subset.mp (hnone a.1 a.2)
    choose pick hpickV hpickW using hpick
    let f : Fin (n + 1) → Y := fun i ↦ pick (g i)
    have hzU : iterMeet μ n f ∈ U := hVmeet f fun i ↦ hpickV (g i)
    obtain ⟨W, hWA, hzW⟩ := _root_.TopologicalSpace.Opens.mem_sSup.mp (hUA hzU)
    obtain ⟨i, hi⟩ := hg ⟨W, hWA⟩
    have hle : Specialization.toEquiv (iterMeet μ n f) ≤ Specialization.toEquiv (f i) :=
      iterMeet_le hglb n f i
    have hspec : f i ⤳ iterMeet μ n f := Specialization.toEquiv_le_toEquiv.mp hle
    have hmem : f i ∈ W := hspec.mem_open W.isOpen hzW
    have hnot : f i ∉ W := by simpa [f, hi] using hpickW ⟨W, hWA⟩
    exact hnot hmem
  exact _root_.TopologicalSpace.Opens.mem_sSup.mpr ⟨V, hVwb, hxV⟩

end FiniteDistributivity

end Opens

/-! ### Finite Web Spaces from Continuous Binary Meets -/

section ContinuousMeetWeb

/-- If $Y$ is a $T_0$ space whose specialization order has binary meets with continuous meet
operation $\mu : Y \times Y \to Y$, then $Y$ is a $\kappa$-web space for every integer
$\kappa \ge 2$. -/
theorem isKappaWebSpace_of_continuous_meet {Y : Type u} [TopologicalSpace Y] [T0Space Y]
    {μ : Y × Y → Y}
    (hglb : ∀ x y : Y,
      IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
        (Specialization.toEquiv (μ (x, y))))
    (hcont : Continuous μ) {κ : ℕ} (hκ : 2 ≤ κ) :
    IsKappaWebSpace Y (κ : WithTop Cardinal.{u}) := by
  rw [isKappaWebSpace_iff]
  intro x U hU
  obtain ⟨U', hU'U, hU'open, hxU'⟩ := mem_nhds_iff.mp hU
  let n : ℕ := κ - 2
  have hκeq : κ = n + 2 := by omega
  obtain ⟨V, hVopen, hxV, _, hVmeet⟩ :=
    exists_isOpen_iterMeet_subset hglb hcont hU'open hxU' n
  refine ⟨V, hVopen.mem_nhds hxV, fun A hxA hAV hcard ↦ ?_⟩
  rw [hκeq] at hcard
  obtain ⟨g, hg⟩ := exists_surjective_fin_of_card_lt ⟨x, hxA⟩ hcard
  let f : Fin (n + 1) → Y := fun i ↦ (g i).1
  refine ⟨iterMeet μ n f, ?_, hU'U (hVmeet f fun i ↦ hAV (g i).2)⟩
  rw [mem_specLowerBounds_iff]
  intro a ha
  obtain ⟨i, hi⟩ := hg ⟨a, ha⟩
  have hle : Specialization.toEquiv (iterMeet μ n f) ≤ Specialization.toEquiv (f i) :=
    iterMeet_le hglb n f i
  have hspec : f i ⤳ iterMeet μ n f := Specialization.toEquiv_le_toEquiv.mp hle
  simpa [f, hi] using hspec

end ContinuousMeetWeb

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private def withUpperSetBoolMeet :
    Topology.WithUpperSet Bool × Topology.WithUpperSet Bool → Topology.WithUpperSet Bool :=
  fun p ↦
    Topology.WithUpperSet.toUpperSet
      (Topology.WithUpperSet.ofUpperSet p.1 ⊓ Topology.WithUpperSet.ofUpperSet p.2)

private lemma t0Space_withUpperSet_bool : T0Space (Topology.WithUpperSet Bool) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  rw [inseparable_iff_specializes_and] at hxy
  induction x with | toUpperSet a =>
  induction y with | toUpperSet b =>
  rw [Topology.WithUpperSet.toUpperSet_specializes_toUpperSet,
    Topology.WithUpperSet.toUpperSet_specializes_toUpperSet] at hxy
  exact congrArg Topology.WithUpperSet.toUpperSet (le_antisymm hxy.2 hxy.1)

private lemma isGLB_withUpperSetBoolMeet (x y : Topology.WithUpperSet Bool) :
    IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} :
        Set (Specialization (Topology.WithUpperSet Bool)))
      (Specialization.toEquiv (withUpperSetBoolMeet (x, y))) := by
  let e : Bool ≃o Specialization (Topology.WithUpperSet Bool) :=
    orderIsoSpecializationWithUpperSetTopology Bool
  have hraw : IsGLB
      ({Topology.WithUpperSet.ofUpperSet x, Topology.WithUpperSet.ofUpperSet y} : Set Bool)
      (Topology.WithUpperSet.ofUpperSet x ⊓ Topology.WithUpperSet.ofUpperSet y) :=
    isGLB_pair
  have himg := e.isGLB_image.mpr hraw
  rw [Set.image_pair] at himg
  exact himg

private lemma continuous_withUpperSetBoolMeet : Continuous withUpperSetBoolMeet := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  let Ux : Set (Topology.WithUpperSet Bool) :=
    Topology.WithUpperSet.ofUpperSet ⁻¹' Set.Ici (Topology.WithUpperSet.ofUpperSet x)
  let Uy : Set (Topology.WithUpperSet Bool) :=
    Topology.WithUpperSet.ofUpperSet ⁻¹' Set.Ici (Topology.WithUpperSet.ofUpperSet y)
  have hUx : IsOpen Ux := by
    rw [Topology.WithUpperSet.isOpen_ofUpperSet_preimage]
    exact fun _ _ hab ha ↦ le_trans ha hab
  have hUy : IsOpen Uy := by
    rw [Topology.WithUpperSet.isOpen_ofUpperSet_preimage]
    exact fun _ _ hab ha ↦ le_trans ha hab
  refine ⟨Ux ×ˢ Uy, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_, hUx.prod hUy,
    ⟨Set.mem_preimage.mpr (Set.mem_Ici.mpr le_rfl),
      Set.mem_preimage.mpr (Set.mem_Ici.mpr le_rfl)⟩⟩
  have hsub : Topology.WithUpperSet.ofUpperSet (withUpperSetBoolMeet (x, y)) ≤
      Topology.WithUpperSet.ofUpperSet (withUpperSetBoolMeet (a, b)) :=
    inf_le_inf ha hb
  have hup : IsUpperSet (Topology.WithUpperSet.toUpperSet ⁻¹' s) :=
    Topology.WithUpperSet.isUpperSet_toUpperSet_preimage.mpr hs
  exact hup hsub hxy

/-- Nontriviality witness for `Topology.WithUpperSet Bool`. -/
scoped instance instNontrivialWithUpperSetBool : Nontrivial (Topology.WithUpperSet Bool) :=
  ⟨⟨Topology.WithUpperSet.toUpperSet false, Topology.WithUpperSet.toUpperSet true,
    fun h ↦ Bool.false_ne_true (Topology.WithUpperSet.toUpperSet.injective h)⟩⟩

/-- Positive `[Nontrivial]` witness: `Topology.WithUpperSet Bool` is a $\kappa$-web space for
every integer $\kappa \ge 2$. -/
theorem isKappaWebSpace_withUpperSet_bool {κ : ℕ} (hκ : 2 ≤ κ) :
    IsKappaWebSpace (Topology.WithUpperSet Bool) (κ : WithTop Cardinal.{0}) := by
  have ht0 : T0Space (Topology.WithUpperSet Bool) := t0Space_withUpperSet_bool
  exact isKappaWebSpace_of_continuous_meet isGLB_withUpperSetBoolMeet
    continuous_withUpperSetBoolMeet hκ

/-- Positive `[Nontrivial]` witness: the open-set frame `Opens (Topology.WithUpperSet Bool)` is
$\kappa$-distributive for every integer $\kappa \ge 2$. -/
theorem isKappaDistributive_opens_withUpperSet_bool {κ : ℕ} (hκ : 2 ≤ κ) :
    PaperLib.Order.IsKappaDistributive
      (_root_.TopologicalSpace.Opens (Topology.WithUpperSet Bool))
      (κ : WithTop Cardinal.{0}) := by
  have ht0 : T0Space (Topology.WithUpperSet Bool) := t0Space_withUpperSet_bool
  exact Opens.isKappaDistributive_of_continuous_meet isGLB_withUpperSetBoolMeet
    continuous_withUpperSetBoolMeet hκ

/-- Negative `[Nontrivial]` witness: `ℝ` is not a $3$-web space because it is $T_1$ and has no
isolated points. -/
theorem not_isKappaWebSpace_three_real : ¬ IsKappaWebSpace ℝ 3 := by
  intro h
  rw [isKappaWebSpace_iff] at h
  obtain ⟨V, hV, hAV⟩ := h (0 : ℝ) Set.univ Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let y : ℝ := ε / 2
  have hy_ne : y ≠ 0 := ne_of_gt (half_pos hε)
  have h0V : (0 : ℝ) ∈ V := hball (Metric.mem_ball_self hε)
  have hyV : y ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hsub : ({(0 : ℝ), y} : Set ℝ) ⊆ V :=
    Set.insert_subset_iff.mpr ⟨h0V, Set.singleton_subset_iff.mpr hyV⟩
  have hcard : (#({(0 : ℝ), y} : Set ℝ) : WithTop Cardinal.{0}) < (3 : WithTop Cardinal.{0}) := by
    have hle : #({(0 : ℝ), y} : Set ℝ) ≤ (2 : Cardinal.{0}) := by
      calc
        #(insert (0 : ℝ) ({y} : Set ℝ) : Set ℝ) ≤ #({y} : Set ℝ) + 1 := Cardinal.mk_insert_le
        _ = 1 + 1 := by rw [Cardinal.mk_singleton]
        _ = 2 := one_add_one_eq_two
    rw [← WithTop.coe_ofNat 3, WithTop.coe_lt_coe]
    exact hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self 2))
  obtain ⟨z, hz, _⟩ := hAV {(0 : ℝ), y} (Set.mem_insert 0 {y}) hsub hcard
  rw [mem_specLowerBounds_iff] at hz
  have hz0 : (0 : ℝ) = z := (hz 0 (Set.mem_insert 0 {y})).eq
  have hzy : y = z := (hz y (Set.mem_insert_of_mem 0 (Set.mem_singleton y))).eq
  exact hy_ne (hzy.trans hz0.symm)

end Witnesses

end PaperLib.TopologicalSpace
