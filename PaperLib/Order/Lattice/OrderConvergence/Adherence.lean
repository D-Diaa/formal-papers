module

public import PaperLib.Order.Lattice.OrderConvergence.Basic
public import PaperLib.Order.Lattice.OrderConvergence.MacNeilleSublattice
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Closure

/-!
# Order Adherence, Order Topologies, and Regular Sublattice Closures

This module develops transfinite order adherence (`PaperLib.Order.oAdherence1`,
`PaperLib.Order.oAdherence`), transfinite unbounded order adherence
(`PaperLib.Order.uoAdherence1`, `PaperLib.Order.uoAdherence`), the order topology and unbounded
order topology (`PaperLib.Order.orderTopology`, `PaperLib.Order.uoTopology`), and the main
closure theorems for sublattices, ideals, and regular sublattices in infinitely distributive
lattices:

1. **Order topologies and stabilization**: universe-polymorphic characterization of adherence,
   construction of `PaperLib.Order.orderTopology` and `PaperLib.Order.uoTopology`, closedness of
   principal rays, and ordinal stabilization yielding topological closures.
2. **Sublattice closures**: invariance of sublattices under transfinite O- and $\mathfrak{u}$O-
   adherence, the ordinal sandwich $Y_\lambda^O \subseteq Y_\lambda^{\mathfrak{u}O} \subseteq
   Y_{f(\lambda)}^O$, coincidence of O- and $\mathfrak{u}$O-closures of a sublattice in an
   infinitely distributive lattice, and equivalence of O- and $\mathfrak{u}$O-closedness.
3. **Ideals and regular sublattices**: directed-supremum representation for down-sets,
   $\mathrm{A}_1^O = \mathrm{A}_1^{\mathfrak{u}O}$ for ideals, characterization of O-closedness
   in complete lattices via nonempty suprema and infima, and the main theorem
   $Y_1^{\mathfrak{u}O} = Y_1^O = \mathrm{DM}(Y) \cap L$ under Properties (A) and (B).

## Main definitions

- `PaperLib.Order.oAdherence1`, `PaperLib.Order.oAdherence`: first and transfinite O-adherence.
- `PaperLib.Order.uoAdherence1`, `PaperLib.Order.uoAdherence`: first and transfinite
  $\mathfrak{u}$O-adherence.
- `PaperLib.Order.IsOClosed`, `PaperLib.Order.IsUOClosed`: O-closed and $\mathfrak{u}$O-closed
  subsets.
- `PaperLib.Order.orderTopology`, `PaperLib.Order.uoTopology`: the order topology and the
  unbounded order topology.
- `PaperLib.Order.oStabilizeOrd`, `PaperLib.Order.uoStabilizeOrd`: minimal stabilizing ordinals
  for transfinite O- and $\mathfrak{u}$O-adherence.

## Main results

- `PaperLib.Order.mem_oAdherence1_of_net`, `PaperLib.Order.mem_uoAdherence1_of_net`:
  universe-independence of first O- and $\mathfrak{u}$O-adherence.
- `PaperLib.Order.closure_orderTopology_eq_oAdherence`,
  `PaperLib.Order.closure_uoTopology_eq_uoAdherence`: closures in the order and unbounded order
  topologies equal stabilized transfinite adherences.
- `PaperLib.Order.isSublattice_oAdherence`, `PaperLib.Order.isSublattice_uoAdherence`,
  `PaperLib.Order.exists_oAdherence_superset_uoAdherence`,
  `PaperLib.Order.closure_orderTopology_eq_closure_uoTopology_of_sublattice`,
  `PaperLib.Order.isOClosed_iff_isUOClosed_of_sublattice`: sublattice closure and coincidence of
  O- and $\mathfrak{u}$O-closures in infinitely distributive lattices.
- `PaperLib.Order.exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet`,
  `PaperLib.Order.isLowerSet_oAdherence1_of_isLowerSet`,
  `PaperLib.Order.oAdherence1_eq_uoAdherence1_of_ideal`,
  `PaperLib.Order.oAdherence1_eq_uoAdherence1_of_orderIdeal`: adherence of down-sets and ideals.
- `PaperLib.Order.isOClosed_iff_nonempty_sSup_sInf_mem`,
  `PaperLib.Order.isOClosed_of_completeSublattice`,
  `PaperLib.Order.isOClosed_of_nonempty_sSup_sInf_mem`,
  `PaperLib.Order.uoAdherence1_eq_oAdherence1_of_hasPropertyAB`,
  `PaperLib.Order.uoAdherence1_eq_oAdherence1_of_hasNonemptyPropertyAB`: O-closedness in complete
  lattices and regular sublattice closure under Properties (A) and (B).

## References

- K. Abela and E. Chetcuti, *Unbounded order convergence on infinitely distributive lattices*,
  Positivity (2025), `doi:10.1007/s11117-025-01136-w`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag (1980), `doi:10.1007/978-3-642-67678-9`.
- G. Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications, Vol. 25,
  1940.
-/

public section

universe u

namespace PaperLib.Order

/-! ### First Adherence and Universe-Independent Characterization -/

section FirstAdherence

/-- The first O-adherence `X₁^O` of `X ⊆ P`: all elements of `P` that are O-limits of nets in
`X`. -/
@[expose]
def oAdherence1 {P : Type u} [PartialOrder P] (X : Set P) : Set P :=
  {x : P | ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirectedOrder Γ)
    (f : Γ → P), (∀ γ, f γ ∈ X) ∧ OrderConverges f x}

/-- The first $\mathfrak{u}$O-adherence `X₁^{\mathfrak{u}O}` of `X ⊆ L`: all elements of `L`
that are $\mathfrak{u}$O-limits of nets in `X`. -/
@[expose]
def uoAdherence1 {L : Type u} [Lattice L] (X : Set L) : Set L :=
  {x : L | ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirectedOrder Γ)
    (f : Γ → L), (∀ γ, f γ ∈ X) ∧ UOConverges f x}

/-- Definitional unfolding of `PaperLib.Order.oAdherence1`. -/
lemma oAdherence1_def {P : Type u} [PartialOrder P] (X : Set P) :
    oAdherence1 X = {x : P | ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ)
      (_ : IsDirectedOrder Γ) (f : Γ → P), (∀ γ, f γ ∈ X) ∧ OrderConverges f x} := rfl

/-- Definitional unfolding of `PaperLib.Order.uoAdherence1`. -/
lemma uoAdherence1_def {L : Type u} [Lattice L] (X : Set L) :
    uoAdherence1 X = {x : L | ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ)
      (_ : IsDirectedOrder Γ) (f : Γ → L), (∀ γ, f γ ∈ X) ∧ UOConverges f x} := rfl

/-- Characterization of `PaperLib.Order.oAdherence1`. -/
lemma mem_oAdherence1_iff {P : Type u} [PartialOrder P] {X : Set P} {x : P} :
    x ∈ oAdherence1 X ↔ ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ)
      (_ : IsDirectedOrder Γ) (f : Γ → P), (∀ γ, f γ ∈ X) ∧ OrderConverges f x := Iff.rfl

/-- Characterization of `PaperLib.Order.uoAdherence1`. -/
lemma mem_uoAdherence1_iff {L : Type u} [Lattice L] {X : Set L} {x : L} :
    x ∈ uoAdherence1 X ↔ ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ)
      (_ : IsDirectedOrder Γ) (f : Γ → L), (∀ γ, f γ ∈ X) ∧ UOConverges f x := Iff.rfl

/-- Any net in `X` (indexed in an arbitrary universe) order converging to `x` witnesses
`x ∈ oAdherence1 X`. -/
theorem mem_oAdherence1_of_net {Γ : Type*} {P : Type u} [Preorder Γ] [PartialOrder P]
    {X : Set P} {f : Γ → P} {x : P}
    (hfX : ∀ γ, f γ ∈ X) (hf : OrderConverges f x) : x ∈ oAdherence1 X := by
  classical
  obtain ⟨M, N, hMne, hMdir, hMlub, hNne, hNdir, hNglb, h_ev⟩ := hf
  let Λ : Type u := M × Nᵒᵈ
  obtain ⟨m₀, hm₀⟩ := hMne
  obtain ⟨n₀, hn₀⟩ := hNne
  let _ : Nonempty M := ⟨⟨m₀, hm₀⟩⟩
  let _ : Nonempty Nᵒᵈ := ⟨OrderDual.toDual ⟨n₀, hn₀⟩⟩
  let _ : IsDirectedOrder M :=
    ⟨fun a b ↦
      let ⟨m₃, hm₃, hm₁, hm₂⟩ := hMdir a.1 a.2 b.1 b.2
      ⟨⟨m₃, hm₃⟩, hm₁, hm₂⟩⟩
  let _ : IsDirectedOrder Nᵒᵈ :=
    ⟨fun a b ↦
      let ⟨n₃, hn₃, hn₁, hn₂⟩ := hNdir (OrderDual.ofDual a).1 (OrderDual.ofDual a).2
        (OrderDual.ofDual b).1 (OrderDual.ofDual b).2
      ⟨OrderDual.toDual ⟨n₃, hn₃⟩, hn₁, hn₂⟩⟩
  have hpick : ∀ p : Λ, ∃ y ∈ X, y ∈ Set.Icc p.1.1 (OrderDual.ofDual p.2).1 := fun p ↦ by
    obtain ⟨γ₀, hγ₀⟩ := h_ev p.1.1 p.1.2 (OrderDual.ofDual p.2).1 (OrderDual.ofDual p.2).2
    exact ⟨f γ₀, hfX γ₀, hγ₀ γ₀ le_rfl⟩
  choose g hgX hgIcc using hpick
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, g, hgX,
    M, N, ⟨m₀, hm₀⟩, hMdir, hMlub, ⟨n₀, hn₀⟩, hNdir, hNglb, fun m hm n hn ↦ ?_⟩
  refine ⟨(⟨m, hm⟩, OrderDual.toDual ⟨n, hn⟩), fun p hp ↦ ?_⟩
  have hp1 : m ≤ p.1.1 := hp.1
  have hp2 : (OrderDual.ofDual p.2).1 ≤ n := hp.2
  exact ⟨hp1.trans (hgIcc p).1, (hgIcc p).2.trans hp2⟩

/-- Any net in `X` (indexed in an arbitrary universe) unbounded order converging to `x` witnesses
`x ∈ uoAdherence1 X`. -/
theorem mem_uoAdherence1_of_net {Γ : Type*} {L : Type u} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [Lattice L] {X : Set L} {f : Γ → L} {x : L}
    (hfX : ∀ γ, f γ ∈ X) (hf : UOConverges f x) : x ∈ uoAdherence1 X := by
  classical
  have hwit : ∀ p : {p : L × L // p.1 ≤ p.2},
      ∃ M N : Set L, M.Nonempty ∧ DirectedOn (· ≤ ·) M ∧ IsLUB M (clipBotSup p.1.1 p.1.2 x) ∧
        N.Nonempty ∧ DirectedOn (· ≥ ·) N ∧ IsGLB N (clipBotSup p.1.1 p.1.2 x) ∧
        ∀ m ∈ M, ∀ n ∈ N, ∃ γ₀ : Γ, ∀ γ ≥ γ₀,
          clipBotSup p.1.1 p.1.2 (f γ) ∈ Set.Icc m n :=
    fun p ↦ hf p.1.1 p.1.2 p.2
  choose M N hMne hMdir hMlub hNne hNdir hNglb h_ev using hwit
  let IdxTuple := {q : Σ _ : {p : L × L // p.1 ≤ p.2}, L × L //
    q.2.1 ∈ M q.1 ∧ q.2.2 ∈ N q.1}
  let Λ : Type u := Finset IdxTuple
  let _ : Nonempty Λ := ⟨∅⟩
  have hfin_ev : ∀ F : Λ, ∃ γ₀ : Γ, ∀ γ ≥ γ₀, ∀ q ∈ F,
      clipBotSup q.1.1.1.1 q.1.1.1.2 (f γ) ∈ Set.Icc q.1.2.1 q.1.2.2 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨γ₀⟩ := ‹Nonempty Γ›
      exact ⟨γ₀, fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert q F hq ih =>
      obtain ⟨γ₁, hγ₁⟩ := ih
      obtain ⟨γ₂, hγ₂⟩ := h_ev q.1.1 q.1.2.1 q.2.1 q.1.2.2 q.2.2
      obtain ⟨γ₀, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
      refine ⟨γ₀, fun γ hγ r hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hrF
      · exact hγ₂ γ (h₂.trans hγ)
      · exact hγ₁ γ (h₁.trans hγ) r hrF
  choose γ_of hγ_of using hfin_ev
  let g : Λ → L := fun F ↦ f (γ_of F)
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, g, fun F ↦ hfX (γ_of F), ?_⟩
  intro s t hst
  let p : {p : L × L // p.1 ≤ p.2} := ⟨(s, t), hst⟩
  refine ⟨M p, N p, hMne p, hMdir p, hMlub p, hNne p, hNdir p, hNglb p, fun m hm n hn ↦ ?_⟩
  let q : IdxTuple := ⟨⟨p, (m, n)⟩, hm, hn⟩
  refine ⟨{q}, fun F hqF ↦ ?_⟩
  exact hγ_of F (γ_of F) le_rfl q (hqF (Finset.mem_singleton_self q))

/-- `X ⊆ oAdherence1 X` for every subset `X`. -/
theorem subset_oAdherence1 {P : Type u} [PartialOrder P] (X : Set P) : X ⊆ oAdherence1 X :=
  fun x hx ↦ mem_oAdherence1_of_net (Γ := Unit) (f := fun _ ↦ x) (fun _ ↦ hx)
    (orderConverges_const x)

/-- `X ⊆ uoAdherence1 X` for every subset `X`. -/
theorem subset_uoAdherence1 {L : Type u} [Lattice L] (X : Set L) : X ⊆ uoAdherence1 X :=
  fun x hx ↦ mem_uoAdherence1_of_net (Γ := Unit) (f := fun _ ↦ x) (fun _ ↦ hx)
    (uoConverges_const x)

/-- Monotonicity of `PaperLib.Order.oAdherence1`. -/
theorem oAdherence1_mono {P : Type u} [PartialOrder P] {X Y : Set P} (h : X ⊆ Y) :
    oAdherence1 X ⊆ oAdherence1 Y := by
  rintro x ⟨Γ, _, _, _, f, hfX, hf⟩
  exact ⟨Γ, inferInstance, inferInstance, inferInstance, f, fun γ ↦ h (hfX γ), hf⟩

/-- Monotonicity of `PaperLib.Order.uoAdherence1`. -/
theorem uoAdherence1_mono {L : Type u} [Lattice L] {X Y : Set L} (h : X ⊆ Y) :
    uoAdherence1 X ⊆ uoAdherence1 Y := by
  rintro x ⟨Γ, _, _, _, f, hfX, hf⟩
  exact ⟨Γ, inferInstance, inferInstance, inferInstance, f, fun γ ↦ h (hfX γ), hf⟩

/-- In an infinitely distributive lattice, `oAdherence1 X ⊆ uoAdherence1 X`. -/
theorem oAdherence1_subset_uoAdherence1 {L : Type u} [Lattice L] [IsInfiniteDistrib L]
    (X : Set L) : oAdherence1 X ⊆ uoAdherence1 X := by
  rintro x ⟨Γ, _, _, _, f, hfX, hf⟩
  exact ⟨Γ, inferInstance, inferInstance, inferInstance, f, hfX, hf.uoConverges⟩

end FirstAdherence

/-! ### Transfinite Adherence and Order Topologies -/

section TransfiniteAndTopology

/-- Transfinite `λ`-O-adherence `X_λ^O` of `X ⊆ P` for ordinals `λ : Ordinal.{u}`. -/
@[expose]
noncomputable def oAdherence {P : Type u} [PartialOrder P] (X : Set P) (a : Ordinal.{u}) :
    Set P :=
  if a = 0 then X else oAdherence1 (⋃ b : Set.Iio a, oAdherence X b.1)
termination_by a
decreasing_by exact b.2

/-- Transfinite `λ`-$\mathfrak{u}$O-adherence `X_λ^{\mathfrak{u}O}` of `X ⊆ L` for ordinals
`λ : Ordinal.{u}`. -/
@[expose]
noncomputable def uoAdherence {L : Type u} [Lattice L] (X : Set L) (a : Ordinal.{u}) :
    Set L :=
  if a = 0 then X else uoAdherence1 (⋃ b : Set.Iio a, uoAdherence X b.1)
termination_by a
decreasing_by exact b.2

/-- Base case `X₀^O = X`. -/
@[simp, grind =]
lemma oAdherence_zero {P : Type u} [PartialOrder P] (X : Set P) : oAdherence X 0 = X := by
  rw [oAdherence]
  simp

/-- Base case `X₀^{\mathfrak{u}O} = X`. -/
@[simp, grind =]
lemma uoAdherence_zero {L : Type u} [Lattice L] (X : Set L) : uoAdherence X 0 = X := by
  rw [uoAdherence]
  simp

/-- Unfolding of `PaperLib.Order.oAdherence` for `0 < a`. -/
lemma oAdherence_of_pos {P : Type u} [PartialOrder P] (X : Set P) {a : Ordinal.{u}}
    (ha : 0 < a) :
    oAdherence X a = oAdherence1 (⋃ b < a, oAdherence X b) := by
  rw [oAdherence, ite_eq_right_iff.mpr (fun h ↦ absurd h ha.ne')]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio]

/-- Unfolding of `PaperLib.Order.uoAdherence` for `0 < a`. -/
lemma uoAdherence_of_pos {L : Type u} [Lattice L] (X : Set L) {a : Ordinal.{u}}
    (ha : 0 < a) :
    uoAdherence X a = uoAdherence1 (⋃ b < a, uoAdherence X b) := by
  rw [uoAdherence, ite_eq_right_iff.mpr (fun h ↦ absurd h ha.ne')]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio]

/-- Monotonicity of `PaperLib.Order.oAdherence X` in the ordinal index. -/
theorem oAdherence_mono_right {P : Type u} [PartialOrder P] (X : Set P) :
    Monotone (oAdherence X) := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · exact Set.Subset.rfl
    · rw [oAdherence_zero, oAdherence_of_pos X (pos_iff_ne_zero.mpr hb)]
      refine (subset_oAdherence1 _).trans (oAdherence1_mono ?_)
      exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨0, pos_iff_ne_zero.mpr hb,
        by simpa [oAdherence_zero] using hx⟩
  · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    rw [oAdherence_of_pos X ha_pos, oAdherence_of_pos X hb_pos]
    exact oAdherence1_mono (Set.iUnion₂_mono' fun c hc ↦ ⟨c, hc.trans_le hab, Set.Subset.rfl⟩)

/-- Monotonicity of `PaperLib.Order.uoAdherence X` in the ordinal index. -/
theorem uoAdherence_mono_right {L : Type u} [Lattice L] (X : Set L) :
    Monotone (uoAdherence X) := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · exact Set.Subset.rfl
    · rw [uoAdherence_zero, uoAdherence_of_pos X (pos_iff_ne_zero.mpr hb)]
      refine (subset_uoAdherence1 _).trans (uoAdherence1_mono ?_)
      exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨0, pos_iff_ne_zero.mpr hb,
        by simpa [uoAdherence_zero] using hx⟩
  · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    rw [uoAdherence_of_pos X ha_pos, uoAdherence_of_pos X hb_pos]
    exact uoAdherence1_mono (Set.iUnion₂_mono' fun c hc ↦ ⟨c, hc.trans_le hab, Set.Subset.rfl⟩)

/-- Successor step `X_{a+1}^O = (X_a^O)₁^O`. -/
@[simp, grind =]
lemma oAdherence_succ {P : Type u} [PartialOrder P] (X : Set P) (a : Ordinal.{u}) :
    oAdherence X (a + 1) = oAdherence1 (oAdherence X a) := by
  have hpos : (0 : Ordinal.{u}) < a + 1 := by
    rw [← _root_.Order.succ_eq_add_one]
    exact bot_le.trans_lt (_root_.Order.lt_succ a)
  rw [oAdherence_of_pos X hpos]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun b hb ↦ oAdherence_mono_right X ?_
    rwa [← _root_.Order.lt_succ_iff, _root_.Order.succ_eq_add_one]
  · refine Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset ?_ Set.Subset.rfl)
    rw [← _root_.Order.succ_eq_add_one]
    exact _root_.Order.lt_succ a

/-- Successor step `X_{a+1}^{\mathfrak{u}O} = (X_a^{\mathfrak{u}O})₁^{\mathfrak{u}O}`. -/
@[simp, grind =]
lemma uoAdherence_succ {L : Type u} [Lattice L] (X : Set L) (a : Ordinal.{u}) :
    uoAdherence X (a + 1) = uoAdherence1 (uoAdherence X a) := by
  have hpos : (0 : Ordinal.{u}) < a + 1 := by
    rw [← _root_.Order.succ_eq_add_one]
    exact bot_le.trans_lt (_root_.Order.lt_succ a)
  rw [uoAdherence_of_pos X hpos]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun b hb ↦ uoAdherence_mono_right X ?_
    rwa [← _root_.Order.lt_succ_iff, _root_.Order.succ_eq_add_one]
  · refine Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset ?_ Set.Subset.rfl)
    rw [← _root_.Order.succ_eq_add_one]
    exact _root_.Order.lt_succ a

/-- `oAdherence X 1 = oAdherence1 X`. -/
@[simp]
lemma oAdherence_one {P : Type u} [PartialOrder P] (X : Set P) :
    oAdherence X 1 = oAdherence1 X := by
  rw [← zero_add (1 : Ordinal.{u}), oAdherence_succ, oAdherence_zero]

/-- `uoAdherence X 1 = uoAdherence1 X`. -/
@[simp]
lemma uoAdherence_one {L : Type u} [Lattice L] (X : Set L) :
    uoAdherence X 1 = uoAdherence1 X := by
  rw [← zero_add (1 : Ordinal.{u}), uoAdherence_succ, uoAdherence_zero]

/-- A subset `X ⊆ P` is *O-closed* if `oAdherence1 X = X`. -/
@[expose]
def IsOClosed {P : Type u} [PartialOrder P] (X : Set P) : Prop := oAdherence1 X = X

/-- A subset `X ⊆ L` is *$\mathfrak{u}$O-closed* if `uoAdherence1 X = X`. -/
@[expose]
def IsUOClosed {L : Type u} [Lattice L] (X : Set L) : Prop := uoAdherence1 X = X

/-- Characterization of `PaperLib.Order.IsOClosed`. -/
@[simp, grind =]
lemma isOClosed_iff {P : Type u} [PartialOrder P] {X : Set P} :
    IsOClosed X ↔ oAdherence1 X = X := Iff.rfl

/-- Characterization of `PaperLib.Order.IsUOClosed`. -/
@[simp, grind =]
lemma isUOClosed_iff {L : Type u} [Lattice L] {X : Set L} :
    IsUOClosed X ↔ uoAdherence1 X = X := Iff.rfl

/-- `IsOClosed X` holds if and only if `oAdherence1 X ⊆ X`. -/
lemma isOClosed_iff_subset {P : Type u} [PartialOrder P] {X : Set P} :
    IsOClosed X ↔ oAdherence1 X ⊆ X :=
  ⟨fun h ↦ h.subset, fun h ↦ Set.Subset.antisymm h (subset_oAdherence1 X)⟩

/-- `IsUOClosed X` holds if and only if `uoAdherence1 X ⊆ X`. -/
lemma isUOClosed_iff_subset {L : Type u} [Lattice L] {X : Set L} :
    IsUOClosed X ↔ uoAdherence1 X ⊆ X :=
  ⟨fun h ↦ h.subset, fun h ↦ Set.Subset.antisymm h (subset_uoAdherence1 X)⟩

/-- Every $\mathfrak{u}$O-closed subset of an infinitely distributive lattice is O-closed. -/
theorem IsUOClosed.isOClosed {L : Type u} [Lattice L] [IsInfiniteDistrib L] {X : Set L}
    (hX : IsUOClosed X) : IsOClosed X :=
  isOClosed_iff_subset.mpr ((oAdherence1_subset_uoAdherence1 X).trans hX.subset)

private lemma exists_cofinal_or_eventually_compl {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] (S : Set Γ) :
    (∃ (_ : Nonempty S) (_ : IsDirectedOrder S), ∀ γ : Γ, ∃ s : S, γ ≤ s.1) ∨
      (∃ γ₀ : Γ, ∀ γ ≥ γ₀, γ ∉ S) := by
  by_cases hcof : ∀ γ : Γ, ∃ s ∈ S, γ ≤ s
  · left
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    obtain ⟨s₀, hs₀, _⟩ := hcof γ₀
    have hne : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
    have hdir : IsDirectedOrder S :=
      ⟨fun a b ↦
        let ⟨γ, ha, hb⟩ := directed_of (· ≤ ·) a.1 b.1
        let ⟨s, hs, hγs⟩ := hcof γ
        ⟨⟨s, hs⟩, ha.trans hγs, hb.trans hγs⟩⟩
    exact ⟨hne, hdir, fun γ ↦ let ⟨s, hs, hγs⟩ := hcof γ; ⟨⟨s, hs⟩, hγs⟩⟩
  · right
    push Not at hcof
    obtain ⟨γ₀, hγ₀⟩ := hcof
    exact ⟨γ₀, fun γ hγ hmem ↦ hγ₀ γ hmem hγ⟩

/-- `∅` is O-closed. -/
theorem isOClosed_empty {P : Type u} [PartialOrder P] : IsOClosed (∅ : Set P) := by
  refine isOClosed_iff_subset.mpr fun x hx ↦ ?_
  obtain ⟨Γ, _, ⟨γ₀⟩, _, f, hf, _⟩ := hx
  exact hf γ₀

/-- `∅` is $\mathfrak{u}$O-closed. -/
theorem isUOClosed_empty {L : Type u} [Lattice L] : IsUOClosed (∅ : Set L) := by
  refine isUOClosed_iff_subset.mpr fun x hx ↦ ?_
  obtain ⟨Γ, _, ⟨γ₀⟩, _, f, hf, _⟩ := hx
  exact hf γ₀

/-- Arbitrary intersections of O-closed sets are O-closed. -/
theorem isOClosed_sInter {P : Type u} [PartialOrder P] {𝒜 : Set (Set P)}
    (h𝒜 : ∀ A ∈ 𝒜, IsOClosed A) : IsOClosed (⋂₀ 𝒜) := by
  refine isOClosed_iff_subset.mpr fun x hx A hA ↦ ?_
  exact (h𝒜 A hA).subset (oAdherence1_mono (Set.sInter_subset_of_mem hA) hx)

/-- Arbitrary intersections of $\mathfrak{u}$O-closed sets are $\mathfrak{u}$O-closed. -/
theorem isUOClosed_sInter {L : Type u} [Lattice L] {𝒜 : Set (Set L)}
    (h𝒜 : ∀ A ∈ 𝒜, IsUOClosed A) : IsUOClosed (⋂₀ 𝒜) := by
  refine isUOClosed_iff_subset.mpr fun x hx A hA ↦ ?_
  exact (h𝒜 A hA).subset (uoAdherence1_mono (Set.sInter_subset_of_mem hA) hx)

/-- Binary unions of O-closed sets are O-closed. -/
theorem IsOClosed.union {P : Type u} [PartialOrder P] {A B : Set P}
    (hA : IsOClosed A) (hB : IsOClosed B) : IsOClosed (A ∪ B) := by
  refine isOClosed_iff_subset.mpr fun x hx ↦ ?_
  obtain ⟨Γ, _, _, _, f, hfAB, hf⟩ := hx
  rcases exists_cofinal_or_eventually_compl {γ : Γ | f γ ∈ A} with
    ⟨_, _, hcof⟩ | ⟨γ₀, hγ₀⟩
  · left
    exact hA.subset (mem_oAdherence1_of_net (f := f ∘ Subtype.val)
      (fun s ↦ s.2) (hf.comp_cofinal (fun _ _ h ↦ h) hcof))
  · right
    let _ : Nonempty (Set.Ici γ₀) := ⟨⟨γ₀, le_rfl⟩⟩
    let _ : IsDirectedOrder (Set.Ici γ₀) :=
      ⟨fun a b ↦
        let ⟨γ, ha, hb⟩ := directed_of (· ≤ ·) a.1 b.1
        ⟨⟨γ, a.2.trans ha⟩, ha, hb⟩⟩
    have hcof_ici : ∀ γ : Γ, ∃ t : Set.Ici γ₀, γ ≤ t.1 := fun γ ↦
      let ⟨t, ht1, ht2⟩ := directed_of (· ≤ ·) γ γ₀
      ⟨⟨t, ht2⟩, ht1⟩
    have hfB : ∀ t : Set.Ici γ₀, f t.1 ∈ B := fun t ↦
      (hfAB t.1).resolve_left (hγ₀ t.1 t.2)
    exact hB.subset (mem_oAdherence1_of_net hfB (hf.comp_cofinal (fun _ _ h ↦ h) hcof_ici))

/-- Binary unions of $\mathfrak{u}$O-closed sets are $\mathfrak{u}$O-closed. -/
theorem IsUOClosed.union {L : Type u} [Lattice L] {A B : Set L}
    (hA : IsUOClosed A) (hB : IsUOClosed B) : IsUOClosed (A ∪ B) := by
  refine isUOClosed_iff_subset.mpr fun x hx ↦ ?_
  obtain ⟨Γ, _, _, _, f, hfAB, hf⟩ := hx
  rcases exists_cofinal_or_eventually_compl {γ : Γ | f γ ∈ A} with
    ⟨_, _, hcof⟩ | ⟨γ₀, hγ₀⟩
  · left
    exact hA.subset (mem_uoAdherence1_of_net (f := f ∘ Subtype.val)
      (fun s ↦ s.2) (hf.comp_cofinal (fun _ _ h ↦ h) hcof))
  · right
    let _ : Nonempty (Set.Ici γ₀) := ⟨⟨γ₀, le_rfl⟩⟩
    let _ : IsDirectedOrder (Set.Ici γ₀) :=
      ⟨fun a b ↦
        let ⟨γ, ha, hb⟩ := directed_of (· ≤ ·) a.1 b.1
        ⟨⟨γ, a.2.trans ha⟩, ha, hb⟩⟩
    have hcof_ici : ∀ γ : Γ, ∃ t : Set.Ici γ₀, γ ≤ t.1 := fun γ ↦
      let ⟨t, ht1, ht2⟩ := directed_of (· ≤ ·) γ γ₀
      ⟨⟨t, ht2⟩, ht1⟩
    have hfB : ∀ t : Set.Ici γ₀, f t.1 ∈ B := fun t ↦
      (hfAB t.1).resolve_left (hγ₀ t.1 t.2)
    exact hB.subset (mem_uoAdherence1_of_net hfB (hf.comp_cofinal (fun _ _ h ↦ h) hcof_ici))

/-- The *order topology* on a partial order `P`, whose closed sets are the O-closed sets. -/
@[expose, instance_reducible]
def orderTopology (P : Type u) [PartialOrder P] : TopologicalSpace P :=
  TopologicalSpace.ofClosed {X : Set P | IsOClosed X}
    isOClosed_empty (fun _ h ↦ isOClosed_sInter h) (fun _ hA _ hB ↦ IsOClosed.union hA hB)

/-- The *$\mathfrak{u}$O-topology* on a lattice `L`, whose closed sets are the
$\mathfrak{u}$O-closed sets. -/
@[expose, instance_reducible]
def uoTopology (L : Type u) [Lattice L] : TopologicalSpace L :=
  TopologicalSpace.ofClosed {X : Set L | IsUOClosed X}
    isUOClosed_empty (fun _ h ↦ isUOClosed_sInter h) (fun _ hA _ hB ↦ IsUOClosed.union hA hB)

/-- Closed sets of `PaperLib.Order.orderTopology P` are precisely the O-closed sets. -/
@[grind =]
lemma isClosed_orderTopology_iff {P : Type u} [PartialOrder P] {X : Set P} :
    @IsClosed P (orderTopology P) X ↔ IsOClosed X := by
  let _ : TopologicalSpace P := orderTopology P
  rw [← isOpen_compl_iff]
  have hmem : IsOpen Xᶜ ↔ IsOClosed Xᶜᶜ := Iff.rfl
  rw [hmem, compl_compl]

/-- Closed sets of `PaperLib.Order.uoTopology L` are precisely the $\mathfrak{u}$O-closed
sets. -/
@[grind =]
lemma isClosed_uoTopology_iff {L : Type u} [Lattice L] {X : Set L} :
    @IsClosed L (uoTopology L) X ↔ IsUOClosed X := by
  let _ : TopologicalSpace L := uoTopology L
  rw [← isOpen_compl_iff]
  have hmem : IsOpen Xᶜ ↔ IsUOClosed Xᶜᶜ := Iff.rfl
  rw [hmem, compl_compl]

/-- Every lower ray `Set.Iic a` is O-closed in any partial order. -/
theorem isOClosed_Iic {P : Type u} [PartialOrder P] (a : P) : IsOClosed (Set.Iic a) := by
  refine isOClosed_iff_subset.mpr ?_
  rintro x ⟨Γ, _, _, _, f, hf, hconv⟩
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact hconv.eventually_le_imp_le ⟨γ₀, fun γ _ ↦ hf γ⟩

/-- Every upper ray `Set.Ici a` is O-closed in any partial order. -/
theorem isOClosed_Ici {P : Type u} [PartialOrder P] (a : P) : IsOClosed (Set.Ici a) := by
  refine isOClosed_iff_subset.mpr ?_
  rintro x ⟨Γ, _, _, _, f, hf, hconv⟩
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact hconv.eventually_ge_imp_ge ⟨γ₀, fun γ _ ↦ hf γ⟩

/-- Every lower ray `Set.Iic a` is $\mathfrak{u}$O-closed in any lattice. -/
theorem isUOClosed_Iic {L : Type u} [Lattice L] (a : L) : IsUOClosed (Set.Iic a) := by
  refine isUOClosed_iff_subset.mpr ?_
  rintro x ⟨Γ, _, _, _, f, hf, hconv⟩
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact hconv.eventually_le_imp_le ⟨γ₀, fun γ _ ↦ hf γ⟩

/-- Every upper ray `Set.Ici a` is $\mathfrak{u}$O-closed in any lattice. -/
theorem isUOClosed_Ici {L : Type u} [Lattice L] (a : L) : IsUOClosed (Set.Ici a) := by
  refine isUOClosed_iff_subset.mpr ?_
  rintro x ⟨Γ, _, _, _, f, hf, hconv⟩
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact hconv.eventually_ge_imp_ge ⟨γ₀, fun γ _ ↦ hf γ⟩

/-- Existence of a stabilizing ordinal for transfinite O-adherence. -/
theorem exists_oAdherence_eq_succ {P : Type u} [PartialOrder P] (X : Set P) :
    ∃ a : Ordinal.{u}, oAdherence X a = oAdherence X (a + 1) := by
  have hninj := Cardinal.not_injective_limitation_set (oAdherence X)
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hninj
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hfab, hne⟩ := hninj
  have hne' : a ≠ b := fun h ↦ hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · refine ⟨a, Set.Subset.antisymm ?_ ?_⟩
    · exact oAdherence_mono_right X (_root_.Order.lt_succ a).le
    · calc oAdherence X (a + 1) ⊆ oAdherence X b :=
            oAdherence_mono_right X (_root_.Order.add_one_le_of_lt hlt)
        _ = oAdherence X a := hfab.symm
  · refine ⟨b, Set.Subset.antisymm ?_ ?_⟩
    · exact oAdherence_mono_right X (_root_.Order.lt_succ b).le
    · calc oAdherence X (b + 1) ⊆ oAdherence X a :=
            oAdherence_mono_right X (_root_.Order.add_one_le_of_lt hlt)
        _ = oAdherence X b := hfab

/-- Existence of a stabilizing ordinal for transfinite $\mathfrak{u}$O-adherence. -/
theorem exists_uoAdherence_eq_succ {L : Type u} [Lattice L] (X : Set L) :
    ∃ a : Ordinal.{u}, uoAdherence X a = uoAdherence X (a + 1) := by
  have hninj := Cardinal.not_injective_limitation_set (uoAdherence X)
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hninj
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hfab, hne⟩ := hninj
  have hne' : a ≠ b := fun h ↦ hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · refine ⟨a, Set.Subset.antisymm ?_ ?_⟩
    · exact uoAdherence_mono_right X (_root_.Order.lt_succ a).le
    · calc uoAdherence X (a + 1) ⊆ uoAdherence X b :=
            uoAdherence_mono_right X (_root_.Order.add_one_le_of_lt hlt)
        _ = uoAdherence X a := hfab.symm
  · refine ⟨b, Set.Subset.antisymm ?_ ?_⟩
    · exact uoAdherence_mono_right X (_root_.Order.lt_succ b).le
    · calc uoAdherence X (b + 1) ⊆ uoAdherence X a :=
            uoAdherence_mono_right X (_root_.Order.add_one_le_of_lt hlt)
        _ = uoAdherence X b := hfab

/-- Minimal ordinal `α` where `oAdherence X α = oAdherence X (α + 1)`. -/
@[expose]
noncomputable def oStabilizeOrd {P : Type u} [PartialOrder P] (X : Set P) : Ordinal.{u} :=
  sInf {a : Ordinal.{u} | oAdherence X a = oAdherence X (a + 1)}

/-- Minimal ordinal `β` where `uoAdherence X β = uoAdherence X (β + 1)`. -/
@[expose]
noncomputable def uoStabilizeOrd {L : Type u} [Lattice L] (X : Set L) : Ordinal.{u} :=
  sInf {a : Ordinal.{u} | uoAdherence X a = uoAdherence X (a + 1)}

/-- `oStabilizeOrd X` stabilizes O-adherence. -/
lemma oAdherence_oStabilizeOrd_succ {P : Type u} [PartialOrder P] (X : Set P) :
    oAdherence X (oStabilizeOrd X) = oAdherence X (oStabilizeOrd X + 1) := by
  obtain ⟨a, ha⟩ := exists_oAdherence_eq_succ X
  exact csInf_mem
    (show Set.Nonempty {a : Ordinal.{u} | oAdherence X a = oAdherence X (a + 1)} from ⟨a, ha⟩)

/-- `uoStabilizeOrd X` stabilizes $\mathfrak{u}$O-adherence. -/
lemma uoAdherence_uoStabilizeOrd_succ {L : Type u} [Lattice L] (X : Set L) :
    uoAdherence X (uoStabilizeOrd X) = uoAdherence X (uoStabilizeOrd X + 1) := by
  obtain ⟨a, ha⟩ := exists_uoAdherence_eq_succ X
  exact csInf_mem
    (show Set.Nonempty {a : Ordinal.{u} | uoAdherence X a = uoAdherence X (a + 1)} from ⟨a, ha⟩)

/-- Once O-adherence stabilizes at `a`, it remains constant for all `b ≥ a`. -/
theorem oAdherence_eq_of_stabilized {P : Type u} [PartialOrder P] {X : Set P} {a b : Ordinal.{u}}
    (hstab : oAdherence X a = oAdherence X (a + 1)) (hab : a ≤ b) :
    oAdherence X b = oAdherence X a := by
  have hclosed : IsOClosed (oAdherence X a) := by
    rw [isOClosed_iff, ← oAdherence_succ]
    exact hstab.symm
  induction b using WellFoundedLT.induction with | ind b IH
  refine Set.Subset.antisymm ?_ (oAdherence_mono_right X hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact Set.Subset.rfl
  · have hbpos : 0 < b := (bot_le : (0 : Ordinal.{u}) ≤ a).trans_lt hlt
    rw [oAdherence_of_pos X hbpos]
    refine (oAdherence1_mono (Set.iUnion₂_subset fun c hc ↦ ?_)).trans hclosed.subset
    rcases le_or_gt c a with hca | hac
    · exact oAdherence_mono_right X hca
    · exact (IH c hc hac.le).subset

/-- Once $\mathfrak{u}$O-adherence stabilizes at `a`, it remains constant for all `b ≥ a`. -/
theorem uoAdherence_eq_of_stabilized {L : Type u} [Lattice L] {X : Set L}
    {a b : Ordinal.{u}} (hstab : uoAdherence X a = uoAdherence X (a + 1)) (hab : a ≤ b) :
    uoAdherence X b = uoAdherence X a := by
  have hclosed : IsUOClosed (uoAdherence X a) := by
    rw [isUOClosed_iff, ← uoAdherence_succ]
    exact hstab.symm
  induction b using WellFoundedLT.induction with | ind b IH
  refine Set.Subset.antisymm ?_ (uoAdherence_mono_right X hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact Set.Subset.rfl
  · have hbpos : 0 < b := (bot_le : (0 : Ordinal.{u}) ≤ a).trans_lt hlt
    rw [uoAdherence_of_pos X hbpos]
    refine (uoAdherence1_mono (Set.iUnion₂_subset fun c hc ↦ ?_)).trans hclosed.subset
    rcases le_or_gt c a with hca | hac
    · exact uoAdherence_mono_right X hca
    · exact (IH c hc hac.le).subset

/-- Every O-closed set containing `X` contains `oAdherence X a` for all `a`. -/
theorem oAdherence_subset_of_isOClosed {P : Type u} [PartialOrder P] {X C : Set P}
    (hXC : X ⊆ C) (hC : IsOClosed C) (a : Ordinal.{u}) : oAdherence X a ⊆ C := by
  induction a using WellFoundedLT.induction with | ind a IH
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [oAdherence_zero] using hXC
  · rw [oAdherence_of_pos X (pos_iff_ne_zero.mpr ha)]
    exact (oAdherence1_mono (Set.iUnion₂_subset fun b hb ↦ IH b hb)).trans hC.subset

/-- Every $\mathfrak{u}$O-closed set containing `X` contains `uoAdherence X a` for all `a`. -/
theorem uoAdherence_subset_of_isUOClosed {L : Type u} [Lattice L] {X C : Set L}
    (hXC : X ⊆ C) (hC : IsUOClosed C) (a : Ordinal.{u}) : uoAdherence X a ⊆ C := by
  induction a using WellFoundedLT.induction with | ind a IH
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [uoAdherence_zero] using hXC
  · rw [uoAdherence_of_pos X (pos_iff_ne_zero.mpr ha)]
    exact (uoAdherence1_mono (Set.iUnion₂_subset fun b hb ↦ IH b hb)).trans hC.subset

/-- The closure of `X` in `orderTopology P` equals `oAdherence X (oStabilizeOrd X)`. -/
theorem closure_orderTopology_eq_oAdherence {P : Type u} [PartialOrder P] (X : Set P) :
    @closure P (orderTopology P) X = oAdherence X (oStabilizeOrd X) := by
  let _ : TopologicalSpace P := orderTopology P
  have hclosed : IsClosed (oAdherence X (oStabilizeOrd X)) := by
    rw [isClosed_orderTopology_iff, isOClosed_iff, ← oAdherence_succ]
    exact (oAdherence_oStabilizeOrd_succ X).symm
  have hsub : X ⊆ oAdherence X (oStabilizeOrd X) := by
    simpa [oAdherence_zero] using oAdherence_mono_right X (bot_le : (0 : Ordinal.{u}) ≤ _)
  exact Set.Subset.antisymm (closure_minimal hsub hclosed)
    (oAdherence_subset_of_isOClosed subset_closure
      (isClosed_orderTopology_iff.mp isClosed_closure) _)

/-- The closure of `X` in `uoTopology L` equals `uoAdherence X (uoStabilizeOrd X)`. -/
theorem closure_uoTopology_eq_uoAdherence {L : Type u} [Lattice L] (X : Set L) :
    @closure L (uoTopology L) X = uoAdherence X (uoStabilizeOrd X) := by
  let _ : TopologicalSpace L := uoTopology L
  have hclosed : IsClosed (uoAdherence X (uoStabilizeOrd X)) := by
    rw [isClosed_uoTopology_iff, isUOClosed_iff, ← uoAdherence_succ]
    exact (uoAdherence_uoStabilizeOrd_succ X).symm
  have hsub : X ⊆ uoAdherence X (uoStabilizeOrd X) := by
    simpa [uoAdherence_zero] using uoAdherence_mono_right X (bot_le : (0 : Ordinal.{u}) ≤ _)
  exact Set.Subset.antisymm (closure_minimal hsub hclosed)
    (uoAdherence_subset_of_isUOClosed subset_closure
      (isClosed_uoTopology_iff.mp isClosed_closure) _)

/-- In an infinitely distributive lattice, the O-closure of `X` is contained in its
$\mathfrak{u}$O-closure. -/
theorem closure_orderTopology_subset_closure_uoTopology {L : Type u} [Lattice L]
    [IsInfiniteDistrib L] (X : Set L) :
    @closure L (orderTopology L) X ⊆ @closure L (uoTopology L) X := by
  have hclosed : IsOClosed (@closure L (uoTopology L) X) :=
    (isClosed_uoTopology_iff.mp (@isClosed_closure L (uoTopology L) X)).isOClosed
  exact @closure_minimal L (orderTopology L) X _ (@subset_closure L (uoTopology L) X)
    (isClosed_orderTopology_iff.mpr hclosed)

end TransfiniteAndTopology

/-! ### Sublattice Adherence and Coincidence of O- and uO-Closures -/

section SublatticeClosures

variable {L : Type u} [Lattice L] [IsInfiniteDistrib L]

/-- The first O-adherence of a sublattice of an infinitely distributive lattice is a
sublattice. -/
theorem isSublattice_oAdherence1 {Y : Set L} (hY : IsSublattice Y) :
    IsSublattice (oAdherence1 Y) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨Γ₁, _, _, _, f, hfY, hf⟩ y ⟨Γ₂, _, _, _, g, hgY, hg⟩
    exact mem_oAdherence1_of_net (fun p : Γ₁ × Γ₂ ↦ hY.1 (hfY p.1) (hgY p.2)) (hf.prod_sup hg)
  · rintro x ⟨Γ₁, _, _, _, f, hfY, hf⟩ y ⟨Γ₂, _, _, _, g, hgY, hg⟩
    exact mem_oAdherence1_of_net (fun p : Γ₁ × Γ₂ ↦ hY.2 (hfY p.1) (hgY p.2)) (hf.prod_inf hg)

/-- The first $\mathfrak{u}$O-adherence of a sublattice of an infinitely distributive lattice is a
sublattice. -/
theorem isSublattice_uoAdherence1 {Y : Set L} (hY : IsSublattice Y) :
    IsSublattice (uoAdherence1 Y) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨Γ₁, _, _, _, f, hfY, hf⟩ y ⟨Γ₂, _, _, _, g, hgY, hg⟩
    exact mem_uoAdherence1_of_net (fun p : Γ₁ × Γ₂ ↦ hY.1 (hfY p.1) (hgY p.2)) (hf.prod_sup hg)
  · rintro x ⟨Γ₁, _, _, _, f, hfY, hf⟩ y ⟨Γ₂, _, _, _, g, hgY, hg⟩
    exact mem_uoAdherence1_of_net (fun p : Γ₁ × Γ₂ ↦ hY.2 (hfY p.1) (hgY p.2)) (hf.prod_inf hg)

/-- For every ordinal `λ`, `oAdherence Y λ` of a sublattice `Y` in an infinitely distributive
lattice is a sublattice. -/
theorem isSublattice_oAdherence (Y : Sublattice L) (a : Ordinal.{u}) :
    IsSublattice (oAdherence (Y : Set L) a) := by
  induction a using WellFoundedLT.induction with | ind a IH
  rcases eq_or_ne a 0 with rfl | ha
  · simp [oAdherence_zero]
  · rw [oAdherence_of_pos _ (pos_iff_ne_zero.mpr ha)]
    refine isSublattice_oAdherence1 ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      let b := max b₁ b₂
      have hb : b < a := max_lt hb₁ hb₂
      have hxb := oAdherence_mono_right (Y : Set L) (le_max_left b₁ b₂) hx₁
      have hyb := oAdherence_mono_right (Y : Set L) (le_max_right b₁ b₂) hy₂
      exact Set.mem_iUnion₂.mpr ⟨b, hb, (IH b hb).1 hxb hyb⟩
    · intro x hx y hy
      obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      let b := max b₁ b₂
      have hb : b < a := max_lt hb₁ hb₂
      have hxb := oAdherence_mono_right (Y : Set L) (le_max_left b₁ b₂) hx₁
      have hyb := oAdherence_mono_right (Y : Set L) (le_max_right b₁ b₂) hy₂
      exact Set.mem_iUnion₂.mpr ⟨b, hb, (IH b hb).2 hxb hyb⟩

/-- For every ordinal `λ`, `uoAdherence Y λ` of a sublattice `Y` in an infinitely distributive
lattice is a sublattice. -/
theorem isSublattice_uoAdherence (Y : Sublattice L) (a : Ordinal.{u}) :
    IsSublattice (uoAdherence (Y : Set L) a) := by
  induction a using WellFoundedLT.induction with | ind a IH
  rcases eq_or_ne a 0 with rfl | ha
  · simp [uoAdherence_zero]
  · rw [uoAdherence_of_pos _ (pos_iff_ne_zero.mpr ha)]
    refine isSublattice_uoAdherence1 ⟨?_, ?_⟩
    · intro x hx y hy
      obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      let b := max b₁ b₂
      have hb : b < a := max_lt hb₁ hb₂
      have hxb := uoAdherence_mono_right (Y : Set L) (le_max_left b₁ b₂) hx₁
      have hyb := uoAdherence_mono_right (Y : Set L) (le_max_right b₁ b₂) hy₂
      exact Set.mem_iUnion₂.mpr ⟨b, hb, (IH b hb).1 hxb hyb⟩
    · intro x hx y hy
      obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      let b := max b₁ b₂
      have hb : b < a := max_lt hb₁ hb₂
      have hxb := uoAdherence_mono_right (Y : Set L) (le_max_left b₁ b₂) hx₁
      have hyb := uoAdherence_mono_right (Y : Set L) (le_max_right b₁ b₂) hy₂
      exact Set.mem_iUnion₂.mpr ⟨b, hb, (IH b hb).2 hxb hyb⟩

private lemma uoAdherence1_subset_oAdherence_succ3_of_sublattice {S : Set L}
    (hS : IsSublattice S) (w : Ordinal.{u}) {Y : Set L}
    (hSY : S ⊆ oAdherence Y w) (hYsub : ∀ μ, IsSublattice (oAdherence Y μ)) :
    uoAdherence1 S ⊆ oAdherence Y (w + 1 + 1 + 1) := by
  let _inst : DistribLattice L := IsInfiniteDistrib.toDistribLattice
  intro x hx
  obtain ⟨Γ, _, _, _, f, hfS, hf⟩ := hx
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  have h1 : ∀ γ' γ'' : Γ, (x ⊓ f γ') ⊔ f γ'' ∈ oAdherence Y (w + 1) := by
    intro γ' γ''
    rw [oAdherence_succ]
    refine mem_oAdherence1_of_net (f := fun γ ↦ clipBotSup (f γ'') (f γ') (f γ))
      (fun γ ↦ hSY (hS.1 (hS.2 (hfS γ) (hfS γ')) (hfS γ''))) ?_
    exact (uoConverges_iff_forall_clipBotSup.mp hf) (f γ'') (f γ')
  have h2 : ∀ γ'' : Γ, x ⊔ f γ'' ∈ oAdherence Y (w + 1 + 1) := by
    intro γ''
    rw [oAdherence_succ]
    refine mem_oAdherence1_of_net (f := fun γ' ↦ clipBotSup (f γ'') x (f γ'))
      (fun γ' ↦ by simpa only [clipBotSup_apply, inf_comm x (f γ')] using h1 γ' γ'') ?_
    have hconv := (uoConverges_iff_forall_clipBotSup.mp hf) (f γ'') x
    simpa only [clipBotSup_apply, inf_idem] using hconv
  rw [oAdherence_succ]
  have hsub2 := hYsub (w + 1 + 1)
  refine mem_oAdherence1_of_net (f := fun γ ↦ clipTopInf x (x ⊔ f γ₀) (f γ)) (fun γ ↦ ?_) ?_
  · rw [clipTopInf_apply, sup_comm (f γ) x]
    exact hsub2.2 (h2 γ) (h2 γ₀)
  · have hconv := (uoConverges_iff_forall_clipTopInf.mp hf) x (x ⊔ f γ₀)
    have hx_eq : clipTopInf x (x ⊔ f γ₀) x = x := by
      simp only [clipTopInf_apply, sup_idem, inf_eq_left.mpr (le_sup_left : x ≤ x ⊔ f γ₀)]
    simpa only [hx_eq] using hconv

/-- For every ordinal `λ`, there exists an ordinal `μ ≥ λ` such that
`Y_λ^O ⊆ Y_λ^{\mathfrak{u}O} ⊆ Y_μ^O` for any sublattice `Y` of an infinitely distributive
lattice `L`. -/
theorem exists_oAdherence_superset_uoAdherence (Y : Sublattice L) (a : Ordinal.{u}) :
    oAdherence (Y : Set L) a ⊆ uoAdherence (Y : Set L) a ∧
      ∃ b ≥ a, uoAdherence (Y : Set L) a ⊆ oAdherence (Y : Set L) b := by
  induction a using WellFoundedLT.induction with | ind a IH
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨by simp [oAdherence_zero, uoAdherence_zero], 0, le_rfl,
      by simp [oAdherence_zero, uoAdherence_zero]⟩
  · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
    have hsub1 : oAdherence (Y : Set L) a ⊆ uoAdherence (Y : Set L) a := by
      rw [oAdherence_of_pos _ ha_pos, uoAdherence_of_pos _ ha_pos]
      refine (oAdherence1_subset_uoAdherence1 _).trans (uoAdherence1_mono ?_)
      exact Set.iUnion₂_mono fun b hb ↦ (IH b hb).1
    choose f hf using fun b : Set.Iio a ↦ (IH b.1 b.2).2
    let w : Ordinal.{u} := ⨆ b : Set.Iio a, f b
    have hw_bdd : BddAbove (Set.range f) := @Ordinal.bddAbove_of_small _ _
    have hle_w : ∀ b : Set.Iio a, f b ≤ w := fun b ↦ le_ciSup hw_bdd b
    have hB_sub : (⋃ b < a, uoAdherence (Y : Set L) b) ⊆ oAdherence (Y : Set L) w := by
      refine Set.iUnion₂_subset fun b hb ↦ ?_
      exact (hf ⟨b, hb⟩).2.trans (oAdherence_mono_right (Y : Set L) (hle_w ⟨b, hb⟩))
    have hS_sub : IsSublattice (⋃ b < a, uoAdherence (Y : Set L) b) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy
        obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
        let b := max b₁ b₂
        have hb : b < a := max_lt hb₁ hb₂
        exact Set.mem_iUnion₂.mpr ⟨b, hb, (isSublattice_uoAdherence Y b).1
          (uoAdherence_mono_right _ (le_max_left _ _) hx₁)
          (uoAdherence_mono_right _ (le_max_right _ _) hy₂)⟩
      · intro x hx y hy
        obtain ⟨b₁, hb₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨b₂, hb₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
        let b := max b₁ b₂
        have hb : b < a := max_lt hb₁ hb₂
        exact Set.mem_iUnion₂.mpr ⟨b, hb, (isSublattice_uoAdherence Y b).2
          (uoAdherence_mono_right _ (le_max_left _ _) hx₁)
          (uoAdherence_mono_right _ (le_max_right _ _) hy₂)⟩
    have ha_le_w3 : a ≤ w + 1 + 1 + 1 := by
      by_contra! hlt
      have h1 : w + 1 + 1 + 1 ≤ f ⟨w + 1 + 1 + 1, hlt⟩ := (hf ⟨w + 1 + 1 + 1, hlt⟩).1
      have h2 : f ⟨w + 1 + 1 + 1, hlt⟩ ≤ w := hle_w ⟨w + 1 + 1 + 1, hlt⟩
      have h3 : w + 1 + 1 + 1 ≤ w := h1.trans h2
      have h4 : w < w + 1 + 1 + 1 :=
        ((_root_.Order.lt_succ w).trans (_root_.Order.lt_succ _)).trans (_root_.Order.lt_succ _)
      exact absurd (h4.trans_le h3) (lt_irrefl w)
    refine ⟨hsub1, w + 1 + 1 + 1, ha_le_w3, ?_⟩
    rw [uoAdherence_of_pos _ ha_pos]
    exact uoAdherence1_subset_oAdherence_succ3_of_sublattice hS_sub w hB_sub
      (isSublattice_oAdherence Y)

/-- In an infinitely distributive lattice, the O-closure and $\mathfrak{u}$O-closure of a
sublattice coincide and form a sublattice. -/
theorem closure_orderTopology_eq_closure_uoTopology_of_sublattice (Y : Sublattice L) :
    @closure L (orderTopology L) (Y : Set L) = @closure L (uoTopology L) (Y : Set L) ∧
      IsSublattice (@closure L (orderTopology L) (Y : Set L)) := by
  let α := oStabilizeOrd (Y : Set L)
  have hstab := oAdherence_oStabilizeOrd_succ (Y : Set L)
  obtain ⟨μ, hμ_le, hμ_sub⟩ := (exists_oAdherence_superset_uoAdherence Y (α + 1)).2
  have hμ_eq : oAdherence (Y : Set L) μ = oAdherence (Y : Set L) α :=
    oAdherence_eq_of_stabilized hstab ((_root_.Order.lt_succ α).le.trans hμ_le)
  have huo_closed : IsUOClosed (oAdherence (Y : Set L) α) := by
    refine isUOClosed_iff_subset.mpr ?_
    have h1 : oAdherence (Y : Set L) α ⊆ uoAdherence (Y : Set L) α :=
      (exists_oAdherence_superset_uoAdherence Y α).1
    calc uoAdherence1 (oAdherence (Y : Set L) α) ⊆ uoAdherence1 (uoAdherence (Y : Set L) α) :=
          uoAdherence1_mono h1
      _ = uoAdherence (Y : Set L) (α + 1) := (uoAdherence_succ _ α).symm
      _ ⊆ oAdherence (Y : Set L) μ := hμ_sub
      _ = oAdherence (Y : Set L) α := hμ_eq
  have hsub_Y : (Y : Set L) ⊆ oAdherence (Y : Set L) α := by
    simpa [oAdherence_zero] using oAdherence_mono_right (Y : Set L) (bot_le : (0 : Ordinal.{u}) ≤ _)
  have hclo_sub : @closure L (uoTopology L) (Y : Set L) ⊆ oAdherence (Y : Set L) α :=
    @closure_minimal L (uoTopology L) (Y : Set L) _ hsub_Y
      (isClosed_uoTopology_iff.mpr huo_closed)
  rw [← closure_orderTopology_eq_oAdherence (Y : Set L)] at hclo_sub
  have heq : @closure L (orderTopology L) (Y : Set L) = @closure L (uoTopology L) (Y : Set L) :=
    Set.Subset.antisymm (closure_orderTopology_subset_closure_uoTopology (Y : Set L)) hclo_sub
  refine ⟨heq, ?_⟩
  rw [closure_orderTopology_eq_oAdherence (Y : Set L)]
  exact isSublattice_oAdherence Y α

/-- A sublattice of an infinitely distributive lattice is O-closed if and only if it is
$\mathfrak{u}$O-closed. -/
theorem isOClosed_iff_isUOClosed_of_sublattice (Y : Sublattice L) :
    IsOClosed (Y : Set L) ↔ IsUOClosed (Y : Set L) := by
  refine ⟨fun hO ↦ ?_, IsUOClosed.isOClosed⟩
  let _ : TopologicalSpace L := orderTopology L
  have hclo_o : @closure L (orderTopology L) (Y : Set L) = (Y : Set L) :=
    IsClosed.closure_eq (isClosed_orderTopology_iff.mpr hO)
  have hclo_eq := (closure_orderTopology_eq_closure_uoTopology_of_sublattice Y).1
  rw [hclo_o] at hclo_eq
  have hclo_closed : @IsClosed L (uoTopology L) (@closure L (uoTopology L) (Y : Set L)) :=
    @isClosed_closure L (uoTopology L) (Y : Set L)
  rw [← hclo_eq] at hclo_closed
  exact isClosed_uoTopology_iff.mp hclo_closed

end SublatticeClosures

/-! ### First Adherence of Down-Sets and Ideals -/

section DownSetsAndIdeals

/-- If `A` is a down-set in a lattice `L`, then every `x ∈ oAdherence1 A` is the supremum of an
increasing net (nonempty directed subset) in `A`. -/
theorem exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet {L : Type u} [Lattice L]
    {A : Set L} (hA : IsLowerSet A) {x : L} (hx : x ∈ oAdherence1 A) :
    ∃ M : Set L, M ⊆ A ∧ M.Nonempty ∧ DirectedOn (· ≤ ·) M ∧ IsLUB M x := by
  obtain ⟨Γ, _, _, _, f, hfA, M, N, hMne, hMdir, hMlub, hNne, _, _, h_ev⟩ := hx
  refine ⟨M, fun m hm ↦ ?_, hMne, hMdir, hMlub⟩
  obtain ⟨n₀, hn₀⟩ := hNne
  obtain ⟨γ₁, hγ₁⟩ := h_ev m hm n₀ hn₀
  exact hA (hγ₁ γ₁ le_rfl).1 (hfA γ₁)

/-- In an infinitely distributive lattice `L`, `oAdherence1 A` is a down-set whenever `A` is a
down-set. -/
theorem isLowerSet_oAdherence1_of_isLowerSet {L : Type u} [Lattice L] [IsInfiniteDistrib L]
    {A : Set L} (hA : IsLowerSet A) : IsLowerSet (oAdherence1 A) := by
  intro x y hyx hx
  obtain ⟨M, hMA, hMne, hMdir, hMlub⟩ :=
    exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet hA hx
  let _ : Nonempty M := hMne.to_subtype
  let _ : IsDirectedOrder M :=
    ⟨fun a b ↦ let ⟨m, hm, ha, hb⟩ := hMdir a.1 a.2 b.1 b.2; ⟨⟨m, hm⟩, ha, hb⟩⟩
  let g : M → L := fun m ↦ m.1 ⊓ y
  have hg_mono : Monotone g := fun _ _ hm ↦ inf_le_inf_right y hm
  have hg_lub : IsLUB (Set.range g) y := by
    have himg : Set.range g = (· ⊓ y) '' M := by
      ext z
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m.1, m.2, hm⟩, fun ⟨m, hm, heq⟩ ↦ ⟨⟨m, hm⟩, heq⟩⟩
    rw [himg]
    have hlub := isLUB_inf_image_right y hMlub
    simpa only [inf_eq_right.mpr hyx] using hlub
  exact mem_oAdherence1_of_net (fun m ↦ hA inf_le_left (hMA m.2))
    (OrderConverges.of_monotone_isLUB hg_mono hg_lub)

/-- If `A` is a lattice ideal (`IsLowerSet A ∧ SupClosed A`) in an infinitely distributive
lattice `L`, then `oAdherence1 A = uoAdherence1 A`, and both are O-closed and
$\mathfrak{u}$O-closed ideals. -/
theorem oAdherence1_eq_uoAdherence1_of_ideal {L : Type u} [Lattice L] [IsInfiniteDistrib L]
    {A : Set L} (hlow : IsLowerSet A) (hsup : SupClosed A) :
    oAdherence1 A = uoAdherence1 A ∧ IsOClosed (oAdherence1 A) ∧ IsUOClosed (oAdherence1 A) ∧
      IsLowerSet (oAdherence1 A) ∧ SupClosed (oAdherence1 A) := by
  have hlow1 : IsLowerSet (oAdherence1 A) := isLowerSet_oAdherence1_of_isLowerSet hlow
  have hsub1 : IsSublattice (oAdherence1 A) :=
    isSublattice_oAdherence1 ⟨hsup, fun a ha b _ ↦ hlow inf_le_left ha⟩
  have hOclosed : IsOClosed (oAdherence1 A) := by
    refine isOClosed_iff_subset.mpr fun x hx ↦ ?_
    obtain ⟨M, hMA1, hMne, hMdir, hMlub⟩ :=
      exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet hlow1 hx
    let B : Set L := {a ∈ A | ∃ m ∈ M, a ≤ m}
    have hBA : B ⊆ A := fun _ h ↦ h.1
    have hBne : B.Nonempty := by
      obtain ⟨m₀, hm₀⟩ := hMne
      obtain ⟨Ma, hMaA, ⟨a₀, ha₀⟩, _, hMalub⟩ :=
        exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet hlow (hMA1 hm₀)
      exact ⟨a₀, hMaA ha₀, m₀, hm₀, hMalub.1 ha₀⟩
    have hBdir : DirectedOn (· ≤ ·) B := by
      rintro a₁ ⟨ha₁, m₁, hm₁, ham₁⟩ a₂ ⟨ha₂, m₂, hm₂, ham₂⟩
      obtain ⟨m₃, hm₃, h₁, h₂⟩ := hMdir m₁ hm₁ m₂ hm₂
      exact ⟨a₁ ⊔ a₂, ⟨hsup ha₁ ha₂, m₃, hm₃, sup_le (ham₁.trans h₁) (ham₂.trans h₂)⟩,
        le_sup_left, le_sup_right⟩
    have hBlub : IsLUB B x := by
      refine ⟨fun a ⟨_, m, hm, ham⟩ ↦ ham.trans (hMlub.1 hm), fun k hk ↦ ?_⟩
      refine hMlub.2 fun m hm ↦ ?_
      obtain ⟨Ma, hMaA, _, _, hMalub⟩ :=
        exists_monotone_isLUB_of_mem_oAdherence1_of_isLowerSet hlow (hMA1 hm)
      exact hMalub.2 fun a ha ↦ hk ⟨hMaA ha, m, hm, hMalub.1 ha⟩
    let _ : Nonempty B := hBne.to_subtype
    let _ : IsDirectedOrder B :=
      ⟨fun a b ↦ let ⟨c, hc, ha, hb⟩ := hBdir a.1 a.2 b.1 b.2; ⟨⟨c, hc⟩, ha, hb⟩⟩
    have hrange_lub : IsLUB (Set.range (fun b : B ↦ (b : L))) x := by
      rw [Subtype.range_coe]
      exact hBlub
    exact mem_oAdherence1_of_net (fun b : B ↦ hBA b.2)
      (OrderConverges.of_monotone_isLUB (x := fun b : B ↦ (b : L)) (fun _ _ h ↦ h) hrange_lub)
  let Y1 : Sublattice L := ⟨oAdherence1 A, hsub1.1, hsub1.2⟩
  have hUOclosed : IsUOClosed (oAdherence1 A) :=
    (isOClosed_iff_isUOClosed_of_sublattice Y1).mp hOclosed
  have heq : oAdherence1 A = uoAdherence1 A := by
    refine Set.Subset.antisymm (oAdherence1_subset_uoAdherence1 A) ?_
    exact (uoAdherence1_mono (subset_oAdherence1 A)).trans hUOclosed.subset
  exact ⟨heq, hOclosed, hUOclosed, hlow1, hsub1.1⟩

/-- Version of `PaperLib.Order.oAdherence1_eq_uoAdherence1_of_ideal` for Mathlib's
`Order.Ideal L`. -/
theorem oAdherence1_eq_uoAdherence1_of_orderIdeal {L : Type u} [Lattice L] [IsInfiniteDistrib L]
    (I : _root_.Order.Ideal L) :
    oAdherence1 (I : Set L) = uoAdherence1 (I : Set L) ∧
      IsOClosed (oAdherence1 (I : Set L)) ∧ IsUOClosed (oAdherence1 (I : Set L)) ∧
      _root_.Order.IsIdeal (oAdherence1 (I : Set L)) := by
  have hsup : SupClosed (I : Set L) := fun _ ha _ hb ↦ I.sup_mem ha hb
  obtain ⟨heq, hO, hUO, hlow, hsup1⟩ := oAdherence1_eq_uoAdherence1_of_ideal I.lower hsup
  have hne : (oAdherence1 (I : Set L)).Nonempty := I.nonempty.mono (subset_oAdherence1 _)
  have hdir : DirectedOn (· ≤ ·) (oAdherence1 (I : Set L)) := fun x hx y hy ↦
    ⟨x ⊔ y, hsup1 hx hy, le_sup_left, le_sup_right⟩
  exact ⟨heq, hO, hUO, ⟨hlow, hne, hdir⟩⟩

end DownSetsAndIdeals

/-! ### Complete Regular Sublattices and Main Theorem under Properties (A) and (B) -/

section RegularSublatticeAdherence

/-- In a complete lattice `C`, a sublattice `Y` is O-closed if and only if it is closed under
nonempty arbitrary suprema and infima in `C`. -/
theorem isOClosed_iff_nonempty_sSup_sInf_mem {C : Type u} [CompleteLattice C] (Y : Sublattice C) :
    IsOClosed (Y : Set C) ↔
      (∀ S : Set C, S.Nonempty → S ⊆ (Y : Set C) → sSup S ∈ (Y : Set C)) ∧
      (∀ S : Set C, S.Nonempty → S ⊆ (Y : Set C) → sInf S ∈ (Y : Set C)) := by
  classical
  constructor
  · intro hO
    have hsup : ∀ S : Set C, S.Nonempty → S ⊆ (Y : Set C) → sSup S ∈ (Y : Set C) := by
      intro S hSne hSY
      let Γ := {B : Finset C // B.Nonempty ∧ (B : Set C) ⊆ S}
      obtain ⟨s₀, hs₀⟩ := hSne
      let _ : Preorder Γ := Preorder.lift (fun B : Γ ↦ B.1)
      let _ : Nonempty Γ := ⟨⟨{s₀}, Finset.singleton_nonempty s₀, by simpa using hs₀⟩⟩
      let _ : IsDirectedOrder Γ :=
        ⟨fun B₁ B₂ ↦ ⟨⟨B₁.1 ∪ B₂.1, B₁.2.1.mono Finset.subset_union_left,
          by simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨B₁.2.2, B₂.2.2⟩⟩,
          Finset.subset_union_left, Finset.subset_union_right⟩⟩
      let x : Γ → C := fun B ↦ B.1.sup' B.2.1 id
      have hx_Y : ∀ B : Γ, x B ∈ (Y : Set C) := fun B ↦ by
        have hmem : ∀ (F : Finset C) (hF : F.Nonempty), (F : Set C) ⊆ (Y : Set C) →
            F.sup' hF id ∈ (Y : Set C) := fun F hF hFY ↦ by
          induction hF using Finset.Nonempty.cons_induction with
          | singleton a =>
            simpa only [Finset.sup'_singleton, id_eq] using hFY (Finset.mem_singleton_self a)
          | cons a s ha hs ih =>
            rw [Finset.sup'_cons hs, id_eq]
            exact Y.sup_mem (hFY (Finset.mem_cons_self a s))
              (ih fun z hz ↦ hFY (Finset.mem_cons_of_mem hz))
        exact hmem B.1 B.2.1 (B.2.2.trans hSY)
      have hx_mono : Monotone x := fun B₁ B₂ hle ↦
        Finset.sup'_le B₁.2.1 id fun b hb ↦ Finset.le_sup' id (hle hb)
      have hx_lub : IsLUB (Set.range x) (sSup S) := by
        refine ⟨?_, fun w hw ↦ sSup_le fun s hs ↦ ?_⟩
        · rintro _ ⟨B, rfl⟩
          exact Finset.sup'_le B.2.1 id fun b hb ↦ le_sSup (B.2.2 hb)
        · have hmem : x ⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩ ≤ w :=
            hw ⟨⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩, rfl⟩
          simpa only [x, Finset.sup'_singleton, id_eq] using hmem
      exact hO.subset
        (mem_oAdherence1_of_net hx_Y (OrderConverges.of_monotone_isLUB hx_mono hx_lub))
    have hinf : ∀ S : Set C, S.Nonempty → S ⊆ (Y : Set C) → sInf S ∈ (Y : Set C) := by
      intro S hSne hSY
      let Γ := {B : Finset C // B.Nonempty ∧ (B : Set C) ⊆ S}
      obtain ⟨s₀, hs₀⟩ := hSne
      let _ : Preorder Γ := Preorder.lift (fun B : Γ ↦ B.1)
      let _ : Nonempty Γ := ⟨⟨{s₀}, Finset.singleton_nonempty s₀, by simpa using hs₀⟩⟩
      let _ : IsDirectedOrder Γ :=
        ⟨fun B₁ B₂ ↦ ⟨⟨B₁.1 ∪ B₂.1, B₁.2.1.mono Finset.subset_union_left,
          by simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨B₁.2.2, B₂.2.2⟩⟩,
          Finset.subset_union_left, Finset.subset_union_right⟩⟩
      let x : Γ → C := fun B ↦ B.1.inf' B.2.1 id
      have hx_Y : ∀ B : Γ, x B ∈ (Y : Set C) := fun B ↦ by
        have hmem : ∀ (F : Finset C) (hF : F.Nonempty), (F : Set C) ⊆ (Y : Set C) →
            F.inf' hF id ∈ (Y : Set C) := fun F hF hFY ↦ by
          induction hF using Finset.Nonempty.cons_induction with
          | singleton a =>
            simpa only [Finset.inf'_singleton, id_eq] using hFY (Finset.mem_singleton_self a)
          | cons a s ha hs ih =>
            rw [Finset.inf'_cons hs, id_eq]
            exact Y.inf_mem (hFY (Finset.mem_cons_self a s))
              (ih fun z hz ↦ hFY (Finset.mem_cons_of_mem hz))
        exact hmem B.1 B.2.1 (B.2.2.trans hSY)
      have hx_anti : Antitone x := fun B₁ B₂ hle ↦
        Finset.le_inf' B₁.2.1 id fun b hb ↦ Finset.inf'_le id (hle hb)
      have hx_glb : IsGLB (Set.range x) (sInf S) := by
        refine ⟨?_, fun w hw ↦ le_sInf fun s hs ↦ ?_⟩
        · rintro _ ⟨B, rfl⟩
          exact Finset.le_inf' B.2.1 id fun b hb ↦ sInf_le (B.2.2 hb)
        · have hmem : w ≤ x ⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩ :=
            hw ⟨⟨{s}, Finset.singleton_nonempty s, by simpa using hs⟩, rfl⟩
          simpa only [x, Finset.inf'_singleton, id_eq] using hmem
      exact hO.subset
        (mem_oAdherence1_of_net hx_Y (OrderConverges.of_antitone_isGLB hx_anti hx_glb))
    exact ⟨hsup, hinf⟩
  · rintro ⟨hsup, hinf⟩
    refine isOClosed_iff_subset.mpr fun x hx ↦ ?_
    obtain ⟨Γ, _, _, _, f, hfY, hf⟩ := hx
    obtain ⟨γ₀⟩ := ‹Nonempty Γ›
    rw [orderConverges_iff_iSup_iInf] at hf
    rw [← hf.1]
    have hinf_mem : ∀ γ' : Γ, (⨅ (γ : Γ) (_ : γ' ≤ γ), f γ) ∈ (Y : Set C) := fun γ' ↦ by
      let S : Set C := {z : C | ∃ γ : Γ, γ' ≤ γ ∧ f γ = z}
      have hSne : S.Nonempty := ⟨f γ', γ', le_rfl, rfl⟩
      have hSY : S ⊆ (Y : Set C) := by rintro _ ⟨γ, _, rfl⟩; exact hfY γ
      have hsInf : (⨅ (γ : Γ) (_ : γ' ≤ γ), f γ) = sInf S := by
        refine le_antisymm ?_ ?_
        · exact le_sInf fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ iInf₂_le γ hγ
        · exact le_iInf₂ fun γ hγ ↦ sInf_le ⟨γ, hγ, rfl⟩
      rw [hsInf]
      exact hinf S hSne hSY
    let T : Set C := Set.range (fun γ' : Γ ↦ ⨅ (γ : Γ) (_ : γ' ≤ γ), f γ)
    have hTne : T.Nonempty := ⟨_, γ₀, rfl⟩
    have hTY : T ⊆ (Y : Set C) := by rintro _ ⟨γ', rfl⟩; exact hinf_mem γ'
    rw [← sSup_range]
    exact hsup T hTne hTY

/-- Every `CompleteSublattice C` is O-closed in a complete lattice `C`. -/
theorem isOClosed_of_completeSublattice {C : Type u} [CompleteLattice C]
    (Y : CompleteSublattice C) : IsOClosed (Y : Set C) :=
  (isOClosed_iff_nonempty_sSup_sInf_mem Y.toSublattice).mpr
    ⟨fun _ _ h ↦ Y.sSupClosed h, fun _ _ h ↦ Y.sInfClosed h⟩

/-- Any subset `Y ⊆ C` closed under nonempty suprema and infima is O-closed in `C`. -/
theorem isOClosed_of_nonempty_sSup_sInf_mem {C : Type u} [CompleteLattice C]
    {Y : Set C}
    (hsup : ∀ S : Set C, S.Nonempty → S ⊆ Y → sSup S ∈ Y)
    (hinf : ∀ S : Set C, S.Nonempty → S ⊆ Y → sInf S ∈ Y) : IsOClosed Y := by
  let Ysub : Sublattice C :=
    { carrier := Y
      supClosed' := fun a ha b hb ↦ by
        have h : a ⊔ b = sSup {a, b} := by simp
        rw [h]
        exact hsup {a, b} ⟨a, Set.mem_insert a _⟩
          (Set.insert_subset_iff.mpr ⟨ha, by simpa using hb⟩)
      infClosed' := fun a ha b hb ↦ by
        have h : a ⊓ b = sInf {a, b} := by simp
        rw [h]
        exact hinf {a, b} ⟨a, Set.mem_insert a _⟩
          (Set.insert_subset_iff.mpr ⟨ha, by simpa using hb⟩) }
  exact (isOClosed_iff_nonempty_sSup_sInf_mem Ysub).mpr ⟨hsup, hinf⟩

private lemma embedSubset_principal {P : Type u} [PartialOrder P] {Y : Set P} (y : Y) :
    PaperLib.DedekindCut.embedSubset Y (_root_.DedekindCut.principal y) =
      _root_.DedekindCut.principal (y : P) := by
  apply _root_.DedekindCut.ext
  rw [PaperLib.DedekindCut.left_embedSubset, _root_.DedekindCut.left_principal,
    _root_.DedekindCut.left_principal]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact (_root_.Order.mem_dmClosure_iff.mp hx) (y : P)
      (by rintro _ ⟨a, ha, rfl⟩; exact ha)
  · intro x hx b hb
    exact hx.trans (hb ⟨y, le_rfl, rfl⟩)

private theorem regular_sublattice_adherence_core {L : Type u} [Lattice L] [IsInfiniteDistrib L]
    (Y : Sublattice L)
    (hClosed : IsOClosed (Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))))
    (hNonemptyCut : ∀ x : L,
      _root_.DedekindCut.principal x ∈
        Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L)) →
      ∃ y ∈ (Y : Set L), y ≤ x) :
    uoAdherence1 (Y : Set L) = oAdherence1 (Y : Set L) ∧
      IsOClosed (oAdherence1 (Y : Set L)) ∧
      IsUOClosed (oAdherence1 (Y : Set L)) ∧
      oAdherence1 (Y : Set L) =
        {x : L | _root_.DedekindCut.principal x ∈
          Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))} := by
  have hchar : oAdherence1 (Y : Set L) =
      {x : L | _root_.DedekindCut.principal x ∈
        Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨Γ, _, _, _, f, hfY, hf⟩
      have hprin : OrderConverges (fun γ ↦ _root_.DedekindCut.principal (f γ))
          (_root_.DedekindCut.principal x) := hf.principal_dedekindCut
      have hmem_range : ∀ γ : Γ,
          _root_.DedekindCut.principal (f γ) ∈
            Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L)) :=
        fun γ ↦ ⟨_root_.DedekindCut.principal ⟨f γ, hfY γ⟩,
          embedSubset_principal ⟨f γ, hfY γ⟩⟩
      exact hClosed.subset (mem_oAdherence1_of_net hmem_range hprin)
    · intro x hx
      obtain ⟨B, hBx⟩ := hx
      let A : Set L := {y : L | y ∈ (Y : Set L) ∧ y ≤ x}
      obtain ⟨y₀, hy₀Y, hy₀x⟩ := hNonemptyCut x ⟨B, hBx⟩
      have hAne : A.Nonempty := ⟨y₀, hy₀Y, hy₀x⟩
      have hAdir : DirectedOn (· ≤ ·) A := fun a ha b hb ↦
        ⟨a ⊔ b, ⟨Y.sup_mem ha.1 hb.1, sup_le ha.2 hb.2⟩, le_sup_left, le_sup_right⟩
      have hAlub : IsLUB A x := by
        refine ⟨fun a ha ↦ ha.2, fun z hz ↦ ?_⟩
        have hleft : Set.Iic x = _root_.Order.dmClosure L ((↑) '' B.left) := by
          rw [← _root_.DedekindCut.left_principal x, ← hBx,
            PaperLib.DedekindCut.left_embedSubset]
        have hx_dm : x ∈ _root_.Order.dmClosure L ((↑) '' B.left) := by
          rw [← hleft]
          exact le_rfl
        refine (_root_.Order.mem_dmClosure_iff.mp hx_dm) z ?_
        rintro _ ⟨b, hbB, rfl⟩
        have hb_dm : (b : L) ∈ _root_.Order.dmClosure L ((↑) '' B.left) :=
          _root_.Order.subset_dmClosure _ ⟨b, hbB, rfl⟩
        rw [← hleft] at hb_dm
        exact hz ⟨b.2, hb_dm⟩
      let _ : Nonempty A := hAne.to_subtype
      let _ : IsDirectedOrder A :=
        ⟨fun a b ↦ let ⟨c, hc, ha, hb⟩ := hAdir a.1 a.2 b.1 b.2; ⟨⟨c, hc⟩, ha, hb⟩⟩
      have hrange_lub : IsLUB (Set.range (fun a : A ↦ (a : L))) x := by
        rw [Subtype.range_coe]
        exact hAlub
      exact mem_oAdherence1_of_net (fun a : A ↦ a.2.1)
        (OrderConverges.of_monotone_isLUB (x := fun a : A ↦ (a : L)) (fun _ _ h ↦ h) hrange_lub)
  have hOclosed : IsOClosed (oAdherence1 (Y : Set L)) := by
    refine isOClosed_iff_subset.mpr fun x hx ↦ ?_
    obtain ⟨Γ, _, _, _, f, hfY1, hf⟩ := hx
    rw [hchar] at hfY1 ⊢
    exact hClosed.subset (mem_oAdherence1_of_net hfY1 hf.principal_dedekindCut)
  have hsub1 : IsSublattice (oAdherence1 (Y : Set L)) :=
    isSublattice_oAdherence1 Y.isSublattice
  let Y1 : Sublattice L := ⟨oAdherence1 (Y : Set L), hsub1.1, hsub1.2⟩
  have hUOclosed : IsUOClosed (oAdherence1 (Y : Set L)) :=
    (isOClosed_iff_isUOClosed_of_sublattice Y1).mp hOclosed
  have heq : uoAdherence1 (Y : Set L) = oAdherence1 (Y : Set L) := by
    refine Set.Subset.antisymm ?_ (oAdherence1_subset_uoAdherence1 _)
    exact (uoAdherence1_mono (subset_oAdherence1 _)).trans hUOclosed.subset
  exact ⟨heq, hOclosed, hUOclosed, hchar⟩

/-- **Main Theorem (unrestricted Properties (A) and (B))**: if `Y` is a sublattice of an
infinitely distributive lattice `L` satisfying Properties (A) and (B), then
`Y₁^{\mathfrak{u}O} = Y₁^O`, both are O-closed and $\mathfrak{u}$O-closed, and they equal
the intersection of `PaperLib.DedekindCut.embedSubset Y` with `L`. -/
theorem uoAdherence1_eq_oAdherence1_of_hasPropertyAB {L : Type u} [Lattice L]
    [IsInfiniteDistrib L] (Y : Sublattice L)
    (hA : HasPropertyA (Y : Set L)) (hB : HasPropertyB (Y : Set L)) :
    uoAdherence1 (Y : Set L) = oAdherence1 (Y : Set L) ∧
      IsOClosed (oAdherence1 (Y : Set L)) ∧
      IsUOClosed (oAdherence1 (Y : Set L)) ∧
      oAdherence1 (Y : Set L) =
        {x : L | _root_.DedekindCut.principal x ∈
          Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))} := by
  have hClosed : IsOClosed (Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))) :=
    isOClosed_of_completeSublattice
      (PaperLib.DedekindCut.embedSubsetRangeCompleteSublattice hA hB)
  have hNonemptyCut : ∀ x : L,
      _root_.DedekindCut.principal x ∈
        Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L)) →
      ∃ y ∈ (Y : Set L), y ≤ x := by
    intro x _
    obtain ⟨y, hyY, hyx⟩ := hB ∅ (Set.empty_subset _) x (fun _ hmem ↦ False.elim hmem)
    exact ⟨y, hyY.2, hyx⟩
  exact regular_sublattice_adherence_core Y hClosed hNonemptyCut

/-- **Main Theorem (nonempty-subset Properties (A) and (B))**: if `Y` is a nonempty sublattice
of an infinitely distributive lattice `L` satisfying `HasNonemptyPropertyA` and
`HasNonemptyPropertyB`, then `Y₁^{\mathfrak{u}O} = Y₁^O`, both are O-closed and
$\mathfrak{u}$O-closed, and they equal the intersection of `PaperLib.DedekindCut.embedSubset Y`
with `L`. -/
theorem uoAdherence1_eq_oAdherence1_of_hasNonemptyPropertyAB {L : Type u} [Lattice L]
    [IsInfiniteDistrib L] (Y : Sublattice L) (hYne : (Y : Set L).Nonempty)
    (hA : HasNonemptyPropertyA (Y : Set L)) (hB : HasNonemptyPropertyB (Y : Set L)) :
    uoAdherence1 (Y : Set L) = oAdherence1 (Y : Set L) ∧
      IsOClosed (oAdherence1 (Y : Set L)) ∧
      IsUOClosed (oAdherence1 (Y : Set L)) ∧
      oAdherence1 (Y : Set L) =
        {x : L | _root_.DedekindCut.principal x ∈
          Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))} := by
  have hMem := PaperLib.DedekindCut.range_embedSubset_sSup_sInf_mem_of_nonempty hA hB
  have hClosed : IsOClosed (Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L))) :=
    isOClosed_of_nonempty_sSup_sInf_mem hMem.1 hMem.2
  have hNonemptyCut : ∀ x : L,
      _root_.DedekindCut.principal x ∈
        Set.range (PaperLib.DedekindCut.embedSubset (Y : Set L)) →
      ∃ y ∈ (Y : Set L), y ≤ x := by
    intro x ⟨B, hBx⟩
    by_cases hBne : B.left.Nonempty
    · obtain ⟨y, hyB⟩ := hBne
      have hy_mem : (y : L) ∈ Set.Iic x := by
        rw [← _root_.DedekindCut.left_principal x, ← hBx,
          PaperLib.DedekindCut.left_embedSubset]
        exact _root_.Order.subset_dmClosure _ ⟨y, hyB, rfl⟩
      exact ⟨y.1, y.2, hy_mem⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      have hleft : Set.Iic x = _root_.Order.dmClosure L (∅ : Set L) := by
        rw [← _root_.DedekindCut.left_principal x, ← hBx,
          PaperLib.DedekindCut.left_embedSubset, hBne, Set.image_empty]
      have hx_low : x ∈ lowerBounds (Y : Set L) := by
        have hx_all : x ∈ lowerBounds Set.univ := by
          have hmem : x ∈ Set.Iic x := le_rfl
          rw [hleft, _root_.Order.dmClosure_empty] at hmem
          exact hmem
        exact fun y _ ↦ hx_all (Set.mem_univ y)
      obtain ⟨y, hyY, _hxy⟩ := hA (Y : Set L) Set.Subset.rfl hYne x hx_low
      have hB_emp : B.left = ∅ := hBne
      have hy_mem : (⟨y, hyY.2⟩ : (Y : Set L)) ∈ B.left := by
        have hnorm :=
          _root_.Order.isNormalCut_iff_dmClosure_eq.mp (_root_.DedekindCut.isNormalCut_left B)
        rw [← hnorm, hB_emp, _root_.Order.dmClosure_empty]
        intro z _
        exact hyY.1 z.2
      rw [hB_emp] at hy_mem
      exact absurd hy_mem (Set.notMem_empty _)
  exact regular_sublattice_adherence_core Y hClosed hNonemptyCut

end RegularSublatticeAdherence

/-! ### Non-Vacuity and Separating Witnesses -/

section AdherenceWitnesses

example : IsOClosed (Set.Iic (0 : ℝ)) ∧ IsUOClosed (Set.Iic (0 : ℝ)) :=
  ⟨isOClosed_Iic 0, isUOClosed_Iic 0⟩

example :
    uoAdherence1 (iccZeroTwoIntSublattice : Set ℤ) =
      oAdherence1 (iccZeroTwoIntSublattice : Set ℤ) ∧
    IsOClosed (oAdherence1 (iccZeroTwoIntSublattice : Set ℤ)) ∧
    IsUOClosed (oAdherence1 (iccZeroTwoIntSublattice : Set ℤ)) := by
  let _inst : IsInfiniteDistrib ℤ := IsInfiniteDistrib.of_linearOrder
  have hne : (iccZeroTwoIntSublattice : Set ℤ).Nonempty :=
    ⟨0, by simp [mem_iccZeroTwoIntSublattice]⟩
  have hres := uoAdherence1_eq_oAdherence1_of_hasNonemptyPropertyAB iccZeroTwoIntSublattice hne
    iccZeroTwoInt_hasNonemptyProperties.1 iccZeroTwoInt_hasNonemptyProperties.2
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

example :
    uoAdherence1 (evenIntSublattice : Set ℤ) = oAdherence1 (evenIntSublattice : Set ℤ) ∧
    IsOClosed (oAdherence1 (evenIntSublattice : Set ℤ)) ∧
    IsUOClosed (oAdherence1 (evenIntSublattice : Set ℤ)) := by
  let _inst : IsInfiniteDistrib ℤ := IsInfiniteDistrib.of_linearOrder
  have hres := uoAdherence1_eq_oAdherence1_of_hasPropertyAB evenIntSublattice
    evenInt_hasProperties.1 evenInt_hasProperties.2
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

example : ¬ IsOClosed (Set.Ioo (0 : ℝ) 1) := by
  intro hclosed
  have hinv : OrderConverges (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 := by
    have hanti : Antitone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := fun m n hmn ↦ by
      have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hmn
      exact (inv_le_inv₀ (by positivity) hm).mpr hcast
    refine OrderConverges.of_antitone_isGLB hanti ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      positivity
    · intro w hw
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
      have hmem := hw ⟨n, rfl⟩
      have heq : 1 / ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        rw [one_div]
      linarith
  have hmem : (0 : ℝ) ∈ oAdherence1 (Set.Ioo (0 : ℝ) 1) := by
    let f : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
    have hf_mem : ∀ n : ℕ, f n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
      have hpos : (0 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast Nat.succ_pos (n + 1)
      have hgt1 : (1 : ℝ) < (n + 2 : ℕ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)
      exact ⟨inv_pos.mpr hpos, (inv_lt_one_iff₀).mpr (Or.inr hgt1)⟩
    have hconv : OrderConverges f 0 := by
      have hle : ∀ n : ℕ, (0 : ℝ) ≤ f n ∧ f n ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
        have hpos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_succ (n + 1)
        exact ⟨inv_nonneg.mpr (by exact_mod_cast Nat.zero_le (n + 2)),
          (inv_le_inv₀ (by exact_mod_cast Nat.succ_pos (n + 1)) hpos).mpr hcast⟩
      exact (orderConverges_const (0 : ℝ)).squeeze hinv hle
    exact mem_oAdherence1_of_net hf_mem hconv
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hclosed.subset hmem
  exact lt_irrefl (0 : ℝ) h0.1

end AdherenceWitnesses

end PaperLib.Order
