module

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Domain.ChainContinuous
public import PaperLib.Topology.Order.ScottLawson
import PaperLib.Order.Domain.Basis

/-!
# Continuous and Algebraic Dcpos, Domain Bases, and Rounded Ideal Completions

This module develops foundational domain theory for continuous and algebraic directed-complete
posets (dcpos), domain-theoretic bases, the Scott topology on posets and dcpos, Kuratowski
finiteness in powerset and Sierpiński domains, and rounded ideal completions of abstract bases.

## Main definitions

- `PaperLib.Order.IsSemidirected`, `PaperLib.Order.semidirectedSup`: semidirected subsets and
  their directed suprema in pointed dcpos.
- `PaperLib.Order.IsKuratowskiFinite`, `PaperLib.Order.Sierpinski`: Kuratowski finiteness for
  subsets and the Sierpiński domain `Set Unit`.
- `PaperLib.Order.IsAbstractBasis`, `PaperLib.Order.RoundedIdeal`,
  `PaperLib.Order.RoundedIdeal.dirSup`, `PaperLib.Order.RoundedIdeal.principal`: abstract bases
  and their rounded ideal completions.

## Main results

- **Semidirected subsets and pointed dcpos**: `PaperLib.Order.directedOn_insert_bot`,
  `PaperLib.Order.isLUB_semidirectedSup`, and
  `PaperLib.Order.isDirectedComplete_and_orderBot_iff_semidirected`, characterizing pointed dcpos
  as posets in which every semidirected subset admits a least upper bound.
- **Way-below characterizations and monotonicity**: `PaperLib.Order.wayBelow_iff_directedSup`,
  `PaperLib.Order.le_wayBelow_trans`, and `PaperLib.Order.wayBelow_le_trans`.
- **Scott topology on preorders and dcpos**: `PaperLib.Topology.isClosed_scott_iff`,
  `PaperLib.Topology.isOpen_scott_iff`, `PaperLib.Topology.isClosed_Iic_scott`,
  `PaperLib.Topology.isOpen_wayBelowIoi_scott`,
  `PaperLib.Topology.isTopologicalBasis_wayBelowIoi_scott`, and
  `PaperLib.Topology.isClosed_compl_of_isOpen_scott`.
- **Domain bases of continuous and algebraic posets**:
  `PaperLib.Order.isContinuousPreorder_iff_exists_isDomainBasis`,
  `PaperLib.Order.isAlgebraicPreorder_iff_exists_compact_basis`,
  `PaperLib.Topology.isTopologicalBasis_wayBelowIoi_of_isDomainBasis`,
  `PaperLib.Topology.exists_isTopologicalBasis_scott_not_isDomainBasis` (showing that a
  Scott-topological basis of way-below upper cones need not arise from a domain basis when a
  compact element is omitted), `PaperLib.Order.isDomainBasis_inter_nonempty_of_isOpen`,
  `PaperLib.Order.isDomainBasis_scott_closure_eq_univ`,
  `PaperLib.Order.IsDomainBasis.exists_between`, `PaperLib.Order.le_iff_forall_wayBelow`, and
  `PaperLib.Order.le_iff_forall_wayBelow_basis`.
- **Kuratowski finiteness, powerset domain, and Sierpiński domain**:
  `PaperLib.Order.isCompactElement_set_iff_isKuratowskiFinite`,
  `PaperLib.Order.set_isAlgebraicPreorder`, and `PaperLib.Order.sierpinski_isCompactElement_iff`.
- **Abstract bases and rounded ideal completions**:
  `PaperLib.Order.RoundedIdeal.instIsDirectedComplete`,
  `PaperLib.Order.RoundedIdeal.isDomainBasis_range_principal`,
  `PaperLib.Order.RoundedIdeal.isContinuousPreorder`,
  `PaperLib.Order.RoundedIdeal.isAlgebraicPreorder_of_reflexive`,
  `PaperLib.Order.RoundedIdeal.isCompactElement_iff_of_reflexive`,
  `PaperLib.Order.isAbstractBasis_wayBelow`, and
  `PaperLib.Order.RoundedIdeal.isScottRetract_wayBelow`.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, D. S. Scott,
  *Continuous Lattices and Domains*, Cambridge University Press, 2003, ISBN 0-521-80338-1.
- S. Abramsky, D. M. Gabbay, T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science,
  Vol. 3: Semantic Structures*, Clarendon Press, 1994, ISBN 0-19-853762-X.
- D. S. Scott, *Continuous lattices*, in: Toposes, Algebraic Geometry and Logic, Lecture Notes
  in Mathematics 274, Springer, 1972, pp. 97–136, DOI 10.1007/BFb0073967.
-/

public section

open Set TopologicalSpace
open scoped Topology

namespace PaperLib.Order

open _root_.Order _root_.Topology

/-! ### Semidirected Subsets and Pointed Dcpos -/

section Semidirected

/-- A subset `S` of a preordered or ordered type `P` is *semidirected* if any two elements of `S`
admit a common upper bound in `S` (without requiring `S` to be inhabited). -/
abbrev IsSemidirected {P : Type*} [LE P] (S : Set P) : Prop :=
  DirectedOn (· ≤ ·) S

/-- Definitional unfolding of `PaperLib.Order.IsSemidirected`. -/
theorem isSemidirected_def {P : Type*} [LE P] (S : Set P) :
    IsSemidirected S = DirectedOn (· ≤ ·) S :=
  rfl

/-- Characterization of `PaperLib.Order.IsSemidirected`. -/
@[grind =]
theorem isSemidirected_iff {P : Type*} [LE P] {S : Set P} :
    IsSemidirected S ↔ DirectedOn (· ≤ ·) S :=
  Iff.rfl

/-- In a preorder with bottom `⊥`, adjoining `⊥` to any semidirected subset yields a nonempty
upward-directed subset. -/
theorem directedOn_insert_bot {P : Type*} [Preorder P] [OrderBot P] {S : Set P}
    (hS : IsSemidirected S) :
    DirectedOn (· ≤ ·) (insert (⊥ : P) S) := by
  rintro x (rfl | hx) y (rfl | hy)
  · exact ⟨⊥, mem_insert ⊥ S, le_rfl, le_rfl⟩
  · exact ⟨y, mem_insert_of_mem ⊥ hy, bot_le, le_rfl⟩
  · exact ⟨x, mem_insert_of_mem ⊥ hx, le_rfl, bot_le⟩
  · obtain ⟨z, hz, hxz, hyz⟩ := hS x hx y hy
    exact ⟨z, mem_insert_of_mem ⊥ hz, hxz, hyz⟩

/-- Supremum of a semidirected subset `S` in a pointed directed-complete preorder, defined as
`Order.directedSup (insert ⊥ S)`. -/
@[expose]
noncomputable def semidirectedSup {P : Type*} [Preorder P] [OrderBot P] [IsDirectedComplete P]
    (S : Set P) (hS : IsSemidirected S) : P :=
  directedSup (insert (⊥ : P) S) (insert_nonempty ⊥ S) (directedOn_insert_bot hS)

/-- Definitional formula for `PaperLib.Order.semidirectedSup`. -/
theorem semidirectedSup_def {P : Type*} [Preorder P] [OrderBot P] [IsDirectedComplete P]
    (S : Set P) (hS : IsSemidirected S) :
    semidirectedSup S hS =
      directedSup (insert (⊥ : P) S) (insert_nonempty ⊥ S) (directedOn_insert_bot hS) :=
  rfl

/-- `PaperLib.Order.semidirectedSup S hS` is a least upper bound of `S`. -/
theorem isLUB_semidirectedSup {P : Type*} [Preorder P] [OrderBot P] [IsDirectedComplete P]
    {S : Set P} (hS : IsSemidirected S) :
    IsLUB S (semidirectedSup S hS) := by
  have hL := isLUB_directedSup (insert_nonempty (⊥ : P) S) (directedOn_insert_bot hS)
  refine ⟨fun x hx ↦ hL.1 (mem_insert_of_mem ⊥ hx), fun b hb ↦ hL.2 ?_⟩
  rintro x (rfl | hx)
  · exact bot_le
  · exact hb hx

/-- A preorder `D` is directed-complete and admits a least element if and only if every semidirected
subset of `D` admits a least upper bound. -/
theorem isDirectedComplete_and_orderBot_iff_semidirected {D : Type*} [Preorder D] :
    (IsDirectedComplete D ∧ Nonempty (OrderBot D)) ↔
      ∀ ⦃S : Set D⦄, IsSemidirected S → ∃ u : D, IsLUB S u := by
  constructor
  · rintro ⟨_, ⟨hbot⟩⟩ S hS
    exact ⟨@semidirectedSup D _ hbot _ S hS, @isLUB_semidirectedSup D _ hbot _ S hS⟩
  · intro h
    obtain ⟨b, hb⟩ := h (S := ∅) (fun _ hx ↦ False.elim hx)
    let _ : Bot D := ⟨b⟩
    have hbot : OrderBot D := ⟨fun x ↦ hb.2 (fun _ hy ↦ False.elim hy)⟩
    have hdcpo : IsDirectedComplete D := ⟨fun _ _ hdir ↦ h hdir⟩
    exact ⟨hdcpo, ⟨hbot⟩⟩

end Semidirected

/-! ### Way-Below Characterizations and Monotonicity Helpers -/

section WayBelowHelpers

variable {D : Type*}

/-- In a directed-complete preorder `D`, `Order.WayBelow x y` holds if and only if for every
nonempty upward-directed subset `S` with `y ≤ Order.directedSup S hne hdir`, there exists `s ∈ S`
with `x ≤ s`. -/
theorem wayBelow_iff_directedSup [Preorder D] [IsDirectedComplete D] {x y : D} :
    WayBelow x y ↔
      ∀ ⦃S : Set D⦄ (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S),
        y ≤ directedSup S hne hdir → ∃ s ∈ S, x ≤ s := by
  constructor
  · intro hxy S hne hdir hy
    exact (wayBelow_iff.mp hxy) (directedSup S hne hdir) hne hdir
      (isLUB_directedSup hne hdir) hy
  · intro h
    rw [wayBelow_iff]
    intro S u hne hdir hlub hyu
    exact h hne hdir (hyu.trans (hlub.2 (isLUB_directedSup hne hdir).1))

/-- Left order compatibility `x ≤ y → WayBelow y z → WayBelow x z`. -/
theorem le_wayBelow_trans [Preorder D] {x y z : D} (hxy : x ≤ y) (hyz : WayBelow y z) :
    WayBelow x z :=
  WayBelow.mono hxy hyz le_rfl

/-- Right order compatibility `WayBelow x y → y ≤ z → WayBelow x z`. -/
theorem wayBelow_le_trans [Preorder D] {x y z : D} (hxy : WayBelow x y) (hyz : y ≤ z) :
    WayBelow x z :=
  WayBelow.mono le_rfl hxy hyz

end WayBelowHelpers

end PaperLib.Order

/-! ### Scott Topology on Preorders and Dcpos -/

namespace PaperLib.Topology

open _root_.Order _root_.Topology

section ScottOnPreorders

variable {D : Type*}

/-- A subset `C` of a preorder `D` is closed in `Topology.scott D Set.univ` if and only if it is
a lower set closed under directed suprema. -/
theorem isClosed_scott_iff [Preorder D] {C : Set D} :
    IsClosed[scott D Set.univ] C ↔ IsLowerSet C ∧ DirSupClosed C := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  exact IsScott.isClosed_iff_isLowerSet_and_dirSupClosed

/-- A subset `U` of a directed-complete preorder `D` is open in `Topology.scott D Set.univ` if
and only if it is an upper set such that whenever `Order.directedSup S hne hdir ∈ U`, some element
of `S` belongs to `U`. -/
theorem isOpen_scott_iff [Preorder D] [IsDirectedComplete D] {U : Set D} :
    IsOpen[scott D Set.univ] U ↔
      IsUpperSet U ∧
        ∀ ⦃S : Set D⦄ (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S),
          directedSup S hne hdir ∈ U → ∃ s ∈ S, s ∈ U := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine and_congr_right fun hU ↦ ⟨fun h S hne hdir hsup ↦ ?_, fun h S hne hdir u hlub hu ↦ ?_⟩
  · exact h hne hdir (isLUB_directedSup hne hdir) hsup
  · exact h hne hdir (hU (hlub.2 (isLUB_directedSup hne hdir).1) hu)

/-- For any element `x` of a preorder `D`, the principal lower set `Set.Iic x` is closed in
`Topology.scott D Set.univ`. -/
theorem isClosed_Iic_scott [Preorder D] (x : D) : IsClosed[scott D Set.univ] (Set.Iic x) := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  exact isClosed_Iic

/-- In a continuous preorder `D`, every way-below cone `Order.wayBelowIoi x` is open in
`Topology.scott D Set.univ`. -/
theorem isOpen_wayBelowIoi_scott [Preorder D] [IsContinuousPreorder D] (x : D) :
    IsOpen[scott D Set.univ] (wayBelowIoi x) := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  exact IsScott.isOpen_wayBelowIoi x

/-- In a continuous preorder `D`, `{Order.wayBelowIoi x | x : D}` forms a topological basis for
`Topology.scott D Set.univ`. -/
theorem isTopologicalBasis_wayBelowIoi_scott [Preorder D] [IsContinuousPreorder D] :
    @IsTopologicalBasis D (scott D Set.univ) (Set.range (wayBelowIoi : D → Set D)) := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  exact IsScott.isTopologicalBasis_wayBelowIoi

/-- The complement of a Scott-open subset is Scott-closed. -/
theorem isClosed_compl_of_isOpen_scott [Preorder D] {U : Set D}
    (hU : IsOpen[scott D Set.univ] U) :
    IsClosed[scott D Set.univ] Uᶜ := by
  let _ : TopologicalSpace D := scott D Set.univ
  exact hU.isClosed_compl

end ScottOnPreorders

end PaperLib.Topology

/-! ### Domain Bases of Continuous and Algebraic Posets -/

namespace PaperLib.Order

open _root_.Order _root_.Topology

section DomainBases

/-- A preorder `D` is continuous (`Order.IsContinuousPreorder`) if and only if it admits a domain
basis (`Order.IsDomainBasis`). -/
theorem isContinuousPreorder_iff_exists_isDomainBasis {D : Type*} [Preorder D] :
    IsContinuousPreorder D ↔ ∃ B : Set D, IsDomainBasis B :=
  ⟨fun _ ↦ ⟨Set.univ, IsContinuousPreorder.isDomainBasis_univ⟩,
    fun ⟨_, hB⟩ ↦ hB.isContinuousPreorder⟩

/-- A poset `D` is algebraic (`Order.IsAlgebraicPreorder`) if and only if it admits a domain basis
consisting of compact elements. -/
theorem isAlgebraicPreorder_iff_exists_compact_basis {D : Type*} [PartialOrder D] :
    IsAlgebraicPreorder D ↔
      ∃ B : Set D, IsDomainBasis B ∧ ∀ b ∈ B, IsCompactElement b := by
  constructor
  · intro _
    exact ⟨{c : D | IsCompactElement c}, IsAlgebraicPreorder.isDomainBasis_compact, fun _ hc ↦ hc⟩
  · rintro ⟨B, hB, hcomp⟩
    rw [isAlgebraicPreorder_iff]
    refine ⟨fun y ↦ ?_, fun y c₁ hc₁ c₂ hc₂ ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b, hbB, hby⟩ := (hB y).1
      exact ⟨b, ⟨hcomp b hbB, hby⟩⟩
    · obtain ⟨b, ⟨hbB, hby⟩, hc₁b, hc₂b⟩ := (hB y).2.1
        c₁ ⟨hB.subset_compact hc₁.1, hc₁.2⟩
        c₂ ⟨hB.subset_compact hc₂.1, hc₂.2⟩
      exact ⟨b, ⟨hcomp b hbB, hby⟩, hc₁b, hc₂b⟩
    · refine ⟨fun _ hc ↦ hc.2.le_of_preorder, fun u hu ↦ ?_⟩
      exact (hB y).2.2.2 fun b ⟨hbB, hby⟩ ↦ hu ⟨hcomp b hbB, hby⟩

/-- Every inhabited Scott-open subset of a preorder `D` with domain basis `B` meets `B`. -/
theorem isDomainBasis_inter_nonempty_of_isOpen {D : Type*} [Preorder D] {B : Set D}
    (hB : IsDomainBasis B) {U : Set D} (hU : IsOpen[scott D Set.univ] U)
    (hUne : U.Nonempty) :
    (U ∩ B).Nonempty := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  obtain ⟨y, hyU⟩ := hUne
  have hUboth :=
    (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hU
  have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
  obtain ⟨hne, hdir, hlub⟩ := hB y
  obtain ⟨b, ⟨hbB, _⟩, hbU⟩ := hUinacc hne hdir hlub hyU
  exact ⟨b, hbU, hbB⟩

/-- Every domain basis `B` of a preorder `D` is dense in `Topology.scott D Set.univ`. -/
theorem isDomainBasis_scott_closure_eq_univ {D : Type*} [Preorder D] {B : Set D}
    (hB : IsDomainBasis B) :
    @closure D (scott D Set.univ) B = Set.univ := by
  let _ : TopologicalSpace D := scott D Set.univ
  ext x
  simp only [mem_closure_iff, mem_univ, iff_true]
  intro U hU hxU
  exact isDomainBasis_inter_nonempty_of_isOpen hB hU ⟨x, hxU⟩

/-- Basis interpolation property: if `B` is a domain basis of `D` and `Order.WayBelow x y`, then
there exists `b ∈ B` with `Order.WayBelow x b` and `Order.WayBelow b y`. -/
theorem IsDomainBasis.exists_between {D : Type*} [Preorder D] {B : Set D}
    (hB : IsDomainBasis B) {x y : D} (hxy : WayBelow x y) :
    ∃ b ∈ B, WayBelow x b ∧ WayBelow b y := by
  have _ : IsContinuousPreorder D := hB.isContinuousPreorder
  obtain ⟨z₁, hxz₁, hz₁y⟩ := hxy.exists_between
  obtain ⟨z₂, hz₁z₂, hz₂y⟩ := hz₁y.exists_between
  obtain ⟨hne, hdir, hlub⟩ := hB z₂
  obtain ⟨b, ⟨hbB, hbz₂⟩, hz₁b⟩ := (wayBelow_iff.mp hz₁z₂) z₂ hne hdir hlub le_rfl
  exact ⟨b, hbB, wayBelow_le_trans hxz₁ hz₁b, WayBelow.trans hbz₂ hz₂y⟩

/-- In a continuous preorder `D`, `x ≤ y` holds if and only if every element way below `x` is way
below `y`. -/
theorem le_iff_forall_wayBelow {D : Type*} [Preorder D] [IsContinuousPreorder D] {x y : D} :
    x ≤ y ↔ ∀ z : D, WayBelow z x → WayBelow z y := by
  refine ⟨fun hxy z hzx ↦ wayBelow_le_trans hzx hxy, fun h ↦ ?_⟩
  exact (IsContinuousPreorder.isLUB_wayBelow x).2 fun z hzx ↦ (h z hzx).le_of_preorder

/-- In a preorder `D` with domain basis `B`, `x ≤ y` holds if and only if every basis element way
below `x` is way below `y`. -/
theorem le_iff_forall_wayBelow_basis {D : Type*} [Preorder D] {B : Set D}
    (hB : IsDomainBasis B) {x y : D} :
    x ≤ y ↔ ∀ b ∈ B, WayBelow b x → WayBelow b y := by
  refine ⟨fun hxy b _ hbx ↦ wayBelow_le_trans hbx hxy, fun h ↦ ?_⟩
  exact (hB x).2.2.2 fun b ⟨hbB, hbx⟩ ↦ (h b hbB hbx).le_of_preorder

end DomainBases

end PaperLib.Order

namespace PaperLib.Topology

open _root_.Order _root_.Topology

/-- If `B` is a domain basis of a preorder `D`, then `{Order.wayBelowIoi b | b ∈ B}` is a
topological basis for `Topology.scott D Set.univ`. -/
theorem isTopologicalBasis_wayBelowIoi_of_isDomainBasis {D : Type*} [Preorder D] {B : Set D}
    (hB : IsDomainBasis B) :
    @IsTopologicalBasis D (scott D Set.univ) ((fun b : D ↦ wayBelowIoi b) '' B) := by
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  have _ : IsContinuousPreorder D := hB.isContinuousPreorder
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun y U hyU hUopen ↦ ?_
  · rintro _ ⟨b, _, rfl⟩
    exact IsScott.isOpen_wayBelowIoi b
  · have hUboth :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hUopen
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    obtain ⟨hne, hdir, hlub⟩ := hB y
    obtain ⟨b, ⟨hbB, hby⟩, hbU⟩ := hUinacc hne hdir hlub hyU
    exact ⟨wayBelowIoi b, ⟨b, hbB, rfl⟩, hby,
      (wayBelowIoi_subset_Ici b).trans (hUboth.1.Ici_subset hbU)⟩

/-- Separating witness: there exist a nontrivial continuous dcpo `D = WithTop (WithTop ℕ)` and a
proper subset `B = {x : D | x ≠ ⊤}` such that `{Order.wayBelowIoi b | b ∈ B}` is a topological
basis for the Scott topology on `D`, yet `B` is not a domain basis of `D` (since `⊤` is compact
and omitted from `B`). -/
theorem exists_isTopologicalBasis_scott_not_isDomainBasis :
    ∃ (D : Type) (_ : PartialOrder D) (B : Set D),
      Nontrivial D ∧ IsDirectedComplete D ∧ IsContinuousPreorder D ∧
        (@IsTopologicalBasis D (scott D Set.univ) ((fun b : D ↦ wayBelowIoi b) '' B)) ∧
        ¬ IsDomainBasis B := by
  let D := WithTop (WithTop ℕ)
  let B : Set D := {x : D | x ≠ ⊤}
  let _ : TopologicalSpace D := scott D Set.univ
  have _ : IsScott D Set.univ := ⟨rfl⟩
  let ω : D := ((⊤ : WithTop ℕ) : D)
  have htop_comp : IsCompactElement (⊤ : D) := by
    intro S u _ _ hlub hle
    have hu_top : u = ⊤ := top_unique hle
    by_contra hno
    push Not at hno
    have hub : ω ∈ upperBounds S := by
      intro x hxS
      cases x with
      | none => exact absurd (hno ⊤ hxS) (lt_irrefl ⊤)
      | some a => exact WithTop.coe_le_coe.mpr le_top
    exact not_le_of_gt (WithTop.coe_lt_top (⊤ : WithTop ℕ)) (hu_top ▸ hlub.2 hub)
  refine ⟨D, inferInstance, B, ⟨⟨⊥, ⊤, bot_ne_top⟩⟩, inferInstance, inferInstance, ?_,
    fun hB ↦ hB.subset_compact htop_comp rfl⟩
  have heq : ((fun b : D ↦ wayBelowIoi b) '' B) = range (wayBelowIoi : D → Set D) := by
    ext U
    simp only [mem_image, mem_range, B]
    refine ⟨fun ⟨b, _, h⟩ ↦ ⟨b, h⟩, fun ⟨b, h⟩ ↦ ?_⟩
    rcases eq_or_ne b ⊤ with rfl | hb
    · subst h
      refine ⟨ω, WithTop.coe_ne_top, Set.ext fun z ↦ ?_⟩
      simp only [mem_wayBelowIoi_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · by_contra hzt
        have hzle : z ≤ ω := by
          cases z with
          | none => exact absurd (wayBelow_self_iff_isCompactElement.mpr htop_comp) hzt
          | some a => exact WithTop.coe_le_coe.mpr le_top
        have hwb : WayBelow ω ω := WayBelow.mono le_rfl hz hzle
        rw [wayBelow_iff] at hwb
        let seq : Set D := range fun n : ℕ ↦ ((n : WithTop ℕ) : D)
        obtain ⟨d, hd, htopd⟩ := hwb (D := seq) ω
          ⟨((0 : ℕ) : D), ⟨0, rfl⟩⟩
          (by rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨((max m n : ℕ) : D), ⟨_, rfl⟩,
            WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (le_max_left m n)),
            WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (le_max_right m n))⟩)
          ⟨by rintro _ ⟨n, rfl⟩; exact WithTop.coe_le_coe.mpr le_top,
           fun u hu ↦ by
             cases u with
             | none => exact le_top
             | some w =>
               cases w with
               | top => exact le_rfl
               | coe k =>
                 exfalso
                 have := hu ⟨k + 1, rfl⟩
                 exact Nat.not_succ_le_self k (WithTop.coe_le_coe.mp (WithTop.coe_le_coe.mp this))⟩
          le_rfl
        rcases hd with ⟨n, rfl⟩
        exact WithTop.coe_ne_top (top_unique (WithTop.coe_le_coe.mp htopd))
      · exact WayBelow.mono (le_of_lt (WithTop.coe_lt_top (⊤ : WithTop ℕ)))
          (wayBelow_self_iff_isCompactElement.mpr htop_comp) hz.le_of_preorder
    · exact ⟨b, hb, h⟩
  rw [heq]
  exact IsScott.isTopologicalBasis_wayBelowIoi

end PaperLib.Topology

/-! ### Kuratowski Finiteness, Powerset Domain, and Sierpiński Domain -/

namespace PaperLib.Order

open _root_.Order _root_.Topology

section KuratowskiAndPowerset

/-- A subset `S : Set X` is *Kuratowski finite* if it is finitely enumerable, i.e., the range of a
map `Fin n → X` for some `n : ℕ`. -/
@[expose]
def IsKuratowskiFinite {X : Type*} (S : Set X) : Prop :=
  ∃ (n : ℕ) (e : Fin n → X), Set.range e = S

/-- Definitional unfolding of `PaperLib.Order.IsKuratowskiFinite`. -/
theorem isKuratowskiFinite_def {X : Type*} (S : Set X) :
    IsKuratowskiFinite S = ∃ (n : ℕ) (e : Fin n → X), Set.range e = S :=
  rfl

/-- Characterization of `PaperLib.Order.IsKuratowskiFinite`. -/
@[grind =]
theorem isKuratowskiFinite_iff {X : Type*} {S : Set X} :
    IsKuratowskiFinite S ↔ ∃ (n : ℕ) (e : Fin n → X), Set.range e = S :=
  Iff.rfl

/-- The empty subset `∅ : Set X` is Kuratowski finite. -/
theorem isKuratowskiFinite_empty (X : Type*) : IsKuratowskiFinite (∅ : Set X) :=
  ⟨0, Fin.elim0, by ext x; simp⟩

/-- Every singleton `{x} : Set X` is Kuratowski finite. -/
theorem isKuratowskiFinite_singleton {X : Type*} (x : X) : IsKuratowskiFinite ({x} : Set X) :=
  ⟨1, fun _ ↦ x, by ext y; simp [eq_comm]⟩

/-- The union of two Kuratowski finite subsets is Kuratowski finite. -/
theorem IsKuratowskiFinite.union {X : Type*} {S T : Set X}
    (hS : IsKuratowskiFinite S) (hT : IsKuratowskiFinite T) :
    IsKuratowskiFinite (S ∪ T) := by
  obtain ⟨m, e₁, rfl⟩ := hS
  obtain ⟨n, e₂, rfl⟩ := hT
  refine ⟨m + n, Fin.append e₁ e₂, ?_⟩
  ext x
  simp only [mem_union, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.addCases (fun j ↦ Or.inl ⟨j, by simp⟩) (fun k ↦ Or.inr ⟨k, by simp⟩) i
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd n j, by simp⟩
    · exact ⟨Fin.natAdd m k, by simp⟩

/-- In the powerset domain `Set X`, the compact elements are precisely the Kuratowski finite
subsets. -/
theorem isCompactElement_set_iff_isKuratowskiFinite {X : Type*} {S : Set X} :
    IsCompactElement S ↔ IsKuratowskiFinite S := by
  constructor
  · intro hS
    let F : Set (Set X) := {K : Set X | K ⊆ S ∧ IsKuratowskiFinite K}
    have hFne : F.Nonempty := ⟨∅, empty_subset S, isKuratowskiFinite_empty X⟩
    have hFdir : DirectedOn (· ≤ ·) F := by
      rintro K₁ ⟨hK₁S, hK₁fin⟩ K₂ ⟨hK₂S, hK₂fin⟩
      exact ⟨K₁ ∪ K₂, ⟨union_subset hK₁S hK₂S, hK₁fin.union hK₂fin⟩,
        subset_union_left, subset_union_right⟩
    have hFlub : IsLUB F S := by
      refine ⟨fun _ hK ↦ hK.1, fun U hU x hxS ↦ ?_⟩
      exact hU ⟨singleton_subset_iff.mpr hxS, isKuratowskiFinite_singleton x⟩ (mem_singleton x)
    obtain ⟨K, ⟨hKS, hKfin⟩, hSK⟩ := hS F S hFne hFdir hFlub le_rfl
    exact le_antisymm hKS hSK ▸ hKfin
  · rintro ⟨n, e, rfl⟩ F U hFne hFdir hFlub hle
    induction n with
    | zero =>
      obtain ⟨V, hVF⟩ := hFne
      exact ⟨V, hVF, by rintro _ ⟨i, _⟩; exact Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨V₁, hV₁F, hsub₁⟩ := ih (fun j : Fin k ↦ e j.castSucc) (by
        rintro _ ⟨j, rfl⟩
        exact hle ⟨j.castSucc, rfl⟩)
      have hlast : e (Fin.last k) ∈ U := hle ⟨Fin.last k, rfl⟩
      have hUeq : U = ⋃₀ F := hFlub.unique (isLUB_sSup F)
      rw [hUeq, mem_sUnion] at hlast
      obtain ⟨V₂, hV₂F, hxV₂⟩ := hlast
      obtain ⟨V, hVF, hV₁V, hV₂V⟩ := hFdir V₁ hV₁F V₂ hV₂F
      refine ⟨V, hVF, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ hV₁V (hsub₁ ⟨j, rfl⟩)) i
      exact hV₂V hxV₂

/-- For any type `X`, the powerset `Set X` is a pointed algebraic dcpo. -/
theorem set_isAlgebraicPreorder (X : Type*) : IsAlgebraicPreorder (Set X) := by
  rw [isAlgebraicPreorder_iff_compact_le]
  refine ⟨fun S ↦ ⟨∅, isCompactElement_set_iff_isKuratowskiFinite.mpr
      (isKuratowskiFinite_empty X), empty_subset S⟩,
    fun S K₁ ⟨hK₁c, hK₁S⟩ K₂ ⟨hK₂c, hK₂S⟩ ↦ ⟨K₁ ∪ K₂, ⟨hK₁c.sup hK₂c, union_subset hK₁S hK₂S⟩,
      subset_union_left, subset_union_right⟩,
    fun S ↦ ⟨fun _ h ↦ h.2, fun U hU x hxS ↦ ?_⟩⟩
  exact hU ⟨isCompactElement_set_iff_isKuratowskiFinite.mpr (isKuratowskiFinite_singleton x),
    singleton_subset_iff.mpr hxS⟩ (mem_singleton x)

/-- The Sierpiński domain realized as `Set Unit`. -/
abbrev Sierpinski : Type := Set Unit

/-- The compact elements of `PaperLib.Order.Sierpinski` are precisely `⊥` and `⊤`. -/
theorem sierpinski_isCompactElement_iff (x : Sierpinski) :
    IsCompactElement x ↔ x = ⊥ ∨ x = ⊤ := by
  rw [isCompactElement_set_iff_isKuratowskiFinite]
  constructor
  · rintro ⟨n, e, rfl⟩
    cases n with
    | zero =>
      left
      ext u
      rcases u with ⟨⟩
      simp
    | succ k =>
      right
      ext u
      rcases u with ⟨⟩
      simp only [Set.top_eq_univ, mem_univ, iff_true, mem_range]
      exact ⟨(0 : Fin (k + 1)), trivial⟩
  · rintro (rfl | rfl)
    · exact isKuratowskiFinite_empty Unit
    · exact ⟨1, fun _ ↦ (), by ext u; rcases u with ⟨⟩; simp⟩

end KuratowskiAndPowerset

/-! ### Abstract Bases and Rounded Ideal Completions -/

/-- An *abstract basis* is a type `B` equipped with a transitive binary relation `r` such that every
lower section `{a : B | r a b}` is nonempty and upward `r`-directed. -/
structure IsAbstractBasis {B : Type*} (r : B → B → Prop) : Prop where
  /-- `r` is transitive. -/
  trans : ∀ ⦃a b c : B⦄, r a b → r b c → r a c
  /-- Every lower section `{a | r a b}` is nonempty. -/
  nonempty_section : ∀ b : B, {a : B | r a b}.Nonempty
  /-- Every lower section `{a | r a b}` is upward `r`-directed. -/
  directed_section : ∀ b : B, ∀ ⦃a₁ : B⦄, r a₁ b → ∀ ⦃a₂ : B⦄, r a₂ b →
    ∃ a : B, r a b ∧ r a₁ a ∧ r a₂ a

/-- Characterization of `PaperLib.Order.IsAbstractBasis`. -/
@[grind =]
theorem isAbstractBasis_iff {B : Type*} {r : B → B → Prop} :
    IsAbstractBasis r ↔
      (∀ ⦃a b c : B⦄, r a b → r b c → r a c) ∧
      (∀ b : B, {a : B | r a b}.Nonempty) ∧
      (∀ b : B, ∀ ⦃a₁ : B⦄, r a₁ b → ∀ ⦃a₂ : B⦄, r a₂ b → ∃ a : B, r a b ∧ r a₁ a ∧ r a₂ a) :=
  ⟨fun h ↦ ⟨h.trans, h.nonempty_section, h.directed_section⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- For any continuous preorder `P`, `(P, Order.WayBelow)` forms an abstract basis. -/
theorem isAbstractBasis_wayBelow (P : Type*) [Preorder P] [IsContinuousPreorder P] :
    IsAbstractBasis (WayBelow : P → P → Prop) where
  trans _ _ _ hxy hyz := WayBelow.trans hxy hyz
  nonempty_section y := IsContinuousPreorder.nonempty_wayBelow y
  directed_section y _ hx₁ _ hx₂ := by
    obtain ⟨w₁, hx₁w₁, hw₁y⟩ := hx₁.exists_between
    obtain ⟨w₂, hx₂w₂, hw₂y⟩ := hx₂.exists_between
    obtain ⟨a, hay, hw₁a, hw₂a⟩ :=
      IsContinuousPreorder.directedOn_wayBelow y w₁ hw₁y w₂ hw₂y
    exact ⟨a, hay, WayBelow.mono le_rfl hx₁w₁ hw₁a, WayBelow.mono le_rfl hx₂w₂ hw₂a⟩

/-- The *rounded ideal completion* of a binary relation `(B, r)`: nonempty, downward `r`-closed,
upward `r`-directed subsets of `B`. -/
@[ext]
structure RoundedIdeal {B : Type*} (r : B → B → Prop) where
  /-- Underlying subset of `B`. -/
  carrier : Set B
  /-- A rounded ideal is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- A rounded ideal is downward closed under `r`. -/
  lower' : ∀ ⦃a b : B⦄, r a b → b ∈ carrier → a ∈ carrier
  /-- A rounded ideal is upward directed under `r`. -/
  directed' : ∀ ⦃a : B⦄, a ∈ carrier → ∀ ⦃b : B⦄, b ∈ carrier →
    ∃ c ∈ carrier, r a c ∧ r b c

namespace RoundedIdeal

section Basic

variable {B : Type*} {r : B → B → Prop}

/-- `SetLike` instance viewing each rounded ideal via its underlying carrier subset. -/
instance instSetLike : SetLike (RoundedIdeal r) B where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Subset inclusion partial order on `PaperLib.Order.RoundedIdeal r`. -/
instance instPartialOrder : PartialOrder (RoundedIdeal r) :=
  PartialOrder.ofSetLike (RoundedIdeal r)

/-- Membership in `I.carrier` coincides with `SetLike` membership in `I`. -/
@[simp]
theorem mem_carrier_iff {I : RoundedIdeal r} {b : B} : b ∈ I.carrier ↔ b ∈ I :=
  Iff.rfl

/-- Order comparison on `PaperLib.Order.RoundedIdeal r` is subset inclusion of carriers. -/
theorem le_iff_subset {I J : RoundedIdeal r} : I ≤ J ↔ (I : Set B) ⊆ J :=
  Iff.rfl

/-- Union of a nonempty directed family of rounded ideals is a rounded ideal. -/
@[expose]
def dirSup (S : Set (RoundedIdeal r)) (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    RoundedIdeal r where
  carrier := ⋃ I ∈ S, (I : Set B)
  nonempty' := by
    obtain ⟨I, hIS⟩ := hne
    obtain ⟨b, hbI⟩ := I.nonempty'
    exact ⟨b, mem_biUnion hIS hbI⟩
  lower' a b hab hb := by
    rw [mem_iUnion₂] at hb ⊢
    obtain ⟨I, hIS, hbI⟩ := hb
    exact ⟨I, hIS, I.lower' hab hbI⟩
  directed' a ha b hb := by
    rw [mem_iUnion₂] at ha hb
    obtain ⟨I₁, hI₁S, haI₁⟩ := ha
    obtain ⟨I₂, hI₂S, hbI₂⟩ := hb
    obtain ⟨I, hIS, hI₁I, hI₂I⟩ := hdir I₁ hI₁S I₂ hI₂S
    obtain ⟨c, hcI, hac, hbc⟩ := I.directed' (hI₁I haI₁) (hI₂I hbI₂)
    exact ⟨c, mem_biUnion hIS hcI, hac, hbc⟩

/-- Definitional carrier formula for `PaperLib.Order.RoundedIdeal.dirSup`. -/
theorem dirSup_def (S : Set (RoundedIdeal r)) (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    (dirSup S hne hdir : Set B) = ⋃ I ∈ S, (I : Set B) :=
  rfl

/-- Membership characterization for `PaperLib.Order.RoundedIdeal.dirSup`. -/
theorem mem_dirSup_iff {S : Set (RoundedIdeal r)} {hne : S.Nonempty}
    {hdir : DirectedOn (· ≤ ·) S} {b : B} :
    b ∈ dirSup S hne hdir ↔ ∃ I ∈ S, b ∈ I := by
  change b ∈ ⋃ I ∈ S, (I : Set B) ↔ ∃ I ∈ S, b ∈ I
  simp only [mem_iUnion, exists_prop]
  rfl

/-- `PaperLib.Order.RoundedIdeal r` is a dcpo with directed suprema given by unions. -/
@[expose]
instance instIsDirectedComplete : IsDirectedComplete (RoundedIdeal r) where
  exists_isLUB S hne hdir := ⟨dirSup S hne hdir,
    ⟨fun _ hIS _ hx ↦ mem_dirSup_iff.mpr ⟨_, hIS, hx⟩,
     fun _ hU _ hx ↦ by
       obtain ⟨I, hIS, hxI⟩ := mem_dirSup_iff.mp hx
       exact hU hIS hxI⟩⟩

/-- Directed supremum in `PaperLib.Order.RoundedIdeal r` coincides with
`PaperLib.Order.RoundedIdeal.dirSup`. -/
theorem directedSup_eq_dirSup (S : Set (RoundedIdeal r)) (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) :
    directedSup S hne hdir = dirSup S hne hdir :=
  (isLUB_directedSup hne hdir).unique ⟨fun _ hIS _ hx ↦ mem_dirSup_iff.mpr ⟨_, hIS, hx⟩,
    fun _ hU _ hx ↦ by
      obtain ⟨I, hIS, hxI⟩ := mem_dirSup_iff.mp hx
      exact hU hIS hxI⟩

/-- Membership in `Order.directedSup S hne hdir` in `PaperLib.Order.RoundedIdeal r`. -/
theorem mem_directedSup_iff {S : Set (RoundedIdeal r)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) {b : B} :
    b ∈ directedSup S hne hdir ↔ ∃ I ∈ S, b ∈ I := by
  rw [directedSup_eq_dirSup]
  exact mem_dirSup_iff

/-- The principal rounded ideal `{a : B | r a b}` generated by `b : B` in an abstract basis
`(B, r)`. -/
@[expose]
def principal (hr : IsAbstractBasis r) (b : B) : RoundedIdeal r where
  carrier := {a : B | r a b}
  nonempty' := hr.nonempty_section b
  lower' _ _ hab hbc := hr.trans hab hbc
  directed' _ ha _ hb := hr.directed_section b ha hb

/-- Membership characterization for `PaperLib.Order.RoundedIdeal.principal`. -/
@[simp]
theorem mem_principal_iff (hr : IsAbstractBasis r) {a b : B} :
    a ∈ principal hr b ↔ r a b :=
  Iff.rfl

/-- If `b ∈ I`, then `PaperLib.Order.RoundedIdeal.principal hr b` is way below `I` in
`PaperLib.Order.RoundedIdeal r`. -/
theorem principal_wayBelow_of_mem (hr : IsAbstractBasis r) {b : B} {I : RoundedIdeal r}
    (hbI : b ∈ I) : WayBelow (principal hr b) I := by
  rw [wayBelow_iff_directedSup]
  intro S hne hdir hIle
  have hbS := hIle hbI
  rw [mem_directedSup_iff] at hbS
  obtain ⟨J, hJS, hbJ⟩ := hbS
  exact ⟨J, hJS, fun _ ha ↦ J.lower' ha hbJ⟩

/-- For any `I : PaperLib.Order.RoundedIdeal r`, the family `{principal hr b | b ∈ I}` is nonempty,
upward-directed, and has `I` as its least upper bound. -/
theorem isLUB_principal_image (hr : IsAbstractBasis r) (I : RoundedIdeal r) :
    ((principal hr) '' (I : Set B)).Nonempty ∧
      DirectedOn (· ≤ ·) ((principal hr) '' (I : Set B)) ∧
      IsLUB ((principal hr) '' (I : Set B)) I := by
  refine ⟨I.nonempty'.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨a, haI, rfl⟩ _ ⟨b, hbI, rfl⟩
    obtain ⟨c, hcI, hac, hbc⟩ := I.directed' haI hbI
    exact ⟨principal hr c, ⟨c, hcI, rfl⟩,
      fun _ hxa ↦ hr.trans hxa hac, fun _ hxb ↦ hr.trans hxb hbc⟩
  · rintro _ ⟨b, hbI, rfl⟩ _ ha
    exact I.lower' ha hbI
  · intro U hU a haI
    obtain ⟨b, hbI, hab, _⟩ := I.directed' haI haI
    exact hU ⟨b, hbI, rfl⟩ hab

/-- Whenever `Order.WayBelow (principal hr b) I`, there exists `a ∈ I` with
`principal hr b ≤ principal hr a`. -/
theorem exists_mem_principal_le_of_wayBelow (hr : IsAbstractBasis r) {b : B} {I : RoundedIdeal r}
    (hwb : WayBelow (principal hr b) I) :
    ∃ a ∈ I, principal hr b ≤ principal hr a := by
  obtain ⟨hne, hdir, hlub⟩ := isLUB_principal_image hr I
  obtain ⟨_, ⟨a, haI, rfl⟩, hle⟩ := (wayBelow_iff.mp hwb) I hne hdir hlub le_rfl
  exact ⟨a, haI, hle⟩

/-- When `principal hr b ≤ principal hr a` implies `b = a ∨ r b a`, `principal hr b ≪ I` is
equivalent to `b ∈ I`. -/
theorem principal_wayBelow_iff_of_le_imp (hr : IsAbstractBasis r)
    (hsep : ∀ ⦃a b : B⦄, principal hr b ≤ principal hr a → b = a ∨ r b a)
    (b : B) (I : RoundedIdeal r) :
    WayBelow (principal hr b) I ↔ b ∈ I := by
  refine ⟨fun hwb ↦ ?_, principal_wayBelow_of_mem hr⟩
  obtain ⟨a, haI, hle⟩ := exists_mem_principal_le_of_wayBelow hr hwb
  rcases hsep hle with rfl | hba
  · exact haI
  · exact I.lower' hba haI

/-- `{principal hr b | b : B}` is a domain basis for `PaperLib.Order.RoundedIdeal r`. -/
theorem isDomainBasis_range_principal (hr : IsAbstractBasis r) :
    IsDomainBasis (range (principal hr)) := by
  intro I
  obtain ⟨hne, _, hlub⟩ := isLUB_principal_image hr I
  have hsub : (principal hr) '' (I : Set B) ⊆
      range (principal hr) ∩ {J : RoundedIdeal r | WayBelow J I} := by
    rintro _ ⟨b, hbI, rfl⟩
    exact ⟨⟨b, rfl⟩, principal_wayBelow_of_mem hr hbI⟩
  refine ⟨hne.mono hsub, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨b₁, rfl⟩, hwb₁⟩ _ ⟨⟨b₂, rfl⟩, hwb₂⟩
    obtain ⟨a₁, ha₁I, hle₁⟩ := exists_mem_principal_le_of_wayBelow hr hwb₁
    obtain ⟨a₂, ha₂I, hle₂⟩ := exists_mem_principal_le_of_wayBelow hr hwb₂
    obtain ⟨c, hcI, ha₁c, ha₂c⟩ := I.directed' ha₁I ha₂I
    exact ⟨principal hr c, ⟨⟨c, rfl⟩, principal_wayBelow_of_mem hr hcI⟩,
      hle₁.trans fun _ h ↦ hr.trans h ha₁c, hle₂.trans fun _ h ↦ hr.trans h ha₂c⟩
  · rintro _ ⟨_, hwb⟩
    exact hwb.le_of_preorder
  · intro U hU
    exact hlub.2 fun J hJ ↦ hU (hsub hJ)

/-- The rounded ideal completion of any abstract basis is a continuous dcpo. -/
theorem isContinuousPreorder (hr : IsAbstractBasis r) :
    IsContinuousPreorder (RoundedIdeal r) :=
  (isDomainBasis_range_principal hr).isContinuousPreorder

/-- If `r` is reflexive, then every principal ideal `principal hr b` is compact. -/
theorem isCompactElement_principal_of_reflexive (hr : IsAbstractBasis r)
    (hrefl : ∀ b : B, r b b) (b : B) : IsCompactElement (principal hr b) :=
  wayBelow_self_iff_isCompactElement.mp (principal_wayBelow_of_mem hr (hrefl b))

/-- If `r` is reflexive, then `PaperLib.Order.RoundedIdeal r` is an algebraic dcpo. -/
theorem isAlgebraicPreorder_of_reflexive (hr : IsAbstractBasis r) (hrefl : ∀ b : B, r b b) :
    IsAlgebraicPreorder (RoundedIdeal r) :=
  isAlgebraicPreorder_iff_exists_compact_basis.mpr
    ⟨range (principal hr), isDomainBasis_range_principal hr, by
      rintro _ ⟨b, rfl⟩
      exact isCompactElement_principal_of_reflexive hr hrefl b⟩

/-- When `r` is reflexive, an ideal `I : PaperLib.Order.RoundedIdeal r` is compact if and only if
`I = principal hr b` for some `b : B`. -/
theorem isCompactElement_iff_of_reflexive (hr : IsAbstractBasis r) (hrefl : ∀ b : B, r b b)
    (I : RoundedIdeal r) :
    IsCompactElement I ↔ ∃ b : B, I = principal hr b := by
  have _ : IsAlgebraicPreorder (RoundedIdeal r) := isAlgebraicPreorder_of_reflexive hr hrefl
  refine ⟨fun hI ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (isDomainBasis_range_principal hr).subset_compact hI
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact isCompactElement_principal_of_reflexive hr hrefl b

/-- Every continuous dcpo `D` is a Scott-continuous retract of the rounded ideal completion
`PaperLib.Order.RoundedIdeal (Order.WayBelow : D → D → Prop)` of its way-below abstract basis. -/
theorem isScottRetract_wayBelow (D : Type*) [PartialOrder D] [IsDirectedComplete D]
    [IsContinuousPreorder D] :
    IsScottRetract D (RoundedIdeal (WayBelow : D → D → Prop)) := by
  let hr := isAbstractBasis_wayBelow D
  have hdir_carrier : ∀ I : RoundedIdeal (WayBelow : D → D → Prop),
      DirectedOn (· ≤ ·) (I : Set D) := by
    intro I a ha b hb
    obtain ⟨c, hc, hac, hbc⟩ := I.directed' ha hb
    exact ⟨c, hc, hac.le_of_preorder, hbc.le_of_preorder⟩
  let f : RoundedIdeal (WayBelow : D → D → Prop) → D := fun I ↦
    directedSup (I : Set D) I.nonempty' (hdir_carrier I)
  let g : D → RoundedIdeal (WayBelow : D → D → Prop) := principal hr
  have hf : ScottContinuous f := by
    intro S hSne hSdir U hSlub
    have hflub : ∀ I : RoundedIdeal (WayBelow : D → D → Prop), IsLUB (I : Set D) (f I) :=
      fun I ↦ isLUB_directedSup I.nonempty' (hdir_carrier I)
    have hUeq : U = dirSup S hSne hSdir :=
      (hSlub.unique (isLUB_directedSup hSne hSdir)).trans (directedSup_eq_dirSup S hSne hSdir)
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨I, hIS, rfl⟩
      exact (hflub I).2 fun x hx ↦ (hflub U).1 (hSlub.1 hIS hx)
    · refine (hflub U).2 fun x hxU ↦ ?_
      have hxU' : x ∈ dirSup S hSne hSdir := hUeq ▸ hxU
      obtain ⟨I, hIS, hxI⟩ := mem_dirSup_iff.mp hxU'
      exact ((hflub I).1 hxI).trans (hb ⟨I, hIS, rfl⟩)
  have hg : ScottContinuous g := by
    intro S hSne hSdir a hSlub
    refine ⟨?_, fun B hB x hxa ↦ ?_⟩
    · rintro _ ⟨d, hdS, rfl⟩ x hxd
      exact WayBelow.mono le_rfl hxd (hSlub.1 hdS)
    · obtain ⟨y, hxy, hya⟩ := hxa.exists_between
      obtain ⟨d, hdS, hyd⟩ := (wayBelow_iff.mp hya) a hSne hSdir hSlub le_rfl
      exact hB ⟨d, hdS, rfl⟩ (WayBelow.mono le_rfl hxy hyd)
  have hfg : f ∘ g = id := by
    ext a
    exact (isLUB_directedSup (g a).nonempty' (hdir_carrier (g a))).unique
      (IsContinuousPreorder.isLUB_wayBelow a)
  exact ⟨f, g, hf, hg, hfg⟩

end Basic

end RoundedIdeal

end PaperLib.Order
