module

public import PaperLib.SetTheory.Cardinal.AronszajnTree
public import PaperLib.Topology.Order.DedekindCompletion
public import PaperLib.Topology.Order.LinearContinuum
public import PaperLib.Topology.Order.SuslinLine.Defs

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Order.SuslinLine.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Aronszajn Continua and ZFC Construction from an Aronszajn Tree

Defines Aronszajn continua (`TopologicalSpace.IsAronszajnContinuum`), connects compact connected
Suslin lines to Aronszajn continua, and gives a ZFC construction of an Aronszajn continuum
without separable nonempty open intervals from the $\mathbb{Z}$-valued Aronszajn subtree
`Order.aronszajnIntSubtree`:

1. **Definition and structural API (`TopologicalSpace.IsAronszajnContinuum`)**:
   An Aronszajn continuum is a nondegenerate compact connected linearly ordered topological space
   (`OrderTopology L`, `CompactSpace L`, `ConnectedSpace L`, `Nontrivial L`) that is
   first-countable, has weight $\aleph_1$, and has the property that the closure of every countable
   subset is second-countable. From this we deduce linear continuity, dense ordering,
   non-separability, and the absence of $\omega_1$ and $\omega_1^*$ order embeddings.
2. **Countable-jumps second-countability criterion and Suslin continuum bridge**:
   Every linearly ordered topological space containing a countable dense subset and only countably
   many jumps $(a, b)$ with $(a, b) = \emptyset$ is second-countable
   (`OrderTopology.secondCountableTopology_of_countable_dense_countable_jumps`). Consequently, every
   compact connected nontrivial Suslin line is an Aronszajn continuum
   (`TopologicalSpace.IsSuslinLine.isAronszajnContinuum`).
3. **ZFC construction (`TopologicalSpace.AronszajnIntLine`,
   `TopologicalSpace.AronszajnContinuum`)**:
   Ordering `Order.aronszajnIntSubtree` lexicographically after shifting values away from $0$ and
   padding with $0$ produces a densely ordered, endpoint-free Aronszajn line
   (`TopologicalSpace.AronszajnIntLine`) with no separable nonempty open intervals. Its Dedekind
   completion `TopologicalSpace.AronszajnContinuum` is a ZFC Aronszajn continuum with no separable
   nonempty open intervals (`TopologicalSpace.exists_aronszajnContinuum_noSeparableIoo`),
   contrasting with `unitInterval` and `ℝ`.

## Main declarations

- **Aronszajn continua**: `TopologicalSpace.IsAronszajnContinuum`,
  `TopologicalSpace.isAronszajnContinuum_def`, `TopologicalSpace.isAronszajnContinuum_iff`,
  `TopologicalSpace.IsAronszajnContinuum.orderTopology`,
  `TopologicalSpace.IsAronszajnContinuum.compactSpace`,
  `TopologicalSpace.IsAronszajnContinuum.connectedSpace`,
  `TopologicalSpace.IsAronszajnContinuum.nontrivial`,
  `TopologicalSpace.IsAronszajnContinuum.firstCountableTopology`,
  `TopologicalSpace.IsAronszajnContinuum.topologicalWeight_eq_aleph_one`,
  `TopologicalSpace.IsAronszajnContinuum.secondCountableTopology_closure_of_countable`,
  `TopologicalSpace.IsAronszajnContinuum.isLinearContinuum`,
  `TopologicalSpace.IsAronszajnContinuum.denselyOrdered`,
  `TopologicalSpace.IsAronszajnContinuum.not_separableSpace`,
  `TopologicalSpace.IsAronszajnContinuum.isEmpty_omega1_embedding`,
  `TopologicalSpace.IsAronszajnContinuum.isEmpty_omega1_dual_embedding`.
- **Second-countability and Suslin bridge**:
  `OrderTopology.secondCountableTopology_of_countable_dense_countable_jumps`,
  `TopologicalSpace.IsSuslinLine.secondCountableTopology_closure_of_countable`,
  `TopologicalSpace.IsSuslinLine.isAronszajnContinuum`.
- **ZFC Aronszajn line and continuum**: `TopologicalSpace.AronszajnIntLine`,
  `TopologicalSpace.isAronszajnLine_aronszajnIntLine`, `TopologicalSpace.mk_aronszajnIntLine`,
  `TopologicalSpace.not_separableSpace_Ioo_aronszajnIntLine`,
  `TopologicalSpace.AronszajnContinuum`,
  `TopologicalSpace.isAronszajnContinuum_aronszajnContinuum`,
  `TopologicalSpace.not_separableSpace_Ioo_aronszajnContinuum`,
  `TopologicalSpace.exists_aronszajnContinuum`,
  `TopologicalSpace.exists_aronszajnContinuum_noSeparableIoo`,
  `TopologicalSpace.not_isAronszajnContinuum_unitInterval`,
  `TopologicalSpace.not_isAronszajnContinuum_real`.
-/

public section

universe u v

open Cardinal Ordinal Order Set Topology TopologicalSpace

/-! ### 1. Definition and Basic Structural API -/

namespace TopologicalSpace

/-- An Aronszajn continuum is a nondegenerate compact connected first-countable linearly ordered
topological space of weight $\aleph_1$ in which the closure of every countable subset is
second-countable. -/
def IsAronszajnContinuum (L : Type u) [LinearOrder L] [TopologicalSpace L] : Prop :=
  OrderTopology L ∧ CompactSpace L ∧ ConnectedSpace L ∧ Nontrivial L ∧
    FirstCountableTopology L ∧ topologicalWeight L = Cardinal.aleph 1 ∧
    ∀ D : Set L, D.Countable → SecondCountableTopology ↥(closure D)

/-- Definitional unfolding of `TopologicalSpace.IsAronszajnContinuum`. -/
theorem isAronszajnContinuum_def (L : Type u) [LinearOrder L] [TopologicalSpace L] :
    IsAronszajnContinuum L =
      (OrderTopology L ∧ CompactSpace L ∧ ConnectedSpace L ∧ Nontrivial L ∧
        FirstCountableTopology L ∧ topologicalWeight L = Cardinal.aleph 1 ∧
        ∀ D : Set L, D.Countable → SecondCountableTopology ↥(closure D)) := by
  rfl

/-- Equivalence characterization of `TopologicalSpace.IsAronszajnContinuum`. -/
@[simp]
theorem isAronszajnContinuum_iff {L : Type u} [LinearOrder L] [TopologicalSpace L] :
    IsAronszajnContinuum L ↔
      OrderTopology L ∧ CompactSpace L ∧ ConnectedSpace L ∧ Nontrivial L ∧
        FirstCountableTopology L ∧ topologicalWeight L = Cardinal.aleph 1 ∧
        ∀ D : Set L, D.Countable → SecondCountableTopology ↥(closure D) :=
  Iff.rfl

namespace IsAronszajnContinuum

variable {L : Type u} [LinearOrder L] [TopologicalSpace L]

/-- Every Aronszajn continuum carries the order topology. -/
theorem orderTopology (hL : IsAronszajnContinuum L) : OrderTopology L := hL.1

/-- Every Aronszajn continuum is compact. -/
theorem compactSpace (hL : IsAronszajnContinuum L) : CompactSpace L := hL.2.1

/-- Every Aronszajn continuum is connected. -/
theorem connectedSpace (hL : IsAronszajnContinuum L) : ConnectedSpace L := hL.2.2.1

/-- Every Aronszajn continuum is nontrivial. -/
theorem nontrivial (hL : IsAronszajnContinuum L) : Nontrivial L := hL.2.2.2.1

/-- Every Aronszajn continuum is first-countable. -/
theorem firstCountableTopology (hL : IsAronszajnContinuum L) : FirstCountableTopology L :=
  hL.2.2.2.2.1

/-- Every Aronszajn continuum has topological weight $\aleph_1$. -/
theorem topologicalWeight_eq_aleph_one (hL : IsAronszajnContinuum L) :
    topologicalWeight L = Cardinal.aleph 1 :=
  hL.2.2.2.2.2.1

/-- In an Aronszajn continuum, the closure of every countable subset is second-countable. -/
theorem secondCountableTopology_closure_of_countable (hL : IsAronszajnContinuum L)
    {D : Set L} (hD : D.Countable) : SecondCountableTopology ↥(closure D) :=
  hL.2.2.2.2.2.2 D hD

/-- Every Aronszajn continuum is a linear continuum. -/
theorem isLinearContinuum (hL : IsAronszajnContinuum L) : Order.IsLinearContinuum L := by
  let _ := hL.orderTopology
  let _ := hL.connectedSpace
  exact OrderTopology.isLinearContinuum_of_preconnectedSpace

/-- Every Aronszajn continuum is densely ordered. -/
theorem denselyOrdered (hL : IsAronszajnContinuum L) : DenselyOrdered L :=
  hL.isLinearContinuum.toDenselyOrdered

/-- No Aronszajn continuum is separable. -/
theorem not_separableSpace (hL : IsAronszajnContinuum L) : ¬ SeparableSpace L := by
  intro _
  let _ := hL.orderTopology
  let _ := hL.denselyOrdered
  have hle : topologicalWeight L ≤ Cardinal.aleph0 := by
    rw [OrderTopology.topologicalWeight_eq_topologicalDensity]
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense L
    exact (topologicalDensity_le_card_of_dense hDd).trans
      (Cardinal.mk_le_aleph0_iff.mpr hDc)
  rw [hL.topologicalWeight_eq_aleph_one] at hle
  exact (Cardinal.aleph0_lt_aleph_one).not_ge hle

/-- An Aronszajn continuum admits no order embedding of $\omega_1$. -/
theorem isEmpty_omega1_embedding (hL : IsAronszajnContinuum L) :
    IsEmpty ((Cardinal.aleph.{v} 1).ord.ToType ↪o L) := by
  let _ := hL.orderTopology
  let _ := hL.compactSpace
  let _ := hL.nontrivial
  let _ := hL.firstCountableTopology
  rw [← Ordinal.isEmpty_omega1_embedding_iff.{v, u}, Ordinal.isEmpty_omega1_embedding_iff.{u, u}]
  exact OrderTopology.isEmpty_omega1_embedding_of_firstCountableTopology fun A _ ↦
    OrderTopology.compactSpace_iff_forall_exists_isLUB.mp hL.compactSpace A

/-- An Aronszajn continuum admits no order embedding of $\omega_1^{\mathrm{op}}$. -/
theorem isEmpty_omega1_dual_embedding (hL : IsAronszajnContinuum L) :
    IsEmpty (((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ ↪o L) := by
  let _ := hL.orderTopology
  let _ := hL.compactSpace
  let _ := hL.nontrivial
  let _ := hL.firstCountableTopology
  rw [← Ordinal.isEmpty_omega1_dual_embedding_iff.{v, u},
    Ordinal.isEmpty_omega1_dual_embedding_iff.{u, u}]
  exact OrderTopology.isEmpty_omega1_dual_embedding_of_firstCountableTopology fun A _ ↦
    OrderTopology.compactSpace_iff_forall_exists_isGLB.mp hL.compactSpace A

end IsAronszajnContinuum

end TopologicalSpace

/-! ### 2. Countable-Jumps Second-Countability and Suslin Continuum Bridge -/

namespace OrderTopology

private lemma left_approx {K : Type*} [LinearOrder K] [TopologicalSpace K] [OrderTopology K]
    {D S : Set K} (hDsub : D ⊆ S)
    (hJsub : ∀ a b : K, a < b → Set.Ioo a b = ∅ → a ∈ S ∧ b ∈ S)
    (hDd : ∀ U : Set K, IsOpen U → U.Nonempty → (D ∩ U).Nonempty)
    {a x : K} (hax : a < x) :
    (a ∈ S ∧ x ∈ S ∧ Set.Ioo a x = ∅) ∨ ∃ s₁ ∈ S, a < s₁ ∧ s₁ < x := by
  by_cases hE : Set.Ioo a x = ∅
  · obtain ⟨ha, hx⟩ := hJsub a x hax hE
    exact .inl ⟨ha, hx, hE⟩
  · obtain ⟨y, hay, hyx⟩ := Set.nonempty_iff_ne_empty.mpr hE
    by_cases hE' : Set.Ioo y x = ∅
    · obtain ⟨hy, _⟩ := hJsub y x hyx hE'
      exact .inr ⟨y, hy, hay, hyx⟩
    · obtain ⟨d, hdD, hdy, hdx⟩ :=
        hDd (Set.Ioo y x) isOpen_Ioo (Set.nonempty_iff_ne_empty.mpr hE')
      exact .inr ⟨d, hDsub hdD, hay.trans hdy, hdx⟩

private lemma right_approx {K : Type*} [LinearOrder K] [TopologicalSpace K] [OrderTopology K]
    {D S : Set K} (hDsub : D ⊆ S)
    (hJsub : ∀ a b : K, a < b → Set.Ioo a b = ∅ → a ∈ S ∧ b ∈ S)
    (hDd : ∀ U : Set K, IsOpen U → U.Nonempty → (D ∩ U).Nonempty)
    {x b : K} (hxb : x < b) :
    (x ∈ S ∧ b ∈ S ∧ Set.Ioo x b = ∅) ∨ ∃ s₂ ∈ S, x < s₂ ∧ s₂ < b := by
  by_cases hE : Set.Ioo x b = ∅
  · obtain ⟨hx, hb⟩ := hJsub x b hxb hE
    exact .inl ⟨hx, hb, hE⟩
  · obtain ⟨y, hxy, hyb⟩ := Set.nonempty_iff_ne_empty.mpr hE
    by_cases hE' : Set.Ioo x y = ∅
    · obtain ⟨_, hy⟩ := hJsub x y hxy hE'
      exact .inr ⟨y, hy, hxy, hyb⟩
    · obtain ⟨d, hdD, hxd, hdy⟩ :=
        hDd (Set.Ioo x y) isOpen_Ioo (Set.nonempty_iff_ne_empty.mpr hE')
      exact .inr ⟨d, hDsub hdD, hxd, hdy.trans hyb⟩

/-- Every linearly ordered topological space containing a countable dense set and only countably
many empty open intervals (jumps) is second-countable. -/
theorem secondCountableTopology_of_countable_dense_countable_jumps {K : Type*}
    [LinearOrder K] [TopologicalSpace K] [OrderTopology K]
    {D : Set K} (hDc : D.Countable) (hDd : Dense D)
    (hJ : {p : K × K | p.1 < p.2 ∧ Set.Ioo p.1 p.2 = ∅}.Countable) :
    SecondCountableTopology K := by
  let J : Set (K × K) := {p : K × K | p.1 < p.2 ∧ Set.Ioo p.1 p.2 = ∅}
  let S : Set K := D ∪ (Prod.fst '' J) ∪ (Prod.snd '' J)
  have hSc : S.Countable := (hDc.union (hJ.image Prod.fst)).union (hJ.image Prod.snd)
  have hDsub : D ⊆ S := fun _ hx ↦ .inl (.inl hx)
  have hJsub : ∀ a b : K, a < b → Set.Ioo a b = ∅ → a ∈ S ∧ b ∈ S := fun a b hab hE ↦
    ⟨.inl (.inr ⟨(a, b), ⟨hab, hE⟩, rfl⟩), .inr ⟨(a, b), ⟨hab, hE⟩, rfl⟩⟩
  have hDd' : ∀ U : Set K, IsOpen U → U.Nonempty → (D ∩ U).Nonempty := fun U hUo hUne ↦ by
    simpa [Set.inter_comm] using hDd.inter_open_nonempty U hUo hUne
  let B : Set (Set K) :=
    {Set.univ} ∪
      (Set.image (fun p : K × K ↦ Set.Ioo p.1 p.2) (S ×ˢ S)) ∪
      (Set.image Set.Iio S) ∪
      (Set.image Set.Ioi S) ∪
      {U : Set K | ∃ s ∈ S, IsOpen ({s} : Set K) ∧ U = {s}}
  have hBc : B.Countable := by
    refine (((((Set.countable_singleton Set.univ).union
      ((hSc.prod hSc).image _)).union
      (hSc.image _)).union
      (hSc.image _)).union ?_)
    refine (hSc.image fun s ↦ ({s} : Set K)).mono ?_
    rintro U ⟨s, hs, _, rfl⟩
    exact ⟨s, hs, rfl⟩
  have hB : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U ((((h | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, hs, rfl⟩)
      · exact h ▸ isOpen_univ
      · exact isOpen_Ioo
      · exact isOpen_Iio
      · exact isOpen_Ioi
      · exact hs
    · intro x U hxU hUo
      by_cases hl : ∃ l : K, l < x
      · by_cases hu : ∃ u : K, x < u
        · obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ :=
            (mem_nhds_iff_exists_Ioo_subset' hl hu).mp (hUo.mem_nhds hxU)
          rcases left_approx hDsub hJsub hDd' hax with ⟨haS, hxS, hE₁⟩ | ⟨s₁, hs₁, has₁, hs₁x⟩
          · rcases right_approx hDsub hJsub hDd' hxb with
                ⟨_, hbS, hE₂⟩ | ⟨s₂, hs₂, hxs₂, hs₂b⟩
            · have heq : Set.Ioo a b = {x} := by
                ext z; refine ⟨fun ⟨haz, hzb⟩ ↦ ?_, fun hz ↦ hz ▸ ⟨hax, hxb⟩⟩
                rcases lt_trichotomy z x with hzx | rfl | hxz
                · exact ((hE₁.subset : Set.Ioo a x ⊆ ∅) ⟨haz, hzx⟩).elim
                · rfl
                · exact ((hE₂.subset : Set.Ioo x b ⊆ ∅) ⟨hxz, hzb⟩).elim
              have hxopen : IsOpen ({x} : Set K) := heq ▸ isOpen_Ioo
              exact ⟨{x}, .inr ⟨x, hxS, hxopen, rfl⟩, rfl, (heq ▸ hsub)⟩
            · refine ⟨Set.Ioo a s₂, .inl (.inl (.inl (.inr ⟨(a, s₂), ⟨haS, hs₂⟩, rfl⟩))),
                ⟨hax, hxs₂⟩, fun z ⟨haz, hzs₂⟩ ↦ hsub ⟨haz, hzs₂.trans hs₂b⟩⟩
          · rcases right_approx hDsub hJsub hDd' hxb with
                ⟨_, hbS, hE₂⟩ | ⟨s₂, hs₂, hxs₂, hs₂b⟩
            · refine ⟨Set.Ioo s₁ b, .inl (.inl (.inl (.inr ⟨(s₁, b), ⟨hs₁, hbS⟩, rfl⟩))),
                ⟨hs₁x, hxb⟩, fun z ⟨hs₁z, hzb⟩ ↦ hsub ⟨has₁.trans hs₁z, hzb⟩⟩
            · refine ⟨Set.Ioo s₁ s₂, .inl (.inl (.inl (.inr ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩))),
                ⟨hs₁x, hxs₂⟩, fun z ⟨hs₁z, hzs₂⟩ ↦ hsub ⟨has₁.trans hs₁z, hzs₂.trans hs₂b⟩⟩
        · have hx_top : ∀ y : K, y ≤ x := fun y ↦ le_of_not_gt fun hy ↦ hu ⟨y, hy⟩
          obtain ⟨a, hax, hsub⟩ :=
            (nhdsLE_basis_of_exists_lt hl).mem_iff.mp
              (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
          rcases left_approx hDsub hJsub hDd' hax with ⟨haS, hxS, hE₁⟩ | ⟨s₁, hs₁, has₁, hs₁x⟩
          · have heq : Set.Ioi a = {x} := by
              ext z; refine ⟨fun haz ↦ ?_, fun hz ↦ hz ▸ hax⟩
              rcases lt_or_eq_of_le (hx_top z) with hzx | rfl
              · exact ((hE₁.subset : Set.Ioo a x ⊆ ∅) ⟨haz, hzx⟩).elim
              · rfl
            have hxopen : IsOpen ({x} : Set K) := heq ▸ isOpen_Ioi
            exact ⟨{x}, .inr ⟨x, hxS, hxopen, rfl⟩, rfl, fun z (hz : z ∈ ({x} : Set K)) ↦
              hsub ⟨show z ∈ Set.Ioi a from heq ▸ hz, hx_top z⟩⟩
          · refine ⟨Set.Ioi s₁, .inl (.inr ⟨s₁, hs₁, rfl⟩), hs₁x,
              fun z hzs₁ ↦ hsub ⟨has₁.trans hzs₁, hx_top z⟩⟩
      · have hx_bot : ∀ y : K, x ≤ y := fun y ↦ le_of_not_gt fun hy ↦ hl ⟨y, hy⟩
        by_cases hu : ∃ u : K, x < u
        · obtain ⟨b, hxb, hsub⟩ :=
            (nhdsGE_basis_of_exists_gt hu).mem_iff.mp
              (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
          rcases right_approx hDsub hJsub hDd' hxb with
              ⟨hxS, _, hE₂⟩ | ⟨s₂, hs₂, hxs₂, hs₂b⟩
          · have heq : Set.Iio b = {x} := by
              ext z; refine ⟨fun hzb ↦ ?_, fun hz ↦ hz ▸ hxb⟩
              rcases lt_or_eq_of_le (hx_bot z) with hxz | rfl
              · exact ((hE₂.subset : Set.Ioo x b ⊆ ∅) ⟨hxz, hzb⟩).elim
              · rfl
            have hxopen : IsOpen ({x} : Set K) := heq ▸ isOpen_Iio
            exact ⟨{x}, .inr ⟨x, hxS, hxopen, rfl⟩, rfl, fun z (hz : z ∈ ({x} : Set K)) ↦
              hsub ⟨hx_bot z, show z ∈ Set.Iio b from heq ▸ hz⟩⟩
          · refine ⟨Set.Iio s₂, .inl (.inl (.inr ⟨s₂, hs₂, rfl⟩)), hxs₂,
              fun z hzs₂ ↦ hsub ⟨hx_bot z, hzs₂.trans hs₂b⟩⟩
        · have huniv : (Set.univ : Set K) ⊆ U := fun y _ ↦ by
            have hyx : y = x := le_antisymm (le_of_not_gt fun h ↦ hu ⟨y, h⟩) (hx_bot y)
            exact hyx ▸ hxU
          exact ⟨Set.univ, .inl (.inl (.inl (.inl rfl))), mem_univ x, huniv⟩
  have : Countable B := hBc.to_subtype
  exact ⟨⟨B, hBc, hB.eq_generateFrom⟩⟩

end OrderTopology

namespace TopologicalSpace

namespace IsSuslinLine

/-- In a compact densely ordered Suslin line, the closure of every countable set is
second-countable. -/
theorem secondCountableTopology_closure_of_countable {L : Type u} [LinearOrder L]
    [TopologicalSpace L] [CompactSpace L] [DenselyOrdered L]
    (hL : IsSuslinLine L) {D : Set L} (hD : D.Countable) :
    SecondCountableTopology ↥(closure D) := by
  let _ := hL.orderTopology
  have : Uncountable L := hL.uncountable
  have : Nonempty L := inferInstance
  have hLUB : ∀ A : Set L, A.Nonempty → BddAbove A → ∃ s : L, IsLUB A s := fun A _ _ ↦
    OrderTopology.compactSpace_iff_forall_exists_isLUB.mp ‹CompactSpace L› A
  have _ : OrderTopology ↥(closure D) :=
    IsClosed.orderTopology_subtype_of_isLUB hLUB isClosed_closure
  let D' : Set ↥(closure D) := Subtype.val ⁻¹' D
  have hD'c : D'.Countable := hD.preimage Subtype.coe_injective
  have hD'd : Dense D' := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨d, hdV, hdD⟩ := mem_closure_iff.mp hx V hVo hxU
    exact ⟨⟨d, subset_closure hdD⟩, hdV, hdD⟩
  let J : Set (↥(closure D) × ↥(closure D)) :=
    {p | p.1 < p.2 ∧ Set.Ioo p.1 p.2 = ∅}
  have hJ_disj : ∀ p ∈ J, ∀ q ∈ J, p ≠ q →
      Disjoint (Set.Ioo p.1.1 p.2.1) (Set.Ioo q.1.1 q.2.1) := by
    intro ⟨u₁, v₁⟩ ⟨huv₁, hE₁⟩ ⟨u₂, v₂⟩ ⟨huv₂, hE₂⟩ hpq
    rw [Set.disjoint_left]
    intro z ⟨hzu₁, hzv₁⟩ ⟨hzu₂, hzv₂⟩
    have hu12 : u₁.1 ≤ u₂.1 := le_of_not_gt fun hu21 ↦ by
      have : u₁ ∈ Set.Ioo u₂ v₂ := ⟨hu21, hzu₁.trans hzv₂⟩
      rw [hE₂] at this; exact this
    have hu21 : u₂.1 ≤ u₁.1 := le_of_not_gt fun hu12' ↦ by
      have : u₂ ∈ Set.Ioo u₁ v₁ := ⟨hu12', hzu₂.trans hzv₁⟩
      rw [hE₁] at this; exact this
    have hv12 : v₁.1 ≤ v₂.1 := le_of_not_gt fun hv21 ↦ by
      have : v₂ ∈ Set.Ioo u₁ v₁ := ⟨hzu₁.trans hzv₂, hv21⟩
      rw [hE₁] at this; exact this
    have hv21 : v₂.1 ≤ v₁.1 := le_of_not_gt fun hv12' ↦ by
      have : v₁ ∈ Set.Ioo u₂ v₂ := ⟨hzu₂.trans hzv₁, hv12'⟩
      rw [hE₂] at this; exact this
    exact hpq (Prod.ext (Subtype.ext (le_antisymm hu12 hu21))
      (Subtype.ext (le_antisymm hv12 hv21)))
  let g : ↥J → Set L := fun p ↦ Set.Ioo p.1.1.1 p.1.2.1
  have hg_ne : ∀ p : ↥J, (g p).Nonempty := fun p ↦ exists_between p.2.1
  have hg_inj : Function.Injective g := by
    intro p q hpq
    by_contra hne
    have hd := hJ_disj p.1 p.2 q.1 q.2 (fun h ↦ hne (Subtype.ext h))
    obtain ⟨z, hz⟩ := hg_ne p
    have hzq : z ∈ g q := by rw [← hpq]; exact hz
    exact Set.disjoint_left.mp hd hz hzq
  have hcell : IsCellularFamily (Set.range g) := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; exact ⟨isOpen_Ioo, hg_ne p⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
      exact hJ_disj p.1 p.2 q.1 q.2 fun h ↦ hne (congrArg g (Subtype.ext h))
  have hJcnt : J.Countable := by
    change Countable ↥J
    rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.mk_range_eq g hg_inj]
    exact (card_le_cellularity_of_isCellularFamily hcell).trans
      (hasSuslinProperty_iff.mp hL.hasSuslinProperty)
  exact OrderTopology.secondCountableTopology_of_countable_dense_countable_jumps hD'c hD'd hJcnt

/-- Every compact connected nondegenerate Suslin line is an Aronszajn continuum. -/
theorem isAronszajnContinuum {L : Type u} [LinearOrder L] [TopologicalSpace L]
    [CompactSpace L] [ConnectedSpace L] [Nontrivial L] (hL : IsSuslinLine L) :
    IsAronszajnContinuum L := by
  let _ := hL.orderTopology
  have : DenselyOrdered L := OrderTopology.isLinearContinuum_of_preconnectedSpace.toDenselyOrdered
  exact ⟨hL.orderTopology, ‹CompactSpace L›, ‹ConnectedSpace L›, ‹Nontrivial L›,
    hL.firstCountableTopology, hL.topologicalWeight_eq_aleph_one,
    fun D hD ↦ hL.secondCountableTopology_closure_of_countable hD⟩

end IsSuslinLine

end TopologicalSpace

/-! ### 3. ZFC Construction of an Aronszajn Line and Aronszajn Continuum -/

namespace TopologicalSpace

private abbrev Omega1Idx : Type u := (Cardinal.aleph.{u} 1).ord.ToType

private lemma noMaxOrder_omega1Idx : NoMaxOrder Omega1Idx.{u} :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

private lemma countable_Iio_omega1Idx (α : Omega1Idx.{u}) : Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have htype : (Ordinal.type (α := Set.Iio α) LT.lt).card = #(Set.Iio α) :=
    Ordinal.card_type (α := Set.Iio α) LT.lt
  rw [Ordinal.type_Iio_lt α] at htype
  rw [← htype]
  have hlt : (Ordinal.typein (α := Omega1Idx.{u}) LT.lt α).card < Cardinal.aleph.{u} 1 :=
    Cardinal.lt_ord.mp (Ordinal.typein_lt_self α)
  exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hlt)

private lemma exists_gt_forall_of_countable (S : Set Omega1Idx.{u}) (hS : S.Countable) :
    ∃ β : Omega1Idx.{u}, ∀ γ ∈ S, γ < β := by
  have hlt : ∀ γ ∈ S, (Ordinal.ToType.mk.symm γ).1 < (ω₁ : Ordinal.{u}) := fun γ _ ↦ by
    simpa [Cardinal.ord_aleph] using (Ordinal.ToType.mk.symm γ).2
  obtain ⟨o, ho, hbound⟩ := hS.exists_lt_omega_one_forall_lt hlt
  have ho' : o < (Cardinal.aleph.{u} 1).ord := by simpa [Cardinal.ord_aleph] using ho
  refine ⟨Ordinal.ToType.mk ⟨o, ho'⟩, fun γ hγ ↦ ?_⟩
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).apply_symm_apply γ,
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).lt_iff_lt]
  exact hbound γ hγ

private noncomputable def predOrderIsoIio_aronszajnIntSubtree (s : Order.aronszajnIntSubtree.{u}) :
    Set.Iio s ≃o Set.Iio s.1.len where
  toFun t := ⟨t.1.1.len, EndExtensionTree.len_lt_of_lt t.2⟩
  invFun γ := ⟨⟨s.1.restrict γ.1 γ.2.le, Order.restrict_mem_aronszajnIntSubtree s.2 γ.2.le⟩,
    EndExtensionTree.restrict_lt s.1 γ.2⟩
  left_inv t := Subtype.ext (Subtype.ext (EndExtensionTree.eq_restrict_of_le t.2.le))
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {t₁ t₂} ↦
    ⟨fun h ↦ by
      change t₁.1.1 ≤ t₂.1.1
      rw [← EndExtensionTree.eq_restrict_of_le t₁.2.le,
        ← EndExtensionTree.eq_restrict_of_le t₂.2.le]
      exact (EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr h,
    fun h ↦ EndExtensionTree.len_le_of_le h⟩

private lemma treeHeight_aronszajnIntSubtree (s : Order.aronszajnIntSubtree.{u}) :
    Order.treeHeight (Order.isAronszajnTree_aronszajnIntSubtree.isSetTheoreticTree) s =
      Ordinal.typein LT.lt s.1.len := by
  let hT := Order.isAronszajnTree_aronszajnIntSubtree.isSetTheoreticTree
  rw [Order.treeHeight_eq_type]
  have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hT s
  have hwt : IsWellOrder (Set.Iio s.1.len) LT.lt := inferInstance
  let e := predOrderIsoIio_aronszajnIntSubtree s
  let hri : @RelIso (Set.Iio s) (Set.Iio s.1.len) (fun x y ↦ x.1 < y.1) LT.lt :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
  exact ((@Ordinal.type_eq (Set.Iio s) (Set.Iio s.1.len) _ _ hws hwt).mpr ⟨hri⟩).trans
    (Ordinal.type_Iio_lt s.1.len)

private lemma countable_le_len_aronszajnIntSubtree (γ : Omega1Idx.{u}) :
    {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ}.Countable := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  let hT := Order.isAronszajnTree_aronszajnIntSubtree.isSetTheoreticTree
  let β : Ordinal.{u} := Ordinal.typein LT.lt (Order.succ γ)
  have hβ : β < (ω₁ : Ordinal.{u}) := by
    simpa [β, Cardinal.ord_aleph] using Ordinal.typein_lt_self (Order.succ γ)
  have hcnt := TauCeti.countable_preimage_Iio_of_lt_omega_one hβ
    (fun o ho ↦ Order.isAronszajnTree_aronszajnIntSubtree.countable_treeLevel (ho.trans hβ))
  refine hcnt.mono fun s hs ↦ ?_
  change Order.treeHeight hT s < β
  rw [treeHeight_aronszajnIntSubtree s,
    (Ordinal.typein (α := Omega1Idx.{u}) LT.lt).lt_iff_lt]
  exact Order.lt_succ_of_le hs

private lemma countable_eq_len_aronszajnIntSubtree (γ : Omega1Idx.{u}) :
    {s : Order.aronszajnIntSubtree.{u} | s.1.len = γ}.Countable :=
  (countable_le_len_aronszajnIntSubtree γ).mono fun _ h ↦ h.le

private def shiftInt (z : ℤ) : ℤ := if 0 ≤ z then z + 1 else z

private lemma shiftInt_strictMono : StrictMono shiftInt := by
  intro a b hab
  simp only [shiftInt]
  split_ifs <;> omega

private lemma shiftInt_ne_zero (z : ℤ) : shiftInt z ≠ 0 := by
  simp only [shiftInt]
  split_ifs <;> omega

private noncomputable def padSeq (s : EndExtensionTree Omega1Idx.{u} ℤ) (i : Omega1Idx.{u}) : ℤ :=
  if h : i < s.len then shiftInt (s.val ⟨i, h⟩) else 0

private lemma padSeq_of_lt {s : EndExtensionTree Omega1Idx.{u} ℤ} {i : Omega1Idx.{u}}
    (hi : i < s.len) : padSeq s i = shiftInt (s.val ⟨i, hi⟩) := by
  simp [padSeq, hi]

private lemma padSeq_of_not_lt {s : EndExtensionTree Omega1Idx.{u} ℤ} {i : Omega1Idx.{u}}
    (hi : ¬ i < s.len) : padSeq s i = 0 := by
  simp [padSeq, hi]

private lemma padSeq_ne_zero_iff {s : EndExtensionTree Omega1Idx.{u} ℤ} {i : Omega1Idx.{u}} :
    padSeq s i ≠ 0 ↔ i < s.len := by
  by_cases h : i < s.len
  · simp [padSeq_of_lt h, shiftInt_ne_zero, h]
  · simp [padSeq_of_not_lt h, h]

private lemma padSeq_eq_of_le {s t : EndExtensionTree Omega1Idx.{u} ℤ} (h : s ≤ t)
    {i : Omega1Idx.{u}} (hi : i < s.len) : padSeq s i = padSeq t i := by
  rw [padSeq_of_lt hi, padSeq_of_lt (hi.trans_le h.1), EndExtensionTree.val_eq_of_le h hi]

private lemma padSeq_injective : Function.Injective (padSeq : _ → Omega1Idx.{u} → ℤ) := by
  intro s t hst
  have hlen : s.len = t.len := by
    apply le_antisymm
    · refine le_of_not_gt fun hlt ↦ ?_
      have hne : padSeq s t.len ≠ 0 := padSeq_ne_zero_iff.mpr hlt
      rw [hst] at hne
      exact hne (padSeq_of_not_lt (lt_irrefl t.len))
    · refine le_of_not_gt fun hlt ↦ ?_
      have hne : padSeq t s.len ≠ 0 := padSeq_ne_zero_iff.mpr hlt
      rw [← hst] at hne
      exact hne (padSeq_of_not_lt (lt_irrefl s.len))
  refine EndExtensionTree.ext hlen fun i hi ↦ ?_
  have hEq : padSeq s i = padSeq t i := congrFun hst i
  rw [padSeq_of_lt hi, padSeq_of_lt (hlen ▸ hi)] at hEq
  exact shiftInt_strictMono.injective hEq

private def lexTreeLt (s t : EndExtensionTree Omega1Idx.{u} ℤ) : Prop :=
  ∃ δ : Omega1Idx.{u}, (∀ j < δ, padSeq s j = padSeq t j) ∧ padSeq s δ < padSeq t δ

private lemma lexTreeLt_irrefl (s : EndExtensionTree Omega1Idx.{u} ℤ) : ¬ lexTreeLt s s :=
  fun ⟨_, _, h⟩ ↦ lt_irrefl _ h

private lemma lexTreeLt_trans {s t u : EndExtensionTree Omega1Idx.{u} ℤ}
    (hst : lexTreeLt s t) (htu : lexTreeLt t u) : lexTreeLt s u := by
  rcases hst with ⟨d₁, ha₁, hlt₁⟩
  rcases htu with ⟨d₂, ha₂, hlt₂⟩
  rcases lt_trichotomy d₁ d₂ with h12 | rfl | h21
  · exact ⟨d₁, fun j hj ↦ (ha₁ j hj).trans (ha₂ j (hj.trans h12)), hlt₁.trans_eq (ha₂ d₁ h12)⟩
  · exact ⟨d₁, fun j hj ↦ (ha₁ j hj).trans (ha₂ j hj), hlt₁.trans hlt₂⟩
  · exact ⟨d₂, fun j hj ↦ (ha₁ j (hj.trans h21)).trans (ha₂ j hj), (ha₁ d₂ h21).trans_lt hlt₂⟩

private lemma lexTreeLt_trichotomous (s t : EndExtensionTree Omega1Idx.{u} ℤ) :
    lexTreeLt s t ∨ s = t ∨ lexTreeLt t s := by
  by_cases hst : s = t
  · exact .inr (.inl hst)
  · have hne : {i : Omega1Idx.{u} | padSeq s i ≠ padSeq t i}.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      refine hst (padSeq_injective (funext fun i ↦ by_contra fun h ↦ ?_))
      have : i ∈ ({j : Omega1Idx.{u} | padSeq s j ≠ padSeq t j} : Set Omega1Idx.{u}) := h
      rw [hem] at this; exact this
    let δ := WellFounded.min wellFounded_lt {i : Omega1Idx.{u} | padSeq s i ≠ padSeq t i} hne
    have hδ : padSeq s δ ≠ padSeq t δ := WellFounded.min_mem wellFounded_lt _ hne
    have hagree : ∀ j < δ, padSeq s j = padSeq t j := fun j hj ↦ by_contra fun hne' ↦
      WellFounded.not_lt_min wellFounded_lt _ (by exact hne') hj
    rcases lt_or_gt_of_ne hδ with hlt | hgt
    · exact .inl ⟨δ, hagree, hlt⟩
    · exact .inr (.inr ⟨δ, fun j hj ↦ (hagree j hj).symm, hgt⟩)

/-- Lexicographically ordered `Order.aronszajnIntSubtree`, giving a ZFC Aronszajn line without
separable nonempty open intervals. -/
structure AronszajnIntLine : Type u where
  /-- The underlying sequence in `Order.aronszajnIntSubtree`. -/
  toTree : Order.aronszajnIntSubtree.{u}

namespace AronszajnIntLine

@[ext]
theorem ext {a b : AronszajnIntLine.{u}} (h : a.toTree = b.toTree) : a = b := by
  cases a; cases b; congr

@[simp]
theorem toTree_mk (t : Order.aronszajnIntSubtree.{u}) : (mk t).toTree = t := rfl

noncomputable instance instLinearOrder : LinearOrder AronszajnIntLine.{u} where
  le a b :=
    a = b ∨
      let pad : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ →
          (Cardinal.aleph.{u} 1).ord.ToType → ℤ := fun s i ↦
        if h : i < s.len then (if 0 ≤ s.val ⟨i, h⟩ then s.val ⟨i, h⟩ + 1 else s.val ⟨i, h⟩) else 0
      ∃ δ : (Cardinal.aleph.{u} 1).ord.ToType,
        (∀ j < δ, pad a.toTree.1 j = pad b.toTree.1 j) ∧ pad a.toTree.1 δ < pad b.toTree.1 δ
  lt a b :=
    let pad : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℤ →
        (Cardinal.aleph.{u} 1).ord.ToType → ℤ := fun s i ↦
      if h : i < s.len then (if 0 ≤ s.val ⟨i, h⟩ then s.val ⟨i, h⟩ + 1 else s.val ⟨i, h⟩) else 0
    ∃ δ : (Cardinal.aleph.{u} 1).ord.ToType,
      (∀ j < δ, pad a.toTree.1 j = pad b.toTree.1 j) ∧ pad a.toTree.1 δ < pad b.toTree.1 δ
  le_refl _ := .inl rfl
  le_trans _ _ _ hab hbc := by
    exact hab.elim (fun h ↦ h ▸ hbc) fun hab ↦
      hbc.elim (fun h ↦ h ▸ .inr hab) fun hbc ↦ .inr (lexTreeLt_trans hab hbc)
  lt_iff_le_not_ge _ _ := by
    exact ⟨fun h ↦ ⟨.inr h, fun hba ↦ hba.elim (fun he ↦ lexTreeLt_irrefl _ (he ▸ h))
        fun hba ↦ lexTreeLt_irrefl _ (lexTreeLt_trans h hba)⟩,
      fun ⟨hle, hnot⟩ ↦ hle.elim (fun he ↦ (hnot (.inl he.symm)).elim) id⟩
  le_antisymm _ _ hab hba := by
    exact hab.elim id fun hab ↦ hba.elim (fun h ↦ h.symm)
      fun hba ↦ (lexTreeLt_irrefl _ (lexTreeLt_trans hab hba)).elim
  le_total a b := by
    exact (lexTreeLt_trichotomous a.toTree.1 b.toTree.1).elim (fun h ↦ .inl (.inr h))
      fun h ↦ h.elim (fun he ↦ .inl (.inl (ext (Subtype.ext he)))) fun h ↦ .inr (.inr h)
  toDecidableLE := Classical.decRel _

private lemma lt_iff_lex {a b : AronszajnIntLine.{u}} :
    a < b ↔ lexTreeLt a.toTree.1 b.toTree.1 := Iff.rfl

private lemma lt_of_le_of_lt_len {a v b w : AronszajnIntLine.{u}}
    {δ₁ δ₂ : Omega1Idx.{u}}
    (h1 : δ₁ < v.toTree.1.len) (h1a : ∀ j < δ₁, padSeq a.toTree.1 j = padSeq v.toTree.1 j)
    (h1lt : padSeq a.toTree.1 δ₁ < padSeq v.toTree.1 δ₁)
    (h2 : δ₂ < v.toTree.1.len) (h2b : ∀ j < δ₂, padSeq v.toTree.1 j = padSeq b.toTree.1 j)
    (h2lt : padSeq v.toTree.1 δ₂ < padSeq b.toTree.1 δ₂)
    (hvw : v.toTree.1 ≤ w.toTree.1) : a < w ∧ w < b := by
  refine ⟨lt_iff_lex.mpr ⟨δ₁, fun j hj ↦ (h1a j hj).trans (padSeq_eq_of_le hvw (hj.trans h1)),
      h1lt.trans_eq (padSeq_eq_of_le hvw h1)⟩,
    lt_iff_lex.mpr ⟨δ₂, fun j hj ↦ (padSeq_eq_of_le hvw (hj.trans h2)).symm.trans (h2b j hj),
      (padSeq_eq_of_le hvw h2).symm.trans_lt h2lt⟩⟩

private lemma exists_cone_between {a b : AronszajnIntLine.{u}} (hab : a < b) :
    ∃ v : AronszajnIntLine.{u}, ∃ δ₁ δ₂ : Omega1Idx.{u},
      δ₁ < v.toTree.1.len ∧ (∀ j < δ₁, padSeq a.toTree.1 j = padSeq v.toTree.1 j) ∧
        padSeq a.toTree.1 δ₁ < padSeq v.toTree.1 δ₁ ∧
      δ₂ < v.toTree.1.len ∧ (∀ j < δ₂, padSeq v.toTree.1 j = padSeq b.toTree.1 j) ∧
        padSeq v.toTree.1 δ₂ < padSeq b.toTree.1 δ₂ := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  rcases lt_iff_lex.mp hab with ⟨δ, ha_agree, ha_lt⟩
  by_cases hδa : δ < a.toTree.1.len
  · let v : AronszajnIntLine.{u} :=
      ⟨⟨a.toTree.1.snoc 1, Order.snoc_mem_aronszajnIntSubtree a.toTree.2 1⟩⟩
    have hsv : a.toTree.1 ≤ v.toTree.1 := EndExtensionTree.le_snoc _ _
    have hδv : δ < v.toTree.1.len := hδa.trans (Order.lt_succ a.toTree.1.len)
    refine ⟨v, a.toTree.1.len, δ, Order.lt_succ a.toTree.1.len,
      fun j hj ↦ padSeq_eq_of_le hsv hj, ?_,
      hδv, fun j hj ↦ (padSeq_eq_of_le hsv (hj.trans hδa)).symm.trans (ha_agree j hj),
      (padSeq_eq_of_le hsv hδa).symm.trans_lt ha_lt⟩
    rw [padSeq_of_not_lt (lt_irrefl _), padSeq_of_lt (Order.lt_succ a.toTree.1.len),
      EndExtensionTree.snoc_val_self]
    norm_num [shiftInt]
  · have hδb : δ < b.toTree.1.len := by
      by_contra hnb
      rw [padSeq_of_not_lt hδa, padSeq_of_not_lt hnb] at ha_lt
      exact lt_irrefl 0 ha_lt
    have hal : a.toTree.1.len = δ := by
      refine le_antisymm (le_of_not_gt hδa) (le_of_not_gt fun hlt ↦ ?_)
      have h0 : padSeq a.toTree.1 a.toTree.1.len = 0 := padSeq_of_not_lt (lt_irrefl _)
      rw [ha_agree a.toTree.1.len hlt] at h0
      exact padSeq_ne_zero_iff.mpr (hlt.trans hδb) h0
    let s := b.toTree.1.restrict (Order.succ δ) (Order.succ_le_of_lt hδb)
    have hs_mem : s ∈ Order.aronszajnIntSubtree.{u} :=
      Order.restrict_mem_aronszajnIntSubtree b.toTree.2 (Order.succ_le_of_lt hδb)
    let m : ℤ := if h : Order.succ δ < b.toTree.1.len then
      b.toTree.1.val ⟨Order.succ δ, h⟩ - 1 else -1
    let v : AronszajnIntLine.{u} := ⟨⟨s.snoc m, Order.snoc_mem_aronszajnIntSubtree hs_mem m⟩⟩
    have hsv : s ≤ v.toTree.1 := EndExtensionTree.le_snoc s m
    have hδv : δ < v.toTree.1.len := (Order.lt_succ δ).trans (Order.lt_succ (Order.succ δ))
    have hsδv : Order.succ δ < v.toTree.1.len := Order.lt_succ (Order.succ δ)
    refine ⟨v, δ, Order.succ δ, hδv, fun j hj ↦ ?_, ?_, hsδv, fun j hj ↦ ?_, ?_⟩
    · have hsj : j < s.len := hj.trans (Order.lt_succ δ)
      have h1 : padSeq a.toTree.1 j = padSeq b.toTree.1 j := ha_agree j hj
      have h2 : padSeq s j = padSeq b.toTree.1 j :=
        padSeq_eq_of_le (EndExtensionTree.restrict_le _ _ _) hsj
      exact h1.trans (h2.symm.trans (padSeq_eq_of_le hsv hsj))
    · rw [padSeq_of_not_lt (hal ▸ lt_irrefl _)]
      have hpad : padSeq v.toTree.1 δ = padSeq b.toTree.1 δ := by
        rw [← padSeq_eq_of_le hsv (Order.lt_succ δ)]
        exact padSeq_eq_of_le (EndExtensionTree.restrict_le _ _ _) (Order.lt_succ δ)
      rw [hpad, padSeq_of_lt hδb]
      have hb_pos : 0 ≤ b.toTree.1.val ⟨δ, hδb⟩ := by
        by_contra hneg; push Not at hneg
        have hlt0 : shiftInt (b.toTree.1.val ⟨δ, hδb⟩) < 0 := by
          simp only [shiftInt, hneg.not_ge, ↓reduceIte]; exact hneg
        rw [← padSeq_of_lt hδb, ← padSeq_of_not_lt hδa] at hlt0
        exact lt_asymm ha_lt hlt0
      simp only [shiftInt, hb_pos, ↓reduceIte]; omega
    · rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hj) with heq | hlt
      · rw [heq, ← padSeq_eq_of_le hsv (Order.lt_succ δ)]
        exact padSeq_eq_of_le (EndExtensionTree.restrict_le _ _ _) (Order.lt_succ δ)
      · have hsj : j < s.len := hlt.trans (Order.lt_succ δ)
        rw [← padSeq_eq_of_le hsv hsj]
        exact padSeq_eq_of_le (EndExtensionTree.restrict_le _ _ _) hsj
    · rw [padSeq_of_lt hsδv]
      have hval : v.toTree.1.val ⟨Order.succ δ, hsδv⟩ = m := by
        change (s.snoc m).val ⟨s.len, Order.lt_succ s.len⟩ = m
        exact EndExtensionTree.snoc_val_self s m
      rw [hval]
      by_cases hsucc : Order.succ δ < b.toTree.1.len
      · rw [padSeq_of_lt hsucc]
        simp only [m, hsucc, ↓reduceDIte]
        exact shiftInt_strictMono (sub_one_lt _)
      · rw [padSeq_of_not_lt hsucc]
        simp only [m, hsucc, ↓reduceDIte]
        simp [shiftInt]

instance instDenselyOrdered : DenselyOrdered AronszajnIntLine.{u} :=
  ⟨fun _ _ hab ↦ by
    obtain ⟨v, _, _, h1, h1a, h1lt, h2, h2b, h2lt⟩ := exists_cone_between hab
    have hboth := lt_of_le_of_lt_len h1 h1a h1lt h2 h2b h2lt le_rfl
    exact ⟨v, hboth.1, hboth.2⟩⟩

instance instNoMinOrder : NoMinOrder AronszajnIntLine.{u} := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  refine ⟨fun a ↦ ⟨⟨⟨a.toTree.1.snoc (-1), Order.snoc_mem_aronszajnIntSubtree a.toTree.2 _⟩⟩, ?_⟩⟩
  refine lt_iff_lex.mpr ⟨a.toTree.1.len,
    fun j hj ↦ (padSeq_eq_of_le (EndExtensionTree.le_snoc _ _) hj).symm, ?_⟩
  rw [padSeq_of_lt (Order.lt_succ a.toTree.1.len), EndExtensionTree.snoc_val_self,
    padSeq_of_not_lt (lt_irrefl _)]
  simp [shiftInt]

instance instNoMaxOrder : NoMaxOrder AronszajnIntLine.{u} := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  refine ⟨fun a ↦ ⟨⟨⟨a.toTree.1.snoc 1, Order.snoc_mem_aronszajnIntSubtree a.toTree.2 _⟩⟩, ?_⟩⟩
  refine lt_iff_lex.mpr ⟨a.toTree.1.len,
    fun j hj ↦ padSeq_eq_of_le (EndExtensionTree.le_snoc _ _) hj, ?_⟩
  rw [padSeq_of_not_lt (lt_irrefl _), padSeq_of_lt (Order.lt_succ a.toTree.1.len),
    EndExtensionTree.snoc_val_self]
  simp [shiftInt]

noncomputable instance instNonempty : Nonempty AronszajnIntLine.{u} := by
  have : Uncountable Order.aronszajnIntSubtree.{u} :=
    Order.isAronszajnTree_aronszajnIntSubtree.uncountable
  exact ⟨⟨Classical.arbitrary _⟩⟩

instance instNontrivial : Nontrivial AronszajnIntLine.{u} := by
  obtain ⟨a⟩ := (inferInstance : Nonempty AronszajnIntLine.{u})
  obtain ⟨b, hab⟩ := exists_gt a
  exact ⟨a, b, hab.ne⟩

noncomputable instance instTopologicalSpace : TopologicalSpace AronszajnIntLine.{u} :=
  Preorder.topology AronszajnIntLine.{u}

instance instOrderTopology : OrderTopology AronszajnIntLine.{u} := ⟨rfl⟩

private lemma le_of_between_snoc {t w : EndExtensionTree Omega1Idx.{u} ℤ}
    (h1 : lexTreeLt (t.snoc (-1)) w) (h2 : lexTreeLt w (t.snoc 1)) : t ≤ w := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  by_contra hnt
  by_cases hwt : w ≤ t
  · rcases eq_or_lt_of_le hwt with rfl | hlt
    · exact (hnt le_rfl).elim
    · have hlen : w.len < t.len := EndExtensionTree.len_lt_of_lt hlt
      have hst1 : ∀ j < w.len, padSeq (t.snoc 1) j = padSeq w j := fun j hj ↦ by
        rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t 1) (hj.trans hlen)]
        exact (padSeq_eq_of_le hlt.le hj).symm
      have hstm1 : ∀ j < w.len, padSeq w j = padSeq (t.snoc (-1)) j := fun j hj ↦ by
        rw [padSeq_eq_of_le hlt.le hj]
        exact padSeq_eq_of_le (EndExtensionTree.le_snoc t (-1)) (hj.trans hlen)
      have hval_ne : padSeq t w.len ≠ 0 := padSeq_ne_zero_iff.mpr hlen
      rcases lt_or_gt_of_ne hval_ne with hneg | hpos
      · have hlt' : lexTreeLt (t.snoc 1) w := by
          refine ⟨w.len, hst1, ?_⟩
          rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t 1) hlen, padSeq_of_not_lt (lt_irrefl _)]
          exact hneg
        exact lexTreeLt_irrefl _ (lexTreeLt_trans h2 hlt')
      · have hlt' : lexTreeLt w (t.snoc (-1)) := by
          refine ⟨w.len, hstm1, ?_⟩
          rw [padSeq_of_not_lt (lt_irrefl _),
            ← padSeq_eq_of_le (EndExtensionTree.le_snoc t (-1)) hlen]
          exact hpos
        exact lexTreeLt_irrefl _ (lexTreeLt_trans hlt' h1)
  · have hinc : Order.IsTreeIncompatible t w := ⟨hnt, hwt⟩
    obtain ⟨γ, hγt, hγw, hdiff, hagree, _⟩ :=
      EndExtensionTree.exists_min_diff_of_isTreeIncompatible hinc
    have hdiff' : padSeq t γ ≠ padSeq w γ := by
      rw [padSeq_of_lt hγt, padSeq_of_lt hγw]
      exact fun h ↦ hdiff (shiftInt_strictMono.injective h)
    rcases lt_or_gt_of_ne hdiff' with htw_lt | hwt_lt
    · have hlt' : lexTreeLt (t.snoc 1) w := by
        refine ⟨γ, fun j hj ↦ ?_, ?_⟩
        · rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t 1) (hj.trans hγt),
            padSeq_of_lt (hj.trans hγt), padSeq_of_lt (hj.trans hγw), hagree j hj]
        · rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t 1) hγt]
          exact htw_lt
      exact lexTreeLt_irrefl _ (lexTreeLt_trans h2 hlt')
    · have hlt' : lexTreeLt w (t.snoc (-1)) := by
        refine ⟨γ, fun j hj ↦ ?_, ?_⟩
        · rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t (-1)) (hj.trans hγt),
            padSeq_of_lt (hj.trans hγt), padSeq_of_lt (hj.trans hγw), hagree j hj]
        · rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t (-1)) hγt]
          exact hwt_lt
      exact lexTreeLt_irrefl _ (lexTreeLt_trans hlt' h1)

private lemma exists_snoc_interval_disjoint_countable {a b : AronszajnIntLine.{u}} (hab : a < b)
    (C : Set AronszajnIntLine.{u}) (hC : C.Countable) :
    ∃ (t : Order.aronszajnIntSubtree.{u}) (tl tr : AronszajnIntLine.{u}),
      tl.toTree.1 = t.1.snoc (-1) ∧ tr.toTree.1 = t.1.snoc 1 ∧
      tl < tr ∧ a < tl ∧ tr < b ∧ Set.Ioo tl tr ⊆ Cᶜ := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  obtain ⟨v, δ₁, δ₂, h1, h1a, h1lt, h2, h2b, h2lt⟩ := exists_cone_between hab
  let S : Set Omega1Idx.{u} :=
    {v.toTree.1.len} ∪ ((fun c : AronszajnIntLine.{u} ↦ c.toTree.1.len) '' C)
  have hSc : S.Countable := (Set.countable_singleton _).union (hC.image _)
  obtain ⟨β, hβ⟩ := exists_gt_forall_of_countable S hSc
  have hv_lt : v.toTree.1.len < β := hβ _ (.inl rfl)
  obtain ⟨t_val, ht_mem, ht_len, hvt, _⟩ :=
    Order.exists_extend_aronszajnIntSubtree v.toTree.2 hv_lt ∅
  let t : Order.aronszajnIntSubtree.{u} := ⟨t_val, ht_mem⟩
  let tl : AronszajnIntLine.{u} := ⟨⟨t.1.snoc (-1), Order.snoc_mem_aronszajnIntSubtree t.2 (-1)⟩⟩
  let tr : AronszajnIntLine.{u} := ⟨⟨t.1.snoc 1, Order.snoc_mem_aronszajnIntSubtree t.2 1⟩⟩
  have htl_lt_tr : tl < tr := by
    refine lt_iff_lex.mpr ⟨t.1.len, fun j hj ↦ ?_, ?_⟩
    · change padSeq (t.1.snoc (-1)) j = padSeq (t.1.snoc 1) j
      rw [← padSeq_eq_of_le (EndExtensionTree.le_snoc t.1 (-1)) hj,
        ← padSeq_eq_of_le (EndExtensionTree.le_snoc t.1 1) hj]
    · change padSeq (t.1.snoc (-1)) t.1.len < padSeq (t.1.snoc 1) t.1.len
      rw [padSeq_of_lt (Order.lt_succ t.1.len), padSeq_of_lt (Order.lt_succ t.1.len),
        EndExtensionTree.snoc_val_self, EndExtensionTree.snoc_val_self]
      norm_num [shiftInt]
  have hvt' : v.toTree.1 ≤ t.1 := hvt
  have htl_in := lt_of_le_of_lt_len (w := tl) h1 h1a h1lt h2 h2b h2lt
    (hvt'.trans (EndExtensionTree.le_snoc t.1 (-1)))
  have htr_in := lt_of_le_of_lt_len (w := tr) h1 h1a h1lt h2 h2b h2lt
    (hvt'.trans (EndExtensionTree.le_snoc t.1 1))
  refine ⟨t, tl, tr, rfl, rfl, htl_lt_tr, htl_in.1, htr_in.2, fun w hw hwC ↦ ?_⟩
  have htw : t.1 ≤ w.toTree.1 := le_of_between_snoc (lt_iff_lex.mp hw.1) (lt_iff_lex.mp hw.2)
  have hltβ : w.toTree.1.len < β := hβ _ (.inr ⟨w, hwC, rfl⟩)
  exact hltβ.not_ge (ht_len.symm ▸ htw.1)

/-- Cardinality of `TopologicalSpace.AronszajnIntLine` is $\aleph_1$. -/
theorem mk_aronszajnIntLine : #AronszajnIntLine.{u} = Cardinal.aleph 1 := by
  let e : AronszajnIntLine.{u} ≃ Order.aronszajnIntSubtree.{u} :=
    ⟨AronszajnIntLine.toTree, AronszajnIntLine.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  exact (Cardinal.mk_congr e).trans Order.isAronszajnTree_aronszajnIntSubtree.mk_eq_aleph_one

/-- No nonempty open interval in `TopologicalSpace.AronszajnIntLine` is separable. -/
theorem not_separableSpace_Ioo_aronszajnIntLine (a b : AronszajnIntLine.{u}) (hab : a < b) :
    ¬ SeparableSpace ↥(Set.Ioo a b) := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  intro ⟨D, hDc, hDd⟩
  let C : Set AronszajnIntLine.{u} := Subtype.val '' D
  have hCc : C.Countable := hDc.image _
  obtain ⟨t, tl, tr, htl_eq, htr_eq, htl_lt, hatl, htrb, hdisj⟩ :=
    exists_snoc_interval_disjoint_countable hab C hCc
  let t' : AronszajnIntLine.{u} := ⟨t⟩
  have htl_t : tl < t' := by
    refine lt_iff_lex.mpr ⟨t.1.len, fun j hj ↦ ?_, ?_⟩
    · rw [htl_eq]
      exact (padSeq_eq_of_le (EndExtensionTree.le_snoc t.1 (-1)) hj).symm
    · rw [htl_eq, padSeq_of_lt (Order.lt_succ t.1.len), EndExtensionTree.snoc_val_self,
        padSeq_of_not_lt (lt_irrefl _)]
      simp [shiftInt]
  have ht_tr : t' < tr := by
    refine lt_iff_lex.mpr ⟨t.1.len, fun j hj ↦ ?_, ?_⟩
    · rw [htr_eq]
      exact padSeq_eq_of_le (EndExtensionTree.le_snoc t.1 1) hj
    · rw [htr_eq, padSeq_of_not_lt (lt_irrefl _), padSeq_of_lt (Order.lt_succ t.1.len),
        EndExtensionTree.snoc_val_self]
      simp [shiftInt]
  let U : Set ↥(Set.Ioo a b) := Subtype.val ⁻¹' Set.Ioo tl tr
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hUne : U.Nonempty := ⟨⟨t', hatl.trans htl_t, ht_tr.trans htrb⟩, htl_t, ht_tr⟩
  obtain ⟨⟨d, hdI⟩, hdU, hdD⟩ := hDd.inter_open_nonempty U hUo hUne
  exact hdisj hdU ⟨⟨d, hdI⟩, hdD, rfl⟩

private lemma monotone_eventually_const_omega1 {ξ₀ : Omega1Idx.{u}}
    (g : Omega1Idx.{u} → ℤ) (hmono : ∀ α β, ξ₀ ≤ α → α ≤ β → g α ≤ g β) :
    ∃ ξ ≥ ξ₀, ∀ α ≥ ξ, g α = g ξ := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ ξ ≥ ξ₀, ∃ α ≥ ξ, g ξ < g α := fun ξ hξ ↦ by
    obtain ⟨α, hξα, hne⟩ := hnot ξ hξ
    exact ⟨α, hξα, lt_of_le_of_ne (hmono ξ α hξ hξα) hne.symm⟩
  let u : ℕ → {x : Omega1Idx.{u} // ξ₀ ≤ x} :=
    Nat.rec ⟨ξ₀, le_rfl⟩ fun _ prev ↦
      let hEx := hstep prev.1 prev.2
      ⟨hEx.choose, prev.2.trans hEx.choose_spec.1⟩
  have hu_le : ∀ n : ℕ, (u n).1 ≤ (u (n + 1)).1 := fun n ↦
    (hstep (u n).1 (u n).2).choose_spec.1
  have hu_lt : ∀ n : ℕ, g (u n).1 < g (u (n + 1)).1 := fun n ↦
    (hstep (u n).1 (u n).2).choose_spec.2
  have hu_add : ∀ n : ℕ, g (u 0).1 + n ≤ g (u n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt := hu_lt n
      push_cast
      omega
  obtain ⟨δ, hδ⟩ := exists_gt_forall_of_countable (Set.range (fun n ↦ (u n).1))
    (Set.countable_range _)
  have huδ : ∀ n : ℕ, g (u n).1 ≤ g δ := fun n ↦
    hmono (u n).1 δ (u n).2 (hδ _ ⟨n, rfl⟩).le
  let n : ℕ := Int.toNat (g δ - g (u 0).1 + 1)
  have hn1 := hu_add n
  have hn2 := huδ n
  omega

private lemma aronszajnIntLine_isEmpty_omega1_gen (f : Omega1Idx.{u} → AronszajnIntLine.{u})
    (hf_inj : Function.Injective f)
    (hf_mono : (∀ a b, a ≤ b → f a ≤ f b) ∨ (∀ a b, a ≤ b → f b ≤ f a)) : False := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  have hstab : ∀ γ : Omega1Idx.{u}, ∃ ξ : Omega1Idx.{u},
      ∀ α β, ξ ≤ α → ξ ≤ β → ∀ i ≤ γ,
        i < (f α).toTree.1.len ∧ padSeq (f α).toTree.1 i = padSeq (f β).toTree.1 i := by
    refine fun γ ↦ WellFounded.induction (C := fun γ ↦ ∃ ξ : Omega1Idx.{u},
      ∀ α β, ξ ≤ α → ξ ≤ β → ∀ i ≤ γ,
        i < (f α).toTree.1.len ∧ padSeq (f α).toTree.1 i = padSeq (f β).toTree.1 i)
      wellFounded_lt γ fun γ ih ↦ ?_
    choose ξf hξf using fun δ : Set.Iio γ ↦ ih δ.1 (Set.mem_Iio.mp δ.2)
    have : Countable (Set.Iio γ) := countable_Iio_omega1Idx γ
    obtain ⟨ξ₀, hξ₀⟩ := exists_gt_forall_of_countable (Set.range ξf) (Set.countable_range _)
    have hagree_below : ∀ α β, ξ₀ ≤ α → ξ₀ ≤ β → ∀ i < γ,
        i < (f α).toTree.1.len ∧ padSeq (f α).toTree.1 i = padSeq (f β).toTree.1 i := by
      intro α β hα hβ i hi
      have hξi : ξf ⟨i, hi⟩ ≤ ξ₀ := (hξ₀ _ ⟨⟨i, hi⟩, rfl⟩).le
      exact hξf ⟨i, hi⟩ α β (hξi.trans hα) (hξi.trans hβ) i le_rfl
    have hcoord : ∃ ξ ≥ ξ₀, ∀ α ≥ ξ,
        padSeq (f α).toTree.1 γ = padSeq (f ξ).toTree.1 γ := by
      rcases hf_mono with hinc | hdec
      · refine monotone_eventually_const_omega1 (fun α ↦ padSeq (f α).toTree.1 γ)
          fun α β hα hαβ ↦ ?_
        rcases eq_or_lt_of_le (hinc α β hαβ) with heq | hlt
        · exact heq ▸ le_rfl
        · rcases lt_iff_lex.mp hlt with ⟨d, hd_agree, hd_lt⟩
          have hγd : γ ≤ d := le_of_not_gt fun hdγ ↦
            hd_lt.ne (hagree_below α β hα (hα.trans hαβ) d hdγ).2
          rcases eq_or_lt_of_le hγd with rfl | hlt'
          · exact hd_lt.le
          · exact (hd_agree γ hlt').le
      · obtain ⟨ξ, hξ, heq⟩ := monotone_eventually_const_omega1
          (fun α ↦ -padSeq (f α).toTree.1 γ) fun α β hα hαβ ↦ by
          rw [neg_le_neg_iff]
          rcases eq_or_lt_of_le (hdec α β hαβ) with heq | hlt
          · exact heq ▸ le_rfl
          · rcases lt_iff_lex.mp hlt with ⟨d, hd_agree, hd_lt⟩
            have hγd : γ ≤ d := le_of_not_gt fun hdγ ↦
              hd_lt.ne (hagree_below β α (hα.trans hαβ) hα d hdγ).2
            rcases eq_or_lt_of_le hγd with rfl | hlt'
            · exact hd_lt.le
            · exact (hd_agree γ hlt').le
        exact ⟨ξ, hξ, fun α hα ↦ neg_inj.mp (heq α hα)⟩
    obtain ⟨ξ, hξ0, hξ_const⟩ := hcoord
    have hγ_len_ξ : γ < (f ξ).toTree.1.len := by
      by_contra hnot
      have hsub : ∀ α : Set.Ici ξ, (f α.1).toTree.1.len ≤ γ := fun α ↦ by
        by_contra hgt; push Not at hgt
        have hne := padSeq_ne_zero_iff.mpr hgt
        rw [hξ_const α.1 α.2] at hne
        exact hne (padSeq_of_not_lt hnot)
      let g : Set.Ici ξ → {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ} :=
        fun α ↦ ⟨(f α.1).toTree, hsub α⟩
      have hg_inj : Function.Injective g := fun α β h ↦
        Subtype.ext (hf_inj (AronszajnIntLine.ext (Subtype.mk.inj h)))
      have : Countable {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ} :=
        (countable_le_len_aronszajnIntSubtree γ).to_subtype
      have : Countable (Set.Ici ξ) := hg_inj.countable
      have hIci_cnt : (Set.Ici ξ).Countable := Set.countable_coe_iff.mp this
      have hIio_cnt : (Set.Iio ξ).Countable :=
        Set.countable_coe_iff.mp (countable_Iio_omega1Idx ξ)
      have huniv : (Set.univ : Set Omega1Idx.{u}).Countable :=
        (hIio_cnt.union hIci_cnt).mono fun x _ ↦ lt_or_ge x ξ
      exact (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable)
        (Set.countable_univ_iff.mp huniv)
    refine ⟨ξ, fun α β hα hβ i hiγ ↦ ?_⟩
    rcases eq_or_lt_of_le hiγ with rfl | hlt
    · have hpad_α : padSeq (f α).toTree.1 i = padSeq (f ξ).toTree.1 i := hξ_const α hα
      have hpad_β : padSeq (f β).toTree.1 i = padSeq (f ξ).toTree.1 i := hξ_const β hβ
      have hiα : i < (f α).toTree.1.len := padSeq_ne_zero_iff.mp
        (hpad_α ▸ padSeq_ne_zero_iff.mpr hγ_len_ξ)
      exact ⟨hiα, hpad_α.trans hpad_β.symm⟩
    · exact hagree_below α β (hξ0.trans hα) (hξ0.trans hβ) i hlt
  choose ξ hξ using hstab
  let s : Omega1Idx.{u} → Order.aronszajnIntSubtree.{u} := fun γ ↦
    ⟨(f (ξ γ)).toTree.1.restrict (Order.succ γ)
      (Order.succ_le_of_lt (hξ γ (ξ γ) (ξ γ) le_rfl le_rfl γ le_rfl).1),
      Order.restrict_mem_aronszajnIntSubtree (f (ξ γ)).toTree.2 _⟩
  have hs_mono : StrictMono s := by
    intro δ γ hδγ
    change (s δ).1 < (s γ).1
    rw [EndExtensionTree.lt_iff]
    refine ⟨Order.succ_lt_succ hδγ, fun i hi ↦ ?_⟩
    have hiδ : i ≤ δ := Order.lt_succ_iff.mp hi
    have hiγ : i ≤ γ := hiδ.trans hδγ.le
    let α := max (ξ δ) (ξ γ)
    have h1 := (hξ δ (ξ δ) α le_rfl (le_max_left _ _) i hiδ).2
    have h2 := (hξ γ α (ξ γ) (le_max_right _ _) le_rfl i hiγ).2
    have hpad := h1.trans h2
    have hle1 : (s δ).1 ≤ (f (ξ δ)).toTree.1 := EndExtensionTree.restrict_le _ _
      (Order.succ_le_of_lt (hξ δ (ξ δ) (ξ δ) le_rfl le_rfl δ le_rfl).1)
    have hle2 : (s γ).1 ≤ (f (ξ γ)).toTree.1 := EndExtensionTree.restrict_le _ _
      (Order.succ_le_of_lt (hξ γ (ξ γ) (ξ γ) le_rfl le_rfl γ le_rfl).1)
    rw [EndExtensionTree.val_eq_of_le hle1 hi,
      EndExtensionTree.val_eq_of_le hle2 (hi.trans (Order.succ_lt_succ hδγ))]
    rw [padSeq_of_lt (hi.trans_le hle1.1),
      padSeq_of_lt ((hi.trans (Order.succ_lt_succ hδγ)).trans_le hle2.1)] at hpad
    exact shiftInt_strictMono.injective hpad
  have hchain : Order.IsTreeChain (Set.range s) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact (le_total a b).imp (hs_mono.monotone ·) (hs_mono.monotone ·)
  have hcnt : (Set.range s).Countable :=
    Order.isAronszajnTree_aronszajnIntSubtree.countable_of_isTreeChain hchain
  have : Countable (Set.range s) := hcnt.to_subtype
  have : Countable Omega1Idx.{u} :=
    Function.Injective.countable (f := Set.rangeFactorization s)
      fun a b h ↦ hs_mono.injective (congrArg Subtype.val h)
  exact (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable) this

private lemma not_mem_Ioo_of_eq_restrict {x₁ x₂ z : AronszajnIntLine.{u}} {β : Omega1Idx.{u}}
    (hx₁ : β ≤ x₁.toTree.1.len) (hx₂ : β ≤ x₂.toTree.1.len)
    (heq : x₁.toTree.1.restrict β hx₁ = x₂.toTree.1.restrict β hx₂)
    (hz : z.toTree.1.len < β) (h1 : x₁ < z) (h2 : z < x₂) : False := by
  obtain ⟨d, hagree, hdlt⟩ := lt_iff_lex.mp h1
  have hd_lt : d < β := by
    by_contra hnb
    have hbd : z.toTree.1.len < d := hz.trans_le (le_of_not_gt hnb)
    have h0 := (hagree z.toTree.1.len hbd).trans (padSeq_of_not_lt (lt_irrefl _))
    exact padSeq_ne_zero_iff.mpr (hz.trans_le hx₁) h0
  have heq_pad : ∀ j < β, padSeq x₁.toTree.1 j = padSeq x₂.toTree.1 j := fun j hj ↦ by
    rw [← padSeq_eq_of_le (EndExtensionTree.restrict_le x₁.toTree.1 β hx₁) hj, heq,
      padSeq_eq_of_le (EndExtensionTree.restrict_le x₂.toTree.1 β hx₂) hj]
  exact lt_asymm h2 (lt_iff_lex.mpr ⟨d,
    fun j hj ↦ (heq_pad j (hj.trans hd_lt)).symm.trans (hagree j hj),
    (heq_pad d hd_lt).symm.trans_lt hdlt⟩)

private lemma exists_three_lt_of_infinite {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Infinite) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨y, hy, hyx⟩ := (hS.sdiff (Set.finite_singleton x)).nonempty
  have hyx' : y ≠ x := fun h ↦ hyx (by simp [h])
  obtain ⟨z, hz, hzne⟩ := (hS.sdiff (Set.toFinite ({x, y} : Set α))).nonempty
  have hzx : z ≠ x := fun h ↦ hzne (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzne (by simp [h])
  have hsort : ∀ u v w : α, u ∈ S → v ∈ S → w ∈ S → u < v → u ≠ w → v ≠ w →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := fun u v w hu hv hw huv huw hvw ↦ by
    rcases lt_or_gt_of_ne huw with hwu | hwu
    · exact ⟨u, hu, (lt_or_gt_of_ne hvw).elim
        (fun hvw' ↦ ⟨v, hv, w, hw, huv, hvw'⟩) (fun hwv' ↦ ⟨w, hw, v, hv, hwu, hwv'⟩)⟩
    · exact ⟨w, hw, u, hu, v, hv, hwu, huv⟩
  rcases lt_or_gt_of_ne hyx' with hyx_lt | hxy_lt
  · exact hsort y x z hy hx hz hyx_lt hzy.symm hzx.symm
  · exact hsort x y z hx hy hz hxy_lt hzx.symm hzy.symm

private lemma not_exists_real_embedding_aronszajnIntLine :
    ∀ Y : Set AronszajnIntLine.{u}, Uncountable Y → IsEmpty (Y ↪o ℝ) := by
  intro Y hY
  refine ⟨fun g ↦ ?_⟩
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  obtain ⟨ℬ, hℬc, -, hℬb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hpick : ∀ B : {B ∈ ℬ | ∃ y : Y, g y ∈ B}, ∃ y : Y, g y ∈ B.1 := fun B ↦ B.2.2
  let C : Set AronszajnIntLine.{u} :=
    Set.range fun B : {B ∈ ℬ | ∃ y : Y, g y ∈ B} ↦ ((hpick B).choose : AronszajnIntLine.{u})
  have hℬsubc : ({B | B ∈ ℬ ∧ ∃ y : Y, g y ∈ B} : Set (Set ℝ)).Countable :=
    hℬc.mono fun _ h ↦ h.1
  have : Countable {B ∈ ℬ | ∃ y : Y, g y ∈ B} := hℬsubc.to_subtype
  have hCc : C.Countable := Set.countable_range _
  have hC_sep : ∀ y₁ y₂ y₃ : Y, y₁ < y₂ → y₂ < y₃ →
      ∃ c ∈ C, y₁.1 < c ∧ c < y₃.1 := by
    intro y₁ y₂ y₃ h12 h23
    have hg : g y₂ ∈ Set.Ioo (g y₁) (g y₃) := ⟨g.strictMono h12, g.strictMono h23⟩
    obtain ⟨B, hBℬ, hy2B, hBsub⟩ := hℬb.exists_subset_of_mem_open hg isOpen_Ioo
    let B' : {B ∈ ℬ | ∃ y : Y, g y ∈ B} := ⟨B, hBℬ, y₂, hy2B⟩
    let c := (hpick B').choose
    have hgc : g c ∈ Set.Ioo (g y₁) (g y₃) := hBsub (hpick B').choose_spec
    exact ⟨c.1, ⟨B', rfl⟩, g.strictMono.lt_iff_lt.mp hgc.1, g.strictMono.lt_iff_lt.mp hgc.2⟩
  obtain ⟨γ, hγ⟩ := exists_gt_forall_of_countable
    ((fun c : AronszajnIntLine.{u} ↦ c.toTree.1.len) '' C) (hCc.image _)
  let Yhi : Set AronszajnIntLine.{u} := {y ∈ Y | Order.succ γ ≤ y.toTree.1.len}
  have hYlo_cnt : {y ∈ Y | y.toTree.1.len ≤ γ}.Countable := by
    have : Countable {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ} :=
      (countable_le_len_aronszajnIntSubtree γ).to_subtype
    exact Set.countable_coe_iff.mp <| Function.Injective.countable
      (f := fun y : {y ∈ Y | y.toTree.1.len ≤ γ} ↦
        (⟨y.1.toTree, y.2.2⟩ : {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ}))
      fun a b h ↦ Subtype.ext (AronszajnIntLine.ext (congrArg Subtype.val h))
  have hYhi_unc : Uncountable Yhi := ⟨fun hcnt ↦ by
    have hYcnt : Y.Countable := (hYlo_cnt.union (Set.countable_coe_iff.mp hcnt)).mono fun y hy ↦ by
      rcases le_or_gt y.toTree.1.len γ with hle | hgt
      · exact .inl ⟨hy, hle⟩
      · exact .inr ⟨hy, Order.succ_le_of_lt hgt⟩
    exact (not_countable_iff.mpr hY) (Set.countable_coe_iff.mp hYcnt)⟩
  let r : Yhi → {s : Order.aronszajnIntSubtree.{u} | s.1.len = Order.succ γ} :=
    fun y ↦ ⟨⟨y.1.toTree.1.restrict (Order.succ γ) y.2.2,
      Order.restrict_mem_aronszajnIntSubtree y.1.toTree.2 y.2.2⟩, rfl⟩
  have hrcnt : Countable {s : Order.aronszajnIntSubtree.{u} | s.1.len = Order.succ γ} :=
    (countable_eq_len_aronszajnIntSubtree (Order.succ γ)).to_subtype
  have hnot_inj : ∃ s, (r ⁻¹' {s}).Infinite := by
    by_contra hfin; push Not at hfin
    have : ∀ s, (r ⁻¹' {s}).Countable := fun s ↦ (hfin s).countable
    have huniv : (Set.univ : Set Yhi).Countable := by
      rw [show (Set.univ : Set Yhi) = ⋃ s, r ⁻¹' {s} by
        ext x; exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨r x, rfl⟩, fun _ ↦ trivial⟩]
      exact Set.countable_iUnion this
    exact (not_countable_iff.mpr hYhi_unc) (Set.countable_univ_iff.mp huniv)
  obtain ⟨s, hs_inf⟩ := hnot_inj
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h23⟩ := exists_three_lt_of_infinite hs_inf
  obtain ⟨c, hcC, h1c, hc3⟩ := hC_sep ⟨p₁.1, p₁.2.1⟩ ⟨p₂.1, p₂.2.1⟩ ⟨p₃.1, p₃.2.1⟩ h12 h23
  have hc_lt : c.toTree.1.len < Order.succ γ :=
    (hγ _ ⟨c, hcC, rfl⟩).trans (Order.lt_succ γ)
  have heq13 : p₁.1.toTree.1.restrict (Order.succ γ) p₁.2.2 =
      p₃.1.toTree.1.restrict (Order.succ γ) p₃.2.2 :=
    (congrArg (fun u ↦ u.1.1) hp₁).trans (congrArg (fun u ↦ u.1.1) hp₃).symm
  exact not_mem_Ioo_of_eq_restrict p₁.2.2 p₃.2.2 heq13 hc_lt h1c hc3

end AronszajnIntLine

/-- `TopologicalSpace.AronszajnIntLine` is a ZFC Aronszajn line in every universe `u`. -/
theorem isAronszajnLine_aronszajnIntLine : Order.IsAronszajnLine AronszajnIntLine.{u} := by
  refine Order.isAronszajnLine_iff_omega1_univ.{u, u}.mpr ⟨?_, ?_, ?_, ?_⟩
  · have : Uncountable Order.aronszajnIntSubtree.{u} :=
      Order.isAronszajnTree_aronszajnIntSubtree.uncountable
    let e : AronszajnIntLine.{u} ≃ Order.aronszajnIntSubtree.{u} :=
      ⟨AronszajnIntLine.toTree, AronszajnIntLine.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    exact e.symm.injective.uncountable
  · exact ⟨fun f ↦ AronszajnIntLine.aronszajnIntLine_isEmpty_omega1_gen f f.injective
      (.inl fun _ _ h ↦ f.monotone h)⟩
  · exact ⟨fun f ↦ AronszajnIntLine.aronszajnIntLine_isEmpty_omega1_gen
      (fun x ↦ f (OrderDual.toDual x)) (f.injective.comp OrderDual.toDual.injective)
      (.inr fun _ _ h ↦ f.monotone h)⟩
  · exact Order.isEmpty_real_subset_embedding_iff.mpr
      AronszajnIntLine.not_exists_real_embedding_aronszajnIntLine

/-- The Dedekind completion of `TopologicalSpace.AronszajnIntLine`, giving a ZFC Aronszajn
continuum without separable nonempty open intervals. -/
structure AronszajnContinuum : Type u where
  /-- The underlying Dedekind cut of `TopologicalSpace.AronszajnIntLine`. -/
  toCut : DedekindCut AronszajnIntLine.{u}

namespace AronszajnContinuum

/-- Extensionality for `TopologicalSpace.AronszajnContinuum`. -/
@[ext]
theorem ext {a b : AronszajnContinuum.{u}} (h : a.toCut = b.toCut) : a = b := by
  cases a; cases b; congr

@[simp] theorem toCut_mk (c : DedekindCut AronszajnIntLine.{u}) : (mk c).toCut = c := rfl

noncomputable instance instLinearOrder : LinearOrder AronszajnContinuum.{u} where
  le a b := a.toCut ≤ b.toCut
  lt a b := a.toCut < b.toCut
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  toDecidableLE := Classical.decRel _

noncomputable instance instBoundedOrder : BoundedOrder AronszajnContinuum.{u} where
  bot := ⟨⊥⟩
  top := ⟨⊤⟩
  bot_le a := (bot_le : (⊥ : DedekindCut AronszajnIntLine.{u}) ≤ a.toCut)
  le_top a := (le_top : a.toCut ≤ (⊤ : DedekindCut AronszajnIntLine.{u}))

noncomputable instance instTopologicalSpace : TopologicalSpace AronszajnContinuum.{u} :=
  Preorder.topology AronszajnContinuum.{u}

instance instOrderTopology : OrderTopology AronszajnContinuum.{u} := ⟨rfl⟩

private noncomputable def toCutIso :
    AronszajnContinuum.{u} ≃o DedekindCut AronszajnIntLine.{u} where
  toFun := toCut
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := Iff.rfl

private noncomputable def embed : AronszajnIntLine.{u} → AronszajnContinuum.{u} :=
  fun x ↦ ⟨DedekindCut.principal x⟩

private lemma embed_strictMono : StrictMono (embed.{u}) :=
  fun _ _ hab ↦ DedekindCut.principal_lt_principal.mpr hab

open scoped DedekindCutTopology in
private lemma dense_range_embed : Dense (Set.range (embed.{u})) := by
  rw [dense_iff_inter_open]
  rintro U hUo ⟨y, hyU⟩
  obtain ⟨_, hyV, x, rfl⟩ := DedekindCut.dense_range_principal.inter_open_nonempty
    (toCutIso.symm.toHomeomorph ⁻¹' U) (hUo.preimage toCutIso.symm.toHomeomorph.continuous)
    ⟨toCutIso y, by change y ∈ U; exact hyU⟩
  exact ⟨embed x, hyV, x, rfl⟩

instance instNonempty : Nonempty AronszajnContinuum.{u} := ⟨⊥⟩

instance instNontrivial : Nontrivial AronszajnContinuum.{u} :=
  let ⟨a, b, hab⟩ := exists_pair_ne AronszajnIntLine.{u}
  ⟨embed a, embed b, embed_strictMono.injective.ne hab⟩

instance instDenselyOrdered : DenselyOrdered AronszajnContinuum.{u} :=
  ⟨fun _ _ hab ↦
    let ⟨c, hac, hcb⟩ := exists_between (toCutIso.strictMono hab)
    ⟨⟨c⟩, hac, hcb⟩⟩

open scoped DedekindCutTopology in
instance instCompactSpace : CompactSpace AronszajnContinuum.{u} := by
  have hcomp : CompactSpace (DedekindCut AronszajnIntLine.{u}) :=
    OrderTopology.compactSpace_iff_forall_exists_isLUB.mpr fun S ↦ ⟨sSup S, isLUB_sSup S⟩
  exact toCutIso.symm.toHomeomorph.compactSpace

open scoped DedekindCutTopology in
instance instConnectedSpace : ConnectedSpace AronszajnContinuum.{u} := by
  have hconn : ConnectedSpace (DedekindCut AronszajnIntLine.{u}) :=
    OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr
      ⟨inferInstance, inferInstance⟩
  exact toCutIso.symm.toHomeomorph.surjective.connectedSpace
    toCutIso.symm.toHomeomorph.continuous

open scoped DedekindCutTopology in
instance instFirstCountableTopology : FirstCountableTopology AronszajnContinuum.{u} := by
  have h1 : IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o AronszajnIntLine.{u}) :=
    isAronszajnLine_aronszajnIntLine.isEmpty_omega1_embedding.{u, u}
  have h2 : IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o AronszajnIntLine.{u}) :=
    isAronszajnLine_aronszajnIntLine.isEmpty_omega1_dual_embedding.{u, u}
  have hfc : FirstCountableTopology (DedekindCut AronszajnIntLine.{u}) :=
    (OrderTopology.firstCountableTopology_of_no_omega1_embedding h1 h2).1
  exact toCutIso.toHomeomorph.isInducing.firstCountableTopology

end AronszajnContinuum

/-- No nonempty open interval in `TopologicalSpace.AronszajnContinuum` is separable. -/
theorem not_separableSpace_Ioo_aronszajnContinuum (a b : AronszajnContinuum.{u}) (hab : a < b) :
    ¬ SeparableSpace ↥(Set.Ioo a b) := by
  intro ⟨D, hDc, hDd⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d₁, hd₁⟩ := exists_between hac
  obtain ⟨_, ⟨hx₁, hx₂⟩, x, rfl⟩ := AronszajnContinuum.dense_range_embed.inter_open_nonempty
    (Set.Ioo a c) isOpen_Ioo ⟨d₁, hd₁⟩
  obtain ⟨d₂, hd₂⟩ := exists_between hcb
  obtain ⟨_, ⟨hy₁, hy₂⟩, y, rfl⟩ := AronszajnContinuum.dense_range_embed.inter_open_nonempty
    (Set.Ioo c b) isOpen_Ioo ⟨d₂, hd₂⟩
  have hxy : x < y := AronszajnContinuum.embed_strictMono.lt_iff_lt.mp (hx₂.trans hy₁)
  let C : Set AronszajnContinuum.{u} :=
    (Subtype.val '' D) ∩ Set.Ioo (AronszajnContinuum.embed x) (AronszajnContinuum.embed y)
  have hCc : C.Countable := (hDc.image _).mono Set.inter_subset_left
  have hC_dense : ∀ {u v : AronszajnIntLine.{u}}, x ≤ u → u < v → v ≤ y →
      ∃ c ∈ C, AronszajnContinuum.embed u < c ∧ c < AronszajnContinuum.embed v := by
    intro u v hxu huv hvy
    obtain ⟨w, huw, hwv⟩ := exists_between huv
    let U : Set ↥(Set.Ioo a b) :=
      Subtype.val ⁻¹' Set.Ioo (AronszajnContinuum.embed u) (AronszajnContinuum.embed v)
    have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hwx : AronszajnContinuum.embed x < AronszajnContinuum.embed w :=
      AronszajnContinuum.embed_strictMono (hxu.trans_lt huw)
    have hwy : AronszajnContinuum.embed w < AronszajnContinuum.embed y :=
      AronszajnContinuum.embed_strictMono (hwv.trans_le hvy)
    have hUne : U.Nonempty := ⟨⟨AronszajnContinuum.embed w, hx₁.trans hwx, hwy.trans hy₂⟩,
      AronszajnContinuum.embed_strictMono huw, AronszajnContinuum.embed_strictMono hwv⟩
    obtain ⟨⟨d, hdI⟩, hdU, hdD⟩ := hDd.inter_open_nonempty U hUo hUne
    have hdx : AronszajnContinuum.embed x < d :=
      (AronszajnContinuum.embed_strictMono.monotone hxu).trans_lt hdU.1
    have hdy : d < AronszajnContinuum.embed y :=
      hdU.2.trans_le (AronszajnContinuum.embed_strictMono.monotone hvy)
    exact ⟨d, ⟨⟨⟨d, hdI⟩, hdD, rfl⟩, hdx, hdy⟩, hdU⟩
  have hpick : ∀ p : {p : ↥C × ↥C // p.1.1 < p.2.1},
      ∃ z : ↥(Set.Ioo x y),
        p.1.1.1 < AronszajnContinuum.embed z.1 ∧ AronszajnContinuum.embed z.1 < p.1.2.1 := by
    rintro ⟨⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩, hc12⟩
    obtain ⟨w, hw1, hw2⟩ := exists_between hc12
    obtain ⟨_, hwI, z, rfl⟩ := AronszajnContinuum.dense_range_embed.inter_open_nonempty
      (Set.Ioo c₁ c₂) isOpen_Ioo ⟨w, hw1, hw2⟩
    have hxz : x < z := AronszajnContinuum.embed_strictMono.lt_iff_lt.mp (hc₁.2.1.trans hwI.1)
    have hzy : z < y := AronszajnContinuum.embed_strictMono.lt_iff_lt.mp (hwI.2.trans hc₂.2.2)
    exact ⟨⟨z, hxz, hzy⟩, hwI⟩
  have : Countable ↥C := hCc.to_subtype
  let E : Set ↥(Set.Ioo x y) := Set.range fun p ↦ (hpick p).choose
  have hEc : E.Countable := Set.countable_range _
  have hEd : Dense E := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨⟨w, hxw, hwy⟩, hwU⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨u, v, ⟨huw, hwv⟩, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' (exists_lt w) (exists_gt w)).mp
        ((hVo.inter isOpen_Ioo).mem_nhds ⟨hwU, hxw, hwy⟩)
    let u₀ := max x u
    let v₀ := min y v
    have hu₀w : u₀ < w := max_lt hxw huw
    have hwv₀ : w < v₀ := lt_min hwy hwv
    obtain ⟨u₁, hu₀₁, hu₁w⟩ := exists_between hu₀w
    obtain ⟨v₁, hwv₁, hv₁₀⟩ := exists_between hwv₀
    obtain ⟨c₁, hc₁, huc₁, hc₁w⟩ :=
      hC_dense ((le_max_left x u).trans hu₀₁.le) hu₁w hwy.le
    obtain ⟨c₂, hc₂, hwc₂, hc₂v⟩ :=
      hC_dense hxw.le hwv₁ (hv₁₀.le.trans (min_le_left y v))
    let p : {p : ↥C × ↥C // p.1.1 < p.2.1} :=
      ⟨(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩), hc₁w.trans hwc₂⟩
    have hz_spec := (hpick p).choose_spec
    have hu₁z : u₁ < (hpick p).choose.1 :=
      AronszajnContinuum.embed_strictMono.lt_iff_lt.mp (huc₁.trans hz_spec.1)
    have hzv₁ : (hpick p).choose.1 < v₁ :=
      AronszajnContinuum.embed_strictMono.lt_iff_lt.mp (hz_spec.2.trans hc₂v)
    have hzV : (hpick p).choose.1 ∈ V :=
      (hsub ⟨(le_max_right x u).trans_lt (hu₀₁.trans hu₁z),
        (hzv₁.trans hv₁₀).trans_le (min_le_right y v)⟩).1
    exact ⟨(hpick p).choose, hzV, p, rfl⟩
  exact AronszajnIntLine.not_separableSpace_Ioo_aronszajnIntLine x y hxy ⟨E, hEc, hEd⟩

private lemma not_separableSpace_aronszajnContinuum : ¬ SeparableSpace AronszajnContinuum.{u} := by
  intro ⟨D, hDc, hDd⟩
  let D' : Set ↥(Set.Ioo (⊥ : AronszajnContinuum.{u}) ⊤) := Subtype.val ⁻¹' D
  have hD'c : D'.Countable := hDc.preimage Subtype.coe_injective
  have hD'd : Dense D' := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨⟨x, hxI⟩, hxU⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨d, hdVI, hdD⟩ := hDd.inter_open_nonempty
      (V ∩ Set.Ioo (⊥ : AronszajnContinuum.{u}) ⊤) (hVo.inter isOpen_Ioo) ⟨x, hxU, hxI⟩
    exact ⟨⟨d, hdVI.2⟩, hdVI.1, hdD⟩
  exact not_separableSpace_Ioo_aronszajnContinuum (⊥ : AronszajnContinuum.{u}) ⊤ bot_lt_top
    ⟨D', hD'c, hD'd⟩

private lemma secondCountable_closure_aronszajnContinuum (D : Set AronszajnContinuum.{u})
    (hD : D.Countable) : SecondCountableTopology ↥(closure D) := by
  have : NoMaxOrder Omega1Idx.{u} := noMaxOrder_omega1Idx
  have hseq : ∀ d : ↥D, ∃ s : ℕ → AronszajnIntLine.{u},
      Filter.Tendsto (fun n ↦ AronszajnContinuum.embed (s n)) Filter.atTop (𝓝 d.1) := by
    intro d
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 d.1)
    have hmem : ∀ n : ℕ, ∃ x : AronszajnIntLine.{u}, AronszajnContinuum.embed x ∈ U n := by
      intro n
      obtain ⟨V, hVU, hVo, hdV⟩ := mem_nhds_iff.mp (hU.mem n)
      obtain ⟨_, hyV, x, rfl⟩ :=
        AronszajnContinuum.dense_range_embed.inter_open_nonempty V hVo ⟨d.1, hdV⟩
      exact ⟨x, hVU hyV⟩
    refine ⟨fun n ↦ (hmem n).choose, hU.toHasBasis.tendsto_right_iff.mpr fun n _ ↦ ?_⟩
    exact Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hU.antitone hm (hmem m).choose_spec⟩
  let seq : ↥D → ℕ → AronszajnIntLine.{u} := fun d ↦ (hseq d).choose
  let S : Set Omega1Idx.{u} := Set.range fun p : ↥D × ℕ ↦ (seq p.1 p.2).toTree.1.len
  have : Countable ↥D := hD.to_subtype
  have hSc : S.Countable := Set.countable_range _
  obtain ⟨γ, hγ⟩ := exists_gt_forall_of_countable S hSc
  let Aγ : Set AronszajnContinuum.{u} :=
    AronszajnContinuum.embed '' {x : AronszajnIntLine.{u} | x.toTree.1.len ≤ γ}
  let Kγ : Set AronszajnContinuum.{u} := closure Aγ
  have hDK : D ⊆ Kγ := fun d hd ↦ by
    refine mem_closure_of_tendsto (hseq ⟨d, hd⟩).choose_spec ?_
    exact Filter.Eventually.of_forall fun n ↦
      ⟨seq ⟨d, hd⟩ n, (hγ _ ⟨(⟨d, hd⟩, n), rfl⟩).le, rfl⟩
  have hAγc : Aγ.Countable := by
    have hsub : {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ}.Countable :=
      countable_le_len_aronszajnIntSubtree γ
    have : Countable {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ} := hsub.to_subtype
    have : Countable {x : AronszajnIntLine.{u} | x.toTree.1.len ≤ γ} :=
      Function.Injective.countable
        (f := fun x : {x : AronszajnIntLine.{u} | x.toTree.1.len ≤ γ} ↦
          (⟨x.1.toTree, x.2⟩ : {s : Order.aronszajnIntSubtree.{u} | s.1.len ≤ γ}))
        fun _ _ h ↦ Subtype.ext (AronszajnIntLine.ext (congrArg Subtype.val h))
    exact (Set.countable_coe_iff.mp this).image _
  have hLUB : ∀ A : Set AronszajnContinuum.{u}, A.Nonempty → BddAbove A → ∃ s, IsLUB A s :=
    fun A _ _ ↦ OrderTopology.compactSpace_iff_forall_exists_isLUB.mp inferInstance A
  have _ : OrderTopology ↥Kγ := IsClosed.orderTopology_subtype_of_isLUB hLUB isClosed_closure
  let A' : Set ↥Kγ := Subtype.val ⁻¹' Aγ
  have hA'c : A'.Countable := hAγc.preimage Subtype.coe_injective
  have hA'd : Dense A' := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨a, haV, haA⟩ := mem_closure_iff.mp hx V hVo hxU
    exact ⟨⟨a, subset_closure haA⟩, haV, haA⟩
  let J : Set (↥Kγ × ↥Kγ) := {p | p.1 < p.2 ∧ Set.Ioo p.1 p.2 = ∅}
  have hwit : ∀ p : ↥J, ∃ x : AronszajnIntLine.{u},
      AronszajnContinuum.embed x ∈ Set.Ioo p.1.1.1 p.1.2.1 ∧
      Order.succ γ ≤ x.toTree.1.len := by
    intro p
    obtain ⟨m, hm1, hm2⟩ := exists_between (show p.1.1.1 < p.1.2.1 from p.2.1)
    obtain ⟨_, ⟨hx1, hx2⟩, x, rfl⟩ := AronszajnContinuum.dense_range_embed.inter_open_nonempty
      (Set.Ioo p.1.1.1 p.1.2.1) isOpen_Ioo ⟨m, hm1, hm2⟩
    refine ⟨x, ⟨hx1, hx2⟩, ?_⟩
    by_contra hlt
    rw [not_le, Order.lt_succ_iff] at hlt
    have hxK : AronszajnContinuum.embed x ∈ Kγ := subset_closure ⟨x, hlt, rfl⟩
    have hmem : (⟨AronszajnContinuum.embed x, hxK⟩ : ↥Kγ) ∈ Set.Ioo p.1.1 p.1.2 := ⟨hx1, hx2⟩
    rw [p.2.2] at hmem
    exact hmem
  let wit : ↥J → AronszajnIntLine.{u} := fun p ↦ (hwit p).choose
  let r : ↥J → {s : Order.aronszajnIntSubtree.{u} | s.1.len = Order.succ γ} :=
    fun p ↦ ⟨⟨(wit p).toTree.1.restrict (Order.succ γ) (hwit p).choose_spec.2,
      Order.restrict_mem_aronszajnIntSubtree (wit p).toTree.2 (hwit p).choose_spec.2⟩, rfl⟩
  have hr_inj : Function.Injective r := by
    intro p q hrpq
    by_contra hpq
    have hsep : p.1.2 ≤ q.1.1 ∨ q.1.2 ≤ p.1.1 := by
      by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
      · have : q.1.1 ∈ Set.Ioo p.1.1 p.1.2 := ⟨hlt, hnot.1⟩
        rw [p.2.2] at this; exact this
      · rcases lt_trichotomy p.1.2 q.1.2 with hvlt | hveq | hvgt
        · have : p.1.2 ∈ Set.Ioo q.1.1 q.1.2 := ⟨heq ▸ p.2.1, hvlt⟩
          rw [q.2.2] at this; exact this
        · exact hpq (Subtype.ext (Prod.ext heq hveq))
        · have : q.1.2 ∈ Set.Ioo p.1.1 p.1.2 := ⟨heq.symm ▸ q.2.1, hvgt⟩
          rw [p.2.2] at this; exact this
      · have : p.1.1 ∈ Set.Ioo q.1.1 q.1.2 := ⟨hgt, hnot.2⟩
        rw [q.2.2] at this; exact this
    have haux : ∀ p₁ p₂ : ↥J, r p₁ = r p₂ → p₁.1.2 ≤ p₂.1.1 → False := by
      intro p₁ p₂ hr12 h12
      let x₁ := wit p₁
      let x₂ := wit p₂
      have hx₁ := (hwit p₁).choose_spec.1
      have hx₂ := (hwit p₂).choose_spec.1
      have hv_mem : p₁.1.2.1 ∈ closure Aγ := p₁.1.2.2
      have hv_in : p₁.1.2.1 ∈
          Set.Ioo (AronszajnContinuum.embed x₁) (AronszajnContinuum.embed x₂) :=
        ⟨hx₁.2, (Subtype.coe_le_coe.mpr h12).trans_lt hx₂.1⟩
      obtain ⟨y, hyI, z, hzγ, rfl⟩ := mem_closure_iff.mp hv_mem _ isOpen_Ioo hv_in
      have hx1z : x₁ < z := AronszajnContinuum.embed_strictMono.lt_iff_lt.mp hyI.1
      have hzx2 : z < x₂ := AronszajnContinuum.embed_strictMono.lt_iff_lt.mp hyI.2
      have heq12 : x₁.toTree.1.restrict (Order.succ γ) (hwit p₁).choose_spec.2 =
          x₂.toTree.1.restrict (Order.succ γ) (hwit p₂).choose_spec.2 :=
        congrArg (fun u ↦ u.1.1) hr12
      exact AronszajnIntLine.not_mem_Ioo_of_eq_restrict (hwit p₁).choose_spec.2
        (hwit p₂).choose_spec.2 heq12 (hzγ.trans_lt (Order.lt_succ γ)) hx1z hzx2
    rcases hsep with h12 | h21
    · exact haux p q hrpq h12
    · exact haux q p hrpq.symm h21
  have : Countable {s : Order.aronszajnIntSubtree.{u} | s.1.len = Order.succ γ} :=
    (countable_eq_len_aronszajnIntSubtree (Order.succ γ)).to_subtype
  have : Countable ↥J := hr_inj.countable
  have hJcnt : J.Countable := Set.countable_coe_iff.mp this
  have _ : SecondCountableTopology ↥Kγ :=
    OrderTopology.secondCountableTopology_of_countable_dense_countable_jumps hA'c hA'd hJcnt
  have hsub : closure D ⊆ Kγ := closure_minimal hDK isClosed_closure
  exact (Topology.IsEmbedding.inclusion hsub).isInducing.secondCountableTopology

/-- `TopologicalSpace.AronszajnContinuum` is a ZFC Aronszajn continuum in every universe `u`. -/
theorem isAronszajnContinuum_aronszajnContinuum :
    IsAronszajnContinuum AronszajnContinuum.{u} := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [OrderTopology.topologicalWeight_eq_topologicalDensity]
    refine le_antisymm ?_ ?_
    · have hle := topologicalDensity_le_card_of_dense (AronszajnContinuum.dense_range_embed.{u})
      rw [Cardinal.mk_range_eq _ AronszajnContinuum.embed_strictMono.injective,
        AronszajnIntLine.mk_aronszajnIntLine] at hle
      exact hle
    · by_contra hlt
      rw [not_le, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
      obtain ⟨D, hDd, hDcard⟩ := exists_dense_card_eq_topologicalDensity AronszajnContinuum.{u}
      have hDc : D.Countable := Cardinal.mk_le_aleph0_iff.mp (hDcard.trans_le hlt)
      exact not_separableSpace_aronszajnContinuum ⟨D, hDc, hDd⟩
  · exact secondCountable_closure_aronszajnContinuum

/-- Existence of an Aronszajn continuum in ZFC (under standard Lean axioms) in every universe. -/
theorem exists_aronszajnContinuum :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L), IsAronszajnContinuum L :=
  ⟨AronszajnContinuum.{u}, inferInstance, inferInstance, isAronszajnContinuum_aronszajnContinuum⟩

/-- Existence of an Aronszajn continuum in ZFC with no separable nonempty open intervals. -/
theorem exists_aronszajnContinuum_noSeparableIoo :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L),
      IsAronszajnContinuum L ∧ ∀ a b : L, a < b → ¬ SeparableSpace ↥(Set.Ioo a b) :=
  ⟨AronszajnContinuum.{u}, inferInstance, inferInstance,
    isAronszajnContinuum_aronszajnContinuum, not_separableSpace_Ioo_aronszajnContinuum⟩

/-- Non-example: the unit interval $[0, 1]$ is separable and hence not an Aronszajn continuum. -/
theorem not_isAronszajnContinuum_unitInterval : ¬ IsAronszajnContinuum unitInterval :=
  fun h ↦ h.not_separableSpace inferInstance

/-- Non-example: $\mathbb{R}$ is separable and hence not an Aronszajn continuum. -/
theorem not_isAronszajnContinuum_real : ¬ IsAronszajnContinuum ℝ :=
  fun h ↦ h.not_separableSpace inferInstance

end TopologicalSpace
