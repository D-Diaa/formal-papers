/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Order.ModularLattice.DedekindJordanHolder.DedekindKuroshOre

import PaperLib.Order.CompleteLattice.Powerset
import PaperLib.Order.Lattice.AntichainBirkhoff
import PaperLib.Order.Lattice.AtomisticModular

/-!
# Semimodular Lattices, Jordan–Dedekind Chains, Geometric Lattices, and Kurosh–Ore Meet Theory

This module develops the structural equivalences connecting upper-semimodular lattices, the
Jordan–Dedekind chain condition, submodular order rank, finite geometric lattices via flat lattices
of finite simple matroids, and the dual Kurosh–Ore theorem for irredundant meet-irreducible
decompositions.

## Main definitions

- `PaperLib.Order.ModularLattice.SatisfiesJordanDedekind`: the Jordan–Dedekind chain condition for
  partial orders (equal lengths of saturated covering chains sharing endpoints).
- `PaperLib.Order.ModularLattice.IsGeometricLattice`: universe-polymorphic characterization of
  finite geometric lattices as lattices order-isomorphic to the flat lattice `M.Flat` of a finite
  simple matroid `M`.
- `PaperLib.Order.ModularLattice.atomSpan`: the join of a set of atoms in a finite lattice with
  bottom.
- `PaperLib.Order.ModularLattice.atomMatroid`: the canonical simple matroid on the atoms of a
  finite upper-semimodular lattice with bottom.
- `PaperLib.Order.ModularLattice.geometricLatticeOrderIsoFlat`: the canonical order isomorphism
  `L ≃o (atomMatroid L).Flat` for a finite atomistic upper-semimodular bounded lattice `L`.
- `PaperLib.Order.ModularLattice.IsIrredundantInfIrredDecomp`: irredundant meet-irreducible
  decompositions in a meet-semilattice with top.

## Main results

- `PaperLib.Order.ModularLattice.isUpperModularLattice_iff_isWeakUpperModularLattice`: Birkhoff's
  covering equivalence between upper semimodularity and weak upper semimodularity for
  finite-dimensional lattices.
- `PaperLib.Order.ModularLattice.covBy_iff_le_and_rank_eq_add_one_of_jordanDedekind`: covering
  characterization via unit rank jump under Jordan–Dedekind.
- `PaperLib.Order.ModularLattice.isUpperModularLattice_iff_jordanDedekind_and_rankSubmodular` and
  `PaperLib.Order.ModularLattice.upperSemimodular_jordanDedekind_rankSubmodular`: equivalence of
  upper semimodularity with Jordan–Dedekind plus submodular rank, packaged with Dedekind's
  modularity valuation criterion.
- `PaperLib.Order.ModularLattice.atomMatroid_simple`,
  `PaperLib.Order.ModularLattice.atomMatroid_closure_eq`, and
  `PaperLib.Order.ModularLattice.isGeometricLattice_iff_atomisticSemimodular`: the Birkhoff–Mac Lane
  cryptomorphism identifying finite geometric lattices with finite atomistic upper-semimodular
  bounded lattices.
- `PaperLib.Order.ModularLattice.exists_irredundantInfIrredDecomp`,
  `PaperLib.Order.ModularLattice.kuroshOre_meet_replacement`,
  `PaperLib.Order.ModularLattice.kuroshOre_meet_card_eq`,
  `PaperLib.Order.ModularLattice.kuroshOre_irredundant_meet_replacement`,
  `PaperLib.Order.ModularLattice.modularLattice_kuroshOre_irredundantMeetCard`, and
  `PaperLib.Order.ModularLattice.distribLattice_irredundantMeetDecomp_unique`: dual Kurosh–Ore
  replacement, equicardinality in modular lattices, and uniqueness in distributive lattices.

## References

- Garrett Birkhoff, *Combinatorial Relations in Projective Geometries*, Annals of Mathematics
  **36** (1935), no. 3, 743–748, doi:10.2307/1968656.
- Øystein Ore, *On the Foundation of Abstract Algebra. II*, Annals of Mathematics **37** (1936),
  no. 2, 265–292, doi:10.2307/1968442.
- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, doi:10.1090/coll/025.
- Robert P. Dilworth, *Dependence relations in a semi-modular lattice*, Duke Mathematical Journal
  **11** (1944), no. 3, 575–587, doi:10.1215/s0012-7094-44-01150-6.
- Henry H. Crapo and Gian-Carlo Rota, *On the Foundations of Combinatorial Theory II. Combinatorial
  Geometries*, Studies in Applied Mathematics **49** (1970), no. 2, 109–133,
  doi:10.1002/sapm1970492109.
- Manfred Stern, *Semimodular Lattices: Theory and Applications*, Encyclopedia of Mathematics and
  its Applications, vol. 73, Cambridge University Press, 1999, doi:10.1017/cbo9780511665578.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1.
- James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.

## Tags

semimodular lattice, Jordan-Dedekind, geometric lattice, simple matroid, flat lattice, Kurosh-Ore
-/

public section

universe u

namespace PaperLib.Order.ModularLattice

/-! ### 1. Birkhoff Covering Equivalence, Jordan–Dedekind & Submodular Rank -/

/-- A partial order `L` satisfies the **Jordan–Dedekind chain condition** if any two saturated
covering chains sharing the same head and last element have the same length. -/
def SatisfiesJordanDedekind (L : Type*) [PartialOrder L] : Prop :=
  ∀ s₁ s₂ : RelSeries {(x, y) : L × L | x ⋖ y},
    s₁.head = s₂.head → s₁.last = s₂.last → s₁.length = s₂.length

/-- Unfolding characterization of `SatisfiesJordanDedekind`. -/
theorem satisfiesJordanDedekind_iff (L : Type*) [PartialOrder L] :
    SatisfiesJordanDedekind L ↔
      ∀ s₁ s₂ : RelSeries {(x, y) : L × L | x ⋖ y},
        s₁.head = s₂.head → s₁.last = s₂.last → s₁.length = s₂.length :=
  Iff.rfl

private lemma orderIso_covBy_iff {L₁ L₂ : Type*} [PartialOrder L₁] [PartialOrder L₂]
    (e : L₁ ≃o L₂) {a b : L₁} : e a ⋖ e b ↔ a ⋖ b := by
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun c hac hcb ↦ ?_⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb ↦ ?_⟩⟩
  · exact hcov (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)
  · have h1 : a < e.symm c := by
      rw [← e.symm_apply_apply a]
      exact e.symm.lt_iff_lt.mpr hac
    have h2 : e.symm c < b := by
      rw [← e.symm_apply_apply b]
      exact e.symm.lt_iff_lt.mpr hcb
    exact hcov h1 h2

/-- An order isomorphism transports `SatisfiesJordanDedekind`. -/
theorem SatisfiesJordanDedekind.of_orderIso {L₁ L₂ : Type*} [PartialOrder L₁] [PartialOrder L₂]
    (e : L₁ ≃o L₂) (h : SatisfiesJordanDedekind L₁) : SatisfiesJordanDedekind L₂ := by
  intro s₁ s₂ hhead hlast
  let r₁ : SetRel L₁ L₁ := {(x, y) : L₁ × L₁ | x ⋖ y}
  let r₂ : SetRel L₂ L₂ := {(x, y) : L₂ × L₂ | x ⋖ y}
  let f : r₂.Hom r₁ :=
    ⟨e.symm, fun {_ _} hxy ↦ (orderIso_covBy_iff e.symm).mpr hxy⟩
  have heq := h (s₁.map f) (s₂.map f) (by simp [hhead]) (by simp [hlast])
  simpa using heq

/-- An order isomorphism preserves and reflects `SatisfiesJordanDedekind`. -/
theorem OrderIso.satisfiesJordanDedekind_iff {L₁ L₂ : Type*} [PartialOrder L₁] [PartialOrder L₂]
    (e : L₁ ≃o L₂) : SatisfiesJordanDedekind L₁ ↔ SatisfiesJordanDedekind L₂ :=
  ⟨SatisfiesJordanDedekind.of_orderIso e, SatisfiesJordanDedekind.of_orderIso e.symm⟩

/-- An order isomorphism transports `IsUpperModularLattice`. -/
theorem OrderIso.isUpperModularLattice {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) [IsUpperModularLattice L₁] : IsUpperModularLattice L₂ where
  covBy_sup_of_inf_covBy {a b} hab := by
    have hpre : e.symm a ⊓ e.symm b ⋖ e.symm a := by
      rw [← map_inf]
      exact (orderIso_covBy_iff e.symm).mpr hab
    have hsup := covBy_sup_of_inf_covBy_left hpre
    rw [← map_sup] at hsup
    have hsup' := (orderIso_covBy_iff e).mpr hsup
    simpa using hsup'

/-- An order isomorphism preserves and reflects `IsUpperModularLattice`. -/
theorem OrderIso.isUpperModularLattice_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : IsUpperModularLattice L₁ ↔ IsUpperModularLattice L₂ :=
  ⟨fun _ ↦ OrderIso.isUpperModularLattice e, fun _ ↦ OrderIso.isUpperModularLattice e.symm⟩

/-- An order isomorphism transports `IsWeakUpperModularLattice`. -/
theorem OrderIso.isWeakUpperModularLattice {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) [IsWeakUpperModularLattice L₁] : IsWeakUpperModularLattice L₂ where
  covBy_sup_of_inf_covBy_covBy {a b} ha hb := by
    have ha' : e.symm a ⊓ e.symm b ⋖ e.symm a := by
      rw [← map_inf]; exact (orderIso_covBy_iff e.symm).mpr ha
    have hb' : e.symm a ⊓ e.symm b ⋖ e.symm b := by
      rw [← map_inf]; exact (orderIso_covBy_iff e.symm).mpr hb
    have hsup := covBy_sup_of_inf_covBy_of_inf_covBy_left ha' hb'
    rw [← map_sup] at hsup
    simpa using (orderIso_covBy_iff e).mpr hsup

/-- An order isomorphism preserves and reflects `IsWeakUpperModularLattice`. -/
theorem OrderIso.isWeakUpperModularLattice_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : IsWeakUpperModularLattice L₁ ↔ IsWeakUpperModularLattice L₂ :=
  ⟨fun _ ↦ OrderIso.isWeakUpperModularLattice e,
   fun _ ↦ OrderIso.isWeakUpperModularLattice e.symm⟩

private lemma exists_covBy_series_of_le {L : Type*} [PartialOrder L] [FiniteDimensionalOrder L]
    {a b : L} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = a ∧ s.last = b := by
  have : WellFoundedLT L := Order.wellFoundedLT_of_finiteDimensionalOrder
  have : WellFoundedGT L := Order.wellFoundedGT_of_finiteDimensionalOrder
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
  · let s0 : LTSeries L := ⟨1, ![a, b], fun i ↦ by fin_cases i; exact hlt⟩
    obtain ⟨t, i, hti, hi0, hilast⟩ := s0.exists_relSeries_covBy
    exact ⟨t, (congr_arg t hi0.symm).trans (congr_fun hti 0),
      (congr_arg t hilast.symm).trans (congr_fun hti (Fin.last 1))⟩

private lemma covBy_series_head_le_last {L : Type*} [PartialOrder L]
    (s : RelSeries {(x, y) : L × L | x ⋖ y}) : s.head ≤ s.last :=
  LTSeries.head_le_last (s.map ⟨id, fun h ↦ h.lt⟩)

private lemma weakUpperModular_covBy_sup_of_covBy_series {L : Type*} [Lattice L]
    [IsWeakUpperModularLattice L] (s : RelSeries {(x, y) : L × L | x ⋖ y}) :
    ∀ a : L, s.head = a ⊓ s.last → a ⊓ s.last ⋖ a → s.last ⋖ a ⊔ s.last := by
  induction s using RelSeries.inductionOn with
  | singleton b =>
    intro a h1 h2
    simp only [RelSeries.head_singleton, RelSeries.last_singleton] at h1 h2 ⊢
    have hba : b ≤ a := h1.symm ▸ inf_le_left
    rw [sup_eq_left.mpr hba, h1]
    exact h2
  | cons p c₀ hx ih =>
    intro a h1 h2
    simp only [RelSeries.head_cons, RelSeries.last_cons] at h1 h2 ⊢
    set c₁ : L := p.head
    have hc₁_last : c₁ ≤ p.last := covBy_series_head_le_last p
    have hac₁ : a ⊓ c₁ = c₀ := by
      have hle : c₀ ≤ a ⊓ c₁ := le_inf (h1 ▸ inf_le_left) hx.le
      rcases hx.eq_or_eq hle inf_le_right with heq | heq
      · exact heq
      · exfalso
        have hc₁a : c₁ ≤ a := inf_eq_right.mp heq
        have hc₁_inf : c₁ ≤ a ⊓ p.last := le_inf hc₁a hc₁_last
        exact hx.lt.not_ge (h1 ▸ hc₁_inf)
    have ha_cov : a ⊓ c₁ ⋖ a := hac₁.symm ▸ (h1.symm ▸ h2)
    have hc₁_cov : a ⊓ c₁ ⋖ c₁ := hac₁.symm ▸ hx
    have hc₁_sup : c₁ ⋖ a ⊔ c₁ :=
      covBy_sup_of_inf_covBy_of_inf_covBy_right ha_cov hc₁_cov
    set a' : L := a ⊔ c₁
    have ha'p : a' ⊓ p.last = c₁ := by
      have hle : c₁ ≤ a' ⊓ p.last := le_inf le_sup_right hc₁_last
      rcases hc₁_sup.eq_or_eq hle inf_le_left with heq | heq
      · exact heq
      · exfalso
        have hap : a ≤ p.last := le_sup_left.trans (inf_eq_left.mp heq)
        exact h2.ne (inf_eq_left.mpr hap)
    have hstep := ih a' ha'p.symm (ha'p.symm ▸ hc₁_sup)
    have hsup_eq : a' ⊔ p.last = a ⊔ p.last := by
      dsimp only [a']
      rw [sup_assoc, sup_eq_right.mpr hc₁_last]
    rwa [hsup_eq] at hstep

/-- **Birkhoff's covering equivalence**: in a finite-dimensional lattice, upper semimodularity
(`IsUpperModularLattice`) is equivalent to weak upper semimodularity
(`IsWeakUpperModularLattice`). -/
theorem isUpperModularLattice_iff_isWeakUpperModularLattice (L : Type*)
    [Lattice L] [FiniteDimensionalOrder L] :
    IsUpperModularLattice L ↔ IsWeakUpperModularLattice L := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  obtain ⟨s, hs_head, hs_last⟩ := exists_covBy_series_of_le (inf_le_right : a ⊓ b ≤ b)
  have hres := weakUpperModular_covBy_sup_of_covBy_series s a
    (by rw [hs_head, hs_last]) (by rwa [hs_last])
  rwa [hs_last] at hres

private lemma isCatenary_of_jordanDedekind {L : Type*} [PartialOrder L]
    [FiniteDimensionalOrder L] (hJD : SatisfiesJordanDedekind L) :
    TauCeti.Order.IsCatenary L :=
  ⟨fun _ _ ↦ ⟨(LTSeries.longestOf L).length, fun s _ _ ↦ s.longestOf_is_longest⟩,
   fun h1 h2 ↦ hJD _ _ h1 h2⟩

/-- Under the Jordan–Dedekind chain condition in a finite-dimensional lattice with bottom,
`a ⋖ b` holds if and only if `a ≤ b` and `PaperLib.Order.rank b = PaperLib.Order.rank a + 1`. -/
theorem covBy_iff_le_and_rank_eq_add_one_of_jordanDedekind {L : Type*}
    [Lattice L] [OrderBot L] [FiniteDimensionalOrder L]
    (hJD : SatisfiesJordanDedekind L) {a b : L} :
    a ⋖ b ↔ a ≤ b ∧ PaperLib.Order.rank b = PaperLib.Order.rank a + 1 := by
  have hcat := isCatenary_of_jordanDedekind hJD
  obtain ⟨hfin, hadd⟩ := TauCeti.Order.isCatenary_iff_krullDim_Icc_add.mp hcat
  have hlen_lt_top : ∀ x y : L, Order.intervalLength x y < ⊤ := fun x y ↦ by
    by_cases hxy : x ≤ y
    · rw [← WithBot.coe_lt_coe, Order.coe_intervalLength hxy, WithBot.coe_top]
      exact lt_top_iff_ne_top.mpr (hfin x y hxy)
    · simp [Order.intervalLength_of_not_le hxy]
  have hlen_add : ∀ {x y z : L}, x ≤ y → y ≤ z →
      Order.intervalLength x z = Order.intervalLength x y + Order.intervalLength y z := by
    intro x y z hxy hyz
    apply WithBot.coe_injective
    rw [Order.coe_intervalLength (hxy.trans hyz), WithBot.coe_add,
      Order.coe_intervalLength hxy, Order.coe_intervalLength hyz]
    exact hadd x y z hxy hyz
  have hrank_add : ∀ {x y : L}, x ≤ y →
      PaperLib.Order.rank y = PaperLib.Order.rank x + (Order.intervalLength x y).toNat := by
    intro x y hxy
    have hheight : Order.height y = Order.height x + Order.intervalLength x y := by
      simp only [← Order.intervalLength_bot_eq_height]
      exact hlen_add bot_le hxy
    have hne : Order.intervalLength x y ≠ ⊤ := (hlen_lt_top x y).ne
    rw [← PaperLib.Order.coe_rank y, ← PaperLib.Order.coe_rank x,
      ← ENat.natCast_toNat hne] at hheight
    exact_mod_cast hheight
  have hcov_len : a ⋖ b ↔ a ≤ b ∧ Order.intervalLength a b = 1 := by
    refine ⟨fun hab ↦ ⟨hab.le, ?_⟩, fun ⟨hab, hlen⟩ ↦ ?_⟩
    · apply WithBot.coe_injective
      rw [Order.coe_intervalLength hab.le, hab.krullDim_Icc, WithBot.coe_one]
    · refine ⟨hab.lt_of_ne ?_, fun c hac hcb ↦ ?_⟩
      · rintro rfl
        simp at hlen
      · have h1 := hlen_add hac.le hcb.le
        rw [hlen] at h1
        have hc₁ : 1 ≤ Order.intervalLength a c := by
          rw [← WithBot.coe_le_coe, Order.coe_intervalLength hac.le, WithBot.coe_one,
            Order.one_le_krullDim_iff]
          exact ⟨⟨a, le_rfl, hac.le⟩, ⟨c, hac.le, le_rfl⟩, hac⟩
        have hc₂ : 1 ≤ Order.intervalLength c b := by
          rw [← WithBot.coe_le_coe, Order.coe_intervalLength hcb.le, WithBot.coe_one,
            Order.one_le_krullDim_iff]
          exact ⟨⟨c, le_rfl, hcb.le⟩, ⟨b, hcb.le, le_rfl⟩, hcb⟩
        have htwo : (2 : ℕ∞) ≤ 1 := by
          calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
            _ ≤ Order.intervalLength a c + Order.intervalLength c b := add_le_add hc₁ hc₂
            _ = 1 := h1.symm
        exact absurd htwo (by decide)
  rw [hcov_len]
  refine ⟨fun ⟨hab, hlen⟩ ↦ ⟨hab, by rw [hrank_add hab, hlen]; simp⟩, ?_⟩
  rintro ⟨hab, hrank⟩
  refine ⟨hab, ?_⟩
  have htoNat : (Order.intervalLength a b).toNat = 1 :=
    Nat.add_left_cancel ((hrank_add hab).symm.trans hrank)
  have hne : Order.intervalLength a b ≠ ⊤ := (hlen_lt_top a b).ne
  rw [← ENat.natCast_toNat hne, htoNat, Nat.cast_one]

/-- Every finite-dimensional upper-semimodular lattice satisfies the Jordan–Dedekind chain
condition. -/
theorem isUpperModularLattice_satisfiesJordanDedekind (L : Type*)
    [Lattice L] [IsUpperModularLattice L] [FiniteDimensionalOrder L] :
    SatisfiesJordanDedekind L :=
  fun _ _ h1 h2 ↦ (PaperLib.IsUpperModularLattice.isCatenary L).length_eq_of_covBy h1 h2

/-- A finite-dimensional lattice with bottom is upper semimodular if and only if it satisfies the
Jordan–Dedekind chain condition and `PaperLib.Order.rank` is submodular. -/
theorem isUpperModularLattice_iff_jordanDedekind_and_rankSubmodular (L : Type*)
    [Lattice L] [OrderBot L] [FiniteDimensionalOrder L] :
    IsUpperModularLattice L ↔
      SatisfiesJordanDedekind L ∧
        ∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) ≤
          PaperLib.Order.rank a + PaperLib.Order.rank b := by
  refine ⟨fun _ ↦ ⟨isUpperModularLattice_satisfiesJordanDedekind L,
      fun a b ↦ PaperLib.Order.rank_sup_add_rank_inf_le a b⟩,
    fun ⟨hJD, hsub⟩ ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  have ha_rank : PaperLib.Order.rank a = PaperLib.Order.rank (a ⊓ b) + 1 :=
    ((covBy_iff_le_and_rank_eq_add_one_of_jordanDedekind hJD).mp hab).2
  have hlt : b < a ⊔ b := by
    refine le_sup_right.lt_of_ne fun heq ↦ hab.ne ?_
    exact inf_eq_left.mpr (le_sup_left.trans heq.symm.le)
  have hrank_lt : PaperLib.Order.rank b < PaperLib.Order.rank (a ⊔ b) :=
    PaperLib.Order.rank_strictMono hlt
  have hrank_sub := hsub a b
  have hsup_rank : PaperLib.Order.rank (a ⊔ b) = PaperLib.Order.rank b + 1 := by omega
  exact (covBy_iff_le_and_rank_eq_add_one_of_jordanDedekind hJD).mpr ⟨le_sup_right, hsup_rank⟩

/-- Unified **Birkhoff–Jordan–Dedekind–Rank Characterization**: in a finite-dimensional lattice
with bottom, (1) upper semimodularity equals weak upper semimodularity, (2) upper semimodularity
equals Jordan–Dedekind chain equicardinality together with submodular `PaperLib.Order.rank`, and
(3) modularity equals exact `PaperLib.Order.rank` valuation additivity. -/
theorem upperSemimodular_jordanDedekind_rankSubmodular (L : Type*)
    [Lattice L] [OrderBot L] [FiniteDimensionalOrder L] :
    (IsUpperModularLattice L ↔ IsWeakUpperModularLattice L) ∧
    (IsUpperModularLattice L ↔
      SatisfiesJordanDedekind L ∧
        ∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) ≤
          PaperLib.Order.rank a + PaperLib.Order.rank b) ∧
    (IsModularLattice L ↔
      ∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
        PaperLib.Order.rank a + PaperLib.Order.rank b) :=
  ⟨isUpperModularLattice_iff_isWeakUpperModularLattice L,
   isUpperModularLattice_iff_jordanDedekind_and_rankSubmodular L,
   OrderTheory.ClosureModular.isModularLattice_iff_rank_valuation L⟩

/-! ### 2. Birkhoff–Mac Lane Cryptomorphism for Finite Geometric Lattices -/

/-- A lattice `L : Type u` is a **finite geometric lattice** if it is order-isomorphic to the
lattice of flats `M.Flat` of a finite simple matroid `M` on a type `α : Type u`.

This predicate specifically characterizes finite geometric lattices (rather than arbitrary
algebraic geometric lattices); finiteness and boundedness of `L` follow as consequences of the
order isomorphism with `M.Flat`. -/
def IsGeometricLattice (L : Type u) [Lattice L] : Prop :=
  ∃ (α : Type u) (_ : Finite α) (M : Matroid α), M.Simple ∧ Nonempty (L ≃o M.Flat)

/-- Unfolding characterization of `IsGeometricLattice`. -/
theorem isGeometricLattice_iff (L : Type u) [Lattice L] :
    IsGeometricLattice L ↔
      ∃ (α : Type u) (_ : Finite α) (M : Matroid α), M.Simple ∧ Nonempty (L ≃o M.Flat) :=
  Iff.rfl

/-- An order isomorphism transports `IsGeometricLattice`. -/
theorem IsGeometricLattice.of_orderIso {L₁ L₂ : Type u} [Lattice L₁]
    [Lattice L₂] (e : L₁ ≃o L₂) (h : IsGeometricLattice L₁) :
    IsGeometricLattice L₂ := by
  obtain ⟨α, hfin, M, hS, ⟨f⟩⟩ := h
  exact ⟨α, hfin, M, hS, ⟨e.symm.trans f⟩⟩

/-- An order isomorphism preserves and reflects `IsGeometricLattice`. -/
theorem OrderIso.isGeometricLattice_iff {L₁ L₂ : Type u} [Lattice L₁]
    [Lattice L₂] (e : L₁ ≃o L₂) :
    IsGeometricLattice L₁ ↔ IsGeometricLattice L₂ :=
  ⟨IsGeometricLattice.of_orderIso e, IsGeometricLattice.of_orderIso e.symm⟩

private lemma finiteDimensionalOrder_of_finite_orderBot {L : Type*} [Preorder L] [OrderBot L]
    [Finite L] : FiniteDimensionalOrder L := by
  have : Fintype L := Fintype.ofFinite L
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top]
  refine ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, fun htop ↦ ?_⟩
  have hle : Order.krullDim L ≤ (Fintype.card L : WithBot ℕ∞) := by
    rw [Order.krullDim_eq_iSup_length]
    trans ((Fintype.card L : ℕ∞) : WithBot ℕ∞)
    · rw [WithBot.coe_le_coe]
      refine ciSup_le fun p ↦ ?_
      rw [Nat.cast_le]
      have hcard : p.length + 1 ≤ Fintype.card L := by
        simpa using Fintype.card_le_of_injective p p.strictMono.injective
      exact (Nat.le_succ p.length).trans hcard
    · simp
  rw [htop] at hle
  have hlt : (Fintype.card L : WithBot ℕ∞) < ⊤ :=
    WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  exact hlt.not_ge hle

/-- The lattice join of a set `X` of atoms in a finite lattice with bottom. -/
noncomputable def atomSpan (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (X : Set {a : L // IsAtom a}) : L :=
  X.toFinite.toFinset.sup Subtype.val

private lemma atomSpan_def (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (X : Set {a : L // IsAtom a}) :
    atomSpan L X = X.toFinite.toFinset.sup Subtype.val :=
  rfl

/-- The atom span of the empty set is `⊥`. -/
@[simp]
theorem atomSpan_empty (L : Type u) [Lattice L] [OrderBot L] [Finite L] :
    atomSpan L (∅ : Set {a : L // IsAtom a}) = ⊥ := by
  simp [atomSpan_def]

/-- The atom span of a singleton `{a}` is `a.1`. -/
@[simp]
theorem atomSpan_singleton (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (a : {a : L // IsAtom a}) :
    atomSpan L {a} = a.1 := by
  simp [atomSpan_def]

/-- Inserting an atom `a` into `X` joins `a.1` to `atomSpan L X`. -/
@[simp]
theorem atomSpan_insert (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (a : {a : L // IsAtom a}) (X : Set {a : L // IsAtom a}) :
    atomSpan L (insert a X) = a.1 ⊔ atomSpan L X := by
  classical
  simp [atomSpan_def]

/-- The atom span distributes over binary unions. -/
theorem atomSpan_union (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (X Y : Set {a : L // IsAtom a}) :
    atomSpan L (X ∪ Y) = atomSpan L X ⊔ atomSpan L Y := by
  classical
  rw [atomSpan_def, atomSpan_def, atomSpan_def, Set.Finite.toFinset_union, Finset.sup_union]

/-- Monotonicity of `atomSpan`. -/
@[gcongr]
theorem atomSpan_mono {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    {X Y : Set {a : L // IsAtom a}} (hXY : X ⊆ Y) :
    atomSpan L X ≤ atomSpan L Y := by
  refine Finset.sup_mono ?_
  intro a ha
  rw [Set.Finite.mem_toFinset] at ha ⊢
  exact hXY ha

/-- Every atom `a ∈ X` lies below `atomSpan L X`. -/
theorem le_atomSpan_of_mem {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    {X : Set {a : L // IsAtom a}} {a : {a : L // IsAtom a}} (ha : a ∈ X) :
    a.1 ≤ atomSpan L X := by
  refine Finset.le_sup (f := Subtype.val) ?_
  rwa [Set.Finite.mem_toFinset]

/-- Universal property of `atomSpan`: `atomSpan L X ≤ x` iff `a.1 ≤ x` for all `a ∈ X`. -/
theorem atomSpan_le_iff {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    {X : Set {a : L // IsAtom a}} {x : L} :
    atomSpan L X ≤ x ↔ ∀ a ∈ X, a.1 ≤ x := by
  simp only [atomSpan_def, Finset.sup_le_iff, Set.Finite.mem_toFinset]

/-- `atomSpan L X` is the least upper bound of `Subtype.val '' X`. -/
theorem isLUB_atomSpan (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    (X : Set {a : L // IsAtom a}) :
    IsLUB (Subtype.val '' X) (atomSpan L X) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact le_atomSpan_of_mem ha
  · intro u hu
    rw [atomSpan_le_iff]
    exact fun a ha ↦ hu ⟨a, ha, rfl⟩

private lemma rank_atom_eq_one {L : Type*} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] {a : L} (ha : IsAtom a) : PaperLib.Order.rank a = 1 := by
  have : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite_orderBot
  have h := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp ha.bot_covBy).2
  simpa using h

private lemma rank_atomSpan_le_ncard {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (X : Set {a : L // IsAtom a}) :
    PaperLib.Order.rank (atomSpan L X) ≤ X.ncard := by
  classical
  have : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite_orderBot
  set S := X.toFinite.toFinset
  have hcard : S.card = X.ncard := by
    rw [← Set.ncard_coe_finset S, Set.Finite.coe_toFinset]
  rw [atomSpan_def, ← hcard]
  change PaperLib.Order.rank (S.sup Subtype.val) ≤ S.card
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    have hsub := PaperLib.Order.rank_sup_add_rank_inf_le a.1 (T.sup Subtype.val)
    have har : PaperLib.Order.rank a.1 = 1 := rank_atom_eq_one a.2
    omega

private lemma rank_atomSpan_insert_of_not_le {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] {a : {a : L // IsAtom a}} {X : Set {a : L // IsAtom a}}
    (hnot : ¬ a.1 ≤ atomSpan L X) :
    PaperLib.Order.rank (atomSpan L (insert a X)) = PaperLib.Order.rank (atomSpan L X) + 1 := by
  have : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite_orderBot
  rw [atomSpan_insert]
  have hcov : atomSpan L X ⋖ a.1 ⊔ atomSpan L X :=
    PaperLib.Order.covBy_sup_of_isAtom a.2 hnot le_rfl
  exact (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2

private lemma atomIndep_empty (L : Type u) [Lattice L] [OrderBot L] [Finite L] :
    (∅ : Set {a : L // IsAtom a}).ncard = PaperLib.Order.rank (atomSpan L ∅) := by
  simp

private lemma atomIndep_subset {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] {I J : Set {a : L // IsAtom a}}
    (hJ : J.ncard = PaperLib.Order.rank (atomSpan L J)) (hIJ : I ⊆ J) :
    I.ncard = PaperLib.Order.rank (atomSpan L I) := by
  have : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite_orderBot
  have hJ_eq : J = I ∪ (J \ I) := (Set.union_sdiff_cancel hIJ).symm
  have hspan : atomSpan L J = atomSpan L I ⊔ atomSpan L (J \ I) := by
    conv_lhs => rw [hJ_eq, atomSpan_union]
  have hsub : PaperLib.Order.rank (atomSpan L J) ≤
      PaperLib.Order.rank (atomSpan L I) + PaperLib.Order.rank (atomSpan L (J \ I)) := by
    rw [hspan]
    have h := PaperLib.Order.rank_sup_add_rank_inf_le (atomSpan L I) (atomSpan L (J \ I))
    omega
  have hdiff_le := rank_atomSpan_le_ncard (J \ I)
  have hcard_eq : (J \ I).ncard + I.ncard = J.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hIJ J.toFinite
  have hI_le := rank_atomSpan_le_ncard I
  omega

private lemma atomIndep_aug {L : Type u} [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] {I J : Set {a : L // IsAtom a}}
    (hI : I.ncard = PaperLib.Order.rank (atomSpan L I))
    (hJ : J.ncard = PaperLib.Order.rank (atomSpan L J))
    (hIJ : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ (insert e I).ncard = PaperLib.Order.rank (atomSpan L (insert e I)) := by
  have : FiniteDimensionalOrder L := finiteDimensionalOrder_of_finite_orderBot
  have hex : ∃ e ∈ J, ¬ e.1 ≤ atomSpan L I := by
    by_contra! hle
    have hspan_le : atomSpan L J ≤ atomSpan L I := atomSpan_le_iff.mpr hle
    have hrank_le : PaperLib.Order.rank (atomSpan L J) ≤ PaperLib.Order.rank (atomSpan L I) :=
      PaperLib.Order.rank_mono hspan_le
    omega
  obtain ⟨e, heJ, henot⟩ := hex
  have heI : e ∉ I := fun hm ↦ henot (le_atomSpan_of_mem hm)
  refine ⟨e, heJ, heI, ?_⟩
  rw [Set.ncard_insert_of_notMem heI I.toFinite, hI, rank_atomSpan_insert_of_not_le henot]

private noncomputable def atomIndepMatroid (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] : IndepMatroid {a : L // IsAtom a} :=
  IndepMatroid.ofFinite Set.finite_univ
    (fun I ↦ I.ncard = PaperLib.Order.rank (atomSpan L I))
    (atomIndep_empty L)
    (fun _ _ hJ hIJ ↦ atomIndep_subset hJ hIJ)
    (fun _ _ hI hJ hIJ ↦ atomIndep_aug hI hJ hIJ)
    (fun _ _ ↦ Set.subset_univ _)

/-- The canonical matroid on the atoms `{a : L // IsAtom a}` of a finite upper-semimodular
lattice with bottom: a set `I` of atoms is independent iff
`I.ncard = PaperLib.Order.rank (atomSpan L I)`. -/
noncomputable def atomMatroid (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] : Matroid {a : L // IsAtom a} :=
  (atomIndepMatroid L).matroid

/-- The ground set of `atomMatroid L` is `Set.univ`. -/
@[simp]
theorem atomMatroid_ground (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] :
    (atomMatroid L).E = Set.univ := by
  rfl

/-- Characterization of independence in `atomMatroid L`: `I` is independent iff
`I.ncard = PaperLib.Order.rank (atomSpan L I)`. -/
@[simp]
theorem atomMatroid_indep_iff (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (I : Set {a : L // IsAtom a}) :
    (atomMatroid L).Indep I ↔ I.ncard = PaperLib.Order.rank (atomSpan L I) := by
  rfl

/-- `atomMatroid L` is a simple matroid (no loops and no parallel elements). -/
theorem atomMatroid_simple (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] :
    (atomMatroid L).Simple := by
  rw [Matroid.simple_iff_loopless_and_forall_pair_indep]
  refine ⟨?_, ?_⟩
  · rw [Matroid.loopless_iff_forall_isNonloop]
    intro e _
    rw [← Matroid.indep_singleton, atomMatroid_indep_iff, Set.ncard_singleton,
      atomSpan_singleton, rank_atom_eq_one e.2]
  · intro e f _ _
    by_cases hef : e = f
    · subst hef
      rw [Set.pair_eq_singleton, atomMatroid_indep_iff, Set.ncard_singleton,
        atomSpan_singleton, rank_atom_eq_one e.2]
    · have hnot : ¬ f.1 ≤ atomSpan L {e} := by
        rw [atomSpan_singleton]
        intro hle
        exact hef (Subtype.ext ((e.2.le_iff_eq f.2.ne_bot).mp hle).symm)
      rw [show ({e, f} : Set {a : L // IsAtom a}) = insert f {e} from Set.pair_comm e f ▸ rfl]
      rw [atomMatroid_indep_iff, Set.ncard_insert_of_notMem (by simp [Ne.symm hef])
        (Set.finite_singleton e), Set.ncard_singleton,
        rank_atomSpan_insert_of_not_le hnot, atomSpan_singleton, rank_atom_eq_one e.2]

/-- Closure characterization in `atomMatroid L`: an atom `a` belongs to `(atomMatroid L).closure X`
if and only if `a.1 ≤ atomSpan L X`. -/
@[simp]
theorem atomMatroid_closure_eq (L : Type u) [Lattice L] [OrderBot L] [Finite L]
    [IsUpperModularLattice L] (X : Set {a : L // IsAtom a}) :
    (atomMatroid L).closure X = {a : {a : L // IsAtom a} | a.1 ≤ atomSpan L X} := by
  obtain ⟨I, hI⟩ := (atomMatroid L).exists_isBasis X (Set.subset_univ X)
  have hspan_eq : atomSpan L I = atomSpan L X := by
    refine le_antisymm (atomSpan_mono hI.subset) (atomSpan_le_iff.mpr fun e heX ↦ ?_)
    by_contra henot
    have heI : e ∉ I := fun hm ↦ henot (le_atomSpan_of_mem hm)
    have hind : (atomMatroid L).Indep (insert e I) := by
      rw [atomMatroid_indep_iff, Set.ncard_insert_of_notMem heI I.toFinite,
        (atomMatroid_indep_iff L I).mp hI.indep, rank_atomSpan_insert_of_not_le henot]
    exact hI.indep.notMem_closure_iff_of_notMem heI (Set.mem_univ e) |>.mpr hind
      (hI.subset_closure heX)
  refine Set.ext fun a ↦ ?_
  rw [← hI.closure_eq_closure, Set.mem_ofPred_eq, ← hspan_eq]
  by_cases haI : a ∈ I
  · exact ⟨fun _ ↦ le_atomSpan_of_mem haI, fun _ ↦ (atomMatroid L).mem_closure_of_mem haI⟩
  · change a ∈ (atomMatroid L).closure I ↔ a.1 ≤ atomSpan L I
    have hcl : a ∈ (atomMatroid L).closure I ↔ ¬ (atomMatroid L).Indep (insert a I) := by
      rw [hI.indep.mem_closure_iff_of_notMem haI, Matroid.dep_iff, atomMatroid_ground,
        and_iff_left (Set.subset_univ _)]
    rw [hcl]
    by_cases hle : a.1 ≤ atomSpan L I
    · simp only [hle, iff_true]
      rw [atomMatroid_indep_iff, Set.ncard_insert_of_notMem haI I.toFinite,
        (atomMatroid_indep_iff L I).mp hI.indep, atomSpan_insert, sup_eq_right.mpr hle]
      omega
    · simp only [hle, iff_false, not_not, atomMatroid_indep_iff,
        Set.ncard_insert_of_notMem haI I.toFinite, (atomMatroid_indep_iff L I).mp hI.indep,
        rank_atomSpan_insert_of_not_le hle]

/-- Canonical order isomorphism `L ≃o (atomMatroid L).Flat` sending `x : L` to the flat
`{a | a.1 ≤ x}` of atoms below `x`. -/
noncomputable def geometricLatticeOrderIsoFlat (L : Type u) [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] :
    L ≃o (atomMatroid L).Flat where
  toFun x :=
    ⟨{a : {a : L // IsAtom a} | a.1 ≤ x}, by
      rw [Matroid.isFlat_iff_closure_eq, atomMatroid_closure_eq]
      refine Set.Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
      · exact le_trans ha (atomSpan_le_iff.mpr fun b hb ↦ hb)
      · exact le_atomSpan_of_mem ha⟩
  invFun F := atomSpan L (F : Set {a : L // IsAtom a})
  left_inv x := by
    have hlub1 : IsLUB {c : L | IsAtom c ∧ c ≤ x} x := isLUB_atoms_le x
    have hlub2 : IsLUB {c : L | IsAtom c ∧ c ≤ x}
        (atomSpan L {a : {a : L // IsAtom a} | a.1 ≤ x}) := by
      have hset : Subtype.val '' {a : {a : L // IsAtom a} | a.1 ≤ x} =
          {c : L | IsAtom c ∧ c ≤ x} := by
        ext c
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨a, ha, hax, hac⟩ ↦ hac ▸ ⟨ha, hax⟩, fun ⟨hc, hcx⟩ ↦ ⟨c, hc, hcx, rfl⟩⟩
      simpa [hset] using isLUB_atomSpan L {a : {a : L // IsAtom a} | a.1 ≤ x}
    exact hlub2.unique hlub1
  right_inv F := by
    apply SetLike.coe_injective
    change {a : {a : L // IsAtom a} | a.1 ≤ atomSpan L (F : Set _)} = (F : Set _)
    rw [← atomMatroid_closure_eq, F.closure_coe]
  map_rel_iff' {x y} := by
    change ({a : {a : L // IsAtom a} | a.1 ≤ x} ⊆ {a | a.1 ≤ y}) ↔ x ≤ y
    refine ⟨fun h ↦ le_iff_atom_le_imp.mpr fun c hc hcx ↦ h (a := ⟨c, hc⟩) hcx,
      fun hxy a hax ↦ hax.trans hxy⟩

/-- Membership characterization for `geometricLatticeOrderIsoFlat`. -/
@[simp]
theorem mem_geometricLatticeOrderIsoFlat_iff {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L]
    (x : L) (a : {a : L // IsAtom a}) :
    a ∈ geometricLatticeOrderIsoFlat L x ↔ a.1 ≤ x := by
  rfl

/-- Inverse formula for `geometricLatticeOrderIsoFlat`. -/
@[simp]
theorem geometricLatticeOrderIsoFlat_symm_apply {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] (F : (atomMatroid L).Flat) :
    (geometricLatticeOrderIsoFlat L).symm F = atomSpan L (F : Set {a : L // IsAtom a}) := by
  rfl

/-- **Birkhoff–Mac Lane Cryptomorphism for Finite Geometric Lattices**: a finite bounded lattice
`L` is isomorphic to the flat lattice of a finite simple matroid if and only if `L` is atomistic
and upper semimodular. -/
theorem isGeometricLattice_iff_atomisticSemimodular (L : Type u)
    [Lattice L] [BoundedOrder L] [Finite L] :
    IsGeometricLattice L ↔ IsAtomistic L ∧ IsUpperModularLattice L := by
  refine ⟨fun ⟨α, _, M, _, ⟨e⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · exact ⟨(Order.OrderIso.isAtomistic_iff e).mpr (Matroid.Flat.instIsAtomistic (M := M)),
      (OrderIso.isUpperModularLattice_iff e).mpr (Matroid.Flat.instIsUpperModularLattice (M := M))⟩
  · exact ⟨{a : L // IsAtom a}, inferInstance, atomMatroid L, atomMatroid_simple L,
      ⟨geometricLatticeOrderIsoFlat L⟩⟩

/-! ### 3. Kurosh–Ore Invariant-Cardinality Theorem for Meet-Irreducible Decompositions -/

/-- A finite set `S : Finset L` is an *irredundant meet-irreducible decomposition* of `a : L` if
`S.inf id = a`, every `x ∈ S` is meet-irreducible (`InfIrred`), and removing any `x ∈ S` strictly
increases the meet. -/
def IsIrredundantInfIrredDecomp {L : Type*} [SemilatticeInf L] [OrderTop L]
    (a : L) (S : Finset L) : Prop :=
  let _ := Classical.decEq L
  S.inf id = a ∧ (∀ x ∈ S, InfIrred x) ∧ (∀ x ∈ S, (S.erase x).inf id ≠ a)

/-- Unfolding characterization of `IsIrredundantInfIrredDecomp` with `[DecidableEq L]`. -/
theorem isIrredundantInfIrredDecomp_iff {L : Type*} [SemilatticeInf L] [OrderTop L]
    [DecidableEq L] (a : L) (S : Finset L) :
    IsIrredundantInfIrredDecomp a S ↔
      S.inf id = a ∧ (∀ x ∈ S, InfIrred x) ∧ (∀ x ∈ S, (S.erase x).inf id ≠ a) := by
  simp only [IsIrredundantInfIrredDecomp]
  convert Iff.rfl

/-- The empty finset `∅` is an irredundant meet-irreducible decomposition of `a` iff `a = ⊤`. -/
@[simp]
theorem isIrredundantInfIrredDecomp_empty {L : Type*} [SemilatticeInf L] [OrderTop L] (a : L) :
    IsIrredundantInfIrredDecomp a ∅ ↔ a = ⊤ := by
  classical
  rw [isIrredundantInfIrredDecomp_iff]
  simp [eq_comm]

/-- A singleton `{x}` is an irredundant meet-irreducible decomposition of `a` iff `x = a` and `x`
is meet-irreducible. -/
theorem isIrredundantInfIrredDecomp_singleton {L : Type*} [SemilatticeInf L] [OrderTop L]
    (a x : L) :
    IsIrredundantInfIrredDecomp a {x} ↔ x = a ∧ InfIrred x := by
  classical
  rw [isIrredundantInfIrredDecomp_iff]
  refine ⟨fun ⟨hinf, hirr, _⟩ ↦ ⟨by simpa using hinf, hirr x (Finset.mem_singleton_self x)⟩,
    fun ⟨hx, hirr⟩ ↦ ⟨by simpa using hx, fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy]; exact hirr, fun y hy ↦ ?_⟩⟩
  rw [Finset.mem_singleton.mp hy, Finset.erase_singleton, Finset.inf_empty]
  intro htop
  exact hirr.not_isMax (by rw [hx, ← htop]; exact isMax_top)

/-- The only irredundant meet-irreducible decomposition of `⊤` is `∅`. -/
@[simp]
theorem isIrredundantInfIrredDecomp_top_iff {L : Type*} [SemilatticeInf L] [OrderTop L]
    (S : Finset L) :
    IsIrredundantInfIrredDecomp (⊤ : L) S ↔ S = ∅ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [isIrredundantInfIrredDecomp_iff] at h
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hle : (⊤ : L) ≤ x := h.1 ▸ Finset.inf_le hx
  exact (h.2.1 x hx).not_isMax (top_unique hle ▸ isMax_top)

private lemma finset_sup_map_toDual {L : Type*} [SemilatticeInf L] [OrderTop L]
    (S : Finset L) :
    (S.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding).sup id = OrderDual.toDual (S.inf id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.map_insert, Finset.sup_insert, Finset.inf_insert, id_eq, id_eq, ih]
    rfl

private lemma finset_map_erase_toDual {L : Type*} [DecidableEq L] [DecidableEq Lᵒᵈ]
    (S : Finset L) (x : L) :
    (S.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding).erase
        ((OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding x) =
      (S.erase x).map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding := by
  ext y
  simp [Finset.mem_erase]

/-- Order-dual equivalence between `IsIrredundantInfIrredDecomp` on `L` and
`OrderTheory.ClosureModular.IsIrredundantSupIrredDecomp` on `Lᵒᵈ`. -/
theorem isIrredundantInfIrredDecomp_iff_toDual {L : Type*} [SemilatticeInf L] [OrderTop L]
    (a : L) (S : Finset L) :
    IsIrredundantInfIrredDecomp a S ↔
      OrderTheory.ClosureModular.IsIrredundantSupIrredDecomp
        (OrderDual.toDual a) (S.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding) := by
  classical
  rw [isIrredundantInfIrredDecomp_iff, OrderTheory.ClosureModular.isIrredundantSupIrredDecomp_iff]
  refine ⟨fun ⟨hinf, hirr, hred⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hsup, hirr, hred⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [finset_sup_map_toDual, hinf]
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hirr x hx
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [finset_map_erase_toDual, finset_sup_map_toDual]
    exact fun h ↦ hred x hx (OrderDual.toDual.injective h)
  · rw [finset_sup_map_toDual] at hsup
    exact OrderDual.toDual.injective hsup
  · intro x hx
    exact hirr (OrderDual.toDual x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro x hx h
    have h' := hred ((OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding x)
      (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [finset_map_erase_toDual, finset_sup_map_toDual, h] at h'
    exact h' rfl

/-- Every element of a noetherian meet-semilattice with top (`WellFoundedGT L`) admits an
irredundant meet-irreducible decomposition. -/
theorem exists_irredundantInfIrredDecomp {L : Type*} [SemilatticeInf L] [OrderTop L]
    [WellFoundedGT L] (a : L) :
    ∃ S : Finset L, IsIrredundantInfIrredDecomp a S := by
  obtain ⟨T, hT⟩ :=
    OrderTheory.ClosureModular.exists_irredundantSupIrredDecomp (OrderDual.toDual a)
  let S : Finset L := T.map (OrderDual.ofDual : Lᵒᵈ ≃ L).toEmbedding
  have hmap : S.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding = T := by
    ext y
    simp [S]
  refine ⟨S, (isIrredundantInfIrredDecomp_iff_toDual a S).mpr ?_⟩
  rwa [hmap]

/-- **Kurosh–Ore Meet-Replacement Theorem**: in a modular lattice with top, if `S` is an
irredundant meet-irreducible decomposition of `a` and `T` is any meet-irreducible decomposition of
`a`, then every `x ∈ S` can be replaced by some `y ∈ T \ (S.erase x)` while preserving the meet `a`.
-/
theorem kuroshOre_meet_replacement {L : Type*} [Lattice L] [OrderTop L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT_inf : T.inf id = a) (hT_irr : ∀ y ∈ T, InfIrred y)
    {x : L} (hx : x ∈ S) :
    let _ := Classical.decEq L
    ∃ y ∈ T, y ∉ S.erase x ∧ (insert y (S.erase x)).inf id = a := by
  classical
  have hS_dual := (isIrredundantInfIrredDecomp_iff_toDual a S).mp hS
  have hT_sup : (T.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding).sup id = OrderDual.toDual a := by
    rw [finset_sup_map_toDual, hT_inf]
  have hT_irr_dual : ∀ y ∈ T.map (OrderDual.toDual : L ≃ Lᵒᵈ).toEmbedding, SupIrred y := by
    intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hT_irr z hz
  obtain ⟨y', hy'T, hy'not, hy'sup⟩ :=
    OrderTheory.ClosureModular.kuroshOre_replacement hS_dual hT_sup hT_irr_dual
      (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [Finset.mem_map] at hy'T
  obtain ⟨y, hyT, rfl⟩ := hy'T
  refine ⟨y, hyT, ?_, ?_⟩
  · intro hymem
    apply hy'not
    rw [finset_map_erase_toDual]
    exact Finset.mem_map.mpr ⟨y, hymem, rfl⟩
  · rw [finset_map_erase_toDual, ← Finset.map_insert, finset_sup_map_toDual] at hy'sup
    exact OrderDual.toDual.injective hy'sup

/-- **Kurosh–Ore Meet Equicardinality Theorem**: any two irredundant meet-irreducible
decompositions of the same element in a modular lattice with top have the same cardinality. -/
theorem kuroshOre_meet_card_eq {L : Type*} [Lattice L] [OrderTop L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT : IsIrredundantInfIrredDecomp a T) :
    S.card = T.card := by
  have hS' := (isIrredundantInfIrredDecomp_iff_toDual a S).mp hS
  have hT' := (isIrredundantInfIrredDecomp_iff_toDual a T).mp hT
  have hcard := OrderTheory.ClosureModular.kuroshOre_card_eq hS' hT'
  simpa using hcard

/-- **Kurosh–Ore Irredundant Meet-Replacement Theorem**: if `S` and `T` are irredundant
meet-irreducible decompositions of `a` in a modular lattice with top, then every `x ∈ S` can be
replaced by some `y ∈ T \ (S.erase x)` such that `insert y (S.erase x)` is again an irredundant
meet-irreducible decomposition of `a`. -/
theorem kuroshOre_irredundant_meet_replacement {L : Type*} [Lattice L] [OrderTop L]
    [IsModularLattice L] {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT : IsIrredundantInfIrredDecomp a T)
    {x : L} (hx : x ∈ S) :
    let _ := Classical.decEq L
    ∃ y ∈ T, y ∉ S.erase x ∧ IsIrredundantInfIrredDecomp a (insert y (S.erase x)) := by
  classical
  have hS' := (isIrredundantInfIrredDecomp_iff_toDual a S).mp hS
  have hT' := (isIrredundantInfIrredDecomp_iff_toDual a T).mp hT
  obtain ⟨y', hy'T, hy'not, hy'decomp⟩ :=
    OrderTheory.ClosureModular.kuroshOre_irredundant_replacement hS' hT'
      (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [Finset.mem_map] at hy'T
  obtain ⟨y, hyT, rfl⟩ := hy'T
  refine ⟨y, hyT, ?_, ?_⟩
  · intro hymem
    apply hy'not
    rw [finset_map_erase_toDual]
    exact Finset.mem_map.mpr ⟨y, hymem, rfl⟩
  · rw [finset_map_erase_toDual, ← Finset.map_insert] at hy'decomp
    exact (isIrredundantInfIrredDecomp_iff_toDual a (insert y (S.erase x))).mpr hy'decomp

/-- Unified **Kurosh–Ore Theorem for Irredundant Meet-Irreducible Decompositions**: in any modular
lattice with top, any two irredundant meet-irreducible decompositions `S, T` of `a` satisfy
`S.card = T.card` and the one-for-one irredundant replacement property. -/
theorem modularLattice_kuroshOre_irredundantMeetCard {L : Type*} [Lattice L] [OrderTop L]
    [IsModularLattice L] {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT : IsIrredundantInfIrredDecomp a T) :
    let _ := Classical.decEq L
    S.card = T.card ∧
      (∀ x ∈ S, ∃ y ∈ T, y ∉ S.erase x ∧ IsIrredundantInfIrredDecomp a (insert y (S.erase x))) :=
  ⟨kuroshOre_meet_card_eq hS hT, fun _ hx ↦ kuroshOre_irredundant_meet_replacement hS hT hx⟩

private lemma distrib_irredundantMeet_subset {L : Type*} [DistribLattice L] [OrderTop L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT : IsIrredundantInfIrredDecomp a T) : S ⊆ T := by
  classical
  rw [isIrredundantInfIrredDecomp_iff] at hS hT
  intro x hxS
  have hx_prime : InfPrime x := infPrime_iff_infIrred.mpr (hS.2.1 x hxS)
  have hle : T.inf id ≤ x := hT.1.symm ▸ hS.1 ▸ Finset.inf_le hxS
  obtain ⟨y, hyT, hyx⟩ := hx_prime.finset_inf_le.mp hle
  have hy_prime : InfPrime y := infPrime_iff_infIrred.mpr (hT.2.1 y hyT)
  have hle' : S.inf id ≤ y := hS.1.symm ▸ hT.1 ▸ Finset.inf_le hyT
  obtain ⟨x', hx'S, hx'y⟩ := hy_prime.finset_inf_le.mp hle'
  have hx'x : x' ≤ x := hx'y.trans hyx
  have hxx' : x = x' := by
    by_contra hne
    have hx'er : x' ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hx'S⟩
    have her_le_x : (S.erase x).inf id ≤ x := (Finset.inf_le hx'er).trans hx'x
    have her_eq : (S.erase x).inf id = a := by
      have hins := Finset.inf_insert (s := S.erase x) (b := x) (f := id)
      rw [Finset.insert_erase hxS, hS.1] at hins
      rw [id_eq, inf_eq_right.mpr her_le_x] at hins
      exact hins.symm
    exact hS.2.2 x hxS her_eq
  have hxy_eq : x = y := le_antisymm (hxx' ▸ hx'y) hyx
  rwa [hxy_eq]

/-- In a distributive lattice with top, every element has at most one irredundant meet-irreducible
decomposition. -/
theorem distribLattice_irredundantMeetDecomp_unique {L : Type*} [DistribLattice L] [OrderTop L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantInfIrredDecomp a S)
    (hT : IsIrredundantInfIrredDecomp a T) : S = T :=
  Finset.Subset.antisymm (distrib_irredundantMeet_subset hS hT)
    (distrib_irredundantMeet_subset hT hS)

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

private lemma sevenSemimodular_finite : Finite PaperLib.Order.SevenSemimodular := by
  refine Finite.of_injective (fun x : PaperLib.Order.SevenSemimodular ↦ match x with
    | .bot => (0 : Fin 7)
    | .a => 1
    | .b => 2
    | .u => 3
    | .v => 4
    | .w => 5
    | .top => 6) fun x y hxy ↦ ?_
  cases x <;> cases y
  all_goals first
    | rfl
    | exact absurd hxy (by decide)

-- Separation witness on `PaperLib.Order.SevenSemimodular`: upper semimodular, satisfies
-- Jordan–Dedekind and submodular rank, yet is neither modular, atomistic, nor geometric.
example :
    IsUpperModularLattice PaperLib.Order.SevenSemimodular ∧
    SatisfiesJordanDedekind PaperLib.Order.SevenSemimodular ∧
    (∀ x y : PaperLib.Order.SevenSemimodular,
      PaperLib.Order.rank (x ⊔ y) + PaperLib.Order.rank (x ⊓ y) ≤
        PaperLib.Order.rank x + PaperLib.Order.rank y) ∧
    ¬ IsModularLattice PaperLib.Order.SevenSemimodular ∧
    ¬ IsAtomistic PaperLib.Order.SevenSemimodular ∧
    ¬ IsGeometricLattice PaperLib.Order.SevenSemimodular := by
  have : Finite PaperLib.Order.SevenSemimodular := sevenSemimodular_finite
  have hS : IsUpperModularLattice PaperLib.Order.SevenSemimodular := inferInstance
  have hJD : SatisfiesJordanDedekind PaperLib.Order.SevenSemimodular :=
    isUpperModularLattice_satisfiesJordanDedekind PaperLib.Order.SevenSemimodular
  have hrank : ∀ x y : PaperLib.Order.SevenSemimodular,
      PaperLib.Order.rank (x ⊔ y) + PaperLib.Order.rank (x ⊓ y) ≤
        PaperLib.Order.rank x + PaperLib.Order.rank y :=
    fun x y ↦ PaperLib.Order.rank_sup_add_rank_inf_le x y
  have hnotMod : ¬ IsModularLattice PaperLib.Order.SevenSemimodular :=
    PaperLib.Order.SevenSemimodular.not_isModularLattice
  have hnotAtom : ¬ IsAtomistic PaperLib.Order.SevenSemimodular := by
    intro hatom
    have hle : PaperLib.Order.SevenSemimodular.u ≤ PaperLib.Order.SevenSemimodular.v := by
      refine le_iff_atom_le_imp.mpr fun c hc hcu ↦ ?_
      have hb_not : ¬ PaperLib.Order.SevenSemimodular.b ≤ PaperLib.Order.SevenSemimodular.u := by
        decide
      cases c with
      | bot => exact absurd rfl hc.ne_bot
      | a => decide
      | b => exact absurd hcu hb_not
      | u =>
        exfalso
        have hlt : PaperLib.Order.SevenSemimodular.a < PaperLib.Order.SevenSemimodular.u := by
          decide
        have habot := hc.2 _ hlt
        cases habot
      | v =>
        exfalso
        exact (by decide :
          ¬ PaperLib.Order.SevenSemimodular.v ≤ PaperLib.Order.SevenSemimodular.u) hcu
      | w =>
        exfalso
        exact (by decide :
          ¬ PaperLib.Order.SevenSemimodular.w ≤ PaperLib.Order.SevenSemimodular.u) hcu
      | top =>
        exfalso
        exact (by decide :
          ¬ PaperLib.Order.SevenSemimodular.top ≤ PaperLib.Order.SevenSemimodular.u) hcu
    exact (by decide : ¬ PaperLib.Order.SevenSemimodular.u ≤ PaperLib.Order.SevenSemimodular.v) hle
  have hnotGeo : ¬ IsGeometricLattice PaperLib.Order.SevenSemimodular := fun hgeo ↦
    hnotAtom
      ((isGeometricLattice_iff_atomisticSemimodular PaperLib.Order.SevenSemimodular).mp hgeo).1
  exact ⟨hS, hJD, hrank, hnotMod, hnotAtom, hnotGeo⟩

private noncomputable def boolProdOrderIsoFreeFlat :
    Bool × Bool ≃o (Matroid.freeOn (Set.univ : Set (Fin 2))).Flat where
  toFun p :=
    ⟨{i : Fin 2 | if i = 0 then p.1 = true else p.2 = true}, by
      rw [Matroid.isFlat_iff_closure_eq, Matroid.freeOn_closure_eq, Set.inter_univ]⟩
  invFun F :=
    let _ := Classical.propDecidable
    (if (0 : Fin 2) ∈ (F : Set (Fin 2)) then true else false,
     if (1 : Fin 2) ∈ (F : Set (Fin 2)) then true else false)
  left_inv p := by
    rcases p with ⟨b₀, b₁⟩
    cases b₀ <;> cases b₁ <;> simp
  right_inv F := by
    apply SetLike.coe_injective
    ext i
    fin_cases i <;> simp
  map_rel_iff' {p q} := by
    rcases p with ⟨a₀, a₁⟩
    rcases q with ⟨b₀, b₁⟩
    change ({i : Fin 2 | if i = 0 then a₀ = true else a₁ = true} ⊆
      {i : Fin 2 | if i = 0 then b₀ = true else b₁ = true}) ↔ (a₀ ≤ b₀ ∧ a₁ ≤ b₁)
    cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
      simp [Set.subset_def, Fin.forall_fin_two]

private lemma bool_prod_isCoatom_tf : IsCoatom ((true, false) : Bool × Bool) := by
  refine ⟨by decide, fun ⟨a, b⟩ hx ↦ ?_⟩
  rw [lt_iff_le_and_ne] at hx
  rcases hx with ⟨⟨h1, _⟩, hne⟩
  cases a <;> cases b
  all_goals first | rfl | exact absurd h1 (by decide) | exact absurd rfl hne

private lemma bool_prod_isCoatom_ft : IsCoatom ((false, true) : Bool × Bool) := by
  refine ⟨by decide, fun ⟨a, b⟩ hx ↦ ?_⟩
  rw [lt_iff_le_and_ne] at hx
  rcases hx with ⟨⟨_, h2⟩, hne⟩
  cases a <;> cases b
  all_goals first | rfl | exact absurd h2 (by decide) | exact absurd rfl hne

-- Finite geometric lattice and unique meet-irreducible decomposition witness on `Bool × Bool`,
-- realized explicitly via the simple free matroid on `Fin 2`.
example :
    IsGeometricLattice (Bool × Bool) ∧
    (IsAtomistic (Bool × Bool) ∧ IsUpperModularLattice (Bool × Bool)) ∧
    ((Matroid.freeOn (Set.univ : Set (Fin 2))).Simple ∧
      Nonempty ((Bool × Bool) ≃o (Matroid.freeOn (Set.univ : Set (Fin 2))).Flat)) ∧
    IsIrredundantInfIrredDecomp ((false, false) : Bool × Bool) {(true, false), (false, true)} ∧
    (∀ S : Finset (Bool × Bool),
      IsIrredundantInfIrredDecomp ((false, false) : Bool × Bool) S →
        S = {(true, false), (false, true)}) := by
  have hgeo : IsGeometricLattice (Bool × Bool) :=
    ⟨Fin 2, inferInstance, Matroid.freeOn (Set.univ : Set (Fin 2)),
      Matroid.freeOn_simple Set.univ, ⟨boolProdOrderIsoFreeFlat⟩⟩
  have has := (isGeometricLattice_iff_atomisticSemimodular (Bool × Bool)).mp hgeo
  have hdecomp : IsIrredundantInfIrredDecomp ((false, false) : Bool × Bool)
      {(true, false), (false, true)} := by
    rw [isIrredundantInfIrredDecomp_iff]
    refine ⟨by decide, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact bool_prod_isCoatom_tf.infIrred
      · exact bool_prod_isCoatom_ft.infIrred
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hne : ((true, false) : Bool × Bool) ∉
            ({(false, true)} : Finset (Bool × Bool)) := by decide
        rw [Finset.erase_insert hne, Finset.inf_singleton, id_eq]
        decide
      · rw [Finset.erase_insert_of_ne (by decide), Finset.erase_singleton]
        simp only [Finset.inf_insert, Finset.inf_empty, inf_top_eq, id_eq]
        decide
  refine ⟨hgeo, has, ⟨Matroid.freeOn_simple Set.univ, ⟨boolProdOrderIsoFreeFlat⟩⟩, hdecomp,
    fun S hS ↦ distribLattice_irredundantMeetDecomp_unique hS hdecomp⟩

private lemma modularM_fin_three_isAtom (i : Fin 3) :
    IsAtom (ModularM.atom i : ModularM (Fin 3)) := by
  refine ⟨(by rw [ModularM.bot_eq] at *; intro h; cases h), fun x hx ↦ ?_⟩
  cases x with
  | bot => rfl
  | atom j =>
    exfalso
    rcases hx with ⟨hle, hnot⟩
    rcases hle with h | h | h
    · cases h
    · cases h
    · exact hnot (Or.inr (Or.inr h.symm))
  | top =>
    exfalso
    have hle : (ModularM.top : ModularM (Fin 3)) ≤ ModularM.atom i := hx.le
    rw [ModularM.le_def] at hle
    rcases hle with h | h | h <;> cases h

private lemma modularM_fin_three_isCoatom (i : Fin 3) :
    IsCoatom (ModularM.atom i : ModularM (Fin 3)) := by
  refine ⟨(by rw [ModularM.top_eq] at *; intro h; cases h), fun x hx ↦ ?_⟩
  cases x with
  | bot =>
    exfalso
    have hle : ModularM.atom i ≤ (ModularM.bot : ModularM (Fin 3)) := hx.le
    rw [ModularM.le_def] at hle
    rcases hle with h | h | h <;> cases h
  | atom j =>
    exfalso
    rcases hx with ⟨hle, hnot⟩
    rcases hle with h | h | h
    · cases h
    · cases h
    · exact hnot (Or.inr (Or.inr h.symm))
  | top => rfl

private lemma modularM_fin_three_isAtomistic : IsAtomistic (ModularM (Fin 3)) := by
  refine ⟨fun b ↦ ?_⟩
  cases b with
  | bot =>
    refine ⟨∅, ?_, fun _ h ↦ h.elim⟩
    rw [← ModularM.bot_eq]
    exact isLUB_empty
  | atom i =>
    refine ⟨{ModularM.atom i}, isLUB_singleton, fun a ha ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact modularM_fin_three_isAtom i
  | top =>
    refine ⟨{ModularM.atom 0, ModularM.atom 1}, ⟨?_, ?_⟩, fun a ha ↦ ?_⟩
    · intro x hx
      rcases hx with rfl | rfl <;> exact le_top
    · intro u hu
      have h0 : ModularM.atom (0 : Fin 3) ≤ u := hu (Set.mem_insert _ _)
      have h1 : ModularM.atom (1 : Fin 3) ≤ u := hu (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hsup : ModularM.atom (0 : Fin 3) ⊔ ModularM.atom 1 ≤ u := sup_le h0 h1
      rwa [ModularM.atom_sup_atom_of_ne (by decide)] at hsup
    · rcases ha with rfl | rfl
      · exact modularM_fin_three_isAtom 0
      · exact modularM_fin_three_isAtom 1

private lemma modularM_fin_three_decomp_bot {i j : Fin 3} (hij : i ≠ j) :
    IsIrredundantInfIrredDecomp (⊥ : ModularM (Fin 3)) {ModularM.atom i, ModularM.atom j} := by
  rw [isIrredundantInfIrredDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [ModularM.atom_inf_atom_of_ne hij]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (modularM_fin_three_isCoatom i).infIrred
    · exact (modularM_fin_three_isCoatom j).infIrred
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have hne : (ModularM.atom i : ModularM (Fin 3)) ∉
          ({ModularM.atom j} : Finset (ModularM (Fin 3))) := by
        simp [hij]
      rw [Finset.erase_insert hne, Finset.inf_singleton, id_eq]
      exact (modularM_fin_three_isAtom j).ne_bot
    · have hne : (ModularM.atom i : ModularM (Fin 3)) ≠ ModularM.atom j := fun h ↦
        hij (ModularM.atom.inj h)
      rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]
      simp only [Finset.inf_insert, Finset.inf_empty, inf_top_eq, id_eq]
      exact (modularM_fin_three_isAtom i).ne_bot

-- Diamond witness `ModularM (Fin 3)`: finite geometric and modular lattice, not distributive,
-- with two distinct irredundant meet-irreducible decompositions `{atom 0, atom 1}` and
-- `{atom 0, atom 2}` of `⊥` having common Kurosh–Ore cardinality `2`.
example :
    IsGeometricLattice (ModularM (Fin 3)) ∧
    IsModularLattice (ModularM (Fin 3)) ∧
    (¬ ∀ x y z : ModularM (Fin 3), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ∧
    IsIrredundantInfIrredDecomp (⊥ : ModularM (Fin 3)) {ModularM.atom 0, ModularM.atom 1} ∧
    IsIrredundantInfIrredDecomp (⊥ : ModularM (Fin 3)) {ModularM.atom 0, ModularM.atom 2} ∧
    ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))) ≠
      {ModularM.atom 0, ModularM.atom 2} ∧
    (({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))).card =
      ({ModularM.atom 0, ModularM.atom 2} : Finset (ModularM (Fin 3))).card ∧
      ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))).card = 2) := by
  have : Finite (ModularM (Fin 3)) := by
    refine Finite.of_injective (fun x : ModularM (Fin 3) ↦ match x with
      | .bot => (0 : Fin 5)
      | .atom i => ⟨i.val + 1, by omega⟩
      | .top => 4) fun x y hxy ↦ ?_
    cases x <;> cases y <;> simp only [Fin.ext_iff] at hxy
    all_goals first
      | rfl
      | omega
      | exact congrArg ModularM.atom (Fin.ext (by omega))
  have : IsAtomistic (ModularM (Fin 3)) := modularM_fin_three_isAtomistic
  have hgeo : IsGeometricLattice (ModularM (Fin 3)) :=
    (isGeometricLattice_iff_atomisticSemimodular (ModularM (Fin 3))).mpr
      ⟨inferInstance, inferInstance⟩
  have hD1 := modularM_fin_three_decomp_bot (by decide : (0 : Fin 3) ≠ 1)
  have hD2 := modularM_fin_three_decomp_bot (by decide : (0 : Fin 3) ≠ 2)
  have hne_sets : ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))) ≠
      {ModularM.atom 0, ModularM.atom 2} := by
    intro heq
    have hmem : (ModularM.atom 1 : ModularM (Fin 3)) ∈
        ({ModularM.atom 0, ModularM.atom 2} : Finset (ModularM (Fin 3))) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> cases h
  have hcard12 : ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))).card =
      ({ModularM.atom 0, ModularM.atom 2} : Finset (ModularM (Fin 3))).card :=
    kuroshOre_meet_card_eq hD1 hD2
  have hcard2 : ({ModularM.atom 0, ModularM.atom 1} : Finset (ModularM (Fin 3))).card = 2 := by
    decide
  refine ⟨hgeo, inferInstance, ?_, hD1, hD2, hne_sets, hcard12, hcard2⟩
  push Not
  exact ModularM.not_distrib_fin_three

end PaperLib.Order.ModularLattice
