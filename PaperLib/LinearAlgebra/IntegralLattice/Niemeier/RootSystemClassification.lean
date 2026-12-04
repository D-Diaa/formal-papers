/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Pi
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Glue.Table
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.RootSystems
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.GlueAlphabet.CosetMinimum
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Glued
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.Module.ZLattice.RealModel
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph

/-!
# Root-Sublattice Classification of Rank-24 Even Unimodular Lattices

This module establishes the three algebraic and geometric pillars of Venkov's classification of
rootful rank-24 positive-definite even unimodular lattices (Niemeier lattices):

1. **Equal-Coxeter Diophantine classification** (`PaperLib.NiemeierClassification`): every list of
   valid simply-laced ADE components of total rank `24` whose components share a common Coxeter
   number `h` (in the sense `numRoots = rank * h`) agrees as a multiset with the component list of
   one of the `23` `TauCeti.RootfulNiemeierType`s.
2. **ADE orthogonal decomposition** (`PaperLib.IntegralLattice.exists_ade_rootLattice_isometry`):
   every positive-definite even integral lattice generated over `ℤ` by its norm-`2` vectors is
   isometric to a finite orthogonal sum `IntegralLattice.pi` of valid simply-laced ADE root
   lattices `t.rootLattice ht`.
3. **Niemeier root-system and glue-subgroup extraction**
   (`PaperLib.IntegralLattice.exists_gluedLattice_isometry_of_venkov`): for any rank-`24`
   positive-definite even unimodular lattice `L` with nonempty root set satisfying Venkov's
   `2`-design identity, `L` is isometric to `DynkinType.gluedLattice` for one of the `23`
   `TauCeti.RootfulNiemeierType`s `r` and a Lagrangian glue subgroup `H ≤ r.glueModule` whose
   nonzero words all have coset minimum norm at least `4`.

## Main results

* `PaperLib.NiemeierClassification.exists_rootfulNiemeierType_of_equal_coxeter`: the equal-Coxeter
  rank-`24` Diophantine classification into the `23` `TauCeti.RootfulNiemeierType`s.
* `PaperLib.IntegralLattice.exists_ade_rootLattice_isometry`: ADE orthogonal decomposition of any
  positive-definite even integral root lattice.
* `PaperLib.IntegralLattice.exists_gluedLattice_isometry_of_venkov`: extraction of a
  `TauCeti.RootfulNiemeierType` and a root-free Lagrangian glue subgroup realizing any rootful
  rank-`24` even unimodular lattice satisfying Venkov's identity as a glued ADE lattice.
-/

public section

open scoped InnerProductSpace BigOperators

/-! ## Section 1: Equal-Coxeter Diophantine Classification -/

namespace PaperLib.NiemeierClassification

open TauCeti

private lemma rank_le_sum_of_mem {cs : List DynkinType.Component} {c : DynkinType.Component}
    (hc : c ∈ cs) : c.rank ≤ (cs.map DynkinType.Component.rank).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hc)

private lemma coxeter_cases {c : DynkinType.Component} {h : ℕ}
    (hcox : c.1.numRoots = c.rank * h) :
    (c.1 = .A (h - 1) ∧ 2 ≤ h) ∨
    (c.1 = .D (h / 2 + 1) ∧ 6 ≤ h ∧ h % 2 = 0) ∨
    (c.1 = .E6 ∧ h = 12) ∨
    (c.1 = .E7 ∧ h = 18) ∨
    (c.1 = .E8 ∧ h = 30) := by
  rcases c with ⟨t, hv, hsl⟩
  cases t with
  | A n =>
    have hn : 1 ≤ n := DynkinType.valid_A.mp hv
    simp only [DynkinType.numRoots_A, DynkinType.Component.rank, DynkinType.rank_A] at hcox
    have hh : n + 1 = h := Nat.mul_left_cancel (by omega : 0 < n) hcox
    left; exact ⟨congrArg DynkinType.A (by omega), by omega⟩
  | D n =>
    have hn : 4 ≤ n := DynkinType.valid_D.mp hv
    simp only [DynkinType.numRoots_D, DynkinType.Component.rank, DynkinType.rank_D] at hcox
    have hmul : n * (2 * (n - 1)) = n * h := by rw [← hcox]; ring
    have hh : 2 * (n - 1) = h := Nat.mul_left_cancel (by omega : 0 < n) hmul
    right; left; exact ⟨congrArg DynkinType.D (by omega), by omega, by omega⟩
  | E6 =>
    simp only [DynkinType.numRoots_E6, DynkinType.Component.rank, DynkinType.rank_E6] at hcox
    right; right; left; exact ⟨rfl, by omega⟩
  | E7 =>
    simp only [DynkinType.numRoots_E7, DynkinType.Component.rank, DynkinType.rank_E7] at hcox
    right; right; right; left; exact ⟨rfl, by omega⟩
  | E8 =>
    simp only [DynkinType.numRoots_E8, DynkinType.Component.rank, DynkinType.rank_E8] at hcox
    right; right; right; right; exact ⟨rfl, by omega⟩
  | B _ | C _ | F4 | G2 => simp at hsl

private lemma coxeter_bounds {cs : List DynkinType.Component}
    (hrank : (cs.map DynkinType.Component.rank).sum = 24) {h : ℕ}
    (hcox : ∀ c ∈ cs, c.1.numRoots = c.rank * h) :
    2 ≤ h ∧ h ≤ 46 := by
  have hne : cs ≠ [] := by
    rintro rfl; simp at hrank
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
  have hcr : c.rank ≤ 24 := hrank ▸ rank_le_sum_of_mem hc
  rcases coxeter_cases (hcox c hc) with ⟨ht, hh⟩ | ⟨ht, hh, hev⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
  · have : c.rank = h - 1 := by simp [DynkinType.Component.rank, ht]
    omega
  · have : c.rank = h / 2 + 1 := by simp [DynkinType.Component.rank, ht]
    omega
  · omega
  · omega
  · omega

private abbrev compA (n : ℕ) (hn : 1 ≤ n) : DynkinType.Component :=
  ⟨.A n, DynkinType.valid_A.mpr hn, DynkinType.isSimplyLaced_A n⟩

private abbrev compD (n : ℕ) (hn : 4 ≤ n) : DynkinType.Component :=
  ⟨.D n, DynkinType.valid_D.mpr hn, DynkinType.isSimplyLaced_D n⟩

private abbrev compE6 : DynkinType.Component :=
  ⟨.E6, DynkinType.valid_E6, DynkinType.isSimplyLaced_E6⟩

private abbrev compE7 : DynkinType.Component :=
  ⟨.E7, DynkinType.valid_E7, DynkinType.isSimplyLaced_E7⟩

private abbrev compE8 : DynkinType.Component :=
  ⟨.E8, DynkinType.valid_E8, DynkinType.isSimplyLaced_E8⟩

private lemma multiset_eq_of_support_one {α : Type*} [DecidableEq α] (m : Multiset α)
    (a : α) (hsup : ∀ x ∈ m, x = a) :
    m = Multiset.replicate (m.count a) a := by
  ext x
  rw [Multiset.count_replicate]
  by_cases h1 : a = x
  · subst h1; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    exact Multiset.count_eq_zero.mpr fun hm ↦ h1 (hsup x hm).symm

private lemma multiset_eq_of_support_two {α : Type*} [DecidableEq α] (m : Multiset α)
    (a b : α) (hab : a ≠ b) (hsup : ∀ x ∈ m, x = a ∨ x = b) :
    m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : a = x
  · subst h1; simp [hab.symm]
  · by_cases h2 : b = x
    · subst h2; simp [hab]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
      exact Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases hsup x hm with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl

private lemma multiset_eq_of_support_three {α : Type*} [DecidableEq α] (m : Multiset α)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsup : ∀ x ∈ m, x = a ∨ x = b ∨ x = c) :
    m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b +
      Multiset.replicate (m.count c) c := by
  ext x
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : a = x
  · subst h1; simp [hab.symm, hac.symm]
  · by_cases h2 : b = x
    · subst h2; simp [hab, hbc.symm]
    · by_cases h3 : c = x
      · subst h3; simp [hac, hbc]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h3, add_zero, add_zero]
        exact Multiset.count_eq_zero.mpr fun hm ↦ by
          rcases hsup x hm with rfl | rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
          · exact h3 rfl

private lemma sum_rank_of_eq_one {m : Multiset DynkinType.Component} {a : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a) :
    (m.map DynkinType.Component.rank).sum = m.count a * a.rank := by
  conv_lhs => rw [hm]
  simp

private lemma sum_rank_of_eq_two {m : Multiset DynkinType.Component} {a b : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b) :
    (m.map DynkinType.Component.rank).sum = m.count a * a.rank + m.count b * b.rank := by
  conv_lhs => rw [hm]
  simp

private lemma sum_rank_of_eq_three {m : Multiset DynkinType.Component}
    {a b c : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b +
      Multiset.replicate (m.count c) c) :
    (m.map DynkinType.Component.rank).sum =
      m.count a * a.rank + m.count b * b.rank + m.count c * c.rank := by
  conv_lhs => rw [hm]
  simp

private lemma finish_one {m : Multiset DynkinType.Component} {a : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a) (r : RootfulNiemeierType)
    (t₁ : DynkinType) (ht₁ : a.1 = t₁) (k : ℕ) (hk : m.count a = k)
    (hr : List.replicate k t₁ = r.components.map Subtype.val) :
    ∃ r' : RootfulNiemeierType, m = (r'.components : Multiset DynkinType.Component) := by
  refine ⟨r, Multiset.map_injective Subtype.val_injective ?_⟩
  rw [hm, hk, Multiset.map_replicate, ht₁, Multiset.map_coe, ← Multiset.coe_replicate]
  exact congrArg (fun l : List DynkinType ↦ (l : Multiset DynkinType)) hr

private lemma finish_two {m : Multiset DynkinType.Component} {a b : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b)
    (r : RootfulNiemeierType) (t₁ t₂ : DynkinType) (ht₁ : a.1 = t₁) (ht₂ : b.1 = t₂)
    (ka kb : ℕ) (hka : m.count a = ka) (hkb : m.count b = kb)
    (hr : List.replicate ka t₁ ++ List.replicate kb t₂ = r.components.map Subtype.val) :
    ∃ r' : RootfulNiemeierType, m = (r'.components : Multiset DynkinType.Component) := by
  refine ⟨r, Multiset.map_injective Subtype.val_injective ?_⟩
  rw [hm, hka, hkb, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
    ht₁, ht₂, Multiset.map_coe, ← Multiset.coe_replicate, ← Multiset.coe_replicate,
    Multiset.coe_add]
  exact congrArg (fun l : List DynkinType ↦ (l : Multiset DynkinType)) hr

private lemma finish_three {m : Multiset DynkinType.Component} {a b c : DynkinType.Component}
    (hm : m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b +
      Multiset.replicate (m.count c) c)
    (r : RootfulNiemeierType) (t₁ t₂ t₃ : DynkinType)
    (ht₁ : a.1 = t₁) (ht₂ : b.1 = t₂) (ht₃ : c.1 = t₃)
    (ka kb kc : ℕ) (hka : m.count a = ka) (hkb : m.count b = kb) (hkc : m.count c = kc)
    (hr : List.replicate ka t₁ ++ List.replicate kb t₂ ++ List.replicate kc t₃ =
      r.components.map Subtype.val) :
    ∃ r' : RootfulNiemeierType, m = (r'.components : Multiset DynkinType.Component) := by
  refine ⟨r, Multiset.map_injective Subtype.val_injective ?_⟩
  rw [hm, hka, hkb, hkc, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, Multiset.map_replicate, ht₁, ht₂, ht₃, Multiset.map_coe,
    ← Multiset.coe_replicate, ← Multiset.coe_replicate, ← Multiset.coe_replicate,
    Multiset.coe_add, Multiset.coe_add]
  exact congrArg (fun l : List DynkinType ↦ (l : Multiset DynkinType)) hr

private lemma comp_ne_of_val_ne {a b : DynkinType.Component} (h : a.1 ≠ b.1) : a ≠ b :=
  fun hab ↦ h (congrArg Subtype.val hab)

private lemma equal_coxeter_h12 {m : Multiset DynkinType.Component}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * 12) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have hsup : ∀ x ∈ m, x = compA 11 (by decide) ∨ x = compD 7 (by decide) ∨ x = compE6 :=
    fun x hx ↦ by
      rcases coxeter_cases (hcox x hx) with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · right; right; exact Subtype.ext h
      · omega
      · omega
  have hm := multiset_eq_of_support_three m (compA 11 (by decide)) (compD 7 (by decide)) compE6
    (comp_ne_of_val_ne (by simp)) (comp_ne_of_val_ne (by simp))
    (comp_ne_of_val_ne (by simp)) hsup
  have hrank : m.count (compA 11 (by decide)) * 11 + m.count (compD 7 (by decide)) * 7 +
      m.count compE6 * 6 = 24 := by
    simpa [compA, compD, compE6, DynkinType.Component.rank] using
      (sum_rank_of_eq_three hm).symm.trans hsum
  have hsol : ∀ na nd ne, na * 11 + nd * 7 + ne * 6 = 24 →
      (na = 1 ∧ nd = 1 ∧ ne = 1) ∨ (na = 0 ∧ nd = 0 ∧ ne = 4) := by
    intro na nd ne h
    have : na ≤ 2 := by omega
    interval_cases na <;> omega
  rcases hsol _ _ _ hrank with ⟨ha, hd, he⟩ | ⟨ha, hd, he⟩
  · exact finish_three hm .a11d7e6 (.A 11) (.D 7) .E6 rfl rfl rfl 1 1 1 ha hd he rfl
  · exact finish_three hm .e6Fourth (.A 11) (.D 7) .E6 rfl rfl rfl 0 0 4 ha hd he rfl

private lemma equal_coxeter_h18 {m : Multiset DynkinType.Component}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * 18) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have hsup : ∀ x ∈ m, x = compA 17 (by decide) ∨ x = compD 10 (by decide) ∨ x = compE7 :=
    fun x hx ↦ by
      rcases coxeter_cases (hcox x hx) with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · omega
      · right; right; exact Subtype.ext h
      · omega
  have hm := multiset_eq_of_support_three m (compA 17 (by decide)) (compD 10 (by decide)) compE7
    (comp_ne_of_val_ne (by simp)) (comp_ne_of_val_ne (by simp))
    (comp_ne_of_val_ne (by simp)) hsup
  have hrank : m.count (compA 17 (by decide)) * 17 + m.count (compD 10 (by decide)) * 10 +
      m.count compE7 * 7 = 24 := by
    simpa [compA, compD, compE7, DynkinType.Component.rank] using
      (sum_rank_of_eq_three hm).symm.trans hsum
  have hsol : ∀ na nd ne, na * 17 + nd * 10 + ne * 7 = 24 →
      (na = 1 ∧ nd = 0 ∧ ne = 1) ∨ (na = 0 ∧ nd = 1 ∧ ne = 2) := by
    intro na nd ne h
    have : na ≤ 1 := by omega
    interval_cases na <;> omega
  rcases hsol _ _ _ hrank with ⟨ha, hd, he⟩ | ⟨ha, hd, he⟩
  · exact finish_three hm .a17e7 (.A 17) (.D 10) .E7 rfl rfl rfl 1 0 1 ha hd he rfl
  · exact finish_three hm .d10e7Squared (.A 17) (.D 10) .E7 rfl rfl rfl 0 1 2 ha hd he rfl

private lemma equal_coxeter_h30 {m : Multiset DynkinType.Component}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * 30) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have hsup : ∀ x ∈ m, x = compD 16 (by decide) ∨ x = compE8 := fun x hx ↦ by
    have hxr : x.rank ≤ 24 := hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)
    rcases coxeter_cases (hcox x hx) with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exfalso; simp [DynkinType.Component.rank, h] at hxr
    · left; exact Subtype.ext h
    · omega
    · omega
    · right; exact Subtype.ext h
  have hm := multiset_eq_of_support_two m (compD 16 (by decide)) compE8
    (comp_ne_of_val_ne (by simp)) hsup
  have hrank : m.count (compD 16 (by decide)) * 16 + m.count compE8 * 8 = 24 := by
    simpa [compD, compE8, DynkinType.Component.rank] using
      (sum_rank_of_eq_two hm).symm.trans hsum
  have hsol : (m.count (compD 16 (by decide)) = 1 ∧ m.count compE8 = 1) ∨
      (m.count (compD 16 (by decide)) = 0 ∧ m.count compE8 = 3) := by omega
  rcases hsol with ⟨hd, he⟩ | ⟨hd, he⟩
  · exact finish_two hm .d16e8 (.D 16) .E8 rfl rfl 1 1 hd he rfl
  · exact finish_two hm .e8Cubed (.D 16) .E8 rfl rfl 0 3 hd he rfl

private lemma equal_coxeter_only_A {m : Multiset DynkinType.Component} {h : ℕ}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * h)
    (hh2 : 2 ≤ h) (hh25 : h ≤ 25)
    (hnoD : h < 6 ∨ h % 2 ≠ 0) (h12 : h ≠ 12) (h18 : h ≠ 18) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have hsup : ∀ x ∈ m, x = compA (h - 1) (by omega) := fun x hx ↦ by
    rcases coxeter_cases (hcox x hx) with ⟨ht, _⟩ | ⟨_, h6, hev⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    · exact Subtype.ext ht
    · omega
    · omega
    · omega
    · omega
  have hm := multiset_eq_of_support_one m (compA (h - 1) (by omega)) hsup
  have hrank : m.count (compA (h - 1) (by omega)) * (h - 1) = 24 := by
    simpa [compA, DynkinType.Component.rank] using (sum_rank_of_eq_one hm).symm.trans hsum
  have hcases : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 13 ∨ h = 25 := by
    have : ∀ k, k * (h - 1) = 24 →
        h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 13 ∨ h = 25 := by
      intro k hk; interval_cases h <;> omega
    exact this _ hrank
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finish_one hm .a1TwentyFourth (.A 1) rfl 24 (by omega) rfl
  · exact finish_one hm .a2Twelfth (.A 2) rfl 12 (by omega) rfl
  · exact finish_one hm .a3Eighth (.A 3) rfl 8 (by omega) rfl
  · exact finish_one hm .a4Sixth (.A 4) rfl 6 (by omega) rfl
  · exact finish_one hm .a6Fourth (.A 6) rfl 4 (by omega) rfl
  · exact finish_one hm .a8Cubed (.A 8) rfl 3 (by omega) rfl
  · exact finish_one hm .a12Squared (.A 12) rfl 2 (by omega) rfl
  · exact finish_one hm .a24 (.A 24) rfl 1 (by omega) rfl

private lemma equal_coxeter_AD_small {m : Multiset DynkinType.Component} {h : ℕ}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * h)
    (hh6 : 6 ≤ h) (hh24 : h ≤ 24) (hev : h % 2 = 0) (h12 : h ≠ 12) (h18 : h ≠ 18) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have had : compA (h - 1) (by omega) ≠ compD (h / 2 + 1) (by omega) :=
    comp_ne_of_val_ne (by simp)
  have hsup : ∀ x ∈ m, x = compA (h - 1) (by omega) ∨ x = compD (h / 2 + 1) (by omega) :=
    fun x hx ↦ by
      rcases coxeter_cases (hcox x hx) with ⟨ht, _⟩ | ⟨ht, _, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
      · left; exact Subtype.ext ht
      · right; exact Subtype.ext ht
      · omega
      · omega
      · omega
  have hm := multiset_eq_of_support_two m (compA (h - 1) (by omega))
    (compD (h / 2 + 1) (by omega)) had hsup
  have hrank : m.count (compA (h - 1) (by omega)) * (h - 1) +
      m.count (compD (h / 2 + 1) (by omega)) * (h / 2 + 1) = 24 := by
    simpa [compA, compD, DynkinType.Component.rank] using
      (sum_rank_of_eq_two hm).symm.trans hsum
  have hcases : h = 6 ∨ h = 8 ∨ h = 10 ∨ h = 14 ∨ h = 16 ∨ h = 22 := by
    have : ∀ ka kd, ka * (h - 1) + kd * (h / 2 + 1) = 24 →
        h = 6 ∨ h = 8 ∨ h = 10 ∨ h = 14 ∨ h = 16 ∨ h = 22 := by
      intro ka kd hk; interval_cases h <;> omega
    exact this _ _ hrank
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hsol : ∀ na nd, na * 5 + nd * 4 = 24 → (na = 4 ∧ nd = 1) ∨ (na = 0 ∧ nd = 6) := by
      intro na nd h
      have : na ≤ 4 := by omega
      interval_cases na <;> omega
    rcases hsol _ _ hrank with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · exact finish_two hm .a5FourthD4 (.A 5) (.D 4) rfl rfl 4 1 ha hd rfl
    · exact finish_two hm .d4Sixth (.A 5) (.D 4) rfl rfl 0 6 ha hd rfl
  · exact finish_two hm .a7SquaredD5Squared (.A 7) (.D 5) rfl rfl 2 2 (by omega) (by omega) rfl
  · have hsol : ∀ na nd, na * 9 + nd * 6 = 24 → (na = 2 ∧ nd = 1) ∨ (na = 0 ∧ nd = 4) := by
      intro na nd h
      have : na ≤ 2 := by omega
      interval_cases na <;> omega
    rcases hsol _ _ hrank with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · exact finish_two hm .a9SquaredD6 (.A 9) (.D 6) rfl rfl 2 1 ha hd rfl
    · exact finish_two hm .d6Fourth (.A 9) (.D 6) rfl rfl 0 4 ha hd rfl
  · exact finish_two hm .d8Cubed (.A 13) (.D 8) rfl rfl 0 3 (by omega) (by omega) rfl
  · exact finish_two hm .a15d9 (.A 15) (.D 9) rfl rfl 1 1 (by omega) (by omega) rfl
  · exact finish_two hm .d12Squared (.A 21) (.D 12) rfl rfl 0 2 (by omega) (by omega) rfl

private lemma equal_coxeter_only_D_large {m : Multiset DynkinType.Component} {h : ℕ}
    (hsum : (m.map DynkinType.Component.rank).sum = 24)
    (hcox : ∀ c ∈ m, c.1.numRoots = c.rank * h)
    (hh26 : 26 ≤ h) (hh46 : h ≤ 46) (h30 : h ≠ 30) :
    ∃ r : RootfulNiemeierType, m = (r.components : Multiset DynkinType.Component) := by
  have hev : h % 2 = 0 := by
    have hne : m ≠ 0 := by rintro rfl; simp at hsum
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hcr : c.rank ≤ 24 := hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hc)
    rcases coxeter_cases (hcox c hc) with ⟨ht, _⟩ | ⟨_, _, hev⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    · exfalso
      have : c.rank = h - 1 := by simp [DynkinType.Component.rank, ht]
      omega
    · exact hev
    · omega
    · omega
    · omega
  have hsup : ∀ x ∈ m, x = compD (h / 2 + 1) (by omega) := fun x hx ↦ by
    have hxr : x.rank ≤ 24 := hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)
    rcases coxeter_cases (hcox x hx) with ⟨ht, _⟩ | ⟨ht, _, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩
    · exfalso
      have : x.rank = h - 1 := by simp [DynkinType.Component.rank, ht]
      omega
    · exact Subtype.ext ht
    · omega
    · omega
    · omega
  have hm := multiset_eq_of_support_one m (compD (h / 2 + 1) (by omega)) hsup
  have hrank : m.count (compD (h / 2 + 1) (by omega)) * (h / 2 + 1) = 24 := by
    simpa [compD, DynkinType.Component.rank] using (sum_rank_of_eq_one hm).symm.trans hsum
  have hcnt : m.count (compD (h / 2 + 1) (by omega)) = 1 := by
    have hge : 14 ≤ h / 2 + 1 := by omega
    nlinarith
  have hh46' : h = 46 := by
    rw [hcnt, one_mul] at hrank
    omega
  subst hh46'
  exact finish_one hm .d24 (.D 24) rfl 1 hcnt rfl

/-- **Equal-Coxeter classification of rank-24 ADE root systems**: any list of valid simply-laced
ADE components whose ranks sum to `24` and whose components all share a common Coxeter number
agrees as a multiset with the component list of one of the `23` `TauCeti.RootfulNiemeierType`s. -/
theorem exists_rootfulNiemeierType_of_equal_coxeter
    (cs : List DynkinType.Component)
    (hrank : (cs.map DynkinType.Component.rank).sum = 24)
    (hcox : ∃ h : ℕ, ∀ c ∈ cs, c.1.numRoots = c.rank * h) :
    ∃ r : RootfulNiemeierType,
      (cs : Multiset DynkinType.Component) = (r.components : Multiset DynkinType.Component) := by
  obtain ⟨h, hcox⟩ := hcox
  obtain ⟨hh2, hh46⟩ := coxeter_bounds hrank hcox
  let m : Multiset DynkinType.Component := (cs : Multiset DynkinType.Component)
  have hsum : (m.map DynkinType.Component.rank).sum = 24 := by simpa [m] using hrank
  have hcoxm : ∀ c ∈ m, c.1.numRoots = c.rank * h := fun c hc ↦ hcox c (Multiset.mem_coe.mp hc)
  by_cases h12 : h = 12
  · subst h12; exact equal_coxeter_h12 hsum hcoxm
  by_cases h18 : h = 18
  · subst h18; exact equal_coxeter_h18 hsum hcoxm
  by_cases h30 : h = 30
  · subst h30; exact equal_coxeter_h30 hsum hcoxm
  by_cases hbig : 26 ≤ h
  · exact equal_coxeter_only_D_large hsum hcoxm hbig hh46 h30
  by_cases hnoD : h < 6 ∨ h % 2 ≠ 0
  · exact equal_coxeter_only_A hsum hcoxm hh2 (by omega) hnoD h12 h18
  · exact equal_coxeter_AD_small hsum hcoxm (by omega) (by omega) (by omega) h12 h18

end PaperLib.NiemeierClassification

/-! ## Section 2: ADE Orthogonal Decomposition of Positive-Definite Even Root Lattices -/

namespace PaperLib.IntegralLattice

open PaperLib TauCeti TauCeti.IntegralLattice

universe u

private lemma isEvenRootLattice_realModel {V : Type u} [AddCommGroup V] [Module ℚ V]
    (M : IntegralLattice V) (hPos : M.IsPosDef) (hEven : M.IsEven)
    (hRoot : Submodule.span ℤ ((fun x : M ↦ (x : V)) '' M.vectorsOfNorm 2) = M.carrier) :
    (M.realModel hPos).IsEvenRootLattice := by
  rw [Submodule.isEvenRootLattice_def]
  refine ⟨(inferInstance : IsZLattice ℝ (M.realModel hPos)).span_top, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := (M.mem_realModel_iff hPos).mp hx
    obtain ⟨v, hv, rfl⟩ := (M.mem_realModel_iff hPos).mp hy
    refine ⟨M.integralForm ⟨u, hu⟩ ⟨v, hv⟩, ?_⟩
    rw [M.inner_realModelMap hPos, ← M.integralForm_cast ⟨u, hu⟩ ⟨v, hv⟩, Rat.cast_intCast]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := (M.mem_realModel_iff hPos).mp hx
    obtain ⟨z, hz⟩ := hEven.exists_norm_eq_two_mul ⟨u, hu⟩
    refine ⟨z, ?_⟩
    rw [M.norm_sq_realModelMap hPos, hz]
    push_cast; ring
  · have hroots : {α ∈ (M.realModel hPos : Set (M.RealModelSpace hPos)) | ‖α‖ ^ 2 = 2} =
        (fun x : M ↦ M.realModelMap hPos x) '' M.vectorsOfNorm 2 := by
      ext y
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image, mem_vectorsOfNorm]
      constructor
      · rintro ⟨hy, hnorm⟩
        obtain ⟨u, hu, rfl⟩ := (M.mem_realModel_iff hPos).mp hy
        refine ⟨⟨u, hu⟩, ?_, rfl⟩
        rw [M.norm_sq_realModelMap hPos] at hnorm
        exact_mod_cast hnorm
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(M.realModelMap_mem_realModel_iff hPos).mpr x.2, ?_⟩
        rw [M.norm_sq_realModelMap hPos, hx]; norm_num
    rw [hroots]
    have hmap : M.realModel hPos =
        M.carrier.map ((M.realModelMap hPos).restrictScalars ℤ) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, M.mem_realModel_iff hPos]
    rw [hmap]
    conv_lhs => rw [← hRoot]
    rw [Submodule.map_span, Set.image_image]
    rfl

private lemma exists_simpleRootBasis_int {V : Type u} [AddCommGroup V] [Module ℚ V]
    (M : IntegralLattice V) (hPos : M.IsPosDef) (hEven : M.IsEven)
    (hRoot : Submodule.span ℤ ((fun x : M ↦ (x : V)) '' M.vectorsOfNorm 2) = M.carrier) :
    ∃ v : Module.Basis (Fin (Module.finrank ℤ M)) ℤ M,
      (∀ i, M.integralForm (v i) (v i) = 2) ∧
      (∀ i j, i ≠ j → M.integralForm (v i) (v j) = 0 ∨ M.integralForm (v i) (v j) = -1) := by
  have hERL := isEvenRootLattice_realModel M hPos hEven hRoot
  obtain ⟨b, hbL, hLspan, hb2, hb_off⟩ := hERL.exists_simpleRootBasis
  have hdim : Module.finrank ℝ (M.RealModelSpace hPos) = Module.finrank ℤ M :=
    RealModelSpace.finrank_eq (M := M) (hM := hPos)
  let b' : Module.Basis (Fin (Module.finrank ℤ M)) ℝ (M.RealModelSpace hPos) :=
    b.reindex (finCongr hdim)
  have hb'L : ∀ i, b' i ∈ M.realModel hPos := fun i ↦ by
    rw [Module.Basis.reindex_apply]; exact hbL _
  have hLspan' : M.realModel hPos = Submodule.span ℤ (Set.range b') := by
    rw [hLspan]; congr 1
    ext x
    simp only [Set.mem_range, b', Module.Basis.reindex_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨finCongr hdim i, by simpa using hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨(finCongr hdim).symm j, hj⟩⟩
  let w : Fin (Module.finrank ℤ M) → M.realModel hPos := fun i ↦ ⟨b' i, hb'L i⟩
  have hw_li : LinearIndependent ℤ w := by
    have hliR : LinearIndependent ℝ b' := b'.linearIndependent
    rw [linearIndependent_iff'] at hliR ⊢
    intro s g hg i hi
    have hg' : ∑ j ∈ s, ((g j : ℤ) : ℝ) • b' j = 0 := by
      have hcoe := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        Int.cast_smul_eq_zsmul] using hcoe
    exact_mod_cast hliR s (fun j ↦ (g j : ℝ)) hg' i hi
  have hw_span : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro x _
    have hx : (x : M.RealModelSpace hPos) ∈ Submodule.span ℤ (Set.range b') := hLspan' ▸ x.2
    have hmap : (Submodule.span ℤ (Set.range w)).map (M.realModel hPos).subtype =
        Submodule.span ℤ (Set.range b') := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy
  let bw : Module.Basis (Fin (Module.finrank ℤ M)) ℤ (M.realModel hPos) :=
    Module.Basis.mk hw_li hw_span
  let v : Module.Basis (Fin (Module.finrank ℤ M)) ℤ M :=
    bw.map (M.realModelCarrierEquiv hPos).symm
  have hv_map (i : Fin (Module.finrank ℤ M)) : M.realModelMap hPos (v i : V) = b' i := by
    rw [← M.coe_realModelCarrierEquiv hPos]
    simp [v, bw, w]
  refine ⟨v, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 : ((M.integralForm (v i) (v i) : ℤ) : ℝ) = 2 := by
      rw [← Rat.cast_intCast, M.integralForm_cast, ← M.inner_realModelMap hPos, hv_map,
        real_inner_self_eq_norm_sq, Module.Basis.reindex_apply]
      exact hb2 _
    exact_mod_cast h1
  · have hne : (finCongr hdim).symm i ≠ (finCongr hdim).symm j :=
      fun h ↦ hij ((finCongr hdim).symm.injective h)
    have h1 : ((M.integralForm (v i) (v j) : ℤ) : ℝ) = 0 ∨
        ((M.integralForm (v i) (v j) : ℤ) : ℝ) = -1 := by
      rw [← Rat.cast_intCast, M.integralForm_cast, ← M.inner_realModelMap hPos, hv_map, hv_map,
        Module.Basis.reindex_apply, Module.Basis.reindex_apply]
      exact hb_off _ _ hne
    rcases h1 with h0 | hm1
    · left; exact_mod_cast h0
    · right; exact_mod_cast hm1

private lemma connected_induce_supp {α : Type*} (G : SimpleGraph α) (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  classical
  obtain ⟨r, hr⟩ := c.exists_rep
  have hne : Nonempty c.supp :=
    ⟨⟨r, (SimpleGraph.ConnectedComponent.mem_supp_iff c r).mpr hr⟩⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : G.connectedComponentMk u = c :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp hu
  have hv' : G.connectedComponentMk v = c :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
  have hreach : G.Reachable u v :=
    SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
  obtain ⟨p⟩ := hreach
  suffices ∀ (a b : α) (ha : G.connectedComponentMk a = c) (q : G.Walk a b),
      (G.induce c.supp).Reachable
        ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff c a).mpr ha⟩
        ⟨b, (SimpleGraph.ConnectedComponent.mem_supp_iff c b).mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr ⟨q.reverse⟩).trans ha)⟩ by
    simpa using this u v hu' p
  intro a b ha q
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q' ih =>
    have hy : G.connectedComponentMk y = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hxy.symm .nil⟩).trans ha
    have hxy' : (G.induce c.supp).Adj
        ⟨x, (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mpr ha⟩
        ⟨y, (SimpleGraph.ConnectedComponent.mem_supp_iff c y).mpr hy⟩ := hxy
    exact hxy'.reachable.trans (ih hy)

private lemma linearIndependent_rat_of_intBasis {V : Type u} [AddCommGroup V] [Module ℚ V]
    (M : IntegralLattice V) {d : ℕ} (v : Module.Basis (Fin d) ℤ M) :
    LinearIndependent ℚ (fun i : Fin d ↦ (v i : V)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let D : ℕ := ∏ i : Fin d, (g i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (g i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let z : Fin d → ℤ := fun i ↦ (g i).num * (∏ j ∈ Finset.univ.erase i, (g j).den : ℕ)
  have hz_eq (i : Fin d) : (z i : ℚ) = (D : ℚ) * g i := by
    have hprod : (D : ℚ) = ((g i).den : ℚ) * ((∏ j ∈ Finset.univ.erase i, (g j).den : ℕ) : ℚ) := by
      dsimp only [D]
      rw [← Nat.cast_mul, Finset.mul_prod_erase Finset.univ (fun j ↦ (g j).den) (Finset.mem_univ i)]
    rw [hprod]
    have hden : ((g i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (g i).pos)
    have hnum : (g i) * ((g i).den : ℚ) = (g i).num := Rat.mul_den_eq_num (g i)
    simp only [z, Int.cast_mul, Int.cast_natCast]
    linear_combination -((∏ j ∈ Finset.univ.erase i, (g j).den : ℕ) : ℚ) * hnum
  have hsumZ : ∑ i : Fin d, z i • v i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have h1 : ∑ i : Fin d, (z i • (v i : V)) = (D : ℚ) • ∑ i : Fin d, g i • (v i : V) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ, hz_eq i]
    simpa [SetLike.val_smul, hg] using h1
  have hz0 : ∀ i : Fin d, z i = 0 := (Fintype.linearIndependent_iff.mp v.linearIndependent) z hsumZ
  intro i
  have h0 : (D : ℚ) * g i = 0 := by rw [← hz_eq i, hz0 i, Int.cast_zero]
  exact (mul_eq_zero.mp h0).resolve_left hD_ne

private lemma posDef_graphCartanMatrix_induce {V : Type u} [AddCommGroup V] [Module ℚ V]
    (M : IntegralLattice V) (hPos : M.IsPosDef)
    {d : ℕ} (v : Module.Basis (Fin d) ℤ M)
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hgram : ∀ i j, G.graphCartanMatrix ℤ i j = M.integralForm (v i) (v j))
    (S : Set (Fin d)) [DecidableRel (G.induce S).Adj] :
    ((G.induce S).graphCartanMatrix ℚ).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : ((G.induce S).graphCartanMatrix ℚ).IsHermitian := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, SimpleGraph.graphCartanMatrix_apply,
      SimpleGraph.induce_adj, Subtype.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, G.adj_comm]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  let u : V := ∑ a : S, x a • (v a.1 : V)
  have hu : u ≠ 0 := by
    intro hu0
    have hliQ : LinearIndependent ℚ (fun i : Fin d ↦ (v i : V)) :=
      linearIndependent_rat_of_intBasis M v
    have hliS : LinearIndependent ℚ (fun a : S ↦ (v a.1 : V)) :=
      hliQ.comp Subtype.val Subtype.val_injective
    have hx0 : ∀ a : S, x a = 0 := (Fintype.linearIndependent_iff.mp hliS) x hu0
    exact hx (funext hx0)
  have hval : star x ⬝ᵥ ((G.induce S).graphCartanMatrix ℚ).mulVec x = M.form u u := by
    simp only [u, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hentry : (G.induce S).graphCartanMatrix ℚ a b = M.form (v a.1 : V) (v b.1 : V) := by
      rw [← M.integralForm_cast, ← hgram a.1 b.1]
      simp only [SimpleGraph.graphCartanMatrix_apply, SimpleGraph.induce_adj, Subtype.ext_iff]
      split_ifs <;> simp
    rw [hentry, M.isSymm.eq]; ring
  rw [hval]
  exact M.isPosDef_iff.mp hPos u hu

/-- **ADE orthogonal decomposition of a positive-definite even integral root lattice**: any
positive-definite even integral lattice generated over `ℤ` by its norm-`2` vectors is isometric to
the orthogonal sum of a finite family of valid simply-laced ADE root lattices. -/
theorem exists_ade_rootLattice_isometry {V : Type u} [AddCommGroup V] [Module ℚ V]
    (M : IntegralLattice V) (hPos : M.IsPosDef) (hEven : M.IsEven)
    (hRoot : Submodule.span ℤ ((fun x : M ↦ (x : V)) '' M.vectorsOfNorm 2) = M.carrier) :
    ∃ (k : ℕ) (t : Fin k → DynkinType) (ht : ∀ i, (t i).IsSimplyLaced),
      (∀ i, (t i).Valid) ∧
      Nonempty (Isometry M (IntegralLattice.pi fun i ↦ (t i).rootLattice (ht i))) := by
  classical
  obtain ⟨v, hv2, hv_off⟩ := exists_simpleRootBasis_int M hPos hEven hRoot
  let G : SimpleGraph (Fin (Module.finrank ℤ M)) :=
    { Adj := fun i j ↦ M.integralForm (v i) (v j) = -1
      symm := ⟨fun i j h ↦ by rwa [M.isSymm_integralForm.eq]⟩
      loopless := ⟨fun i h ↦ by rw [hv2 i] at h; omega⟩ }
  have hgram (i j : Fin (Module.finrank ℤ M)) :
      G.graphCartanMatrix ℤ i j = M.integralForm (v i) (v j) := by
    rw [SimpleGraph.graphCartanMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [hv2]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]; exact Eq.symm hadj
      · simp only [hadj, ↓reduceIte]; exact ((hv_off i j hij).resolve_right hadj).symm
  let k := Fintype.card G.ConnectedComponent
  let eComp : Fin k ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
  have hcomp (c : Fin k) : ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (G.induce (eComp c).supp ≃g diagramGraph t.cartanMatrix) := by
    have hConn := connected_induce_supp G (eComp c)
    have hpd := posDef_graphCartanMatrix_induce M hPos v G hgram (eComp c).supp
    exact (SimpleGraph.posDef_graphCartanMatrix_iff hConn).mp hpd
  choose t hv ht hφ using hcomp
  let φ : ∀ c : Fin k, G.induce (eComp c).supp ≃g diagramGraph (t c).cartanMatrix :=
    fun c ↦ Classical.choice (hφ c)
  let toFin : (Σ c : Fin k, Fin (t c).rank) → Fin (Module.finrank ℤ M) :=
    fun p ↦ ((φ p.1).symm p.2).1
  have htoFin_comp (p : Σ c : Fin k, Fin (t c).rank) :
      G.connectedComponentMk (toFin p) = eComp p.1 :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff (eComp p.1) (toFin p)).mp ((φ p.1).symm p.2).2
  let ofFin : Fin (Module.finrank ℤ M) → Σ c : Fin k, Fin (t c).rank := fun i ↦
    let c := eComp.symm (G.connectedComponentMk i)
    ⟨c, φ c ⟨i, (SimpleGraph.ConnectedComponent.mem_supp_iff (eComp c) i).mpr
      (eComp.apply_symm_apply (G.connectedComponentMk i)).symm⟩⟩
  let idx : (Σ c : Fin k, Fin (t c).rank) ≃ Fin (Module.finrank ℤ M) :=
    { toFun := toFin
      invFun := ofFin
      left_inv := fun ⟨c, a⟩ ↦ by
        have hc : eComp.symm (G.connectedComponentMk (toFin ⟨c, a⟩)) = c := by
          rw [htoFin_comp, eComp.symm_apply_apply]
        refine Sigma.ext hc ?_
        have : ∀ (c' : Fin k) (h : c' = c) (x : (eComp c').supp),
            (x : Fin (Module.finrank ℤ M)) = ((φ c).symm a : Fin (Module.finrank ℤ M)) →
            HEq (φ c' x) a := by
          rintro _ rfl x hx
          exact heq_of_eq (by rw [Subtype.ext hx, RelIso.apply_symm_apply])
        exact this _ hc _ rfl
      right_inv := fun i ↦ by
        dsimp only [toFin, ofFin]
        rw [RelIso.symm_apply_apply] }
  let P := IntegralLattice.pi (fun c : Fin k ↦ (t c).rootLattice (ht c))
  let eP : P ≃ₗ[ℤ] (∀ c : Fin k, (t c).rootLattice (ht c)) :=
    { toFun := fun x c ↦ ⟨x.1 c, (mem_pi_carrier_iff _ _).mp x.2 c⟩
      invFun := fun f ↦ ⟨fun c ↦ (f c : Fin (t c).rank → ℚ),
        (mem_pi_carrier_iff _ _).mpr fun c ↦ (f c).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let bPi : Module.Basis (Σ c : Fin k, Fin (t c).rank) ℤ
      (∀ c : Fin k, (t c).rootLattice (ht c)) :=
    Pi.basis (fun c : Fin k ↦ (t c).simpleRootBasis (ht c))
  let bP : Module.Basis (Σ c : Fin k, Fin (t c).rank) ℤ P := bPi.map eP.symm
  let bM : Module.Basis (Σ c : Fin k, Fin (t c).rank) ℤ M := v.reindex idx.symm
  let eCar : M ≃ₗ[ℤ] P := bM.equiv bP (Equiv.refl _)
  have hgram_eq (p q : Σ c : Fin k, Fin (t c).rank) :
      P.integralForm (bP p) (bP q) = M.integralForm (bM p) (bM q) := by
    have hbP_coe (r : Σ c : Fin k, Fin (t c).rank) :
        (bP r : ∀ c, Fin (t c).rank → ℚ) = Pi.single r.1 (Pi.single r.2 (1 : ℚ)) := by
      ext c j
      simp only [bP, bPi, Module.Basis.map_apply, Pi.basis_apply, eP, LinearEquiv.coe_symm_mk]
      by_cases hc : c = r.1
      · subst hc
        simp [Pi.single_eq_same, DynkinType.coe_simpleRootBasis]
      · simp [Pi.single_eq_of_ne hc]
    have hP_rat : (P.integralForm (bP p) (bP q) : ℚ) =
        if h : p.1 = q.1 then (((t p.1).cartanMatrix p.2 (h ▸ q.2) : ℤ) : ℚ) else 0 := by
      rw [P.integralForm_cast, hbP_coe p, hbP_coe q, pi_form, piForm_single_left]
      by_cases h : p.1 = q.1
      · rcases p with ⟨c₁, a⟩; rcases q with ⟨c₂, b⟩; dsimp only at h; subst h
        simp only [↓reduceDIte, Pi.single_eq_same, DynkinType.rootLattice_form_single_single]
      · simp only [h, ↓reduceDIte, Pi.single_eq_of_ne h, map_zero]
    have hM_int : M.integralForm (bM p) (bM q) =
        if h : p.1 = q.1 then (t p.1).cartanMatrix p.2 (h ▸ q.2) else 0 := by
      have hbM_eq (r : Σ c : Fin k, Fin (t c).rank) : bM r = v (toFin r) := by
        simp [bM, Module.Basis.reindex_apply, idx]
      rw [hbM_eq p, hbM_eq q, ← hgram]
      by_cases h : p.1 = q.1
      · rcases p with ⟨c₁, a⟩; rcases q with ⟨c₂, b⟩; dsimp only at h; subst h
        simp only [↓reduceDIte]
        have hsl_mat : (t c₁).cartanMatrix.IsSimplyLaced :=
          (DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid (hv c₁)).mpr (ht c₁)
        rw [← SimpleGraph.graphCartanMatrix_diagramGraph_cartanMatrix hsl_mat]
        simp only [SimpleGraph.graphCartanMatrix_apply]
        have heq_iff : toFin ⟨c₁, a⟩ = toFin ⟨c₁, b⟩ ↔ a = b := by
          constructor
          · intro h'; exact (φ c₁).symm.injective (Subtype.ext h')
          · rintro rfl; rfl
        have hadj_iff : G.Adj (toFin ⟨c₁, a⟩) (toFin ⟨c₁, b⟩) ↔
            (diagramGraph (t c₁).cartanMatrix).Adj a b := by
          simpa [toFin] using (φ c₁).symm.map_rel_iff (a := a) (b := b)
        simp only [heq_iff, hadj_iff]
      · simp only [h, ↓reduceDIte]
        have hne : toFin p ≠ toFin q := fun heq ↦ by
          apply h
          exact eComp.injective
            ((htoFin_comp p).symm.trans ((congrArg _ heq).trans (htoFin_comp q)))
        have hnad : ¬ G.Adj (toFin p) (toFin q) := fun hadj ↦ by
          apply h
          have hcc : G.connectedComponentMk (toFin p) = G.connectedComponentMk (toFin q) :=
            SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj .nil⟩
          exact eComp.injective ((htoFin_comp p).symm.trans (hcc.trans (htoFin_comp q)))
        simp [SimpleGraph.graphCartanMatrix_apply, hne, hnad]
    have hP_int : P.integralForm (bP p) (bP q) =
        if h : p.1 = q.1 then (t p.1).cartanMatrix p.2 (h ▸ q.2) else 0 := by
      by_cases h : p.1 = q.1
      · simp only [h, ↓reduceDIte] at hP_rat ⊢; exact_mod_cast hP_rat
      · simp only [h, ↓reduceDIte] at hP_rat ⊢; exact_mod_cast hP_rat
    rw [hP_int, hM_int]
  have hform : ∀ x y : M, P.integralForm (eCar x) (eCar y) = M.integralForm x y := by
    intro x y
    rw [← bM.sum_repr x, ← bM.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have he : ∀ r, eCar (bM r) = bP r := fun r ↦ by simp [eCar]
    rw [he p, he q, hgram_eq q p]
  exact ⟨k, t, ht, hv, ⟨Isometry.ofCarrierEquiv eCar hform⟩⟩

/-! ## Section 3: Venkov's Identity and Glue-Subgroup Extraction -/

private lemma span_rat_roots_eq_top {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hNonempty : (L.vectorsOfNorm 2).Nonempty)
    (hVenkov : ∀ y : V,
      ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) y) ^ 2 =
        ((L.representationNumber 2 : ℚ) / 12) * L.form y y) :
    Submodule.span ℚ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2) = ⊤ := by
  have : FiniteDimensional ℚ V := L.finiteDimensional
  set U : Submodule ℚ V := Submodule.span ℚ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2)
  by_contra hU
  have hlt : Module.finrank ℚ U < Module.finrank ℚ V := Submodule.finrank_lt hU
  let φ : V →ₗ[ℚ] Module.Dual ℚ U :=
    { toFun := fun y ↦
        { toFun := fun u ↦ L.form (u : V) y
          map_add' := fun u₁ u₂ ↦ by simp [map_add]
          map_smul' := fun c u ↦ by simp [map_smul] }
      map_add' := fun y₁ y₂ ↦ by ext u; simp [map_add]
      map_smul' := fun c y ↦ by ext u; simp [map_smul] }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hker
    have hle : Module.finrank ℚ V ≤ Module.finrank ℚ (Module.Dual ℚ U) :=
      LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    rw [Subspace.dual_finrank_eq] at hle
    omega
  obtain ⟨y, hyker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hy_orth : ∀ x : L, x ∈ L.vectorsOfNorm 2 → L.form (x : V) y = 0 := by
    intro x hx
    have hxU : (x : V) ∈ U := Submodule.subset_span ⟨x, hx, rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hyker) ⟨(x : V), hxU⟩
  have hV := hVenkov y
  have hlhs : ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) y) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [hy_orth x ((hPos.finite_vectorsOfNorm 2).mem_toFinset.mp hx), zero_pow (by decide)]
  rw [hlhs] at hV
  have hr2_pos : (0 : ℚ) < (L.representationNumber 2 : ℚ) / 12 := by
    have hne : L.representationNumber 2 ≠ 0 := by
      intro h0
      exact hNonempty.ne_empty ((hPos.representationNumber_eq_zero_iff).mp h0)
    have hpos : (0 : ℚ) < (L.representationNumber 2 : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    linarith
  have hform_pos : 0 < L.form y y := L.isPosDef_iff.mp hPos y hy0
  linarith [mul_pos hr2_pos hform_pos]

private lemma sum_sq_div_ortho_basis {W : Type*} [AddCommGroup W] [Module ℚ W]
    {B : LinearMap.BilinForm ℚ W} (hSymm : B.IsSymm)
    (b : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W) (hortho : B.iIsOrtho b)
    (hdiag : ∀ a, B (b a) (b a) ≠ 0) (v : W) :
    ∑ a, (B v (b a)) ^ 2 / B (b a) (b a) = B v v := by
  have hcoord (a : Fin (Module.finrank ℚ W)) :
      B v (b a) = b.repr v a * B (b a) (b a) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · intro j _ hja
      have h0 : B (b j) (b a) = 0 := LinearMap.BilinForm.iIsOrtho_def.mp hortho j a hja
      rw [h0, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hterm (a : Fin (Module.finrank ℚ W)) :
      (B v (b a)) ^ 2 / B (b a) (b a) = b.repr v a * B v (b a) := by
    rw [hcoord a]
    field_simp [hdiag a]
  simp_rw [hterm]
  conv_rhs => rw [← b.sum_repr v]
  conv_rhs => arg 2; rw [b.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hSymm.eq]

private lemma component_coxeter_ratio {t : DynkinType} (ht : t.IsSimplyLaced) (hv : t.Valid)
    {r2 : ℕ}
    (hVenkovT : ∀ w : Fin t.rank → ℚ,
      ∑ v ∈ ((t.isPosDef_rootLattice ht).finite_vectorsOfNorm 2).toFinset,
        ((t.rootLattice ht).form (v : Fin t.rank → ℚ) w) ^ 2 =
        ((r2 : ℚ) / 12) * (t.rootLattice ht).form w w) :
    24 * t.numRoots = t.rank * r2 := by
  let T := t.rootLattice ht
  have hPosT : T.IsPosDef := t.isPosDef_rootLattice ht
  have halt : T.form.IsAlt → T.form = 0 := fun hAlt ↦ by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    have hxy : T.form (x + y) (x + y) = 0 := hAlt.self_eq_zero (x + y)
    have hx : T.form x x = 0 := hAlt.self_eq_zero x
    have hy : T.form y y = 0 := hAlt.self_eq_zero y
    have hadd : T.form (x + y) (x + y) = T.form x x + T.form y y + 2 * T.form x y := by
      simp only [map_add, LinearMap.add_apply, T.isSymm.eq y x]; ring
    simp only [LinearMap.zero_apply]
    linarith
  obtain ⟨b, hortho⟩ := T.isSymm.exists_orthogonal_basis_of_isAlt_imp_eq_zero halt
  have hdiag : ∀ a, T.form (b a) (b a) ≠ 0 := fun a ↦
    ne_of_gt (T.isPosDef_iff.mp hPosT (b a) (b.ne_zero a))
  have hsum_eq :
      ∑ a, (∑ v ∈ (hPosT.finite_vectorsOfNorm 2).toFinset,
        (T.form (v : Fin t.rank → ℚ) (b a)) ^ 2 / T.form (b a) (b a)) =
      ∑ _a : Fin (Module.finrank ℚ (Fin t.rank → ℚ)), ((r2 : ℚ) / 12) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_div, hVenkovT (b a), mul_div_cancel_right₀ _ (hdiag a)]
  rw [Finset.sum_comm] at hsum_eq
  have hlhs :
      ∑ v ∈ (hPosT.finite_vectorsOfNorm 2).toFinset,
        ∑ a, (T.form (v : Fin t.rank → ℚ) (b a)) ^ 2 / T.form (b a) (b a) =
      (2 : ℚ) * (t.numRoots : ℚ) := by
    have hinner : ∀ v ∈ (hPosT.finite_vectorsOfNorm 2).toFinset,
        ∑ a, (T.form (v : Fin t.rank → ℚ) (b a)) ^ 2 / T.form (b a) (b a) = 2 := fun v hv' ↦ by
      rw [sum_sq_div_ortho_basis T.isSymm b hortho hdiag (v : Fin t.rank → ℚ)]
      have hv2 : v ∈ T.vectorsOfNorm 2 := (hPosT.finite_vectorsOfNorm 2).mem_toFinset.mp hv'
      rw [mem_vectorsOfNorm, norm_apply] at hv2
      exact hv2
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcard : (hPosT.finite_vectorsOfNorm 2).toFinset.card = t.numRoots := by
      rw [← Set.ncard_eq_toFinset_card _ (hPosT.finite_vectorsOfNorm 2),
        ← representationNumber_def, t.representationNumber_rootLattice_two ht hv]
    rw [hcard]; ring
  have hrhs :
      ∑ _a : Fin (Module.finrank ℚ (Fin t.rank → ℚ)), ((r2 : ℚ) / 12) =
        (t.rank : ℚ) * ((r2 : ℚ) / 12) := by
    simp
  rw [hlhs, hrhs] at hsum_eq
  have hQ : (24 : ℚ) * (t.numRoots : ℚ) = (t.rank : ℚ) * (r2 : ℚ) := by linarith
  exact_mod_cast hQ

private lemma rank_dvd_numRoots_of_isSimplyLaced {t : DynkinType} (ht : t.IsSimplyLaced) :
    t.rank ∣ t.numRoots := by
  cases t with
  | A n => simp [DynkinType.numRoots_A, DynkinType.rank_A]
  | D n =>
    simp only [DynkinType.numRoots_D, DynkinType.rank_D]
    exact ⟨2 * (n - 1), by ring⟩
  | E6 => decide
  | E7 => decide
  | E8 => decide
  | B _ | C _ | F4 | G2 => simp at ht

private lemma list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₂.length ≃ Fin l₁.length, ∀ i : Fin l₂.length, l₁[σ i] = l₂[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let σ' : Fin (l₂.length + 1) ≃ Fin (l₁.length + 1) :=
      (finSuccEquiv _).trans ((Equiv.optionCongr σ).trans (finSuccEquiv _).symm)
    refine ⟨σ', fun i ↦ ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [σ']
    · intro j; simpa [σ'] using hσ j
  | swap x y l =>
    let σ : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨σ, fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => simp [σ, Equiv.swap_apply_left]
    | 1 => simp [σ, Equiv.swap_apply_right]
    | n + 2 =>
      have h0 : (⟨n + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := by simp
      have h1 : (⟨n + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := by simp
      have hsw : (σ ⟨n + 2, hi⟩).val = n + 2 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp only [Fin.getElem_fin, hsw]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₂.trans σ₁, fun i ↦ by simp [hσ₁, hσ₂]⟩

private lemma exists_root_sublattice_niemeier_isometry {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hPos : L.IsPosDef) (hEven : L.IsEven)
    (hRank : Module.finrank ℤ L = 24) (hNonempty : (L.vectorsOfNorm 2).Nonempty)
    (hVenkov : ∀ y : V,
      ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) y) ^ 2 =
        ((L.representationNumber 2 : ℚ) / 12) * L.form y y) :
    ∃ (r : RootfulNiemeierType)
      (R : IntegralLattice V)
      (_hRform : R.form = L.form)
      (_hRle : R.carrier ≤ L.carrier),
      R.carrier = Submodule.span ℤ ((fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2) ∧
      Nonempty (Isometry R
        (IntegralLattice.pi fun i : Fin r.components.length ↦
          (r.componentType i).rootLattice (r.isSimplyLaced_componentType i))) := by
  classical
  let S : Set V := (fun x : L ↦ (x : V)) '' L.vectorsOfNorm 2
  have hS_fin : S.Finite := (hPos.finite_vectorsOfNorm 2).image _
  have hS_spanQ : Submodule.span ℚ S = ⊤ := span_rat_roots_eq_top L hPos hNonempty hVenkov
  have hFull : (Submodule.span ℤ S).IsFullLattice ℚ :=
    Submodule.isFullLattice_span hS_fin hS_spanQ
  have hRle_span : Submodule.span ℤ S ≤ L.carrier :=
    Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  let R : IntegralLattice V :=
    IntegralLattice.ofSubmodule (Submodule.span ℤ S) L.form L.isSymm
      (L.le_dualSubmodule_of_le_carrier hRle_span)
  have hRform : R.form = L.form := ofSubmodule_form _ _ _ _
  have hRcar : R.carrier = Submodule.span ℤ S := ofSubmodule_carrier _ _ _ _
  have hRle : R.carrier ≤ L.carrier := hRcar.symm ▸ hRle_span
  have hRpos : R.IsPosDef := by
    rw [R.isPosDef_iff, hRform]; exact L.isPosDef_iff.mp hPos
  have hReven : R.IsEven := by
    rw [isEven_iff_forall_norm]
    intro x
    obtain ⟨z, hz⟩ := hEven.exists_norm_eq_two_mul ⟨(x : V), hRle x.2⟩
    exact ⟨z, by rw [norm_apply, hRform, ← norm_apply]; exact hz⟩
  have hRroots_img : (fun x : R ↦ (x : V)) '' R.vectorsOfNorm 2 = S := by
    ext v
    simp only [S, Set.mem_image]
    constructor
    · rintro ⟨x, hx2, rfl⟩
      refine ⟨⟨(x : V), hRle x.2⟩, ?_, rfl⟩
      rw [mem_vectorsOfNorm, norm_apply, ← hRform, ← norm_apply]
      exact mem_vectorsOfNorm.mp hx2
    · rintro ⟨x, hx2, rfl⟩
      have hvR : (x : V) ∈ R.carrier := hRcar ▸ Submodule.subset_span ⟨x, hx2, rfl⟩
      refine ⟨⟨(x : V), hvR⟩, ?_, rfl⟩
      rw [mem_vectorsOfNorm, norm_apply, hRform, ← norm_apply]
      exact mem_vectorsOfNorm.mp hx2
  have hRroot : Submodule.span ℤ ((fun x : R ↦ (x : V)) '' R.vectorsOfNorm 2) = R.carrier := by
    rw [hRroots_img, hRcar]
  obtain ⟨k, t, ht, hv, ⟨eR⟩⟩ := exists_ade_rootLattice_isometry R hRpos hReven hRroot
  let P := IntegralLattice.pi (fun i : Fin k ↦ (t i).rootLattice (ht i))
  have hPosP : P.IsPosDef := DynkinType.isPosDef_pi_rootLattice t ht
  have hVenkovP : ∀ y : (∀ i : Fin k, Fin (t i).rank → ℚ),
      ∑ x ∈ (hPosP.finite_vectorsOfNorm 2).toFinset, (P.form (x : _) y) ^ 2 =
        ((L.representationNumber 2 : ℚ) / 12) * P.form y y := by
    intro y
    have hsum_eq :
        ∑ x ∈ (hPosP.finite_vectorsOfNorm 2).toFinset, (P.form (x : _) y) ^ 2 =
          ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) (eR.symm y)) ^ 2 := by
      refine Finset.sum_bij'
        (fun (z : P) _ ↦ ⟨eR.symm (z : _), hRle (by
          rw [← eR.coe_carrierEquiv_symm_apply z]; exact (eR.carrierEquiv.symm z).2)⟩)
        (fun (x : L) hx ↦ eR.carrierEquiv ⟨(x : V),
          hRcar ▸ Submodule.subset_span ⟨x, (hPos.finite_vectorsOfNorm 2).mem_toFinset.mp hx, rfl⟩⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro z hz
        rw [Set.Finite.mem_toFinset, mem_vectorsOfNorm, norm_apply, ← hRform]
        change R.form (eR.symm (z : _)) (eR.symm (z : _)) = 2
        rw [eR.symm.map_app, ← norm_apply]
        exact mem_vectorsOfNorm.mp ((hPosP.finite_vectorsOfNorm 2).mem_toFinset.mp hz)
      · intro x hx
        rw [Set.Finite.mem_toFinset, eR.carrierEquiv_mem_vectorsOfNorm_iff, mem_vectorsOfNorm,
          norm_apply, hRform, ← norm_apply]
        exact mem_vectorsOfNorm.mp ((hPos.finite_vectorsOfNorm 2).mem_toFinset.mp hx)
      · intro z _
        apply Subtype.ext
        rw [eR.coe_carrierEquiv_apply]
        exact eR.apply_symm_apply _
      · intro x _
        apply Subtype.ext
        dsimp only
        rw [eR.coe_carrierEquiv_apply]
        exact eR.symm_apply_apply _
      · intro z _
        rw [← hRform, ← eR.map_app, eR.apply_symm_apply, eR.apply_symm_apply]
    rw [hsum_eq, hVenkov (eR.symm y), ← hRform, eR.symm.map_app]
  have hratio (i₀ : Fin k) : 24 * (t i₀).numRoots = (t i₀).rank * L.representationNumber 2 := by
    apply component_coxeter_ratio (ht i₀) (hv i₀)
    intro w
    have hV := hVenkovP (Pi.single i₀ w)
    have hPww : P.form (Pi.single i₀ w) (Pi.single i₀ w) =
        ((t i₀).rootLattice (ht i₀)).form w w := by
      rw [pi_form, piForm_single_left, Pi.single_eq_same]
    rw [hPww] at hV
    rw [← hV]
    let A := (((t i₀).isPosDef_rootLattice (ht i₀)).finite_vectorsOfNorm 2).toFinset
    let B := (hPosP.finite_vectorsOfNorm 2).toFinset
    let f : (t i₀).rootLattice (ht i₀) → P := fun v ↦
      ⟨Pi.single i₀ (v : Fin (t i₀).rank → ℚ), single_mem_pi_carrier _ i₀ v.2⟩
    have hf_inj : Function.Injective f := fun v₁ v₂ h ↦ by
      apply Subtype.ext
      have h1 := congrArg (fun z : P ↦ (z : ∀ i, Fin (t i).rank → ℚ) i₀) h
      simpa [f] using h1
    have hsub : A.image f ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hvA, rfl⟩
      rw [Set.Finite.mem_toFinset] at hvA ⊢
      rw [mem_vectorsOfNorm, norm_pi_single]
      exact mem_vectorsOfNorm.mp hvA
    have hzero : ∀ x ∈ B, x ∉ A.image f → (P.form (x : _) (Pi.single i₀ w)) ^ 2 = 0 := by
      intro x hxB hxnot
      have hx2 : x ∈ P.vectorsOfNorm 2 := (hPosP.finite_vectorsOfNorm 2).mem_toFinset.mp hxB
      obtain ⟨i, y, hy2, hxy⟩ := exists_eq_single_of_mem_vectorsOfNorm_two_pi
        (L := fun j ↦ (t j).rootLattice (ht j)) (fun j ↦ (t j).isPosDef_rootLattice (ht j))
        (fun j ↦ (t j).isEven_rootLattice (ht j)) hx2
      by_cases hi : i = i₀
      · subst hi
        exfalso; apply hxnot
        refine Finset.mem_image.mpr ⟨y, ?_, Subtype.ext hxy.symm⟩
        exact (((t i).isPosDef_rootLattice (ht i)).finite_vectorsOfNorm 2).mem_toFinset.mpr hy2
      · rw [hxy, pi_form, piForm_single_left, Pi.single_eq_of_ne hi, map_zero, zero_pow (by decide)]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change _ = (P.form (Pi.single i₀ (v : Fin (t i₀).rank → ℚ)) (Pi.single i₀ w)) ^ 2
    rw [pi_form, piForm_single_left, Pi.single_eq_same]
  have hsum_rank : ∑ i : Fin k, (t i).rank = 24 := by
    rw [← DynkinType.finrank_pi_rootLattice t ht, ← eR.finrank_carrier_eq,
      finrank_carrier, ← L.finrank_carrier, hRank]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk; simp at hsum_rank
  let i0 : Fin k := ⟨0, hk_pos⟩
  let h : ℕ := (t i0).numRoots / (t i0).rank
  have hr0_pos : 0 < (t i0).rank := DynkinType.rank_pos (hv i0)
  have hnum0 : (t i0).numRoots = (t i0).rank * h :=
    (Nat.mul_div_cancel' (rank_dvd_numRoots_of_isSimplyLaced (ht i0))).symm
  have hr2_eq : L.representationNumber 2 = 24 * h := by
    have h0 := hratio i0
    rw [hnum0] at h0
    have hmul : (t i0).rank * (24 * h) = (t i0).rank * L.representationNumber 2 := by linarith
    exact (Nat.mul_left_cancel hr0_pos hmul).symm
  have hall_cox : ∀ i : Fin k, (t i).numRoots = (t i).rank * h := fun i ↦ by
    have hi := hratio i
    rw [hr2_eq] at hi
    have hmul : 24 * (t i).numRoots = 24 * ((t i).rank * h) := by linarith
    exact Nat.mul_left_cancel (by omega) hmul
  let cs : List DynkinType.Component := List.ofFn fun i : Fin k ↦ ⟨t i, hv i, ht i⟩
  have hcs_rank : (cs.map DynkinType.Component.rank).sum = 24 := by
    simpa [cs, DynkinType.Component.rank, List.map_ofFn, List.sum_ofFn] using hsum_rank
  have hcs_cox : ∃ h' : ℕ, ∀ c ∈ cs, c.1.numRoots = c.rank * h' := by
    refine ⟨h, fun c hc ↦ ?_⟩
    simp only [cs, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    exact hall_cox i
  obtain ⟨r, hr⟩ :=
    NiemeierClassification.exists_rootfulNiemeierType_of_equal_coxeter cs hcs_rank hcs_cox
  have hperm : cs.Perm r.components := Multiset.coe_eq_coe.mp hr
  obtain ⟨σ, hσ⟩ := list_perm_exists_equiv hperm
  let σ' : Fin r.components.length ≃ Fin k := σ.trans (finCongr List.length_ofFn)
  have hσ_type (j : Fin r.components.length) : t (σ' j) = r.componentType j := by
    have h1 := congrArg Subtype.val (hσ j)
    change t (σ' j) = r.components[j].1
    simpa [cs, σ', Fin.cast] using h1
  let ePerm : Isometry P
      (IntegralLattice.pi fun j : Fin r.components.length ↦
        (t (σ' j)).rootLattice (ht (σ' j))) :=
    (Isometry.piCongrLeft (fun i : Fin k ↦ (t i).rootLattice (ht i)) σ').symm
  let eEq : Isometry
      (IntegralLattice.pi fun j : Fin r.components.length ↦
        (t (σ' j)).rootLattice (ht (σ' j)))
      (IntegralLattice.pi fun j : Fin r.components.length ↦
        (r.componentType j).rootLattice (r.isSimplyLaced_componentType j)) :=
    Isometry.pi fun j ↦
      (t (σ' j)).rootLatticeIsometryOfEq (ht (σ' j)) (hσ_type j) (r.isSimplyLaced_componentType j)
  exact ⟨r, R, hRform, hRle, hRcar, ⟨eR.trans (ePerm.trans eEq)⟩⟩

/-- **Root-system and glue-subgroup extraction for Niemeier lattices**: every positive-definite
even unimodular lattice `L` of rank `24` with nonempty root set satisfying Venkov's `2`-design
identity is isometric to `DynkinType.gluedLattice` for one of the `23`
`TauCeti.RootfulNiemeierType`s `r` and a Lagrangian glue subgroup `H ≤ r.glueModule` whose nonzero
words all have coset minimum norm at least `4`. -/
theorem exists_gluedLattice_isometry_of_venkov {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V)
    (hPos : L.IsPosDef) (hEven : L.IsEven) (hUnim : L.IsUnimodular)
    (hRank : Module.finrank ℤ L = 24)
    (hNonempty : (L.vectorsOfNorm 2).Nonempty)
    (hVenkov : ∀ y : V,
      ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) y) ^ 2 =
        ((L.representationNumber 2 : ℚ) / 12) * L.form y y) :
    ∃ (r : RootfulNiemeierType)
      (H : AddSubgroup r.glueModule)
      (hH : r.glueModule.IsLagrangian H),
      (∀ w ∈ H, w ≠ 0 →
        4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) ∧
      Nonempty (Isometry L
        (DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
          r.valid_componentType H hH.isIsotropic)) := by
  classical
  obtain ⟨r, R, hRform, hRle, hRcar, ⟨eRoot⟩⟩ :=
    exists_root_sublattice_niemeier_isometry L hPos hEven hRank hNonempty hVenkov
  let R_r := IntegralLattice.pi fun i : Fin r.components.length ↦
    (r.componentType i).rootLattice (r.isSimplyLaced_componentType i)
  let f : V ≃ₗ[ℚ] (∀ i : Fin r.components.length, Fin (r.componentType i).rank → ℚ) :=
    (eRoot : V ≃ₗ[ℚ] _)
  let L' := L.transport f
  let eL : Isometry L L' := L.transportIsometry f
  have hL'_even : L'.IsEven := eL.isEven_iff.mp hEven
  have hL'_unim : L'.IsUnimodular := eL.isUnimodular_iff.mp hUnim
  have hL'_form : L'.form = R_r.form := by
    have h1 : R.transport f = R_r := eRoot.transport_eq
    rw [← h1, transport_form, transport_form, hRform]
  have hR_r_le : R_r.carrier ≤ L'.carrier := by
    have h1 : R.transport f = R_r := eRoot.transport_eq
    rw [← h1, transport_carrier, transport_carrier]
    exact Submodule.map_mono hRle
  let M_int : R_r.IntermediateCarrier := L'.toIntermediateCarrier hL'_form hR_r_le
  let K : AddSubgroup
      (R_r.discriminantQuadraticModule (DynkinType.isEven_pi_rootLattice _ _)) :=
    R_r.discriminantSubgroup M_int
  let φ := DynkinType.glueWordIsometry r.componentType r.isSimplyLaced_componentType
    r.valid_componentType
  let H : AddSubgroup r.glueModule := K.map φ.toAddEquiv.symm.toAddMonoidHom
  have hH_mem (w : r.glueModule) : w ∈ H ↔ φ.toAddEquiv w ∈ K := by
    constructor
    · rintro ⟨y, hy, hyw⟩
      have h1 : φ.toAddEquiv w = y := by
        rw [← hyw]; exact φ.toAddEquiv.apply_symm_apply y
      rwa [h1]
    · intro hx
      exact ⟨φ.toAddEquiv w, hx, φ.toAddEquiv.symm_apply_apply w⟩
  have hH_map : H.map φ.toAddEquiv.toAddMonoidHom = K := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hH_mem w).mp hw
    · intro hx
      refine ⟨φ.toAddEquiv.symm x, (hH_mem _).mpr (by simpa using hx),
        φ.toAddEquiv.apply_symm_apply x⟩
  have hK_lag : (R_r.discriminantQuadraticModule
      (DynkinType.isEven_pi_rootLattice _ _)).IsLagrangian K :=
    (R_r.isLagrangian_discriminantSubgroup_toIntermediateCarrier_iff
      (DynkinType.isEven_pi_rootLattice _ _) L' hL'_form hR_r_le).mpr ⟨hL'_even, hL'_unim⟩
  have hH : r.glueModule.IsLagrangian H :=
    (φ.isLagrangian_map_iff _ H).mp (hH_map.symm ▸ hK_lag)
  have hL'_eq : L' = DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
      r.valid_componentType H hH.isIsotropic := by
    apply IntegralLattice.ext
    · ext x
      rw [DynkinType.mem_gluedLattice_carrier_iff]
      constructor
      · intro hx
        have hxM : x ∈ M_int.1 := (L'.coe_toIntermediateCarrier hL'_form hR_r_le).symm ▸ hx
        have hxD : x ∈ R_r.dualCarrier := M_int.2.2 hxM
        refine ⟨hxD, ?_⟩
        rw [hH_mem]
        have happly : φ.toAddEquiv (φ.toAddEquiv.symm (Submodule.Quotient.mk ⟨x, hxD⟩)) =
            (Submodule.Quotient.mk ⟨x, hxD⟩ : R_r.DiscriminantGroup) :=
          φ.toAddEquiv.apply_symm_apply _
        rw [happly]
        exact (R_r.mk_mem_discriminantSubgroup_iff M_int ⟨x, hxD⟩).mpr hxM
      · rintro ⟨hxD, hw⟩
        have hw' := (hH_mem _).mp hw
        have happly : φ.toAddEquiv (φ.toAddEquiv.symm (Submodule.Quotient.mk ⟨x, hxD⟩)) =
            (Submodule.Quotient.mk ⟨x, hxD⟩ : R_r.DiscriminantGroup) :=
          φ.toAddEquiv.apply_symm_apply _
        rw [happly] at hw'
        have hxM := (R_r.mk_mem_discriminantSubgroup_iff M_int ⟨x, hxD⟩).mp hw'
        exact (L'.coe_toIntermediateCarrier hL'_form hR_r_le) ▸ hxM
    · rw [DynkinType.gluedLattice_form, hL'_form]
  have hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i) := by
    intro w hw hw0
    set s : ℚ := ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)
    have hiso : r.glueModule.quadratic w = 0 :=
      (FiniteQuadraticModule.isIsotropic_def _).mp hH.isIsotropic w hw
    rw [DynkinType.quadratic_pi_glueAlphabet_eq_sum_glueMinimum_div_two] at hiso
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hiso
    have hs_eq : s = 2 * (z : ℚ) := by
      simp only [zsmul_eq_mul, mul_one] at hz
      linarith
    obtain ⟨x, hx_mk, hx_norm⟩ := (DynkinType.isLeast_sum_glueMinimum r.componentType
      r.valid_componentType r.isSimplyLaced_componentType w).1
    have hx_L' : (x : ∀ i, Fin (r.componentType i).rank → ℚ) ∈ L'.carrier := by
      rw [hL'_eq, DynkinType.mem_gluedLattice_carrier_iff]
      refine ⟨x.2, ?_⟩
      rw [hx_mk]
      simpa using hw
    have hs_nonneg : 0 ≤ s := by
      rw [show s = R_r.form (x : _) (x : _) from hx_norm.symm]
      exact (R_r.isPosSemidef_iff.mp (DynkinType.isPosDef_pi_rootLattice _ _).isPosSemidef) _
    have hs_ne0 : s ≠ 0 := fun h0 ↦ hw0
      ((DynkinType.sum_glueMinimum_eq_zero_iff r.componentType r.valid_componentType
        r.isSimplyLaced_componentType).mp h0)
    have hz_pos : 1 ≤ z := by
      have : (0 : ℚ) < (z : ℚ) := by
        have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg hs_ne0.symm
        linarith
      exact_mod_cast (show (0 : ℤ) < z by exact_mod_cast this)
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have hs2 : s = 2 := by rw [hs_eq, hz1]; norm_num
      have hx_normL' : L'.norm (x : ∀ i, Fin (r.componentType i).rank → ℚ) = 2 := by
        rw [norm_apply, hL'_form, hx_norm]
        exact hs2
      let yL : L := eL.carrierEquiv.symm ⟨(x : _), hx_L'⟩
      have hyL2 : yL ∈ L.vectorsOfNorm 2 := by
        rw [← eL.carrierEquiv_mem_vectorsOfNorm_iff yL 2]
        simpa [yL, mem_vectorsOfNorm] using hx_normL'
      have hyR : (yL : V) ∈ R.carrier := hRcar ▸ Submodule.subset_span ⟨yL, hyL2, rfl⟩
      have hx_Rr : (x : ∀ i, Fin (r.componentType i).rank → ℚ) ∈ R_r.carrier := by
        have h1 := (eRoot.apply_mem_carrier_iff (yL : V)).mpr hyR
        have h2 : eRoot (yL : V) = (x : ∀ i, Fin (r.componentType i).rank → ℚ) := by
          change f (yL : V) = _
          have hyL_eq : (yL : V) = f.symm (x : _) :=
            (eL.coe_carrierEquiv_symm_apply ⟨(x : _), hx_L'⟩).trans
              (L.transportIsometry_symm_apply f _)
          rw [hyL_eq, f.apply_symm_apply]
        rwa [h2] at h1
      have hmk0 : (Submodule.Quotient.mk x : R_r.DiscriminantGroup) = 0 := by
        rw [← AddSubgroup.mem_bot, ← R_r.discriminantSubgroup_bot,
          R_r.mk_mem_discriminantSubgroup_iff]
        exact hx_Rr
      rw [hx_mk] at hmk0
      exact hw0 (φ.toAddEquiv.injective (hmk0.trans (map_zero _).symm))
    have hz_ge2 : (2 : ℤ) ≤ z := by omega
    have hz_ge2Q : (2 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz_ge2
    linarith
  exact ⟨r, H, hH, hmin, ⟨eL.trans (Isometry.ofEq hL'_eq)⟩⟩

end PaperLib.IntegralLattice
