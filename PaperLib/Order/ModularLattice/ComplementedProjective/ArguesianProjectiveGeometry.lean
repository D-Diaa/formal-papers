module

public import PaperLib.Order.Lattice.AtomisticModular
public import PaperLib.Order.Lattice.MetricLattice.Valuation
public import Mathlib.Algebra.Module.Submodule.Lattice

import PaperLib.Combinatorics.Configuration.AffinePlane
import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.DesarguesPlane
import PaperLib.Combinatorics.Configuration.MoultonPlane
import PaperLib.Order.Lattice.BirkhoffSublattice
import PaperLib.Order.Lattice.ForbiddenSublattice
import PaperLib.Order.Lattice.ModularHeightTwo
import PaperLib.Order.Lattice.Semimodular.ModularEquivalence
import PaperLib.Order.ModularLattice.DedekindJordanHolder.DedekindKuroshOre
import PaperLib.Order.Lattice.SemimodularLattice.Basic
import Mathlib.Combinatorics.Configuration
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.Length
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Modular Valuations, Birkhoff–Frink Decomposition, and Arguesian Projective Lattices

Develops four pillars of modular lattice theory and synthetic projective geometry under standard
Lean axioms:

1. **Metric modular valuations and finite-length modular rank**
   (`Order.GanterMeasureArguesian.modularLattice_rankSemimodular_valuation`): equivalence on
   finite-dimensional bounded lattices between modularity, bilateral semimodularity
   (`IsUpperModularLattice ∧ IsLowerModularLattice`), the Grassmann rank identity for
   `PaperLib.Order.rank`, and strict-monotone `PaperLib.Order.IsValuation` (inducing
   `PaperLib.Order.IsValuation.metricSpace`), together with the converse that any strictly
   monotone `ℕ`-valued modular valuation forces `FiniteDimensionalOrder` and `IsModularLattice`,
   and the exact characterization of `PaperLib.Order.rank` via `rk ⊥ = 0`, unit covering steps
   `a ⋖ b → rk b = rk a + 1`, and modularity.
2. **Birkhoff–Frink decomposition and irreducible rank dichotomy**
   (`Order.GanterMeasureArguesian.complementedModular_atomic_directProduct`): reusing
   `Order.ProjectiveGeometry`, `Order.ProjectiveGeometry.Subspace`, `ofLattice`,
   `subspaceOrderIso`, and `subspaceProdOrderIso` from `PaperLib.Order.Lattice.AtomisticModular`,
   every finite-length complemented modular lattice is both atomistic and coatomistic and
   decomposes as a finite direct product of simple, complemented, modular, atomistic,
   finite-dimensional irreducible projective subspace lattices, each either a 2-element Boolean
   factor of rank `1` or of rank `≥ 2` with at least three points on every nontrivial line, with
   rank additivity `PaperLib.Order.rank (⊤ : L) = ∑ c, PaperLib.Order.rank (⊤ : S_c)`.
3. **Jónsson's Arguesian identity and submodule lattices**
   (`Order.GanterMeasureArguesian.IsArguesianLattice`,
   `Order.GanterMeasureArguesian.desargues_collinear_of_isArguesianLattice`,
   `Order.GanterMeasureArguesian.submoduleLattice_isArguesian_desargues`): Arguesian lattices are
   modular, every distributive lattice is Arguesian, Arguesianity is invariant under order
   isomorphisms, central perspectivity implies axial collinearity, and every module lattice
   `Submodule R M` satisfies the Arguesian identity and projective Desargues collinearity.
4. **Non-Desarguesian Moulton rank-3 witness and positive sharpness witnesses**: lifts the
   projective completion of the Moulton affine plane to a simple, complemented, atomistic,
   rank-3 modular lattice `MoultonProjSubspace` violating `IsArguesianLattice`, contrasted with
   `Submodule ℚ (Fin 3 → ℚ)`, `Bool × Bool`, and the rank-2 simple non-distributive Arguesian
   lattice `ModularM (Fin 3)`.

## Source correspondence

Outlined in the paired LaTeX blueprint under `Order/ModularLattice/ComplementedProjective/`
(`\label{sec:arguesian-projective-geometry}`).
-/

public section

namespace Order.GanterMeasureArguesian

/-! ### 1. Metric Modular Valuations and Finite-Length Modular Rank -/

private lemma strictMono_nat_head_add_le {L : Type*} [Preorder L] {rk : L → ℕ}
    (hrk : StrictMono rk) (p : LTSeries L) :
    ∀ (i : ℕ) (hi : i < p.length + 1), rk p.head + i ≤ rk (p ⟨i, hi⟩) := by
  intro i hi
  induction i with
  | zero => simp [RelSeries.head]
  | succ k ih =>
    have hlt := hrk (p.strictMono (Fin.mk_lt_mk.mpr (by omega) :
      (⟨k, by omega⟩ : Fin (p.length + 1)) < ⟨k + 1, hi⟩))
    have ih' := ih (by omega)
    omega

private lemma strictMono_natCast_comp {L : Type*} [Preorder L] {f : L → ℕ}
    (hf : StrictMono f) : StrictMono (fun x ↦ (f x : ℝ)) :=
  fun _ _ h ↦ Nat.cast_lt.mpr (hf h)

private lemma exists_covBy_series_of_finiteDim {L : Type*} [PartialOrder L]
    [FiniteDimensionalOrder L] {a b : L} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = a ∧ s.last = b := by
  let R : SetRel L L := {(x, y) : L × L | x < y}
  let _ : WellFoundedLT L := SetRel.IsWellFounded.of_finiteDimensional R
  let _ : WellFoundedGT L := SetRel.IsWellFounded.of_finiteDimensional R.inv
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
  · let s0 : LTSeries L := ⟨1, ![a, b], fun i ↦ by fin_cases i; exact hlt⟩
    obtain ⟨t, i, hti, hi0, hilast⟩ := s0.exists_relSeries_covBy
    exact ⟨t, (congr_arg t hi0.symm).trans (congr_fun hti 0),
      (congr_arg t hilast.symm).trans (congr_fun hti (Fin.last 1))⟩

private lemma val_last_eq_head_add_length_of_covBy_series {L : Type*} [PartialOrder L]
    {rk : L → ℕ} (hcov : ∀ a b : L, a ⋖ b → rk b = rk a + 1)
    (s : RelSeries {(x, y) : L × L | x ⋖ y}) :
    rk s.last = rk s.head + s.length := by
  induction s using RelSeries.inductionOn with
  | singleton x => simp
  | cons q a ha ih =>
    simp only [RelSeries.head_cons, RelSeries.last_cons, RelSeries.cons_length]
    have hstep : rk q.head = rk a + 1 := hcov a q.head ha
    omega

private lemma strictMono_of_covBy_add_one {L : Type*} [PartialOrder L]
    [FiniteDimensionalOrder L] {rk : L → ℕ} (hcov : ∀ a b : L, a ⋖ b → rk b = rk a + 1) :
    StrictMono rk := by
  intro a b hab
  obtain ⟨s, hsa, hsb⟩ := exists_covBy_series_of_finiteDim hab.le
  have hlen := val_last_eq_head_add_length_of_covBy_series hcov s
  rw [hsa, hsb] at hlen
  have hs0 : s.length ≠ 0 := fun h0 ↦
    hab.ne (hsa.symm.trans ((congrArg s (Fin.ext (by simp [h0]) :
      (0 : Fin (s.length + 1)) = Fin.last s.length)).trans hsb))
  omega

/-- Any bounded lattice admitting a strictly monotone `ℕ`-valued modular valuation is
automatically `FiniteDimensionalOrder`, `IsModularLattice`, and both upper and lower
semimodular. -/
theorem finiteDimensionalOrder_and_modular_of_natValuation {L : Type*} [Lattice L]
    [BoundedOrder L] {rk : L → ℕ} (hs : StrictMono rk)
    (hv : PaperLib.Order.IsValuation (fun x : L ↦ (rk x : ℝ))) :
    FiniteDimensionalOrder L ∧ IsModularLattice L ∧
      IsUpperModularLattice L ∧ IsLowerModularLattice L := by
  have hfin : FiniteDimensionalOrder L := by
    refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, ?_⟩
    have hle_krull : Order.krullDim L ≤ (rk (⊤ : L) : WithBot ℕ∞) := by
      refine iSup_le fun p ↦ ?_
      have hlen := strictMono_nat_head_add_le hs p p.length (Nat.lt_succ_self p.length)
      have htop : rk p.last ≤ rk (⊤ : L) := hs.monotone le_top
      change rk p.head + p.length ≤ rk p.last at hlen
      exact_mod_cast (show p.length ≤ rk (⊤ : L) by omega)
    intro htop_eq
    rw [htop_eq, ← WithBot.coe_top, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hle_krull
    exact ENat.natCast_ne_top (rk (⊤ : L)) (top_unique hle_krull)
  have hmod : IsModularLattice L := hv.isModularLattice (strictMono_natCast_comp hs)
  have hsemi := (Order.isModularLattice_iff_semimodular (L := L)).mp hmod
  exact ⟨hfin, hmod, hsemi.1, hsemi.2⟩

/-- Non-instance `MetricSpace` induced on a lattice by a strictly monotone modular valuation,
constructed via `PaperLib.Order.IsValuation.metricSpace`. -/
@[instance_reducible]
noncomputable def rankMetricSpace {L : Type*} [Lattice L] {v : L → ℝ}
    (hv : PaperLib.Order.IsValuation v) (hs : StrictMono v) : MetricSpace L :=
  hv.metricSpace hs

/-- Characterization of `PaperLib.Order.rank` together with `IsModularLattice` on a
finite-dimensional bounded lattice: `rk = PaperLib.Order.rank ∧ IsModularLattice L` holds iff
`rk ⊥ = 0`, `rk` increases by `1` along every covering edge `a ⋖ b`, and `rk` induces a modular
valuation. -/
theorem eq_rank_and_isModularLattice_iff {L : Type*} [Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] (rk : L → ℕ) :
    (rk = PaperLib.Order.rank ∧ IsModularLattice L) ↔
      rk ⊥ = 0 ∧ (∀ a b : L, a ⋖ b → rk b = rk a + 1) ∧
        PaperLib.Order.IsValuation (fun x : L ↦ (rk x : ℝ)) := by
  constructor
  · rintro ⟨rfl, hmod⟩
    have hsemi := (Order.isModularLattice_iff_semimodular (L := L)).mp hmod
    let _ := hsemi.1; let _ := hsemi.2
    refine ⟨PaperLib.Order.rank_bot,
      fun a b hab ↦ (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hab).2,
      fun a b ↦ ?_⟩
    have := Order.rank_sup_add_rank_inf_eq_of_semimodular a b
    dsimp only; exact_mod_cast (show PaperLib.Order.rank a + PaperLib.Order.rank b =
      PaperLib.Order.rank (a ⊓ b) + PaperLib.Order.rank (a ⊔ b) by omega)
  · rintro ⟨hbot, hcov, hv⟩
    have hs : StrictMono rk := strictMono_of_covBy_add_one hcov
    have hmod : IsModularLattice L := hv.isModularLattice (strictMono_natCast_comp hs)
    let _ : IsUpperModularLattice L := inferInstance
    refine ⟨funext fun x ↦ ?_, hmod⟩
    obtain ⟨s, hsa, hsb⟩ := exists_covBy_series_of_finiteDim (bot_le : (⊥ : L) ≤ x)
    have h1 := val_last_eq_head_add_length_of_covBy_series hcov s
    have h2 := val_last_eq_head_add_length_of_covBy_series
      (fun a b hab ↦ (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hab).2) s
    rw [hsa, hsb, hbot] at h1; rw [hsa, hsb, PaperLib.Order.rank_bot] at h2; omega

/-- **Rank–Semimodularity–Valuation Equivalence**:
1. On any finite-dimensional bounded lattice `L`, modularity, bilateral semimodularity
   (`IsUpperModularLattice L ∧ IsLowerModularLattice L`), the `PaperLib.Order.rank` Grassmann
   identity, the valuation property for `PaperLib.Order.rank`, and existence of a strictly
   monotone real valuation are pairwise equivalent, and `PaperLib.Order.rank` is uniquely
   characterized by `rk ⊥ = 0`, unit covering increments, and the valuation equation.
2. Without assuming finite-dimensionality a priori, any bounded lattice admitting a strictly
   monotone `ℕ`-valued modular valuation is automatically `FiniteDimensionalOrder`,
   `IsModularLattice`, upper and lower semimodular, and carries the induced `MetricSpace`. -/
theorem modularLattice_rankSemimodular_valuation (L : Type*) [Lattice L] [BoundedOrder L] :
    (∀ (_ : FiniteDimensionalOrder L),
      (IsModularLattice L ↔ IsUpperModularLattice L ∧ IsLowerModularLattice L) ∧
      (IsModularLattice L ↔ ∀ a b : L,
        PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
          PaperLib.Order.rank a + PaperLib.Order.rank b) ∧
      (IsModularLattice L ↔ PaperLib.Order.IsValuation (fun x : L ↦ (PaperLib.Order.rank x : ℝ))) ∧
      (IsModularLattice L ↔ ∃ v : L → ℝ, StrictMono v ∧ PaperLib.Order.IsValuation v) ∧
      (∀ rk : L → ℕ,
        (rk = PaperLib.Order.rank ∧ IsModularLattice L) ↔
          rk ⊥ = 0 ∧ (∀ a b : L, a ⋖ b → rk b = rk a + 1) ∧
            PaperLib.Order.IsValuation (fun x : L ↦ (rk x : ℝ)))) ∧
    (∀ rk : L → ℕ, StrictMono rk → PaperLib.Order.IsValuation (fun x : L ↦ (rk x : ℝ)) →
      FiniteDimensionalOrder L ∧ IsModularLattice L ∧
        IsUpperModularLattice L ∧ IsLowerModularLattice L ∧ Nonempty (MetricSpace L)) := by
  refine ⟨fun hfin ↦ ?_, fun rk hs hv ↦ ?_⟩
  · have h1 : IsModularLattice L ↔ IsUpperModularLattice L ∧ IsLowerModularLattice L :=
      Order.isModularLattice_iff_semimodular
    have h3 : IsModularLattice L ↔
        PaperLib.Order.IsValuation (fun x : L ↦ (PaperLib.Order.rank x : ℝ)) :=
      ⟨fun hmod ↦ ((eq_rank_and_isModularLattice_iff PaperLib.Order.rank).mp ⟨rfl, hmod⟩).2.2,
        fun hv ↦ hv.isModularLattice (strictMono_natCast_comp PaperLib.Order.rank_strictMono)⟩
    have h2 : IsModularLattice L ↔ ∀ a b : L,
        PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
          PaperLib.Order.rank a + PaperLib.Order.rank b := by
      constructor
      · intro hmod a b
        have hsemi := h1.mp hmod
        let _ := hsemi.1; let _ := hsemi.2
        exact Order.rank_sup_add_rank_inf_eq_of_semimodular a b
      · intro hrank
        refine h3.mpr fun a b ↦ ?_
        have hcast : ((PaperLib.Order.rank a + PaperLib.Order.rank b : ℕ) : ℝ) =
            ((PaperLib.Order.rank (a ⊓ b) + PaperLib.Order.rank (a ⊔ b) : ℕ) : ℝ) := by
          exact_mod_cast (show PaperLib.Order.rank a + PaperLib.Order.rank b =
            PaperLib.Order.rank (a ⊓ b) + PaperLib.Order.rank (a ⊔ b) by
              have := hrank a b; omega)
        simpa [Nat.cast_add] using hcast
    have h4 : IsModularLattice L ↔ ∃ v : L → ℝ, StrictMono v ∧ PaperLib.Order.IsValuation v :=
      ⟨fun hmod ↦ ⟨fun x ↦ (PaperLib.Order.rank x : ℝ),
        strictMono_natCast_comp PaperLib.Order.rank_strictMono, h3.mp hmod⟩,
        fun ⟨_, hs, hv⟩ ↦ hv.isModularLattice hs⟩
    exact ⟨h1, h2, h3, h4, eq_rank_and_isModularLattice_iff⟩
  · obtain ⟨hfin, hmod, hu, hl⟩ := finiteDimensionalOrder_and_modular_of_natValuation hs hv
    exact ⟨hfin, hmod, hu, hl, ⟨rankMetricSpace hv (strictMono_natCast_comp hs)⟩⟩

/-! ### 2. Birkhoff–Frink Direct Product Decomposition -/

private lemma subspace_rank_pos_of_irreducible {P : Type*}
    (G : Order.ProjectiveGeometry P) (hG : G.IsIrreducible)
    [FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G)] :
    1 ≤ PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) := by
  rw [Order.ProjectiveGeometry.isIrreducible_iff] at hG
  let _ : Nontrivial (Order.ProjectiveGeometry.Subspace G) :=
    Order.ProjectiveGeometry.Subspace.nontrivial_iff_nonempty.mpr hG.1
  have hlt_rk :=
    PaperLib.Order.rank_strictMono (bot_lt_top : (⊥ : Order.ProjectiveGeometry.Subspace G) < ⊤)
  rw [PaperLib.Order.rank_bot] at hlt_rk
  exact hlt_rk

private lemma subspace_iso_bool_of_rank_one {P : Type*}
    (G : Order.ProjectiveGeometry P) [Nontrivial (Order.ProjectiveGeometry.Subspace G)]
    [FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G)]
    (hrk : PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) = 1) :
    Nonempty (Order.ProjectiveGeometry.Subspace G ≃o Bool) := by
  classical
  have h2 : ∀ U : Order.ProjectiveGeometry.Subspace G, U = ⊥ ∨ U = ⊤ := fun U ↦ by
    by_contra hnot; push Not at hnot
    have h1 : 0 < PaperLib.Order.rank U := by
      simpa [PaperLib.Order.rank_bot] using
        PaperLib.Order.rank_strictMono (bot_lt_iff_ne_bot.mpr hnot.1)
    have h3 : PaperLib.Order.rank U < 1 := by
      simpa [hrk] using PaperLib.Order.rank_strictMono (lt_top_iff_ne_top.mpr hnot.2)
    omega
  have hbt : (⊥ : Order.ProjectiveGeometry.Subspace G) ≠ ⊤ := bot_ne_top
  refine ⟨⟨⟨fun U ↦ decide (U = ⊤), fun b ↦ if b then ⊤ else ⊥,
    fun U ↦ by rcases h2 U with rfl | rfl <;> simp [hbt],
    fun b ↦ by cases b <;> simp [hbt]⟩,
    fun {U V} ↦ by rcases h2 U with rfl | rfl <;> rcases h2 V with rfl | rfl <;> simp [hbt]⟩⟩

private lemma three_le_enatCard_of_three_distinct {α : Type*} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (3 : ℕ∞) ≤ ENat.card α := by
  classical
  let f : Fin 3 → α := ![x, y, z]
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact (hxy hij).elim | exact (hxy hij.symm).elim |
        exact (hxz hij).elim | exact (hxz hij.symm).elim |
        exact (hyz hij).elim | exact (hyz hij.symm).elim
  simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hf

/-- **Projective–Boolean Rank Dichotomy**: for any finite-dimensional irreducible projective
geometry `G`, either `Subspace G` has rank `1` and is order-isomorphic to `Bool`, or `Subspace G`
has rank `≥ 2`, at least `3` atoms (`ENat.card`), and every line spanned by two distinct atoms
contains a third distinct atom. -/
theorem irreducible_subspace_rank_dichotomy {P : Type*}
    (G : Order.ProjectiveGeometry P) (hG : G.IsIrreducible)
    [FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G)] :
    (PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) = 1 ∧
      Nonempty (Order.ProjectiveGeometry.Subspace G ≃o Bool)) ∨
    (2 ≤ PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) ∧
      (3 : ℕ∞) ≤ ENat.card {a : Order.ProjectiveGeometry.Subspace G // IsAtom a} ∧
      ∀ a b : Order.ProjectiveGeometry.Subspace G, IsAtom a → IsAtom b → a ≠ b →
        ∃ c : Order.ProjectiveGeometry.Subspace G, IsAtom c ∧ c ≤ a ⊔ b ∧ c ≠ a ∧ c ≠ b) := by
  have hG_iff := (Order.ProjectiveGeometry.isIrreducible_iff (G := G)).mp hG
  let _ : Nontrivial (Order.ProjectiveGeometry.Subspace G) :=
    Order.ProjectiveGeometry.Subspace.nontrivial_iff_nonempty.mpr hG_iff.1
  have hrk1 := subspace_rank_pos_of_irreducible G hG
  by_cases h1 : PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) = 1
  · exact Or.inl ⟨h1, subspace_iso_bool_of_rank_one G h1⟩
  · have h2 : 2 ≤ PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) := by omega
    right
    obtain ⟨p⟩ := hG_iff.1
    have hp_rank :
        PaperLib.Order.rank (Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p) = 1 := by
      have hcov :=
        (Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint (G := G) p).bot_covBy
      simpa [PaperLib.Order.rank_bot] using
        (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2
    have hp_ne_top : Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ≠ ⊤ := fun heq ↦ by
      rw [heq] at hp_rank; omega
    have hq_ex : ∃ q : P, q ≠ p := by
      by_contra hno; push Not at hno
      exact hp_ne_top (Order.ProjectiveGeometry.Subspace.ext fun q ↦ by simp [hno q])
    obtain ⟨q, hqp⟩ := hq_ex
    obtain ⟨r, _, hrp, hrq⟩ := hG_iff.2 p q hqp.symm
    have hpt_ne : ∀ {u v : P}, u ≠ v →
        (⟨Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) u,
          Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint u⟩ :
          {a : Order.ProjectiveGeometry.Subspace G // IsAtom a}) ≠
        ⟨Order.ProjectiveGeometry.Subspace.atomOfPoint v,
          Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint v⟩ := fun huv h ↦
      huv (Order.ProjectiveGeometry.Subspace.atomOfPoint_injective (congrArg Subtype.val h))
    have ha_card :
        (3 : ℕ∞) ≤ ENat.card {a : Order.ProjectiveGeometry.Subspace G // IsAtom a} :=
      three_le_enatCard_of_three_distinct
        (hpt_ne hqp.symm) (hpt_ne hrp.symm) (hpt_ne hrq.symm)
    refine ⟨h2, ha_card, fun a b ha hb hab ↦ ?_⟩
    obtain ⟨pa, rfl⟩ := (Order.ProjectiveGeometry.Subspace.isAtom_iff a).mp ha
    obtain ⟨pb, rfl⟩ := (Order.ProjectiveGeometry.Subspace.isAtom_iff b).mp hb
    have hpab : pa ≠ pb := fun h ↦ hab (congrArg _ h)
    obtain ⟨pc, hpc_line, hpc_a, hpc_b⟩ := hG_iff.2 pa pb hpab
    refine ⟨Order.ProjectiveGeometry.Subspace.atomOfPoint pc,
      Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint pc, ?_,
      fun h ↦ hpc_a (Order.ProjectiveGeometry.Subspace.atomOfPoint_injective h),
      fun h ↦ hpc_b (Order.ProjectiveGeometry.Subspace.atomOfPoint_injective h)⟩
    intro s hs
    rw [Order.ProjectiveGeometry.Subspace.mem_atomOfPoint] at hs
    rw [hs]
    exact (Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint pa pb pc).mpr hpc_line

/-- Finite-cardinality sharpening of `irreducible_subspace_rank_dichotomy`: when the set of atoms
is finite and `2 ≤ PaperLib.Order.rank (⊤ : Subspace G)`,
`3 ≤ Nat.card {a : Subspace G // IsAtom a}`. -/
theorem three_le_natCard_atoms_of_irreducible_rank_ge_two {P : Type*}
    (G : Order.ProjectiveGeometry P) (hG : G.IsIrreducible)
    [FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G)]
    [Finite {a : Order.ProjectiveGeometry.Subspace G // IsAtom a}]
    (h2 : 2 ≤ PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G)) :
    3 ≤ Nat.card {a : Order.ProjectiveGeometry.Subspace G // IsAtom a} := by
  rcases irreducible_subspace_rank_dichotomy G hG with ⟨h1, _⟩ | ⟨_, hcard, _⟩
  · omega
  · cases nonempty_fintype {a : Order.ProjectiveGeometry.Subspace G // IsAtom a}
    rw [ENat.card_eq_coe_fintype_card] at hcard
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hcard

private lemma pi_covBy_iff_unique_coord {ι : Type*} {S : ι → Type*}
    [∀ c, PartialOrder (S c)] {f g : ∀ c, S c} :
    f ⋖ g → ∃ c₀ : ι, (f c₀ ⋖ g c₀) ∧ ∀ c : ι, c ≠ c₀ → f c = g c := by
  intro hcov
  have hlt : f < g := hcov.lt
  rw [Pi.lt_def] at hlt
  obtain ⟨hle, c₀, hlt0⟩ := hlt
  have huniq : ∀ c : ι, c ≠ c₀ → f c = g c := by
    intro c hne
    by_contra hne_fg
    have hlt_c : f c < g c := (hle c).lt_of_ne hne_fg
    classical
    let m : ∀ d, S d := Function.update f c₀ (g c₀)
    have hfm : f < m := Pi.lt_def.mpr
      ⟨fun d ↦ by
          by_cases hd : d = c₀
          · subst hd; simp [m, hlt0.le]
          · dsimp only [m]; rw [Function.update_of_ne hd],
        c₀, by simp [m, hlt0]⟩
    have hmg : m < g := Pi.lt_def.mpr
      ⟨fun d ↦ by
          by_cases hd : d = c₀
          · subst hd; simp [m]
          · dsimp only [m]; rw [Function.update_of_ne hd]; exact hle d,
        c, by simp [m, hne, hlt_c]⟩
    exact hcov.2 hfm hmg
  refine ⟨c₀, ⟨hlt0, fun u hfu hug ↦ ?_⟩, huniq⟩
  classical
  let m : ∀ d, S d := Function.update f c₀ u
  have hfm : f < m := Pi.lt_def.mpr
    ⟨fun d ↦ by
        by_cases hd : d = c₀
        · subst hd; simp [m, hfu.le]
        · dsimp only [m]; rw [Function.update_of_ne hd],
      c₀, by simp [m, hfu]⟩
  have hmg : m < g := Pi.lt_def.mpr
    ⟨fun d ↦ by
        by_cases hd : d = c₀
        · subst hd; simp [m, hug.le]
        · dsimp only [m]; rw [Function.update_of_ne hd]; exact hle d,
      c₀, by simp [m, hug]⟩
  exact hcov.2 hfm hmg

/-- **Product Rank Additivity**: for any finite family of finite-dimensional bounded modular
lattices `S c`, the product lattice `∀ c, S c` is finite-dimensional and modular with
`PaperLib.Order.rank f = ∑ c, PaperLib.Order.rank (f c)` and
`PaperLib.Order.rank (⊤ : ∀ c, S c) = ∑ c, PaperLib.Order.rank (⊤ : S c)`. -/
theorem rank_pi_eq_sum {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ c, Lattice (S c)] [∀ c, BoundedOrder (S c)]
    [∀ c, IsModularLattice (S c)] [∀ c, FiniteDimensionalOrder (S c)] :
    FiniteDimensionalOrder (∀ c, S c) ∧ IsModularLattice (∀ c, S c) ∧
      (∀ f : ∀ c, S c, PaperLib.Order.rank f = ∑ c : ι, PaperLib.Order.rank (f c)) ∧
      PaperLib.Order.rank (⊤ : ∀ c, S c) = ∑ c : ι, PaperLib.Order.rank (⊤ : S c) := by
  let rk : (∀ c, S c) → ℕ := fun f ↦ ∑ c : ι, PaperLib.Order.rank (f c)
  have hrk_strict : StrictMono rk := by
    intro f g hfg
    rw [Pi.lt_def] at hfg
    obtain ⟨hle, c₀, hlt0⟩ := hfg
    exact Finset.sum_lt_sum (fun c _ ↦ PaperLib.Order.rank_mono (hle c))
      ⟨c₀, Finset.mem_univ c₀, PaperLib.Order.rank_strictMono hlt0⟩
  have hrk_val : PaperLib.Order.IsValuation (fun f ↦ (rk f : ℝ)) := by
    intro f g
    have hsum : rk f + rk g = rk (f ⊓ g) + rk (f ⊔ g) := by
      simp only [rk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hmod := (Order.isModularLattice_iff_semimodular (L := S c)).mp inferInstance
      let _ := hmod.1; let _ := hmod.2
      have heq := Order.rank_sup_add_rank_inf_eq_of_semimodular (f c) (g c)
      dsimp only [Pi.inf_apply, Pi.sup_apply]
      omega
    have hcast : ((rk f + rk g : ℕ) : ℝ) = ((rk (f ⊓ g) + rk (f ⊔ g) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    simpa [Nat.cast_add] using hcast
  obtain ⟨hfin, hmod, _, _⟩ := finiteDimensionalOrder_and_modular_of_natValuation hrk_strict hrk_val
  have hbot : rk ⊥ = 0 := by simp [rk, PaperLib.Order.rank_bot]
  have hcov : ∀ f g : ∀ c, S c, f ⋖ g → rk g = rk f + 1 := by
    intro f g hfg
    obtain ⟨c₀, hcov₀, huniq⟩ := pi_covBy_iff_unique_coord hfg
    classical
    have hmod₀ := (Order.isModularLattice_iff_semimodular (L := S c₀)).mp inferInstance
    let _ := hmod₀.1
    have hrk₀ := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hcov₀).2
    have hdiff : ∑ c : ι, PaperLib.Order.rank (g c) =
        (∑ c ∈ Finset.univ.erase c₀, PaperLib.Order.rank (f c)) +
          (PaperLib.Order.rank (f c₀) + 1) := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ PaperLib.Order.rank (g c))
          (Finset.mem_univ c₀),
        add_comm, hrk₀]
      congr 1
      exact Finset.sum_congr rfl fun c hc ↦
        congrArg PaperLib.Order.rank (huniq c (Finset.ne_of_mem_erase hc)).symm
    have hsumf : ∑ c : ι, PaperLib.Order.rank (f c) =
        (∑ c ∈ Finset.univ.erase c₀, PaperLib.Order.rank (f c)) +
          PaperLib.Order.rank (f c₀) := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ PaperLib.Order.rank (f c))
          (Finset.mem_univ c₀),
        add_comm]
    dsimp only [rk]
    omega
  have hrk_eq : rk = PaperLib.Order.rank :=
    ((eq_rank_and_isModularLattice_iff rk).mpr ⟨hbot, hcov, hrk_val⟩).1
  have hfn : ∀ f : ∀ c, S c,
      PaperLib.Order.rank f = ∑ c : ι, PaperLib.Order.rank (f c) := fun f ↦ by
    simpa [rk] using (congrFun hrk_eq f).symm
  exact ⟨hfin, hmod, hfn, hfn ⊤⟩

private lemma finiteDimensionalOrder_subspace_component {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] [FiniteDimensionalOrder L]
    (c : Quotient (Order.ProjectiveGeometry.ofLattice L).collinearRel) :
    FiniteDimensionalOrder
      (Order.ProjectiveGeometry.Subspace
        ((Order.ProjectiveGeometry.ofLattice L).component c)) := by
  classical
  let G := Order.ProjectiveGeometry.ofLattice L
  let S := fun d ↦ Order.ProjectiveGeometry.Subspace (G.component d)
  let _ : WellFoundedLT L := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT L := Order.wellFoundedGT_of_finiteDimensionalOrder
  let e : L ≃o ∀ d, S d := (Order.ProjectiveGeometry.subspaceOrderIso (L := L)).trans
    (Order.ProjectiveGeometry.subspaceProdOrderIso G)
  let emb : S c → ∀ d, S d := Function.update (fun _ ↦ ⊥) c
  have hemb : StrictMono emb := by
    intro u v huv
    rw [Pi.lt_def]
    refine ⟨fun d ↦ ?_, c, by simp [emb, huv]⟩
    by_cases hd : d = c
    · subst hd; simp [emb, huv.le]
    · simp [emb, hd]
  have hle : Order.krullDim (S c) ≤ Order.krullDim L :=
    (Order.krullDim_le_of_strictMono emb hemb).trans_eq (Order.krullDim_eq_of_orderIso e).symm
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, fun htop ↦ ?_⟩
  rw [htop] at hle
  exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

/-- **Birkhoff–Frink Direct Product Decomposition Theorem**: every finite-dimensional complemented
modular lattice `L` is both atomistic and coatomistic, and is order-isomorphic to a finite product
`∀ c : ι, Subspace (G c)` of simple, complemented, modular, atomistic, finite-dimensional
irreducible projective geometry subspace lattices, each either a 2-element Boolean lattice of rank
`1` or of rank `≥ 2` with lines of at least `3` points, with total rank
`PaperLib.Order.rank (⊤ : L) = ∑ c, PaperLib.Order.rank (⊤ : Subspace (G c))`. -/
theorem complementedModular_atomic_directProduct.{u} {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [ComplementedLattice L] [FiniteDimensionalOrder L] :
    IsAtomistic L ∧ IsCoatomistic L ∧
      ∃ (ι : Type u) (_ : Fintype ι) (P : ι → Type u) (G : ∀ c : ι, Order.ProjectiveGeometry (P c)),
        (∀ c : ι,
          (G c).IsIrreducible ∧
          FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace (G c)) ∧
          _root_.IsSimpleLattice (Order.ProjectiveGeometry.Subspace (G c)) ∧
          ComplementedLattice (Order.ProjectiveGeometry.Subspace (G c)) ∧
          IsModularLattice (Order.ProjectiveGeometry.Subspace (G c)) ∧
          IsAtomistic (Order.ProjectiveGeometry.Subspace (G c)) ∧
          ((PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace (G c)) = 1 ∧
              Nonempty (Order.ProjectiveGeometry.Subspace (G c) ≃o Bool)) ∨
            (2 ≤ PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace (G c)) ∧
              (3 : ℕ∞) ≤
                ENat.card {a : Order.ProjectiveGeometry.Subspace (G c) // IsAtom a} ∧
              ∀ a b : Order.ProjectiveGeometry.Subspace (G c),
                IsAtom a → IsAtom b → a ≠ b →
                ∃ d : Order.ProjectiveGeometry.Subspace (G c),
                  IsAtom d ∧ d ≤ a ⊔ b ∧ d ≠ a ∧ d ≠ b))) ∧
        Nonempty (L ≃o ∀ c : ι, Order.ProjectiveGeometry.Subspace (G c)) ∧
        PaperLib.Order.rank (⊤ : L) =
          ∑ c : ι, PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace (G c)) := by
  let _ : IsAtomistic L := Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr ‹_›
  let _ : WellFoundedLT L := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT L := Order.wellFoundedGT_of_finiteDimensionalOrder
  let _ : IsCoatomistic L := Order.IsAtomistic.isCoatomistic_of_isModularLattice
  let G0 := Order.ProjectiveGeometry.ofLattice L
  let ι := Quotient G0.collinearRel
  let _ : FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G0) :=
    Order.ProjectiveGeometry.finiteDimensionalOrder_subspace_ofLattice
  let _ : Finite ι := Order.ProjectiveGeometry.finite_quotient_collinearRel G0
  let _ : Fintype ι := Fintype.ofFinite ι
  let P : ι → Type u := fun c ↦ {p : {a : L // IsAtom a} // Quotient.mk G0.collinearRel p = c}
  let G : ∀ c : ι, Order.ProjectiveGeometry (P c) := fun c ↦ G0.component c
  let S : ι → Type u := fun c ↦ Order.ProjectiveGeometry.Subspace (G c)
  have hcomp : ∀ c : ι,
      (G c).IsIrreducible ∧ FiniteDimensionalOrder (S c) ∧ _root_.IsSimpleLattice (S c) ∧
      ComplementedLattice (S c) ∧ IsModularLattice (S c) ∧ IsAtomistic (S c) ∧
      ((PaperLib.Order.rank (⊤ : S c) = 1 ∧ Nonempty (S c ≃o Bool)) ∨
        (2 ≤ PaperLib.Order.rank (⊤ : S c) ∧ (3 : ℕ∞) ≤ ENat.card {a : S c // IsAtom a} ∧
          ∀ a b : S c, IsAtom a → IsAtom b → a ≠ b →
            ∃ d : S c, IsAtom d ∧ d ≤ a ⊔ b ∧ d ≠ a ∧ d ≠ b)) := by
    intro c
    have hirr : (G c).IsIrreducible := G0.isIrreducible_component c
    have hfin_c : FiniteDimensionalOrder (S c) := finiteDimensionalOrder_subspace_component c
    let _ : Nontrivial (S c) := Order.ProjectiveGeometry.Subspace.nontrivial_iff_nonempty.mpr
      ((Order.ProjectiveGeometry.isIrreducible_iff (G := G c)).mp hirr).1
    have hsimp_c : _root_.IsSimpleLattice (S c) :=
      (Order.ProjectiveGeometry.isSimpleLattice_subspace_iff (G c)).mp hirr
    have hcompl_c : ComplementedLattice (S c) :=
      Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mp inferInstance
    exact ⟨hirr, hfin_c, hsimp_c, hcompl_c, inferInstance, inferInstance,
      irreducible_subspace_rank_dichotomy (G c) hirr⟩
  let e : L ≃o ∀ c : ι, S c :=
    (Order.ProjectiveGeometry.subspaceOrderIso (L := L)).trans
      (Order.ProjectiveGeometry.subspaceProdOrderIso G0)
  let _ : ∀ c, FiniteDimensionalOrder (S c) := fun c ↦ (hcomp c).2.1
  let _ : ∀ c, IsModularLattice (S c) := fun _ ↦ inferInstance
  have hpi := rank_pi_eq_sum S
  let _ : FiniteDimensionalOrder (∀ c : ι, S c) := hpi.1
  have hrank_top : PaperLib.Order.rank (⊤ : L) = PaperLib.Order.rank (⊤ : ∀ c : ι, S c) := by
    simp only [PaperLib.Order.rank_def]
    rw [← e.map_top, Order.height_orderIso]
  exact ⟨‹_›, ‹_›, ι, ‹_›, P, G, hcomp, ⟨e⟩, hrank_top.trans hpi.2.2.2⟩

/-! ### 3. Jónsson's Arguesian Identity and Submodule Lattices -/

/-- Jónsson's Arguesian lattice identity: for any two triangles `(a₀, a₁, a₂)` and `(b₀, b₁, b₂)`
in `L`, with `cᵢ = (aⱼ ⊔ aₖ) ⊓ (bⱼ ⊔ bₖ)` and `c = c₂ ⊓ (c₀ ⊔ c₁)`, the perspective inequality
`(a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c))` holds. -/
@[expose] def IsArguesianLattice (L : Type*) [Lattice L] : Prop :=
  ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
    let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
    let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
    let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
    let c := c₂ ⊓ (c₀ ⊔ c₁)
    (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c))

/-- Definitional formula for `Order.GanterMeasureArguesian.IsArguesianLattice`. -/
lemma isArguesianLattice_def (L : Type*) [Lattice L] :
    IsArguesianLattice L =
      (∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
        let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
        let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
        let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
        let c := c₂ ⊓ (c₀ ⊔ c₁)
        (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c))) :=
  rfl

/-- Characterization of `Order.GanterMeasureArguesian.IsArguesianLattice`. -/
@[simp, grind =]
theorem isArguesianLattice_iff (L : Type*) [Lattice L] :
    IsArguesianLattice L ↔
      ∀ a₀ a₁ a₂ b₀ b₁ b₂ : L,
        let c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
        let c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
        let c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
        let c := c₂ ⊓ (c₀ ⊔ c₁)
        (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c)) :=
  Iff.rfl

private theorem isArguesianLattice_iff_closureModular (L : Type*) [Lattice L] :
    IsArguesianLattice L ↔ OrderTheory.ClosureModular.IsArguesianLattice L := by
  rw [isArguesianLattice_iff, OrderTheory.ClosureModular.isArguesianLattice_iff]

/-- Every Arguesian lattice is modular (Jónsson). -/
theorem isModularLattice_of_isArguesianLattice {L : Type*} [Lattice L]
    (h : IsArguesianLattice L) : IsModularLattice L :=
  OrderTheory.ClosureModular.isModularLattice_of_isArguesianLattice
    ((isArguesianLattice_iff_closureModular L).mp h)

/-- Every distributive lattice is Arguesian. -/
theorem isArguesianLattice_of_distribLattice (L : Type*) [DistribLattice L] :
    IsArguesianLattice L :=
  (isArguesianLattice_iff_closureModular L).mpr
    (OrderTheory.ClosureModular.isArguesianLattice_of_distribLattice L)

private lemma isArguesianLattice_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (h : IsArguesianLattice L₁) : IsArguesianLattice L₂ := by
  intro a₀ a₁ a₂ b₀ b₁ b₂
  have hinst := h (e.symm a₀) (e.symm a₁) (e.symm a₂) (e.symm b₀) (e.symm b₁) (e.symm b₂)
  dsimp only at hinst ⊢
  rw [← e.le_iff_le] at hinst
  simpa [e.map_inf, e.map_sup, e.apply_symm_apply] using hinst

/-- Order isomorphisms preserve and reflect `IsArguesianLattice`. -/
theorem OrderIso.isArguesianLattice_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : IsArguesianLattice L₁ ↔ IsArguesianLattice L₂ :=
  ⟨isArguesianLattice_of_orderIso e, isArguesianLattice_of_orderIso e.symm⟩

private theorem sublattice_isArguesianLattice {L : Type*} [Lattice L]
    (hL : IsArguesianLattice L) (K : Sublattice L) : IsArguesianLattice K := by
  intro a₀ a₁ a₂ b₀ b₁ b₂
  exact hL a₀.1 a₁.1 a₂.1 b₀.1 b₁.1 b₂.1

/-- **Projective Desargues Collinearity from Arguesianity**: in any bounded Arguesian lattice `L`,
if two triangles `(a₀, a₁, a₂)` and `(b₀, b₁, b₂)` are centrally perspective from an atom `p`
(`p ≤ (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂)`) with atoms `a₀, b₀`, `p ≠ b₀`, `¬ a₀ ≤ a₁`,
and `c₂ = (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)` atomic, then `c₂ ≤ c₀ ⊔ c₁`. -/
theorem desargues_collinear_of_isArguesianLattice {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsArguesianLattice L) {p a₀ a₁ a₂ b₀ b₁ b₂ : L}
    (hp : IsAtom p) (ha₀ : IsAtom a₀) (hb₀ : IsAtom b₀)
    (hpb : p ≠ b₀) (ha₀₁ : ¬ a₀ ≤ a₁)
    (hpersp : p ≤ (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂))
    (hc₂ : IsAtom ((a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁))) :
    (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁) ≤ ((a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)) ⊔ ((a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)) := by
  by_contra hnot
  set c₀ := (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)
  set c₁ := (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂)
  set c₂ := (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)
  set c := c₂ ⊓ (c₀ ⊔ c₁)
  have hc_bot : c = ⊥ := (hc₂.le_iff.mp inf_le_left).resolve_right fun heq ↦
    hnot ((heq.symm.le).trans inf_le_right)
  have ha_bot : a₀ ⊓ (a₁ ⊔ c) = ⊥ := by
    rw [hc_bot, sup_bot_eq]
    exact (ha₀.le_iff.mp inf_le_left).resolve_right fun heq ↦ ha₀₁ (heq ▸ inf_le_right)
  have harg := hL a₀ a₁ a₂ b₀ b₁ b₂
  dsimp only at harg
  change (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) ≤ (a₀ ⊓ (a₁ ⊔ c)) ⊔ (b₀ ⊓ (b₁ ⊔ c)) at harg
  rw [ha_bot, hc_bot, bot_sup_eq, sup_bot_eq] at harg
  have hple : p ≤ b₀ := (hpersp.trans harg).trans inf_le_left
  exact hpb ((hb₀.le_iff_eq hp.1).mp hple)

/-- **Arguesian and Desargues Theorem for Module Lattices**: for every ring `R` and left
`R`-module `M`, the submodule lattice `Submodule R M` is Arguesian, modular, and satisfies
projective Desargues collinearity. -/
theorem submoduleLattice_isArguesian_desargues (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] :
    IsArguesianLattice (Submodule R M) ∧ IsModularLattice (Submodule R M) ∧
      (∀ {p a₀ a₁ a₂ b₀ b₁ b₂ : Submodule R M},
        IsAtom p → IsAtom a₀ → IsAtom b₀ → p ≠ b₀ → ¬ a₀ ≤ a₁ →
        p ≤ (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) →
        IsAtom ((a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁)) →
        (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁) ≤
          ((a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂)) ⊔ ((a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂))) :=
  have harg : IsArguesianLattice (Submodule R M) :=
    (isArguesianLattice_iff_closureModular _).mpr
      (OrderTheory.ClosureModular.isArguesianLattice_submodule R M)
  ⟨harg, isModularLattice_of_isArguesianLattice harg,
    fun hp ha₀ hb₀ hpb ha₀₁ hpersp hc₂ ↦
      desargues_collinear_of_isArguesianLattice harg hp ha₀ hb₀ hpb ha₀₁ hpersp hc₂⟩

/-! ### 4. Non-Desarguesian Moulton Rank-3 Witness and Sharpness Witnesses -/

private lemma mkLine_eq_of_mem_of_ne (P L : Type*) [Membership P L]
    [Configuration.HasLines P L] {p q r s : P} (hpq : p ≠ q) (hrs : r ≠ s)
    (hr : r ∈ Configuration.HasLines.mkLine (L := L) hpq)
    (hs : s ∈ Configuration.HasLines.mkLine (L := L) hpq) :
    Configuration.HasLines.mkLine (L := L) hrs = Configuration.HasLines.mkLine (L := L) hpq :=
  have h1 := Configuration.HasLines.mkLine_ax (L := L) hrs
  (Configuration.Nondegenerate.eq_or_eq h1.1 h1.2 hr hs).resolve_left hrs

private noncomputable def projectiveGeometryOfPlane (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] : Order.ProjectiveGeometry P where
  line p q :=
    @dite (Set P) (p = q) (Classical.propDecidable _) (fun _ ↦ {p})
      (fun h ↦ {r : P | r ∈ Configuration.HasLines.mkLine (L := L) h})
  mem_line_left p q := by
    by_cases h : p = q
    · rw [dite_eq_left h]; exact Set.mem_singleton p
    · rw [dite_eq_right h]; exact (Configuration.HasLines.mkLine_ax (L := L) h).1
  line_comm p q := by
    by_cases h : p = q
    · subst h; rfl
    · have h' : q ≠ p := Ne.symm h
      have hpq := Configuration.HasLines.mkLine_ax (L := L) h
      have heq := mkLine_eq_of_mem_of_ne P L h h' hpq.2 hpq.1
      simp only [dite_eq_right h, dite_eq_right h', heq]
  line_diag p := by rw [dite_eq_left rfl]
  line_eq_of_mem {p q r} hpq hr hrp := by
    simp only [dite_eq_right hpq, Set.mem_ofPred_eq] at hr
    have hpr : p ≠ r := Ne.symm hrp
    have heq := mkLine_eq_of_mem_of_ne P L hpq hpr
      (Configuration.HasLines.mkLine_ax (L := L) hpq).1 hr
    simp only [dite_eq_right hpr, dite_eq_right hpq, heq]
  veblen_join {a b c x r} hx hr := by
    have hleft : ∀ u v : P, u ∈ @dite (Set P) (u = v) (Classical.propDecidable _) (fun _ ↦ {u})
        (fun h ↦ {s : P | s ∈ Configuration.HasLines.mkLine (L := L) h}) := fun u v ↦ by
      by_cases h : u = v
      · rw [dite_eq_left h]; exact Set.mem_singleton u
      · rw [dite_eq_right h]; exact (Configuration.HasLines.mkLine_ax (L := L) h).1
    have hright : ∀ u v : P, v ∈ @dite (Set P) (u = v) (Classical.propDecidable _) (fun _ ↦ {u})
        (fun h ↦ {s : P | s ∈ Configuration.HasLines.mkLine (L := L) h}) := fun u v ↦ by
      by_cases h : u = v
      · rw [dite_eq_left h, Set.mem_singleton_iff]; exact h.symm
      · rw [dite_eq_right h]; exact (Configuration.HasLines.mkLine_ax (L := L) h).2
    by_cases hrc : r = c
    · subst hrc; exact ⟨a, hleft a b, hright a r⟩
    by_cases hxb : x = b
    · subst hxb; exact ⟨r, hr, hleft r c⟩
    by_cases hra : r = a
    · subst hra; exact ⟨r, hleft r b, hleft r c⟩
    by_cases hbc : b = c
    · subst hbc; rw [dite_eq_left rfl, Set.mem_singleton_iff] at hx; exact (hxb hx).elim
    by_cases hab : a = b
    · subst hab
      have hax : a ≠ x := fun h ↦ hxb h.symm
      simp only [dite_eq_right hbc, dite_eq_right hax, Set.mem_ofPred_eq] at hx hr
      have heq := mkLine_eq_of_mem_of_ne P L hbc hax
        (Configuration.HasLines.mkLine_ax (L := L) hbc).1 hx
      exact ⟨a, hleft a a, by simp only [dite_eq_right hbc, Set.mem_ofPred_eq, ← heq, hr]⟩
    by_cases hac : a = c
    · subst hac
      refine ⟨x, ?_, ?_⟩
      · simp only [dite_eq_right hbc, Set.mem_ofPred_eq] at hx
        have hba := Configuration.HasLines.mkLine_ax (L := L) hab
        have heq := mkLine_eq_of_mem_of_ne P L hab hbc hba.2 hba.1
        simpa only [dite_eq_right hab, Set.mem_ofPred_eq, ← heq] using hx
      · have hax : a ≠ x := fun h ↦ hra (by
          subst h; rw [dite_eq_left rfl, Set.mem_singleton_iff] at hr; exact hr)
        simp only [dite_eq_right hax, Set.mem_ofPred_eq] at hr
        have hxa := Configuration.HasLines.mkLine_ax (L := L) (Ne.symm hax)
        have heq := mkLine_eq_of_mem_of_ne P L (Ne.symm hax) hax hxa.2 hxa.1
        simpa only [dite_eq_right (Ne.symm hax), Set.mem_ofPred_eq, heq] using hr
    let l_ab := Configuration.HasLines.mkLine (L := L) hab
    let l_rc := Configuration.HasLines.mkLine (L := L) hrc
    by_cases hl : l_ab = l_rc
    · refine ⟨r, ?_, hleft r c⟩
      simpa only [dite_eq_right hab, Set.mem_ofPred_eq, l_ab, hl] using
        (Configuration.HasLines.mkLine_ax (L := L) hrc).1
    · let y := Configuration.HasPoints.mkPoint (P := P) hl
      have hy : y ∈ l_ab ∧ y ∈ l_rc := Configuration.HasPoints.mkPoint_ax hl
      by_cases hyc : y = c
      · have hax : a ≠ x := fun h ↦ hra (by
          subst h; rw [dite_eq_left rfl, Set.mem_singleton_iff] at hr; exact hr)
        have hbc_ab := mkLine_eq_of_mem_of_ne P L hab hbc
          (Configuration.HasLines.mkLine_ax (L := L) hab).2 (hyc ▸ hy.1)
        simp only [dite_eq_right hbc, Set.mem_ofPred_eq] at hx
        have hax_ab := mkLine_eq_of_mem_of_ne P L hab hax
          (Configuration.HasLines.mkLine_ax (L := L) hab).1 (hbc_ab ▸ hx)
        simp only [dite_eq_right hax, Set.mem_ofPred_eq] at hr
        exact ⟨r, by simpa only [dite_eq_right hab, Set.mem_ofPred_eq] using hax_ab ▸ hr,
          hleft r c⟩
      · have hyc_eq := mkLine_eq_of_mem_of_ne P L hrc hyc hy.2
          (Configuration.HasLines.mkLine_ax (L := L) hrc).2
        refine ⟨y, by simpa only [dite_eq_right hab, Set.mem_ofPred_eq] using hy.1, ?_⟩
        simpa only [dite_eq_right hyc, Set.mem_ofPred_eq, hyc_eq] using
          (Configuration.HasLines.mkLine_ax (L := L) hrc).1

private lemma mem_projectiveGeometryOfPlane_line (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] {p q r : P} (hpq : p ≠ q) :
    r ∈ (projectiveGeometryOfPlane P L).line p q ↔
      r ∈ Configuration.HasLines.mkLine (L := L) hpq := by
  dsimp only [projectiveGeometryOfPlane]
  rw [dite_eq_right hpq]
  rfl

private def planeLineSubspace (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] (l : L) :
    Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L) where
  carrier := {p : P | p ∈ l}
  line_subset {p q} hp hq r hr := by
    by_cases hpq : p = q
    · subst hpq
      rw [(projectiveGeometryOfPlane P L).mem_line_self_iff] at hr
      exact hr ▸ hp
    · rw [mem_projectiveGeometryOfPlane_line P L hpq] at hr
      have hmk := Configuration.HasLines.mkLine_ax (L := L) hpq
      have heq := (Configuration.Nondegenerate.eq_or_eq hmk.1 hmk.2 hp hq).resolve_left hpq
      exact heq ▸ hr

private lemma mem_planeLineSubspace (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] (l : L) (p : P) :
    p ∈ planeLineSubspace P L l ↔ p ∈ l :=
  Iff.rfl

private lemma atom_sup_atom_eq_planeLineSubspace (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] {p q : P} {l : L}
    (hpq : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    Order.ProjectiveGeometry.Subspace.atomOfPoint (G := projectiveGeometryOfPlane P L) p ⊔
        Order.ProjectiveGeometry.Subspace.atomOfPoint (G := projectiveGeometryOfPlane P L) q =
      planeLineSubspace P L l := by
  ext r
  rw [Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint,
    mem_projectiveGeometryOfPlane_line P L hpq, mem_planeLineSubspace]
  have hmk := Configuration.HasLines.mkLine_ax (L := L) hpq
  have heq : Configuration.HasLines.mkLine (L := L) hpq = l :=
    (Configuration.Nondegenerate.eq_or_eq hmk.1 hmk.2 hp hq).resolve_left hpq
  rw [heq]

private lemma planeLineSubspace_inf_eq_atom (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    planeLineSubspace P L l₁ ⊓ planeLineSubspace P L l₂ =
      Order.ProjectiveGeometry.Subspace.atomOfPoint (G := projectiveGeometryOfPlane P L)
        (Configuration.HasPoints.mkPoint (P := P) hne) := by
  ext r
  simp only [Order.ProjectiveGeometry.Subspace.mem_inf, mem_planeLineSubspace,
    Order.ProjectiveGeometry.Subspace.mem_atomOfPoint]
  have hax := Configuration.HasPoints.mkPoint_ax (P := P) hne
  exact ⟨fun ⟨h₁, h₂⟩ ↦ (Configuration.Nondegenerate.eq_or_eq h₁ hax.1 h₂ hax.2).resolve_right hne,
    fun h ↦ h ▸ hax⟩

private lemma plane_subspace_eq_top_of_noncollinear (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] {U : Order.ProjectiveGeometry.Subspace
      (projectiveGeometryOfPlane P L)}
    {p q r : P} (hpq : p ≠ q) (hpU : p ∈ U) (hqU : q ∈ U) (hrU : r ∈ U)
    (hr_not : r ∉ Configuration.HasLines.mkLine (L := L) hpq) :
    U = ⊤ := by
  ext z
  simp only [Order.ProjectiveGeometry.Subspace.mem_top, iff_true]
  by_cases hzr : z = r
  · exact hzr ▸ hrU
  by_cases hz_line : z ∈ Configuration.HasLines.mkLine (L := L) hpq
  · exact U.line_mem hpU hqU ((mem_projectiveGeometryOfPlane_line P L hpq).mpr hz_line)
  have hne_lines : Configuration.HasLines.mkLine (L := L) hzr ≠
      Configuration.HasLines.mkLine (L := L) hpq := by
    intro heq
    apply hr_not
    rw [← heq]
    exact (Configuration.HasLines.mkLine_ax (L := L) hzr).2
  let w := Configuration.HasPoints.mkPoint (P := P) hne_lines
  have hw := Configuration.HasPoints.mkPoint_ax (P := P) hne_lines
  have hwU : w ∈ U := U.line_mem hpU hqU ((mem_projectiveGeometryOfPlane_line P L hpq).mpr hw.2)
  have hwr : w ≠ r := fun h ↦ hr_not (h ▸ hw.2)
  have heq_zr := mkLine_eq_of_mem_of_ne P L hzr hwr hw.1
    (Configuration.HasLines.mkLine_ax (L := L) hzr).2
  exact U.line_mem hwU hrU (by
    rw [mem_projectiveGeometryOfPlane_line P L hwr, heq_zr]
    exact (Configuration.HasLines.mkLine_ax (L := L) hzr).1)

private lemma plane_subspace_properties (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] :
    (projectiveGeometryOfPlane P L).IsIrreducible ∧
    FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L)) ∧
    Order.krullDim (Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L)) = 3 ∧
    PaperLib.Order.rank
      (⊤ : Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L)) = 3 ∧
    _root_.IsSimpleLattice (Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L)) ∧
    ComplementedLattice (Order.ProjectiveGeometry.Subspace (projectiveGeometryOfPlane P L)) := by
  let G := projectiveGeometryOfPlane P L
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, -, -, hp₂₂, hp₂₃, -, hp₃₂, hp₃₃⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have hp₂₃_ne : p₂ ≠ p₃ := fun h ↦ hp₃₃ (h ▸ hp₂₃)
  have hirr : G.IsIrreducible := by
    rw [Order.ProjectiveGeometry.isIrreducible_iff]
    refine ⟨⟨p₁⟩, fun p q hpq ↦ ?_⟩
    obtain ⟨x₁, x₂, x₃, h₁₂, h₁₃, h₂₃, hx₁, hx₂, hx₃⟩ :=
      Configuration.ProjectivePlane.exists_three_points_mem
        (Configuration.HasLines.mkLine (L := L) hpq)
    by_cases h1 : x₁ ≠ p ∧ x₁ ≠ q
    · exact ⟨x₁, (mem_projectiveGeometryOfPlane_line P L hpq).mpr hx₁, h1.1, h1.2⟩
    by_cases h2 : x₂ ≠ p ∧ x₂ ≠ q
    · exact ⟨x₂, (mem_projectiveGeometryOfPlane_line P L hpq).mpr hx₂, h2.1, h2.2⟩
    refine ⟨x₃, (mem_projectiveGeometryOfPlane_line P L hpq).mpr hx₃, ?_, ?_⟩
    · intro h3p; subst h3p
      exact h₁₂ ((not_not.mp fun h ↦ h1 ⟨h₁₃, h⟩).trans (not_not.mp fun h ↦ h2 ⟨h₂₃, h⟩).symm)
    · intro h3q; subst h3q
      exact h₁₂ ((not_not.mp fun h ↦ h1 ⟨h, h₁₃⟩).trans (not_not.mp fun h ↦ h2 ⟨h, h₂₃⟩).symm)
  have hkrull_ge : (3 : WithBot ℕ∞) ≤ Order.krullDim (Order.ProjectiveGeometry.Subspace G) := by
    let a := Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p₂
    let b := planeLineSubspace P L l₂
    have h0a : (⊥ : Order.ProjectiveGeometry.Subspace G) < a :=
      (Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint p₂).bot_lt
    have hab : a < b := lt_of_le_of_ne
      ((Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff _ _).mpr hp₂₂) fun h ↦
      have hp3b : p₃ ∈ b := (mem_planeLineSubspace P L l₂ p₃).mpr hp₃₂
      hp₂₃_ne.symm ((Order.ProjectiveGeometry.Subspace.mem_atomOfPoint p₂ p₃).mp (h ▸ hp3b))
    have hb1 : b < ⊤ := lt_top_iff_ne_top.mpr fun h ↦
      have hp1b : p₁ ∈ b := h ▸ Order.ProjectiveGeometry.Subspace.mem_top p₁
      hp₁₂ hp1b
    let s : LTSeries (Order.ProjectiveGeometry.Subspace G) :=
      { length := 3, toFun := ![⊥, a, b, ⊤],
        step := fun i ↦ by fin_cases i <;> simp [h0a, hab, hb1] }
    simpa [s] using Order.LTSeries.length_le_krullDim s
  have hkrull_le : Order.krullDim (Order.ProjectiveGeometry.Subspace G) ≤ 3 := by
    refine iSup_le fun s ↦ ?_
    suffices hs : s.length ≤ 3 by exact_mod_cast hs
    by_contra hlen
    have hs_lt : ∀ k (hk : k + 1 < s.length + 1), s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ :=
      fun k hk ↦ s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨p, hp1⟩ : ∃ p : P, p ∈ s ⟨1, by omega⟩ := by
      by_contra hno; push Not at hno
      exact (bot_le.trans_lt (hs_lt 0 (by omega))).ne'
        (Order.ProjectiveGeometry.Subspace.ext fun z ↦ ⟨fun h ↦ (hno z h).elim, False.elim⟩)
    obtain ⟨q, hq2, hq1⟩ : ∃ q : P, q ∈ s ⟨2, by omega⟩ ∧ q ∉ s ⟨1, by omega⟩ := by
      by_contra hno; push Not at hno; exact (hs_lt 1 (by omega)).not_ge fun z hz ↦ hno z hz
    obtain ⟨r, hr3, hr2⟩ : ∃ r : P, r ∈ s ⟨3, by omega⟩ ∧ r ∉ s ⟨2, by omega⟩ := by
      by_contra hno; push Not at hno; exact (hs_lt 2 (by omega)).not_ge fun z hz ↦ hno z hz
    have hpq : p ≠ q := fun h ↦ hq1 (h ▸ hp1)
    have h12 := (hs_lt 1 (by omega)).le
    have h23 := (hs_lt 2 (by omega)).le
    have htop3 : s ⟨3, by omega⟩ = ⊤ :=
      plane_subspace_eq_top_of_noncollinear P L hpq (h23 (h12 hp1)) (h23 hq2) hr3
        fun hr_line ↦ hr2 ((s ⟨2, by omega⟩).line_mem (h12 hp1) hq2
          ((mem_projectiveGeometryOfPlane_line P L hpq).mpr hr_line))
    exact (hs_lt 3 (by omega)).not_ge (htop3 ▸ le_top)
  have hkrull : Order.krullDim (Order.ProjectiveGeometry.Subspace G) = 3 :=
    le_antisymm hkrull_le hkrull_ge
  have hfin : FiniteDimensionalOrder (Order.ProjectiveGeometry.Subspace G) :=
    Order.ProjectiveGeometry.Subspace.finiteDimensionalOrder_of_krullDim_ne_top
      (by rw [hkrull]; decide)
  have hrank : PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) = 3 := by
    have hcoe : (PaperLib.Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) : WithBot ℕ∞) =
        ((3 : ℕ) : WithBot ℕ∞) := by
      rw [Order.ProjectiveGeometry.Subspace.coe_rank_top G, hkrull]; rfl
    exact_mod_cast hcoe
  let _ : Nontrivial (Order.ProjectiveGeometry.Subspace G) :=
    Order.ProjectiveGeometry.Subspace.nontrivial_iff_nonempty.mpr ⟨p₁⟩
  have hsimp : _root_.IsSimpleLattice (Order.ProjectiveGeometry.Subspace G) :=
    (Order.ProjectiveGeometry.isSimpleLattice_subspace_iff G).mp hirr
  have hcompl : ComplementedLattice (Order.ProjectiveGeometry.Subspace G) :=
    Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mp inferInstance
  exact ⟨hirr, hfin, hkrull, hrank, hsimp, hcompl⟩

private lemma completion_parallel_inf_le_none {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hpar : Configuration.Parallel P l₁ l₂) :
    planeLineSubspace (Configuration.CompletionPoint P L) (Configuration.CompletionLine L)
        (some l₁) ⊓
      planeLineSubspace (Configuration.CompletionPoint P L) (Configuration.CompletionLine L)
        (some l₂) ≤
      planeLineSubspace (Configuration.CompletionPoint P L) (Configuration.CompletionLine L)
        none := by
  have hsome : (some l₁ : Configuration.CompletionLine L) ≠ some l₂ :=
    fun h ↦ hne (Option.some.inj h)
  rw [planeLineSubspace_inf_eq_atom _ _ hsome,
    Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff, mem_planeLineSubspace]
  have hmk := Configuration.HasPoints.mkPoint_ax
    (P := Configuration.CompletionPoint P L) hsome
  have hm1 : (Sum.inr (Configuration.directionOf P l₁) : Configuration.CompletionPoint P L) ∈
      (some l₁ : Configuration.CompletionLine L) := rfl
  have hm2 : (Sum.inr (Configuration.directionOf P l₁) : Configuration.CompletionPoint P L) ∈
      (some l₂ : Configuration.CompletionLine L) :=
    (Configuration.directionOf_eq_iff.mpr hpar).symm
  rw [(Configuration.Nondegenerate.eq_or_eq hmk.1 hm1 hmk.2 hm2).resolve_right hsome]
  exact trivial

private lemma completion_endpoint_ne {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {B C A' : P}
    {p_comp : Configuration.CompletionPoint P L} {lAA' lBB' lCC' lAC : L}
    (hpA : p_comp ∈ (some lAA' : Configuration.CompletionLine L))
    (hpB : p_comp ∈ (some lBB' : Configuration.CompletionLine L))
    (hpC : p_comp ∈ (some lCC' : Configuration.CompletionLine L))
    (hA_AA' : A' ∈ lAA') (hB_BB' : B ∈ lBB') (hC_CC' : C ∈ lCC')
    (hA_AC : A' ∈ lAC) (hC_AC : C ∈ lAC) (hAC_ne : A' ≠ C)
    (hl_AA'_AC : lAA' ≠ lAC) (hl_BB'_CC' : lBB' ≠ lCC') : B ≠ C := by
  intro h
  by_cases hpc : p_comp = Sum.inl C
  · have hCA : (Sum.inl C : Configuration.CompletionPoint P L) ∈
        (some lAA' : Configuration.CompletionLine L) := hpc ▸ hpA
    exact hl_AA'_AC (Option.some.inj (Configuration.Nondegenerate.eq_or_eq
      (P := Configuration.CompletionPoint P L) (L := Configuration.CompletionLine L)
      (Configuration.inl_mem_some_iff.mpr hA_AA') hCA
      (Configuration.inl_mem_some_iff.mpr hA_AC) (Configuration.inl_mem_some_iff.mpr hC_AC)
      |>.resolve_left fun e ↦ hAC_ne (Sum.inl.inj e)))
  · exact hl_BB'_CC' (Option.some.inj (Configuration.Nondegenerate.eq_or_eq
      (P := Configuration.CompletionPoint P L) (L := Configuration.CompletionLine L)
      hpB (Configuration.inl_mem_some_iff.mpr (h ▸ hB_BB')) hpC
      (Configuration.inl_mem_some_iff.mpr hC_CC') |>.resolve_left hpc))

private lemma affine_desargues_of_isArguesianLattice_completion {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L]
    (harg : IsArguesianLattice (Order.ProjectiveGeometry.Subspace
      (projectiveGeometryOfPlane (Configuration.CompletionPoint P L)
        (Configuration.CompletionLine L)))) :
    Configuration.IsDesarguesian P L := by
  rw [Configuration.isDesarguesian_iff]
  intro A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' hcfg
  rw [Configuration.isDesarguesConfig_def] at hcfg
  rcases hcfg with ⟨⟨hA_AA', hA'_AA'⟩, ⟨hB_BB', hB'_BB'⟩, ⟨hC_CC', hC'_CC'⟩,
    ⟨hA_AB, hB_AB⟩, ⟨hA'_A'B', hB'_A'B'⟩, ⟨hB_BC, hC_BC⟩, ⟨hB'_B'C', hC'_B'C'⟩,
    ⟨hA_AC, hC_AC⟩, ⟨hA'_A'C', hC'_A'C'⟩, hAC_ne, hA'C'_ne, hlAB_ne, hlBC_ne, hpair,
    hpar_AB, hpar_BC, hpersp⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
  rcases hpair with ⟨⟨hl_AA'_BB', _, hl_AA'_AC, hl_AA'_A'C'⟩,
    ⟨hl_BB'_CC', _, _⟩, ⟨hl_CC'_AC, hl_CC'_A'C'⟩, hl_AC_A'C', _⟩
  obtain ⟨p_comp, hp_AA', hp_BB', hp_CC', hp_ne_A, hp_ne_A'⟩ :
      ∃ p_comp : Configuration.CompletionPoint P L,
        p_comp ∈ (some lAA' : Configuration.CompletionLine L) ∧
        p_comp ∈ (some lBB' : Configuration.CompletionLine L) ∧
        p_comp ∈ (some lCC' : Configuration.CompletionLine L) ∧
        p_comp ≠ Sum.inl A ∧ p_comp ≠ Sum.inl A' := by
    rcases hpersp with ⟨hpar1, hpar2⟩ | ⟨p₀, hp₀A, hp₀B, hp₀C⟩
    · refine ⟨Sum.inr (Configuration.directionOf P lAA'), rfl,
        (Configuration.directionOf_eq_iff.mpr hpar1).symm,
        (Configuration.directionOf_eq_iff.mpr (hpar1.trans hpar2)).symm, by simp, by simp⟩
    · refine ⟨Sum.inl p₀, hp₀A, hp₀B, hp₀C, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sum.inl.inj h with rfl
        exact hl_CC'_AC ((Configuration.Nondegenerate.eq_or_eq (P := P) (L := L)
          hp₀C hC_CC' hA_AC hC_AC).resolve_left hAC_ne)
      · rcases Sum.inl.inj h with rfl
        exact hl_CC'_A'C' ((Configuration.Nondegenerate.eq_or_eq (P := P) (L := L)
          hp₀C hC'_CC' hA'_A'C' hC'_A'C').resolve_left hA'C'_ne)
  have hAA'_ne : A ≠ A' := fun h ↦ hlAB_ne (hpar_AB.eq_of_mem hA_AB (h ▸ hA'_A'B'))
  have hBB'_ne : B ≠ B' := fun h ↦ hlAB_ne (hpar_AB.eq_of_mem hB_AB (h ▸ hB'_A'B'))
  have hCC'_ne : C ≠ C' := fun h ↦ hlBC_ne (hpar_BC.eq_of_mem hC_BC (h ▸ hC'_B'C'))
  have hAB_ne : A ≠ B := fun h ↦ hl_AA'_BB' <| Option.some.inj
    (Configuration.Nondegenerate.eq_or_eq (P := Configuration.CompletionPoint P L)
      (L := Configuration.CompletionLine L) hp_AA' hA_AA' hp_BB' (h ▸ hB_BB')
      |>.resolve_left hp_ne_A)
  have hA'B'_ne : A' ≠ B' := fun h ↦ hl_AA'_BB' <| Option.some.inj
    (Configuration.Nondegenerate.eq_or_eq (P := Configuration.CompletionPoint P L)
      (L := Configuration.CompletionLine L) hp_AA' hA'_AA' hp_BB' (h ▸ hB'_BB')
      |>.resolve_left hp_ne_A')
  have hBC_ne : B ≠ C := completion_endpoint_ne hp_AA' hp_BB' hp_CC' hA_AA' hB_BB' hC_CC'
    hA_AC hC_AC hAC_ne hl_AA'_AC hl_BB'_CC'
  have hB'C'_ne : B' ≠ C' := completion_endpoint_ne hp_AA' hp_BB' hp_CC' hA'_AA' hB'_BB' hC'_CC'
    hA'_A'C' hC'_A'C' hA'C'_ne hl_AA'_A'C' hl_BB'_CC'
  let G := projectiveGeometryOfPlane (Configuration.CompletionPoint P L)
    (Configuration.CompletionLine L)
  let pt : Configuration.CompletionPoint P L → Order.ProjectiveGeometry.Subspace G :=
    Order.ProjectiveGeometry.Subspace.atomOfPoint
  let p := pt p_comp
  let a₀ := pt (Sum.inl A); let a₁ := pt (Sum.inl C); let a₂ := pt (Sum.inl B)
  let b₀ := pt (Sum.inl A'); let b₁ := pt (Sum.inl C'); let b₂ := pt (Sum.inl B')
  have hpb : p ≠ b₀ := fun h ↦ hp_ne_A' (Order.ProjectiveGeometry.Subspace.atomOfPoint_injective h)
  have ha₀₁ : ¬ a₀ ≤ a₁ := fun h ↦ hAC_ne <| Sum.inl.inj
    ((Order.ProjectiveGeometry.Subspace.mem_atomOfPoint _ _).mp
      ((Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff _ _).mp h))
  have ha₀b₀ : a₀ ⊔ b₀ = planeLineSubspace _ _ (some lAA') :=
    atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hAA'_ne (Sum.inl.inj h)) hA_AA' hA'_AA'
  have ha₁b₁ : a₁ ⊔ b₁ = planeLineSubspace _ _ (some lCC') :=
    atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hCC'_ne (Sum.inl.inj h)) hC_CC' hC'_CC'
  have ha₂b₂ : a₂ ⊔ b₂ = planeLineSubspace _ _ (some lBB') :=
    atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hBB'_ne (Sum.inl.inj h)) hB_BB' hB'_BB'
  have hpersp_lat : p ≤ (a₀ ⊔ b₀) ⊓ (a₁ ⊔ b₁) ⊓ (a₂ ⊔ b₂) := by
    rw [ha₀b₀, ha₁b₁, ha₂b₂]
    refine le_inf (le_inf ?_ ?_) ?_ <;>
      exact (Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff _ _).mpr (by assumption)
  have ha₀a₁ : a₀ ⊔ a₁ = planeLineSubspace _ _ (some lAC) :=
    atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hAC_ne (Sum.inl.inj h)) hA_AC hC_AC
  have hb₀b₁ : b₀ ⊔ b₁ = planeLineSubspace _ _ (some lA'C') :=
    atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hA'C'_ne (Sum.inl.inj h)) hA'_A'C' hC'_A'C'
  have hsome_AC : (some lAC : Configuration.CompletionLine L) ≠ some lA'C' :=
    fun h ↦ hl_AC_A'C' (Option.some.inj h)
  have hc₂_eq : (a₀ ⊔ a₁) ⊓ (b₀ ⊔ b₁) =
      pt (Configuration.HasPoints.mkPoint (P := Configuration.CompletionPoint P L) hsome_AC) := by
    rw [ha₀a₁, hb₀b₁, planeLineSubspace_inf_eq_atom _ _ hsome_AC]
  have hcoll := desargues_collinear_of_isArguesianLattice harg
    (Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint p_comp)
    (Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint (Sum.inl A))
    (Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint (Sum.inl A')) hpb ha₀₁ hpersp_lat
    (by rw [hc₂_eq]; exact Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint _)
  have hc₀_le : (a₁ ⊔ a₂) ⊓ (b₁ ⊔ b₂) ≤
      planeLineSubspace _ _ (none : Configuration.CompletionLine L) := by
    rw [atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hBC_ne.symm (Sum.inl.inj h))
        (Configuration.inl_mem_some_iff.mpr hC_BC) (Configuration.inl_mem_some_iff.mpr hB_BC),
      atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hB'C'_ne.symm (Sum.inl.inj h))
        (Configuration.inl_mem_some_iff.mpr hC'_B'C') (Configuration.inl_mem_some_iff.mpr hB'_B'C')]
    exact completion_parallel_inf_le_none hlBC_ne hpar_BC
  have hc₁_le : (a₀ ⊔ a₂) ⊓ (b₀ ⊔ b₂) ≤
      planeLineSubspace _ _ (none : Configuration.CompletionLine L) := by
    rw [atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hAB_ne (Sum.inl.inj h))
        (Configuration.inl_mem_some_iff.mpr hA_AB) (Configuration.inl_mem_some_iff.mpr hB_AB),
      atom_sup_atom_eq_planeLineSubspace _ _ (fun h ↦ hA'B'_ne (Sum.inl.inj h))
        (Configuration.inl_mem_some_iff.mpr hA'_A'B') (Configuration.inl_mem_some_iff.mpr hB'_A'B')]
    exact completion_parallel_inf_le_none hlAB_ne hpar_AB
  have hmem_none : Configuration.HasPoints.mkPoint (P := Configuration.CompletionPoint P L)
      hsome_AC ∈ (none : Configuration.CompletionLine L) :=
    (Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff _ _).mp
      (hc₂_eq ▸ hcoll.trans (sup_le hc₀_le hc₁_le))
  have hmk_AC := Configuration.HasPoints.mkPoint_ax
    (P := Configuration.CompletionPoint P L) hsome_AC
  cases hpt : Configuration.HasPoints.mkPoint
      (P := Configuration.CompletionPoint P L) hsome_AC with
  | inl q => rw [hpt] at hmem_none; exact False.elim hmem_none
  | inr d =>
    rw [hpt] at hmk_AC
    exact Configuration.directionOf_eq_iff.mp (hmk_AC.1.trans hmk_AC.2.symm)

/-- Point carrier of the projective completion of the non-Desarguesian Moulton plane. -/
def MoultonProjPoint : Type :=
  Configuration.CompletionPoint (ℝ × ℝ) Configuration.MoultonLine

/-- Synthetic projective geometry associated to the projective completion of the Moulton plane. -/
noncomputable def moultonProjectiveGeometry : Order.ProjectiveGeometry MoultonProjPoint :=
  projectiveGeometryOfPlane (Configuration.CompletionPoint (ℝ × ℝ) Configuration.MoultonLine)
    (Configuration.CompletionLine Configuration.MoultonLine)

/-- Subspace lattice of the Moulton projective plane. -/
abbrev MoultonProjSubspace : Type :=
  Order.ProjectiveGeometry.Subspace moultonProjectiveGeometry

/-- **Moulton Rank-3 Non-Arguesian Modular Lattice Witness**: `MoultonProjSubspace` is a
nontrivial, finite-dimensional, simple, complemented, atomistic modular lattice of Krull dimension
and rank `3`, yet is NOT Arguesian (`¬ IsArguesianLattice MoultonProjSubspace`). -/
theorem moultonProjSubspace_nonArguesian_rank_three_witness :
    Nontrivial MoultonProjSubspace ∧ IsModularLattice MoultonProjSubspace ∧
      ComplementedLattice MoultonProjSubspace ∧ IsAtomistic MoultonProjSubspace ∧
      IsCoatomistic MoultonProjSubspace ∧ FiniteDimensionalOrder MoultonProjSubspace ∧
      Order.krullDim MoultonProjSubspace = 3 ∧
      PaperLib.Order.rank (⊤ : MoultonProjSubspace) = 3 ∧
      _root_.IsSimpleLattice MoultonProjSubspace ∧ ¬ IsArguesianLattice MoultonProjSubspace := by
  obtain ⟨hirr, hfin, hkrull, hrank, hsimp, hcompl⟩ := plane_subspace_properties
    (Configuration.CompletionPoint (ℝ × ℝ) Configuration.MoultonLine)
    (Configuration.CompletionLine Configuration.MoultonLine)
  have hnt : Nontrivial MoultonProjSubspace :=
    Order.ProjectiveGeometry.Subspace.nontrivial_iff_nonempty.mpr
      ((Order.ProjectiveGeometry.isIrreducible_iff (G := moultonProjectiveGeometry)).mp hirr).1
  let _ : FiniteDimensionalOrder MoultonProjSubspace := hfin
  let _ : WellFoundedLT MoultonProjSubspace := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT MoultonProjSubspace := Order.wellFoundedGT_of_finiteDimensionalOrder
  have hcoat : IsCoatomistic MoultonProjSubspace :=
    Order.IsAtomistic.isCoatomistic_of_isModularLattice
  have hnot_arg : ¬ IsArguesianLattice MoultonProjSubspace := fun harg ↦
    Configuration.MoultonLine.not_isDesarguesian
      (affine_desargues_of_isArguesianLattice_completion harg)
  exact ⟨hnt, inferInstance, hcompl, inferInstance, hcoat, hfin, hkrull, hrank, hsimp, hnot_arg⟩

private lemma span_singleton_isAtom {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : V} (hv : v ≠ 0) : IsAtom (Submodule.span K {v}) := by
  refine ⟨Submodule.span_singleton_eq_bot.not.mpr hv, fun U hU ↦ ?_⟩
  by_contra hbot
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hU.le huU)
  have hc0 : c ≠ 0 := fun h ↦ hu0 (by rw [h, zero_smul] at hc; exact hc.symm)
  have hvU : v ∈ U := by
    have heq : c⁻¹ • u = v := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact heq ▸ U.smul_mem c⁻¹ huU
  exact hU.ne (le_antisymm hU.le ((Submodule.span_singleton_le_iff_mem v U).mpr hvU))

private lemma span_singleton_eq_of_atom {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {A : Submodule K V} (hA : IsAtom A) {v : V} (hv : v ∈ A) (hv0 : v ≠ 0) :
    A = Submodule.span K {v} :=
  ((hA.le_iff_eq (Submodule.span_singleton_eq_bot.not.mpr hv0)).mp
    ((Submodule.span_singleton_le_iff_mem v A).mpr hv)).symm

private lemma span_inf_eq_bot_of_coord {K : Type*} {n : ℕ} [DivisionRing K]
    {u v : Fin n → K} (i : Fin n) (hu : u i ≠ 0) (hv : v i = 0) :
    Submodule.span K {u} ⊓ Submodule.span K {v} = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx.1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx.2
  have hi := congrFun (ha.trans hb.symm) i
  simp only [Pi.smul_apply, smul_eq_mul, hv, mul_zero] at hi
  have ha0 : a = 0 := (mul_eq_zero.mp hi).resolve_right hu
  rw [← ha, ha0, zero_smul]
  exact Submodule.zero_mem _

/-- Positive witness: `Submodule ℚ (Fin 3 → ℚ)` is a simple, complemented, atomistic,
finite-dimensional Arguesian (hence modular) non-distributive lattice of rank `3`. -/
theorem submodule_rat_fin_three_witness :
    IsArguesianLattice (Submodule ℚ (Fin 3 → ℚ)) ∧
      IsModularLattice (Submodule ℚ (Fin 3 → ℚ)) ∧
      ComplementedLattice (Submodule ℚ (Fin 3 → ℚ)) ∧
      IsAtomistic (Submodule ℚ (Fin 3 → ℚ)) ∧
      IsCoatomistic (Submodule ℚ (Fin 3 → ℚ)) ∧
      FiniteDimensionalOrder (Submodule ℚ (Fin 3 → ℚ)) ∧
      Order.krullDim (Submodule ℚ (Fin 3 → ℚ)) = 3 ∧
      PaperLib.Order.rank (⊤ : Submodule ℚ (Fin 3 → ℚ)) = 3 ∧
      _root_.IsSimpleLattice (Submodule ℚ (Fin 3 → ℚ)) ∧
      ¬ ∀ x y z : Submodule ℚ (Fin 3 → ℚ), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  have harg := (submoduleLattice_isArguesian_desargues ℚ (Fin 3 → ℚ)).1
  have hlen : Module.length ℚ (Fin 3 → ℚ) = 3 := by
    rw [Module.length_pi, Module.length_eq_one_iff.mpr inferInstance]
    simp
  have hkrull : Order.krullDim (Submodule ℚ (Fin 3 → ℚ)) = 3 := by
    rw [← Module.coe_length, hlen]; rfl
  have hfin : FiniteDimensionalOrder (Submodule ℚ (Fin 3 → ℚ)) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, by rw [hkrull]; decide⟩
  have hrank : PaperLib.Order.rank (⊤ : Submodule ℚ (Fin 3 → ℚ)) = 3 := by
    have hcoe : ((PaperLib.Order.rank (⊤ : Submodule ℚ (Fin 3 → ℚ)) : ℕ∞) : WithBot ℕ∞) =
        ((3 : ℕ∞) : WithBot ℕ∞) := by
      rw [PaperLib.Order.coe_rank, Order.height_top_eq_krullDim, hkrull]; rfl
    exact_mod_cast hcoe
  have hcompl : ComplementedLattice (Submodule ℚ (Fin 3 → ℚ)) := ⟨Submodule.exists_isCompl⟩
  have hatom : IsAtomistic (Submodule ℚ (Fin 3 → ℚ)) :=
    Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr hcompl
  let _ : WellFoundedLT (Submodule ℚ (Fin 3 → ℚ)) := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT (Submodule ℚ (Fin 3 → ℚ)) := Order.wellFoundedGT_of_finiteDimensionalOrder
  have hcoat : IsCoatomistic (Submodule ℚ (Fin 3 → ℚ)) :=
    Order.IsAtomistic.isCoatomistic_of_isModularLattice
  let _ : Nontrivial (Submodule ℚ (Fin 3 → ℚ)) :=
    ⟨⟨⊥, ⊤, fun h ↦ absurd (h ▸ (trivial : (1 : Fin 3 → ℚ) ∈ ⊤)) (by simp)⟩⟩
  let e0 : Fin 3 → ℚ := Pi.single 0 1
  let e1 : Fin 3 → ℚ := Pi.single 1 1
  have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h 0
  have hirr : (Order.ProjectiveGeometry.ofLattice (Submodule ℚ (Fin 3 → ℚ))).IsIrreducible := by
    rw [Order.ProjectiveGeometry.isIrreducible_iff]
    refine ⟨⟨⟨Submodule.span ℚ {e0}, span_singleton_isAtom he0⟩⟩, fun p q hpq ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.2.1
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot q.2.1
    have hp_eq := span_singleton_eq_of_atom p.2 hv hv0
    have hq_eq := span_singleton_eq_of_atom q.2 hw hw0
    have hvw0 : v + w ≠ 0 := fun hsum ↦ hpq (Subtype.ext <| by
      have hw_p : w ∈ p.1 := (eq_neg_of_add_eq_zero_right hsum) ▸ p.1.neg_mem hv
      exact (span_singleton_eq_of_atom p.2 hw_p hw0).trans hq_eq.symm)
    refine ⟨⟨Submodule.span ℚ {v + w}, span_singleton_isAtom hvw0⟩,
      (Order.ProjectiveGeometry.mem_ofLattice_line p q _).mpr
        ((Submodule.span_singleton_le_iff_mem (v + w) (p.1 ⊔ q.1)).mpr
          (Submodule.mem_sup.mpr ⟨v, hv, w, hw, rfl⟩)), fun hrp ↦ ?_, fun hrq ↦ ?_⟩
    · have hm : v + w ∈ p.1 := congrArg Subtype.val hrp ▸ Submodule.mem_span_singleton_self _
      exact hpq (Subtype.ext
        ((span_singleton_eq_of_atom p.2 (by simpa using p.1.sub_mem hm hv) hw0).trans hq_eq.symm))
    · have hm : v + w ∈ q.1 := congrArg Subtype.val hrq ▸ Submodule.mem_span_singleton_self _
      exact hpq (Subtype.ext
        (hp_eq.trans (span_singleton_eq_of_atom q.2 (by simpa using q.1.sub_mem hm hw) hv0).symm))
  have hsimp : _root_.IsSimpleLattice (Submodule ℚ (Fin 3 → ℚ)) :=
    Order.IsSimpleLattice.isIrreducible_ofLattice.mpr hirr
  have hnot_dist :
      ¬ ∀ x y z : Submodule ℚ (Fin 3 → ℚ), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := fun hD ↦ by
    let p0 := Submodule.span ℚ {e0}; let p1 := Submodule.span ℚ {e1}
    let p2 := Submodule.span ℚ {e0 + e1}
    have hinf01 : p0 ⊓ p1 = ⊥ :=
      span_inf_eq_bot_of_coord 0 (by simp [e0]) (by simp [e1])
    have he0_21 : e0 ∈ p2 ⊔ p1 := Submodule.mem_sup.mpr
      ⟨e0 + e1, Submodule.mem_span_singleton_self _, -e1,
        p1.neg_mem (Submodule.mem_span_singleton_self _), by abel⟩
    have he0_p2 : e0 ∈ p2 := by
      have hm := hD p2 p0 p1 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), he0_21⟩
      simpa only [hinf01, sup_bot_eq] using hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he0_p2
    have h1 := congrFun ha 1; have h0 := congrFun ha 0
    dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0, e1] at h1 h0
    rw [Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), Pi.single_eq_same,
      zero_add, mul_one] at h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      add_zero, mul_one] at h0
    exact zero_ne_one (h1.symm.trans h0)
  exact ⟨harg, inferInstance, hcompl, hatom, hcoat, hfin, hkrull, hrank, hsimp, hnot_dist⟩

/-- Positive witness: `Bool × Bool` is a finite-dimensional complemented distributive (hence
Arguesian and modular) lattice of rank `2` that is NOT simple (`¬ _root_.IsSimpleLattice`),
decomposing into two rank-1 Boolean factors. -/
theorem bool_prod_bool_witness :
    IsArguesianLattice (Bool × Bool) ∧ IsModularLattice (Bool × Bool) ∧
      ComplementedLattice (Bool × Bool) ∧ IsAtomistic (Bool × Bool) ∧
      IsCoatomistic (Bool × Bool) ∧ FiniteDimensionalOrder (Bool × Bool) ∧
      Order.krullDim (Bool × Bool) = 2 ∧ PaperLib.Order.rank (⊤ : Bool × Bool) = 2 ∧
      ¬ _root_.IsSimpleLattice (Bool × Bool) := by
  let e : (Fin 2 → Bool) ≃o Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := fun {f g} ↦ by
        simp only [Prod.le_def, Pi.le_def]
        exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩ }
  have harg := isArguesianLattice_of_distribLattice (Bool × Bool)
  let _ : FiniteDimensionalOrder Bool :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
        ne_top_of_lt (Order.krullDim_lt_coe_iff.mpr fun s ↦ s.length_lt_card)⟩
  let _ : ∀ _ : Fin 2, FiniteDimensionalOrder Bool := fun _ ↦ ‹_›
  have hpi := rank_pi_eq_sum (fun _ : Fin 2 ↦ Bool)
  let _ : FiniteDimensionalOrder (Fin 2 → Bool) := hpi.1
  have hrank_fin2 : PaperLib.Order.rank (⊤ : Fin 2 → Bool) = 2 := by
    rw [hpi.2.2.2]
    have hb : PaperLib.Order.rank (⊤ : Bool) = 1 := by
      have h :=
        (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp (by decide : (⊥ : Bool) ⋖ ⊤)).2
      change PaperLib.Order.rank (⊤ : Bool) = PaperLib.Order.rank (⊥ : Bool) + 1 at h
      rw [PaperLib.Order.rank_bot, zero_add] at h
      exact h
    rw [Finset.sum_congr rfl fun _ _ ↦ hb]; simp
  have hkrull : Order.krullDim (Bool × Bool) = 2 := by
    rw [← Order.krullDim_eq_of_orderIso e, ← Order.height_top_eq_krullDim,
      ← PaperLib.Order.coe_rank (⊤ : Fin 2 → Bool), hrank_fin2]; rfl
  have hfin : FiniteDimensionalOrder (Bool × Bool) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, by rw [hkrull]; decide⟩
  have hrank : PaperLib.Order.rank (⊤ : Bool × Bool) = 2 := by
    have hcoe : ((PaperLib.Order.rank (⊤ : Bool × Bool) : ℕ∞) : WithBot ℕ∞) =
        ((2 : ℕ∞) : WithBot ℕ∞) := by
      rw [PaperLib.Order.coe_rank, Order.height_top_eq_krullDim, hkrull]; rfl
    exact_mod_cast hcoe
  have hcompl : ComplementedLattice (Bool × Bool) :=
    (Prod.complementedLattice_iff Bool Bool).mpr ⟨inferInstance, inferInstance⟩
  have hatom : IsAtomistic (Bool × Bool) :=
    Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr hcompl
  let _ : WellFoundedLT (Bool × Bool) := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT (Bool × Bool) := Order.wellFoundedGT_of_finiteDimensionalOrder
  have hcoat : IsCoatomistic (Bool × Bool) := Order.IsAtomistic.isCoatomistic_of_isModularLattice
  have hnot_simp : ¬ _root_.IsSimpleLattice (Bool × Bool) := fun h ↦
    Order.fin_two_bool_not_isSimpleLattice ((Order.isSimpleLattice_iff_of_orderIso e).mpr h)
  exact ⟨harg, inferInstance, hcompl, hatom, hcoat, hfin, hkrull, hrank, hnot_simp⟩

/-- Positive sharpness witness (realized by `ModularM (Fin 3)`): there exists a
finite-dimensional, simple, complemented, atomistic, coatomistic, non-distributive Arguesian
modular lattice of rank `2`. -/
theorem exists_simple_nonDistrib_rankTwo_arguesian_witness :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L),
      FiniteDimensionalOrder L ∧ IsModularLattice L ∧ ComplementedLattice L ∧
        IsAtomistic L ∧ IsCoatomistic L ∧ _root_.IsSimpleLattice L ∧
        (¬ ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ∧
        IsArguesianLattice L ∧ PaperLib.Order.rank (⊤ : L) = 2 := by
  have hw := OrderTheory.ClosureModular.modularM_fin_three_witness
  have hrank : PaperLib.Order.rank (⊤ : ModularM (Fin 3)) = 2 := hw.2.2.1
  have hkrull_ne_top : Order.krullDim (ModularM (Fin 3)) ≠ ⊤ := by
    have hlen : ∀ p : LTSeries (ModularM (Fin 3)), p.length ≤ 2 := fun p ↦ by
      by_contra hlt
      have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h23 : p ⟨2, by omega⟩ < p ⟨3, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hmid : p ⟨1, by omega⟩ = .bot ∨ p ⟨2, by omega⟩ = .top := by
        rcases ModularM.le_def.mp h12.le with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (h12.ne h).elim
      rcases hmid with h1b | h2t
      · rw [h1b, ← ModularM.bot_eq] at h01; exact bot_le.not_gt h01
      · rw [h2t, ← ModularM.top_eq] at h23; exact le_top.not_gt h23
    have hle : Order.krullDim (ModularM (Fin 3)) ≤ 2 := iSup_le fun p ↦ by exact_mod_cast hlen p
    exact ne_top_of_le_ne_top (by decide) hle
  have hfin : FiniteDimensionalOrder (ModularM (Fin 3)) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, hkrull_ne_top⟩
  have hcompl : ComplementedLattice (ModularM (Fin 3)) := ⟨fun x ↦ by
    cases x with
    | bot => exact ⟨⊤, isCompl_bot_top⟩
    | top => exact ⟨⊥, isCompl_top_bot⟩
    | atom i =>
      let j : Fin 3 := if i = 0 then 1 else 0
      have hij : i ≠ j := by fin_cases i <;> decide
      exact ⟨ModularM.atom j, disjoint_iff.mpr (ModularM.atom_inf_atom_of_ne hij),
        codisjoint_iff.mpr (ModularM.atom_sup_atom_of_ne hij)⟩⟩
  have hatom : IsAtomistic (ModularM (Fin 3)) :=
    Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mpr hcompl
  let _ : WellFoundedLT (ModularM (Fin 3)) := Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT (ModularM (Fin 3)) := Order.wellFoundedGT_of_finiteDimensionalOrder
  have hcoat : IsCoatomistic (ModularM (Fin 3)) :=
    Order.IsAtomistic.isCoatomistic_of_isModularLattice
  obtain ⟨K, ⟨eK⟩⟩ := exists_sublattice_modularM_submodule_zmod2_prod
  have hargM : IsArguesianLattice (ModularM (Fin 3)) := (OrderIso.isArguesianLattice_iff eK).mp
    (sublattice_isArguesianLattice
      (submoduleLattice_isArguesian_desargues (ZMod 2) (ZMod 2 × ZMod 2)).1 K)
  exact ⟨ModularM (Fin 3), inferInstance, inferInstance, hfin, hw.1, hcompl, hatom, hcoat,
    ModularM.isSimpleLattice_fin_three, hw.2.1, hargM, hrank⟩

end Order.GanterMeasureArguesian
