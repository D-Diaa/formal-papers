module

public import PaperLib.Combinatorics.Grid.ComponentGap
public import PaperLib.Data.Nat.ChooseParity
public import PaperLib.Dynamics.CellularAutomata.ModularLaplacian.Basic
public import Mathlib.Topology.Instances.Rat

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Planar Square-Lattice Stencils, Binomial Iterates, and Dyadic Spread-of-Seeds

Specializes `PaperLib.Dynamics.CellularAutomata.ModularLaplacian.Basic` to $\mathbb{Z}^2$
(`Fin 2 → ℤ`), develops a general $d$-dimensional box occupancy density on closed $\ell_\infty$
balls, and connects constant-modulus-$2$ planar stencil evolutions with
`PaperLib.Data.Nat.ChooseParity` and `PaperLib.Combinatorics.Grid.ComponentGap`. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.vonNeumannStencil`, `PaperLib.Dynamics.diagNeumannStencil`: four-point
  symmetric von Neumann and diagonal-Neumann stencils on $\mathbb{Z}^2$.
* `PaperLib.Dynamics.pointSeed`, `PaperLib.Dynamics.boxSeed`: canonical single-point and
  $\ell_\infty$-box binary seeds on $\mathbb{Z}^2$.
* `PaperLib.Dynamics.boxOccupancyDensity`: occupancy density of a configuration on any closed
  $\ell_\infty$ ball `intLInfBall c r` in $\mathbb{Z}^d$.
* `PaperLib.Dynamics.diagSierpinskiGrid`: the $2^{k+1} \times 2^{k+1}$ odd-coordinate Sierpiński
  grid inside `intLInfBall 0 (2 ^ (k + 1) - 1)`.
* `PaperLib.Dynamics.shear45`: the $45^\circ$ lattice shear $(x, y) \mapsto (x + y, x - y)$.
* `PaperLib.Dynamics.dyadicSpreadCenter`, `PaperLib.Dynamics.dyadicSpreadCenters`: dyadic
  spread-of-seeds translation centers at times $t = 2^r k$.

## Main results

* `PaperLib.Dynamics.stencilGraph_vonNeumannStencil_eq_intLatticeGraph`,
  `PaperLib.Dynamics.stencilGraph_diagNeumannStencil_le_intStarGraph`,
  `PaperLib.Dynamics.support_modLaplacianEvol_subset_intLInfBall`: stencil graph identifications
  and box-support propagation.
* `PaperLib.Dynamics.boxOccupancyDensity_le_one`, `PaperLib.Dynamics.boxOccupancyDensity_zero`,
  `PaperLib.Dynamics.boxOccupancyDensity_const_of_ne_zero`,
  `PaperLib.Dynamics.boxOccupancyDensity_eq_ncard_div_of_support_subset`,
  `PaperLib.Dynamics.boxOccupancyDensity_translateCfg`: unconditional bounds, evaluation, and
  translation invariance of `boxOccupancyDensity`.
* `PaperLib.Dynamics.stencilLaplacian_diagNeumann_iterate_of_two_torsion`,
  `PaperLib.Dynamics.support_modLaplacianEvol_diagNeumann_two_pointSeed`,
  `PaperLib.Dynamics.support_modLaplacianEvol_diagNeumann_two_pow_sub_one`,
  `PaperLib.Dynamics.one_fourth_lt_boxOccupancyDensity_diagNeumann_two_pow_sub_one`,
  `PaperLib.Dynamics.tendsto_boxOccupancyDensity_diagNeumann_two_pow_sub_one`,
  `PaperLib.Dynamics.boxOccupancyDensity_diagNeumann_lt_two_pow_sub_one`: tensor-product binomial
  expansion, Sierpiński odd-grid fill, asymptotic $1/4$ box occupancy density, and strict local
  maximization on $[2^k, 2^{k+1}]$.
* `PaperLib.Dynamics.stencilLaplacian_vonNeumann_comp_shear45`,
  `PaperLib.Dynamics.stencilLaplacian_vonNeumann_iterate_of_two_torsion`,
  `PaperLib.Dynamics.ncard_support_modLaplacianEvol_vonNeumann_two_pointSeed`: $45^\circ$-shear
  intertwining and von Neumann binomial iterates.
* `PaperLib.Dynamics.modLaplacianEvol_diagNeumann_two_pow`,
  `PaperLib.Dynamics.le_intLInfDist_dyadicSpreadCenters`,
  `PaperLib.Dynamics.support_modLaplacianEvol_diagNeumann_two_pow_mul_eq_translatedClusters`,
  `PaperLib.Dynamics.le_bridgingGap_intStarGraph_diagNeumann_two_pow_mul`,
  `PaperLib.Dynamics.le_bridgingGap_intLatticeGraph_diagNeumann_two_pow_mul`,
  `PaperLib.Dynamics.boxOccupancyDensity_diagNeumann_two_pow_le`,
  `PaperLib.Dynamics.boxOccupancyDensity_diagNeumann_boxSeed_two_pow`: $2^r$-step scale
  duplication, general $t = 2^r k$ spread-of-seeds dissociation, bridging-gap lower bounds, and
  general $(R, r)$ box occupancy density bounds.

## References

* Kenneth J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, Chichester, 2014, ISBN `978-1-119-94239-9`.
* Norman H. Packard and Stephen Wolfram, *Two-dimensional cellular automata*, J. Stat. Phys.
  **38** (1985), 901–946, DOI `10.1007/bf01010423`.
* Stephen J. Willson, *Growth rates and fractional dimensions in cellular automata*, Physica D
  **10** (1984), 69–74, DOI `10.1016/0167-2789(84)90250-1`.
* Stephen Wolfram, *Universality and complexity in cellular automata*, Physica D **10** (1984),
  1–35, DOI `10.1016/0167-2789(84)90245-8`.
-/

public section

namespace PaperLib.Dynamics

open Combinatorics.Grid Data.Nat Filter Topology

private lemma vec2_eq_iff {α : Type*} (u v : Fin 2 → α) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
    fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

private lemma vec2_mem_intLInfBall_iff {c x : Fin 2 → ℤ} {r : ℕ} :
    x ∈ intLInfBall c r ↔ (c 0 - x 0).natAbs ≤ r ∧ (c 1 - x 1).natAbs ≤ r := by
  rw [mem_intLInfBall, intLInfDist_le_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma card_four_finset {a b c d : Fin 2 → ℤ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset (Fin 2 → ℤ)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h x

private lemma zmod2_natCast_ne_zero_iff (n : ℕ) : (n : ZMod 2) ≠ 0 ↔ Odd n := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]; omega

private lemma zmod2_natCast_eq_ite (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : ¬ Odd n := by rw [Nat.odd_iff]; omega
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hn, ← Nat.div_add_mod n 2, h, add_zero,
      Nat.cast_mul, h2, zero_mul]
  · have hn : Odd n := Nat.odd_iff.mpr h
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hn hc, ← Nat.div_add_mod n 2, h, Nat.cast_add,
      Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

private lemma zmod2_mul_ne_zero_iff (x y : ZMod 2) : x * y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  have h : ∀ a b : ZMod 2, a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by decide
  exact h x y

/-! ### 1. Planar stencils, seeds, box-support propagation, and box occupancy density -/

section PlanarDefinitions

/-- The symmetric four-point von Neumann offset stencil on `Fin 2 → ℤ`. -/
def vonNeumannStencil : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Definitional expansion of `vonNeumannStencil`. -/
theorem vonNeumannStencil_def :
    vonNeumannStencil = ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Finset (Fin 2 → ℤ)) := by rfl

/-- Membership characterization for `vonNeumannStencil`. -/
@[simp, grind =] theorem mem_vonNeumannStencil {u : Fin 2 → ℤ} :
    u ∈ vonNeumannStencil ↔ u = ![1, 0] ∨ u = ![-1, 0] ∨ u = ![0, 1] ∨ u = ![0, -1] := by
  simp [vonNeumannStencil_def]

/-- `vonNeumannStencil` has cardinality `4`. -/
@[simp, grind =] theorem card_vonNeumannStencil : vonNeumannStencil.card = 4 :=
  card_four_finset (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `0` is not in `vonNeumannStencil`. -/
theorem zero_notMem_vonNeumannStencil : (0 : Fin 2 → ℤ) ∉ vonNeumannStencil := by decide

/-- `vonNeumannStencil` is closed under negation. -/
theorem neg_mem_vonNeumannStencil : ∀ u ∈ vonNeumannStencil, -u ∈ vonNeumannStencil := by
  intro u hu; rw [mem_vonNeumannStencil] at hu ⊢; rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- `vonNeumannStencil` is contained in `intLInfBall 0 1`. -/
theorem vonNeumannStencil_subset_intLInfBall : vonNeumannStencil ⊆ intLInfBall 0 1 := by
  intro u hu; rw [mem_vonNeumannStencil] at hu; rw [vec2_mem_intLInfBall_iff]
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The stencil graph of `vonNeumannStencil` coincides with `SimpleGraph.intLatticeGraph 2`. -/
theorem stencilGraph_vonNeumannStencil_eq_intLatticeGraph :
    stencilGraph vonNeumannStencil zero_notMem_vonNeumannStencil neg_mem_vonNeumannStencil =
      SimpleGraph.intLatticeGraph 2 := by
  ext p q
  rw [stencilGraph_adj, mem_vonNeumannStencil, SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
  simp only [vec2_eq_iff, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases abs_cases (p 0 - q 0) with ⟨ha0, _⟩ | ⟨ha0, _⟩ <;>
    rcases abs_cases (p 1 - q 1) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> rw [ha0, ha1] <;> omega

/-- The symmetric four-point diagonal-Neumann offset stencil on `Fin 2 → ℤ`. -/
def diagNeumannStencil : Finset (Fin 2 → ℤ) := {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

/-- Definitional expansion of `diagNeumannStencil`. -/
theorem diagNeumannStencil_def :
    diagNeumannStencil = ({![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by rfl

/-- Membership characterization for `diagNeumannStencil`. -/
@[simp, grind =] theorem mem_diagNeumannStencil {u : Fin 2 → ℤ} :
    u ∈ diagNeumannStencil ↔ u = ![1, 1] ∨ u = ![1, -1] ∨ u = ![-1, 1] ∨ u = ![-1, -1] := by
  simp [diagNeumannStencil_def]

/-- `diagNeumannStencil` has cardinality `4`. -/
@[simp, grind =] theorem card_diagNeumannStencil : diagNeumannStencil.card = 4 :=
  card_four_finset (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `0` is not in `diagNeumannStencil`. -/
theorem zero_notMem_diagNeumannStencil : (0 : Fin 2 → ℤ) ∉ diagNeumannStencil := by decide

/-- `diagNeumannStencil` is closed under negation. -/
theorem neg_mem_diagNeumannStencil : ∀ u ∈ diagNeumannStencil, -u ∈ diagNeumannStencil := by
  intro u hu; rw [mem_diagNeumannStencil] at hu ⊢; rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- `diagNeumannStencil` is contained in `intLInfBall 0 1`. -/
theorem diagNeumannStencil_subset_intLInfBall : diagNeumannStencil ⊆ intLInfBall 0 1 := by
  intro u hu; rw [mem_diagNeumannStencil] at hu; rw [vec2_mem_intLInfBall_iff]
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The stencil graph of `diagNeumannStencil` is a subgraph of `intStarGraph 2`. -/
theorem stencilGraph_diagNeumannStencil_le_intStarGraph :
    stencilGraph diagNeumannStencil zero_notMem_diagNeumannStencil neg_mem_diagNeumannStencil ≤
      intStarGraph 2 := by
  intro p q h; rw [stencilGraph_adj, mem_diagNeumannStencil] at h
  rw [intStarGraph_adj_iff, intLInfDist_comm]
  refine le_antisymm (intLInfDist_le_iff.mpr fun i ↦ ?_) ?_
  · rcases h with h | h | h | h <;> rw [← Pi.sub_apply, h] <;> fin_cases i <;> decide
  · have h0 : ((q - p) 0).natAbs = 1 := by rcases h with h | h | h | h <;> rw [h] <;> decide
    rw [← h0, intLInfDist_def]; exact natAbs_le_intLInfNorm (q - p) 0

private lemma sum_diagNeumannStencil {A : Type*} [AddCommMonoid A] (f : (Fin 2 → ℤ) → A) :
    ∑ u ∈ diagNeumannStencil, f u = f ![1, 1] + f ![1, -1] + f ![-1, 1] + f ![-1, -1] := by
  rw [diagNeumannStencil_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; abel

/-- Single-point binary seed supported at `p₀`. -/
def pointSeed (p₀ p : Fin 2 → ℤ) : ℤ := if p = p₀ then 1 else 0

/-- Definitional expansion of `pointSeed`. -/
theorem pointSeed_def (p₀ : Fin 2 → ℤ) : pointSeed p₀ = fun p ↦ if p = p₀ then 1 else 0 := by rfl

/-- Pointwise evaluation of `pointSeed`. -/
@[simp, grind =] theorem pointSeed_apply (p₀ p : Fin 2 → ℤ) :
    pointSeed p₀ p = if p = p₀ then 1 else 0 := by rfl

/-- `pointSeed p₀` is binary-valued. -/
theorem pointSeed_binary (p₀ p : Fin 2 → ℤ) : pointSeed p₀ p = 0 ∨ pointSeed p₀ p = 1 := by
  rw [pointSeed_apply]; split_ifs <;> simp

/-- Support of `pointSeed p₀` is `{p₀}`. -/
@[simp] theorem support_pointSeed (p₀ : Fin 2 → ℤ) : Function.support (pointSeed p₀) = {p₀} := by
  ext p; simp [Function.mem_support, pointSeed_apply]

/-- Full-box binary seed equal to `1` on `intLInfBall 0 R` and `0` elsewhere. -/
def boxSeed (R : ℕ) (p : Fin 2 → ℤ) : ℤ := if p ∈ intLInfBall 0 R then 1 else 0

/-- Definitional expansion of `boxSeed`. -/
theorem boxSeed_def (R : ℕ) : boxSeed R = fun p ↦ if p ∈ intLInfBall 0 R then 1 else 0 := by rfl

/-- Pointwise evaluation of `boxSeed`. -/
@[simp, grind =] theorem boxSeed_apply (R : ℕ) (p : Fin 2 → ℤ) :
    boxSeed R p = if p ∈ intLInfBall 0 R then 1 else 0 := by rfl

/-- `boxSeed R` is binary-valued. -/
theorem boxSeed_binary (R : ℕ) (p : Fin 2 → ℤ) : boxSeed R p = 0 ∨ boxSeed R p = 1 := by
  rw [boxSeed_apply]; split_ifs <;> simp

/-- Support of `boxSeed R` coincides with `intLInfBall (0 : Fin 2 → ℤ) R`. -/
@[simp] theorem support_boxSeed (R : ℕ) :
    Function.support (boxSeed R) = (intLInfBall (0 : Fin 2 → ℤ) R : Set (Fin 2 → ℤ)) := by
  ext p; simp [Function.mem_support, boxSeed_apply]

/-- Support cardinality of `boxSeed R` is `(2 * R + 1) ^ 2`. -/
theorem ncard_support_boxSeed (R : ℕ) : (Function.support (boxSeed R)).ncard = (2 * R + 1) ^ 2 := by
  rw [support_boxSeed, Set.ncard_coe_finset, card_intLInfBall]

/-- Box-support propagation for `stencilLaplacian` on `Fin d → ℤ` when `S ⊆ intLInfBall 0 1`. -/
theorem stencilLaplacian_eq_zero_outside_intLInfBall {d : ℕ} {A : Type*} [AddCommGroup A]
    (S : Finset (Fin d → ℤ)) (hS : S ⊆ intLInfBall 0 1) (R : ℕ) (ν : (Fin d → ℤ) → A)
    (hν : ∀ q, q ∉ intLInfBall 0 R → ν q = 0) {p : Fin d → ℤ}
    (hp : p ∉ intLInfBall 0 (R + 1)) : stencilLaplacian S ν p = 0 := by
  rw [stencilLaplacian_def]; refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hpu : p + u ∉ intLInfBall 0 R := fun hmem ↦ hp <| by
    rw [mem_intLInfBall, intLInfDist_zero_left] at hmem ⊢
    have hu1 : intLInfNorm u ≤ 1 := by
      have hu' := hS hu; rwa [mem_intLInfBall, intLInfDist_zero_left] at hu'
    have htri := intLInfNorm_add_le (p + u) (-u)
    rw [add_neg_cancel_right, intLInfNorm_neg] at htri; omega
  rw [hν (p + u) hpu, hν p (fun h ↦ hp (intLInfBall_mono 0 (Nat.le_succ R) h)), sub_zero]

/-- Box-support propagation along `modLaplacianEvol` on `Fin d → ℤ`. -/
theorem modLaplacianEvol_eq_zero_outside_intLInfBall {d : ℕ} (S : Finset (Fin d → ℤ))
    (hS : S ⊆ intLInfBall 0 1) (mods : ℕ → ℕ) (R : ℕ) (ν₀ : (Fin d → ℤ) → ℤ)
    (hν₀ : ∀ q, q ∉ intLInfBall 0 R → ν₀ q = 0) (t : ℕ) {p : Fin d → ℤ}
    (hp : p ∉ intLInfBall 0 (R + t)) : modLaplacianEvol S mods ν₀ t p = 0 := by
  induction t generalizing p with
  | zero => rw [modLaplacianEvol_zero]; exact hν₀ p (by simpa using hp)
  | succ t ih =>
    rw [modLaplacianEvol_succ, modLaplacianStep_apply,
      stencilLaplacian_eq_zero_outside_intLInfBall S hS (R + t) _ (fun _ hq ↦ ih hq)
        (by simpa [Nat.add_assoc] using hp), modReduce_zero]

/-- Support containment for `modLaplacianEvol` inside `intLInfBall 0 (R + t)`. -/
theorem support_modLaplacianEvol_subset_intLInfBall {d : ℕ} (S : Finset (Fin d → ℤ))
    (hS : S ⊆ intLInfBall 0 1) (mods : ℕ → ℕ) (R : ℕ) (ν₀ : (Fin d → ℤ) → ℤ)
    (hν₀ : Function.support ν₀ ⊆ (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))) (t : ℕ) :
    Function.support (modLaplacianEvol S mods ν₀ t) ⊆
      (intLInfBall (0 : Fin d → ℤ) (R + t) : Set (Fin d → ℤ)) := fun _ hp ↦ by
  by_contra hp'; rw [Function.mem_support] at hp
  exact hp (modLaplacianEvol_eq_zero_outside_intLInfBall S hS mods R ν₀
    (fun _ hq ↦ not_not.mp fun hne ↦ hq (hν₀ (Function.mem_support.mpr hne))) t hp')

/-- Box occupancy density of a configuration `ν : (Fin d → ℤ) → A` on the closed `ℓ_∞` ball
`intLInfBall c r`. Since `intLInfBall c r` is finite with positive cardinality `(2 * r + 1) ^ d`,
the numerator set is always finite and the density is unconditionally well-defined in `[0, 1]`. -/
noncomputable def boxOccupancyDensity {d : ℕ} {A : Type*} [Zero A]
    (ν : (Fin d → ℤ) → A) (c : Fin d → ℤ) (r : ℕ) : ℚ :=
  ((Function.support ν ∩ (intLInfBall c r : Set (Fin d → ℤ))).ncard : ℚ) /
    ((intLInfBall c r).card : ℚ)

/-- Definitional expansion of `boxOccupancyDensity`. -/
theorem boxOccupancyDensity_def {d : ℕ} {A : Type*} [Zero A]
    (ν : (Fin d → ℤ) → A) (c : Fin d → ℤ) (r : ℕ) :
    boxOccupancyDensity ν c r =
      ((Function.support ν ∩ (intLInfBall c r : Set (Fin d → ℤ))).ncard : ℚ) /
        ((intLInfBall c r).card : ℚ) := by rfl

/-- `boxOccupancyDensity` is always nonnegative. -/
theorem boxOccupancyDensity_nonneg {d : ℕ} {A : Type*} [Zero A]
    (ν : (Fin d → ℤ) → A) (c : Fin d → ℤ) (r : ℕ) :
    0 ≤ boxOccupancyDensity ν c r := by
  rw [boxOccupancyDensity_def]; positivity

/-- `boxOccupancyDensity` is unconditionally bounded above by `1`. -/
theorem boxOccupancyDensity_le_one {d : ℕ} {A : Type*} [Zero A]
    (ν : (Fin d → ℤ) → A) (c : Fin d → ℤ) (r : ℕ) :
    boxOccupancyDensity ν c r ≤ 1 := by
  rw [boxOccupancyDensity_def]
  have hpos : (0 : ℚ) < ((intLInfBall c r).card : ℚ) := by
    rw [card_intLInfBall]; positivity
  have hle : (Function.support ν ∩ (intLInfBall c r : Set (Fin d → ℤ))).ncard ≤
      (intLInfBall c r).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard Set.inter_subset_right (Finset.finite_toSet _)
  rw [div_le_one hpos]
  exact_mod_cast hle

/-- The box occupancy density of the zero configuration is `0`. -/
theorem boxOccupancyDensity_zero {d : ℕ} {A : Type*} [Zero A] (c : Fin d → ℤ) (r : ℕ) :
    boxOccupancyDensity (0 : (Fin d → ℤ) → A) c r = 0 := by
  rw [boxOccupancyDensity_def, Function.support_zero, Set.empty_inter, Set.ncard_empty,
    Nat.cast_zero, zero_div]

/-- The box occupancy density of any nonzero constant configuration is `1`. -/
theorem boxOccupancyDensity_const_of_ne_zero {d : ℕ} {A : Type*} [Zero A]
    {a : A} (ha : a ≠ 0) (c : Fin d → ℤ) (r : ℕ) :
    boxOccupancyDensity (fun _ : Fin d → ℤ ↦ a) c r = 1 := by
  have hsupp : Function.support (fun _ : Fin d → ℤ ↦ a) = Set.univ := by
    ext x; simp [Function.mem_support, ha]
  have hpos : (0 : ℚ) < ((intLInfBall c r).card : ℚ) := by
    rw [card_intLInfBall]; positivity
  rw [boxOccupancyDensity_def, hsupp, Set.univ_inter, Set.ncard_coe_finset, div_self hpos.ne']

/-- When `Function.support ν ⊆ intLInfBall c r`, `boxOccupancyDensity ν c r` equals
`(Function.support ν).ncard / (2 * r + 1) ^ d`. -/
theorem boxOccupancyDensity_eq_ncard_div_of_support_subset {d : ℕ} {A : Type*} [Zero A]
    {ν : (Fin d → ℤ) → A} {c : Fin d → ℤ} {r : ℕ}
    (hsupp : Function.support ν ⊆ (intLInfBall c r : Set (Fin d → ℤ))) :
    boxOccupancyDensity ν c r =
      ((Function.support ν).ncard : ℚ) / (((2 * r + 1 : ℕ) : ℚ) ^ d) := by
  rw [boxOccupancyDensity_def, Set.inter_eq_left.mpr hsupp, card_intLInfBall, Nat.cast_pow]

/-- Evaluation of `boxOccupancyDensity` when `Function.support ν` equals a `Finset` `S` contained
in `intLInfBall c r`. -/
theorem boxOccupancyDensity_eq_card_div_of_support_eq {d : ℕ} {A : Type*} [Zero A]
    {ν : (Fin d → ℤ) → A} {c : Fin d → ℤ} {r : ℕ} {S : Finset (Fin d → ℤ)}
    (hsupp : Function.support ν = (S : Set (Fin d → ℤ))) (hsub : S ⊆ intLInfBall c r) :
    boxOccupancyDensity ν c r = (S.card : ℚ) / (((2 * r + 1 : ℕ) : ℚ) ^ d) := by
  rw [boxOccupancyDensity_eq_ncard_div_of_support_subset
    (by rw [hsupp]; exact Finset.coe_subset.mpr hsub), hsupp, Set.ncard_coe_finset]

/-- Translation invariance of `boxOccupancyDensity` under `translateCfg`. -/
theorem boxOccupancyDensity_translateCfg {d : ℕ} {A : Type*} [Zero A]
    (t : Fin d → ℤ) (ν : (Fin d → ℤ) → A) (c : Fin d → ℤ) (r : ℕ) :
    boxOccupancyDensity (translateCfg t ν) (c + t) r = boxOccupancyDensity ν c r := by
  rw [boxOccupancyDensity_def, boxOccupancyDensity_def, card_intLInfBall, card_intLInfBall]
  have himg : (fun x : Fin d → ℤ ↦ x + t) ''
        (Function.support ν ∩ (intLInfBall c r : Set (Fin d → ℤ))) =
      Function.support (translateCfg t ν) ∩ (intLInfBall (c + t) r : Set (Fin d → ℤ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Function.mem_support, translateCfg_apply,
      Finset.mem_coe, mem_intLInfBall]
    constructor
    · rintro ⟨x, ⟨hx, hball⟩, rfl⟩
      exact ⟨by simpa using hx, by rwa [intLInfDist_add_right]⟩
    · rintro ⟨hy, hball⟩
      refine ⟨y - t, ⟨hy, ?_⟩, sub_add_cancel y t⟩
      rwa [← intLInfDist_add_right c (y - t) t, sub_add_cancel]
  rw [← himg, Set.ncard_image_of_injective _ (add_left_injective t)]

end PlanarDefinitions

/-! ### 2. Diagonal-Neumann binomial expansion and Sierpiński odd-grid fill -/

section DiagNeumannSierpinski

private def axisDiff {A : Type*} [AddCommGroup A] (i : Fin 2) (ν : (Fin 2 → ℤ) → A)
    (p : Fin 2 → ℤ) : A := ν (p - Pi.single i 1) + ν (p + Pi.single i 1)

private lemma axisDiff_comm {A : Type*} [AddCommGroup A] (ν : (Fin 2 → ℤ) → A) :
    axisDiff 0 (axisDiff 1 ν) = axisDiff 1 (axisDiff 0 ν) := by
  funext p; dsimp only [axisDiff]
  rw [show p - Pi.single 1 1 - Pi.single 0 1 = p - Pi.single 0 1 - Pi.single 1 1 by abel,
    show p + Pi.single 1 1 - Pi.single 0 1 = p - Pi.single 0 1 + Pi.single 1 1 by abel,
    show p - Pi.single 1 1 + Pi.single 0 1 = p + Pi.single 0 1 - Pi.single 1 1 by abel,
    show p + Pi.single 1 1 + Pi.single 0 1 = p + Pi.single 0 1 + Pi.single 1 1 by abel]; abel

private lemma stencilLaplacian_diagNeumann_eq_axisDiff {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) (ν : (Fin 2 → ℤ) → A) :
    stencilLaplacian diagNeumannStencil ν = axisDiff 0 (axisDiff 1 ν) := by
  funext p
  have htwo : (2 : ℕ) • ν p = 0 := by rw [two_nsmul, h2]
  have hfour : (4 : ℕ) • ν p = 0 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul', htwo, smul_zero]
  rw [stencilLaplacian_eq_sum_sub_nsmul, card_diagNeumannStencil, hfour, sub_zero,
    sum_diagNeumannStencil,
    show p + ![1, 1] = p + Pi.single 0 1 + Pi.single 1 1 by rw [vec2_eq_iff]; simp,
    show p + ![1, -1] = p + Pi.single 0 1 - Pi.single 1 1 by
      rw [vec2_eq_iff]; simp [sub_eq_add_neg],
    show p + ![-1, 1] = p - Pi.single 0 1 + Pi.single 1 1 by
      rw [vec2_eq_iff]; simp [sub_eq_add_neg],
    show p + ![-1, -1] = p - Pi.single 0 1 - Pi.single 1 1 by
      rw [vec2_eq_iff]; simp [sub_eq_add_neg]]
  dsimp only [axisDiff]; abel

private lemma axisDiff_iterate {A : Type*} [AddCommGroup A] (i : Fin 2) (ν : (Fin 2 → ℤ) → A)
    (t : ℕ) (p : Fin 2 → ℤ) :
    ((axisDiff i)^[t] ν) p =
      ∑ a ∈ Finset.range (t + 1), t.choose a • ν (p + Pi.single i (2 * (a : ℤ) - (t : ℤ))) := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', axisDiff, ih, ih, Finset.sum_range_succ',
      Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ]
    simp_rw [
      show ∀ a : ℕ, p - Pi.single i 1 + Pi.single i (2 * (a : ℤ) - (t : ℤ)) =
          p + Pi.single i (2 * (a : ℤ) - ((t + 1 : ℕ) : ℤ)) from fun a ↦ by
        rw [sub_eq_add_neg, add_assoc, ← Pi.single_neg, ← Pi.single_add]; congr 2; push_cast; ring,
      show ∀ a : ℕ, p + Pi.single i 1 + Pi.single i (2 * (a : ℤ) - (t : ℤ)) =
          p + Pi.single i (2 * ((a + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)) from fun a ↦ by
        rw [add_assoc, ← Pi.single_add]; congr 2; push_cast; ring]
    have hmid : (∑ x ∈ Finset.range t, t.choose (x + 1) • ν (p + Pi.single i
          (2 * ((x + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)))) + (∑ x ∈ Finset.range t, t.choose x •
          ν (p + Pi.single i (2 * ((x + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)))) =
        ∑ x ∈ Finset.range t, (t + 1).choose (x + 1) •
          ν (p + Pi.single i (2 * ((x + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← add_nsmul, add_comm (t.choose (x + 1)), ← Nat.choose_succ_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self]; rw [← hmid]; abel

/-- Tensor-product binomial expansion of `stencilLaplacian diagNeumannStencil` iterates over any
`2`-torsion additive commutative group `A`. -/
theorem stencilLaplacian_diagNeumann_iterate_of_two_torsion {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) (ν₀ : (Fin 2 → ℤ) → A) (t : ℕ) (p : Fin 2 → ℤ) :
    ((stencilLaplacian diagNeumannStencil)^[t] ν₀) p =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a * t.choose b) •
          ν₀ ![p 0 - (t : ℤ) + 2 * (a : ℤ), p 1 - (t : ℤ) + 2 * (b : ℤ)] := by
  have hstep : stencilLaplacian diagNeumannStencil (R := A) = axisDiff 0 ∘ axisDiff 1 :=
    funext (stencilLaplacian_diagNeumann_eq_axisDiff h2)
  have hcomm : Function.Commute (axisDiff (A := A) 0) (axisDiff 1) := fun ν ↦ axisDiff_comm ν
  rw [hstep, Function.Commute.comp_iterate hcomm, Function.comp_apply, axisDiff_iterate]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [axisDiff_iterate, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul, show p + Pi.single 0 (2 * (a : ℤ) - (t : ℤ)) +
      Pi.single 1 (2 * (b : ℤ) - (t : ℤ)) =
      ![p 0 - (t : ℤ) + 2 * (a : ℤ), p 1 - (t : ℤ) + 2 * (b : ℤ)] by
    rw [vec2_eq_iff]; simp; constructor <;> ring]

/-- Specialization of `stencilLaplacian_diagNeumann_iterate_of_two_torsion` to `ZMod 2`. -/
theorem stencilLaplacian_diagNeumann_iterate_zmod2 (ν₀ : (Fin 2 → ℤ) → ZMod 2) (t : ℕ)
    (p : Fin 2 → ℤ) :
    ((stencilLaplacian diagNeumannStencil)^[t] ν₀) p =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a : ZMod 2) * (t.choose b : ZMod 2) *
          ν₀ ![p 0 - (t : ℤ) + 2 * (a : ℤ), p 1 - (t : ℤ) + 2 * (b : ℤ)] := by
  rw [stencilLaplacian_diagNeumann_iterate_of_two_torsion zmod2_add_self ν₀ t p]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma sum_choose_mul_pointSeed_ne_zero_iff (t : ℕ) (f : ℕ → ℕ → Fin 2 → ℤ)
    (hinj : ∀ a₁ a₂ b₁ b₂ : ℕ, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) (p₀ : Fin 2 → ℤ) :
    (∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a : ZMod 2) * (t.choose b : ZMod 2) * (pointSeed p₀ (f a b) : ZMod 2)) ≠ 0 ↔
      ∃ a ∈ oddBinomSet t, ∃ b ∈ oddBinomSet t, f a b = p₀ := by
  have hcast : ∀ q : Fin 2 → ℤ, (pointSeed p₀ q : ZMod 2) = if q = p₀ then 1 else 0 := fun q ↦ by
    rw [pointSeed_apply]; split_ifs <;> simp
  simp_rw [hcast]
  by_cases hex : ∃ a ∈ Finset.range (t + 1), ∃ b ∈ Finset.range (t + 1), f a b = p₀
  · obtain ⟨a₀, ha₀, b₀, hb₀, h0⟩ := hex
    have hsingle :
        ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1), (t.choose a : ZMod 2) *
            (t.choose b : ZMod 2) * (if f a b = p₀ then (1 : ZMod 2) else 0) =
          (t.choose a₀ : ZMod 2) * (t.choose b₀ : ZMod 2) := by
      rw [Finset.sum_eq_single a₀ _ (fun ha ↦ absurd ha₀ ha)]
      · rw [Finset.sum_eq_single b₀ _ (fun hb ↦ absurd hb₀ hb)]
        · simp [h0]
        · intro b _ hb
          simp [show f a₀ b ≠ p₀ from fun h ↦ hb (hinj a₀ a₀ b b₀ (h.trans h0.symm)).2]
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by
          simp [show f a b ≠ p₀ from fun h ↦ ha (hinj a a₀ b b₀ (h.trans h0.symm)).1]
    rw [hsingle, zmod2_mul_ne_zero_iff, zmod2_natCast_ne_zero_iff, zmod2_natCast_ne_zero_iff]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨a₀, mem_oddBinomSet.mpr ha, b₀, mem_oddBinomSet.mpr hb, h0⟩,
      fun ⟨a, ha, b, hb, hp⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := hinj a a₀ b b₀ (hp.trans h0.symm)
        exact ⟨mem_oddBinomSet.mp ha, mem_oddBinomSet.mp hb⟩⟩
  · have hzero :
        ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1), (t.choose a : ZMod 2) *
            (t.choose b : ZMod 2) * (if f a b = p₀ then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        simp [show f a b ≠ p₀ from fun h ↦ hex ⟨a, ha, b, hb, h⟩]
    rw [hzero]; refine iff_of_false (by simp) fun ⟨a, ha, b, hb, hp⟩ ↦ ?_
    rw [oddBinomSet_def, Finset.mem_filter] at ha hb; exact hex ⟨a, ha.1, b, hb.1, hp⟩

private lemma support_two_pointSeed_of_zmod2 (S : Finset (Fin 2 → ℤ)) (p₀ : Fin 2 → ℤ) (t : ℕ)
    (f : (Fin 2 → ℤ) → ℕ → ℕ → Fin 2 → ℤ) (g : ℕ → ℕ → Fin 2 → ℤ)
    (hzmod : ∀ p, ((stencilLaplacian S)^[t] (fun q ↦ (pointSeed p₀ q : ZMod 2))) p =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a : ZMod 2) * (t.choose b : ZMod 2) * (pointSeed p₀ (f p a b) : ZMod 2))
    (hinj : ∀ p a₁ a₂ b₁ b₂, f p a₁ b₁ = f p a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (heq : ∀ p a b, f p a b = p₀ ↔ p₀ + g a b = p) :
    Function.support (modLaplacianEvol S (fun _ ↦ 2) (pointSeed p₀) t) =
      (((oddBinomSet t ×ˢ oddBinomSet t).image fun ab : ℕ × ℕ ↦ p₀ + g ab.1 ab.2) :
        Set (Fin 2 → ℤ)) := by
  ext p
  have hval := modLaplacianEvol_const_eq_zmod_val S (by decide : 0 < 2) (pointSeed p₀)
    (fun q ↦ by rcases pointSeed_binary p₀ q with h | h <;> omega) t p
  rw [Function.mem_support, hval, Nat.cast_ne_zero, ZMod.val_ne_zero, Finset.mem_coe,
    Finset.mem_image, hzmod p, sum_choose_mul_pointSeed_ne_zero_iff t (f p) (hinj p) p₀]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, (heq p a b).mp h⟩,
    fun ⟨⟨a, b⟩, hab, h⟩ ↦ ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2,
      (heq p a b).mpr h⟩⟩

private lemma diag_shift_inj (t : ℕ) (p₀ : Fin 2 → ℤ) :
    Function.Injective
      (fun ab : ℕ × ℕ ↦ p₀ + ![(t : ℤ) - 2 * (ab.1 : ℤ), (t : ℤ) - 2 * (ab.2 : ℤ)]) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; rw [vec2_eq_iff] at h
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; ext <;> omega

/-- Support of the constant-modulus-`2` diagonal-Neumann evolution of `pointSeed p₀` at step `t`. -/
theorem support_modLaplacianEvol_diagNeumann_two_pointSeed (p₀ : Fin 2 → ℤ) (t : ℕ) :
    Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed p₀) t) =
      (((oddBinomSet t ×ˢ oddBinomSet t).image
          fun ab : ℕ × ℕ ↦ p₀ + ![(t : ℤ) - 2 * (ab.1 : ℤ), (t : ℤ) - 2 * (ab.2 : ℤ)]) :
        Set (Fin 2 → ℤ)) :=
  support_two_pointSeed_of_zmod2 diagNeumannStencil p₀ t
    (fun p a b ↦ ![p 0 - (t : ℤ) + 2 * (a : ℤ), p 1 - (t : ℤ) + 2 * (b : ℤ)])
    (fun a b ↦ ![(t : ℤ) - 2 * (a : ℤ), (t : ℤ) - 2 * (b : ℤ)])
    (fun p ↦ stencilLaplacian_diagNeumann_iterate_zmod2 _ t p)
    (fun _ _ _ _ _ h ↦ by
      rw [vec2_eq_iff] at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; omega)
    (fun _ _ _ ↦ by
      rw [vec2_eq_iff, vec2_eq_iff]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)

/-- Support cardinality of the constant-modulus-`2` diagonal-Neumann evolution of `pointSeed p₀`
at time `t` equals `4 ^ t.popcount`. -/
theorem ncard_support_modLaplacianEvol_diagNeumann_two_pointSeed (p₀ : Fin 2 → ℤ) (t : ℕ) :
    (Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed p₀) t)).ncard =
      4 ^ t.popcount := by
  rw [support_modLaplacianEvol_diagNeumann_two_pointSeed, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (diag_shift_inj t p₀), Finset.card_product,
    oddBinomSet_def, Nat.card_filter_odd_choose, ← mul_pow, show (2 * 2 : ℕ) = 4 from rfl]

/-- The `2 ^ (k + 1) × 2 ^ (k + 1)` odd-coordinate Sierpiński grid inside
`intLInfBall 0 (2 ^ (k + 1) - 1)`. -/
def diagSierpinskiGrid (k : ℕ) : Finset (Fin 2 → ℤ) :=
  (intLInfBall 0 (2 ^ (k + 1) - 1)).filter fun p ↦ p 0 % 2 = 1 ∧ p 1 % 2 = 1

/-- Definitional expansion of `diagSierpinskiGrid`. -/
theorem diagSierpinskiGrid_def (k : ℕ) :
    diagSierpinskiGrid k =
      (intLInfBall 0 (2 ^ (k + 1) - 1)).filter fun p ↦ p 0 % 2 = 1 ∧ p 1 % 2 = 1 := by rfl

/-- Membership characterization for `diagSierpinskiGrid k`. -/
@[simp, grind =] theorem mem_diagSierpinskiGrid {k : ℕ} {p : Fin 2 → ℤ} :
    p ∈ diagSierpinskiGrid k ↔
      p ∈ intLInfBall 0 (2 ^ (k + 1) - 1) ∧ Odd (p 0) ∧ Odd (p 1) := by
  rw [diagSierpinskiGrid_def, Finset.mem_filter, Int.odd_iff, Int.odd_iff]

private lemma odd_iff_exists_two_mul_sub (N : ℕ) (hN : 1 ≤ N) (hEven : Even N) (z : ℤ) :
    (z.natAbs ≤ N - 1 ∧ Odd z) ↔ ∃ a < N, z = ((N - 1 : ℕ) : ℤ) - 2 * (a : ℤ) := by
  obtain ⟨M, hM⟩ := hEven; have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  constructor
  · rintro ⟨hle, m, rfl⟩; refine ⟨((M : ℤ) - 1 - m).toNat, by omega, ?_⟩; rw [hcast]; omega
  · rintro ⟨a, ha, rfl⟩; rw [hcast]; exact ⟨by omega, (M : ℤ) - 1 - (a : ℤ), by omega⟩

/-- At step `t = 2 ^ (k + 1) - 1`, the support fills `diagSierpinskiGrid k`. -/
theorem support_modLaplacianEvol_diagNeumann_two_pow_sub_one (k : ℕ) :
    Function.support
        (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) (2 ^ (k + 1) - 1)) =
      (diagSierpinskiGrid k : Set (Fin 2 → ℤ)) := by
  rw [support_modLaplacianEvol_diagNeumann_two_pointSeed, oddBinomSet_two_pow_sub_one (k + 1)]
  ext p
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_range, zero_add,
    mem_diagSierpinskiGrid, vec2_mem_intLInfBall_iff, Pi.zero_apply, zero_sub, Int.natAbs_neg]
  have hN : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have h0 := odd_iff_exists_two_mul_sub (2 ^ (k + 1)) hN ⟨2 ^ k, by rw [pow_succ', two_mul]⟩ (p 0)
  have h1 := odd_iff_exists_two_mul_sub (2 ^ (k + 1)) hN ⟨2 ^ k, by rw [pow_succ', two_mul]⟩ (p 1)
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
    rw [vec2_eq_iff] at hEq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hEq
    exact ⟨⟨(h0.mpr ⟨a, ha, hEq.1.symm⟩).1, (h1.mpr ⟨b, hb, hEq.2.symm⟩).1⟩,
      (h0.mpr ⟨a, ha, hEq.1.symm⟩).2, (h1.mpr ⟨b, hb, hEq.2.symm⟩).2⟩
  · rintro ⟨⟨hb0, hb1⟩, ho0, ho1⟩
    obtain ⟨a, ha, haEq⟩ := h0.mp ⟨hb0, ho0⟩; obtain ⟨b, hb, hbEq⟩ := h1.mp ⟨hb1, ho1⟩
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rw [vec2_eq_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨haEq.symm, hbEq.symm⟩

/-- Support cardinality at `t = 2 ^ (k + 1) - 1` is `4 ^ (k + 1)`. -/
theorem ncard_support_modLaplacianEvol_diagNeumann_two_pow_sub_one (k : ℕ) :
    (Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0)
        (2 ^ (k + 1) - 1))).ncard = 4 ^ (k + 1) := by
  rw [ncard_support_modLaplacianEvol_diagNeumann_two_pointSeed, Nat.popcount_two_pow_sub_one]

private lemma support_diagNeumann_pointSeed_subset (R t : ℕ) :
    Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) t) ⊆
      (intLInfBall (0 : Fin 2 → ℤ) (R + t) : Set (Fin 2 → ℤ)) :=
  support_modLaplacianEvol_subset_intLInfBall diagNeumannStencil
    diagNeumannStencil_subset_intLInfBall (fun _ ↦ 2) R (pointSeed 0)
    (by rw [support_pointSeed]; intro p hp; rw [Set.mem_singleton_iff] at hp
        subst hp; exact Finset.mem_coe.mpr (self_mem_intLInfBall 0 R)) t

/-- The box occupancy density on `intLInfBall 0 (2 ^ (k + 1) - 1)` at `t = 2 ^ (k + 1) - 1`
strictly exceeds `1 / 4`. -/
theorem one_fourth_lt_boxOccupancyDensity_diagNeumann_two_pow_sub_one (k : ℕ) :
    (1 / 4 : ℚ) < boxOccupancyDensity
        (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) (2 ^ (k + 1) - 1))
        0 (2 ^ (k + 1) - 1) := by
  have hsub : Function.support
      (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) (2 ^ (k + 1) - 1)) ⊆
      (intLInfBall (0 : Fin 2 → ℤ) (2 ^ (k + 1) - 1) : Set (Fin 2 → ℤ)) := by
    simpa using support_diagNeumann_pointSeed_subset 0 (2 ^ (k + 1) - 1)
  rw [boxOccupancyDensity_eq_ncard_div_of_support_subset hsub,
    ncard_support_modLaplacianEvol_diagNeumann_two_pow_sub_one]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have h4 : 4 ≤ 2 ^ (k + 2) := by
    calc 4 = 2 ^ 2 * 1 := by decide
      _ ≤ 2 ^ 2 * 2 ^ k := Nat.mul_le_mul_left 4 (Nat.one_le_pow k 2 (by decide))
      _ = 2 ^ (k + 2) := by rw [← pow_add, add_comm]
  rw [show 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 2) - 1 by rw [pow_succ' 2 (k + 1)]; omega]
  have hge : 1 ≤ 2 ^ (k + 2) - 1 := by omega
  have hpos : (0 : ℚ) < ((2 ^ (k + 2) - 1 : ℕ) : ℚ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by decide : (0 : ℚ) < 4) hpos, one_mul, mul_comm _ (4 : ℚ)]
  have hsq : (2 ^ (k + 2) - 1) ^ 2 < (2 ^ (k + 2)) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  rw [← show 4 * 4 ^ (k + 1) = (2 ^ (k + 2)) ^ 2 by
    rw [← pow_succ', show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm 2 (k + 2), pow_mul]] at hsq
  exact_mod_cast hsq

/-- For any fixed radius offset `R`, the box occupancy density on
`intLInfBall 0 (R + (2 ^ (k + 1) - 1))` at `t = 2 ^ (k + 1) - 1` converges to `1 / 4` as
`k → ∞`. -/
theorem tendsto_boxOccupancyDensity_diagNeumann_two_pow_sub_one (R : ℕ) :
    Tendsto (fun k : ℕ ↦ boxOccupancyDensity
      (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) (2 ^ (k + 1) - 1))
      0 (R + (2 ^ (k + 1) - 1))) atTop (𝓝 (1 / 4 : ℚ)) := by
  let c : ℚ := 2 * (R : ℚ) - 1; let M : ℚ := 2 * |c| + c ^ 2
  have hbound : ∀ k : ℕ, |boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2)
      (pointSeed 0) (2 ^ (k + 1) - 1)) 0 (R + (2 ^ (k + 1) - 1)) - 1 / 4| ≤
      M * (1 / 2 : ℚ) ^ k := by
    intro k
    rw [boxOccupancyDensity_eq_ncard_div_of_support_subset
        (support_diagNeumann_pointSeed_subset R (2 ^ (k + 1) - 1)),
      ncard_support_modLaplacianEvol_diagNeumann_two_pow_sub_one]
    have hpow1 : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ']; exact Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))
    let D : ℕ := 2 * (R + (2 ^ (k + 1) - 1)) + 1
    have hD_ge : 2 ^ (k + 1) ≤ D := by dsimp [D]; omega
    have h1 : 1 ≤ 2 * R + 2 ^ (k + 2) := by
      have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow (k + 2) 2 (by decide); omega
    have hD_cast : (D : ℚ) = (2 : ℚ) ^ (k + 2) + c := by
      rw [show D = 2 * R + 2 ^ (k + 2) - 1 by dsimp [D]; rw [pow_succ' 2 (k + 1)]; omega,
        Nat.cast_sub h1]; dsimp [c]; push_cast; ring
    have hD_pos : (0 : ℚ) < (D : ℚ) := by
      have : 0 < D := lt_of_lt_of_le (by omega) hD_ge; exact_mod_cast this
    have hdiff : ((4 ^ (k + 1) : ℕ) : ℚ) / (D : ℚ) ^ 2 - 1 / 4 =
        (-(2 * c * (2 : ℚ) ^ (k + 2) + c ^ 2)) / (4 * (D : ℚ) ^ 2) := by
      have h4pow : (4 : ℚ) ^ (k + 1) * 4 = ((2 : ℚ) ^ (k + 2)) ^ 2 := by
        rw [mul_comm, ← pow_succ', show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul,
          mul_comm 2 (k + 2), pow_mul]
      push_cast; field_simp; rw [hD_cast, h4pow]; ring
    have h2D : (2 : ℚ) ^ (k + 2) ≤ 2 * (D : ℚ) := by
      rw [pow_succ']; linarith [show (2 : ℚ) ^ (k + 1) ≤ (D : ℚ) by exact_mod_cast hD_ge]
    have hden_ge : ((2 : ℚ) ^ (k + 2)) ^ 2 ≤ 4 * (D : ℚ) ^ 2 := by
      calc ((2 : ℚ) ^ (k + 2)) ^ 2 ≤ (2 * (D : ℚ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2D 2
        _ = 4 * (D : ℚ) ^ 2 := by ring
    have hnum_abs : |-(2 * c * (2 : ℚ) ^ (k + 2) + c ^ 2)| ≤ M * (2 : ℚ) ^ (k + 2) := by
      rw [abs_neg]; calc |2 * c * (2 : ℚ) ^ (k + 2) + c ^ 2|
          ≤ |2 * c * (2 : ℚ) ^ (k + 2)| + |c ^ 2| := abs_add_le _ _
        _ = 2 * |c| * (2 : ℚ) ^ (k + 2) + c ^ 2 := by
            rw [abs_mul, abs_mul, abs_two,
              abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ (k + 2)), abs_sq]
        _ ≤ 2 * |c| * (2 : ℚ) ^ (k + 2) + c ^ 2 * (2 : ℚ) ^ (k + 2) := by
            gcongr; exact le_mul_of_one_le_right (sq_nonneg c) (one_le_pow₀ (by norm_num))
        _ = M * (2 : ℚ) ^ (k + 2) := by dsimp [M]; ring
    have hpow2_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 2) := by positivity
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 4 * (D : ℚ) ^ 2)]
    calc |-(2 * c * (2 : ℚ) ^ (k + 2) + c ^ 2)| / (4 * (D : ℚ) ^ 2)
        ≤ (M * (2 : ℚ) ^ (k + 2)) / ((2 : ℚ) ^ (k + 2)) ^ 2 := by gcongr
      _ = M * (1 / 2 : ℚ) ^ (k + 2) := by
          rw [sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ hpow2_pos.ne', one_div, inv_pow,
            div_eq_mul_inv]
      _ ≤ M * (1 / 2 : ℚ) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by dsimp [M]; positivity)
  have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℚ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hhi : Tendsto (fun k : ℕ ↦ M * (1 / 2 : ℚ) ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using hpow0.const_mul M
  have hlo : Tendsto (fun k : ℕ ↦ -(M * (1 / 2 : ℚ) ^ k)) atTop (𝓝 0) := by
    simpa [neg_zero] using hhi.neg
  simpa [sub_add_cancel] using (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun k ↦ (abs_le.mp (hbound k)).1) (fun k ↦ (abs_le.mp (hbound k)).2)).add_const (1 / 4 : ℚ)

/-- Strict local maximization of box occupancy density on `t ∈ [2 ^ k, 2 ^ (k + 1)]` at
`t = 2 ^ (k + 1) - 1`. -/
theorem boxOccupancyDensity_diagNeumann_lt_two_pow_sub_one (R k : ℕ) {t : ℕ}
    (ht : t ∈ Set.Icc (2 ^ k) (2 ^ (k + 1))) (hne : t ≠ 2 ^ (k + 1) - 1) :
    boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0) t)
        0 (R + t) <
      boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (pointSeed 0)
        (2 ^ (k + 1) - 1)) 0 (R + (2 ^ (k + 1) - 1)) := by
  rw [boxOccupancyDensity_eq_ncard_div_of_support_subset (support_diagNeumann_pointSeed_subset R t),
    boxOccupancyDensity_eq_ncard_div_of_support_subset
      (support_diagNeumann_pointSeed_subset R (2 ^ (k + 1) - 1)),
    ncard_support_modLaplacianEvol_diagNeumann_two_pointSeed,
    ncard_support_modLaplacianEvol_diagNeumann_two_pow_sub_one,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [Nat.popcount_two_pow, pow_one]
    have h4 : 4 ≤ 4 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ k + 1)
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)) (Nat.mul_le_mul_right _ h4)
  · have hpow_le : 4 ^ t.popcount ≤ 4 ^ k :=
      Nat.pow_le_pow_right (by decide) (popcount_le_of_lt_two_pow hlt hne)
    have hbase : 2 * (R + (2 ^ (k + 1) - 1)) + 1 < 2 * (2 * (R + t) + 1) := by
      have ht_ge : 2 ^ k ≤ t := ht.1; have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ']; omega
    have hsq : (2 * (R + (2 ^ (k + 1) - 1)) + 1) ^ 2 < 4 * (2 * (R + t) + 1) ^ 2 := by
      calc (2 * (R + (2 ^ (k + 1) - 1)) + 1) ^ 2
          < (2 * (2 * (R + t) + 1)) ^ 2 := Nat.pow_lt_pow_left hbase (by decide)
        _ = 4 * (2 * (R + t) + 1) ^ 2 := by ring
    calc 4 ^ t.popcount * (2 * (R + (2 ^ (k + 1) - 1)) + 1) ^ 2
        ≤ 4 ^ k * (2 * (R + (2 ^ (k + 1) - 1)) + 1) ^ 2 := Nat.mul_le_mul_right _ hpow_le
      _ < 4 ^ k * (4 * (2 * (R + t) + 1) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hsq (Nat.pow_pos (by decide))
      _ = 4 ^ (k + 1) * (2 * (R + t) + 1) ^ 2 := by rw [pow_succ' 4 k]; ring

end DiagNeumannSierpinski

/-! ### 3. `45°`-shear intertwining and von Neumann binomial iterates -/

section VonNeumannShear

/-- The `45°` lattice shear `(x, y) ↦ (x + y, x - y)` as `(Fin 2 → ℤ) →+ (Fin 2 → ℤ)`. -/
def shear45 : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun p := ![p 0 + p 1, p 0 - p 1]
  map_zero' := by rw [vec2_eq_iff]; simp
  map_add' p q := by rw [vec2_eq_iff]; simp; constructor <;> ring

/-- Evaluation of `shear45`. -/
@[simp, grind =] theorem shear45_apply (p : Fin 2 → ℤ) :
    shear45 p = ![p 0 + p 1, p 0 - p 1] := by rfl

/-- `shear45` is injective on `Fin 2 → ℤ`. -/
theorem shear45_injective : Function.Injective shear45 := by
  intro p q h; rw [vec2_eq_iff] at h ⊢
  simp only [shear45_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; omega

/-- Range characterization of `shear45`: `q ∈ Set.range shear45 ↔ q 0 ≡ q 1 [ZMOD 2]`. -/
theorem mem_range_shear45_iff (q : Fin 2 → ℤ) : q ∈ Set.range shear45 ↔ q 0 ≡ q 1 [ZMOD 2] := by
  constructor
  · rintro ⟨p, rfl⟩; rw [Int.modEq_iff_dvd]; refine ⟨-p 1, ?_⟩
    simp only [shear45_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · intro h; rw [Int.modEq_iff_dvd] at h; obtain ⟨k, hk⟩ := h; refine ⟨![q 1 - k, -k], ?_⟩
    rw [vec2_eq_iff]; simp only [shear45_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

/-- `shear45` maps `vonNeumannStencil` onto `diagNeumannStencil`. -/
theorem image_shear45_vonNeumannStencil : vonNeumannStencil.image shear45 = diagNeumannStencil := by
  ext v; rw [Finset.mem_image, mem_diagNeumannStencil]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_vonNeumannStencil] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> first
      | exact ⟨![1, 0], by decide, by decide⟩ | exact ⟨![0, 1], by decide, by decide⟩
      | exact ⟨![0, -1], by decide, by decide⟩ | exact ⟨![-1, 0], by decide, by decide⟩

/-- Intertwining of `stencilLaplacian vonNeumannStencil` and `stencilLaplacian diagNeumannStencil`
under `shear45`. -/
theorem stencilLaplacian_vonNeumann_comp_shear45 {A : Type*} [AddCommGroup A]
    (ν : (Fin 2 → ℤ) → A) (t : ℕ) (p : Fin 2 → ℤ) :
    ((stencilLaplacian vonNeumannStencil)^[t] (ν ∘ shear45)) p =
      ((stencilLaplacian diagNeumannStencil)^[t] ν) (shear45 p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (stencilLaplacian vonNeumannStencil)^[t] (ν ∘ shear45) =
        ((stencilLaplacian diagNeumannStencil)^[t] ν) ∘ shear45 := funext ih
    rw [hfun, stencilLaplacian_def, stencilLaplacian_def, ← image_shear45_vonNeumannStencil,
      Finset.sum_image (fun x _ y _ h ↦ shear45_injective h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [map_add]

/-- Binomial expansion for iterates of `stencilLaplacian vonNeumannStencil` over any `2`-torsion
additive commutative group `A`. -/
theorem stencilLaplacian_vonNeumann_iterate_of_two_torsion {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) (ν₀ : (Fin 2 → ℤ) → A) (t : ℕ) (p : Fin 2 → ℤ) :
    ((stencilLaplacian vonNeumannStencil)^[t] ν₀) p =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a * t.choose b) •
          ν₀ ![p 0 - (t : ℤ) + (a : ℤ) + (b : ℤ), p 1 + (a : ℤ) - (b : ℤ)] := by
  classical
  let νtilde : (Fin 2 → ℤ) → A := fun q ↦ if h : q ∈ Set.range shear45 then ν₀ h.choose else 0
  have hcomp : νtilde ∘ shear45 = ν₀ := by
    funext q; have hq : shear45 q ∈ Set.range shear45 := ⟨q, rfl⟩
    simp only [Function.comp_apply, νtilde, hq, ↓reduceDIte]
    exact congrArg ν₀ (shear45_injective hq.choose_spec)
  nth_rw 1 [← hcomp]
  rw [stencilLaplacian_vonNeumann_comp_shear45,
    stencilLaplacian_diagNeumann_iterate_of_two_torsion h2]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hpt : ![shear45 p 0 - (t : ℤ) + 2 * (a : ℤ), shear45 p 1 - (t : ℤ) + 2 * (b : ℤ)] =
      shear45 ![p 0 - (t : ℤ) + (a : ℤ) + (b : ℤ), p 1 + (a : ℤ) - (b : ℤ)] := by
    rw [vec2_eq_iff]; simp only [shear45_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  rw [hpt]; exact congrArg ((t.choose a * t.choose b) • ·) (congrFun hcomp _)

/-- Specialization of `stencilLaplacian_vonNeumann_iterate_of_two_torsion` to `ZMod 2`. -/
theorem stencilLaplacian_vonNeumann_iterate_zmod2 (ν₀ : (Fin 2 → ℤ) → ZMod 2) (t : ℕ)
    (p : Fin 2 → ℤ) :
    ((stencilLaplacian vonNeumannStencil)^[t] ν₀) p =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
        (t.choose a : ZMod 2) * (t.choose b : ZMod 2) *
          ν₀ ![p 0 - (t : ℤ) + (a : ℤ) + (b : ℤ), p 1 + (a : ℤ) - (b : ℤ)] := by
  rw [stencilLaplacian_vonNeumann_iterate_of_two_torsion zmod2_add_self ν₀ t p]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma vn_shift_inj (t : ℕ) (p₀ : Fin 2 → ℤ) :
    Function.Injective
      (fun ab : ℕ × ℕ ↦ p₀ + ![(t : ℤ) - (ab.1 : ℤ) - (ab.2 : ℤ), (ab.2 : ℤ) - (ab.1 : ℤ)]) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; rw [vec2_eq_iff] at h
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; ext <;> omega

/-- Support cardinality of the constant-modulus-`2` von Neumann evolution of `pointSeed p₀`
at time `t` equals `4 ^ t.popcount`. -/
theorem ncard_support_modLaplacianEvol_vonNeumann_two_pointSeed (p₀ : Fin 2 → ℤ) (t : ℕ) :
    (Function.support (modLaplacianEvol vonNeumannStencil (fun _ ↦ 2) (pointSeed p₀) t)).ncard =
      4 ^ t.popcount := by
  have hsupp := support_two_pointSeed_of_zmod2 vonNeumannStencil p₀ t
    (fun p a b ↦ ![p 0 - (t : ℤ) + (a : ℤ) + (b : ℤ), p 1 + (a : ℤ) - (b : ℤ)])
    (fun a b ↦ ![(t : ℤ) - (a : ℤ) - (b : ℤ), (b : ℤ) - (a : ℤ)])
    (fun p ↦ stencilLaplacian_vonNeumann_iterate_zmod2 _ t p)
    (fun _ _ _ _ _ h ↦ by
      rw [vec2_eq_iff] at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; omega)
    (fun _ _ _ ↦ by
      rw [vec2_eq_iff, vec2_eq_iff]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  rw [hsupp, Set.ncard_coe_finset, Finset.card_image_of_injective _ (vn_shift_inj t p₀),
    Finset.card_product, oddBinomSet_def, Nat.card_filter_odd_choose, ← mul_pow,
    show (2 * 2 : ℕ) = 4 from rfl]

end VonNeumannShear

/-! ### 4. `2 ^ r`-step duplication, general `t = 2 ^ r * k` spread-of-seeds, and box density -/

section SpreadOfSeeds

/-- General `2 ^ r`-step scale-duplication formula for constant-modulus-`2` diagonal-Neumann
evolution on `ℤ²`. -/
theorem modLaplacianEvol_diagNeumann_two_pow (ν₀ : (Fin 2 → ℤ) → ℤ) (r : ℕ) (p : Fin 2 → ℤ) :
    modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r) p =
      modReduce 2 (∑ u ∈ diagNeumannStencil, ν₀ (p + (2 ^ r : ℕ) • u)) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  rw [modLaplacianEvol_const_eq_zmod_val_of_pos diagNeumannStencil (by decide) ν₀ h1 p,
    stencilLaplacian_pow_two_iterate_zmod2_of_even diagNeumannStencil
      (by rw [card_diagNeumannStencil]; exact ⟨2, rfl⟩) r,
    modReduce_eq_zmod_val (by decide)]
  congr 1; simp [Int.cast_sum]

private lemma diagNeumann_scale_inj (r : ℕ) :
    Function.Injective (fun u : Fin 2 → ℤ ↦ (2 ^ r : ℕ) • u) := by
  intro u v h; rw [vec2_eq_iff] at h ⊢
  have hpow : (0 : ℤ) < (2 ^ r : ℕ) := by positivity
  simp only [Pi.smul_apply, nsmul_eq_mul] at h
  exact ⟨mul_left_cancel₀ hpow.ne' h.1, mul_left_cancel₀ hpow.ne' h.2⟩

private lemma two_pow_add_one_le_intLInfDist_diagNeumann {r : ℕ} {t₁ t₂ : Fin 2 → ℤ}
    (ht₁ : t₁ ∈ diagNeumannStencil.image fun u ↦ (2 ^ r : ℕ) • u)
    (ht₂ : t₂ ∈ diagNeumannStencil.image fun u ↦ (2 ^ r : ℕ) • u) (hne : t₁ ≠ t₂) :
    2 ^ (r + 1) ≤ intLInfDist t₁ t₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ht₁
  obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp ht₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
  have hu_dist : 2 ≤ intLInfDist u₁ u₂ := by
    rw [mem_diagNeumannStencil] at hu₁ hu₂
    rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hu_ne
    all_goals
      rw [intLInfDist_def]
      first
      | exact le_trans (by decide) (natAbs_le_intLInfNorm _ (0 : Fin 2))
      | exact le_trans (by decide) (natAbs_le_intLInfNorm _ (1 : Fin 2))
  rw [intLInfDist_def] at hu_dist ⊢
  obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (by decide : 0 < 2) (u₁ - u₂)
  rw [← hi] at hu_dist
  have hsc : (((2 ^ r : ℕ) • u₁ - (2 ^ r : ℕ) • u₂) i).natAbs = 2 ^ r * (u₁ i - u₂ i).natAbs := by
    rw [show ((2 ^ r : ℕ) • u₁ - (2 ^ r : ℕ) • u₂) i = ((2 ^ r : ℕ) : ℤ) * (u₁ i - u₂ i) by
      simp [mul_sub], Int.natAbs_mul]; simp
  have hmul : 2 ^ (r + 1) ≤ (((2 ^ r : ℕ) • u₁ - (2 ^ r : ℕ) • u₂) i).natAbs := by
    rw [hsc, pow_succ', Nat.mul_comm 2 (2 ^ r)]; exact Nat.mul_le_mul_left (2 ^ r) hu_dist
  exact hmul.trans (natAbs_le_intLInfNorm _ i)

private lemma sum_zmod2_eq_one_iff_of_pairwiseDisjoint {T S₀ : Finset (Fin 2 → ℤ)}
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdisj : (T : Set (Fin 2 → ℤ)).PairwiseDisjoint fun t ↦ translateFinset t S₀)
    (p : Fin 2 → ℤ) : (∑ t ∈ T, (ν₀ (p - t) : ZMod 2)) ≠ 0 ↔ p ∈ translatedClusters T S₀ := by
  rw [mem_translatedClusters]
  have hmem : ∀ t : Fin 2 → ℤ, (ν₀ (p - t) : ZMod 2) ≠ 0 ↔ p ∈ translateFinset t S₀ := fun t ↦ by
    rw [mem_translateFinset, ← Finset.mem_coe, ← hsupp, Function.mem_support]
    rcases hν₀ (p - t) with h | h <;> simp [h]
  by_cases hex : ∃ t ∈ T, p ∈ translateFinset t S₀
  · obtain ⟨t₀, ht₀, hp₀⟩ := hex
    have hsingle : ∑ t ∈ T, (ν₀ (p - t) : ZMod 2) = (ν₀ (p - t₀) : ZMod 2) := by
      refine Finset.sum_eq_single t₀ (fun t ht hne ↦ ?_) (fun hnot ↦ absurd ht₀ hnot)
      by_contra hnz; exact Finset.disjoint_left.mp (hdisj ht₀ ht hne.symm) hp₀ ((hmem t).mp hnz)
    rw [hsingle, hmem t₀]; exact iff_of_true hp₀ ⟨t₀, ht₀, mem_translateFinset.mp hp₀⟩
  · have hzero : ∑ t ∈ T, (ν₀ (p - t) : ZMod 2) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by by_contra hnz; exact hex ⟨t, ht, (hmem t).mp hnz⟩
    rw [hzero]
    exact iff_of_false (by simp) fun ⟨t, ht, hpt⟩ ↦ hex ⟨t, ht, mem_translateFinset.mpr hpt⟩

/-- At `t = 2 ^ r`, if `ν₀` is binary and supported on `S₀` of `ℓ_∞`-diameter `D < 2 ^ (r + 1)`,
then the support is `translatedClusters (diagNeumannStencil.image ((2 ^ r) • ·)) S₀`. -/
theorem support_modLaplacianEvol_diagNeumann_two_pow_eq_translatedClusters {r D : ℕ}
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1)) :
    Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r)) =
      (translatedClusters (diagNeumannStencil.image fun u ↦ (2 ^ r : ℕ) • u) S₀ :
        Set (Fin 2 → ℤ)) := by
  let T : Finset (Fin 2 → ℤ) := diagNeumannStencil.image fun u ↦ (2 ^ r : ℕ) • u
  have hdisj := pairwiseDisjoint_translateFinset (T := T) hdiam
    (fun t₁ ht₁ t₂ ht₂ hne ↦ two_pow_add_one_le_intLInfDist_diagNeumann ht₁ ht₂ hne) hD
  ext p
  rw [Function.mem_support, modLaplacianEvol_diagNeumann_two_pow, modReduce_eq_zmod_val (by decide),
    Nat.cast_ne_zero, ZMod.val_ne_zero, Finset.mem_coe]
  have hT_eq : T = diagNeumannStencil.image fun u ↦ -((2 ^ r : ℕ) • u) := by
    ext t; simp only [T, Finset.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨-u, neg_mem_diagNeumannStencil u hu, by simpa using h⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨-u, neg_mem_diagNeumannStencil u hu, by simpa using h⟩⟩
  rw [show ((∑ u ∈ diagNeumannStencil, ν₀ (p + (2 ^ r : ℕ) • u) : ℤ) : ZMod 2) =
      ∑ t ∈ T, (ν₀ (p - t) : ZMod 2) by
    rw [Int.cast_sum, hT_eq,
      Finset.sum_image (fun x _ y _ h ↦ diagNeumann_scale_inj r (neg_inj.mp h))]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [sub_neg_eq_add]]
  exact sum_zmod2_eq_one_iff_of_pairwiseDisjoint hν₀ hsupp hdisj p

/-- Under `D < 2 ^ (r + 1)`, the support cardinality at `t = 2 ^ r` equals `4 * S₀.card`. -/
theorem ncard_support_modLaplacianEvol_diagNeumann_two_pow {r D : ℕ}
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1)) :
    (Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r))).ncard =
      4 * S₀.card := by
  rw [support_modLaplacianEvol_diagNeumann_two_pow_eq_translatedClusters hν₀ hsupp hdiam hD,
    Set.ncard_coe_finset,
    card_translatedClusters_eq_mul hdiam
      (fun t₁ ht₁ t₂ ht₂ hne ↦ two_pow_add_one_le_intLInfDist_diagNeumann ht₁ ht₂ hne) hD,
    Finset.card_image_of_injective _ (diagNeumann_scale_inj r), card_diagNeumannStencil]

/-- Translation center `(2 ^ r * k - 2 ^ (r + 1) * a', 2 ^ r * k - 2 ^ (r + 1) * b')` in the
general `t = 2 ^ r * k` spread-of-seeds decomposition. -/
def dyadicSpreadCenter (r k a' b' : ℕ) : Fin 2 → ℤ :=
  ![((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * a', ((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * b']

/-- Definitional expansion of `dyadicSpreadCenter`. -/
theorem dyadicSpreadCenter_def (r k a' b' : ℕ) :
    dyadicSpreadCenter r k a' b' =
      ![((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * a',
        ((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * b'] := by rfl

/-- Evaluation of `dyadicSpreadCenter`. -/
@[simp, grind =] theorem dyadicSpreadCenter_apply (r k a' b' : ℕ) :
    dyadicSpreadCenter r k a' b' =
      ![((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * a',
        ((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * b'] := by rfl

private lemma dyadicSpreadCenter_injective (r k : ℕ) :
    Function.Injective (fun ab : ℕ × ℕ ↦ dyadicSpreadCenter r k ab.1 ab.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; rw [vec2_eq_iff] at h
  simp only [dyadicSpreadCenter_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hpow : (0 : ℤ) < (2 ^ (r + 1) : ℤ) := by positivity
  have h1 : (a₁ : ℤ) = (a₂ : ℤ) :=
    mul_left_cancel₀ hpow.ne' (by linarith [h.1])
  have h2 : (b₁ : ℤ) = (b₂ : ℤ) :=
    mul_left_cancel₀ hpow.ne' (by linarith [h.2])
  exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)

/-- The `Finset` of `4 ^ k.popcount` dyadic spread centers at time `t = 2 ^ r * k`. -/
def dyadicSpreadCenters (r k : ℕ) : Finset (Fin 2 → ℤ) :=
  (oddBinomSet k ×ˢ oddBinomSet k).image fun ab ↦ dyadicSpreadCenter r k ab.1 ab.2

/-- Definitional expansion of `dyadicSpreadCenters`. -/
theorem dyadicSpreadCenters_def (r k : ℕ) :
    dyadicSpreadCenters r k =
      (oddBinomSet k ×ˢ oddBinomSet k).image fun ab ↦ dyadicSpreadCenter r k ab.1 ab.2 := by rfl

/-- Membership characterization for `dyadicSpreadCenters`. -/
@[simp, grind =] theorem mem_dyadicSpreadCenters {r k : ℕ} {t : Fin 2 → ℤ} :
    t ∈ dyadicSpreadCenters r k ↔
      ∃ a' ∈ oddBinomSet k, ∃ b' ∈ oddBinomSet k, t = dyadicSpreadCenter r k a' b' := by
  rw [dyadicSpreadCenters_def, Finset.mem_image]
  exact ⟨fun ⟨⟨a', b'⟩, hab, h⟩ ↦ ⟨a', (Finset.mem_product.mp hab).1,
      b', (Finset.mem_product.mp hab).2, h.symm⟩,
    fun ⟨a', ha', b', hb', h⟩ ↦ ⟨(a', b'), Finset.mem_product.mpr ⟨ha', hb'⟩, h.symm⟩⟩

/-- `dyadicSpreadCenters r k` has cardinality `4 ^ k.popcount`. -/
theorem card_dyadicSpreadCenters (r k : ℕ) : (dyadicSpreadCenters r k).card = 4 ^ k.popcount := by
  rw [dyadicSpreadCenters_def, Finset.card_image_of_injective _ (dyadicSpreadCenter_injective r k),
    Finset.card_product, oddBinomSet_def, Nat.card_filter_odd_choose, ← mul_pow,
    show (2 * 2 : ℕ) = 4 from rfl]

/-- Distinct centers in `dyadicSpreadCenters r k` have `ℓ_∞` separation at least
`2 ^ (r + 1) * 2 ^ padicValNat 2 k`. -/
theorem le_intLInfDist_dyadicSpreadCenters {r k : ℕ} {t₁ t₂ : Fin 2 → ℤ}
    (ht₁ : t₁ ∈ dyadicSpreadCenters r k) (ht₂ : t₂ ∈ dyadicSpreadCenters r k) (hne : t₁ ≠ t₂) :
    2 ^ (r + 1) * 2 ^ padicValNat 2 k ≤ intLInfDist t₁ t₂ := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_dyadicSpreadCenters.mp ht₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_dyadicSpreadCenters.mp ht₂
  let v := padicValNat 2 k
  have hk_eq : 2 ^ v * k.divMaxPow 2 = k := by
    dsimp [v]; rw [Nat.padicValNat_def, Nat.pow_multiplicity_mul_divMaxPow 2 k]
  have hdvd : ∀ a ∈ oddBinomSet k, 2 ^ v ∣ a := fun a ha ↦ by
    rw [mem_oddBinomSet, ← hk_eq, odd_choose_two_pow_mul_iff] at ha; exact ha.1
  have hsep : ∀ x y : ℕ, x ∈ oddBinomSet k → y ∈ oddBinomSet k → x ≠ y →
      2 ^ (r + 1) * 2 ^ v ≤
        ((((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * x) -
          (((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * y)).natAbs :=
    fun x y hx hy hxy ↦ by
      have hdz : (2 ^ v : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
        dvd_sub (Int.natCast_dvd_natCast.mpr (hdvd y hy)) (Int.natCast_dvd_natCast.mpr (hdvd x hx))
      have hle : 2 ^ v ≤ ((y : ℤ) - (x : ℤ)).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr fun h0 ↦ hxy (by omega)) (Int.natCast_dvd.mp hdz)
      rw [show ((((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * x) -
            (((2 ^ r : ℤ) * k) - (2 ^ (r + 1) : ℤ) * y)) =
          ((2 ^ (r + 1) : ℕ) : ℤ) * ((y : ℤ) - (x : ℤ)) by push_cast; ring,
        Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left (2 ^ (r + 1)) hle
  by_cases ha : a₁ = a₂
  · have hb : b₁ ≠ b₂ := fun hb ↦ hne (by rw [ha, hb])
    have h1 : 2 ^ (r + 1) * 2 ^ v ≤
        (dyadicSpreadCenter r k a₁ b₁ 1 - dyadicSpreadCenter r k a₂ b₂ 1).natAbs := by
      simpa [dyadicSpreadCenter_apply] using hsep b₁ b₂ hb₁ hb₂ hb
    exact h1.trans (by
      rw [intLInfDist_def, ← Pi.sub_apply]; exact natAbs_le_intLInfNorm _ (1 : Fin 2))
  · have h0 : 2 ^ (r + 1) * 2 ^ v ≤
        (dyadicSpreadCenter r k a₁ b₁ 0 - dyadicSpreadCenter r k a₂ b₂ 0).natAbs := by
      simpa [dyadicSpreadCenter_apply] using hsep a₁ a₂ ha₁ ha₂ ha
    exact h0.trans (by
      rw [intLInfDist_def, ← Pi.sub_apply]; exact natAbs_le_intLInfNorm _ (0 : Fin 2))

/-- Distinct centers in `dyadicSpreadCenters r k` have `ℓ_∞` separation at least `2 ^ (r + 1)`. -/
theorem two_pow_succ_le_intLInfDist_dyadicSpreadCenters {r k : ℕ} {t₁ t₂ : Fin 2 → ℤ}
    (ht₁ : t₁ ∈ dyadicSpreadCenters r k) (ht₂ : t₂ ∈ dyadicSpreadCenters r k) (hne : t₁ ≠ t₂) :
    2 ^ (r + 1) ≤ intLInfDist t₁ t₂ :=
  le_trans (Nat.le_mul_of_pos_right (2 ^ (r + 1)) (Nat.pow_pos (by decide)))
    (le_intLInfDist_dyadicSpreadCenters ht₁ ht₂ hne)

/-- When `k = 2 ^ m`, `dyadicSpreadCenters r (2 ^ m)` equals
`{![-(2 ^ (r + m)), -(2 ^ (r + m))], ![-(2 ^ (r + m)), 2 ^ (r + m)], ...}`. -/
theorem dyadicSpreadCenters_two_pow (r m : ℕ) :
    dyadicSpreadCenters r (2 ^ m) =
      {![-(2 ^ (r + m) : ℤ), -(2 ^ (r + m) : ℤ)], ![-(2 ^ (r + m) : ℤ), (2 ^ (r + m) : ℤ)],
       ![(2 ^ (r + m) : ℤ), -(2 ^ (r + m) : ℤ)], ![(2 ^ (r + m) : ℤ), (2 ^ (r + m) : ℤ)]} := by
  have hmul : (2 ^ r : ℤ) * (2 ^ m : ℤ) = (2 ^ (r + m) : ℤ) := by rw [← pow_add]
  have hsub : (2 ^ (r + m) : ℤ) - (2 ^ (r + 1) : ℤ) * (2 ^ m : ℤ) =
      -(2 ^ (r + m) : ℤ) := by rw [pow_succ', mul_assoc, hmul]; ring
  ext t; rw [mem_dyadicSpreadCenters, oddBinomSet_two_pow]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [dyadicSpreadCenter_apply, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
        sub_zero, hmul, hsub, true_or, or_true]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨2 ^ m, Or.inr rfl, 2 ^ m, Or.inr rfl, ?_⟩
      rw [vec2_eq_iff]; simp [hmul, hsub]
    · refine ⟨2 ^ m, Or.inr rfl, 0, Or.inl rfl, ?_⟩
      rw [vec2_eq_iff]; simp [hmul, hsub]
    · refine ⟨0, Or.inl rfl, 2 ^ m, Or.inr rfl, ?_⟩
      rw [vec2_eq_iff]; simp [hmul, hsub]
    · refine ⟨0, Or.inl rfl, 0, Or.inl rfl, ?_⟩
      rw [vec2_eq_iff]; simp [hmul]

private lemma sum_choose_two_pow_mul_zmod2 (r k : ℕ) (g : ℕ → ZMod 2) :
    ∑ a ∈ Finset.range (2 ^ r * k + 1), ((2 ^ r * k).choose a : ZMod 2) * g a =
      ∑ a' ∈ oddBinomSet k, g (2 ^ r * a') := by
  have hfilter :
      ∑ a ∈ Finset.range (2 ^ r * k + 1), ((2 ^ r * k).choose a : ZMod 2) * g a =
        ∑ a ∈ oddBinomSet (2 ^ r * k), g a := by
    rw [oddBinomSet_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [zmod2_natCast_eq_ite]; split_ifs <;> simp
  have hinj : Function.Injective (2 ^ r * ·) :=
    mul_right_injective₀ (Nat.pow_pos (by decide : 0 < 2)).ne'
  rw [hfilter, oddBinomSet_two_pow_mul, Finset.sum_image fun x _ y _ h ↦ hinj h]

/-- General spread-of-seeds decomposition at `t = 2 ^ r * k` for any binary configuration supported
on `S₀` of `ℓ_∞`-diameter `D < 2 ^ (r + 1)`. -/
theorem support_modLaplacianEvol_diagNeumann_two_pow_mul_eq_translatedClusters {r D : ℕ}
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1)) (k : ℕ) :
    Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r * k)) =
      (translatedClusters (dyadicSpreadCenters r k) S₀ : Set (Fin 2 → ℤ)) := by
  have hdisj := pairwiseDisjoint_translateFinset (T := dyadicSpreadCenters r k) hdiam
    (fun _ ht₁ _ ht₂ hne ↦ two_pow_succ_le_intLInfDist_dyadicSpreadCenters ht₁ ht₂ hne) hD
  ext p
  have hval := modLaplacianEvol_const_eq_zmod_val diagNeumannStencil (by decide : 0 < 2)
    ν₀ (fun q ↦ by rcases hν₀ q with h | h <;> omega) (2 ^ r * k) p
  rw [Function.mem_support, hval, Nat.cast_ne_zero, ZMod.val_ne_zero, Finset.mem_coe,
    stencilLaplacian_diagNeumann_iterate_zmod2]
  have hfactor : ∀ a ∈ Finset.range (2 ^ r * k + 1),
      ∑ b ∈ Finset.range (2 ^ r * k + 1), ((2 ^ r * k).choose a : ZMod 2) *
          ((2 ^ r * k).choose b : ZMod 2) *
          (ν₀ ![p 0 - ((2 ^ r * k : ℕ) : ℤ) + 2 * (a : ℤ),
                p 1 - ((2 ^ r * k : ℕ) : ℤ) + 2 * (b : ℤ)] : ZMod 2) =
        ((2 ^ r * k).choose a : ZMod 2) * ∑ b ∈ Finset.range (2 ^ r * k + 1),
          ((2 ^ r * k).choose b : ZMod 2) *
            (ν₀ ![p 0 - ((2 ^ r * k : ℕ) : ℤ) + 2 * (a : ℤ),
                  p 1 - ((2 ^ r * k : ℕ) : ℤ) + 2 * (b : ℤ)] : ZMod 2) := fun a _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [Finset.sum_congr rfl hfactor, sum_choose_two_pow_mul_zmod2]
  have hinner : ∀ a' ∈ oddBinomSet k,
      ∑ b ∈ Finset.range (2 ^ r * k + 1), ((2 ^ r * k).choose b : ZMod 2) *
          (ν₀ ![p 0 - ((2 ^ r * k : ℕ) : ℤ) + 2 * ((2 ^ r * a' : ℕ) : ℤ),
                p 1 - ((2 ^ r * k : ℕ) : ℤ) + 2 * (b : ℤ)] : ZMod 2) =
        ∑ b' ∈ oddBinomSet k, (ν₀ (p - dyadicSpreadCenter r k a' b') : ZMod 2) := fun a' _ ↦ by
    rw [sum_choose_two_pow_mul_zmod2]
    refine Finset.sum_congr rfl fun b' _ ↦ congrArg (fun q ↦ (ν₀ q : ZMod 2)) ?_
    rw [vec2_eq_iff]; simp only [dyadicSpreadCenter_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; push_cast; rw [pow_succ]; constructor <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
  have hsum_img :
      ∑ x ∈ oddBinomSet k ×ˢ oddBinomSet k, (ν₀ (p - dyadicSpreadCenter r k x.1 x.2) : ZMod 2) =
        ∑ t ∈ dyadicSpreadCenters r k, (ν₀ (p - t) : ZMod 2) := by
    rw [dyadicSpreadCenters_def,
      Finset.sum_image (fun x _ y _ h ↦ dyadicSpreadCenter_injective r k h)]
  rw [hsum_img]; exact sum_zmod2_eq_one_iff_of_pairwiseDisjoint hν₀ hsupp hdisj p

/-- Support cardinality at `t = 2 ^ r * k` equals `4 ^ k.popcount * S₀.card` whenever
`D < 2 ^ (r + 1)`. -/
theorem ncard_support_modLaplacianEvol_diagNeumann_two_pow_mul {r D : ℕ}
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1)) (k : ℕ) :
    (Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r * k))).ncard =
      4 ^ k.popcount * S₀.card := by
  rw [support_modLaplacianEvol_diagNeumann_two_pow_mul_eq_translatedClusters hν₀ hsupp hdiam hD k,
    Set.ncard_coe_finset,
    card_translatedClusters_eq_mul hdiam
      (fun _ ht₁ _ ht₂ hne ↦ two_pow_succ_le_intLInfDist_dyadicSpreadCenters ht₁ ht₂ hne) hD,
    card_dyadicSpreadCenters]

private lemma two_le_card_dyadicSpreadCenters {r k : ℕ} (hk : 1 ≤ k) :
    2 ≤ (dyadicSpreadCenters r k).card := by
  rw [card_dyadicSpreadCenters]; exact le_trans (by decide : 2 ≤ 4 ^ 1)
    (Nat.pow_le_pow_right (by decide) (Nat.popcount_pos_iff.mpr hk))

private lemma two_pow_mul_finset_eq {r D k : ℕ} {ν₀ : (Fin 2 → ℤ) → ℤ}
    (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1) {S₀ : Finset (Fin 2 → ℤ)}
    (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1))
    {P : Finset (Fin 2 → ℤ)} (hP : (P : Set (Fin 2 → ℤ)) =
      Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r * k))) :
    P = translatedClusters (dyadicSpreadCenters r k) S₀ := Finset.coe_injective (by
  rw [hP]; exact support_modLaplacianEvol_diagNeumann_two_pow_mul_eq_translatedClusters
    hν₀ hsupp hdiam hD k)

/-- Lower bound on `bridgingGap (intStarGraph 2)` of the `t = 2 ^ r * k` support. -/
theorem le_bridgingGap_intStarGraph_diagNeumann_two_pow_mul {r D k : ℕ} (hk : 1 ≤ k)
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hS₀ : S₀.Nonempty)
    (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1))
    {P : Finset (Fin 2 → ℤ)} (hP : (P : Set (Fin 2 → ℤ)) =
      Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r * k))) :
    2 ^ (r + 1) * 2 ^ padicValNat 2 k - D - 1 ≤
      bridgingGap (intStarGraph 2) (connected_intStarGraph 2) P := by
  rw [two_pow_mul_finset_eq hν₀ hsupp hdiam hD hP]
  exact le_bridgingGap_intStarGraph_translatedClusters hS₀ (two_le_card_dyadicSpreadCenters hk)
    hdiam (fun _ ht₁ _ ht₂ hne ↦ le_intLInfDist_dyadicSpreadCenters ht₁ ht₂ hne)
    (lt_of_lt_of_le hD (Nat.le_mul_of_pos_right (2 ^ (r + 1)) (Nat.pow_pos (by decide))))

/-- Lower bound on `bridgingGap (SimpleGraph.intLatticeGraph 2)` of the `t = 2 ^ r * k` support. -/
theorem le_bridgingGap_intLatticeGraph_diagNeumann_two_pow_mul {r D k : ℕ} (hk : 1 ≤ k)
    {ν₀ : (Fin 2 → ℤ) → ℤ} (hν₀ : ∀ q, ν₀ q = 0 ∨ ν₀ q = 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hS₀ : S₀.Nonempty)
    (hsupp : Function.support ν₀ = (S₀ : Set (Fin 2 → ℤ)))
    (hdiam : ∀ x ∈ S₀, ∀ y ∈ S₀, intLInfDist x y ≤ D) (hD : D < 2 ^ (r + 1))
    {P : Finset (Fin 2 → ℤ)} (hP : (P : Set (Fin 2 → ℤ)) =
      Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r * k))) :
    2 ^ (r + 1) * 2 ^ padicValNat 2 k - D - 1 ≤
      bridgingGap (SimpleGraph.intLatticeGraph 2) (SimpleGraph.connected_intLatticeGraph 2) P := by
  rw [two_pow_mul_finset_eq hν₀ hsupp hdiam hD hP]
  exact le_bridgingGap_intLatticeGraph_translatedClusters hS₀ (two_le_card_dyadicSpreadCenters hk)
    hdiam (fun _ ht₁ _ ht₂ hne ↦ le_intLInfDist_dyadicSpreadCenters ht₁ ht₂ hne)
    (lt_of_lt_of_le hD (Nat.le_mul_of_pos_right (2 ^ (r + 1)) (Nat.pow_pos (by decide))))

/-- At `t = 2 ^ r`, any seed supported inside `intLInfBall 0 R` satisfies
`boxOccupancyDensity ... 0 (R + 2 ^ r) ≤ (4 * (2 * R + 1) ^ 2) / (2 * (R + 2 ^ r) + 1) ^ 2`. -/
theorem boxOccupancyDensity_diagNeumann_two_pow_le (R r : ℕ) {ν₀ : (Fin 2 → ℤ) → ℤ}
    (hν₀ : Function.support ν₀ ⊆ (intLInfBall (0 : Fin 2 → ℤ) R : Set (Fin 2 → ℤ))) :
    boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r))
        0 (R + 2 ^ r) ≤
      (4 * ((2 * R + 1 : ℕ) : ℚ) ^ 2) / (((2 * (R + 2 ^ r) + 1 : ℕ) : ℚ) ^ 2) := by
  let T : Finset (Fin 2 → ℤ) := diagNeumannStencil.image fun u ↦ -((2 ^ r : ℕ) • u)
  let C : Finset (Fin 2 → ℤ) := translatedClusters T (intLInfBall 0 R)
  have hsub : Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r)) ⊆
      (C : Set (Fin 2 → ℤ)) := fun p hp ↦ by
    rw [Function.mem_support, modLaplacianEvol_diagNeumann_two_pow] at hp
    obtain ⟨u, hu, hu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h0 ↦ by
      rw [h0, modReduce_zero] at hp; exact hp rfl
    rw [Finset.mem_coe, mem_translatedClusters]
    exact ⟨-((2 ^ r : ℕ) • u), Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      by simpa [sub_neg_eq_add] using hν₀ (Function.mem_support.mpr hu_nz)⟩
  have hle : (Function.support
      (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r))).ncard ≤
      4 * (2 * R + 1) ^ 2 := by
    have h1 : (Function.support
        (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) ν₀ (2 ^ r))).ncard ≤ C.card := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet C)
    have h2 : C.card ≤ 4 * (2 * R + 1) ^ 2 := by
      calc C.card ≤ ∑ _t ∈ T, (translateFinset _t (intLInfBall 0 R)).card := Finset.card_biUnion_le
        _ = T.card * (intLInfBall (0 : Fin 2 → ℤ) R).card := by simp
        _ ≤ diagNeumannStencil.card * (2 * R + 1) ^ 2 := by
            rw [card_intLInfBall]; exact Nat.mul_le_mul_right _ Finset.card_image_le
        _ = 4 * (2 * R + 1) ^ 2 := by rw [card_diagNeumannStencil]
    exact h1.trans h2
  rw [boxOccupancyDensity_eq_ncard_div_of_support_subset
    (support_modLaplacianEvol_subset_intLInfBall diagNeumannStencil
      diagNeumannStencil_subset_intLInfBall (fun _ ↦ 2) R ν₀ hν₀ (2 ^ r))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hle

/-- Equality holds in `boxOccupancyDensity_diagNeumann_two_pow_le` for `boxSeed R` whenever
`R < 2 ^ r`. -/
theorem boxOccupancyDensity_diagNeumann_boxSeed_two_pow {R r : ℕ} (hRr : R < 2 ^ r) :
    boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (boxSeed R) (2 ^ r))
        0 (R + 2 ^ r) =
      (4 * ((2 * R + 1 : ℕ) : ℚ) ^ 2) / (((2 * (R + 2 ^ r) + 1 : ℕ) : ℚ) ^ 2) := by
  have hdiam : ∀ x ∈ intLInfBall (0 : Fin 2 → ℤ) R, ∀ y ∈ intLInfBall (0 : Fin 2 → ℤ) R,
      intLInfDist x y ≤ 2 * R := fun x hx y hy ↦ by
    calc intLInfDist x y ≤ intLInfDist x 0 + intLInfDist 0 y := intLInfDist_triangle x 0 y
      _ = intLInfDist 0 x + intLInfDist 0 y := by rw [intLInfDist_comm x 0]
      _ ≤ R + R := Nat.add_le_add (mem_intLInfBall.mp hx) (mem_intLInfBall.mp hy)
      _ = 2 * R := by omega
  have hD : 2 * R < 2 ^ (r + 1) := by rw [pow_succ']; omega
  rw [boxOccupancyDensity_eq_ncard_div_of_support_subset
      (support_modLaplacianEvol_subset_intLInfBall diagNeumannStencil
        diagNeumannStencil_subset_intLInfBall (fun _ ↦ 2) R (boxSeed R)
        (by rw [support_boxSeed]) (2 ^ r)),
    ncard_support_modLaplacianEvol_diagNeumann_two_pow (boxSeed_binary R) (support_boxSeed R)
      hdiam hD, card_intLInfBall, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end SpreadOfSeeds

/-! ### 5. Concrete non-vacuity and sharpness checks -/

private example :
    boxOccupancyDensity (fun _ : Fin 2 → ℤ ↦ (1 : ℤ)) 0 1 = 1 ∧
      dyadicSpreadCenters 3 1 = {![-8, -8], ![-8, 8], ![8, -8], ![8, 8]} ∧
      (∀ P : Finset (Fin 2 → ℤ),
        (P : Set (Fin 2 → ℤ)) =
          Function.support (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (boxSeed 1) 8) →
        bridgingGap (intStarGraph 2) (connected_intStarGraph 2) P = 13) ∧
      boxOccupancyDensity (modLaplacianEvol diagNeumannStencil (fun _ ↦ 2) (boxSeed 1) 8)
        0 (1 + 8) = 36 / 19 ^ 2 := by
  have hT : dyadicSpreadCenters 3 1 = {![-8, -8], ![-8, 8], ![8, -8], ![8, 8]} := by
    simpa using dyadicSpreadCenters_two_pow 3 0
  refine ⟨boxOccupancyDensity_const_of_ne_zero (by decide) 0 1, hT, ?_, ?_⟩
  · intro P hP
    have hdiam : ∀ x ∈ intLInfBall (0 : Fin 2 → ℤ) 1, ∀ y ∈ intLInfBall (0 : Fin 2 → ℤ) 1,
        intLInfDist x y ≤ 2 := fun x hx y hy ↦ by
      calc intLInfDist x y ≤ intLInfDist x 0 + intLInfDist 0 y := intLInfDist_triangle x 0 y
        _ = intLInfDist 0 x + intLInfDist 0 y := by rw [intLInfDist_comm x 0]
        _ ≤ 1 + 1 := Nat.add_le_add (mem_intLInfBall.mp hx) (mem_intLInfBall.mp hy)
    have hsupp := support_modLaplacianEvol_diagNeumann_two_pow_mul_eq_translatedClusters
      (r := 3) (D := 2) (boxSeed_binary 1) (support_boxSeed 1) hdiam (by decide) 1
    have hP_eq : P = translatedClusters {![-8, -8], ![-8, 8], ![8, -8], ![8, 8]}
        (intLInfBall 0 1) := Finset.coe_injective (by rw [hP, show (8 : ℕ) = 2 ^ 3 * 1 from rfl,
          hsupp, hT])
    rw [hP_eq]; exact witness_bridgingGap_intStarGraph_translatedClusters_eq
  · have h := boxOccupancyDensity_diagNeumann_boxSeed_two_pow (R := 1) (r := 3) (by decide)
    norm_num at h ⊢; exact h

end PaperLib.Dynamics
