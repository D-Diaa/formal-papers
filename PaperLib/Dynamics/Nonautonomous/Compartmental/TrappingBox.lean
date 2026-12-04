module

public import PaperLib.Dynamics.Nonautonomous.Compartmental.Saturation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.Nonautonomous.Compartmental.Comparison

/-!
# Forward Positivity and Compact Trapping Boxes for Coupled Compartmental Systems

This module develops global forward positivity, compact hyperrectangular trapping regions, forward
invariance, uniform eventual `ε`-absorption, Euclidean `L²` orbit boundedness, and concrete coupled
saturated/rationed two-compartment instantiations and boundary sharpness witnesses for
nonautonomous discrete-time compartmental systems on `ι → ℝ`:

1. **Canonical coupled compartmental orbit**:
   `PaperLib.Dynamics.Compartmental.compartmentalOrbit` defines the nonautonomous forward
   trajectory `x : ℕ → ι → ℝ` evolving by
   `x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k` from initial state `x₀ : ι → ℝ`,
   equipped with its unfolding and one-step evaluation API (`compartmentalOrbit_def`,
   `compartmentalOrbit_zero`, `compartmentalOrbit_succ`, `compartmentalOrbit_succ_apply`, and
   uniqueness `eq_compartmentalOrbit_of_step`).
2. **Compact hyperrectangular trapping regions**: `PaperLib.Dynamics.Compartmental.trappingBox`
   defines the asymptotic coordinate box `∏ k, [0, B k / lam k]` and
   `PaperLib.Dynamics.Compartmental.orbitTrappingBox` defines the initial-state-enlarged box
   `∏ k, [0, max (x₀ k) (B k / lam k)]`, together with characterization lemmas
   (`mem_trappingBox_iff`, `mem_orbitTrappingBox_iff`), Tychonoff compactness
   (`isCompact_trappingBox`, `isCompact_orbitTrappingBox`), and inclusion inside the nonnegative
   orthant (`trappingBox_subset_nonneg`, `orbitTrappingBox_subset_nonneg`,
   `trappingBox_subset_orbitTrappingBox`).
3. **Global forward positivity, trapping box containment, and forward invariance**: both for
   general trajectories `x : ℕ → ι → ℝ` satisfying the coupled recurrence and specialized directly
   to `compartmentalOrbit ℓ inflow x₀`, we prove nonnegative-orthant preservation
   (`compartmental_step_nonneg`, `compartmentalOrbit_nonneg`), global containment inside
   `orbitTrappingBox lam B x₀` (`compartmental_mem_orbitTrappingBox`,
   `compartmentalOrbit_mem_orbitTrappingBox`, `range_compartmentalOrbit_subset_orbitTrappingBox`),
   and forward invariance of `trappingBox lam B` (`compartmental_mem_trappingBox`,
   `compartmentalOrbit_mem_trappingBox`).
4. **Uniform eventual `ε`-absorption and Euclidean `L²` boundedness**: on finite compartment index
   types `[Finite ι]`, every nonnegative trajectory enters the `ε`-fattened box
   `∏ k, [0, B k / lam k + ε]` simultaneously across all coordinates after a uniform finite time
   (`compartmental_eventually_mem_thickenedBox`, `compartmentalOrbit_eventually_mem_thickenedBox`,
   `exists_compartmental_mem_thickenedBox`, `exists_compartmentalOrbit_mem_thickenedBox`), and
   on `EuclideanSpace ℝ (Fin m)` the `L²` orbit range is metrically bounded
   (`isCompact_toLp_orbitTrappingBox`, `isBounded_range_compartmentalOrbit_euclidean`).
5. **Coupled rationed/Beverton–Holt instantiation and boundary sharpness**: we verify that a
   coupled two-compartment system combining Beverton–Holt saturated recruitment with proportional
   vacancy rationing jointly satisfies every hypothesis of the trapping-box corollary
   (`coupledRationedBevertonHolt_mem_orbitTrappingBox`), and establish sharpness when positive
   damping `0 < lam k` or sub-unit exit `ℓ ≤ 1` is dropped
   (`not_bddAbove_compartmentalOrbit_coord_of_zero_exit`,
   `compartmentalOrbit_neg_step_of_exit_gt_one`).

## Main declarations

- `PaperLib.Dynamics.Compartmental.compartmentalOrbit`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_def`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_zero`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_succ`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_succ_apply`,
  `PaperLib.Dynamics.Compartmental.eq_compartmentalOrbit_of_step`: coupled nonautonomous
  compartmental orbit and step characterization.
- `PaperLib.Dynamics.Compartmental.trappingBox`,
  `PaperLib.Dynamics.Compartmental.trappingBox_def`,
  `PaperLib.Dynamics.Compartmental.mem_trappingBox_iff`,
  `PaperLib.Dynamics.Compartmental.orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.orbitTrappingBox_def`,
  `PaperLib.Dynamics.Compartmental.mem_orbitTrappingBox_iff`: compact coordinate hyperrectangles
  `∏ k, [0, B k / lam k]` and `∏ k, [0, max (x₀ k) (B k / lam k)]`.
- `PaperLib.Dynamics.Compartmental.isCompact_trappingBox`,
  `PaperLib.Dynamics.Compartmental.isCompact_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.trappingBox_subset_nonneg`,
  `PaperLib.Dynamics.Compartmental.orbitTrappingBox_subset_nonneg`,
  `PaperLib.Dynamics.Compartmental.trappingBox_subset_orbitTrappingBox`: compactness and
  nonnegative-orthant inclusion for trapping boxes.
- `PaperLib.Dynamics.Compartmental.compartmental_step_nonneg`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_nonneg`,
  `PaperLib.Dynamics.Compartmental.compartmental_mem_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_mem_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.range_compartmentalOrbit_subset_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.compartmental_mem_trappingBox`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_mem_trappingBox`: forward positivity,
  global orbit containment, and forward invariance of `trappingBox`.
- `PaperLib.Dynamics.Compartmental.compartmental_eventually_mem_thickenedBox`,
  `PaperLib.Dynamics.Compartmental.exists_compartmental_mem_thickenedBox`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_eventually_mem_thickenedBox`,
  `PaperLib.Dynamics.Compartmental.exists_compartmentalOrbit_mem_thickenedBox`,
  `PaperLib.Dynamics.Compartmental.isCompact_toLp_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.isBounded_range_compartmentalOrbit_euclidean`: uniform eventual
  `ε`-absorption across finite index sets and boundedness in `EuclideanSpace ℝ (Fin m)`.
- `PaperLib.Dynamics.Compartmental.coupledRationedBevertonHolt_mem_orbitTrappingBox`,
  `PaperLib.Dynamics.Compartmental.not_bddAbove_compartmentalOrbit_coord_of_zero_exit`,
  `PaperLib.Dynamics.Compartmental.compartmentalOrbit_neg_step_of_exit_gt_one`: concrete coupled
  two-compartment instantiation and sharpness witnesses.

## References

- J. A. Jacquez and C. P. Simon, *Qualitative Theory of Compartmental Systems*, SIAM Review, 1993,
  DOI `10.1137/1035003`.
- W. M. Haddad and V. Chellaboina, *Stability theory for nonnegative and compartmental dynamical
  systems with time delay*, Systems & Control Letters, 2003,
  DOI `10.1016/j.sysconle.2003.09.006`.
- F. Brauer and C. Castillo-Chavez, *Mathematical Models in Population Biology and Epidemiology*,
  2nd ed., Texts in Applied Mathematics 40, Springer, New York, 2012,
  DOI `10.1007/978-1-4614-1686-9`, ISBN `978-1-4614-1685-2`.
- H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs 41, AMS, 2008 (orig. 1995),
  DOI `10.1090/surv/041`, ISBN `978-0-8218-4487-8`.
-/

public section

namespace PaperLib.Dynamics.Compartmental

/-! ### Coupled Compartmental Orbits -/

section Orbit

variable {ι : Type*}

/-- Canonical forward trajectory `ℕ → ι → ℝ` of a coupled nonautonomous discrete-time compartmental
system with per-step exit-fraction map `ℓ`, inflow map `inflow`, and initial state `x₀`, evolving
according to `x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k`. -/
noncomputable def compartmentalOrbit (ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x₀
  | t + 1 => fun k ↦
      (1 - ℓ t (compartmentalOrbit ℓ inflow x₀ t) k) * compartmentalOrbit ℓ inflow x₀ t k +
        inflow t (compartmentalOrbit ℓ inflow x₀ t) k

/-- Recursive defining equation for `PaperLib.Dynamics.Compartmental.compartmentalOrbit`. -/
theorem compartmentalOrbit_def (ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) :
    compartmentalOrbit ℓ inflow x₀ = fun
      | 0 => x₀
      | t + 1 => fun k ↦
          (1 - ℓ t (compartmentalOrbit ℓ inflow x₀ t) k) * compartmentalOrbit ℓ inflow x₀ t k +
            inflow t (compartmentalOrbit ℓ inflow x₀ t) k := by
  ext (_ | t) k <;> rfl

/-- Initial state of `PaperLib.Dynamics.Compartmental.compartmentalOrbit` at `t = 0`. -/
@[simp, grind =]
theorem compartmentalOrbit_zero (ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) :
    compartmentalOrbit ℓ inflow x₀ 0 = x₀ := by rfl

/-- One-step vector recurrence for `PaperLib.Dynamics.Compartmental.compartmentalOrbit`
at `t + 1`. -/
@[simp, grind =]
theorem compartmentalOrbit_succ (ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    compartmentalOrbit ℓ inflow x₀ (t + 1) = fun k ↦
      (1 - ℓ t (compartmentalOrbit ℓ inflow x₀ t) k) * compartmentalOrbit ℓ inflow x₀ t k +
        inflow t (compartmentalOrbit ℓ inflow x₀ t) k := by rfl

/-- Coordinatewise one-step recurrence for `PaperLib.Dynamics.Compartmental.compartmentalOrbit`
at time `t + 1` and compartment `k`. -/
@[simp, grind =]
theorem compartmentalOrbit_succ_apply (ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ) (t : ℕ)
    (k : ι) :
    compartmentalOrbit ℓ inflow x₀ (t + 1) k =
      (1 - ℓ t (compartmentalOrbit ℓ inflow x₀ t) k) * compartmentalOrbit ℓ inflow x₀ t k +
        inflow t (compartmentalOrbit ℓ inflow x₀ t) k := by rfl

/-- Any sequence `x : ℕ → ι → ℝ` satisfying `x 0 = x₀` and the coordinatewise coupled compartmental
recurrence coincides with `compartmentalOrbit ℓ inflow x₀`. -/
theorem eq_compartmentalOrbit_of_step {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ}
    {x : ℕ → ι → ℝ} (h0 : x 0 = x₀)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k) :
    x = compartmentalOrbit ℓ inflow x₀ := by
  ext t k
  induction t generalizing k with
  | zero => simp [h0]
  | succ t ih =>
    have hxt : x t = compartmentalOrbit ℓ inflow x₀ t := funext ih
    rw [hstep t k, hxt, compartmentalOrbit_succ_apply]

end Orbit

/-! ### Compact Hyperrectangular Trapping Boxes -/

section Boxes

variable {ι : Type*}

/-- The asymptotic hyperrectangular trapping box `∏ k, [0, B k / lam k]` in `ι → ℝ` associated with
lower exit-rate bounds `lam : ι → ℝ` and inflow ceilings `B : ι → ℝ`. -/
noncomputable def trappingBox (lam B : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k)

/-- Defining equation for `PaperLib.Dynamics.Compartmental.trappingBox`. -/
theorem trappingBox_def (lam B : ι → ℝ) :
    trappingBox lam B = Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k) := by rfl

/-- Coordinatewise characterization of membership in
`PaperLib.Dynamics.Compartmental.trappingBox`. -/
@[grind =]
theorem mem_trappingBox_iff {lam B x : ι → ℝ} :
    x ∈ trappingBox lam B ↔ ∀ k, 0 ≤ x k ∧ x k ≤ B k / lam k := by
  simp only [trappingBox, Set.mem_univ_pi, Set.mem_Icc]

/-- The initial-state-enlarged hyperrectangular trapping box
`∏ k, [0, max (x₀ k) (B k / lam k)]` containing the forward orbit starting at `x₀`. -/
noncomputable def orbitTrappingBox (lam B x₀ : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Icc 0 (max (x₀ k) (B k / lam k))

/-- Defining equation for `PaperLib.Dynamics.Compartmental.orbitTrappingBox`. -/
theorem orbitTrappingBox_def (lam B x₀ : ι → ℝ) :
    orbitTrappingBox lam B x₀ =
      Set.pi Set.univ fun k ↦ Set.Icc 0 (max (x₀ k) (B k / lam k)) := by rfl

/-- Coordinatewise characterization of membership in
`PaperLib.Dynamics.Compartmental.orbitTrappingBox`. -/
@[grind =]
theorem mem_orbitTrappingBox_iff {lam B x₀ x : ι → ℝ} :
    x ∈ orbitTrappingBox lam B x₀ ↔ ∀ k, 0 ≤ x k ∧ x k ≤ max (x₀ k) (B k / lam k) := by
  simp only [orbitTrappingBox, Set.mem_univ_pi, Set.mem_Icc]

/-- The asymptotic hyperrectangle `trappingBox lam B` is compact in the product topology on
`ι → ℝ`. -/
theorem isCompact_trappingBox (lam B : ι → ℝ) : IsCompact (trappingBox lam B) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The orbit-enclosing hyperrectangle `orbitTrappingBox lam B x₀` is compact in the product
topology on `ι → ℝ`. -/
theorem isCompact_orbitTrappingBox (lam B x₀ : ι → ℝ) :
    IsCompact (orbitTrappingBox lam B x₀) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every state in `trappingBox lam B` lies in the nonnegative orthant `{x | ∀ k, 0 ≤ x k}`. -/
theorem trappingBox_subset_nonneg (lam B : ι → ℝ) :
    trappingBox lam B ⊆ {x | ∀ k, 0 ≤ x k} :=
  fun _ hx k ↦ (mem_trappingBox_iff.mp hx k).1

/-- Every state in `orbitTrappingBox lam B x₀` lies in the nonnegative orthant
`{x | ∀ k, 0 ≤ x k}`. -/
theorem orbitTrappingBox_subset_nonneg (lam B x₀ : ι → ℝ) :
    orbitTrappingBox lam B x₀ ⊆ {x | ∀ k, 0 ≤ x k} :=
  fun _ hx k ↦ (mem_orbitTrappingBox_iff.mp hx k).1

/-- `trappingBox lam B` is always a subset of `orbitTrappingBox lam B x₀`. -/
theorem trappingBox_subset_orbitTrappingBox (lam B x₀ : ι → ℝ) :
    trappingBox lam B ⊆ orbitTrappingBox lam B x₀ :=
  fun _ hx ↦ mem_orbitTrappingBox_iff.mpr fun k ↦
    ⟨(mem_trappingBox_iff.mp hx k).1, (mem_trappingBox_iff.mp hx k).2.trans (le_max_right _ _)⟩

end Boxes

/-! ### Forward Positivity, Trapping Box Containment, and Forward Invariance -/

section PositivityAndInvariance

variable {ι : Type*}

/-- Forward positivity for any coupled compartmental trajectory `x : ℕ → ι → ℝ`: if `x 0` is
coordinatewise nonnegative, exit fractions satisfy `ℓ t y k ≤ 1` on the nonnegative orthant, and
inflows satisfy `0 ≤ inflow t y k` on the nonnegative orthant, then `0 ≤ x t k` for all `t` and
`k`. -/
theorem compartmental_step_nonneg {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {x : ℕ → ι → ℝ}
    (hx₀ : ∀ k, 0 ≤ x 0 k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k) :
    ∀ t k, 0 ≤ x t k := by
  intro t
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    intro k
    rw [hstep t k]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hℓ_high t (x t) ih k)) (ih k))
      (hinflow_nonneg t (x t) ih k)

/-- Forward positivity for `compartmentalOrbit ℓ inflow x₀` starting from any nonnegative initial
state `x₀`. -/
theorem compartmentalOrbit_nonneg {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k) (t : ℕ) (k : ι) :
    0 ≤ compartmentalOrbit ℓ inflow x₀ t k :=
  compartmental_step_nonneg hx₀ hℓ_high hinflow_nonneg
    (compartmentalOrbit_succ_apply ℓ inflow x₀) t k

/-- One-step coordinatewise dissipative comparison derived from nonnegative-orthant positivity,
lower exit-rate bounds `lam k ≤ ℓ t y k`, and inflow upper bounds `inflow t y k ≤ B k`. -/
private theorem compartmental_coord_dissipative_step {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ}
    {lam B : ι → ℝ} {x : ℕ → ι → ℝ}
    (hx_nonneg : ∀ t k, 0 ≤ x t k)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k)
    (k : ι) (t : ℕ) :
    x (t + 1) k ≤ (1 - lam k) * x t k + B k := by
  rw [hstep t k]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (hℓ_low t (x t) (hx_nonneg t) k) 1)
      (hx_nonneg t k))
    (hinflow_le t (x t) (hx_nonneg t) k)

/-- Global trapping box containment for any coupled compartmental trajectory `x : ℕ → ι → ℝ`: under
`0 < lam k ≤ 1`, `lam k ≤ ℓ t y k ≤ 1`, and `0 ≤ inflow t y k ≤ B k` on the nonnegative orthant,
any trajectory starting in the nonnegative orthant remains in `orbitTrappingBox lam B (x 0)` for
every `t : ℕ`. -/
theorem compartmental_mem_orbitTrappingBox {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B : ι → ℝ}
    {x : ℕ → ι → ℝ}
    (hx₀ : ∀ k, 0 ≤ x 0 k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k) (t : ℕ) :
    x t ∈ orbitTrappingBox lam B (x 0) := by
  have hx_nonneg : ∀ s k, 0 ≤ x s k :=
    compartmental_step_nonneg hx₀ hℓ_high hinflow_nonneg hstep
  refine mem_orbitTrappingBox_iff.mpr fun k ↦ ⟨hx_nonneg t k, ?_⟩
  exact dissipative_le_max (x := fun s ↦ x s k) (hlam_pos k) (hlam_le k)
    (compartmental_coord_dissipative_step hx_nonneg hℓ_low hinflow_le hstep k) t

/-- Global trapping box containment for `compartmentalOrbit ℓ inflow x₀`: every state along the
forward orbit belongs to the compact hyperrectangle `orbitTrappingBox lam B x₀`. -/
theorem compartmentalOrbit_mem_orbitTrappingBox {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ}
    {lam B x₀ : ι → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k) (t : ℕ) :
    compartmentalOrbit ℓ inflow x₀ t ∈ orbitTrappingBox lam B x₀ :=
  compartmental_mem_orbitTrappingBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg hinflow_le
    (compartmentalOrbit_succ_apply ℓ inflow x₀) t

/-- Set-level containment of the entire forward orbit range of `compartmentalOrbit ℓ inflow x₀`
inside the compact hyperrectangle `orbitTrappingBox lam B x₀`. -/
theorem range_compartmentalOrbit_subset_orbitTrappingBox {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ}
    {lam B x₀ : ι → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k) :
    Set.range (compartmentalOrbit ℓ inflow x₀) ⊆ orbitTrappingBox lam B x₀ := by
  rintro _ ⟨t, rfl⟩
  exact compartmentalOrbit_mem_orbitTrappingBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg
    hinflow_le t

/-- Forward invariance of `trappingBox lam B` for any coupled compartmental trajectory: if
`x 0 ∈ trappingBox lam B`, then `x t ∈ trappingBox lam B` for all `t : ℕ`. -/
theorem compartmental_mem_trappingBox {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B : ι → ℝ}
    {x : ℕ → ι → ℝ}
    (hx₀ : x 0 ∈ trappingBox lam B)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k) (t : ℕ) :
    x t ∈ trappingBox lam B := by
  have hx₀_nonneg : ∀ k, 0 ≤ x 0 k := fun k ↦ (mem_trappingBox_iff.mp hx₀ k).1
  have hmem := compartmental_mem_orbitTrappingBox hx₀_nonneg hlam_pos hlam_le hℓ_low hℓ_high
    hinflow_nonneg hinflow_le hstep t
  refine mem_trappingBox_iff.mpr fun k ↦ ?_
  rcases mem_orbitTrappingBox_iff.mp hmem k with ⟨hxt_nonneg, hxt_le⟩
  exact ⟨hxt_nonneg, hxt_le.trans (max_le (mem_trappingBox_iff.mp hx₀ k).2 le_rfl)⟩

/-- Forward invariance of `trappingBox lam B` along `compartmentalOrbit ℓ inflow x₀`: whenever
`x₀ ∈ trappingBox lam B`, the entire forward orbit remains in `trappingBox lam B`. -/
theorem compartmentalOrbit_mem_trappingBox {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ trappingBox lam B)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k) (t : ℕ) :
    compartmentalOrbit ℓ inflow x₀ t ∈ trappingBox lam B :=
  compartmental_mem_trappingBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg hinflow_le
    (compartmentalOrbit_succ_apply ℓ inflow x₀) t

end PositivityAndInvariance

/-! ### Uniform Eventual `ε`-Absorption and Euclidean Boundedness -/

section EventualAbsorptionAndEuclidean

/-- Filter-level uniform eventual `ε`-absorption on a finite compartment set `[Finite ι]`: for
every `ε > 0`, any coupled compartmental trajectory starting in the nonnegative orthant eventually
lies in `∏ k, [0, B k / lam k + ε]`. -/
theorem compartmental_eventually_mem_thickenedBox {ι : Type*} [Finite ι]
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B : ι → ℝ} {x : ℕ → ι → ℝ} {ε : ℝ}
    (hx₀ : ∀ k, 0 ≤ x 0 k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k)
    (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, x t ∈ Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k + ε) := by
  have hx_nonneg : ∀ t k, 0 ≤ x t k :=
    compartmental_step_nonneg hx₀ hℓ_high hinflow_nonneg hstep
  have hcoord : ∀ k, ∀ᶠ t in Filter.atTop, x t k ≤ B k / lam k + ε := fun k ↦
    dissipative_eventually_le (x := fun s ↦ x s k) (hlam_pos k) (hlam_le k)
      (compartmental_coord_dissipative_step hx_nonneg hℓ_low hinflow_le hstep k) hε
  refine (Filter.eventually_all.mpr hcoord).mono fun t ht k _ ↦ ?_
  exact ⟨hx_nonneg t k, ht k⟩

/-- Existential uniform eventual `ε`-absorption on a finite compartment set `[Finite ι]`: for every
`ε > 0`, there exists `T : ℕ` such that `x t ∈ ∏ k, [0, B k / lam k + ε]` for all `t ≥ T`. -/
theorem exists_compartmental_mem_thickenedBox {ι : Type*} [Finite ι]
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B : ι → ℝ} {x : ℕ → ι → ℝ} {ε : ℝ}
    (hx₀ : ∀ k, 0 ≤ x 0 k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hstep : ∀ t k, x (t + 1) k = (1 - ℓ t (x t) k) * x t k + inflow t (x t) k)
    (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, x t ∈ Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k + ε) :=
  Filter.eventually_atTop.mp <|
    compartmental_eventually_mem_thickenedBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg
      hinflow_le hstep hε

/-- Filter-level uniform eventual `ε`-absorption for `compartmentalOrbit ℓ inflow x₀` on any finite
compartment index type `[Finite ι]`. -/
theorem compartmentalOrbit_eventually_mem_thickenedBox {ι : Type*} [Finite ι]
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B x₀ : ι → ℝ} {ε : ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop,
      compartmentalOrbit ℓ inflow x₀ t ∈ Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k + ε) :=
  compartmental_eventually_mem_thickenedBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg
    hinflow_le (compartmentalOrbit_succ_apply ℓ inflow x₀) hε

/-- Existential uniform eventual `ε`-absorption for `compartmentalOrbit ℓ inflow x₀` on any finite
compartment index type `[Finite ι]`. -/
theorem exists_compartmentalOrbit_mem_thickenedBox {ι : Type*} [Finite ι]
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {lam B x₀ : ι → ℝ} {ε : ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k)
    (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      compartmentalOrbit ℓ inflow x₀ t ∈ Set.pi Set.univ fun k ↦ Set.Icc 0 (B k / lam k + ε) :=
  Filter.eventually_atTop.mp <|
    compartmentalOrbit_eventually_mem_thickenedBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high
      hinflow_nonneg hinflow_le hε

/-- The image of `orbitTrappingBox lam B x₀` in `EuclideanSpace ℝ (Fin m)` under `WithLp.toLp 2` is
compact. -/
theorem isCompact_toLp_orbitTrappingBox {m : ℕ} (lam B x₀ : Fin m → ℝ) :
    IsCompact ((WithLp.toLp 2) '' orbitTrappingBox lam B x₀ : Set (EuclideanSpace ℝ (Fin m))) :=
  (isCompact_orbitTrappingBox lam B x₀).image (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))

/-- Metric boundedness in `EuclideanSpace ℝ (Fin m)` of the forward orbit of
`compartmentalOrbit ℓ inflow x₀` under positive exit-rate lower bounds `0 < lam k ≤ 1` and bounded
nonnegative inflows `0 ≤ inflow t y k ≤ B k`. -/
theorem isBounded_range_compartmentalOrbit_euclidean {m : ℕ}
    {ℓ inflow : ℕ → (Fin m → ℝ) → Fin m → ℝ} {lam B x₀ : Fin m → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hℓ_low : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, lam k ≤ ℓ t y k)
    (hℓ_high : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, ℓ t y k ≤ 1)
    (hinflow_nonneg : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, 0 ≤ inflow t y k)
    (hinflow_le : ∀ t y, (∀ j, 0 ≤ y j) → ∀ k, inflow t y k ≤ B k) :
    Bornology.IsBounded
      (Set.range fun t ↦ WithLp.toLp 2 (compartmentalOrbit ℓ inflow x₀ t) :
        Set (EuclideanSpace ℝ (Fin m))) := by
  refine (isCompact_toLp_orbitTrappingBox lam B x₀).isBounded.subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨compartmentalOrbit ℓ inflow x₀ t,
    compartmentalOrbit_mem_orbitTrappingBox hx₀ hlam_pos hlam_le hℓ_low hℓ_high hinflow_nonneg
      hinflow_le t, rfl⟩

end EventualAbsorptionAndEuclidean

/-! ### Coupled Saturated/Rationed Instantiation and Sharpness Witnesses -/

section ExamplesAndSharpness

/-- Non-vacuity and synthesis check: a coupled two-compartment system on `Fin 2 → ℝ` whose exit
rates combine baseline attrition with `bevertonHolt` saturated promotion and whose inflows combine
exogenous recruitment with `rationedShare₂` vacancy-capped hiring satisfies every hypothesis of the
trapping-box corollary and remains trapped in `orbitTrappingBox`. -/
theorem coupledRationedBevertonHolt_mem_orbitTrappingBox
    {a₀ a₁ r₀ α₀ K₀ Vmax E₀ : ℝ} {x₀ : Fin 2 → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k)
    (ha₀_pos : 0 < a₀) (hr₀_nonneg : 0 ≤ r₀) (ha₀_r₀_le : a₀ + r₀ ≤ 1)
    (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ 1)
    (hα₀ : 0 ≤ α₀) (hK₀ : 0 < K₀)
    (hVmax : 0 ≤ Vmax) (hE₀ : 0 ≤ E₀) :
    ∀ t,
      compartmentalOrbit
        (fun _ y k ↦ Fin.cases (a₀ + bevertonHolt r₀ α₀ K₀ (y 1)) (fun _ ↦ a₁) k)
        (fun _ y k ↦ Fin.cases E₀
          (fun _ ↦ rationedShare₂ Vmax (y 0) (bevertonHolt r₀ α₀ K₀ (y 1) * y 0)) k)
        x₀ t ∈
      orbitTrappingBox (Fin.cases a₀ (fun _ ↦ a₁)) (Fin.cases E₀ (fun _ ↦ Vmax)) x₀ := by
  have ha₀_le : a₀ ≤ 1 := le_trans (le_add_of_nonneg_right hr₀_nonneg) ha₀_r₀_le
  refine compartmentalOrbit_mem_orbitTrappingBox hx₀
    (fun k ↦ Fin.cases ha₀_pos (fun _ ↦ ha₁_pos) k)
    (fun k ↦ Fin.cases ha₀_le (fun _ ↦ ha₁_le) k)
    (fun _ y hy k ↦ ?_) (fun _ y hy k ↦ ?_) (fun _ y hy k ↦ ?_) (fun _ y hy k ↦ ?_)
  · exact Fin.cases (le_add_of_nonneg_right (bevertonHolt_nonneg hr₀_nonneg hα₀ hK₀ (hy 1)))
      (fun _ ↦ le_rfl) k
  · exact Fin.cases
      ((add_le_add_right (bevertonHolt_le_max hr₀_nonneg hα₀ hK₀ (hy 1)) a₀).trans
        (by simpa only [add_comm] using ha₀_r₀_le))
      (fun _ ↦ ha₁_le) k
  · refine Fin.cases hE₀ (fun _ ↦ ?_) k
    exact rationedShare₂_nonneg hVmax (hy 0)
      (mul_nonneg (bevertonHolt_nonneg hr₀_nonneg hα₀ hK₀ (hy 1)) (hy 0))
  · refine Fin.cases le_rfl (fun _ ↦ ?_) k
    have hc₁ : 0 ≤ y 0 := hy 0
    have hc₂ : 0 ≤ bevertonHolt r₀ α₀ K₀ (y 1) * y 0 :=
      mul_nonneg (bevertonHolt_nonneg hr₀_nonneg hα₀ hK₀ (hy 1)) hc₁
    have hswap : 0 ≤ rationedShare₂ Vmax (bevertonHolt r₀ α₀ K₀ (y 1) * y 0) (y 0) :=
      rationedShare₂_nonneg hVmax hc₂ hc₁
    have htot := rationedShare₂_add_swap_eq_cappedTotal₂ hVmax (y 0)
      (bevertonHolt r₀ α₀ K₀ (y 1) * y 0)
    have hcap := cappedTotal₂_le_cap Vmax (y 0) (bevertonHolt r₀ α₀ K₀ (y 1) * y 0)
    exact (le_add_of_nonneg_right hswap).trans (htot.trans_le hcap)

/-- Sharpness of positive exit-rate lower bounds `0 < lam k`: if a compartment `k` has zero exit
fraction `ℓ t y k = 0` and strictly positive constant inflow `0 < b`, its coordinate along
`compartmentalOrbit` is unbounded above. -/
theorem not_bddAbove_compartmentalOrbit_coord_of_zero_exit {ι : Type*}
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ} {k : ι} {b : ℝ} (hb : 0 < b)
    (hℓ_zero : ∀ t y, ℓ t y k = 0)
    (hinflow_eq : ∀ t y, inflow t y k = b) :
    ¬ BddAbove (Set.range fun t ↦ compartmentalOrbit ℓ inflow x₀ t k) := by
  have heq : (fun t ↦ compartmentalOrbit ℓ inflow x₀ t k) = affineIterate 1 b (x₀ k) := by
    ext t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [compartmentalOrbit_succ_apply, hℓ_zero, hinflow_eq, sub_zero, ih, affineIterate_succ]
  rw [heq]
  exact not_bddAbove_range_affineIterate_one_of_pos hb (x₀ k)

/-- Sharpness of the upper exit bound `ℓ t x₀ k ≤ 1`: if `1 < ℓ 0 x₀ k`, `0 < x₀ k`, and
`inflow 0 x₀ k = 0`, then `compartmentalOrbit` leaves the nonnegative orthant at `t = 1`. -/
theorem compartmentalOrbit_neg_step_of_exit_gt_one {ι : Type*}
    {ℓ inflow : ℕ → (ι → ℝ) → ι → ℝ} {x₀ : ι → ℝ} {k : ι}
    (hℓ : 1 < ℓ 0 x₀ k) (hx₀ : 0 < x₀ k) (hinflow : inflow 0 x₀ k = 0) :
    compartmentalOrbit ℓ inflow x₀ 1 k < 0 := by
  rw [compartmentalOrbit_succ_apply, compartmentalOrbit_zero, hinflow, add_zero]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hℓ) hx₀

end ExamplesAndSharpness

end PaperLib.Dynamics.Compartmental
