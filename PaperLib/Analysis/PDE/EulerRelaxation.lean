module

public import PaperLib.Analysis.Fourier.TorusMultiplier
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Abstract Orbit Precompactness, Weak $\omega$-Limit Sets, and Euler Relaxation Predicates

This module provides an abstract dynamical-systems and Hilbert-space framework motivated by two
classical open conjectures on the generic long-time behavior of solutions to the two-dimensional
incompressible Euler equations on the flat torus
$\mathbb{T}^2 = \mathrm{UnitAddTorus}\ (\mathrm{Fin}\ 2)$ (due to Šverák and Shnirelman,
respectively).

Note that `PDE.EulerGenericLossOfCompactnessConjecture` and
`PDE.EulerGenericCompactOmegaLimitConjecture` are general residuality predicates parameterized by
an arbitrary evolution `S : ℝ → X → X` and observable `ι : X → H`; they do not encode the 2D
incompressible Euler PDE itself. Likewise, `PDE.weakOmegaLimitSetAtTop` and
`PDE.weakOmegaLimitSetAtBot` collect states `y : X` whose images `ι y` arise as weak sequential
limits in `H`, so weak limits in `H` outside `Set.range ι` are not represented unless
`Set.range ι` is weakly sequentially closed (e.g. `ι = id`).

## Main declarations

* `PDE.HasCompactOrbit`, `PDE.HasFutureCompactOrbit`, `PDE.HasPastCompactOrbit`,
  `PDE.LosesCompactnessAtTop`, `PDE.LosesCompactnessAtBot`: orbit precompactness and
  forward/backward loss of compactness for an evolution `S : ℝ → X → X` observed through
  `ι : X → H`.
* `PDE.hasCompactOrbit_iff_future_and_past`, `PDE.HasCompactOrbit.not_losesCompactness`,
  `PDE.fixedPoint_hasCompactOrbit`, `PDE.hasCompactOrbit_of_periodic`: orbit compactness
  characterizations and steady-state / time-periodic stability.
* `PDE.weakOmegaLimitSetAtTop`, `PDE.weakOmegaLimitSetAtBot`, `PDE.weakOmegaLimitSet`: sequential
  weak $\omega$-limit sets in `X` as $t \to +\infty$, $t \to -\infty$, and $t \to \pm\infty$ with
  respect to an observable `ι : X → H` into a real Hilbert space.
* `PDE.tendsto_weak_iff_forall_strongDual`, `PDE.tendsto_norm_of_tendsto_weak_and_norm`,
  `PDE.not_isCompact_closure_of_tendsto_weak_of_norm_sub_ge`,
  `PDE.tendsto_zero_weak_losesCompactness_of_norm_eq`,
  `PDE.losesCompactnessAtTop_of_strict_norm_drop`, `PDE.norm_le_of_mem_weakOmegaLimitSetAtTop`:
  Hilbert-space weak-limit and loss-of-compactness theorems.
* `PDE.EulerGenericLossOfCompactnessConjecture`: abstract Šverák-type residuality predicate
  asserting that generic (comeagre) initial data lose compactness as $t \to \pm\infty$.
* `PDE.EulerGenericCompactOmegaLimitConjecture`: abstract Shnirelman-type residuality predicate
  asserting that the weak $\omega$-limit set of generic (comeagre) initial data consists solely
  of states lying on compact orbits.
* `PDE.EulerGenericLossOfCompactnessConjecture.dense`,
  `PDE.EulerGenericLossOfCompactnessConjecture.isMeagre_hasCompactOrbit`,
  `PDE.EulerGenericCompactOmegaLimitConjecture.dense`,
  `PDE.residual_not_mem_weakOmegaLimitSet_of_conjectures`: Baire-space conditional consequences
  (density, meagreness of compact orbits, and generic weak non-recurrence).
* `PDE.torusCosMode`, `PDE.norm_sq_torusCosMode`, `PDE.tendsto_inner_torusCosMode_zero`,
  `PDE.not_isCompact_closure_range_torusCosMode`, `PDE.hasCompactOrbit_stationary_torus2`,
  `PDE.eulerGenericLossOfCompactnessConjecture_fourierOscillation_torus2`,
  `PDE.not_eulerGenericLossOfCompactnessConjecture_stationary_torus2`,
  `PDE.eulerGenericCompactOmegaLimitConjecture_stationary_torus2`,
  `PDE.not_eulerGenericCompactOmegaLimitConjecture_fourierOscillation_torus2`,
  `PDE.eulerGenericLossOfCompactnessConjecture_and_compactOmegaLimit_torus2`: concrete model
  flows on `Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2)))` separating and jointly satisfying
  both abstract predicates.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology _root_.UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PDE

/-! ### 1. Orbit Precompactness and Loss of Compactness -/

section OrbitCompactness

variable {X H : Type*} [TopologicalSpace H]

/-- An initial state `x : X` has a **compact (precompact) orbit** under an evolution
`S : ℝ → X → X` observed via `ι : X → H` if the closure of its full trajectory
$\{\iota(S(t, x)) : t \in \mathbb{R}\}$ is compact in `H`. -/
def HasCompactOrbit (S : ℝ → X → X) (ι : X → H) (x : X) : Prop :=
  IsCompact (closure (range fun t : ℝ ↦ ι (S t x)))

/-- Definitional unfolding of `HasCompactOrbit`. -/
theorem hasCompactOrbit_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    HasCompactOrbit S ι x = IsCompact (closure (range fun t : ℝ ↦ ι (S t x))) := rfl

/-- Characterization of `HasCompactOrbit` as compactness of the full orbit closure. -/
@[simp, grind =]
theorem hasCompactOrbit_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasCompactOrbit S ι x ↔ IsCompact (closure (range fun t : ℝ ↦ ι (S t x))) := Iff.rfl

/-- An initial state `x : X` has a **future-precompact orbit** under `S` observed via `ι` if the
closure of its forward trajectory $\{\iota(S(t, x)) : t \ge 0\}$ is compact in `H`. -/
def HasFutureCompactOrbit (S : ℝ → X → X) (ι : X → H) (x : X) : Prop :=
  IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Ici 0))

/-- Definitional unfolding of `HasFutureCompactOrbit`. -/
theorem hasFutureCompactOrbit_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    HasFutureCompactOrbit S ι x = IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Ici 0)) := rfl

/-- Characterization of `HasFutureCompactOrbit` as compactness of the forward orbit closure. -/
@[simp, grind =]
theorem hasFutureCompactOrbit_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasFutureCompactOrbit S ι x ↔ IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Ici 0)) :=
  Iff.rfl

/-- An initial state `x : X` has a **past-precompact orbit** under `S` observed via `ι` if the
closure of its backward trajectory $\{\iota(S(t, x)) : t \le 0\}$ is compact in `H`. -/
def HasPastCompactOrbit (S : ℝ → X → X) (ι : X → H) (x : X) : Prop :=
  IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Iic 0))

/-- Definitional unfolding of `HasPastCompactOrbit`. -/
theorem hasPastCompactOrbit_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    HasPastCompactOrbit S ι x = IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Iic 0)) := rfl

/-- Characterization of `HasPastCompactOrbit` as compactness of the backward orbit closure. -/
@[simp, grind =]
theorem hasPastCompactOrbit_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasPastCompactOrbit S ι x ↔ IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Iic 0)) :=
  Iff.rfl

/-- An initial state `x : X` **loses compactness as $t \to +\infty$** under `S` observed via `ι`
if its forward trajectory $\{\iota(S(t, x)) : t \ge 0\}$ is not precompact in `H`. -/
def LosesCompactnessAtTop (S : ℝ → X → X) (ι : X → H) (x : X) : Prop :=
  ¬ HasFutureCompactOrbit S ι x

/-- Definitional unfolding of `LosesCompactnessAtTop`. -/
theorem losesCompactnessAtTop_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    LosesCompactnessAtTop S ι x = ¬ HasFutureCompactOrbit S ι x := rfl

/-- Characterization of `LosesCompactnessAtTop` as failure of forward orbit precompactness. -/
@[simp, grind =]
theorem losesCompactnessAtTop_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    LosesCompactnessAtTop S ι x ↔ ¬ IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Ici 0)) :=
  Iff.rfl

/-- An initial state `x : X` **loses compactness as $t \to -\infty$** under `S` observed via `ι`
if its backward trajectory $\{\iota(S(t, x)) : t \le 0\}$ is not precompact in `H`. -/
def LosesCompactnessAtBot (S : ℝ → X → X) (ι : X → H) (x : X) : Prop :=
  ¬ HasPastCompactOrbit S ι x

/-- Definitional unfolding of `LosesCompactnessAtBot`. -/
theorem losesCompactnessAtBot_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    LosesCompactnessAtBot S ι x = ¬ HasPastCompactOrbit S ι x := rfl

/-- Characterization of `LosesCompactnessAtBot` as failure of backward orbit precompactness. -/
@[simp, grind =]
theorem losesCompactnessAtBot_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    LosesCompactnessAtBot S ι x ↔ ¬ IsCompact (closure ((fun t : ℝ ↦ ι (S t x)) '' Iic 0)) :=
  Iff.rfl

/-- A full orbit is precompact if and only if both its forward and backward half-orbits are
precompact. -/
theorem hasCompactOrbit_iff_future_and_past {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasCompactOrbit S ι x ↔ HasFutureCompactOrbit S ι x ∧ HasPastCompactOrbit S ι x := by
  have hunion : (range fun t : ℝ ↦ ι (S t x)) =
      ((fun t : ℝ ↦ ι (S t x)) '' Ici 0) ∪ ((fun t : ℝ ↦ ι (S t x)) '' Iic 0) := by
    rw [← image_univ, ← image_union]
    congr 1
    ext t
    simp
  rw [hasCompactOrbit_iff, hasFutureCompactOrbit_iff, hasPastCompactOrbit_iff, hunion,
    closure_union]
  refine ⟨fun h ↦ ⟨h.of_isClosed_subset isClosed_closure subset_union_left,
      h.of_isClosed_subset isClosed_closure subset_union_right⟩,
    fun ⟨h1, h2⟩ ↦ h1.union h2⟩

/-- A precompact full orbit has a precompact forward half-orbit. -/
theorem HasCompactOrbit.hasFutureCompactOrbit {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) : HasFutureCompactOrbit S ι x :=
  (hasCompactOrbit_iff_future_and_past.1 hx).1

/-- A precompact full orbit has a precompact backward half-orbit. -/
theorem HasCompactOrbit.hasPastCompactOrbit {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) : HasPastCompactOrbit S ι x :=
  (hasCompactOrbit_iff_future_and_past.1 hx).2

/-- A point with a precompact full orbit cannot lose compactness as $t \to +\infty$. -/
theorem HasCompactOrbit.not_losesCompactnessAtTop {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) : ¬ LosesCompactnessAtTop S ι x :=
  not_not.2 hx.hasFutureCompactOrbit

/-- A point with a precompact full orbit cannot lose compactness as $t \to -\infty$. -/
theorem HasCompactOrbit.not_losesCompactnessAtBot {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) : ¬ LosesCompactnessAtBot S ι x :=
  not_not.2 hx.hasPastCompactOrbit

/-- A point with a precompact full orbit loses compactness in neither time direction. -/
theorem HasCompactOrbit.not_losesCompactness {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) :
    ¬ LosesCompactnessAtTop S ι x ∧ ¬ LosesCompactnessAtBot S ι x :=
  ⟨hx.not_losesCompactnessAtTop, hx.not_losesCompactnessAtBot⟩

/-- Failure of full-orbit precompactness is equivalent to losing compactness in at least one time
direction. -/
theorem not_hasCompactOrbit_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    ¬ HasCompactOrbit S ι x ↔ LosesCompactnessAtTop S ι x ∨ LosesCompactnessAtBot S ι x := by
  rw [hasCompactOrbit_iff_future_and_past, not_and_or, losesCompactnessAtTop_def,
    losesCompactnessAtBot_def]

/-- Time reversal exchanges future and past orbit precompactness. -/
theorem hasFutureCompactOrbit_neg_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasFutureCompactOrbit (fun t ↦ S (-t)) ι x ↔ HasPastCompactOrbit S ι x := by
  have himg : ((fun t : ℝ ↦ ι (S (-t) x)) '' Ici 0) = ((fun t : ℝ ↦ ι (S t x)) '' Iic 0) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, neg_nonpos.2 ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, neg_nonneg.2 ht, by simp⟩
  rw [hasFutureCompactOrbit_iff, hasPastCompactOrbit_iff, himg]

/-- Time reversal exchanges past and future orbit precompactness. -/
theorem hasPastCompactOrbit_neg_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasPastCompactOrbit (fun t ↦ S (-t)) ι x ↔ HasFutureCompactOrbit S ι x := by
  have h := hasFutureCompactOrbit_neg_iff (S := fun t ↦ S (-t)) (ι := ι) (x := x)
  simpa [neg_neg] using h.symm

/-- Time reversal preserves full-orbit precompactness. -/
theorem hasCompactOrbit_neg_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    HasCompactOrbit (fun t ↦ S (-t)) ι x ↔ HasCompactOrbit S ι x := by
  rw [hasCompactOrbit_iff_future_and_past, hasCompactOrbit_iff_future_and_past,
    hasFutureCompactOrbit_neg_iff, hasPastCompactOrbit_neg_iff, and_comm]

/-- Time reversal exchanges forward and backward loss of compactness. -/
theorem losesCompactnessAtTop_neg_iff {S : ℝ → X → X} {ι : X → H} {x : X} :
    LosesCompactnessAtTop (fun t ↦ S (-t)) ι x ↔ LosesCompactnessAtBot S ι x := by
  rw [losesCompactnessAtTop_def, losesCompactnessAtBot_def, hasFutureCompactOrbit_neg_iff]

/-- Any steady state (fixed point `∀ t, S t x = x`) has a compact orbit in every $T_1$ space. -/
theorem fixedPoint_hasCompactOrbit [T1Space H] {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : ∀ t : ℝ, S t x = x) : HasCompactOrbit S ι x := by
  have hrange : (range fun t : ℝ ↦ ι (S t x)) = {ι x} := by
    ext y
    simp only [mem_range, mem_singleton_iff, hx, exists_const]
    exact eq_comm
  rw [hasCompactOrbit_iff, hrange, isClosed_singleton.closure_eq]
  exact isCompact_singleton

/-- Any continuous time-periodic orbit (`T > 0`, `∀ t, ι (S (t + T) x) = ι (S t x)`) is compact
in every Hausdorff space. -/
theorem hasCompactOrbit_of_periodic [T2Space H] {S : ℝ → X → X} {ι : X → H} {x : X} {T : ℝ}
    (hT : 0 < T) (hcont : Continuous fun t : ℝ ↦ ι (S t x))
    (hper : ∀ t : ℝ, ι (S (t + T) x) = ι (S t x)) : HasCompactOrbit S ι x := by
  have hper_int : ∀ (k : ℤ) (t : ℝ), ι (S (t + k * T) x) = ι (S t x) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
      rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, h1, hper,
        show ((n : ℕ) : ℝ) = ((n : ℤ) : ℝ) by rfl, ih]
    | pred n ih =>
      intro t
      have h1 : (t + (-(n : ℤ) - 1 : ℤ) * T) + T = t + (-(n : ℤ) : ℤ) * T := by push_cast; ring
      rw [← hper, h1, ih]
  have hrange : (range fun t : ℝ ↦ ι (S t x)) = (fun t : ℝ ↦ ι (S t x)) '' Icc 0 T := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    let k : ℤ := ⌊t / T⌋
    refine ⟨t - k * T, ⟨?_, ?_⟩, ?_⟩
    · have hk : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
      have hmul : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).1 hk
      linarith
    · have hk : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have hmul : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).1 hk
      linarith
    · have hdecomp : (t - (k : ℝ) * T) + (k : ℝ) * T = t := by ring
      calc ι (S (t - (k : ℝ) * T) x) = ι (S ((t - (k : ℝ) * T) + (k : ℝ) * T) x) :=
            (hper_int k (t - (k : ℝ) * T)).symm
        _ = ι (S t x) := by rw [hdecomp]
  have hcomp : IsCompact ((fun t : ℝ ↦ ι (S t x)) '' Icc 0 T) := isCompact_Icc.image hcont
  rw [hasCompactOrbit_iff, hrange, hcomp.isClosed.closure_eq]
  exact hcomp

end OrbitCompactness

section OrbitBounded

variable {X H : Type*} [PseudoMetricSpace H]

/-- Every precompact orbit in a pseudometric space is bounded. -/
theorem HasCompactOrbit.isBounded_range {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : HasCompactOrbit S ι x) : Bornology.IsBounded (range fun t : ℝ ↦ ι (S t x)) :=
  hx.isBounded.subset subset_closure

end OrbitBounded

/-! ### 2. Weak Convergence and Weak $\omega$-Limit Sets in Real Hilbert Spaces -/

section WeakOmegaLimit

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **forward weak $\omega$-limit set** in `X` of an initial state `x : X` under `S` observed
via `ι : X → H`: all states `y : X` for which there exists a sequence $t_n \to +\infty$ such that
$\langle \iota(S(t_n, x)), \varphi \rangle \to \langle \iota(y), \varphi \rangle$ for every
$\varphi \in H$. Note that weak limits in `H` outside `Set.range ι` are not represented in this
set unless `Set.range ι` is weakly sequentially closed. -/
def weakOmegaLimitSetAtTop (S : ℝ → X → X) (ι : X → H) (x : X) : Set X :=
  {y : X | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)}

/-- Definitional unfolding of `weakOmegaLimitSetAtTop`. -/
theorem weakOmegaLimitSetAtTop_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    weakOmegaLimitSetAtTop S ι x =
      {y : X | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)} := rfl

/-- Membership characterization for `weakOmegaLimitSetAtTop`. -/
theorem mem_weakOmegaLimitSetAtTop_iff {S : ℝ → X → X} {ι : X → H} {x y : X} :
    y ∈ weakOmegaLimitSetAtTop S ι x ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ) := Iff.rfl

/-- The **backward weak $\omega$-limit set** in `X` of an initial state `x : X` under `S` observed
via `ι : X → H`: all states `y : X` for which there exists a sequence $t_n \to -\infty$ such that
$\langle \iota(S(t_n, x)), \varphi \rangle \to \langle \iota(y), \varphi \rangle$ for every
$\varphi \in H$. Note that weak limits in `H` outside `Set.range ι` are not represented in this
set unless `Set.range ι` is weakly sequentially closed. -/
def weakOmegaLimitSetAtBot (S : ℝ → X → X) (ι : X → H) (x : X) : Set X :=
  {y : X | ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧
    ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)}

/-- Definitional unfolding of `weakOmegaLimitSetAtBot`. -/
theorem weakOmegaLimitSetAtBot_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    weakOmegaLimitSetAtBot S ι x =
      {y : X | ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)} := rfl

/-- Membership characterization for `weakOmegaLimitSetAtBot`. -/
theorem mem_weakOmegaLimitSetAtBot_iff {S : ℝ → X → X} {ι : X → H} {x y : X} :
    y ∈ weakOmegaLimitSetAtBot S ι x ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ) := Iff.rfl

/-- The **two-sided weak $\omega$-limit set** of `x : X` as $t \to \pm\infty$: the union of its
forward and backward weak $\omega$-limit sets. -/
def weakOmegaLimitSet (S : ℝ → X → X) (ι : X → H) (x : X) : Set X :=
  weakOmegaLimitSetAtTop S ι x ∪ weakOmegaLimitSetAtBot S ι x

/-- Definitional unfolding of `weakOmegaLimitSet`. -/
theorem weakOmegaLimitSet_def (S : ℝ → X → X) (ι : X → H) (x : X) :
    weakOmegaLimitSet S ι x = weakOmegaLimitSetAtTop S ι x ∪ weakOmegaLimitSetAtBot S ι x := rfl

/-- Union membership characterization for `weakOmegaLimitSet`. -/
theorem mem_weakOmegaLimitSet_iff_union {S : ℝ → X → X} {ι : X → H} {x y : X} :
    y ∈ weakOmegaLimitSet S ι x ↔
      y ∈ weakOmegaLimitSetAtTop S ι x ∨ y ∈ weakOmegaLimitSetAtBot S ι x := Iff.rfl

/-- Expanded membership characterization for `weakOmegaLimitSet`. -/
theorem mem_weakOmegaLimitSet_iff {S : ℝ → X → X} {ι : X → H} {x y : X} :
    y ∈ weakOmegaLimitSet S ι x ↔
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)) ∨
      (∃ t : ℕ → ℝ, Tendsto t atTop atBot ∧
        ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)) := Iff.rfl

/-- Uniqueness of weak limits in a real inner product space along any nontrivial filter. -/
theorem tendsto_weak_unique {α : Type*} {l : Filter α} [l.NeBot] {u : α → H} {y₁ y₂ : H}
    (h₁ : ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y₁, φ⟫_ℝ))
    (h₂ : ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y₂, φ⟫_ℝ)) : y₁ = y₂ :=
  ext_inner_right ℝ fun φ ↦ tendsto_nhds_unique (h₁ φ) (h₂ φ)

/-- Strong convergence implies weak convergence in a real inner product space. -/
theorem tendsto_weak_of_tendsto {α : Type*} {l : Filter α} {u : α → H} {y : H}
    (hu : Tendsto u l (𝓝 y)) :
    ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y, φ⟫_ℝ) :=
  fun _ ↦ hu.inner tendsto_const_nhds

/-- **Radon–Riesz (Kadec–Klee) property** of real inner product spaces: weak convergence together
with norm convergence implies strong (norm) convergence. -/
theorem tendsto_norm_of_tendsto_weak_and_norm {α : Type*} {l : Filter α} {u : α → H} {y : H}
    (hweak : ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y, φ⟫_ℝ))
    (hnorm : Tendsto (fun n ↦ ‖u n‖) l (𝓝 ‖y‖)) :
    Tendsto u l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖u n - y‖ ^ 2) l (𝓝 0) := by
    have hfun : (fun n ↦ ‖u n - y‖ ^ 2) =
        fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, y⟫_ℝ + ‖y‖ ^ 2 :=
      funext fun n ↦ norm_sub_sq_real (u n) y
    rw [hfun]
    have hlim : Tendsto (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, y⟫_ℝ + ‖y‖ ^ 2) l
        (𝓝 (‖y‖ ^ 2 - 2 * ⟪y, y⟫_ℝ + ‖y‖ ^ 2)) :=
      ((hnorm.pow 2).sub ((hweak y).const_mul 2)).add tendsto_const_nhds
    have hzero : ‖y‖ ^ 2 - 2 * ⟪y, y⟫_ℝ + ‖y‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rwa [hzero] at hlim
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- In a complete real Hilbert space, weak convergence tested against inner products is equivalent
to convergence against all continuous linear functionals in `StrongDual ℝ H`. -/
theorem tendsto_weak_iff_forall_strongDual [CompleteSpace H] {α : Type*} {l : Filter α}
    {u : α → H} {y : H} :
    (∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y, φ⟫_ℝ)) ↔
      ∀ ℓ : StrongDual ℝ H, Tendsto (fun n ↦ ℓ (u n)) l (𝓝 (ℓ y)) := by
  constructor
  · intro h ℓ
    let φ : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hℓ : ∀ v : H, ℓ v = ⟪v, φ⟫_ℝ := fun v ↦ by
      have h1 : (InnerProductSpace.toDual ℝ H φ) v = ℓ v := by simp [φ]
      rw [← h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa only [hℓ] using h φ
  · intro h φ
    have hφ : ∀ v : H, (InnerProductSpace.toDual ℝ H φ) v = ⟪v, φ⟫_ℝ := fun v ↦ by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa only [hφ] using h (InnerProductSpace.toDual ℝ H φ)

/-- **Weak lower semicontinuity of the Hilbert norm.** If `u n ⇀ y` weakly along a nontrivial
filter and `‖u n‖ ≤ M` eventually with `0 ≤ M`, then `‖y‖ ≤ M`. -/
theorem norm_le_of_tendsto_weak {α : Type*} {l : Filter α} [l.NeBot] {u : α → H} {y : H} {M : ℝ}
    (hM : 0 ≤ M) (hweak : ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) l (𝓝 ⟪y, φ⟫_ℝ))
    (hbdd : ∀ᶠ n in l, ‖u n‖ ≤ M) : ‖y‖ ≤ M := by
  have hle : ⟪y, y⟫_ℝ ≤ M * ‖y‖ := by
    refine le_of_tendsto (hweak y) (hbdd.mono fun n hn ↦ ?_)
    exact (real_inner_le_norm (u n) y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg y))
  rw [real_inner_self_eq_norm_sq] at hle
  by_cases hy : ‖y‖ = 0
  · linarith
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    nlinarith

/-- If a forward trajectory is bounded in norm by `M ≥ 0` on $[0, \infty)$, then every forward
weak $\omega$-limit point has norm at most `M`. -/
theorem norm_le_of_mem_weakOmegaLimitSetAtTop {S : ℝ → X → X} {ι : X → H} {x y : X} {M : ℝ}
    (hM : 0 ≤ M) (hy : y ∈ weakOmegaLimitSetAtTop S ι x)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖ι (S t x)‖ ≤ M) : ‖ι y‖ ≤ M := by
  rcases mem_weakOmegaLimitSetAtTop_iff.1 hy with ⟨t, ht, hweak⟩
  exact norm_le_of_tendsto_weak hM hweak ((ht.eventually (eventually_ge_atTop (0 : ℝ))).mono
    fun n hn ↦ hbdd (t n) hn)

/-- Any steady state `x` belongs to its own forward weak $\omega$-limit set. -/
theorem fixedPoint_mem_weakOmegaLimitSetAtTop {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : ∀ t : ℝ, S t x = x) : x ∈ weakOmegaLimitSetAtTop S ι x :=
  ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, fun _ ↦ by
    simp only [hx]
    exact tendsto_const_nhds⟩

/-- Any steady state `x` belongs to its own backward weak $\omega$-limit set. -/
theorem fixedPoint_mem_weakOmegaLimitSetAtBot {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : ∀ t : ℝ, S t x = x) : x ∈ weakOmegaLimitSetAtBot S ι x :=
  ⟨fun n : ℕ ↦ -(n : ℝ), tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop, fun _ ↦ by
    simp only [hx]
    exact tendsto_const_nhds⟩

/-- Any steady state `x` belongs to its own two-sided weak $\omega$-limit set. -/
theorem fixedPoint_mem_weakOmegaLimitSet {S : ℝ → X → X} {ι : X → H} {x : X}
    (hx : ∀ t : ℝ, S t x = x) : x ∈ weakOmegaLimitSet S ι x :=
  Or.inl (fixedPoint_mem_weakOmegaLimitSetAtTop hx)

/-- If the observable `ι` is injective, the weak $\omega$-limit set of a steady state `x` is the
singleton `{x}` (whose sole element has a compact orbit). -/
theorem weakOmegaLimitSet_of_fixedPoint {S : ℝ → X → X} {ι : X → H} {x : X}
    (hι : Function.Injective ι) (hx : ∀ t : ℝ, S t x = x) :
    weakOmegaLimitSet S ι x = {x} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hweak : ∀ φ : H, Tendsto (fun _ : ℕ ↦ ⟪ι x, φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ) := by
      rcases mem_weakOmegaLimitSet_iff.1 hy with ⟨t, _, hw⟩ | ⟨t, _, hw⟩
      · simpa only [hx] using hw
      · simpa only [hx] using hw
    exact hι (tendsto_weak_unique (fun _ ↦ tendsto_const_nhds) hweak).symm
  · rw [mem_singleton_iff.1 hy]
    exact fixedPoint_mem_weakOmegaLimitSet hx

/-- If $\iota(S(t, x)) \rightharpoonup \iota(y)$ weakly as $t \to +\infty$, then `y` lies in
`weakOmegaLimitSetAtTop S ι x`. -/
theorem mem_weakOmegaLimitSetAtTop_of_tendsto_weak {S : ℝ → X → X} {ι : X → H} {x y : X}
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)) :
    y ∈ weakOmegaLimitSetAtTop S ι x :=
  ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
    fun φ ↦ (hweak φ).comp tendsto_natCast_atTop_atTop⟩

/-- If `ι` is injective and $\iota(S(t, x)) \rightharpoonup \iota(y)$ weakly as $t \to +\infty$,
then `weakOmegaLimitSetAtTop S ι x = {y}`. -/
theorem weakOmegaLimitSetAtTop_eq_singleton_of_tendsto_weak {S : ℝ → X → X} {ι : X → H} {x y : X}
    (hι : Function.Injective ι)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atTop (𝓝 ⟪ι y, φ⟫_ℝ)) :
    weakOmegaLimitSetAtTop S ι x = {y} := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases mem_weakOmegaLimitSetAtTop_iff.1 hz with ⟨t, ht, htz⟩
    exact hι (tendsto_weak_unique htz fun φ ↦ (hweak φ).comp ht)
  · rw [mem_singleton_iff.1 hz]
    exact mem_weakOmegaLimitSetAtTop_of_tendsto_weak hweak

/-- If `ι` is injective and $\iota(S(t, x)) \rightharpoonup \iota(y)$ weakly as $t \to -\infty$,
then `weakOmegaLimitSetAtBot S ι x = {y}`. -/
theorem weakOmegaLimitSetAtBot_eq_singleton_of_tendsto_weak {S : ℝ → X → X} {ι : X → H} {x y : X}
    (hι : Function.Injective ι)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atBot (𝓝 ⟪ι y, φ⟫_ℝ)) :
    weakOmegaLimitSetAtBot S ι x = {y} := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases mem_weakOmegaLimitSetAtBot_iff.1 hz with ⟨t, ht, htz⟩
    exact hι (tendsto_weak_unique htz fun φ ↦ (hweak φ).comp ht)
  · rw [mem_singleton_iff.1 hz]
    exact ⟨fun n : ℕ ↦ -(n : ℝ),
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop,
      fun φ ↦ (hweak φ).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)⟩

/-! ### 3. Hilbert-Space Precompactness Obstructions -/

/-- **Hilbert-space precompactness obstruction.** If a sequence `u : ℕ → H` converges weakly to
`y : H` while remaining bounded away from `y` in norm (`∀ n, r ≤ ‖u n - y‖` with `0 < r`), then
`closure (range u)` is not compact in `H`. -/
theorem not_isCompact_closure_of_tendsto_weak_of_norm_sub_ge {u : ℕ → H} {y : H} {r : ℝ}
    (hr : 0 < r) (hweak : ∀ φ : H, Tendsto (fun n ↦ ⟪u n, φ⟫_ℝ) atTop (𝓝 ⟪y, φ⟫_ℝ))
    (hsep : ∀ n : ℕ, r ≤ ‖u n - y‖) : ¬ IsCompact (closure (range u)) := by
  intro hcomp
  obtain ⟨z, _, ψ, hψ, hlim⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  have hz_eq : z = y :=
    tendsto_weak_unique (tendsto_weak_of_tendsto hlim)
      (fun φ ↦ (hweak φ).comp hψ.tendsto_atTop)
  rw [hz_eq] at hlim
  have hnorm0 : Tendsto (fun k ↦ ‖u (ψ k) - y‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hle : r ≤ 0 := ge_of_tendsto hnorm0 (Eventually.of_forall fun k ↦ hsep (ψ k))
  linarith

/-- If a forward trajectory satisfies $\iota(S(t, x)) \rightharpoonup y$ weakly as $t \to +\infty$
while remaining bounded away from `y` in norm on $[0, \infty)$, then `x` loses compactness as
$t \to +\infty$. -/
theorem tendsto_weak_losesCompactnessAtTop_of_norm_sub_ge {S : ℝ → X → X} {ι : X → H} {x : X}
    {y : H} {r : ℝ} (hr : 0 < r)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atTop (𝓝 ⟪y, φ⟫_ℝ))
    (hsep : ∀ t : ℝ, 0 ≤ t → r ≤ ‖ι (S t x) - y‖) : LosesCompactnessAtTop S ι x := by
  rw [losesCompactnessAtTop_iff]
  intro hcomp
  have hsub : range (fun n : ℕ ↦ ι (S (n : ℝ) x)) ⊆ (fun t : ℝ ↦ ι (S t x)) '' Ici 0 := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩
  have hcomp_seq : IsCompact (closure (range fun n : ℕ ↦ ι (S (n : ℝ) x))) :=
    hcomp.of_isClosed_subset isClosed_closure (closure_mono hsub)
  exact not_isCompact_closure_of_tendsto_weak_of_norm_sub_ge hr
    (fun φ ↦ (hweak φ).comp tendsto_natCast_atTop_atTop)
    (fun n ↦ hsep (n : ℝ) (Nat.cast_nonneg n)) hcomp_seq

/-- If a backward trajectory satisfies $\iota(S(t, x)) \rightharpoonup y$ weakly as $t \to -\infty$
while remaining bounded away from `y` in norm on $(-\infty, 0]$, then `x` loses compactness as
$t \to -\infty$. -/
theorem tendsto_weak_losesCompactnessAtBot_of_norm_sub_ge {S : ℝ → X → X} {ι : X → H} {x : X}
    {y : H} {r : ℝ} (hr : 0 < r)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atBot (𝓝 ⟪y, φ⟫_ℝ))
    (hsep : ∀ t : ℝ, t ≤ 0 → r ≤ ‖ι (S t x) - y‖) : LosesCompactnessAtBot S ι x := by
  rw [← losesCompactnessAtTop_neg_iff]
  refine tendsto_weak_losesCompactnessAtTop_of_norm_sub_ge hr
    (fun φ ↦ (hweak φ).comp tendsto_neg_atTop_atBot)
    (fun t ht ↦ hsep (-t) (neg_nonpos.2 ht))

/-- **Loss of compactness from constant positive norm and weak convergence to zero.** If
$\|\iota(S(t, x))\| = r > 0$ for all $t \in \mathbb{R}$ while $\iota(S(t, x)) \rightharpoonup 0$
weakly as $t \to +\infty$, then `x` loses compactness as $t \to +\infty$. -/
theorem tendsto_zero_weak_losesCompactness_of_norm_eq {S : ℝ → X → X} {ι : X → H} {x : X} {r : ℝ}
    (hr : 0 < r) (hnorm : ∀ t : ℝ, ‖ι (S t x)‖ = r)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atTop (𝓝 0)) :
    LosesCompactnessAtTop S ι x :=
  tendsto_weak_losesCompactnessAtTop_of_norm_sub_ge (y := (0 : H)) hr
    (fun φ ↦ by simpa only [inner_zero_left] using hweak φ)
    (fun t _ ↦ by rw [sub_zero, hnorm t])

/-- Backward analogue of `tendsto_zero_weak_losesCompactness_of_norm_eq`: constant positive norm
together with weak convergence to zero as $t \to -\infty$ implies `LosesCompactnessAtBot`. -/
theorem tendsto_zero_weak_losesCompactnessAtBot_of_norm_eq {S : ℝ → X → X} {ι : X → H} {x : X}
    {r : ℝ} (hr : 0 < r) (hnorm : ∀ t : ℝ, ‖ι (S t x)‖ = r)
    (hweak : ∀ φ : H, Tendsto (fun t : ℝ ↦ ⟪ι (S t x), φ⟫_ℝ) atBot (𝓝 0)) :
    LosesCompactnessAtBot S ι x :=
  tendsto_weak_losesCompactnessAtBot_of_norm_sub_ge (y := (0 : H)) hr
    (fun φ ↦ by simpa only [inner_zero_left] using hweak φ)
    (fun t _ ↦ by rw [sub_zero, hnorm t])

/-- **Loss of compactness from strict drop in norm along a weak limit.** If there is a sequence
$t_n \to +\infty$ along which $\iota(S(t_n, x)) \rightharpoonup y$ weakly and
$\|\iota(S(t_n, x))\| = r$ while $\|y\| < r$, then `x` loses compactness as $t \to +\infty$. -/
theorem losesCompactnessAtTop_of_strict_norm_drop {S : ℝ → X → X} {ι : X → H} {x : X} {y : H}
    {r : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hweak : ∀ φ : H, Tendsto (fun n ↦ ⟪ι (S (t n) x), φ⟫_ℝ) atTop (𝓝 ⟪y, φ⟫_ℝ))
    (hnorm : ∀ n : ℕ, ‖ι (S (t n) x)‖ = r) (hdrop : ‖y‖ < r) :
    LosesCompactnessAtTop S ι x := by
  rw [losesCompactnessAtTop_iff]
  intro hcomp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (0 : ℝ)))
  let u : ℕ → H := fun n ↦ ι (S (t (n + N)) x)
  have hu_mem : ∀ n : ℕ, u n ∈ closure ((fun s : ℝ ↦ ι (S s x)) '' Ici 0) := fun n ↦
    subset_closure ⟨t (n + N), hN (n + N) (Nat.le_add_left N n), rfl⟩
  obtain ⟨z, _, ψ, hψ, hlim⟩ := hcomp.isSeqCompact hu_mem
  have hz_eq : z = y :=
    tendsto_weak_unique (tendsto_weak_of_tendsto hlim)
      (fun φ ↦ (hweak φ).comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop))
  rw [hz_eq] at hlim
  have hnorm_lim : Tendsto (fun k ↦ ‖u (ψ k)‖) atTop (𝓝 ‖y‖) := hlim.norm
  have hconst : (fun k ↦ ‖u (ψ k)‖) = fun _ ↦ r := funext fun k ↦ hnorm (ψ k + N)
  rw [hconst] at hnorm_lim
  have heq : r = ‖y‖ := tendsto_nhds_unique tendsto_const_nhds hnorm_lim
  linarith

end WeakOmegaLimit

/-! ### 4. Abstract Šverák- and Shnirelman-Type Residuality Predicates & Baire Consequences -/

section Conjectures

/-- **Abstract Šverák-type generic loss-of-compactness predicate.** For an arbitrary evolution
`S : ℝ → X → X` on a topological phase space `X` observed through `ι : X → H`, asserts that
generic (residual / comeagre) initial data lose compactness in both time directions
$t \to +\infty$ and $t \to -\infty$. (This predicate does not encode the 2D Euler PDE itself;
specializing `S` to a 2D incompressible Euler flow yields Šverák's conjecture.) -/
def EulerGenericLossOfCompactnessConjecture
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (S : ℝ → X → X) (ι : X → H) : Prop :=
  {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x} ∈ residual X

/-- Definitional unfolding of `EulerGenericLossOfCompactnessConjecture`. -/
theorem eulerGenericLossOfCompactnessConjecture_def
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (S : ℝ → X → X) (ι : X → H) :
    EulerGenericLossOfCompactnessConjecture S ι =
      ({x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x} ∈ residual X) := rfl

/-- Characterization of `EulerGenericLossOfCompactnessConjecture`. -/
@[simp, grind =]
theorem eulerGenericLossOfCompactnessConjecture_iff
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericLossOfCompactnessConjecture S ι ↔
      {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x} ∈ residual X := Iff.rfl

/-- Filter-eventuality form of `EulerGenericLossOfCompactnessConjecture`. -/
theorem eulerGenericLossOfCompactnessConjecture_iff_eventually
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericLossOfCompactnessConjecture S ι ↔
      ∀ᶠ x in residual X, LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x := Iff.rfl

/-- Splitting `EulerGenericLossOfCompactnessConjecture` into separate forward and backward
residuality statements. -/
theorem eulerGenericLossOfCompactnessConjecture_iff_top_and_bot
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericLossOfCompactnessConjecture S ι ↔
      {x : X | LosesCompactnessAtTop S ι x} ∈ residual X ∧
      {x : X | LosesCompactnessAtBot S ι x} ∈ residual X := by
  have heq : {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x} =
      {x : X | LosesCompactnessAtTop S ι x} ∩ {x : X | LosesCompactnessAtBot S ι x} := rfl
  rw [eulerGenericLossOfCompactnessConjecture_iff, heq, Filter.inter_mem_iff]

/-- In a Baire space, `EulerGenericLossOfCompactnessConjecture` is equivalent to containing a
dense $G_\delta$ set of solutions losing compactness in both time directions. -/
theorem eulerGenericLossOfCompactnessConjecture_iff_exists_dense_isGδ
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericLossOfCompactnessConjecture S ι ↔
      ∃ t ⊆ {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x},
        IsGδ t ∧ Dense t :=
  mem_residual

/-- Under `EulerGenericLossOfCompactnessConjecture`, the set of initial data with compact full
orbits is meagre in `X`. -/
theorem EulerGenericLossOfCompactnessConjecture.isMeagre_hasCompactOrbit
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericLossOfCompactnessConjecture S ι) :
    IsMeagre {x : X | HasCompactOrbit S ι x} := by
  refine Filter.mem_of_superset hconj fun x hx hcomp ↦ ?_
  exact hx.1 hcomp.hasFutureCompactOrbit

/-- Under `EulerGenericLossOfCompactnessConjecture` in a $T_1$ target space, the set of steady
states (fixed points) is meagre in `X`. -/
theorem EulerGenericLossOfCompactnessConjecture.isMeagre_fixedPoints
    {X H : Type*} [TopologicalSpace X] [TopologicalSpace H] [T1Space H]
    {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericLossOfCompactnessConjecture S ι) :
    IsMeagre {x : X | ∀ t : ℝ, S t x = x} :=
  hconj.isMeagre_hasCompactOrbit.mono fun _ hx ↦ fixedPoint_hasCompactOrbit hx

/-- In a Baire space, `EulerGenericLossOfCompactnessConjecture` implies that the set of initial
data losing compactness as $t \to \pm\infty$ is dense in `X`. -/
theorem EulerGenericLossOfCompactnessConjecture.dense
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericLossOfCompactnessConjecture S ι) :
    Dense {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x} :=
  dense_of_mem_residual hconj

/-- In a nonempty Baire space, `EulerGenericLossOfCompactnessConjecture` guarantees the existence
of an initial datum losing compactness in both time directions (in fact inside every nonempty
open set). -/
theorem EulerGenericLossOfCompactnessConjecture.exists_mem_open
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericLossOfCompactnessConjecture S ι) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x := by
  obtain ⟨x, hx, hxU⟩ := hconj.dense.inter_open_nonempty U hU hne
  exact ⟨x, hx, hxU.1, hxU.2⟩

/-- In a nonempty Baire space, `EulerGenericLossOfCompactnessConjecture` implies existence of an
initial state losing compactness as $t \to \pm\infty$. -/
theorem EulerGenericLossOfCompactnessConjecture.exists_losesCompactness
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericLossOfCompactnessConjecture S ι) :
    ∃ x : X, LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x := by
  obtain ⟨x, _, hx⟩ := hconj.exists_mem_open isOpen_univ univ_nonempty
  exact ⟨x, hx⟩

/-- In a nonempty Baire space, if every initial datum has a compact orbit, then
`EulerGenericLossOfCompactnessConjecture` fails. -/
theorem not_eulerGenericLossOfCompactnessConjecture_of_forall_hasCompactOrbit
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X] [TopologicalSpace H]
    {S : ℝ → X → X} {ι : X → H} (hall : ∀ x : X, HasCompactOrbit S ι x) :
    ¬ EulerGenericLossOfCompactnessConjecture S ι := fun hconj ↦ by
  obtain ⟨x, hx⟩ := hconj.exists_losesCompactness
  exact hx.1 (hall x).hasFutureCompactOrbit

/-- **Abstract Shnirelman-type compact-orbit weak limit set predicate.** For an arbitrary
evolution `S : ℝ → X → X` on a topological phase space `X` observed through `ι : X → H` into a
real Hilbert space `H`, asserts that generic (residual / comeagre) initial data have the property
that every state in `weakOmegaLimitSet S ι x` lies on a compact orbit. (This predicate does not
encode the 2D Euler PDE itself, and only quantifies over weak limits represented in `X` via `ι`.)
-/
def EulerGenericCompactOmegaLimitConjecture
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : ℝ → X → X) (ι : X → H) : Prop :=
  {x : X | ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y} ∈ residual X

/-- Definitional unfolding of `EulerGenericCompactOmegaLimitConjecture`. -/
theorem eulerGenericCompactOmegaLimitConjecture_def
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : ℝ → X → X) (ι : X → H) :
    EulerGenericCompactOmegaLimitConjecture S ι =
      ({x : X | ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y} ∈ residual X) := rfl

/-- Characterization of `EulerGenericCompactOmegaLimitConjecture`. -/
@[simp, grind =]
theorem eulerGenericCompactOmegaLimitConjecture_iff
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericCompactOmegaLimitConjecture S ι ↔
      {x : X | ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y} ∈ residual X := Iff.rfl

/-- Filter-eventuality form of `EulerGenericCompactOmegaLimitConjecture`. -/
theorem eulerGenericCompactOmegaLimitConjecture_iff_eventually
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericCompactOmegaLimitConjecture S ι ↔
      ∀ᶠ x in residual X, ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y := Iff.rfl

/-- Splitting `EulerGenericCompactOmegaLimitConjecture` into forward and backward weak
$\omega$-limit residuality statements. -/
theorem eulerGenericCompactOmegaLimitConjecture_iff_top_and_bot
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : ℝ → X → X} {ι : X → H} :
    EulerGenericCompactOmegaLimitConjecture S ι ↔
      {x : X | ∀ y ∈ weakOmegaLimitSetAtTop S ι x, HasCompactOrbit S ι y} ∈ residual X ∧
      {x : X | ∀ y ∈ weakOmegaLimitSetAtBot S ι x, HasCompactOrbit S ι y} ∈ residual X := by
  have heq : {x : X | ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y} =
      {x : X | ∀ y ∈ weakOmegaLimitSetAtTop S ι x, HasCompactOrbit S ι y} ∩
      {x : X | ∀ y ∈ weakOmegaLimitSetAtBot S ι x, HasCompactOrbit S ι y} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_weakOmegaLimitSet_iff_union]
    exact ⟨fun h ↦ ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩,
      fun ⟨h1, h2⟩ y hy ↦ hy.elim (h1 y) (h2 y)⟩
  rw [eulerGenericCompactOmegaLimitConjecture_iff, heq, Filter.inter_mem_iff]

/-- In a Baire space, `EulerGenericCompactOmegaLimitConjecture` implies that the set of initial
data whose weak $\omega$-limit points all lie on compact orbits is dense in `X`. -/
theorem EulerGenericCompactOmegaLimitConjecture.dense
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : ℝ → X → X} {ι : X → H}
    (hconj : EulerGenericCompactOmegaLimitConjecture S ι) :
    Dense {x : X | ∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y} :=
  dense_of_mem_residual hconj

/-- **Joint Baire consequence (generic weak non-recurrence).** If both
`EulerGenericLossOfCompactnessConjecture S ι` and `EulerGenericCompactOmegaLimitConjecture S ι`
hold for `(S, ι)`, then on a residual set of initial data `x : X`, the state `x` cannot lie in
its own weak $\omega$-limit set (`x ∉ weakOmegaLimitSet S ι x`). -/
theorem residual_not_mem_weakOmegaLimitSet_of_conjectures
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : ℝ → X → X} {ι : X → H}
    (h1 : EulerGenericLossOfCompactnessConjecture S ι)
    (h2 : EulerGenericCompactOmegaLimitConjecture S ι) :
    {x : X | x ∉ weakOmegaLimitSet S ι x} ∈ residual X := by
  refine Filter.mem_of_superset (Filter.inter_mem h1 h2) fun x ⟨hloss, hlim⟩ hx ↦ ?_
  exact hloss.1 (hlim x hx).hasFutureCompactOrbit

/-- In a Baire space, the joint validity of `EulerGenericLossOfCompactnessConjecture S ι` and
`EulerGenericCompactOmegaLimitConjecture S ι` yields a dense set of initial data that lose
compactness in both time directions, whose weak $\omega$-limit sets consist solely of
compact-orbit states, and which are not weakly recurrent. -/
theorem dense_lossOfCompactness_and_compactOmegaLimit_of_conjectures
    {X H : Type*} [TopologicalSpace X] [BaireSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : ℝ → X → X} {ι : X → H}
    (h1 : EulerGenericLossOfCompactnessConjecture S ι)
    (h2 : EulerGenericCompactOmegaLimitConjecture S ι) :
    Dense {x : X | LosesCompactnessAtTop S ι x ∧ LosesCompactnessAtBot S ι x ∧
      (∀ y ∈ weakOmegaLimitSet S ι x, HasCompactOrbit S ι y) ∧
      x ∉ weakOmegaLimitSet S ι x} := by
  refine dense_of_mem_residual (Filter.mem_of_superset (Filter.inter_mem h1 h2) fun x hx ↦ ?_)
  exact ⟨hx.1.1, hx.1.2, hx.2, fun hmem ↦ hx.1.1 (hx.2 x hmem).hasFutureCompactOrbit⟩

end Conjectures

/-! ### 5. Concrete 2D Torus Model Flows on `UnitAddTorus (Fin 2)` -/

section Torus2Witnesses

/-- The frequency vector `(n, 0) ∈ ℤ²` along the first coordinate of $\mathbb{T}^2$. -/
def torusFreq0 (n : ℕ) : Fin 2 → ℤ :=
  Pi.single (0 : Fin 2) (n : ℤ)

private lemma torusFreq0_injective : Function.Injective torusFreq0 := by
  intro m n h
  have h0 : torusFreq0 m 0 = torusFreq0 n 0 := congrFun h 0
  simp only [torusFreq0, Pi.single_eq_same] at h0
  exact Nat.cast_injective h0

private lemma torusFreq0_add_self_ne_zero {n : ℕ} (hn : n ≠ 0) :
    torusFreq0 n + torusFreq0 n ≠ 0 := fun h ↦ by
  have h0 : (torusFreq0 n + torusFreq0 n) 0 = 0 := congrFun h 0
  simp only [Pi.add_apply, torusFreq0, Pi.single_eq_same] at h0
  omega

/-- The continuous real cosine mode $x \mapsto \cos(2\pi n x_0)$ on
$\mathbb{T}^2 = \mathrm{UnitAddTorus}\ (\mathrm{Fin}\ 2)$. -/
def torusCosCont (n : ℕ) : C(_root_.UnitAddTorus (Fin 2), ℝ) :=
  ⟨fun x ↦ (_root_.UnitAddTorus.mFourier (torusFreq0 n) x).re,
    Complex.continuous_re.comp (_root_.UnitAddTorus.mFourier (torusFreq0 n)).continuous⟩

/-- Evaluation of `torusCosCont n` on coordinates $(x_0, x_1) \in \mathbb{R}^2$:
`torusCosCont n (x₀, x₁) = Real.cos (2 * Real.pi * n * x₀)`. -/
theorem torusCosCont_coe_apply (n : ℕ) (x : Fin 2 → ℝ) :
    torusCosCont n (fun i ↦ (x i : UnitAddCircle)) = Real.cos (2 * Real.pi * (n : ℝ) * x 0) := by
  have hdef : torusCosCont n (fun i ↦ (x i : UnitAddCircle)) =
      (_root_.UnitAddTorus.mFourier (torusFreq0 n) (fun i ↦ (x i : UnitAddCircle))).re := rfl
  rw [hdef, TauCeti.UnitAddTorus.mFourier_coe_apply]
  have hsum : ∑ i : Fin 2, ((torusFreq0 n i : ℤ) : ℂ) * (x i : ℂ) = ((n : ℝ) * x 0 : ℂ) := by
    rw [Fin.sum_univ_two]
    simp [torusFreq0]
  rw [hsum]
  have hexp : (2 * Real.pi * Complex.I * ((n : ℝ) * x 0 : ℂ) : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x 0 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- The pure cosine Fourier mode $e_n(x) = \cos(2\pi n x_0)$ regarded as an element of
$L^2(\mathbb{T}^2; \mathbb{R}) = \mathrm{Lp}\ \mathbb{R}\ 2\ \mathrm{volume}$. -/
def torusCosMode (n : ℕ) : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))) :=
  ContinuousMap.toLp (E := ℝ) 2 volume ℝ (torusCosCont n)

/-- Definitional unfolding of `torusCosMode`. -/
theorem torusCosMode_def (n : ℕ) :
    torusCosMode n = ContinuousMap.toLp (E := ℝ) 2 volume ℝ (torusCosCont n) := rfl

/-- The $L^2(\mathbb{T}^2)$ inner product against `torusCosMode n` extracts the $(n, 0)$-th real
cosine Fourier coefficient. -/
theorem inner_torusCosMode (n : ℕ)
    (φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :
    ⟪torusCosMode n, φ⟫_ℝ =
      _root_.UnitAddTorus.torusCosCoeff (φ : _root_.UnitAddTorus (Fin 2) → ℝ) (torusFreq0 n) := by
  rw [L2.inner_def, torusCosMode_def, ← _root_.UnitAddTorus.torusCosCoeff_neg,
    _root_.UnitAddTorus.torusCosCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [(torusCosCont n).coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ)]
    with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm, neg_neg]
  rfl

/-- Every nonzero cosine mode `torusCosMode n` ($n \ne 0$) has exact $L^2(\mathbb{T}^2)$ squared
norm `1 / 2`. -/
theorem norm_sq_torusCosMode {n : ℕ} (hn : n ≠ 0) : ‖torusCosMode n‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, torusCosMode_def, ContinuousMap.inner_toLp]
  let F : _root_.UnitAddTorus (Fin 2) → ℂ := fun x ↦
    (1 / 4 : ℂ) * (_root_.UnitAddTorus.mFourier (torusFreq0 n + torusFreq0 n) x + 2 +
      _root_.UnitAddTorus.mFourier (-(torusFreq0 n + torusFreq0 n)) x)
  have hsq : ∀ x : _root_.UnitAddTorus (Fin 2),
      (((torusCosCont n x) * (torusCosCont n x) : ℝ) : ℂ) = F x := fun x ↦ by
    have hval : torusCosCont n x = (_root_.UnitAddTorus.mFourier (torusFreq0 n) x).re := rfl
    have hre : ((_root_.UnitAddTorus.mFourier (torusFreq0 n) x).re : ℂ) =
        (_root_.UnitAddTorus.mFourier (torusFreq0 n) x +
          _root_.UnitAddTorus.mFourier (-torusFreq0 n) x) / 2 := by
      rw [_root_.UnitAddTorus.mFourier_neg, Complex.add_conj]
      push_cast
      ring
    have hprod : _root_.UnitAddTorus.mFourier (torusFreq0 n) x *
        _root_.UnitAddTorus.mFourier (-torusFreq0 n) x = 1 := by
      rw [← _root_.UnitAddTorus.mFourier_add, add_neg_cancel, _root_.UnitAddTorus.mFourier_zero]
      rfl
    have hadd1 : _root_.UnitAddTorus.mFourier (torusFreq0 n + torusFreq0 n) x =
        _root_.UnitAddTorus.mFourier (torusFreq0 n) x *
          _root_.UnitAddTorus.mFourier (torusFreq0 n) x :=
      _root_.UnitAddTorus.mFourier_add
    have hadd2 : _root_.UnitAddTorus.mFourier (-(torusFreq0 n + torusFreq0 n)) x =
        _root_.UnitAddTorus.mFourier (-torusFreq0 n) x *
          _root_.UnitAddTorus.mFourier (-torusFreq0 n) x := by
      rw [neg_add, _root_.UnitAddTorus.mFourier_add]
    dsimp only [F]
    rw [hval, Complex.ofReal_mul, hre, hadd1, hadd2]
    linear_combination (1 / 2 : ℂ) * hprod
  have hint_pos : Integrable (fun x : _root_.UnitAddTorus (Fin 2) ↦
      _root_.UnitAddTorus.mFourier (torusFreq0 n + torusFreq0 n) x) :=
    (_root_.UnitAddTorus.mFourier
      (torusFreq0 n + torusFreq0 n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun x : _root_.UnitAddTorus (Fin 2) ↦
      _root_.UnitAddTorus.mFourier (-(torusFreq0 n + torusFreq0 n)) x) :=
    (_root_.UnitAddTorus.mFourier
      (-(torusFreq0 n + torusFreq0 n))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_two : Integrable (fun _ : _root_.UnitAddTorus (Fin 2) ↦ (2 : ℂ)) :=
    integrable_const (2 : ℂ)
  have hint_sum1 : Integrable (fun x : _root_.UnitAddTorus (Fin 2) ↦
      _root_.UnitAddTorus.mFourier (torusFreq0 n + torusFreq0 n) x + 2) :=
    Integrable.add hint_pos hint_two
  have hint_sum2 : Integrable (fun x : _root_.UnitAddTorus (Fin 2) ↦
      (_root_.UnitAddTorus.mFourier (torusFreq0 n + torusFreq0 n) x + 2) +
        _root_.UnitAddTorus.mFourier (-(torusFreq0 n + torusFreq0 n)) x) :=
    Integrable.add hint_sum1 hint_neg
  have hintF : Integrable F := hint_sum2.const_mul (1 / 4 : ℂ)
  have hintF_val : ∫ x : _root_.UnitAddTorus (Fin 2), F x = (1 / 2 : ℂ) := by
    dsimp only [F]
    rw [integral_const_mul, integral_add hint_sum1 hint_neg,
      integral_add hint_pos hint_two, TauCeti.UnitAddTorus.integral_mFourier,
      TauCeti.UnitAddTorus.integral_mFourier, integral_const]
    have hne1 : torusFreq0 n + torusFreq0 n ≠ 0 := torusFreq0_add_self_ne_zero hn
    have hne2 : -(torusFreq0 n + torusFreq0 n) ≠ 0 := neg_ne_zero.2 hne1
    simp only [hne1, hne2, ↓reduceIte, zero_add, add_zero, probReal_univ, one_smul]
    norm_num
  have hre_eq : (fun x : _root_.UnitAddTorus (Fin 2) ↦
      torusCosCont n x * (starRingEnd ℝ) (torusCosCont n x)) =
      fun x ↦ Complex.reCLM (F x) := by
    ext x
    have hre_cast := congrArg Complex.re (hsq x)
    simpa [conj_trivial] using hre_cast
  rw [hre_eq, Complex.reCLM.integral_comp_comm hintF, hintF_val]
  norm_num

/-- Every nonzero cosine mode `torusCosMode n` ($n \ne 0$) has exact $L^2(\mathbb{T}^2)$ norm
$\sqrt{1/2} > 0$. -/
theorem norm_torusCosMode {n : ℕ} (hn : n ≠ 0) : ‖torusCosMode n‖ = Real.sqrt (1 / 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_torusCosMode hn]

/-- The cosine Fourier modes `torusCosMode n` converge weakly to `0` in $L^2(\mathbb{T}^2;
\mathbb{R})$ as $n \to \infty$ (Riemann–Lebesgue / Parseval decay). -/
theorem tendsto_inner_torusCosMode_zero
    (φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :
    Tendsto (fun n : ℕ ↦ ⟪torusCosMode n, φ⟫_ℝ) atTop (𝓝 0) := by
  simp_rw [inner_torusCosMode]
  have hsum : Summable (fun k : Fin 2 → ℤ ↦
      ‖_root_.UnitAddTorus.torusCosCoeff (φ : _root_.UnitAddTorus (Fin 2) → ℝ) k‖ ^ 2 +
      ‖_root_.UnitAddTorus.torusSinCoeff (φ : _root_.UnitAddTorus (Fin 2) → ℝ) k‖ ^ 2) :=
    (_root_.UnitAddTorus.hasSum_norm_sq_torusCoeff φ).summable
  have hcof : Tendsto (fun k : Fin 2 → ℤ ↦
      ‖_root_.UnitAddTorus.torusCosCoeff (φ : _root_.UnitAddTorus (Fin 2) → ℝ) k‖ ^ 2 +
      ‖_root_.UnitAddTorus.torusSinCoeff (φ : _root_.UnitAddTorus (Fin 2) → ℝ) k‖ ^ 2)
      cofinite (𝓝 0) :=
    hsum.tendsto_cofinite_zero
  have hnat : Tendsto (fun n : ℕ ↦
      ‖_root_.UnitAddTorus.torusCosCoeff
          (φ : _root_.UnitAddTorus (Fin 2) → ℝ) (torusFreq0 n)‖ ^ 2 +
      ‖_root_.UnitAddTorus.torusSinCoeff
          (φ : _root_.UnitAddTorus (Fin 2) → ℝ) (torusFreq0 n)‖ ^ 2) atTop (𝓝 0) :=
    hcof.comp (torusFreq0_injective.tendsto_cofinite.comp Nat.cofinite_eq_atTop.ge)
  have hsq : Tendsto (fun n : ℕ ↦
      ‖_root_.UnitAddTorus.torusCosCoeff
          (φ : _root_.UnitAddTorus (Fin 2) → ℝ) (torusFreq0 n)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ le_add_of_nonneg_right (sq_nonneg _)) hnat
  have habs : Tendsto (fun n : ℕ ↦
      ‖_root_.UnitAddTorus.torusCosCoeff
          (φ : _root_.UnitAddTorus (Fin 2) → ℝ) (torusFreq0 n)‖) atTop (𝓝 0) := by
    have hsqrt := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero, abs_abs] at hsqrt ⊢
    exact hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.2 habs

/-- The sequence $\{e_{n+1}\}_{n \in \mathbb{N}}$ of pure cosine modes is bounded in
$L^2(\mathbb{T}^2; \mathbb{R})$. -/
theorem isBounded_range_torusCosMode :
    Bornology.IsBounded (range fun n : ℕ ↦ torusCosMode (n + 1)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (1 / 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [Metric.mem_closedBall, dist_zero_right, norm_torusCosMode (Nat.succ_ne_zero n)]

/-- **Concrete $L^2(\mathbb{T}^2)$ non-precompactness witness.** The bounded, weakly null
oscillation sequence `fun n ↦ torusCosMode (n + 1)` on `UnitAddTorus (Fin 2)` fails norm
precompactness in `Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2)))`. -/
theorem not_isCompact_closure_range_torusCosMode :
    ¬ IsCompact (closure (range fun n : ℕ ↦ torusCosMode (n + 1))) :=
  not_isCompact_closure_of_tendsto_weak_of_norm_sub_ge (y := 0) (r := Real.sqrt (1 / 2))
    (Real.sqrt_pos.2 (by norm_num))
    (fun φ ↦ by
      simpa only [Function.comp_def, inner_zero_left] using
        (tendsto_inner_torusCosMode_zero φ).comp (tendsto_add_atTop_nat 1))
    (fun n ↦ by rw [sub_zero, norm_torusCosMode (Nat.succ_ne_zero n)])

/-- Concrete positive witness for `HasCompactOrbit` on
`Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 2)))`: every state (and in particular the nonzero
mode `torusCosMode 1`) has a compact orbit under the stationary flow `fun _ x ↦ x`. -/
theorem hasCompactOrbit_stationary_torus2
    (x : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :
    HasCompactOrbit
      (fun (_ : ℝ) (u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦ u) id x :=
  fixedPoint_hasCompactOrbit fun _ ↦ rfl

/-- The stationary flow on $L^2(\mathbb{T}^2; \mathbb{R})$ satisfies Shnirelman's conjecture
(`EulerGenericCompactOmegaLimitConjecture`). -/
theorem eulerGenericCompactOmegaLimitConjecture_stationary_torus2 :
    EulerGenericCompactOmegaLimitConjecture
      (fun (_ : ℝ) (u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦ u) id := by
  rw [eulerGenericCompactOmegaLimitConjecture_iff]
  have huniv : {x : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))) |
      ∀ y ∈ weakOmegaLimitSet (fun _ u ↦ u) id x, HasCompactOrbit (fun _ u ↦ u) id y} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro y _
    exact hasCompactOrbit_stationary_torus2 y
  rw [huniv]
  exact Filter.univ_mem

/-- The stationary flow on $L^2(\mathbb{T}^2; \mathbb{R})$ refutes Šverák's conjecture
(`EulerGenericLossOfCompactnessConjecture`), establishing non-tautology on the canonical 2D torus
Hilbert space. -/
theorem not_eulerGenericLossOfCompactnessConjecture_stationary_torus2 :
    ¬ EulerGenericLossOfCompactnessConjecture
      (fun (_ : ℝ) (u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦ u) id :=
  not_eulerGenericLossOfCompactnessConjecture_of_forall_hasCompactOrbit
    hasCompactOrbit_stationary_torus2

private lemma tendsto_natFloor_abs_atTop :
    Tendsto (fun t : ℝ ↦ Nat.floor |t| + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℝ), fun t ht ↦ ?_⟩
  have h1 : (b : ℝ) ≤ |t| := ht.trans (le_abs_self t)
  exact (Nat.le_floor h1).trans (Nat.le_succ _)

private lemma tendsto_natFloor_abs_atBot :
    Tendsto (fun t : ℝ ↦ Nat.floor |t| + 1) atBot atTop := by
  have h := tendsto_natFloor_abs_atTop.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, abs_neg] using h

/-- The weak-to-zero Fourier-mode oscillation flow
$(t, u) \mapsto u + \cos(2\pi (\lfloor |t| \rfloor + 1) x_0)$ on $L^2(\mathbb{T}^2; \mathbb{R})$
loses compactness as $t \to +\infty$ and as $t \to -\infty$ for every initial datum `u`. -/
theorem losesCompactness_fourierOscillation_torus2
    (u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :
    LosesCompactnessAtTop
        (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
          v + torusCosMode (Nat.floor |t| + 1)) id u ∧
      LosesCompactnessAtBot
        (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
          v + torusCosMode (Nat.floor |t| + 1)) id u := by
  have hweak_top : ∀ φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))),
      Tendsto (fun t : ℝ ↦ ⟪u + torusCosMode (Nat.floor |t| + 1), φ⟫_ℝ) atTop (𝓝 ⟪u, φ⟫_ℝ) := by
    intro φ
    simp_rw [inner_add_left]
    simpa only [Function.comp_def, add_zero] using
      tendsto_const_nhds.add ((tendsto_inner_torusCosMode_zero φ).comp tendsto_natFloor_abs_atTop)
  have hweak_bot : ∀ φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))),
      Tendsto (fun t : ℝ ↦ ⟪u + torusCosMode (Nat.floor |t| + 1), φ⟫_ℝ) atBot (𝓝 ⟪u, φ⟫_ℝ) := by
    intro φ
    simp_rw [inner_add_left]
    simpa only [Function.comp_def, add_zero] using
      tendsto_const_nhds.add ((tendsto_inner_torusCosMode_zero φ).comp tendsto_natFloor_abs_atBot)
  have hsep : ∀ t : ℝ, Real.sqrt (1 / 2) ≤ ‖u + torusCosMode (Nat.floor |t| + 1) - u‖ := fun t ↦ by
    rw [add_sub_cancel_left, norm_torusCosMode (Nat.succ_ne_zero _)]
  exact ⟨tendsto_weak_losesCompactnessAtTop_of_norm_sub_ge (y := u)
      (Real.sqrt_pos.2 (by norm_num)) hweak_top (fun t _ ↦ hsep t),
    tendsto_weak_losesCompactnessAtBot_of_norm_sub_ge (y := u)
      (Real.sqrt_pos.2 (by norm_num)) hweak_bot (fun t _ ↦ hsep t)⟩

/-- Positive `[Nontrivial]` witness for Šverák's conjecture on $L^2(\mathbb{T}^2; \mathbb{R})$:
the Fourier-mode oscillation flow loses compactness at $t \to \pm\infty$ for every initial datum,
hence on a residual set. -/
theorem eulerGenericLossOfCompactnessConjecture_fourierOscillation_torus2 :
    EulerGenericLossOfCompactnessConjecture
      (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
        v + torusCosMode (Nat.floor |t| + 1)) id := by
  rw [eulerGenericLossOfCompactnessConjecture_iff]
  have huniv : {u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))) |
      LosesCompactnessAtTop
        (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
          v + torusCosMode (Nat.floor |t| + 1)) id u ∧
      LosesCompactnessAtBot
        (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
          v + torusCosMode (Nat.floor |t| + 1)) id u} = univ := by
    ext u
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact losesCompactness_fourierOscillation_torus2 u
  rw [huniv]
  exact Filter.univ_mem

/-- Negative `[Nontrivial]` witness for Shnirelman's conjecture on $L^2(\mathbb{T}^2; \mathbb{R})$:
under the Fourier-mode oscillation flow every initial datum belongs to its own weak $\omega$-limit
set yet fails to have a compact orbit. -/
theorem not_eulerGenericCompactOmegaLimitConjecture_fourierOscillation_torus2 :
    ¬ EulerGenericCompactOmegaLimitConjecture
      (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
        v + torusCosMode (Nat.floor |t| + 1)) id := by
  intro hconj
  obtain ⟨u, _, hu⟩ := hconj.dense.inter_open_nonempty univ isOpen_univ univ_nonempty
  have hmem : u ∈ weakOmegaLimitSet
      (fun (t : ℝ) (v : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) ↦
        v + torusCosMode (Nat.floor |t| + 1)) id u := by
    refine Or.inl ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop, fun φ ↦ ?_⟩
    simp_rw [id_eq, inner_add_left]
    simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.add
      ((tendsto_inner_torusCosMode_zero φ).comp
        (tendsto_natFloor_abs_atTop.comp tendsto_natCast_atTop_atTop))
  exact (losesCompactness_fourierOscillation_torus2 u).1 (hu u hmem).hasFutureCompactOrbit

/-- Relaxation-to-zero evolution on $L^2(\mathbb{T}^2; \mathbb{R})$ fixing `0` and sending every
nonzero state to `torusCosMode (⌊|t|⌋₊ + 1)`. -/
def relaxationFlowTorus2 (t : ℝ)
    (u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :
    Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))) :=
  by classical exact if u = 0 then 0 else torusCosMode (Nat.floor |t| + 1)

private lemma relaxationFlowTorus2_zero (t : ℝ) : relaxationFlowTorus2 t 0 = 0 := by
  simp [relaxationFlowTorus2]

private lemma relaxationFlowTorus2_of_ne_zero (t : ℝ)
    {u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))} (hu : u ≠ 0) :
    relaxationFlowTorus2 t u = torusCosMode (Nat.floor |t| + 1) := by
  simp [relaxationFlowTorus2, hu]

/-- **Joint consistency witness on $L^2(\mathbb{T}^2; \mathbb{R})$.** The relaxation-to-zero
evolution sending `0` to `0` and every nonzero `u` to the weak-to-zero cosine oscillation
`torusCosMode (⌊|t|⌋₊ + 1)` simultaneously satisfies BOTH Šverák's conjecture (on the dense open
residual set `{0}ᶜ`) and Shnirelman's conjecture (since every weak $\omega$-limit set equals `{0}`,
which is a steady state with a compact orbit). -/
theorem eulerGenericLossOfCompactnessConjecture_and_compactOmegaLimit_torus2 :
    EulerGenericLossOfCompactnessConjecture relaxationFlowTorus2 id ∧
      EulerGenericCompactOmegaLimitConjecture relaxationFlowTorus2 id := by
  have hmode_ne : torusCosMode 1 ≠ 0 := fun h ↦ by
    have hsq := norm_sq_torusCosMode (n := 1) one_ne_zero
    rw [h, norm_zero] at hsq
    norm_num at hsq
  have hopen_compl : IsOpen ({(0 : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))))}ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hdense_compl :
      Dense ({(0 : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))))}ᶜ) := by
    rw [Metric.dense_iff]
    intro x ε hε
    by_cases hx : x = 0
    · subst hx
      let c : ℝ := ε / (2 * ‖torusCosMode 1‖)
      have hnpos : 0 < ‖torusCosMode 1‖ := norm_pos_iff.2 hmode_ne
      have hcpos : 0 < c := by positivity
      refine ⟨c • torusCosMode 1, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hcpos.le]
        have heq : c * ‖torusCosMode 1‖ = ε / 2 := by
          dsimp only [c]; field_simp [hnpos.ne']
        linarith
      · exact smul_ne_zero hcpos.ne' hmode_ne
    · exact ⟨x, Metric.mem_ball_self hε, hx⟩
  have hres_compl :
      ({(0 : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))))}ᶜ) ∈
        residual (Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))) :=
    residual_of_dense_open hopen_compl hdense_compl
  have hzero_compact : HasCompactOrbit relaxationFlowTorus2 id 0 :=
    fixedPoint_hasCompactOrbit relaxationFlowTorus2_zero
  have hweak_zero_top :
      ∀ (u φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))), u ≠ 0 →
        Tendsto (fun t : ℝ ↦ ⟪relaxationFlowTorus2 t u, φ⟫_ℝ) atTop
          (𝓝 ⟪(0 : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))), φ⟫_ℝ) := by
    intro u φ hu
    simp_rw [relaxationFlowTorus2_of_ne_zero _ hu, inner_zero_left]
    exact (tendsto_inner_torusCosMode_zero φ).comp tendsto_natFloor_abs_atTop
  have hweak_zero_bot :
      ∀ (u φ : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))), u ≠ 0 →
        Tendsto (fun t : ℝ ↦ ⟪relaxationFlowTorus2 t u, φ⟫_ℝ) atBot
          (𝓝 ⟪(0 : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2)))), φ⟫_ℝ) := by
    intro u φ hu
    simp_rw [relaxationFlowTorus2_of_ne_zero _ hu, inner_zero_left]
    exact (tendsto_inner_torusCosMode_zero φ).comp tendsto_natFloor_abs_atBot
  refine ⟨Filter.mem_of_superset hres_compl fun u hu ↦ ?_, ?_⟩
  · have hu' : u ≠ 0 := hu
    refine ⟨tendsto_zero_weak_losesCompactness_of_norm_eq (r := Real.sqrt (1 / 2))
        (Real.sqrt_pos.2 (by norm_num))
        (fun t ↦ by
          rw [id_eq, relaxationFlowTorus2_of_ne_zero t hu', norm_torusCosMode (Nat.succ_ne_zero _)])
        (fun φ ↦ by simpa only [id_eq, inner_zero_left] using hweak_zero_top u φ hu'),
      tendsto_zero_weak_losesCompactnessAtBot_of_norm_eq (r := Real.sqrt (1 / 2))
        (Real.sqrt_pos.2 (by norm_num))
        (fun t ↦ by
          rw [id_eq, relaxationFlowTorus2_of_ne_zero t hu', norm_torusCosMode (Nat.succ_ne_zero _)])
        (fun φ ↦ by simpa only [id_eq, inner_zero_left] using hweak_zero_bot u φ hu')⟩
  · rw [eulerGenericCompactOmegaLimitConjecture_iff]
    have huniv : {u : Lp ℝ 2 (volume : Measure (_root_.UnitAddTorus (Fin 2))) |
        ∀ y ∈ weakOmegaLimitSet relaxationFlowTorus2 id u,
          HasCompactOrbit relaxationFlowTorus2 id y} = univ := by
      ext u
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro y hy
      have hy0 : y = 0 := by
        by_cases hu : u = 0
        · subst hu
          have hset := weakOmegaLimitSet_of_fixedPoint (S := relaxationFlowTorus2) (ι := id)
            Function.injective_id relaxationFlowTorus2_zero
          rw [hset] at hy
          exact mem_singleton_iff.1 hy
        · rcases mem_weakOmegaLimitSet_iff_union.1 hy with htop | hbot
          · have hset := weakOmegaLimitSetAtTop_eq_singleton_of_tendsto_weak
              (S := relaxationFlowTorus2) (ι := id) (x := u) (y := 0)
              Function.injective_id (fun φ ↦ by simpa only [id_eq] using hweak_zero_top u φ hu)
            rw [hset] at htop
            exact mem_singleton_iff.1 htop
          · have hset := weakOmegaLimitSetAtBot_eq_singleton_of_tendsto_weak
              (S := relaxationFlowTorus2) (ι := id) (x := u) (y := 0)
              Function.injective_id (fun φ ↦ by simpa only [id_eq] using hweak_zero_bot u φ hu)
            rw [hset] at hbot
            exact mem_singleton_iff.1 hbot
      subst hy0
      exact hzero_compact
    rw [huniv]
    exact Filter.univ_mem

end Torus2Witnesses

end PDE
