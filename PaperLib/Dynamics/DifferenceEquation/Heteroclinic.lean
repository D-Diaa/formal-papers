module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Discrete-Time Heteroclinic Cycles, Networks, and Fragmentary Asymptotic Stability

This module develops discrete-time heteroclinic dynamics and Podvigina's transition-matrix
criterion for fragmentary asymptotic stability (FAS):

1. **Bi-infinite orbits and heteroclinic connections**: `Dynamics.IsBiInfiniteOrbit`,
   `Dynamics.IsHeteroclinicConnection`, shift invariance, and preservation under continuous
   semiconjugacies (`Dynamics.IsHeteroclinicConnection.of_continuous_semiconj`).
2. **Heteroclinic cycles and networks**: `Dynamics.HeteroclinicCycle` with forward invariance of
   `Dynamics.HeteroclinicCycle.carrierSet`, and `Dynamics.IsHeteroclinicNetwork` with cycle
   extraction (`Dynamics.IsHeteroclinicNetwork.exists_heteroclinicCycle`).
3. **Local basins and fragmentary asymptotic stability**: `Dynamics.localBasin` and
   `Dynamics.IsFragmentarilyAsymptoticallyStable` measuring positive Lebesgue measure of
   trajectories remaining within distance `δ` and converging to an invariant set `H ⊆ ℝ^N`.
4. **Podvigina's transition-matrix FAS criterion**: `Dynamics.HasLogPoincareTransition` models
   logarithmic return maps near a heteroclinic cycle or network with transition matrix `M`, and
   `Dynamics.isFragmentarilyAsymptoticallyStable_of_hasLogPoincareTransition` establishes FAS
   whenever `M` has a simple dominant real eigenvalue `lamMax > 1` with a strictly positive
   eigenvector `v_max`.
5. **Nontrivial `Fin 2 → ℝ` witnesses**: explicit positive and negative witnesses demonstrating
   non-vacuity and sharpness on `Fin 2 → ℝ`.

## Main declarations

- `Dynamics.IsBiInfiniteOrbit`, `Dynamics.isBiInfiniteOrbit_def`, `Dynamics.isBiInfiniteOrbit_iff`,
  `Dynamics.IsBiInfiniteOrbit.apply`, `Dynamics.IsBiInfiniteOrbit.iterate_add`,
  `Dynamics.IsBiInfiniteOrbit.shift`.
- `Dynamics.IsHeteroclinicConnection`, `Dynamics.isHeteroclinicConnection_def`,
  `Dynamics.isHeteroclinicConnection_iff`,
  `Dynamics.IsHeteroclinicConnection.of_continuous_semiconj`.
- `Dynamics.HeteroclinicCycle`, `Dynamics.HeteroclinicCycle.isHeteroclinicConnection`,
  `Dynamics.HeteroclinicCycle.carrierSet`, `Dynamics.HeteroclinicCycle.carrierSet_def`,
  `Dynamics.HeteroclinicCycle.mapsTo_carrierSet`.
- `Dynamics.IsHeteroclinicNetwork`, `Dynamics.isHeteroclinicNetwork_def`,
  `Dynamics.isHeteroclinicNetwork_iff`, `Dynamics.IsHeteroclinicNetwork.exists_heteroclinicCycle`.
- `Dynamics.localBasin`, `Dynamics.localBasin_def`, `Dynamics.mem_localBasin_iff`,
  `Dynamics.localBasin_mono`, `Dynamics.localBasin_eq_empty_of_nonpos`,
  `Dynamics.IsFragmentarilyAsymptoticallyStable`,
  `Dynamics.isFragmentarilyAsymptoticallyStable_def`,
  `Dynamics.isFragmentarilyAsymptoticallyStable_iff`,
  `Dynamics.IsFragmentarilyAsymptoticallyStable.mapsTo`,
  `Dynamics.IsFragmentarilyAsymptoticallyStable.volume_localBasin_pos`.
- `Dynamics.HasLogPoincareTransition`, `Dynamics.hasLogPoincareTransition_def`,
  `Dynamics.isFragmentarilyAsymptoticallyStable_of_hasLogPoincareTransition`,
  `Dynamics.isFragmentarilyAsymptoticallyStable_finTwo_quadratic_half`,
  `Dynamics.exists_isFragmentarilyAsymptoticallyStable_finTwo`,
  `Dynamics.not_isFragmentarilyAsymptoticallyStable_two_smul_finTwo`,
  `Dynamics.exists_not_isFragmentarilyAsymptoticallyStable_finTwo`.
-/

public section

open Filter MeasureTheory
open scoped Topology Matrix ENNReal

namespace Dynamics

/-! ### 1. Bi-infinite orbits and heteroclinic connections -/

section BiInfiniteOrbit

variable {α : Type*}

/-- A bi-infinite sequence `x : ℤ → α` is a **bi-infinite orbit** of `g : α → α` if
`x (i + 1) = g (x i)` for every `i : ℤ`. -/
@[expose] def IsBiInfiniteOrbit (g : α → α) (x : ℤ → α) : Prop :=
  ∀ i : ℤ, x (i + 1) = g (x i)

/-- Definitional equality for `Dynamics.IsBiInfiniteOrbit`. -/
theorem isBiInfiniteOrbit_def (g : α → α) (x : ℤ → α) :
    IsBiInfiniteOrbit g x = ∀ i : ℤ, x (i + 1) = g (x i) := rfl

@[simp, grind =]
theorem isBiInfiniteOrbit_iff {g : α → α} {x : ℤ → α} :
    IsBiInfiniteOrbit g x ↔ ∀ i : ℤ, x (i + 1) = g (x i) := Iff.rfl

/-- One-step evaluation along a bi-infinite orbit. -/
theorem IsBiInfiniteOrbit.apply {g : α → α} {x : ℤ → α} (hx : IsBiInfiniteOrbit g x) (i : ℤ) :
    x (i + 1) = g (x i) := hx i

/-- Forward iteration along a bi-infinite orbit: `x (i + n) = g^[n] (x i)` for all `n : ℕ`. -/
theorem IsBiInfiniteOrbit.iterate_add {g : α → α} {x : ℤ → α} (hx : IsBiInfiniteOrbit g x)
    (i : ℤ) (n : ℕ) : x (i + n) = g^[n] (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hx.apply, ih, Function.iterate_succ_apply']

/-- Time translation of a bi-infinite orbit is again a bi-infinite orbit. -/
theorem IsBiInfiniteOrbit.shift {g : α → α} {x : ℤ → α} (hx : IsBiInfiniteOrbit g x) (k : ℤ) :
    IsBiInfiniteOrbit g (fun i ↦ x (i + k)) := by
  intro i
  have h := hx (i + k)
  rwa [add_right_comm] at h

end BiInfiniteOrbit

/-! ### 2. Heteroclinic connections, cycles, and networks -/

section HeteroclinicStructures

variable {α : Type*} [TopologicalSpace α]

/-- A **heteroclinic connection** from `ζ₁` to `ζ₂` under `g : α → α` consists of two fixed
points `ζ₁, ζ₂` together with a bi-infinite orbit `x : ℤ → α` converging to `ζ₁` as `i → -∞` and
to `ζ₂` as `i → +∞`. -/
@[expose] def IsHeteroclinicConnection (g : α → α) (ζ₁ ζ₂ : α) : Prop :=
  Function.IsFixedPt g ζ₁ ∧ Function.IsFixedPt g ζ₂ ∧
    ∃ x : ℤ → α, IsBiInfiniteOrbit g x ∧
      Tendsto x atBot (𝓝 ζ₁) ∧ Tendsto x atTop (𝓝 ζ₂)

/-- Definitional equality for `Dynamics.IsHeteroclinicConnection`. -/
theorem isHeteroclinicConnection_def (g : α → α) (ζ₁ ζ₂ : α) :
    IsHeteroclinicConnection g ζ₁ ζ₂ =
      (Function.IsFixedPt g ζ₁ ∧ Function.IsFixedPt g ζ₂ ∧
        ∃ x : ℤ → α, IsBiInfiniteOrbit g x ∧
          Tendsto x atBot (𝓝 ζ₁) ∧ Tendsto x atTop (𝓝 ζ₂)) := rfl

@[simp, grind =]
theorem isHeteroclinicConnection_iff {g : α → α} {ζ₁ ζ₂ : α} :
    IsHeteroclinicConnection g ζ₁ ζ₂ ↔
      Function.IsFixedPt g ζ₁ ∧ Function.IsFixedPt g ζ₂ ∧
        ∃ x : ℤ → α, IsBiInfiniteOrbit g x ∧
          Tendsto x atBot (𝓝 ζ₁) ∧ Tendsto x atTop (𝓝 ζ₂) := Iff.rfl

/-- Continuous semiconjugacy `φ ∘ g = f ∘ φ` maps heteroclinic connections of `g` to heteroclinic
connections of `f`. -/
theorem IsHeteroclinicConnection.of_continuous_semiconj
    {β : Type*} [TopologicalSpace β] {g : α → α} {f : β → β} {φ : α → β}
    (hcont : Continuous φ) (hconj : Function.Semiconj φ g f)
    {ζ₁ ζ₂ : α} (hconn : IsHeteroclinicConnection g ζ₁ ζ₂) :
    IsHeteroclinicConnection f (φ ζ₁) (φ ζ₂) := by
  obtain ⟨hζ₁, hζ₂, x, hx_orb, hx_bot, hx_top⟩ := hconn
  refine ⟨?_, ?_, φ ∘ x, fun i ↦ ?_,
    hcont.continuousAt.tendsto.comp hx_bot, hcont.continuousAt.tendsto.comp hx_top⟩
  · rw [Function.IsFixedPt, ← hconj ζ₁, hζ₁.eq]
  · rw [Function.IsFixedPt, ← hconj ζ₂, hζ₂.eq]
  · simp [Function.comp_apply, hx_orb.apply i, hconj (x i)]

/-- A discrete-time **heteroclinic cycle** of length `length ≥ 1` for `g : α → α` consists of
fixed points `pt 0, ..., pt (length - 1)` connected cyclically by bi-infinite orbits `orbit k`
tending to `pt k` as `i → -∞` and to `pt ((k + 1) mod length)` as `i → +∞`. -/
structure HeteroclinicCycle (g : α → α) where
  /-- Number of equilibria in the cycle. -/
  length : ℕ
  /-- Positivity of the cycle length. -/
  length_pos : 0 < length
  /-- Sequence of equilibria along the cycle. -/
  pt : Fin length → α
  /-- Connecting bi-infinite orbits between consecutive equilibria. -/
  orbit : Fin length → ℤ → α
  /-- Each vertex `pt k` is a fixed point of `g`. -/
  isFixedPt_pt : ∀ k : Fin length, Function.IsFixedPt g (pt k)
  /-- Each connecting sequence `orbit k` is a bi-infinite orbit of `g`. -/
  isBiInfiniteOrbit_orbit : ∀ k : Fin length, IsBiInfiniteOrbit g (orbit k)
  /-- Backward convergence `orbit k i → pt k` as `i → -∞`. -/
  tendsto_atBot : ∀ k : Fin length, Tendsto (orbit k) atBot (𝓝 (pt k))
  /-- Forward convergence `orbit k i → pt ((k + 1) mod length)` as `i → +∞`. -/
  tendsto_atTop : ∀ k : Fin length,
    Tendsto (orbit k) atTop (𝓝 (pt ⟨(k.1 + 1) % length, Nat.mod_lt _ length_pos⟩))

/-- Each step `k` of a `HeteroclinicCycle` defines a heteroclinic connection from `pt k` to
`pt ((k + 1) mod length)`. -/
theorem HeteroclinicCycle.isHeteroclinicConnection {g : α → α} (c : HeteroclinicCycle g)
    (k : Fin c.length) :
    IsHeteroclinicConnection g (c.pt k)
      (c.pt ⟨(k.1 + 1) % c.length, Nat.mod_lt _ c.length_pos⟩) :=
  ⟨c.isFixedPt_pt k, c.isFixedPt_pt _, c.orbit k, c.isBiInfiniteOrbit_orbit k,
    c.tendsto_atBot k, c.tendsto_atTop k⟩

/-- The invariant carrier set of a heteroclinic cycle `c`, defined as the union of its equilibria
and all points along its connecting bi-infinite orbits. -/
@[expose] def HeteroclinicCycle.carrierSet {g : α → α} (c : HeteroclinicCycle g) : Set α :=
  Set.range c.pt ∪ ⋃ k, Set.range (c.orbit k)

/-- Definitional equality for `Dynamics.HeteroclinicCycle.carrierSet`. -/
theorem HeteroclinicCycle.carrierSet_def {g : α → α} (c : HeteroclinicCycle g) :
    c.carrierSet = Set.range c.pt ∪ ⋃ k, Set.range (c.orbit k) := rfl

/-- The carrier set of any heteroclinic cycle is forward invariant under `g`. -/
theorem HeteroclinicCycle.mapsTo_carrierSet {g : α → α} (c : HeteroclinicCycle g) :
    Set.MapsTo g c.carrierSet c.carrierSet := by
  rintro y (⟨k, rfl⟩ | hy)
  · exact Or.inl ⟨k, (c.isFixedPt_pt k).eq.symm⟩
  · rw [Set.mem_iUnion] at hy
    obtain ⟨k, i, rfl⟩ := hy
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, i + 1, ?_⟩)
    exact (c.isBiInfiniteOrbit_orbit k).apply i

/-- A **heteroclinic network** for `g : α → α` on a vertex set `vertices` and edge relation
`edges` consists of fixed-point vertices, heteroclinic connections along every edge, and at least
one closed directed cycle of edges. -/
@[expose] def IsHeteroclinicNetwork (g : α → α) (vertices : Set α) (edges : α → α → Prop) : Prop :=
  (∀ ζ ∈ vertices, Function.IsFixedPt g ζ) ∧
    (∀ ζ₁ ζ₂, edges ζ₁ ζ₂ →
      ζ₁ ∈ vertices ∧ ζ₂ ∈ vertices ∧ IsHeteroclinicConnection g ζ₁ ζ₂) ∧
    ∃ (M : ℕ) (hM : 0 < M) (γ : Fin M → α),
      (∀ k, γ k ∈ vertices) ∧
      ∀ k : Fin M, edges (γ k) (γ ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩)

/-- Definitional equality for `Dynamics.IsHeteroclinicNetwork`. -/
theorem isHeteroclinicNetwork_def (g : α → α) (vertices : Set α) (edges : α → α → Prop) :
    IsHeteroclinicNetwork g vertices edges =
      ((∀ ζ ∈ vertices, Function.IsFixedPt g ζ) ∧
        (∀ ζ₁ ζ₂, edges ζ₁ ζ₂ →
          ζ₁ ∈ vertices ∧ ζ₂ ∈ vertices ∧ IsHeteroclinicConnection g ζ₁ ζ₂) ∧
        ∃ (M : ℕ) (hM : 0 < M) (γ : Fin M → α),
          (∀ k, γ k ∈ vertices) ∧
          ∀ k : Fin M, edges (γ k) (γ ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩)) := rfl

@[simp, grind =]
theorem isHeteroclinicNetwork_iff {g : α → α} {vertices : Set α} {edges : α → α → Prop} :
    IsHeteroclinicNetwork g vertices edges ↔
      (∀ ζ ∈ vertices, Function.IsFixedPt g ζ) ∧
        (∀ ζ₁ ζ₂, edges ζ₁ ζ₂ →
          ζ₁ ∈ vertices ∧ ζ₂ ∈ vertices ∧ IsHeteroclinicConnection g ζ₁ ζ₂) ∧
        ∃ (M : ℕ) (hM : 0 < M) (γ : Fin M → α),
          (∀ k, γ k ∈ vertices) ∧
          ∀ k : Fin M, edges (γ k) (γ ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩) := Iff.rfl

/-- Every heteroclinic network contains at least one heteroclinic cycle. -/
theorem IsHeteroclinicNetwork.exists_heteroclinicCycle {g : α → α}
    {vertices : Set α} {edges : α → α → Prop}
    (hnet : IsHeteroclinicNetwork g vertices edges) :
    Nonempty (HeteroclinicCycle g) := by
  obtain ⟨hvert, hedge, M, hM, γ, hγ_mem, hγ_edge⟩ := hnet
  have hconn : ∀ k : Fin M,
      ∃ x : ℤ → α, IsBiInfiniteOrbit g x ∧
        Tendsto x atBot (𝓝 (γ k)) ∧
        Tendsto x atTop (𝓝 (γ ⟨(k.1 + 1) % M, Nat.mod_lt _ hM⟩)) := fun k ↦
    (hedge _ _ (hγ_edge k)).2.2.2.2
  choose orb horb hbot htop using hconn
  exact ⟨⟨M, hM, γ, orb, fun k ↦ hvert _ (hγ_mem k), horb, hbot, htop⟩⟩

end HeteroclinicStructures

/-! ### 3. Local basins and fragmentary asymptotic stability -/

section FragmentaryStability

/-- The **δ-local basin of attraction** of `H : Set E` under `g : E → E` consists of all points
`x : E` whose entire forward orbit stays within distance `< δ` of `H` and satisfies
`Metric.infDist (g^[i] x) H → 0` as `i → ∞`. -/
@[expose] noncomputable def localBasin {E : Type*} [PseudoMetricSpace E]
    (g : E → E) (H : Set E) (δ : ℝ) : Set E :=
  {x : E | (∀ i : ℕ, Metric.infDist (g^[i] x) H < δ) ∧
    Tendsto (fun i : ℕ ↦ Metric.infDist (g^[i] x) H) atTop (𝓝 0)}

/-- Definitional equality for `Dynamics.localBasin`. -/
theorem localBasin_def {E : Type*} [PseudoMetricSpace E]
    (g : E → E) (H : Set E) (δ : ℝ) :
    localBasin g H δ =
      {x : E | (∀ i : ℕ, Metric.infDist (g^[i] x) H < δ) ∧
        Tendsto (fun i : ℕ ↦ Metric.infDist (g^[i] x) H) atTop (𝓝 0)} := rfl

@[simp, grind =]
theorem mem_localBasin_iff {E : Type*} [PseudoMetricSpace E]
    {g : E → E} {H : Set E} {δ : ℝ} {x : E} :
    x ∈ localBasin g H δ ↔
      (∀ i : ℕ, Metric.infDist (g^[i] x) H < δ) ∧
        Tendsto (fun i : ℕ ↦ Metric.infDist (g^[i] x) H) atTop (𝓝 0) := Iff.rfl

/-- Monotonicity of `localBasin` in the radius parameter `δ`. -/
theorem localBasin_mono {E : Type*} [PseudoMetricSpace E]
    (g : E → E) (H : Set E) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    localBasin g H δ₁ ⊆ localBasin g H δ₂ := fun _ hx ↦
  ⟨fun i ↦ (hx.1 i).trans_le hδ, hx.2⟩

/-- For nonpositive `δ ≤ 0`, `localBasin g H δ` is empty. -/
theorem localBasin_eq_empty_of_nonpos {E : Type*} [PseudoMetricSpace E]
    (g : E → E) (H : Set E) {δ : ℝ} (hδ : δ ≤ 0) :
    localBasin g H δ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_localBasin_iff, not_and]
  intro hlt
  linarith [hlt 0, Metric.infDist_nonneg (x := g^[0] x) (s := H)]

/-- A forward-invariant set `H : Set (Fin N → ℝ)` is **fragmentarily asymptotically stable** under
`g : (Fin N → ℝ) → (Fin N → ℝ)` if `g` maps `H` into `H` and for every `δ > 0`, the `δ`-local
basin of attraction `localBasin g H δ` has strictly positive Lebesgue measure. -/
@[expose] def IsFragmentarilyAsymptoticallyStable {N : ℕ}
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (H : Set (Fin N → ℝ)) : Prop :=
  Set.MapsTo g H H ∧ ∀ δ : ℝ, 0 < δ → 0 < volume (localBasin g H δ)

/-- Definitional equality for `Dynamics.IsFragmentarilyAsymptoticallyStable`. -/
theorem isFragmentarilyAsymptoticallyStable_def {N : ℕ}
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (H : Set (Fin N → ℝ)) :
    IsFragmentarilyAsymptoticallyStable g H =
      (Set.MapsTo g H H ∧ ∀ δ : ℝ, 0 < δ → 0 < volume (localBasin g H δ)) := rfl

@[simp, grind =]
theorem isFragmentarilyAsymptoticallyStable_iff {N : ℕ}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} {H : Set (Fin N → ℝ)} :
    IsFragmentarilyAsymptoticallyStable g H ↔
      Set.MapsTo g H H ∧ ∀ δ : ℝ, 0 < δ → 0 < volume (localBasin g H δ) := Iff.rfl

/-- Forward invariance of `H` extracted from `IsFragmentarilyAsymptoticallyStable`. -/
theorem IsFragmentarilyAsymptoticallyStable.mapsTo {N : ℕ}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} {H : Set (Fin N → ℝ)}
    (h : IsFragmentarilyAsymptoticallyStable g H) : Set.MapsTo g H H := h.1

/-- Positive Lebesgue measure of `localBasin g H δ` for `δ > 0`. -/
theorem IsFragmentarilyAsymptoticallyStable.volume_localBasin_pos {N : ℕ}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} {H : Set (Fin N → ℝ)}
    (h : IsFragmentarilyAsymptoticallyStable g H) {δ : ℝ} (hδ : 0 < δ) :
    0 < volume (localBasin g H δ) := h.2 δ hδ

end FragmentaryStability

/-! ### 4. Podvigina's transition-matrix FAS criterion -/

section PodviginaFAS

/-- Local logarithmic Poincaré return-map model around `H : Set (Fin N → ℝ)` with transition
matrix `M : Matrix (Fin q) (Fin q) ℝ`: `H` is forward invariant under `g`, and in coordinates
`e : Fin q ⊕ Fin m ≃ Fin N` on `(0, η)^q × U` (`U ⊆ ℝ^m` nonempty open), every point returns
after `τ ≥ 1` iterates to `(0, 1)^q × U` with logarithmic normal coordinates governed up to
uniform error `C_err` by `M` and intermediate distances bounded by `C_dist * ∑ j, u j`. -/
@[expose] def HasLogPoincareTransition {N q m : ℕ} (_hdim : q + m = N)
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (H : Set (Fin N → ℝ))
    (M : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  Set.MapsTo g H H ∧
    ∃ (η C_err C_dist : ℝ) (e : Fin q ⊕ Fin m ≃ Fin N) (U : Set (Fin m → ℝ)),
      0 < η ∧ 0 ≤ C_err ∧ 0 ≤ C_dist ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ x : Fin N → ℝ,
        (∀ j : Fin q, x (e (Sum.inl j)) ∈ Set.Ioo 0 η) →
        (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U →
        ∃ τ : ℕ, 1 ≤ τ ∧
          (∀ t ≤ τ, Metric.infDist (g^[t] x) H ≤ C_dist * ∑ j : Fin q, x (e (Sum.inl j))) ∧
          (∀ j : Fin q, (g^[τ] x) (e (Sum.inl j)) ∈ Set.Ioo 0 1) ∧
          (∀ j : Fin q,
            |Real.log ((g^[τ] x) (e (Sum.inl j))) -
              (M *ᵥ fun k ↦ Real.log (x (e (Sum.inl k)))) j| ≤ C_err) ∧
          (fun l : Fin m ↦ (g^[τ] x) (e (Sum.inr l))) ∈ U

/-- Definitional equality for `Dynamics.HasLogPoincareTransition`. -/
theorem hasLogPoincareTransition_def {N q m : ℕ} (hdim : q + m = N)
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (H : Set (Fin N → ℝ))
    (M : Matrix (Fin q) (Fin q) ℝ) :
    HasLogPoincareTransition hdim g H M =
      (Set.MapsTo g H H ∧
        ∃ (η C_err C_dist : ℝ) (e : Fin q ⊕ Fin m ≃ Fin N) (U : Set (Fin m → ℝ)),
          0 < η ∧ 0 ≤ C_err ∧ 0 ≤ C_dist ∧ IsOpen U ∧ U.Nonempty ∧
          ∀ x : Fin N → ℝ,
            (∀ j : Fin q, x (e (Sum.inl j)) ∈ Set.Ioo 0 η) →
            (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U →
            ∃ τ : ℕ, 1 ≤ τ ∧
              (∀ t ≤ τ, Metric.infDist (g^[t] x) H ≤ C_dist * ∑ j : Fin q, x (e (Sum.inl j))) ∧
              (∀ j : Fin q, (g^[τ] x) (e (Sum.inl j)) ∈ Set.Ioo 0 1) ∧
              (∀ j : Fin q,
                |Real.log ((g^[τ] x) (e (Sum.inl j))) -
                  (M *ᵥ fun k ↦ Real.log (x (e (Sum.inl k)))) j| ≤ C_err) ∧
              (fun l : Fin m ↦ (g^[τ] x) (e (Sum.inr l))) ∈ U) := rfl

private lemma basis_with_first_vec {d : ℕ} {v_max : Fin (d + 1) → ℝ}
    (hv0 : v_max 0 ≠ 0) :
    ∃ b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ), b 0 = v_max := by
  let vecs : Fin (d + 1) → (Fin (d + 1) → ℝ) :=
    fun j ↦ if j = 0 then v_max else Pi.single j 1
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have h0 := congr_fun hg 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single 0] at h0
      · simp only [vecs, ↓reduceIte] at h0
        exact (mul_eq_zero.mp h0).resolve_right hv0
      · intro j _ hj
        simp [vecs, hj]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    intro j
    by_cases hj : j = 0
    · subst hj; exact hg0
    · have hgj := congr_fun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgj
      rw [Finset.sum_eq_single j] at hgj
      · simp only [vecs, hj, ↓reduceIte, Pi.single_eq_same, mul_one] at hgj
        exact hgj
      · intro k _ hkj
        by_cases hk0 : k = 0
        · subst hk0; simp [hg0]
        · simp [vecs, hk0, Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [vecs]

private lemma submatrix_perronRoot_lt_of_dominant_eig {d : ℕ}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lamMax : ℝ} {v_max : Fin (d + 1) → ℝ}
    (b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ)) (hb0 : b 0 = v_max)
    (hlam : 1 < lamMax) (hv_eig : M *ᵥ v_max = lamMax • v_max)
    (hsimple : ¬ Polynomial.IsRoot M.charpoly.derivative lamMax)
    (hspec : ∀ μ : ℂ, Polynomial.IsRoot (M.map (algebraMap ℝ ℂ)).charpoly μ →
      μ ≠ (lamMax : ℂ) → ‖μ‖ < lamMax) :
    let M' := LinearMap.toMatrix b b M.mulVecLin
    M' 0 0 = lamMax ∧
      (∀ j : Fin d, M' j.succ 0 = 0) ∧
      Matrix.perronRoot (M'.submatrix Fin.succ Fin.succ) < lamMax := by
  intro M'
  have hcol0 : ∀ i : Fin (d + 1), M' i 0 = if i = 0 then lamMax else 0 := by
    intro i
    dsimp only [M']
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb0, hv_eig, ← hb0,
      map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  refine ⟨by simpa using hcol0 0, fun j ↦ by simpa using hcol0 j.succ, ?_⟩
  set B : Matrix (Fin d) (Fin d) ℝ := M'.submatrix Fin.succ Fin.succ
  have hchar_eq : M'.charpoly = M.charpoly := by
    rw [← Matrix.charpoly_mulVecLin M, LinearMap.charpoly_toMatrix]
  have hchar_fac : M'.charpoly = (Polynomial.X - Polynomial.C lamMax) * B.charpoly := by
    rw [Matrix.charpoly, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · have h00 : (Matrix.charmatrix M') 0 0 = Polynomial.X - Polynomial.C lamMax := by
        simp [Matrix.charmatrix, hcol0 0]
      have hsub : (Matrix.charmatrix M').submatrix (0 : Fin (d + 1)).succAbove Fin.succ =
          Matrix.charmatrix B := by
        ext i j n
        by_cases hij : i = j <;> simp [B, Matrix.charmatrix, Fin.succAbove_zero, hij]
      rw [h00, hsub]
      simp [Matrix.charpoly]
    · intro i _ hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [Matrix.charmatrix, hcol0 j.succ]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let _ : NormedRing (Matrix (Fin 0) (Fin 0) ℂ) := Matrix.linftyOpNormedRing
    rw [Matrix.perronRoot_eq_gelfandRadius B]
    have hB0 : B.map Complex.ofReal = 0 := Subsingleton.elim _ _
    rw [hB0, gelfandRadius_zero]
    exact zero_lt_one.trans hlam
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let _ : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
    let Bℂ : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
    have hB_not_root : ¬ B.charpoly.IsRoot lamMax := by
      intro hroot
      apply hsimple
      rw [Polynomial.IsRoot, ← hchar_eq, hchar_fac, Polynomial.derivative_mul]
      simp [Polynomial.IsRoot.eq_zero hroot]
    have hsp_lt : ∀ μ ∈ spectrum ℂ Bℂ, ‖μ‖ < lamMax := by
      intro μ hμ
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
      have hrootB : Bℂ.charpoly.IsRoot μ := by
        rw [Polynomial.IsRoot, Matrix.charpoly,
          ← Polynomial.coe_evalRingHom, RingHom.map_det]
        convert hμ using 2
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.charmatrix, hij, Algebra.algebraMap_eq_smul_one]
      have hne_lam : μ ≠ (lamMax : ℂ) := by
        intro heq
        subst heq
        apply hB_not_root
        dsimp only [Bℂ] at hrootB
        rw [Polynomial.IsRoot, Matrix.charpoly_map, Polynomial.eval_map] at hrootB
        change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ lamMax) B.charpoly = 0 at hrootB
        rw [Polynomial.eval₂_at_apply,
          map_eq_zero_iff (algebraMap ℝ ℂ) (RingHom.injective _)] at hrootB
        exact hrootB
      have hrootM : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
        dsimp only [Bℂ] at hrootB
        rw [Polynomial.IsRoot, Matrix.charpoly_map, ← hchar_eq, hchar_fac,
          Polynomial.map_mul, Polynomial.eval_mul]
        rw [Polynomial.IsRoot, Matrix.charpoly_map] at hrootB
        exact mul_eq_zero_of_right _ hrootB
      exact hspec μ hrootM hne_lam
    let S : Set ℂ := insert 0 (spectrum ℂ Bℂ)
    have hS_comp : IsCompact S := (spectrum.isCompact Bℂ).insert 0
    have hS_ne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
    have hS_lt : ∀ μ ∈ S, ‖μ‖ < lamMax := by
      rintro μ (rfl | hμ)
      · simpa using zero_lt_one.trans hlam
      · exact hsp_lt μ hμ
    obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuous_norm.continuousOn
    have hsr_le : spectralRadius ℂ Bℂ ≤ ENNReal.ofReal ‖μ₀‖ := by
      rw [spectralRadius]
      refine iSup₂_le fun μ hμ ↦ ?_
      have hμS : μ ∈ S := by
        rcases mem_quasispectrum_iff.mp hμ with rfl | hμ'
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 hμ'
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hμ₀_max hμS)
    rw [Matrix.perronRoot_def]
    have hB_eq : B.map Complex.ofReal = Bℂ := rfl
    rw [hB_eq]
    calc (spectralRadius ℂ Bℂ).toReal
        ≤ (ENNReal.ofReal ‖μ₀‖).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr_le
      _ = ‖μ₀‖ := ENNReal.toReal_ofReal (norm_nonneg _)
      _ < lamMax := hS_lt μ₀ hμ₀_mem

private lemma exists_open_log_domain_of_dominant_eig {d : ℕ}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {lamMax : ℝ} {vMax : Fin (d + 1) → ℝ}
    (hlam : 1 < lamMax) (hv_pos : ∀ j : Fin (d + 1), 0 < vMax j)
    (hv_eig : M *ᵥ vMax = lamMax • vMax)
    (hsimple : ¬ Polynomial.IsRoot M.charpoly.derivative lamMax)
    (hspec : ∀ μ : ℂ, Polynomial.IsRoot (M.map (algebraMap ℝ ℂ)).charpoly μ →
      μ ≠ (lamMax : ℂ) → ‖μ‖ < lamMax)
    {C_err R_0 : ℝ} (hCerr : 0 ≤ C_err) (hR0 : 0 < R_0) :
    ∃ (Y₀ : Set (Fin (d + 1) → ℝ)) (c_rate : ℝ) (N₀ : ℕ),
      IsOpen Y₀ ∧ Y₀.Nonempty ∧ 0 < c_rate ∧
      ∀ y : ℕ → (Fin (d + 1) → ℝ), y 0 ∈ Y₀ →
        (∀ (n : ℕ) (j : Fin (d + 1)), |y (n + 1) j - (M *ᵥ y n) j| ≤ C_err) →
        (∀ (n : ℕ) (j : Fin (d + 1)), y n j ≤ -R_0) ∧
          (∀ n ≥ N₀, ∀ j : Fin (d + 1), y n j ≤ -c_rate * lamMax ^ n) := by
  obtain ⟨b, hb0⟩ := basis_with_first_vec (hv_pos 0).ne'
  obtain ⟨hM00, hMsub0, hB_lt⟩ :=
    submatrix_perronRoot_lt_of_dominant_eig b hb0 hlam hv_eig hsimple hspec
  let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := LinearMap.toMatrix b b M.mulVecLin
  let B : Matrix (Fin d) (Fin d) ℝ := M'.submatrix Fin.succ Fin.succ
  obtain ⟨C_B, hCB_pos, ρ, hρ_mem, hB_pow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hB_lt
  set ρ_star : ℝ := max ρ ((1 + lamMax) / 2)
  have hρ_gt1 : 1 < ρ_star := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρ_lt : ρ_star < lamMax := max_lt hρ_mem.2 (by linarith)
  have hρ_le : ρ ≤ ρ_star := le_max_left _ _
  have hρ_nonneg : 0 ≤ ρ_star := zero_le_one.trans hρ_gt1.le
  let P_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin (d + 1))) (Pi.basisFun ℝ (Fin (d + 1)))
      b.equivFun.toLinearMap
  have hrepr_eq : ∀ (v : Fin (d + 1) → ℝ) (i : Fin (d + 1)),
      b.repr v i = (P_inv *ᵥ v) i := by
    intro v i
    have hmul := LinearMap.toMatrix_mulVec_repr
      (Pi.basisFun ℝ (Fin (d + 1))) (Pi.basisFun ℝ (Fin (d + 1))) b.equivFun.toLinearMap v
    simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_apply] at hmul
    exact (congr_fun hmul i).symm
  set K_repr : ℝ := 1 + ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), |P_inv i k|
  have hK_pos : 0 < K_repr := by
    have : 0 ≤ ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), |P_inv i k| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hrepr_bound : ∀ (v : Fin (d + 1) → ℝ) (C : ℝ) (i : Fin (d + 1)),
      0 ≤ C → (∀ k, |v k| ≤ C) → |b.repr v i| ≤ K_repr * C := by
    intro v C i hC hvC
    rw [hrepr_eq, Matrix.mulVec, dotProduct]
    have hsum : |∑ k : Fin (d + 1), P_inv i k * v k| ≤
        (∑ k : Fin (d + 1), |P_inv i k|) * C := by
      calc |∑ k : Fin (d + 1), P_inv i k * v k|
          ≤ ∑ k : Fin (d + 1), |P_inv i k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (d + 1), |P_inv i k| * |v k| := by simp only [abs_mul]
        _ ≤ ∑ k : Fin (d + 1), |P_inv i k| * C :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvC k) (abs_nonneg _)
        _ = (∑ k : Fin (d + 1), |P_inv i k|) * C := (Finset.sum_mul _ _ _).symm
    have hi_le : ∑ k : Fin (d + 1), |P_inv i k| ≤ K_repr := by
      have hle_all : ∑ k : Fin (d + 1), |P_inv i k| ≤
          ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), |P_inv j k| :=
        Finset.single_le_sum (f := fun j ↦ ∑ k : Fin (d + 1), |P_inv j k|)
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hi_le hC)
  let coord0 : (Fin (d + 1) → ℝ) → ℝ := fun v ↦ b.repr v 0
  let coordTail : (Fin (d + 1) → ℝ) → Fin d → ℝ := fun v j ↦ b.repr v j.succ
  have hdecomp : ∀ (v : Fin (d + 1) → ℝ) (j : Fin (d + 1)),
      v j = coord0 v * vMax j + ∑ i : Fin d, coordTail v i * b i.succ j := by
    intro v j
    have hv := b.sum_repr v
    have hvj := congr_fun hv j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, hb0] at hvj
    exact hvj.symm
  let topRow : Fin d → ℝ := fun j ↦ M' 0 j.succ
  have hmul_coord : ∀ v : Fin (d + 1) → ℝ,
      coord0 (M *ᵥ v) = lamMax * coord0 v + topRow ⬝ᵥ coordTail v ∧
        coordTail (M *ᵥ v) = B *ᵥ coordTail v := by
    intro v
    have hrepr_M : ∀ r : Fin (d + 1),
        b.repr (M *ᵥ v) r = ∑ k : Fin (d + 1), M' r k * b.repr v k := by
      intro r
      have hv := b.sum_repr v
      calc b.repr (M *ᵥ v) r
          = b.repr (M *ᵥ ∑ k : Fin (d + 1), b.repr v k • b k) r := by rw [hv]
        _ = b.repr (∑ k : Fin (d + 1), b.repr v k • (M *ᵥ b k)) r := by
            simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ k : Fin (d + 1), b.repr v k * b.repr (M *ᵥ b k) r := by
            simp
        _ = ∑ k : Fin (d + 1), M' r k * b.repr v k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [M', LinearMap.toMatrix_apply, mul_comm]
    refine ⟨?_, ?_⟩
    · dsimp only [coord0, coordTail, topRow, M']
      rw [hrepr_M 0, Fin.sum_univ_succ]
      dsimp only [M']
      rw [hM00, dotProduct]
    · ext i
      dsimp only [coordTail, B]
      rw [hrepr_M i.succ, Fin.sum_univ_succ]
      dsimp only [M']
      rw [hMsub0 i, zero_mul, zero_add, Matrix.mulVec, dotProduct]
      rfl
  set C_tail : ℝ := (d : ℝ) * C_B * (1 + K_repr * C_err / (ρ_star - 1)) + 1
  have hCtail_pos : 0 < C_tail := by
    have : 0 ≤ (d : ℝ) * C_B * (1 + K_repr * C_err / (ρ_star - 1)) := by
      have : 0 ≤ ρ_star - 1 := sub_nonneg.mpr hρ_gt1.le
      positivity
    linarith
  set D_0 : ℝ := (∑ j : Fin d, |topRow j|) * C_tail + K_repr * C_err + 1
  have hD0_pos : 0 < D_0 := by
    have : 0 ≤ (∑ j : Fin d, |topRow j|) * C_tail + K_repr * C_err := by
      have : 0 ≤ ∑ j : Fin d, |topRow j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    linarith
  set v_min : ℝ := Finset.univ.inf' Finset.univ_nonempty vMax
  have hvmin_pos : 0 < v_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv_pos j
  set C_b : ℝ := ∑ i : Fin d, ∑ j : Fin (d + 1), |b i.succ j|
  have hCb_nonneg : 0 ≤ C_b :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hratio_nonneg : 0 ≤ ρ_star / lamMax := div_nonneg hρ_nonneg (zero_le_one.trans hlam.le)
  have hratio_lt1 : ρ_star / lamMax < 1 := (div_lt_one (zero_lt_one.trans hlam)).mpr hρ_lt
  obtain ⟨N₁, hN₁⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1).eventually
      (eventually_le_nhds (show (0 : ℝ) < v_min / (2 * (C_tail * C_b + 1)) by positivity))).exists
  obtain ⟨N₂, hN₂⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_ge_atTop
      (2 * R_0 / v_min)).exists
  set N₀ : ℕ := max N₁ N₂
  have hN₀_rate : C_tail * C_b * ρ_star ^ N₀ ≤ (v_min / 2) * lamMax ^ N₀ := by
    have hpow1 : (ρ_star / lamMax) ^ N₀ ≤ (ρ_star / lamMax) ^ N₁ :=
      pow_le_pow_of_le_one hratio_nonneg hratio_lt1.le (le_max_left N₁ N₂)
    have hpow2 : (ρ_star / lamMax) ^ N₀ ≤ v_min / (2 * (C_tail * C_b + 1)) :=
      hpow1.trans hN₁
    have hlam_pow_pos : 0 < lamMax ^ N₀ := pow_pos (zero_lt_one.trans hlam) N₀
    rw [div_pow, div_le_iff₀ hlam_pow_pos] at hpow2
    have hCb_lt : C_tail * C_b ≤ C_tail * C_b + 1 := le_add_of_nonneg_right zero_le_one
    calc C_tail * C_b * ρ_star ^ N₀
        ≤ (C_tail * C_b + 1) * ρ_star ^ N₀ :=
          mul_le_mul_of_nonneg_right hCb_lt (pow_nonneg hρ_nonneg N₀)
      _ ≤ (C_tail * C_b + 1) * (v_min / (2 * (C_tail * C_b + 1)) * lamMax ^ N₀) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = (v_min / 2) * lamMax ^ N₀ := by field_simp
  have hN₀_R0 : R_0 ≤ (v_min / 2) * lamMax ^ N₀ := by
    have hpow : lamMax ^ N₂ ≤ lamMax ^ N₀ :=
      pow_le_pow_right₀ hlam.le (le_max_right N₁ N₂)
    have h1 : 2 * R_0 / v_min ≤ lamMax ^ N₀ := hN₂.trans hpow
    rw [div_le_iff₀ hvmin_pos] at h1
    linarith
  set M_fin : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun n ↦ C_tail * C_b * ρ_star ^ n)
  have hMfin_nonneg : 0 ≤ M_fin :=
    le_trans (by positivity)
      (Finset.le_sup' (fun n ↦ C_tail * C_b * ρ_star ^ n)
        (Finset.mem_range.mpr (Nat.zero_lt_succ N₀)))
  set A_0 : ℝ := D_0 / (lamMax - ρ_star) + (M_fin + R_0) / v_min + 1
  let Y₀ : Set (Fin (d + 1) → ℝ) :=
    {v : Fin (d + 1) → ℝ | coord0 v < -A_0 ∧ ∀ j : Fin d, |coordTail v j| < 1}
  have hY₀_open : IsOpen Y₀ := by
    have hcont0 : Continuous coord0 := by
      have heq : coord0 = fun v : Fin (d + 1) → ℝ ↦ (P_inv *ᵥ v) 0 := by
        ext v; exact hrepr_eq v 0
      rw [heq]
      exact (continuous_apply (0 : Fin (d + 1))).comp
        (Matrix.mulVecLin P_inv).continuous_of_finiteDimensional
    have hcontTail : ∀ j : Fin d, Continuous (fun v ↦ coordTail v j) := by
      intro j
      have heq : (fun v ↦ coordTail v j) = fun v : Fin (d + 1) → ℝ ↦ (P_inv *ᵥ v) j.succ := by
        ext v; exact hrepr_eq v j.succ
      rw [heq]
      exact (continuous_apply j.succ).comp
        (Matrix.mulVecLin P_inv).continuous_of_finiteDimensional
    change IsOpen ({v : Fin (d + 1) → ℝ | coord0 v < -A_0} ∩
      {v : Fin (d + 1) → ℝ | ∀ j : Fin d, |coordTail v j| < 1})
    refine (isOpen_lt hcont0 continuous_const).inter ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hcontTail j).abs continuous_const
  have hY₀_ne : Y₀.Nonempty := by
    refine ⟨(-A_0 - 1) • vMax, ?_, ?_⟩
    · dsimp only [coord0]
      rw [← hb0, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      linarith
    · intro j
      dsimp only [coordTail]
      rw [← hb0, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h0 ↦ (Fin.succ_ne_zero j h0.symm).elim,
        mul_zero, abs_zero]
      exact zero_lt_one
  refine ⟨Y₀, v_min / 2, N₀, hY₀_open, hY₀_ne, by positivity, ?_⟩
  intro y hy0 herr
  have hB_geom : ∀ (m : ℕ) (w : Fin d → ℝ) (C : ℝ) (i : Fin d),
      0 ≤ C → (∀ j, |w j| ≤ C) → |((B ^ m) *ᵥ w) i| ≤ (d : ℝ) * C_B * ρ_star ^ m * C := by
    intro m w C i hC hwC
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin d, (B ^ m) i j * w j|
        ≤ ∑ j : Fin d, |(B ^ m) i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(B ^ m) i j| * |w j| := by simp only [abs_mul]
      _ ≤ ∑ j : Fin d, (C_B * ρ_star ^ m) * C := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : |(B ^ m) i j| ≤ C_B * ρ_star ^ m :=
            (hB_pow m i j).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_mem.1.le hρ_le m) hCB_pos.le)
          exact mul_le_mul h1 (hwC j) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * C_B * ρ_star ^ m * C := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have htail_expr : ∀ n : ℕ,
      coordTail (y n) = (B ^ n) *ᵥ coordTail (y 0) +
        ∑ k ∈ Finset.range n,
          (B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let eps : Fin (d + 1) → ℝ := y (n + 1) - M *ᵥ y n
      have heps_coord : coordTail (y (n + 1)) = B *ᵥ coordTail (y n) + coordTail eps := by
        ext r
        have hlin : coordTail (y (n + 1)) r =
            coordTail (M *ᵥ y n) r + coordTail eps r := by
          dsimp only [coordTail, eps]
          have : y (n + 1) = M *ᵥ y n + (y (n + 1) - M *ᵥ y n) := (add_sub_cancel _ _).symm
          conv_lhs => rw [this, map_add, Finsupp.add_apply]
        rw [hlin, (hmul_coord (y n)).2]
        rfl
      rw [heps_coord, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
        Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
        add_assoc]
      congr 1
      ext r
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hpow_eq : B * B ^ (n - 1 - k) = B ^ (n - k) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [← hpow_eq]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hgeom_rho : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ρ_star ^ (n - 1 - k) ≤ ρ_star ^ n / (ρ_star - 1) := by
    intro n
    have hsub : 0 < ρ_star - 1 := sub_pos.mpr hρ_gt1
    rw [le_div_iff₀ hsub]
    have hgeom_eq : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, ρ_star ^ (m - 1 - k)) * (ρ_star - 1) = ρ_star ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
        have hsum_shift : ∑ x ∈ Finset.range m, ρ_star ^ (m - x) =
            ρ_star * ∑ x ∈ Finset.range m, ρ_star ^ (m - 1 - x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx_lt : x < m := Finset.mem_range.mp hx
          have : m - x = (m - 1 - x) + 1 := by omega
          rw [this, pow_succ']
        rw [hsum_shift]
        calc (ρ_star * ∑ x ∈ Finset.range m, ρ_star ^ (m - 1 - x) + 1) * (ρ_star - 1)
            = ρ_star * ((∑ x ∈ Finset.range m, ρ_star ^ (m - 1 - x)) * (ρ_star - 1)) +
                (ρ_star - 1) := by ring
          _ = ρ_star * (ρ_star ^ m - 1) + (ρ_star - 1) := by rw [ih]
          _ = ρ_star ^ (m + 1) - 1 := by rw [pow_succ']; ring
    rw [hgeom_eq n]
    exact sub_le_self _ zero_le_one
  have htail_bound : ∀ (n : ℕ) (i : Fin d), |coordTail (y n) i| ≤ C_tail * ρ_star ^ n := by
    intro n i
    rw [htail_expr n, Pi.add_apply, Finset.sum_apply]
    have h1 := hB_geom n (coordTail (y 0)) 1 i zero_le_one (fun j ↦ (hy0.2 j).le)
    rw [mul_one] at h1
    have h2 : |∑ k ∈ Finset.range n,
        ((B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k)) i| ≤
        (d : ℝ) * C_B * (K_repr * C_err / (ρ_star - 1)) * ρ_star ^ n := by
      calc |∑ k ∈ Finset.range n,
              ((B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k)) i|
          ≤ ∑ k ∈ Finset.range n,
              |((B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k)) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n,
              (d : ℝ) * C_B * ρ_star ^ (n - 1 - k) * (K_repr * C_err) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact hB_geom (n - 1 - k) _ (K_repr * C_err) i (by positivity)
              (fun r ↦ hrepr_bound _ C_err r.succ hCerr (fun j ↦ herr k j))
        _ = (d : ℝ) * C_B * (K_repr * C_err) * ∑ k ∈ Finset.range n, ρ_star ^ (n - 1 - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (d : ℝ) * C_B * (K_repr * C_err) * (ρ_star ^ n / (ρ_star - 1)) := by
            gcongr
            exact hgeom_rho n
        _ = (d : ℝ) * C_B * (K_repr * C_err / (ρ_star - 1)) * ρ_star ^ n := by ring
    calc |((B ^ n) *ᵥ coordTail (y 0)) i +
            ∑ k ∈ Finset.range n, ((B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k)) i|
        ≤ |((B ^ n) *ᵥ coordTail (y 0)) i| +
            |∑ k ∈ Finset.range n,
              ((B ^ (n - 1 - k)) *ᵥ coordTail (y (k + 1) - M *ᵥ y k)) i| := abs_add_le _ _
      _ ≤ (d : ℝ) * C_B * ρ_star ^ n +
            (d : ℝ) * C_B * (K_repr * C_err / (ρ_star - 1)) * ρ_star ^ n := add_le_add h1 h2
      _ ≤ C_tail * ρ_star ^ n := by
          dsimp only [C_tail]
          have : 0 ≤ ρ_star ^ n := pow_nonneg hρ_nonneg n
          nlinarith
  let d_seq : ℕ → ℝ := fun k ↦
    topRow ⬝ᵥ coordTail (y k) + coord0 (y (k + 1) - M *ᵥ y k)
  have hd_bound : ∀ k : ℕ, |d_seq k| ≤ D_0 * ρ_star ^ k := by
    intro k
    dsimp only [d_seq]
    have h1 : |topRow ⬝ᵥ coordTail (y k)| ≤ (∑ j : Fin d, |topRow j|) * (C_tail * ρ_star ^ k) := by
      rw [dotProduct]
      calc |∑ j : Fin d, topRow j * coordTail (y k) j|
          ≤ ∑ j : Fin d, |topRow j * coordTail (y k) j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |topRow j| * |coordTail (y k) j| := by simp only [abs_mul]
        _ ≤ ∑ j : Fin d, |topRow j| * (C_tail * ρ_star ^ k) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htail_bound k j) (abs_nonneg _)
        _ = (∑ j : Fin d, |topRow j|) * (C_tail * ρ_star ^ k) := (Finset.sum_mul _ _ _).symm
    have h2 : |coord0 (y (k + 1) - M *ᵥ y k)| ≤ K_repr * C_err :=
      hrepr_bound _ C_err 0 hCerr (fun j ↦ herr k j)
    have hpow_ge1 : 1 ≤ ρ_star ^ k := one_le_pow₀ hρ_gt1.le
    calc |topRow ⬝ᵥ coordTail (y k) + coord0 (y (k + 1) - M *ᵥ y k)|
        ≤ |topRow ⬝ᵥ coordTail (y k)| + |coord0 (y (k + 1) - M *ᵥ y k)| := abs_add_le _ _
      _ ≤ (∑ j : Fin d, |topRow j|) * (C_tail * ρ_star ^ k) + (K_repr * C_err) * ρ_star ^ k := by
          have : K_repr * C_err ≤ (K_repr * C_err) * ρ_star ^ k :=
            le_mul_of_one_le_right (by positivity) hpow_ge1
          linarith
      _ ≤ D_0 * ρ_star ^ k := by
          dsimp only [D_0]
          have : 0 ≤ ρ_star ^ k := pow_nonneg hρ_nonneg k
          nlinarith
  have hgeom_ratio : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (ρ_star / lamMax) ^ k ≤ lamMax / (lamMax - ρ_star) := by
    intro n
    have hsub : 0 < lamMax - ρ_star := sub_pos.mpr hρ_lt
    have hlam_pos : 0 < lamMax := zero_lt_one.trans hlam
    rw [le_div_iff₀ hsub]
    have hgeom_eq : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, (ρ_star / lamMax) ^ k) * (lamMax - ρ_star) =
          lamMax * (1 - (ρ_star / lamMax) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ']
        field_simp
        ring
    rw [hgeom_eq n]
    have h1_sub : 1 - (ρ_star / lamMax) ^ n ≤ 1 := sub_le_self _ (by positivity)
    exact (mul_le_mul_of_nonneg_left h1_sub hlam_pos.le).trans (mul_one lamMax).le
  have hcoord0_expr : ∀ n : ℕ,
      coord0 (y n) / lamMax ^ n =
        coord0 (y 0) + ∑ k ∈ Finset.range n, d_seq k / lamMax ^ (k + 1) := by
    intro n
    have hlam_pos : 0 < lamMax := zero_lt_one.trans hlam
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : coord0 (y (n + 1)) = lamMax * coord0 (y n) + d_seq n := by
        have hlin : coord0 (y (n + 1)) =
            coord0 (M *ᵥ y n) + coord0 (y (n + 1) - M *ᵥ y n) := by
          dsimp only [coord0]
          have : y (n + 1) = M *ᵥ y n + (y (n + 1) - M *ᵥ y n) := (add_sub_cancel _ _).symm
          conv_lhs => rw [this, map_add, Finsupp.add_apply]
        rw [hlin, (hmul_coord (y n)).1]
        dsimp only [d_seq]
        ring
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hstep, pow_succ']
      field_simp
  have hcoord0_le : ∀ n : ℕ,
      coord0 (y n) ≤ -(A_0 - D_0 / (lamMax - ρ_star)) * lamMax ^ n := by
    intro n
    have hlam_pos : 0 < lamMax := zero_lt_one.trans hlam
    have hsum_le : ∑ k ∈ Finset.range n, d_seq k / lamMax ^ (k + 1) ≤
        D_0 / (lamMax - ρ_star) := by
      calc ∑ k ∈ Finset.range n, d_seq k / lamMax ^ (k + 1)
          ≤ ∑ k ∈ Finset.range n, |d_seq k| / lamMax ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ ∑ k ∈ Finset.range n, (D_0 * ρ_star ^ k) / lamMax ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hd_bound k) (by positivity)
        _ = (D_0 / lamMax) * ∑ k ∈ Finset.range n, (ρ_star / lamMax) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_pow, pow_succ']
            field_simp
        _ ≤ (D_0 / lamMax) * (lamMax / (lamMax - ρ_star)) :=
            mul_le_mul_of_nonneg_left (hgeom_ratio n) (by positivity)
        _ = D_0 / (lamMax - ρ_star) := by field_simp
    have hdiv : coord0 (y n) / lamMax ^ n ≤ -(A_0 - D_0 / (lamMax - ρ_star)) := by
      rw [hcoord0_expr n]
      linarith [hy0.1]
    rw [div_le_iff₀ (pow_pos hlam_pos n)] at hdiv
    exact hdiv
  have hy_point : ∀ (n : ℕ) (j : Fin (d + 1)),
      y n j ≤ -(A_0 - D_0 / (lamMax - ρ_star)) * v_min * lamMax ^ n +
        C_tail * C_b * ρ_star ^ n := by
    intro n j
    rw [hdecomp (y n) j]
    have hcoeff_neg : -(A_0 - D_0 / (lamMax - ρ_star)) ≤ 0 := by
      dsimp only [A_0]
      have : 0 ≤ (M_fin + R_0) / v_min := by positivity
      linarith
    have hc0_nonpos : coord0 (y n) ≤ 0 :=
      (hcoord0_le n).trans (mul_nonpos_of_nonpos_of_nonneg hcoeff_neg (by positivity))
    have hvmin_le : v_min ≤ vMax j := Finset.inf'_le vMax (Finset.mem_univ j)
    have hterm1 : coord0 (y n) * vMax j ≤
        -(A_0 - D_0 / (lamMax - ρ_star)) * v_min * lamMax ^ n := by
      calc coord0 (y n) * vMax j
          ≤ coord0 (y n) * v_min := mul_le_mul_of_nonpos_left hvmin_le hc0_nonpos
        _ ≤ (-(A_0 - D_0 / (lamMax - ρ_star)) * lamMax ^ n) * v_min :=
            mul_le_mul_of_nonneg_right (hcoord0_le n) hvmin_pos.le
        _ = -(A_0 - D_0 / (lamMax - ρ_star)) * v_min * lamMax ^ n := by ring
    have hterm2 : ∑ i : Fin d, coordTail (y n) i * b i.succ j ≤ C_tail * C_b * ρ_star ^ n := by
      calc ∑ i : Fin d, coordTail (y n) i * b i.succ j
          ≤ ∑ i : Fin d, |coordTail (y n) i| * |b i.succ j| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ ∑ i : Fin d, (C_tail * ρ_star ^ n) * ∑ r : Fin (d + 1), |b i.succ r| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul (htail_bound n i) ?_ (abs_nonneg _) (by positivity)
            exact Finset.single_le_sum (f := fun r : Fin (d + 1) ↦ |b i.succ r|)
              (fun r _ ↦ abs_nonneg _) (Finset.mem_univ j)
        _ = C_tail * C_b * ρ_star ^ n := by
            dsimp only [C_b]
            rw [← Finset.mul_sum]
            ring
    linarith
  have hrate_all : ∀ n ≥ N₀, ∀ j : Fin (d + 1), y n j ≤ -(v_min / 2) * lamMax ^ n := by
    intro n hn j
    have hA_ge1 : 1 ≤ A_0 - D_0 / (lamMax - ρ_star) := by
      dsimp only [A_0]
      have : 0 ≤ (M_fin + R_0) / v_min := by positivity
      linarith
    have hrho_le_lam : C_tail * C_b * ρ_star ^ n ≤ (v_min / 2) * lamMax ^ n := by
      rcases eq_or_lt_of_le (show 0 ≤ C_tail * C_b by positivity) with h0 | hpos
      · rw [← h0, zero_mul]
        positivity
      · have hpow_mono : (ρ_star / lamMax) ^ n ≤ (ρ_star / lamMax) ^ N₀ :=
          pow_le_pow_of_le_one hratio_nonneg hratio_lt1.le hn
        have hN₀' : (ρ_star / lamMax) ^ N₀ ≤ (v_min / 2) / (C_tail * C_b) := by
          rw [div_pow, div_le_div_iff₀ (pow_pos (zero_lt_one.trans hlam) N₀) hpos]
          linarith
        have hstep := hpow_mono.trans hN₀'
        rw [div_pow, div_le_div_iff₀ (pow_pos (zero_lt_one.trans hlam) n) hpos] at hstep
        linarith
    have h1 := hy_point n j
    have h2 : -(A_0 - D_0 / (lamMax - ρ_star)) * v_min * lamMax ^ n ≤ -v_min * lamMax ^ n := by
      have : 0 ≤ v_min * lamMax ^ n := by positivity
      nlinarith
    linarith
  refine ⟨fun n j ↦ ?_, hrate_all⟩
  rcases le_or_gt n N₀ with hle | hgt
  · have h1 := hy_point n j
    have hMfin_le : C_tail * C_b * ρ_star ^ n ≤ M_fin :=
      Finset.le_sup' (fun m ↦ C_tail * C_b * ρ_star ^ m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hpow_ge1 : 1 ≤ lamMax ^ n := one_le_pow₀ hlam.le
    have hA_sub : A_0 - D_0 / (lamMax - ρ_star) = (M_fin + R_0) / v_min + 1 := by
      dsimp only [A_0]; ring
    rw [hA_sub] at h1
    have hmul_ge : ((M_fin + R_0) / v_min + 1) * v_min ≤
        ((M_fin + R_0) / v_min + 1) * v_min * lamMax ^ n :=
      le_mul_of_one_le_right (by positivity) hpow_ge1
    have hsimp : ((M_fin + R_0) / v_min + 1) * v_min = M_fin + R_0 + v_min := by
      field_simp
    linarith
  · have h1 := hrate_all n hgt.le j
    have hpow_le : lamMax ^ N₀ ≤ lamMax ^ n := pow_le_pow_right₀ hlam.le hgt.le
    have : (v_min / 2) * lamMax ^ N₀ ≤ (v_min / 2) * lamMax ^ n :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith

/-- **Podvigina's transition-matrix criterion for fragmentary asymptotic stability**: if `1 ≤ q`,
`g : (Fin N → ℝ) → (Fin N → ℝ)` admits a logarithmic Poincaré transition model near `H` with
transition matrix `M : Matrix (Fin q) (Fin q) ℝ`, and `M` possesses a simple dominant real
eigenvalue `lamMax > 1` with a strictly positive eigenvector `vMax` (such that all other complex
eigenvalues `μ ≠ lamMax` satisfy `‖μ‖ < lamMax`), then `H` is fragmentarily asymptotically
stable under `g`. -/
theorem isFragmentarilyAsymptoticallyStable_of_hasLogPoincareTransition
    {N q m : ℕ} {hdim : q + m = N}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} {H : Set (Fin N → ℝ)}
    {M : Matrix (Fin q) (Fin q) ℝ} {lamMax : ℝ} {vMax : Fin q → ℝ}
    (hq : 1 ≤ q)
    (htrans : HasLogPoincareTransition hdim g H M)
    (hlam : 1 < lamMax)
    (hv_pos : ∀ j : Fin q, 0 < vMax j)
    (hv_eig : M *ᵥ vMax = lamMax • vMax)
    (hsimple : ¬ Polynomial.IsRoot M.charpoly.derivative lamMax)
    (hspec : ∀ μ : ℂ, Polynomial.IsRoot (M.map (algebraMap ℝ ℂ)).charpoly μ →
      μ ≠ (lamMax : ℂ) → ‖μ‖ < lamMax) :
    IsFragmentarilyAsymptoticallyStable g H := by
  classical
  obtain ⟨hmaps, η, C_err, C_dist, e, U, hη, hCerr, hCdist, hU_open, hU_ne, hret⟩ := htrans
  refine ⟨hmaps, fun δ hδ ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  set R_0 : ℝ :=
    max 1 (max (-Real.log η + 1) (Real.log (C_dist * ((d + 1 : ℕ) : ℝ) / δ + 1) + 1))
  have hR0_pos : 0 < R_0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Y₀, c_rate, N₀, hY₀_open, hY₀_ne, hcrate_pos, hlog_dom⟩ :=
    exists_open_log_domain_of_dominant_eig hlam hv_pos hv_eig hsimple hspec hCerr hR0_pos
  have hexp_lt_eta : Real.exp (-R_0) < η := by
    have hle : -Real.log η + 1 ≤ R_0 :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc Real.exp (-R_0)
        ≤ Real.exp (Real.log η - 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log η) * Real.exp (-1) := by rw [sub_eq_add_neg, Real.exp_add]
      _ = η * Real.exp (-1) := by rw [Real.exp_log hη]
      _ < η * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by norm_num)) hη
      _ = η := mul_one η
  have hexp_dist_lt : C_dist * ((d + 1 : ℕ) : ℝ) * Real.exp (-R_0) < δ := by
    set A : ℝ := C_dist * ((d + 1 : ℕ) : ℝ)
    have hA_nonneg : 0 ≤ A := by positivity
    have hdenom_pos : 0 < A / δ + 1 := by positivity
    have hle : Real.log (A / δ + 1) + 1 ≤ R_0 :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hexp_le : Real.exp (-R_0) ≤ (A / δ + 1)⁻¹ := by
      calc Real.exp (-R_0)
          ≤ Real.exp (-Real.log (A / δ + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (A / δ + 1)))⁻¹ := Real.exp_neg _
        _ = (A / δ + 1)⁻¹ := by rw [Real.exp_log hdenom_pos]
    calc A * Real.exp (-R_0)
        ≤ A * (A / δ + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hA_nonneg
      _ = (A * δ) / (A + δ) := by field_simp
      _ < δ := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
  let A_u : Set (Fin (d + 1) → ℝ) :=
    {u : Fin (d + 1) → ℝ | (∀ j : Fin (d + 1), 0 < u j) ∧ (fun j ↦ Real.log (u j)) ∈ Y₀}
  have hAu_open : IsOpen A_u := by
    have hpos_open : IsOpen {u : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), 0 < u j} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
    have hlog_cont : ContinuousOn (fun u : Fin (d + 1) → ℝ ↦ fun j ↦ Real.log (u j))
        {u : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), 0 < u j} :=
      continuousOn_pi.mpr fun j ↦
        Real.continuousOn_log.comp (continuous_apply j).continuousOn fun u hu ↦ (hu j).ne'
    change IsOpen ({u : Fin (d + 1) → ℝ | ∀ j : Fin (d + 1), 0 < u j} ∩
      (fun u j ↦ Real.log (u j)) ⁻¹' Y₀)
    exact hlog_cont.isOpen_inter_preimage hpos_open hY₀_open
  have hAu_ne : A_u.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY₀_ne
    refine ⟨fun j ↦ Real.exp (y₀ j), fun j ↦ Real.exp_pos _, ?_⟩
    simpa [Real.log_exp] using hy₀
  let p : Fin (d + 1) ⊕ Fin m → Prop := fun s ↦ s.isLeft
  let e_left : Fin (d + 1) ≃ {s : Fin (d + 1) ⊕ Fin m // p s} :=
    { toFun := fun j ↦ ⟨Sum.inl j, rfl⟩
      invFun := fun s ↦ match s with | ⟨Sum.inl j, _⟩ => j
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨s, hs⟩ ↦ by
        rcases s with j | l
        · rfl
        · simp [p] at hs }
  let e_right : Fin m ≃ {s : Fin (d + 1) ⊕ Fin m // ¬ p s} :=
    { toFun := fun l ↦ ⟨Sum.inr l, by simp [p]⟩
      invFun := fun s ↦ match s with | ⟨Sum.inr l, _⟩ => l
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨s, hs⟩ ↦ by
        rcases s with j | l
        · simp [p] at hs
        · rfl }
  let ψ₁ : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃ᵐ ({s // p s} → ℝ) × ({s // ¬ p s} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_left).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_right)
  let ψ₂ : ({s // p s} → ℝ) × ({s // ¬ p s} → ℝ) ≃ᵐ (Fin (d + 1) ⊕ Fin m → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (d + 1) ⊕ Fin m ↦ ℝ) p).symm
  let ψ₃ : (Fin (d + 1) ⊕ Fin m → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) e
  let ψ : (Fin (d + 1) → ℝ) × (Fin m → ℝ) ≃ᵐ (Fin N → ℝ) := (ψ₁.trans ψ₂).trans ψ₃
  have hψ_mp : MeasurePreserving ψ (volume.prod volume) volume :=
    (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e_left).prod
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e_right)).trans
      (volume_preserving_piEquivPiSubtypeProd
        (fun _ : Fin (d + 1) ⊕ Fin m ↦ ℝ) p).symm).trans
      (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) e)
  have hsub_basin : ψ '' (A_u ×ˢ U) ⊆ localBasin g H δ := by
    rintro _ ⟨⟨u₀, w₀⟩, ⟨hu₀, hw₀⟩, rfl⟩
    set x₀ : Fin N → ℝ := ψ (u₀, w₀)
    have hx₀_inl : ∀ j : Fin (d + 1), x₀ (e (Sum.inl j)) = u₀ j := by
      intro j
      have h3 : x₀ (e (Sum.inl j)) = (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inl j) := by
        dsimp only [x₀, ψ, MeasurableEquiv.trans_apply, ψ₃]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) e (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inl j)
      have h2 : (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inl j) = (ψ₁ (u₀, w₀)).1 ⟨Sum.inl j, rfl⟩ := by
        dsimp only [ψ₂]
        rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        simp [p]
      have h1 : (ψ₁ (u₀, w₀)).1 ⟨Sum.inl j, rfl⟩ = u₀ j :=
        Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_left u₀ j
      rw [h3, h2, h1]
    have hx₀_inr : (fun l : Fin m ↦ x₀ (e (Sum.inr l))) = w₀ := by
      ext l
      have h3 : x₀ (e (Sum.inr l)) = (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inr l) := by
        dsimp only [x₀, ψ, MeasurableEquiv.trans_apply, ψ₃]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) e (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inr l)
      have h2 : (ψ₂ (ψ₁ (u₀, w₀))) (Sum.inr l) = (ψ₁ (u₀, w₀)).2 ⟨Sum.inr l, by simp [p]⟩ := by
        dsimp only [ψ₂]
        rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        simp [p]
      have h1 : (ψ₁ (u₀, w₀)).2 ⟨Sum.inr l, by simp [p]⟩ = w₀ l :=
        Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_right w₀ l
      rw [h3, h2, h1]
    have hex_step : ∀ (x : Fin N → ℝ),
        (∀ j : Fin (d + 1), 0 < x (e (Sum.inl j))) →
        (∀ j : Fin (d + 1), Real.log (x (e (Sum.inl j))) ≤ -R_0) →
        (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U →
        ∃ τ : ℕ, 1 ≤ τ ∧
          (∀ t ≤ τ, Metric.infDist (g^[t] x) H ≤
            C_dist * ∑ j : Fin (d + 1), x (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1), 0 < (g^[τ] x) (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1),
            |Real.log ((g^[τ] x) (e (Sum.inl j))) -
              (M *ᵥ fun k ↦ Real.log (x (e (Sum.inl k)))) j| ≤ C_err) ∧
          (fun l : Fin m ↦ (g^[τ] x) (e (Sum.inr l))) ∈ U := by
      intro x hx_pos hx_log hx_U
      have hx_eta : ∀ j : Fin (d + 1), x (e (Sum.inl j)) ∈ Set.Ioo 0 η := by
        intro j
        refine ⟨hx_pos j, ?_⟩
        have h1 : x (e (Sum.inl j)) = Real.exp (Real.log (x (e (Sum.inl j)))) :=
          (Real.exp_log (hx_pos j)).symm
        rw [h1]
        exact (Real.exp_le_exp.mpr (hx_log j)).trans_lt hexp_lt_eta
      obtain ⟨τ, hτ1, hdist, hIoo1, herr_step, hU'⟩ := hret x hx_eta hx_U
      exact ⟨τ, hτ1, hdist, fun j ↦ (hIoo1 j).1, herr_step, hU'⟩
    let nextTau : (Fin N → ℝ) → ℕ := fun x ↦
      if h : (∀ j : Fin (d + 1), 0 < x (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1), Real.log (x (e (Sum.inl j))) ≤ -R_0) ∧
          (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U then
        (hex_step x h.1 h.2.1 h.2.2).choose
      else 1
    let T : ℕ → ℕ := Nat.rec 0 (fun _ acc ↦ acc + nextTau (g^[acc] x₀))
    let x_seq : ℕ → (Fin N → ℝ) := fun k ↦ g^[T k] x₀
    let y_seq : ℕ → (Fin (d + 1) → ℝ) := fun k j ↦ Real.log (x_seq k (e (Sum.inl j)))
    have hy0_mem : y_seq 0 ∈ Y₀ := by
      have : y_seq 0 = fun j ↦ Real.log (u₀ j) := by
        ext j
        simp [y_seq, x_seq, T, hx₀_inl]
      rw [this]
      exact hu₀.2
    have hex_tau_spec : ∀ x : Fin N → ℝ,
        (∀ j : Fin (d + 1), 0 < x (e (Sum.inl j))) →
        (∀ j : Fin (d + 1), Real.log (x (e (Sum.inl j))) ≤ -R_0) →
        (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U →
        1 ≤ nextTau x ∧
          (∀ t ≤ nextTau x, Metric.infDist (g^[t] x) H ≤
            C_dist * ∑ j : Fin (d + 1), x (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1), 0 < (g^[nextTau x] x) (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1),
            |Real.log ((g^[nextTau x] x) (e (Sum.inl j))) -
              (M *ᵥ fun k ↦ Real.log (x (e (Sum.inl k)))) j| ≤ C_err) ∧
          (fun l : Fin m ↦ (g^[nextTau x] x) (e (Sum.inr l))) ∈ U := by
      intro x hx1 hx2 hx3
      have hcond : (∀ j : Fin (d + 1), 0 < x (e (Sum.inl j))) ∧
          (∀ j : Fin (d + 1), Real.log (x (e (Sum.inl j))) ≤ -R_0) ∧
          (fun l : Fin m ↦ x (e (Sum.inr l))) ∈ U := ⟨hx1, hx2, hx3⟩
      have htau_eq : nextTau x = (hex_step x hx1 hx2 hx3).choose := by
        dsimp only [nextTau]; split_ifs; rfl
      rw [htau_eq]
      exact (hex_step x hx1 hx2 hx3).choose_spec
    have hstep_good : ∀ k : ℕ,
        (∀ j : Fin (d + 1), 0 < x_seq k (e (Sum.inl j))) ∧
        (∀ j : Fin (d + 1), y_seq k j ≤ -R_0) ∧
        (fun l : Fin m ↦ x_seq k (e (Sum.inr l))) ∈ U ∧
        (∀ r < k, ∀ j : Fin (d + 1), |y_seq (r + 1) j - (M *ᵥ y_seq r) j| ≤ C_err) := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun j ↦ by simp [x_seq, T, hx₀_inl, hu₀.1 j], fun j ↦ ?_,
          by simp [x_seq, T, hx₀_inr, hw₀], fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩
        let y_const : ℕ → (Fin (d + 1) → ℝ) := fun r ↦ (M ^ r) *ᵥ y_seq 0
        have hyc_err : ∀ (r : ℕ) (j' : Fin (d + 1)),
            |y_const (r + 1) j' - (M *ᵥ y_const r) j'| ≤ C_err := by
          intro r j'
          have hstep_eq : y_const (r + 1) = M *ᵥ y_const r := by
            dsimp only [y_const]; rw [pow_succ', Matrix.mulVec_mulVec]
          rw [hstep_eq, sub_self, abs_zero]; exact hCerr
        simpa [y_const] using (hlog_dom y_const (by simpa [y_const] using hy0_mem) hyc_err).1 0 j
      | succ k ih =>
        obtain ⟨ih_pos, ih_log, ih_U, ih_err⟩ := ih
        obtain ⟨_, _, hτ_pos, hτ_err, hτ_U⟩ := hex_tau_spec (x_seq k) ih_pos ih_log ih_U
        have hx_succ : x_seq (k + 1) = g^[nextTau (x_seq k)] (x_seq k) := by
          dsimp only [x_seq, T]; rw [add_comm, Function.iterate_add_apply]
        have hk1_err : ∀ r < k + 1, ∀ j : Fin (d + 1),
            |y_seq (r + 1) j - (M *ᵥ y_seq r) j| ≤ C_err := by
          intro r hr j
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact ih_err r hlt j
          · dsimp only [y_seq]; rw [hx_succ]; exact hτ_err j
        refine ⟨by rw [hx_succ]; exact hτ_pos, fun j ↦ ?_, by rw [hx_succ]; exact hτ_U, hk1_err⟩
        let y_trunc : ℕ → (Fin (d + 1) → ℝ) := fun r ↦
          if r ≤ k + 1 then y_seq r else (M ^ (r - (k + 1))) *ᵥ y_seq (k + 1)
        have hyt_err : ∀ (r : ℕ) (j' : Fin (d + 1)),
            |y_trunc (r + 1) j' - (M *ᵥ y_trunc r) j'| ≤ C_err := by
          intro r j'
          by_cases hr_lt : r < k + 1
          · have hr1 : r + 1 ≤ k + 1 := hr_lt
            simp only [y_trunc, hr1, hr_lt.le, ↓reduceIte]; exact hk1_err r hr_lt j'
          · have hr_ge : k + 1 ≤ r := Nat.not_lt.mp hr_lt
            have hr1_not : ¬ r + 1 ≤ k + 1 := by omega
            simp only [y_trunc, hr1_not, ↓reduceIte]
            by_cases hr_eq : r = k + 1
            · subst hr_eq; simp [sub_self, hCerr]
            · have hr0_not : ¬ r ≤ k + 1 := by omega
              have hpow_sub : r + 1 - (k + 1) = (r - (k + 1)) + 1 := by omega
              simp only [hr0_not, ↓reduceIte]
              rw [hpow_sub, pow_succ', Matrix.mulVec_mulVec, sub_self, abs_zero]; exact hCerr
        simpa [y_trunc] using
          (hlog_dom y_trunc (by simpa [y_trunc] using hy0_mem) hyt_err).1 (k + 1) j
    have hy_seq_dom := hlog_dom y_seq hy0_mem
      (fun k j ↦ (hstep_good (k + 1)).2.2.2 k (Nat.lt_succ_self k) j)
    have hT_step : ∀ k : ℕ, 1 ≤ nextTau (x_seq k) ∧
        ∀ t ≤ nextTau (x_seq k),
          Metric.infDist (g^[T k + t] x₀) H ≤
            C_dist * ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j)) := by
      intro k
      obtain ⟨h1, h2, h3, _⟩ := hstep_good k
      obtain ⟨ht1, htd, _, _, _⟩ := hex_tau_spec (x_seq k) h1 h2 h3
      refine ⟨ht1, fun t ht ↦ ?_⟩
      rw [add_comm (T k) t, Function.iterate_add_apply]; exact htd t ht
    have hT_mono : Monotone T := monotone_nat_of_le_succ fun k ↦ Nat.le_add_right _ _
    have hcover : ∀ i : ℕ, ∃ k t : ℕ, t < nextTau (x_seq k) ∧ i = T k + t := by
      intro i
      induction i with
      | zero => exact ⟨0, 0, (hT_step 0).1, rfl⟩
      | succ i ih =>
        obtain ⟨k, t, ht_lt, rfl⟩ := ih
        by_cases ht1 : t + 1 < nextTau (x_seq k)
        · exact ⟨k, t + 1, ht1, by ring⟩
        · have ht_eq : t + 1 = nextTau (x_seq k) := by omega
          refine ⟨k + 1, 0, (hT_step (k + 1)).1, ?_⟩
          change T k + t + 1 = T k + nextTau (x_seq k) + 0; omega
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨k, t, ht_lt, rfl⟩ := hcover i
      have hsum_le : ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j)) ≤
          ((d + 1 : ℕ) : ℝ) * Real.exp (-R_0) := by
        calc ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j))
            ≤ ∑ _j : Fin (d + 1), Real.exp (-R_0) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← Real.exp_log ((hstep_good k).1 j)]
              exact Real.exp_le_exp.mpr ((hstep_good k).2.1 j)
          _ = ((d + 1 : ℕ) : ℝ) * Real.exp (-R_0) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc Metric.infDist (g^[T k + t] x₀) H
          ≤ C_dist * ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j)) := (hT_step k).2 t ht_lt.le
        _ ≤ C_dist * (((d + 1 : ℕ) : ℝ) * Real.exp (-R_0)) :=
            mul_le_mul_of_nonneg_left hsum_le hCdist
        _ = C_dist * ((d + 1 : ℕ) : ℝ) * Real.exp (-R_0) := by ring
        _ < δ := hexp_dist_lt
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hrate_tendsto : Tendsto
          (fun k : ℕ ↦ C_dist * ((d + 1 : ℕ) : ℝ) * Real.exp (-c_rate * lamMax ^ k))
          atTop (𝓝 0) := by
        have hpow_top : Tendsto (fun k : ℕ ↦ c_rate * lamMax ^ k) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hlam).const_mul_atTop hcrate_pos
        have hneg_bot : Tendsto (fun k : ℕ ↦ -(c_rate * lamMax ^ k)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hpow_top
        have hexp_zero : Tendsto (fun k : ℕ ↦ Real.exp (-c_rate * lamMax ^ k)) atTop (𝓝 0) := by
          have hcomp := Real.tendsto_exp_atBot.comp hneg_bot
          simpa [Function.comp_def, neg_mul] using hcomp
        simpa using hexp_zero.const_mul (C_dist * ((d + 1 : ℕ) : ℝ))
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hrate_tendsto ε hε
      set K : ℕ := max N₀ K₁
      refine ⟨T K, fun i hi ↦ ?_⟩
      obtain ⟨k, t, ht_lt, rfl⟩ := hcover i
      have hk_ge_K : K ≤ k := by
        by_contra hlt
        have hT_le : T (k + 1) ≤ T K := hT_mono (Nat.not_le.mp hlt)
        have hT_succ : T (k + 1) = T k + nextTau (x_seq k) := rfl
        omega
      have hsum_le : ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j)) ≤
          ((d + 1 : ℕ) : ℝ) * Real.exp (-c_rate * lamMax ^ k) := by
        calc ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j))
            ≤ ∑ _j : Fin (d + 1), Real.exp (-c_rate * lamMax ^ k) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← Real.exp_log ((hstep_good k).1 j)]
              exact Real.exp_le_exp.mpr
                (hy_seq_dom.2 k ((le_max_left N₀ K₁).trans hk_ge_K) j)
          _ = ((d + 1 : ℕ) : ℝ) * Real.exp (-c_rate * lamMax ^ k) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hK1_bound := hK₁ k ((le_max_right N₀ K₁).trans hk_ge_K)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK1_bound
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      calc Metric.infDist (g^[T k + t] x₀) H
          ≤ C_dist * ∑ j : Fin (d + 1), x_seq k (e (Sum.inl j)) := (hT_step k).2 t ht_lt.le
        _ ≤ C_dist * (((d + 1 : ℕ) : ℝ) * Real.exp (-c_rate * lamMax ^ k)) :=
            mul_le_mul_of_nonneg_left hsum_le hCdist
        _ = C_dist * ((d + 1 : ℕ) : ℝ) * Real.exp (-c_rate * lamMax ^ k) := by ring
        _ < ε := hK1_bound
  have hprod_pos : 0 < (volume.prod volume) (A_u ×ˢ U) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hAu_open.measure_pos volume hAu_ne).ne'
      (hU_open.measure_pos volume hU_ne).ne'
  have himg_meas : volume (ψ '' (A_u ×ˢ U)) = (volume.prod volume) (A_u ×ˢ U) := by
    rw [← hψ_mp.measure_preimage_equiv (ψ '' (A_u ×ˢ U)), MeasurableEquiv.preimage_image]
  exact hprod_pos.trans_le (himg_meas ▸ measure_mono hsub_basin)

end PodviginaFAS

/-! ### 5. Nontrivial positive and negative FAS witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Active witness on `Fin 2 → ℝ` exercising
`isFragmentarilyAsymptoticallyStable_of_hasLogPoincareTransition`: for
`g (x₀, x₁) = (x₀^2, x₁ / 2)`, the invariant hyperplane `H = {x | x 0 = 0}` has a logarithmic
Poincaré transition with `M = !![2]` (`lamMax = 2 > 1`) and is fragmentarily asymptotically
stable. -/
theorem isFragmentarilyAsymptoticallyStable_finTwo_quadratic_half :
    IsFragmentarilyAsymptoticallyStable
      (fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ if i = 0 then (x 0) ^ 2 else (1 / 2 : ℝ) * x 1)
      {x : Fin 2 → ℝ | x 0 = 0} := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x i ↦ if i = 0 then (x 0) ^ 2 else (1 / 2 : ℝ) * x 1
  let H : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 = 0}
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := fun s ↦ by rcases s with j | j <;> fin_cases j <;> simp
      right_inv := fun i ↦ by fin_cases i <;> simp }
  let U : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | w 0 ∈ Set.Ioo (-1 : ℝ) 1}
  have htrans : HasLogPoincareTransition (rfl : 1 + 1 = 2) g H M := by
    refine ⟨fun x hx ↦ by change g x 0 = 0; simp [g, show x 0 = 0 from hx], 1 / 2, 0, 1, e, U,
      by norm_num, le_rfl, zero_le_one, ?_, ⟨fun _ ↦ 0, by simp [U]⟩, ?_⟩
    · exact isOpen_Ioo.preimage (continuous_apply 0)
    · intro x hx_u hx_w
      have hu0 : 0 < x 0 := by simpa [e] using (hx_u 0).1
      have hu1 : x 0 < 1 / 2 := by simpa [e] using (hx_u 0).2
      refine ⟨1, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · have hy : (![0, x 1] : Fin 2 → ℝ) ∈ H := by simp [H]
          have hle : Metric.infDist x H ≤ dist x ![0, x 1] := Metric.infDist_le_dist_of_mem hy
          have hdist : dist x ![0, x 1] ≤ |x 0| := by
            rw [dist_pi_le_iff (abs_nonneg _)]
            intro i
            fin_cases i <;> simp
          simp only [Function.iterate_zero_apply, one_mul, Fin.sum_univ_one, e]
          rw [abs_of_pos hu0] at hdist
          exact hle.trans hdist
        · have hy : (![0, (1 / 2 : ℝ) * x 1] : Fin 2 → ℝ) ∈ H := by simp [H]
          have hle : Metric.infDist (g^[1] x) H ≤ dist (g^[1] x) ![0, (1 / 2 : ℝ) * x 1] :=
            Metric.infDist_le_dist_of_mem hy
          have hdist : dist (g^[1] x) ![0, (1 / 2 : ℝ) * x 1] ≤ (x 0) ^ 2 := by
            rw [dist_pi_le_iff (sq_nonneg (x 0))]
            intro i
            fin_cases i <;> simp [g, sq_nonneg]
          simp only [one_mul, Fin.sum_univ_one, e]
          have hsq : (x 0) ^ 2 ≤ x 0 := by nlinarith
          exact hle.trans (hdist.trans hsq)
      · intro j
        fin_cases j
        change (x 0) ^ 2 ∈ Set.Ioo (0 : ℝ) 1
        exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
      · intro j
        fin_cases j
        have hlog : Real.log ((x 0) ^ 2) = 2 * Real.log (x 0) := Real.log_pow (x 0) 2
        have hlhs : Real.log ((g^[1] x) (e (Sum.inl 0))) = 2 * Real.log (x 0) := by
          simp [g, e]
        have hrhs : (M *ᵥ fun k ↦ Real.log (x (e (Sum.inl k)))) 0 = 2 * Real.log (x 0) := by
          simp [M, Matrix.mulVec, dotProduct, e]
        simp only [Fin.zero_eta]
        rw [hlhs, hrhs, sub_self, abs_zero]
      · change x 1 ∈ Set.Ioo (-1 : ℝ) 1 at hx_w
        change (1 / 2 : ℝ) * x 1 ∈ Set.Ioo (-1 : ℝ) 1
        exact ⟨by linarith [hx_w.1], by linarith [hx_w.2]⟩
  have hchar : M.charpoly = Polynomial.X - Polynomial.C 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_one]
    simp [M, Matrix.charmatrix]
  refine isFragmentarilyAsymptoticallyStable_of_hasLogPoincareTransition
    (lamMax := 2) (vMax := fun _ ↦ 1) le_rfl htrans (by norm_num) (fun _ ↦ zero_lt_one)
    ?_ ?_ ?_
  · ext i; fin_cases i; simp [M, Matrix.mulVec, dotProduct]
  · rw [hchar, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero]
    simp
  · intro μ hroot hne
    exfalso
    apply hne
    rw [Polynomial.IsRoot, Matrix.charpoly_map, hchar, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hroot
    simpa using hroot

/-- Non-vacuity witness on `Fin 2 → ℝ`: there exist a map `g` and a nonempty invariant set `H`
that is fragmentarily asymptotically stable under `g`. -/
theorem exists_isFragmentarilyAsymptoticallyStable_finTwo :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (H : Set (Fin 2 → ℝ)),
      H.Nonempty ∧ IsFragmentarilyAsymptoticallyStable g H :=
  ⟨_, {x : Fin 2 → ℝ | x 0 = 0}, ⟨0, rfl⟩,
    isFragmentarilyAsymptoticallyStable_finTwo_quadratic_half⟩

/-- Negative witness on `Fin 2 → ℝ`: for the expanding map `x ↦ (2 : ℝ) • x`, the singleton `{0}`
has `1`-local basin equal to `{0}` of Lebesgue measure zero and is not fragmentarily
asymptotically stable. -/
theorem not_isFragmentarilyAsymptoticallyStable_two_smul_finTwo :
    ¬ IsFragmentarilyAsymptoticallyStable (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) {0} := by
  intro hfas
  have hpos := hfas.volume_localBasin_pos zero_lt_one
  have hsub : localBasin (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) {0} 1 ⊆ ({0} : Set (Fin 2 → ℝ)) := by
    intro x hx
    rw [Set.mem_singleton_iff]
    by_contra hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hiter : ∀ k : ℕ, (fun y : Fin 2 → ℝ ↦ (2 : ℝ) • y)^[k] x = ((2 : ℝ) ^ k) • x := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
        (1 / ‖x‖)).exists
    have hlt := hx.1 N
    rw [hiter N, Metric.infDist_singleton, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (by norm_num) N)] at hlt
    have hge : 1 ≤ (2 : ℝ) ^ N * ‖x‖ := (div_le_iff₀ hnorm_pos).mp hN
    linarith
  have hzero : volume (localBasin (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) {0} 1) = 0 :=
    measure_mono_null hsub (measure_singleton 0)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-tautology witness on `Fin 2 → ℝ`: there exist a map `g` and a nonempty forward-invariant
set `H` that is not fragmentarily asymptotically stable under `g`. -/
theorem exists_not_isFragmentarilyAsymptoticallyStable_finTwo :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (H : Set (Fin 2 → ℝ)),
      H.Nonempty ∧ Set.MapsTo g H H ∧ ¬ IsFragmentarilyAsymptoticallyStable g H :=
  ⟨fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x, {0}, ⟨0, rfl⟩,
    fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx],
    not_isFragmentarilyAsymptoticallyStable_two_smul_finTwo⟩

end Witnesses

end Dynamics
