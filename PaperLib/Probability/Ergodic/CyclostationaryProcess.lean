module

public import PaperLib.Probability.MarkovChain.InhomogeneousChain
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Cyclostationary Discrete-Time Processes and Periodic Markov Chains

This module develops the measure-theoretic foundations of discrete-time strictly cyclostationary
stochastic processes on arbitrary measurable state spaces and characterizes time-inhomogeneous and
$T$-periodic Markov chain trajectory measures (`PaperLib.ProbabilityTheory.inhomogMarkovLaw` from
`PaperLib.Probability.MarkovChain.InhomogeneousChain`):

- **Strict discrete-time cyclostationarity** (`PaperLib.ProbabilityTheory.IsCyclostationary`):
  invariance of all finite-lag joint distributions `(X (t + m 0), …, X (t + m (k - 1)))` under time
  shifts by an integer period `T : ℕ`, coordinatewise almost-everywhere measurability,
  almost-everywhere congruence invariance, and equivalence with arbitrary signed integer lag offsets
  `m : Fin k → ℤ` satisfying `0 ≤ (t : ℤ) + m i`
  (`PaperLib.ProbabilityTheory.isCyclostationary_iff_int_offsets`).
- **Structural permanence and path-shift characterization**: stability under harmonic period
  multiples `T * c` and `c * T`, fixed time translations, periodic single-time and two-time lag
  marginals, measurable preimage probabilities, Bochner expectations, time-periodic pointwise and
  sliding-block measurable observation maps
  (`PaperLib.ProbabilityTheory.IsCyclostationary.comp_periodic`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.comp_periodic_block`), and the dynamical bridge and
  finite-measure characterization via invariance of the path law under the $T$-step trajectory
  shift `fun ω n ↦ ω (n + T)`.
- **Time-inhomogeneous and $T$-periodic Markov chains**: recursive marginals
  `PaperLib.ProbabilityTheory.inhomogMarginal` for
  `PaperLib.ProbabilityTheory.inhomogMarkovLaw`, prefix Markov recursion, single-time and one-step
  uniqueness and time-shift pushforward laws, strict $T$-cyclostationarity of $T$-periodic Markov
  chains started from cycle-invariant initial laws (`inhomogMarginal μ₀ κ T = μ₀`), and an explicit
  two-state $2$-periodic non-stationary Markov chain witness on `Bool`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsCyclostationary`,
  `PaperLib.ProbabilityTheory.isCyclostationary_iff_int_offsets`: strict cyclostationarity with
  period `T` and equivalence with signed integer lag offsets.
- `PaperLib.ProbabilityTheory.IsCyclostationary.mul_right`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.mul_left`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.identDistrib_apply`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.map_eq`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.identDistrib_pair`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.measure_preimage_eq`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.integral_comp_eq`,
  `PaperLib.ProbabilityTheory.IsCyclostationary.comp_periodic`: structural permanence, marginal and
  expectation periodicity, and periodic observation invariance.
- `PaperLib.ProbabilityTheory.isCyclostationary_of_hasLaw_of_measurePreserving_shift`,
  `PaperLib.ProbabilityTheory.isCyclostationary_of_measurePreserving_shift`,
  `PaperLib.ProbabilityTheory.isCyclostationary_iff_measurePreserving_shift_pathLaw`,
  `PaperLib.ProbabilityTheory.isCyclostationary_coord_iff_measurePreserving_shift`: canonical
  path-space $T$-step shift bridges and finite-measure characterizations.
- `PaperLib.ProbabilityTheory.inhomogMarginal`,
  `PaperLib.ProbabilityTheory.map_eval_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.map_pair_succ_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.eq_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.map_shift_inhomogMarkovLaw`: recursive marginals and
  finite-dimensional laws for time-inhomogeneous Markov trajectory measures.
- `PaperLib.ProbabilityTheory.inhomogMarginal_add_period`,
  `PaperLib.ProbabilityTheory.inhomogMarginal_eq_mod`,
  `PaperLib.ProbabilityTheory.measurePreserving_shift_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.isCyclostationary_inhomogMarkovLaw`,
  `PaperLib.ProbabilityTheory.isCyclostationary_inhomogMarkovLaw_iff`: cyclostationarity of
  $T$-periodic Markov chains under cycle-invariant initial distributions.
- `PaperLib.ProbabilityTheory.alternatingBoolKernel`,
  `PaperLib.ProbabilityTheory.alternatingBoolLaw`,
  `PaperLib.ProbabilityTheory.isCyclostationary_alternatingBoolLaw`,
  `PaperLib.ProbabilityTheory.not_isCyclostationary_one_alternatingBoolLaw`: concrete $2$-periodic
  strictly non-stationary two-state Markov chain witness.
-/

public section

open Finset Function MeasureTheory Preorder ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strict Cyclostationarity and Signed-Offset Equivalence -/

section Defs

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A discrete-time stochastic process `X : ℕ → Ω → α` is *strictly cyclostationary* with respect
to `P` with integer period `T : ℕ` if for every tuple length `k : ℕ`, every nonnegative lag tuple
`m : Fin k → ℕ`, and every base time `t : ℕ`, the finite-lag random vectors
`ω ↦ (i ↦ X (t + m i) ω)` and `ω ↦ (i ↦ X (t + m i + T) ω)` are identically distributed under
`P`. -/
@[expose]
def IsCyclostationary (X : ℕ → Ω → α) (P : Measure Ω) (T : ℕ) : Prop :=
  ∀ (k : ℕ) (m : Fin k → ℕ) (t : ℕ),
    IdentDistrib (fun ω (i : Fin k) ↦ X (t + m i) ω)
      (fun ω (i : Fin k) ↦ X (t + m i + T) ω) P P

/-- Definitional unfolding of `IsCyclostationary`. -/
theorem isCyclostationary_def (X : ℕ → Ω → α) (P : Measure Ω) (T : ℕ) :
    IsCyclostationary X P T =
      ∀ (k : ℕ) (m : Fin k → ℕ) (t : ℕ),
        IdentDistrib (fun ω (i : Fin k) ↦ X (t + m i) ω)
          (fun ω (i : Fin k) ↦ X (t + m i + T) ω) P P := rfl

@[grind =]
theorem isCyclostationary_iff {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} :
    IsCyclostationary X P T ↔
      ∀ (k : ℕ) (m : Fin k → ℕ) (t : ℕ),
        IdentDistrib (fun ω (i : Fin k) ↦ X (t + m i) ω)
          (fun ω (i : Fin k) ↦ X (t + m i + T) ω) P P := Iff.rfl

/-- Every coordinate `X t` of a strictly cyclostationary process is `P`-almost everywhere
measurable. -/
theorem IsCyclostationary.aemeasurable {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) : AEMeasurable (X t) P := by
  simpa only [Function.comp_def, Nat.add_zero] using
    ((hX 1 (fun _ ↦ 0) t).comp (measurable_pi_apply (0 : Fin 1))).aemeasurable_fst

/-- The trajectory map `ω ↦ (n ↦ X n ω)` of a strictly cyclostationary process is `P`-almost
everywhere measurable. -/
theorem IsCyclostationary.aemeasurable_path {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) : AEMeasurable (fun ω n ↦ X n ω) P :=
  AEMeasurable.of_eval hX.aemeasurable

/-- A discrete-time process is strictly cyclostationary with period `0` if and only if every
coordinate `X t` is `P`-almost everywhere measurable. -/
theorem isCyclostationary_zero_iff {X : ℕ → Ω → α} {P : Measure Ω} :
    IsCyclostationary X P 0 ↔ ∀ t, AEMeasurable (X t) P :=
  ⟨fun hX ↦ hX.aemeasurable, fun h _ m t ↦ by
    simpa only [Nat.add_zero] using IdentDistrib.refl (AEMeasurable.of_eval fun i ↦ h (t + m i))⟩

/-- Strict cyclostationarity is preserved under coordinatewise `P`-almost everywhere equality. -/
theorem IsCyclostationary.congr_ae {X Y : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (hXY : ∀ t, X t =ᵐ[P] Y t) :
    IsCyclostationary Y P T := fun k m t ↦ by
  have h1 : (fun ω (i : Fin k) ↦ X (t + m i) ω) =ᵐ[P] fun ω (i : Fin k) ↦ Y (t + m i) ω := by
    filter_upwards [ae_all_iff.mpr fun i : Fin k ↦ hXY (t + m i)] with ω hω using funext hω
  have h2 : (fun ω (i : Fin k) ↦ X (t + m i + T) ω) =ᵐ[P]
      fun ω (i : Fin k) ↦ Y (t + m i + T) ω := by
    filter_upwards [ae_all_iff.mpr fun i : Fin k ↦ hXY (t + m i + T)] with ω hω using funext hω
  have hId := hX k m t
  exact (IdentDistrib.of_ae_eq hId.aemeasurable_fst h1).symm.trans
    (hId.trans (IdentDistrib.of_ae_eq hId.aemeasurable_snd h2))

/-- Coordinatewise `P`-almost everywhere equal processes have equivalent strict
cyclostationarity. -/
theorem isCyclostationary_congr_ae {X Y : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hXY : ∀ t, X t =ᵐ[P] Y t) :
    IsCyclostationary X P T ↔ IsCyclostationary Y P T :=
  ⟨fun h ↦ h.congr_ae hXY, fun h ↦ h.congr_ae fun t ↦ (hXY t).symm⟩

/-- Equivalence between `IsCyclostationary` (nonnegative integer lags) and distributional
invariance for arbitrary signed integer lag offsets `m : Fin k → ℤ` satisfying
`∀ i, 0 ≤ (t : ℤ) + m i`. -/
theorem isCyclostationary_iff_int_offsets {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} :
    IsCyclostationary X P T ↔
      ∀ (k : ℕ) (m : Fin k → ℤ) (t : ℕ), (∀ i, 0 ≤ (t : ℤ) + m i) →
        IdentDistrib (fun ω (i : Fin k) ↦ X ((t : ℤ) + m i).toNat ω)
          (fun ω (i : Fin k) ↦ X ((t : ℤ) + m i + T).toNat ω) P P := by
  refine ⟨fun hX k m t hm ↦ ?_, fun h k m t ↦ ?_⟩
  · let n : Fin k → ℕ := fun i ↦ ((t : ℤ) + m i).toNat
    have hn_add : ∀ i, ((t : ℤ) + m i + T).toNat = n i + T := fun i ↦ by
      have hi := hm i; dsimp only [n]; omega
    simpa only [Nat.zero_add, n, hn_add] using hX k n 0
  · have hm : ∀ i : Fin k, 0 ≤ (t : ℤ) + (m i : ℤ) := fun _ ↦ by positivity
    have h1 : ∀ i : Fin k, ((t : ℤ) + (m i : ℤ)).toNat = t + m i := fun _ ↦ by omega
    have h2 : ∀ i : Fin k, ((t : ℤ) + (m i : ℤ) + T).toNat = t + m i + T := fun _ ↦ by omega
    simpa only [h1, h2] using h k (fun i ↦ (m i : ℤ)) t hm

end Defs

/-! ### 2. Structural Permanence, Marginals, Periodic Observations, and Shift Bridge -/

section Permanence

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- If `X` is strictly cyclostationary with period `T`, then `X` is strictly cyclostationary with
every right multiple period `T * c` (`c : ℕ`). -/
theorem IsCyclostationary.mul_right {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (c : ℕ) : IsCyclostationary X P (T * c) := by
  induction c with
  | zero => exact Nat.mul_zero T ▸ isCyclostationary_zero_iff.mpr hX.aemeasurable
  | succ c ih =>
    intro k m t
    have hstep2 := hX k m (t + T * c)
    have heq1 : (fun ω (i : Fin k) ↦ X (t + T * c + m i) ω) =
        fun ω (i : Fin k) ↦ X (t + m i + T * c) ω := by funext ω i; congr 1; omega
    have heq2 : (fun ω (i : Fin k) ↦ X (t + T * c + m i + T) ω) =
        fun ω (i : Fin k) ↦ X (t + m i + T * (c + 1)) ω := by funext ω i; congr 1; ring
    rw [heq1, heq2] at hstep2
    exact (ih k m t).trans hstep2

/-- If `X` is strictly cyclostationary with period `T`, then `X` is strictly cyclostationary with
every left multiple period `c * T` (`c : ℕ`). -/
theorem IsCyclostationary.mul_left {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (c : ℕ) : IsCyclostationary X P (c * T) :=
  Nat.mul_comm c T ▸ hX.mul_right c

/-- Translating time by a fixed offset `s : ℕ` preserves strict cyclostationarity with period
`T`. -/
theorem IsCyclostationary.shift_time {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (s : ℕ) :
    IsCyclostationary (fun t ω ↦ X (t + s) ω) P T := fun k m t ↦ by
  have h := hX k m (t + s)
  have heq1 : (fun ω (i : Fin k) ↦ X (t + s + m i) ω) =
      fun ω (i : Fin k) ↦ X (t + m i + s) ω := by funext ω i; congr 1; omega
  have heq2 : (fun ω (i : Fin k) ↦ X (t + s + m i + T) ω) =
      fun ω (i : Fin k) ↦ X (t + m i + T + s) ω := by funext ω i; congr 1; omega
  rwa [heq1, heq2] at h

/-- A discrete-time process is strictly cyclostationary with period `1` if and only if it is
strictly cyclostationary with every integer period `T : ℕ`. -/
theorem isCyclostationary_one_iff_forall {X : ℕ → Ω → α} {P : Measure Ω} :
    IsCyclostationary X P 1 ↔ ∀ T : ℕ, IsCyclostationary X P T :=
  ⟨fun h T ↦ by simpa only [Nat.one_mul] using h.mul_right T, fun h ↦ h 1⟩

/-- Single-time marginal periodicity: `X t` and `X (t + T)` are identically distributed under
`P`. -/
theorem IsCyclostationary.identDistrib_apply {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) : IdentDistrib (X t) (X (t + T)) P P := by
  simpa only [Function.comp_def, Nat.add_zero] using
    (hX 1 (fun _ ↦ 0) t).comp (measurable_pi_apply (0 : Fin 1))

/-- Every coordinate `X t` of a strictly cyclostationary process with period `T` has the same
distribution as its modulo-`T` representative `X (t % T)` (with `t % T < T` whenever `0 < T`). -/
theorem IsCyclostationary.identDistrib_mod {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) :
    IdentDistrib (X t) (X (t % T)) P P := by
  have h := ((hX.mul_right (t / T)).identDistrib_apply (t % T)).symm
  rwa [Nat.mod_add_div] at h

/-- Single-time pushforward law periodicity: `Measure.map (X (t + T)) P = Measure.map (X t) P`. -/
theorem IsCyclostationary.map_eq {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) :
    Measure.map (X (t + T)) P = Measure.map (X t) P :=
  (hX.identDistrib_apply t).symm.map_eq

/-- Modulo reduction of single-time pushforward laws:
`Measure.map (X t) P = Measure.map (X (t % T)) P`. -/
theorem IsCyclostationary.map_eq_mod {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) :
    Measure.map (X t) P = Measure.map (X (t % T)) P :=
  (hX.identDistrib_mod t).map_eq

/-- Measurable event preimage periodicity: `P (X (t + T) ⁻¹' s) = P (X t ⁻¹' s)` for every
measurable set `s`. -/
theorem IsCyclostationary.measure_preimage_eq {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t : ℕ) {s : Set α} (hs : MeasurableSet s) :
    P (X (t + T) ⁻¹' s) = P (X t ⁻¹' s) :=
  (hX.identDistrib_apply t).symm.measure_mem_eq hs

/-- Two-time lag joint distribution periodicity: `(X t, X (t + s))` and
`(X (t + T), X (t + T + s))` are identically distributed under `P`. -/
theorem IsCyclostationary.identDistrib_pair {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) (t s : ℕ) :
    IdentDistrib (fun ω ↦ (X t ω, X (t + s) ω))
      (fun ω ↦ (X (t + T) ω, X (t + T + s) ω)) P P := by
  let m : Fin 2 → ℕ := ![0, s]
  have h := (hX 2 m t).comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have heq1 : ((fun u : Fin 2 → α ↦ (u 0, u 1)) ∘ fun ω i ↦ X (t + m i) ω) =
      fun ω ↦ (X t ω, X (t + s) ω) := by funext ω; simp [m]
  have heq2 : ((fun u : Fin 2 → α ↦ (u 0, u 1)) ∘ fun ω i ↦ X (t + m i + T) ω) =
      fun ω ↦ (X (t + T) ω, X (t + T + s) ω) := by
    funext ω
    simp only [Function.comp_apply, m, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_zero]
    congr 2; omega
  rwa [heq1, heq2] at h

/-- Integrability periodicity for measurable observations into a Borel normed group:
`f ∘ X (t + T)` is `P`-integrable if and only if `f ∘ X t` is `P`-integrable. -/
theorem IsCyclostationary.integrable_comp_iff {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T)
    {f : α → E} (hf : Measurable f) (t : ℕ) :
    Integrable (fun ω ↦ f (X (t + T) ω)) P ↔ Integrable (fun ω ↦ f (X t ω)) P :=
  (((hX.identDistrib_apply t).symm).comp hf).integrable_iff

/-- Expectation periodicity for measurable observations into a Borel real normed space:
`∫ ω, f (X (t + T) ω) ∂P = ∫ ω, f (X t ω) ∂P`. -/
theorem IsCyclostationary.integral_comp_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T)
    {f : α → E} (hf : Measurable f) (t : ℕ) :
    ∫ ω, f (X (t + T) ω) ∂P = ∫ ω, f (X t ω) ∂P :=
  (((hX.identDistrib_apply t).symm).comp hf).integral_eq

/-- Permanence under time-periodic measurable pointwise observation maps: if `X` is strictly
cyclostationary with period `T` and `g : ℕ → α → β` satisfies `∀ t, Measurable (g t)` and
`∀ t a, g (t + T) a = g t a`, then `fun t ω ↦ g t (X t ω)` is strictly cyclostationary with
period `T`. -/
theorem IsCyclostationary.comp_periodic {β : Type*} [MeasurableSpace β]
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ}
    (hX : IsCyclostationary X P T) {g : ℕ → α → β} (hg_meas : ∀ t, Measurable (g t))
    (hg_per : ∀ t a, g (t + T) a = g t a) :
    IsCyclostationary (fun t ω ↦ g t (X t ω)) P T := fun k m t ↦ by
  let Ψ : (Fin k → α) → (Fin k → β) := fun u i ↦ g (t + m i) (u i)
  have hΨ : Measurable Ψ :=
    measurable_pi_iff.mpr fun i ↦ (hg_meas (t + m i)).comp (measurable_pi_apply i)
  have heq : (Ψ ∘ fun ω i ↦ X (t + m i + T) ω) =
      fun ω i ↦ g (t + m i + T) (X (t + m i + T) ω) := by funext ω i; simp [Ψ, hg_per (t + m i)]
  simpa only [heq, Function.comp_def, Ψ] using (hX k m t).comp hΨ

/-- Permanence under time-periodic measurable sliding-block observation maps of window length `r`:
if `G : ℕ → (Fin r → α) → β` is measurable at each time `t` and `T`-periodic in `t`, then
`fun t ω ↦ G t (fun j ↦ X (t + j) ω)` is strictly cyclostationary with period `T`. -/
theorem IsCyclostationary.comp_periodic_block {β : Type*} [MeasurableSpace β] {r : ℕ}
    {X : ℕ → Ω → α} {P : Measure Ω} {T : ℕ} (hX : IsCyclostationary X P T)
    {G : ℕ → (Fin r → α) → β} (hG_meas : ∀ t, Measurable (G t))
    (hG_per : ∀ t u, G (t + T) u = G t u) :
    IsCyclostationary (fun t ω ↦ G t (fun j : Fin r ↦ X (t + j) ω)) P T := fun k m t ↦ by
  let e : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
  let ℓ : Fin (k * r) → ℕ := fun p ↦ m (e.symm p).1 + (e.symm p).2
  let Ψ : (Fin (k * r) → α) → (Fin k → β) := fun u i ↦ G (t + m i) (fun j ↦ u (e (i, j)))
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦
    (hG_meas (t + m i)).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e (i, j)))
  have h := (hX (k * r) ℓ t).comp hΨ
  have heq1 : (Ψ ∘ fun ω p ↦ X (t + ℓ p) ω) =
      fun ω i ↦ G (t + m i) (fun j : Fin r ↦ X (t + m i + j) ω) := by
    funext ω i; simp only [Function.comp_apply, Ψ, ℓ, Equiv.symm_apply_apply]
    congr 1; funext j; congr 1; omega
  have heq2 : (Ψ ∘ fun ω p ↦ X (t + ℓ p + T) ω) =
      fun ω i ↦ G (t + m i + T) (fun j : Fin r ↦ X (t + m i + T + j) ω) := by
    funext ω i
    simp only [Function.comp_apply, Ψ, ℓ, Equiv.symm_apply_apply, ← hG_per (t + m i)]
    congr 1; funext j; congr 1; omega
  rwa [heq1, heq2] at h

/-- Path-law shift-invariance bridge: if the trajectory map `ω ↦ (n ↦ X n ω)` has law `Q` under `P`
and the $T$-step trajectory shift `u ↦ (n ↦ u (n + T))` preserves `Q`, then `X` is strictly
cyclostationary with period `T` under `P`. -/
theorem isCyclostationary_of_hasLaw_of_measurePreserving_shift
    {X : ℕ → Ω → α} {P : Measure Ω} {Q : Measure (ℕ → α)} {T : ℕ}
    (hLaw : HasLaw (fun ω n ↦ X n ω) Q P)
    (hShift : MeasurePreserving (fun (u : ℕ → α) n ↦ u (n + T)) Q Q) :
    IsCyclostationary X P T := fun k m t ↦ by
  let Φ : (ℕ → α) → (Fin k → α) := fun u i ↦ u (t + m i)
  have hΦ : AEMeasurable Φ Q :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t + m i)).aemeasurable
  exact ((hasLaw_map hΦ).comp hLaw).identDistrib ((hasLaw_map hΦ).comp (hShift.comp_hasLaw hLaw))

/-- Canonical coordinate shift-invariance bridge: if the $T$-step shift `ω ↦ (n ↦ ω (n + T))`
preserves a measure `P` on `ℕ → α`, then the coordinate process `fun t ω ↦ ω t` is strictly
cyclostationary with period `T` under `P`. -/
theorem isCyclostationary_of_measurePreserving_shift {P : Measure (ℕ → α)} {T : ℕ}
    (hShift : MeasurePreserving (fun (ω : ℕ → α) n ↦ ω (n + T)) P P) :
    IsCyclostationary (fun t (ω : ℕ → α) ↦ ω t) P T :=
  isCyclostationary_of_hasLaw_of_measurePreserving_shift HasLaw.id hShift

/-- Finite-measure dynamical characterization of strict cyclostationarity: under a finite measure
`P`, a process `X : ℕ → Ω → α` is strictly cyclostationary with period `T` if and only if every
coordinate `X n` is `P`-almost everywhere measurable and the $T$-step shift `u ↦ (n ↦ u (n + T))`
preserves the path law `P.map (fun ω n ↦ X n ω)`. -/
theorem isCyclostationary_iff_measurePreserving_shift_pathLaw
    {X : ℕ → Ω → α} {P : Measure Ω} [IsFiniteMeasure P] {T : ℕ} :
    IsCyclostationary X P T ↔
      (∀ n, AEMeasurable (X n) P) ∧
        MeasurePreserving (fun (u : ℕ → α) n ↦ u (n + T))
          (P.map fun ω n ↦ X n ω) (P.map fun ω n ↦ X n ω) := by
  refine ⟨fun hX ↦ ⟨hX.aemeasurable, ?_⟩, fun ⟨hmeas, hShift⟩ ↦
    isCyclostationary_of_hasLaw_of_measurePreserving_shift
      (hasLaw_map (AEMeasurable.of_eval hmeas)) hShift⟩
  have hshift_meas : Measurable (fun (u : ℕ → α) n ↦ u (n + T)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + T)
  refine ⟨hshift_meas, ?_⟩
  have hpath : AEMeasurable (fun ω n ↦ X n ω) P := hX.aemeasurable_path
  refine (TauCeti.Probability.measure_eq_of_prefixProj_map_eq
    (μ := P.map fun ω n ↦ X n ω) fun N ↦ ?_).symm
  have hpN : Measurable (TauCeti.Probability.prefixProj α N) :=
    TauCeti.Probability.measurable_prefixProj N
  rw [Measure.map_map hpN hshift_meas,
    AEMeasurable.map_map_of_aemeasurable (hpN.comp hshift_meas).aemeasurable hpath,
    AEMeasurable.map_map_of_aemeasurable hpN.aemeasurable hpath]
  have hL : ((TauCeti.Probability.prefixProj α N ∘ fun u n ↦ u (n + T)) ∘ fun ω n ↦ X n ω) =
      fun ω (i : Fin N) ↦ X (0 + (i : ℕ) + T) ω := by
    funext ω i; simp [TauCeti.Probability.prefixProj_apply]
  have hR : (TauCeti.Probability.prefixProj α N ∘ fun ω n ↦ X n ω) =
      fun ω (i : Fin N) ↦ X (0 + (i : ℕ)) ω := by
    funext ω i; simp [TauCeti.Probability.prefixProj_apply]
  rw [hL, hR, (hX N (fun i : Fin N ↦ (i : ℕ)) 0).map_eq]

/-- On a finite measure space `(ℕ → α, P)`, the canonical coordinate process is strictly
cyclostationary with period `T` if and only if the $T$-step shift `ω ↦ (n ↦ ω (n + T))` preserves
`P`. -/
theorem isCyclostationary_coord_iff_measurePreserving_shift
    {P : Measure (ℕ → α)} [IsFiniteMeasure P] {T : ℕ} :
    IsCyclostationary (fun t (ω : ℕ → α) ↦ ω t) P T ↔
      MeasurePreserving (fun (ω : ℕ → α) n ↦ ω (n + T)) P P := by
  refine ⟨fun hX ↦ ?_, isCyclostationary_of_measurePreserving_shift⟩
  have h := (isCyclostationary_iff_measurePreserving_shift_pathLaw.mp hX).2
  rwa [show (fun (ω : ℕ → α) n ↦ ω n) = id from rfl, Measure.map_id] at h

end Permanence

/-! ### 3. Time-Inhomogeneous Markov Chains via Ionescu–Tulcea Trajectory Measures -/

section InhomogeneousMarkov

variable {α : Type*} [MeasurableSpace α]

/-- Recursive single-time marginal sequence of a time-inhomogeneous Markov chain started from `μ₀`
under transition kernels `κ`: `inhomogMarginal μ₀ κ 0 = μ₀` and
`inhomogMarginal μ₀ κ (n + 1) = (κ n) ∘ₘ (inhomogMarginal μ₀ κ n)`. -/
@[expose]
noncomputable def inhomogMarginal (μ₀ : Measure α) (κ : ℕ → Kernel α α) : ℕ → Measure α
  | 0 => μ₀
  | n + 1 => (κ n) ∘ₘ inhomogMarginal μ₀ κ n

@[simp, grind =]
theorem inhomogMarginal_zero (μ₀ : Measure α) (κ : ℕ → Kernel α α) :
    inhomogMarginal μ₀ κ 0 = μ₀ := rfl

@[simp, grind =]
theorem inhomogMarginal_succ (μ₀ : Measure α) (κ : ℕ → Kernel α α) (n : ℕ) :
    inhomogMarginal μ₀ κ (n + 1) = (κ n) ∘ₘ inhomogMarginal μ₀ κ n := rfl

/-- Every recursive marginal `inhomogMarginal μ₀ κ n` is a probability measure when `μ₀` is a
probability measure and each `κ n` is a Markov kernel. -/
instance instIsProbabilityMeasureInhomogMarginal (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (inhomogMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ₀›
  | succ n ih => rw [inhomogMarginal_succ]; infer_instance

/-- Every recursive marginal `inhomogMarginal μ₀ κ n` is finite when `μ₀` is finite and each `κ n`
is a Markov kernel. -/
instance instIsFiniteMeasureInhomogMarginal (μ₀ : Measure α) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsFiniteMeasure (inhomogMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹IsFiniteMeasure μ₀›
  | succ n ih => rw [inhomogMarginal_succ]; infer_instance

/-- Every recursive marginal `inhomogMarginal μ₀ κ n` is `s`-finite when `μ₀` is `s`-finite and
each `κ n` is an `s`-finite kernel. -/
instance instSFiniteInhomogMarginal (μ₀ : Measure α) [SFinite μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsSFiniteKernel (κ n)] (n : ℕ) :
    SFinite (inhomogMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹SFinite μ₀›
  | succ n ih => rw [inhomogMarginal_succ]; infer_instance

private def iicToFin (n : ℕ) (u : ↥(Finset.Iic n) → α) : Fin (n + 1) → α :=
  fun i ↦ u ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩

private theorem measurable_iicToFin (n : ℕ) : Measurable (iicToFin (α := α) n) := by
  unfold iicToFin; fun_prop

private noncomputable def inhomogPathKernel (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] :
    Kernel α (ℕ → α) :=
  (Kernel.traj (X := fun _ ↦ α) (inhomogStepKernel κ) 0).comap
    (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm (MeasurableEquiv.measurable _)

private instance (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] :
    IsMarkovKernel (inhomogPathKernel κ) := by rw [inhomogPathKernel]; infer_instance

private theorem inhomogMarkovLaw_eq_comp (μ₀ : Measure α) (κ : ℕ → Kernel α α)
    [∀ n, IsMarkovKernel (κ n)] :
    inhomogMarkovLaw μ₀ κ = (inhomogPathKernel κ) ∘ₘ μ₀ := by
  rw [inhomogMarkovLaw_def, Kernel.trajMeasure,
    Measure.bind_map (MeasurableEquiv.measurable _).aemeasurable (Kernel.aemeasurable _),
    inhomogPathKernel, Kernel.coe_comap, Function.comp_def]

private noncomputable def inhomogIterKernel (κ : ℕ → Kernel α α) : ℕ → Kernel α α
  | 0 => Kernel.id
  | n + 1 => (κ n) ∘ₖ inhomogIterKernel κ n

private theorem inhomogMarginal_eq_iterKernel_comp (μ₀ : Measure α) (κ : ℕ → Kernel α α)
    [∀ n, IsSFiniteKernel (κ n)] (n : ℕ) :
    inhomogMarginal μ₀ κ n = (inhomogIterKernel κ n) ∘ₘ μ₀ := by
  induction n with
  | zero => simp [inhomogIterKernel]
  | succ n ih =>
    have : IsSFiniteKernel (inhomogIterKernel κ n) := by
      clear ih; induction n <;> simp only [inhomogIterKernel] <;> infer_instance
    rw [inhomogMarginal_succ, ih, inhomogIterKernel, Measure.comp_assoc]

private theorem map_eval_zero_inhomogMarkovLaw (μ₀ : Measure α) (κ : ℕ → Kernel α α)
    [∀ n, IsMarkovKernel (κ n)] :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  have h0 : (inhomogMarkovLaw μ₀ κ).map (frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm := by
    rw [inhomogMarkovLaw_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have hid : (fun u : ↥(Iic (0 : ℕ)) → α ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ω 0)
      = ((inhomogMarkovLaw μ₀ κ).map (frestrictLe 0)).map
          (fun u : ↥(Iic (0 : ℕ)) → α ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩) := by
        rw [Measure.map_map (μ := inhomogMarkovLaw μ₀ κ) (f := frestrictLe 0)
          (g := fun u : ↥(Iic (0 : ℕ)) → α ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (by fun_prop) (measurable_frestrictLe 0)]; rfl
    _ = μ₀ := by
        rw [h0, Measure.map_map (μ := μ₀)
          (f := ⇑(MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) ↦ α).symm)
          (g := fun u : ↥(Iic (0 : ℕ)) → α ↦ u ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
          (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- Prefix Markov property of `inhomogMarkovLaw`: for an `s`-finite initial measure `μ₀`, the joint
law of the prefix `(ω 0, …, ω n)` and next state `ω (n + 1)` is the composition-product of the
prefix law with `κ n` read off the last coordinate. -/
theorem map_prefix_succ_inhomogMarkovLaw (μ₀ : Measure α) [SFinite μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
      ((inhomogMarkovLaw μ₀ κ).map fun ω (i : Fin (n + 1)) ↦ ω i.1) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  have hiic : Measurable (iicToFin (α := α) n) := measurable_iicToFin n
  have hstep : inhomogStepKernel κ n =
      ((κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).comap (iicToFin n) hiic := by
    ext u : 1; simp [inhomogStepKernel_def, iicToFin, Kernel.comap_apply]
  calc (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1)))
      = ((inhomogMarkovLaw μ₀ κ).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map
          (Prod.map (iicToFin n) id) := by
        rw [Measure.map_map (hiic.prodMap measurable_id) (by fun_prop)]; rfl
    _ = (((inhomogMarkovLaw μ₀ κ).map (frestrictLe n)) ⊗ₘ inhomogStepKernel κ n).map
          (Prod.map (iicToFin n) id) := by
        rw [inhomogMarkovLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomogMarkovLaw μ₀ κ).map (frestrictLe n)).map (iicToFin n) ⊗ₘ
          (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
        rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ hiic
    _ = _ := by rw [Measure.map_map hiic (measurable_frestrictLe n)]; rfl

private theorem map_pair_succ_inhomogMarkovLaw_raw (μ₀ : Measure α) [SFinite μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ (ω n, ω (n + 1))) =
      ((inhomogMarkovLaw μ₀ κ).map fun ω ↦ ω n) ⊗ₘ κ n := by
  let lastProj : (↥(Iic n) → α) → α := fun u ↦ u ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hlast : Measurable lastProj := measurable_pi_apply _
  calc (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ (ω n, ω (n + 1)))
      = ((inhomogMarkovLaw μ₀ κ).map (fun ω ↦ (frestrictLe n ω, ω (n + 1)))).map
          (Prod.map lastProj id) := by
        rw [Measure.map_map (hlast.prodMap measurable_id) (by fun_prop)]; rfl
    _ = (((inhomogMarkovLaw μ₀ κ).map (frestrictLe n)) ⊗ₘ inhomogStepKernel κ n).map
          (Prod.map lastProj id) := by
        rw [inhomogMarkovLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomogMarkovLaw μ₀ κ).map (frestrictLe n)).map lastProj ⊗ₘ κ n := by
        rw [inhomogStepKernel_def]; exact Measure.map_prodMap_compProd_comap _ _ hlast
    _ = ((inhomogMarkovLaw μ₀ κ).map fun ω ↦ ω n) ⊗ₘ κ n := by
        rw [Measure.map_map hlast (measurable_frestrictLe n)]; rfl

private theorem map_eval_inhomogMarkovLaw_of_sFinite (μ₀ : Measure α) [SFinite μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ω n) = inhomogMarginal μ₀ κ n := by
  induction n with
  | zero => exact map_eval_zero_inhomogMarkovLaw μ₀ κ
  | succ n ih =>
    rw [inhomogMarginal_succ, ← ih, ← Measure.snd_compProd,
      ← map_pair_succ_inhomogMarkovLaw_raw μ₀ κ n, Measure.snd_map_prodMk₀]
    exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

/-- The time-`n` coordinate marginal of `inhomogMarkovLaw μ₀ κ` equals the recursive marginal
`inhomogMarginal μ₀ κ n`. -/
@[simp]
theorem map_eval_inhomogMarkovLaw (μ₀ : Measure α) (κ : ℕ → Kernel α α)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ ω n) = inhomogMarginal μ₀ κ n := by
  have hker : (inhomogPathKernel κ).map (fun ω ↦ ω n) = inhomogIterKernel κ n := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_pi_apply n), ← Measure.dirac_bind (Kernel.measurable _) x,
      ← inhomogMarkovLaw_eq_comp, map_eval_inhomogMarkovLaw_of_sFinite (Measure.dirac x) κ n,
      inhomogMarginal_eq_iterKernel_comp, Measure.dirac_bind (Kernel.measurable _)]
  rw [inhomogMarkovLaw_eq_comp, Measure.map_comp _ _ (measurable_pi_apply n), hker,
    inhomogMarginal_eq_iterKernel_comp]

/-- One-step joint marginal law of `inhomogMarkovLaw`: for an `s`-finite initial measure `μ₀`, the
joint law of `(ω n, ω (n + 1))` equals `(inhomogMarginal μ₀ κ n).compProd (κ n)`. -/
theorem map_pair_succ_inhomogMarkovLaw (μ₀ : Measure α) [SFinite μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun ω ↦ (ω n, ω (n + 1))) =
      (inhomogMarginal μ₀ κ n).compProd (κ n) := by
  rw [map_pair_succ_inhomogMarkovLaw_raw, map_eval_inhomogMarkovLaw]

private theorem map_comp_eq_of_map_eq {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {μ μ' : Measure β} {g : γ → δ} {h : β → γ} (hg : Measurable g)
    (hh : Measurable h) (heq : μ.map h = μ'.map h) : μ.map (g ∘ h) = μ'.map (g ∘ h) := by
  rw [← Measure.map_map hg hh, ← Measure.map_map hg hh, heq]

/-- Uniqueness of the time-inhomogeneous Markov trajectory measure for a finite initial measure
`μ₀`: any measure `Q` on `ℕ → α` with initial marginal `μ₀` satisfying the prefix-step Markov
recursion equals `inhomogMarkovLaw μ₀ κ`. -/
theorem eq_inhomogMarkovLaw (μ₀ : Measure α) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] {Q : Measure (ℕ → α)}
    (h₀ : Q.map (fun ω ↦ ω 0) = μ₀)
    (hstep : ∀ n, Q.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
      (Q.map fun ω (i : Fin (n + 1)) ↦ ω i.1) ⊗ₘ
        (κ n).comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    Q = inhomogMarkovLaw μ₀ κ := by
  have hpre : ∀ n : ℕ, Q.map (fun ω (i : Fin (n + 1)) ↦ ω i.1) =
      (inhomogMarkovLaw μ₀ κ).map (fun ω (i : Fin (n + 1)) ↦ ω i.1) := fun n ↦ by
    induction n with
    | zero =>
      have hc : (fun (ω : ℕ → α) (i : Fin 1) ↦ ω i.1) =
          (fun (a : α) (_ : Fin 1) ↦ a) ∘ (fun ω : ℕ → α ↦ ω 0) := by
        funext ω i; simp [Fin.eq_zero i]
      rw [hc]
      exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop)
        (h₀.trans (by simp))
    | succ n ih =>
      have hc : (fun (ω : ℕ → α) (i : Fin (n + 2)) ↦ ω i.1) =
          (fun p : (Fin (n + 1) → α) × α ↦ Fin.snoc p.1 p.2) ∘
            (fun ω : ℕ → α ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) := by
        funext ω i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      have hsnoc : Measurable
          fun p : (Fin (n + 1) → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → α) :=
        measurable_pi_iff.mpr fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
          (fun j ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
      rw [hc]
      refine map_comp_eq_of_map_eq hsnoc (by fun_prop) ?_
      rw [hstep, ih, map_prefix_succ_inhomogMarkovLaw]
  refine (TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_).symm
  have hc : TauCeti.Probability.prefixProj α n =
      (fun (w : Fin (n + 1) → α) (i : Fin n) ↦ w i.castSucc) ∘
        (fun ω (i : Fin (n + 1)) ↦ ω i.1) := by
    funext ω i; simp [TauCeti.Probability.prefixProj_apply]
  rw [hc]
  exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop) (hpre n).symm

/-- Time-shift pushforward identity for `inhomogMarkovLaw`: for a finite initial measure `μ₀` and
any shift `m : ℕ`, pushing `inhomogMarkovLaw μ₀ κ` forward along `ω ↦ (n ↦ ω (n + m))` produces
the inhomogeneous Markov chain started from `inhomogMarginal μ₀ κ m` with shifted transition
kernels `fun n ↦ κ (n + m)`. -/
theorem map_shift_inhomogMarkovLaw (μ₀ : Measure α) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel α α) [∀ n, IsMarkovKernel (κ n)] (m : ℕ) :
    (inhomogMarkovLaw μ₀ κ).map (fun (ω : ℕ → α) n ↦ ω (n + m)) =
      inhomogMarkovLaw (inhomogMarginal μ₀ κ m) (fun n ↦ κ (n + m)) := by
  let θm : (ℕ → α) → (ℕ → α) := fun ω n ↦ ω (n + m)
  have hθm : Measurable θm := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + m)
  refine eq_inhomogMarkovLaw (inhomogMarginal μ₀ κ m) (fun n ↦ κ (n + m)) ?_ fun r ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hθm]
    rw [show ((fun ω : ℕ → α ↦ ω 0) ∘ θm) = fun ω ↦ ω m by funext ω; simp [θm],
      map_eval_inhomogMarkovLaw]
  · let ρ : (Fin (r + m + 1) → α) → (Fin (r + 1) → α) := fun w i ↦ w ⟨i.1 + m, by omega⟩
    have hρ : Measurable ρ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hpair : Measurable
        fun ω : ℕ → α ↦ ((fun i : Fin (r + m + 1) ↦ ω i.1), ω (r + m + 1)) := by fun_prop
    have hpre : Measurable fun (ω : ℕ → α) (i : Fin (r + m + 1)) ↦ ω i.1 := by fun_prop
    have hκ : (κ (r + m)).comap (fun w : Fin (r + m + 1) → α ↦ w (Fin.last (r + m)))
          (measurable_pi_apply _) =
        ((κ (r + m)).comap (fun v : Fin (r + 1) → α ↦ v (Fin.last r))
          (measurable_pi_apply _)).comap ρ hρ := by
      ext w : 1; simp [Kernel.comap_apply, ρ, Fin.last]
    rw [Measure.map_map (by fun_prop) hθm, Measure.map_map (by fun_prop) hθm]
    have hL : ((fun ω : ℕ → α ↦ ((fun i : Fin (r + 1) ↦ ω i.1), ω (r + 1))) ∘ θm) =
        Prod.map ρ id ∘ fun ω : ℕ → α ↦ ((fun i : Fin (r + m + 1) ↦ ω i.1), ω (r + m + 1)) := by
      funext ω; refine Prod.ext rfl (by dsimp [θm]; congr 1; omega)
    have hR : ((fun (ω : ℕ → α) (i : Fin (r + 1)) ↦ ω i.1) ∘ θm) =
        ρ ∘ fun (ω : ℕ → α) (i : Fin (r + m + 1)) ↦ ω i.1 := rfl
    rw [hL, hR, ← Measure.map_map (hρ.prodMap measurable_id) hpair,
      map_prefix_succ_inhomogMarkovLaw, hκ, Measure.map_prodMap_compProd_comap _ _ hρ,
      Measure.map_map hρ hpre]

private theorem inhomogMarkovLaw_congr_kernel (μ₀ : Measure α) (κ₁ κ₂ : ℕ → Kernel α α)
    [∀ n, IsMarkovKernel (κ₁ n)] [∀ n, IsMarkovKernel (κ₂ n)] (h : κ₁ = κ₂) :
    inhomogMarkovLaw μ₀ κ₁ = inhomogMarkovLaw μ₀ κ₂ := by
  subst h; congr!

end InhomogeneousMarkov

/-! ### 4. Cyclostationarity of $T$-Periodic Markov Chains -/

section PeriodicMarkov

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Under a `T`-periodic transition kernel sequence (`∀ n, κ (n + T) = κ n`) and a cycle-invariant
initial measure (`inhomogMarginal μ₀ κ T = μ₀`), the recursive marginals are `T`-periodic:
`inhomogMarginal μ₀ κ (n + T) = inhomogMarginal μ₀ κ n` for all `n : ℕ`. -/
theorem inhomogMarginal_add_period {μ₀ : Measure α} {κ : ℕ → Kernel α α} {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) (hμ₀ : inhomogMarginal μ₀ κ T = μ₀) (n : ℕ) :
    inhomogMarginal μ₀ κ (n + T) = inhomogMarginal μ₀ κ n := by
  induction n with
  | zero => simpa only [Nat.zero_add, inhomogMarginal_zero] using hμ₀
  | succ n ih =>
    rw [show n + 1 + T = n + T + 1 by omega, inhomogMarginal_succ, hκ n, ih, ← inhomogMarginal_succ]

/-- Under `T`-periodic transition kernels and cycle invariance `inhomogMarginal μ₀ κ T = μ₀`, every
marginal reduces to its modulo-`T` phase representative:
`inhomogMarginal μ₀ κ n = inhomogMarginal μ₀ κ (n % T)` (with `n % T < T` whenever `0 < T`). -/
theorem inhomogMarginal_eq_mod {μ₀ : Measure α} {κ : ℕ → Kernel α α} {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) (hμ₀ : inhomogMarginal μ₀ κ T = μ₀) (n : ℕ) :
    inhomogMarginal μ₀ κ n = inhomogMarginal μ₀ κ (n % T) := by
  have hmul : ∀ r q : ℕ, inhomogMarginal μ₀ κ (r + T * q) = inhomogMarginal μ₀ κ r := fun r q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + T * (q + 1) = r + T * q + T by ring, inhomogMarginal_add_period hκ hμ₀, ih]
  have hdiv := hmul (n % T) (n / T)
  rwa [Nat.mod_add_div] at hdiv

/-- Under a `T`-periodic Markov kernel sequence and a cycle-invariant finite initial measure
(`inhomogMarginal μ₀ κ T = μ₀`), the $T$-step trajectory shift `ω ↦ (n ↦ ω (n + T))` preserves
`inhomogMarkovLaw μ₀ κ`. -/
theorem measurePreserving_shift_inhomogMarkovLaw {μ₀ : Measure α} [IsFiniteMeasure μ₀]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) (hμ₀ : inhomogMarginal μ₀ κ T = μ₀) :
    MeasurePreserving (fun (ω : ℕ → α) n ↦ ω (n + T))
      (inhomogMarkovLaw μ₀ κ) (inhomogMarkovLaw μ₀ κ) := by
  refine ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + T), ?_⟩
  rw [map_shift_inhomogMarkovLaw, hμ₀]
  exact inhomogMarkovLaw_congr_kernel μ₀ (fun n ↦ κ (n + T)) κ (funext hκ)

/-- Under a `T`-periodic Markov kernel sequence and a cycle-invariant finite initial measure
(`inhomogMarginal μ₀ κ T = μ₀`), the canonical coordinate process on `ℕ → α` is strictly
cyclostationary with period `T` under `inhomogMarkovLaw μ₀ κ`. -/
theorem isCyclostationary_inhomogMarkovLaw {μ₀ : Measure α} [IsFiniteMeasure μ₀]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) (hμ₀ : inhomogMarginal μ₀ κ T = μ₀) :
    IsCyclostationary (fun t (ω : ℕ → α) ↦ ω t) (inhomogMarkovLaw μ₀ κ) T :=
  isCyclostationary_of_measurePreserving_shift
    (measurePreserving_shift_inhomogMarkovLaw hκ hμ₀)

/-- Any process `X : ℕ → Ω → α` with trajectory law `inhomogMarkovLaw μ₀ κ` under a `T`-periodic
Markov kernel sequence and cycle-invariant finite initial measure `μ₀` is strictly cyclostationary
with period `T`. -/
theorem isCyclostationary_of_hasLaw_inhomogMarkovLaw {X : ℕ → Ω → α} {P : Measure Ω}
    {μ₀ : Measure α} [IsFiniteMeasure μ₀] {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)]
    {T : ℕ} (hLaw : HasLaw (fun ω n ↦ X n ω) (inhomogMarkovLaw μ₀ κ) P)
    (hκ : ∀ n, κ (n + T) = κ n) (hμ₀ : inhomogMarginal μ₀ κ T = μ₀) :
    IsCyclostationary X P T :=
  isCyclostationary_of_hasLaw_of_measurePreserving_shift hLaw
    (measurePreserving_shift_inhomogMarkovLaw hκ hμ₀)

/-- For a `T`-periodic Markov kernel sequence and finite initial measure `μ₀`, the $T$-step shift
preserves `inhomogMarkovLaw μ₀ κ` if and only if `inhomogMarginal μ₀ κ T = μ₀`. -/
theorem measurePreserving_shift_inhomogMarkovLaw_iff {μ₀ : Measure α} [IsFiniteMeasure μ₀]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) :
    MeasurePreserving (fun (ω : ℕ → α) n ↦ ω (n + T))
        (inhomogMarkovLaw μ₀ κ) (inhomogMarkovLaw μ₀ κ) ↔
      inhomogMarginal μ₀ κ T = μ₀ := by
  refine ⟨fun h ↦ ?_, measurePreserving_shift_inhomogMarkovLaw hκ⟩
  simpa only [Nat.zero_add, map_eval_inhomogMarkovLaw, inhomogMarginal_zero] using
    (isCyclostationary_of_measurePreserving_shift h).map_eq 0

/-- For a `T`-periodic Markov kernel sequence and finite initial measure `μ₀`, the coordinate
process under `inhomogMarkovLaw μ₀ κ` is strictly cyclostationary with period `T` if and only if
`inhomogMarginal μ₀ κ T = μ₀`. -/
theorem isCyclostationary_inhomogMarkovLaw_iff {μ₀ : Measure α} [IsFiniteMeasure μ₀]
    {κ : ℕ → Kernel α α} [∀ n, IsMarkovKernel (κ n)] {T : ℕ}
    (hκ : ∀ n, κ (n + T) = κ n) :
    IsCyclostationary (fun t (ω : ℕ → α) ↦ ω t) (inhomogMarkovLaw μ₀ κ) T ↔
      inhomogMarginal μ₀ κ T = μ₀ := by
  rw [isCyclostationary_coord_iff_measurePreserving_shift,
    measurePreserving_shift_inhomogMarkovLaw_iff hκ]

end PeriodicMarkov

/-! ### 5. Concrete $2$-Periodic Strictly Non-Stationary Two-State Markov Chain Witness -/

section BoolSeparationWitness

/-- Explicit `2`-periodic inhomogeneous Markov transition kernel sequence on `Bool`: at even times
`n % 2 = 0` every state transitions deterministically to `false`, and at odd times `n % 2 = 1`
every state transitions deterministically to `true`. -/
@[expose]
noncomputable def alternatingBoolKernel (n : ℕ) : Kernel Bool Bool :=
  if n % 2 = 0 then Kernel.const Bool (Measure.dirac false)
  else Kernel.const Bool (Measure.dirac true)

/-- Definitional unfolding of `alternatingBoolKernel`. -/
theorem alternatingBoolKernel_def (n : ℕ) :
    alternatingBoolKernel n =
      if n % 2 = 0 then Kernel.const Bool (Measure.dirac false)
      else Kernel.const Bool (Measure.dirac true) := rfl

/-- Each `alternatingBoolKernel n` is a Markov kernel on `Bool`. -/
instance instIsMarkovKernelAlternatingBoolKernel (n : ℕ) :
    IsMarkovKernel (alternatingBoolKernel n) := by
  rw [alternatingBoolKernel_def]; split_ifs <;> infer_instance

@[simp, grind =]
theorem alternatingBoolKernel_zero :
    alternatingBoolKernel 0 = Kernel.const Bool (Measure.dirac false) := rfl

@[simp, grind =]
theorem alternatingBoolKernel_one :
    alternatingBoolKernel 1 = Kernel.const Bool (Measure.dirac true) := rfl

@[simp, grind =]
theorem alternatingBoolKernel_add_two (n : ℕ) :
    alternatingBoolKernel (n + 2) = alternatingBoolKernel n := by
  simp [alternatingBoolKernel_def, Nat.add_mod_right]

/-- `alternatingBoolKernel` is genuinely time-inhomogeneous (`alternatingBoolKernel 0 ≠
alternatingBoolKernel 1`). -/
theorem alternatingBoolKernel_zero_ne_one :
    alternatingBoolKernel 0 ≠ alternatingBoolKernel 1 := by
  intro h
  have hval := congrArg (fun η : Kernel Bool Bool ↦ η true ({true} : Set Bool)) h
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)] at hval

/-- Canonical trajectory probability measure on `ℕ → Bool` of the `2`-periodic alternating chain
started at `Measure.dirac true`. -/
@[expose]
noncomputable def alternatingBoolLaw : Measure (ℕ → Bool) :=
  inhomogMarkovLaw (Measure.dirac true) alternatingBoolKernel

/-- Definitional unfolding of `alternatingBoolLaw`. -/
theorem alternatingBoolLaw_def :
    alternatingBoolLaw = inhomogMarkovLaw (Measure.dirac true) alternatingBoolKernel := rfl

/-- `alternatingBoolLaw` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureAlternatingBoolLaw :
    IsProbabilityMeasure alternatingBoolLaw := by
  rw [alternatingBoolLaw_def]; infer_instance

/-- At time `1`, the alternating two-state chain started at `true` is concentrated at `false`. -/
theorem inhomogMarginal_alternatingBoolKernel_one :
    inhomogMarginal (Measure.dirac true) alternatingBoolKernel 1 = Measure.dirac false := by
  simp [inhomogMarginal_succ, Measure.dirac_bind (Kernel.measurable _)]

/-- At time `2`, the alternating two-state chain returns to `Measure.dirac true` (cycle
invariance). -/
theorem inhomogMarginal_alternatingBoolKernel_two :
    inhomogMarginal (Measure.dirac true) alternatingBoolKernel 2 = Measure.dirac true := by
  rw [inhomogMarginal_succ, inhomogMarginal_alternatingBoolKernel_one]
  simp [Measure.dirac_bind (Kernel.measurable _)]

/-- The coordinate process under `alternatingBoolLaw` is strictly cyclostationary with period
`2`. -/
theorem isCyclostationary_alternatingBoolLaw :
    IsCyclostationary (fun t (ω : ℕ → Bool) ↦ ω t) alternatingBoolLaw 2 := by
  rw [alternatingBoolLaw_def]
  exact isCyclostationary_inhomogMarkovLaw alternatingBoolKernel_add_two
    inhomogMarginal_alternatingBoolKernel_two

/-- The coordinate process under `alternatingBoolLaw` is *not* strictly cyclostationary with period
`1` (hence strictly non-stationary). -/
theorem not_isCyclostationary_one_alternatingBoolLaw :
    ¬ IsCyclostationary (fun t (ω : ℕ → Bool) ↦ ω t) alternatingBoolLaw 1 := by
  intro h
  have hpre := h.measure_preimage_eq 0 (measurableSet_singleton true)
  rw [alternatingBoolLaw_def, Nat.zero_add] at hpre
  have h1 : inhomogMarkovLaw (Measure.dirac true) alternatingBoolKernel
      ((fun ω : ℕ → Bool ↦ ω 1) ⁻¹' {true}) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton true),
      map_eval_inhomogMarkovLaw, inhomogMarginal_alternatingBoolKernel_one,
      Measure.dirac_apply' _ (measurableSet_singleton true)]; simp
  have h0 : inhomogMarkovLaw (Measure.dirac true) alternatingBoolKernel
      ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true}) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      map_eval_inhomogMarkovLaw, inhomogMarginal_zero,
      Measure.dirac_apply' _ (measurableSet_singleton true)]; simp
  rw [h1, h0] at hpre
  exact zero_ne_one hpre

/-- Combined separation witness: there exist a `2`-periodic Markov kernel sequence on `Bool` and a
cycle-invariant initial probability measure whose inhomogeneous Markov chain is strictly
cyclostationary with period `2` and strictly non-cyclostationary with period `1`. -/
theorem exists_isCyclostationary_two_and_not_one :
    ∃ (κ : ℕ → Kernel Bool Bool) (hκ : ∀ n, IsMarkovKernel (κ n)) (μ₀ : Measure Bool),
      IsProbabilityMeasure μ₀ ∧ (∀ n, κ (n + 2) = κ n) ∧ inhomogMarginal μ₀ κ 2 = μ₀ ∧
        IsCyclostationary (fun t (ω : ℕ → Bool) ↦ ω t)
          (@inhomogMarkovLaw Bool _ μ₀ κ hκ) 2 ∧
        ¬ IsCyclostationary (fun t (ω : ℕ → Bool) ↦ ω t)
          (@inhomogMarkovLaw Bool _ μ₀ κ hκ) 1 :=
  ⟨alternatingBoolKernel, inferInstance, Measure.dirac true, inferInstance,
    alternatingBoolKernel_add_two, inhomogMarginal_alternatingBoolKernel_two,
    isCyclostationary_alternatingBoolLaw, not_isCyclostationary_one_alternatingBoolLaw⟩

end BoolSeparationWitness

end PaperLib.ProbabilityTheory
