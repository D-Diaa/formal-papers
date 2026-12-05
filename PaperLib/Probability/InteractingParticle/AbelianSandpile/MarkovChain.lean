module

public import PaperLib.Probability.InteractingParticle.AbelianSandpile.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.UniformOn

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FreeModule.CardQuotient
import TauCeti.Probability.Kernel.Invariance

/-!
# Abelian Sandpile Markov Chain, Dhar's Burning Criterion, and Sandpile Group

Develops the Abelian sandpile Markov chain, Dhar's burning criterion, the sandpile group on
recurrent configurations, and the unique uniform stationary probability measure on a finite
sandpile multigraph `G : PaperLib.ProbabilityTheory.SandpileGraph V` under standard Lean axioms.

## Main declarations
- `PaperLib.ProbabilityTheory.SandpileGraph.burningVector`,
  `PaperLib.ProbabilityTheory.SandpileGraph.sandpileAdd`,
  `PaperLib.ProbabilityTheory.SandpileGraph.zeroConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.addParticle`,
  `PaperLib.ProbabilityTheory.SandpileGraph.SandpileReachable`,
  `PaperLib.ProbabilityTheory.SandpileGraph.IsRecurrentConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.RecurrentConfig`.
- `PaperLib.ProbabilityTheory.SandpileGraph.IsBurningConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.isBurningConfig_iff_odometer_eq_one`,
  `PaperLib.ProbabilityTheory.SandpileGraph.dhar_odometer_eq`,
  `PaperLib.ProbabilityTheory.SandpileGraph.dhar_stabilize_eq`,
  `PaperLib.ProbabilityTheory.SandpileGraph.isRecurrentConfig_iff_isBurningConfig`.
- `PaperLib.ProbabilityTheory.SandpileGraph.instAddCommGroupRecurrentConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.recurrentConfigAddEquivQuotient`,
  `PaperLib.ProbabilityTheory.SandpileGraph.addParticleRecurrentEquiv`,
  `PaperLib.ProbabilityTheory.SandpileGraph.card_recurrentConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.markovKernel`,
  `PaperLib.ProbabilityTheory.SandpileGraph.stationaryMeasure`,
  `PaperLib.ProbabilityTheory.SandpileGraph.markovKernel_invariant_stationaryMeasure`,
  `PaperLib.ProbabilityTheory.SandpileGraph.eq_stationaryMeasure_of_invariant`.
-/

public section

open scoped BigOperators ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory
namespace SandpileGraph

/-! ### Burning Vector and Helpers -/
section Helpers
variable {V : Type*}

/-- Dhar's burning vector `v ↦ G.mult (some v) none` recording edges to the sink `none`. -/
def burningVector (G : SandpileGraph V) : V → ℕ := fun v ↦ G.mult (some v) none

theorem burningVector_def (G : SandpileGraph V) :
    G.burningVector = fun v ↦ G.mult (some v) none := by rfl

@[simp, grind =] theorem burningVector_apply (G : SandpileGraph V) (v : V) :
    G.burningVector v = G.mult (some v) none := by rfl

private lemma exists_prefix_first_mem {S : Finset V} : ∀ {l : List V}, (∃ u ∈ S, u ∈ l) →
      ∃ (l₁ : List V) (v : V) (l₂ : List V), l = l₁ ++ v :: l₂ ∧ v ∈ S ∧ ∀ w ∈ S, w ∉ l₁
  | [], ⟨_, _, hmem⟩ => nomatch hmem
  | a :: l, h => by
    by_cases ha : a ∈ S
    · exact ⟨[], a, l, rfl, ha, fun _ _ hm ↦ nomatch hm⟩
    · obtain ⟨u, huS, hum⟩ := h
      obtain ⟨l₁, v, l₂, rfl, hvS, hdisj⟩ := exists_prefix_first_mem
        ((List.mem_cons.mp hum).elim (fun h ↦ (ha (h ▸ huS)).elim) (⟨u, huS, ·⟩))
      exact ⟨a :: l₁, v, l₂, rfl, hvS, fun w hwS hm ↦
        (List.mem_cons.mp hm).elim (fun h ↦ ha (h ▸ hwS)) (hdisj w hwS)⟩

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] (s : Finset V)
    (f : V → Measure α) (A : Set α) : (∑ v ∈ s, f v) A = ∑ v ∈ s, f v A := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]

private lemma le_sum_ite_of_mem {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    {a : α} (ha : a ∈ s) {P : α → Prop} [DecidablePred P] (hP : P a) :
    f a ≤ ∑ x ∈ s, if P x then f x else 0 := by
  simpa [hP] using Finset.single_le_sum (f := fun x ↦ if P x then f x else 0)
    (fun x hx ↦ by split_ifs; exacts [hf x hx, le_refl 0]) ha
end Helpers

/-! ### Sandpile Addition, Particle Operators, and Reachability -/
section AdditionAndReachability
variable {V : Type*} [Fintype V]

/-- Integer cast of `G.burningVector` equals `G.reducedLapMatrix *ᵥ 1`. -/
theorem burningVector_cast_eq_reducedLapMatrix_mulVec_one [DecidableEq V] (G : SandpileGraph V) :
    (fun v ↦ (G.burningVector v : ℤ)) = G.reducedLapMatrix *ᵥ 1 :=
  funext fun v ↦ (G.reducedLapMatrix_mulVec_one v).symm

/-- Abelian sandpile addition `(σ + τ)°` on stable configurations `G.StableConfig`. -/
noncomputable def sandpileAdd (G : SandpileGraph V) (σ τ : G.StableConfig) : G.StableConfig := by
  classical exact G.stabilize (fun v ↦ σ.1 v + τ.1 v)

theorem sandpileAdd_def [DecidableEq V] (G : SandpileGraph V) (σ τ : G.StableConfig) :
    G.sandpileAdd σ τ = G.stabilize (fun v ↦ σ.1 v + τ.1 v) := by dsimp [sandpileAdd]; congr!

/-- Commutativity of sandpile addition on `G.StableConfig`. -/
theorem sandpileAdd_comm (G : SandpileGraph V) (σ τ : G.StableConfig) :
    G.sandpileAdd σ τ = G.sandpileAdd τ σ := by
  classical simp only [sandpileAdd_def, Nat.add_comm]

/-- Associativity of sandpile addition on `G.StableConfig`. -/
theorem sandpileAdd_assoc (G : SandpileGraph V) (σ τ ρ : G.StableConfig) :
    G.sandpileAdd (G.sandpileAdd σ τ) ρ = G.sandpileAdd σ (G.sandpileAdd τ ρ) := by
  classical
  rw [sandpileAdd_def, sandpileAdd_def, G.stabilize_add_left,
    sandpileAdd_def, sandpileAdd_def, G.stabilize_add_right]; simp only [Nat.add_assoc]

/-- The all-zero stable configuration on `G` (neutral element for `sandpileAdd`). -/
def zeroConfig (G : SandpileGraph V) : G.StableConfig := ⟨0, fun v ↦ G.deg_some_pos v⟩

theorem zeroConfig_def (G : SandpileGraph V) :
    G.zeroConfig = ⟨0, fun v ↦ G.deg_some_pos v⟩ := by rfl

@[simp, grind =] theorem zeroConfig_val_apply (G : SandpileGraph V) (v : V) :
    G.zeroConfig.1 v = 0 := by rfl

@[simp, grind =] theorem sandpileAdd_zeroConfig (G : SandpileGraph V) (σ : G.StableConfig) :
    G.sandpileAdd σ G.zeroConfig = σ := by
  classical simp [sandpileAdd_def, zeroConfig_def, G.stabilize_coe]

@[simp, grind =] theorem zeroConfig_sandpileAdd (G : SandpileGraph V) (σ : G.StableConfig) :
    G.sandpileAdd G.zeroConfig σ = σ := by rw [sandpileAdd_comm, sandpileAdd_zeroConfig]

/-- Single-particle addition operator `a_v(σ) = (σ + δ_v)°` on `G.StableConfig`. -/
noncomputable def addParticle (G : SandpileGraph V) (v : V) (σ : G.StableConfig) :
    G.StableConfig := by classical exact G.stabilize (fun w ↦ σ.1 w + (Pi.single v 1 : V → ℕ) w)

theorem addParticle_def [DecidableEq V] (G : SandpileGraph V) (v : V) (σ : G.StableConfig) :
    G.addParticle v σ = G.stabilize (fun w ↦ σ.1 w + (Pi.single v 1 : V → ℕ) w) := by
  dsimp [addParticle]; congr!

/-- Any two vertex particle-addition operators commute on `G.StableConfig`. -/
theorem addParticle_comm (G : SandpileGraph V) (u v : V) (σ : G.StableConfig) :
    G.addParticle u (G.addParticle v σ) = G.addParticle v (G.addParticle u σ) := by
  classical
  rw [G.addParticle_def, G.addParticle_def, G.stabilize_add_left,
    G.addParticle_def, G.addParticle_def, G.stabilize_add_left]
  exact congrArg G.stabilize (funext fun _ ↦ Nat.add_right_comm _ _ _)

/-- Iterating `addParticle` along a list `l : List V` stabilizes `σ + l.count`. -/
theorem foldl_addParticle_eq_stabilize [DecidableEq V] (G : SandpileGraph V) (σ : G.StableConfig)
    (l : List V) :
    l.foldl (fun acc v ↦ G.addParticle v acc) σ = G.stabilize (fun w ↦ σ.1 w + l.count w) := by
  induction l generalizing σ with
  | nil => simp [G.stabilize_coe]
  | cons v l ih =>
    rw [List.foldl_cons, ih, G.addParticle_def, G.stabilize_add_left]
    congr 1; ext w; rw [List.count_cons]
    by_cases h : w = v; · subst h; simp; omega
    · simp [Pi.single_eq_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- Sandpile reachability: `η` is reachable from `σ` by sequentially adding particles. -/
def SandpileReachable (G : SandpileGraph V) (σ η : G.StableConfig) : Prop :=
  ∃ l : List V, l.foldl (fun acc v ↦ G.addParticle v acc) σ = η

theorem sandpileReachable_def (G : SandpileGraph V) (σ η : G.StableConfig) :
    G.SandpileReachable σ η =
      (∃ l : List V, l.foldl (fun acc v ↦ G.addParticle v acc) σ = η) := by rfl

theorem sandpileReachable_iff (G : SandpileGraph V) (σ η : G.StableConfig) :
    G.SandpileReachable σ η ↔
      ∃ l : List V, l.foldl (fun acc v ↦ G.addParticle v acc) σ = η := by rfl

/-- `η` is sandpile-reachable from `σ` if and only if `η = (σ + τ)°` for some `τ : V → ℕ`. -/
theorem sandpileReachable_iff_exists_stabilize [DecidableEq V] (G : SandpileGraph V)
    (σ η : G.StableConfig) :
    G.SandpileReachable σ η ↔ ∃ τ : V → ℕ, G.stabilize (fun v ↦ σ.1 v + τ v) = η := by
  rw [sandpileReachable_iff]
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨fun w ↦ l.count w, hl ▸ (G.foldl_addParticle_eq_stabilize σ l).symm⟩, ?_⟩
  rintro ⟨τ, rfl⟩
  have hex : ∀ s : Finset V, ∃ l : List V, ∀ w : V, l.count w = if w ∈ s then τ w else 0 :=
    fun s ↦ Finset.induction_on s ⟨[], fun _ ↦ by simp⟩ fun a s ha ⟨l, hl⟩ ↦
      ⟨List.replicate (τ a) a ++ l, fun w ↦ by
        rw [List.count_append, hl w]; by_cases hw : w = a; · subst hw; simp [ha]
        · simp [List.count_replicate, Ne.symm hw, hw]⟩
  obtain ⟨l, hl⟩ := hex Finset.univ
  exact ⟨l, by rw [G.foldl_addParticle_eq_stabilize]; congr 1; ext w; simpa using hl w⟩

@[simp] theorem sandpileReachable_refl (G : SandpileGraph V) (σ : G.StableConfig) :
    G.SandpileReachable σ σ := ⟨[], rfl⟩

/-- Transitivity of `SandpileReachable`. -/
theorem SandpileReachable.trans {G : SandpileGraph V} {σ η ρ : G.StableConfig}
    (h₁ : G.SandpileReachable σ η) (h₂ : G.SandpileReachable η ρ) : G.SandpileReachable σ ρ := by
  rcases h₁ with ⟨l₁, rfl⟩; rcases h₂ with ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, List.foldl_append⟩

/-- Adding a single particle at `v` yields a configuration reachable from `σ`. -/
theorem sandpileReachable_addParticle (G : SandpileGraph V) (v : V) (σ : G.StableConfig) :
    G.SandpileReachable σ (G.addParticle v σ) := ⟨[v], rfl⟩

/-- `G.sandpileAdd σ τ` is sandpile-reachable from `σ`. -/
theorem sandpileReachable_sandpileAdd_right (G : SandpileGraph V) (σ τ : G.StableConfig) :
    G.SandpileReachable σ (G.sandpileAdd σ τ) := by
  classical
  exact (G.sandpileReachable_iff_exists_stabilize σ _).mpr ⟨τ.1, (G.sandpileAdd_def σ τ).symm⟩

/-- Any pointwise dominating stable configuration `η ≥ σ` is sandpile-reachable from `σ`. -/
theorem sandpileReachable_of_le (G : SandpileGraph V) {σ η : G.StableConfig}
    (h : ∀ v : V, σ.1 v ≤ η.1 v) : G.SandpileReachable σ η := by
  classical
  refine (G.sandpileReachable_iff_exists_stabilize σ η).mpr ⟨fun v ↦ η.1 v - σ.1 v, ?_⟩
  rw [show (fun v ↦ σ.1 v + (η.1 v - σ.1 v)) = η.1 from funext fun v ↦ Nat.add_sub_of_le (h v),
    G.stabilize_coe]

/-- The maximal stable configuration `G.maxConfig` is reachable from every stable state. -/
@[simp] theorem sandpileReachable_maxConfig (G : SandpileGraph V) (σ : G.StableConfig) :
    G.SandpileReachable σ G.maxConfig :=
  G.sandpileReachable_of_le fun v ↦ Nat.le_sub_one_of_lt (σ.2 v)

/-- A stable configuration `η` is recurrent if it is reachable from every stable configuration. -/
def IsRecurrentConfig (G : SandpileGraph V) (η : G.StableConfig) : Prop :=
  ∀ σ : G.StableConfig, G.SandpileReachable σ η

theorem isRecurrentConfig_def (G : SandpileGraph V) (η : G.StableConfig) :
    G.IsRecurrentConfig η = (∀ σ : G.StableConfig, G.SandpileReachable σ η) := by rfl

theorem isRecurrentConfig_iff (G : SandpileGraph V) (η : G.StableConfig) :
    G.IsRecurrentConfig η ↔ ∀ σ : G.StableConfig, G.SandpileReachable σ η := by rfl

/-- `η` is recurrent if and only if `η` is reachable from `G.maxConfig`. -/
theorem isRecurrentConfig_iff_sandpileReachable_maxConfig (G : SandpileGraph V)
    (η : G.StableConfig) : G.IsRecurrentConfig η ↔ G.SandpileReachable G.maxConfig η :=
  ⟨fun h ↦ h G.maxConfig, fun h σ ↦ (G.sandpileReachable_maxConfig σ).trans h⟩

/-- `G.maxConfig` is always recurrent. -/
@[simp] theorem maxConfig_isRecurrentConfig (G : SandpileGraph V) :
    G.IsRecurrentConfig G.maxConfig := G.sandpileReachable_maxConfig

/-- Any configuration reachable from a recurrent configuration is itself recurrent. -/
theorem IsRecurrentConfig.of_sandpileReachable {G : SandpileGraph V} {η ρ : G.StableConfig}
    (hη : G.IsRecurrentConfig η) (h : G.SandpileReachable η ρ) : G.IsRecurrentConfig ρ :=
  fun σ ↦ (hη σ).trans h

/-- Adding a particle to a recurrent configuration preserves recurrence. -/
theorem IsRecurrentConfig.addParticle {G : SandpileGraph V} {η : G.StableConfig}
    (hη : G.IsRecurrentConfig η) (v : V) : G.IsRecurrentConfig (G.addParticle v η) :=
  hη.of_sandpileReachable (G.sandpileReachable_addParticle v η)

/-- Recurrent configurations form an ideal under `sandpileAdd` on the right. -/
theorem IsRecurrentConfig.sandpileAdd_right {G : SandpileGraph V} {η : G.StableConfig}
    (hη : G.IsRecurrentConfig η) (τ : G.StableConfig) : G.IsRecurrentConfig (G.sandpileAdd η τ) :=
  hη.of_sandpileReachable (G.sandpileReachable_sandpileAdd_right η τ)

/-- Recurrent configurations form an ideal under `sandpileAdd` on the left. -/
theorem IsRecurrentConfig.sandpileAdd_left {G : SandpileGraph V} (σ : G.StableConfig)
    {η : G.StableConfig} (hη : G.IsRecurrentConfig η) : G.IsRecurrentConfig (G.sandpileAdd σ η) :=
  G.sandpileAdd_comm η σ ▸ hη.sandpileAdd_right σ

/-- Classical decidability of `G.IsRecurrentConfig`. -/
noncomputable instance instDecidablePredIsRecurrentConfig (G : SandpileGraph V) :
    DecidablePred G.IsRecurrentConfig := Classical.decPred G.IsRecurrentConfig

/-- The subtype of recurrent stable sandpile configurations on `G`. -/
abbrev RecurrentConfig (G : SandpileGraph V) : Type _ :=
  {η : G.StableConfig // G.IsRecurrentConfig η}

/-- Finite-type instance on `G.RecurrentConfig`. -/
noncomputable instance instFintypeRecurrentConfig [DecidableEq V] (G : SandpileGraph V) :
    Fintype G.RecurrentConfig := Subtype.fintype G.IsRecurrentConfig

/-- `G.maxConfig` bundled as an element of `G.RecurrentConfig`. -/
def maxRecurrentConfig (G : SandpileGraph V) : G.RecurrentConfig :=
  ⟨G.maxConfig, G.maxConfig_isRecurrentConfig⟩

theorem maxRecurrentConfig_def (G : SandpileGraph V) :
    G.maxRecurrentConfig = ⟨G.maxConfig, G.maxConfig_isRecurrentConfig⟩ := by rfl

@[simp, grind =] theorem maxRecurrentConfig_val (G : SandpileGraph V) :
    G.maxRecurrentConfig.1 = G.maxConfig := by rfl

/-- `G.RecurrentConfig` is inhabited by `G.maxRecurrentConfig`. -/
instance instInhabitedRecurrentConfig (G : SandpileGraph V) : Inhabited G.RecurrentConfig :=
  ⟨G.maxRecurrentConfig⟩
end AdditionAndReachability

/-! ### Dhar's Burning Criterion -/
section Burning
variable {V : Type*} [Fintype V]

private lemma exists_mulVec_ge [DecidableEq V] (G : SandpileGraph V) (b : V → ℤ) :
    ∃ w : V → ℕ, (∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v) ∧
      ∀ v : V, b v ≤ (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v := by
  obtain ⟨u₀, hu₀⟩ := G.exists_pos_reducedLapMatrix_mulVec; let K : ℕ := ∑ v : V, (b v).toNat
  have hmul : ∀ v : V, (G.reducedLapMatrix *ᵥ (fun u ↦ ((K * u₀ u : ℕ) : ℤ))) v =
      (K : ℤ) * (G.reducedLapMatrix *ᵥ (fun u ↦ (u₀ u : ℤ))) v := fun v ↦ by
    rw [show (fun u ↦ ((K * u₀ u : ℕ) : ℤ)) = (K : ℤ) • (fun u ↦ (u₀ u : ℤ)) by ext u; simp,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun u ↦ K * u₀ u, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hmul v]; exact mul_nonneg (Nat.cast_nonneg K) (le_of_lt (hu₀ v))
  · rw [hmul v]
    have hKv : (b v).toNat ≤ K := Finset.single_le_sum (f := fun x ↦ (b x).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hb : b v ≤ (K : ℤ) := by omega
    have hu₀v := hu₀ v; nlinarith

/-- A stable configuration `η` satisfies Dhar's burning test if `(η + b_G)° = η`. -/
def IsBurningConfig (G : SandpileGraph V) (η : G.StableConfig) : Prop := by
  classical exact G.stabilize (fun v ↦ η.1 v + G.burningVector v) = η

theorem isBurningConfig_def [DecidableEq V] (G : SandpileGraph V) (η : G.StableConfig) :
    G.IsBurningConfig η = (G.stabilize (fun v ↦ η.1 v + G.burningVector v) = η) := by
  dsimp [IsBurningConfig]; congr!

theorem isBurningConfig_iff [DecidableEq V] (G : SandpileGraph V) (η : G.StableConfig) :
    G.IsBurningConfig η ↔ G.stabilize (fun v ↦ η.1 v + G.burningVector v) = η := by
  rw [isBurningConfig_def]

/-- Dhar's one-wave burning criterion: `η` is burning iff `odometer (η + b_G) = 1`. -/
theorem isBurningConfig_iff_odometer_eq_one [DecidableEq V] (G : SandpileGraph V)
    (η : G.StableConfig) :
    G.IsBurningConfig η ↔ G.odometer (fun v ↦ η.1 v + G.burningVector v) = 1 := by
  rw [isBurningConfig_iff]; let σ : V → ℕ := fun v ↦ η.1 v + G.burningVector v
  have hrel : ∀ v : V, ((G.stabilize σ).1 v : ℤ) = (η.1 v : ℤ) +
      (G.reducedLapMatrix *ᵥ 1) v - (G.reducedLapMatrix *ᵥ fun w ↦ (G.odometer σ w : ℤ)) v := by
    intro v; have hcast := G.stabilize_cast_eq σ v; have hb := G.reducedLapMatrix_mulVec_one v
    have hσ : (σ v : ℤ) = (η.1 v : ℤ) + (G.mult (some v) none : ℤ) := by simp [σ]
    linarith
  constructor
  · intro h
    have hinj := G.reducedLapMatrix_mulVec_injective (funext fun v ↦ by
      have hv := hrel v; rw [h] at hv; linarith :
      G.reducedLapMatrix *ᵥ (fun w ↦ (G.odometer σ w : ℤ)) = G.reducedLapMatrix *ᵥ 1)
    ext w; exact Nat.cast_injective (by simpa using congrFun hinj w : (G.odometer σ w : ℤ) = 1)
  · intro hodom; apply Subtype.ext; ext v; have hv := hrel v
    rw [show (fun w ↦ (G.odometer σ w : ℤ)) = 1 by ext w; rw [congrFun hodom w]; rfl] at hv
    exact Nat.cast_injective (by linarith : ((G.stabilize σ).1 v : ℤ) = (η.1 v : ℤ))

/-- The maximal stable configuration `G.maxConfig` satisfies Dhar's burning test. -/
@[simp] theorem maxConfig_isBurningConfig (G : SandpileGraph V) :
    G.IsBurningConfig G.maxConfig := by
  classical
  rw [isBurningConfig_iff_odometer_eq_one]
  let σ : V → ℕ := fun v ↦ G.maxConfig.1 v + G.burningVector v
  have hσ_int : ∀ v : V, (σ v : ℤ) = (G.deg (some v) : ℤ) - 1 + (G.mult (some v) none : ℤ) :=
    fun v ↦ by dsimp [σ]; rw [burningVector_apply, Nat.cast_sub (G.deg_some_pos v), Nat.cast_one]
  have hstab1 : G.IsStabilizing σ 1 := by rw [isStabilizing_iff]; intro v; rw [
    show (fun w : V ↦ ((1 : V → ℕ) w : ℤ)) = (1 : V → ℤ) from rfl,
    G.reducedLapMatrix_mulVec_one v, hσ_int v]; linarith
  have hle1 : ∀ v : V, G.odometer σ v ≤ 1 := G.odometer_le_of_isStabilizing hstab1
  have hge1 : ∀ v : V, 1 ≤ G.odometer σ v := by
    have hod := (G.isStabilizing_iff σ (G.odometer σ)).mp (G.odometer_isStabilizing σ)
    have hnn : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ (fun w ↦ (G.odometer σ w : ℤ) - 1)) v :=
      fun v ↦ by
        have hv := hod v; rw [hσ_int v] at hv; have hb := G.reducedLapMatrix_mulVec_one v
        rw [show (fun w ↦ (G.odometer σ w : ℤ) - 1) =
          (fun w ↦ (G.odometer σ w : ℤ)) - (1 : V → ℤ) from rfl,
          Matrix.mulVec_sub, Pi.sub_apply, hb]; omega
    intro v; have hv := G.nonneg_of_reducedLapMatrix_mulVec_nonneg hnn v; omega
  ext v; exact le_antisymm (hle1 v) (hge1 v)

private lemma eq_zero_of_isBurningConfig_of_add_mulVec_eq [DecidableEq V] (G : SandpileGraph V)
    {η η' : G.StableConfig} (hη : G.IsBurningConfig η) {d : V → ℕ} (heq : ∀ v : V, (η'.1 v : ℤ) =
      (η.1 v : ℤ) + (G.reducedLapMatrix *ᵥ (fun w ↦ (d w : ℤ))) v) : d = 0 := by
  by_contra hd0
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, 0 < d u₀ := by
    by_contra hall; push Not at hall; exact hd0 (funext fun u ↦ Nat.eq_zero_of_le_zero (hall u))
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  let M : ℕ := Finset.univ.sup' hne d
  have hM_pos : 1 ≤ M := le_trans hu₀ (Finset.le_sup' d (Finset.mem_univ u₀))
  let S : Finset V := Finset.univ.filter (fun w ↦ d w = M)
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' hne d
  have hu_max_S : u_max ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_max.symm⟩
  let σ_b : V → ℕ := fun u ↦ η.1 u + G.burningVector u
  have hodom : G.odometer σ_b = 1 := (G.isBurningConfig_iff_odometer_eq_one η).mp hη
  obtain ⟨l, hl, hs⟩ := G.exists_complete_legalTopplingSeq σ_b
  have hcount : ∀ w : V, l.count w = 1 := fun w ↦ by
    rw [G.count_eq_odometer_of_complete hl hs w, hodom]; rfl
  obtain ⟨l₁, v, l₂, rfl, hvS, hdisj⟩ := exists_prefix_first_mem
    ⟨u_max, hu_max_S, List.count_pos_iff.mp (by rw [hcount u_max]; exact Nat.one_pos)⟩
  have hv_d : d v = M := (Finset.mem_filter.mp hvS).2
  obtain ⟨hl₁, hv_rest⟩ := (G.isLegalTopplingSeq_append σ_b l₁ (v :: l₂)).mp hl
  have hv_leg : G.deg (some v) ≤ G.applySeq σ_b l₁ v :=
    ((G.isLegalTopplingSeq_cons (G.applySeq σ_b l₁) v l₂).mp hv_rest).1
  have hl₁_v : l₁.count v = 0 := List.count_eq_zero.mpr (hdisj v hvS)
  have hl₁_le : ∀ w : V, l₁.count w ≤ 1 := fun w ↦ by
    have hc := hcount w; rw [List.count_append] at hc; omega
  have hη_lb : (∑ w ∈ S, (G.mult (some v) (some w) : ℤ)) ≤ (η.1 v : ℤ) := by
    have happ := G.applySeq_cast_of_isLegalTopplingSeq hl₁ v
    rw [G.reducedLapMatrix_mulVec_apply, hl₁_v] at happ
    simp only [Nat.cast_zero, mul_zero, zero_sub, sub_neg_eq_add] at happ
    have hv_leg_int : (G.deg (some v) : ℤ) ≤ (G.applySeq σ_b l₁ v : ℤ) := by exact_mod_cast hv_leg
    have hsum_le : (∑ w : V, (G.mult (some v) (some w) : ℤ) * (1 - (l₁.count w : ℤ))) ≤
        (η.1 v : ℤ) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      have hdeg_int : (G.deg (some v) : ℤ) = (G.mult (some v) none : ℤ) +
          ∑ w : V, (G.mult (some v) (some w) : ℤ) := by exact_mod_cast G.deg_some_eq_add_sum v
      have hσ_b_v : (σ_b v : ℤ) = (η.1 v : ℤ) + (G.mult (some v) none : ℤ) := by simp [σ_b]
      linarith [hv_leg_int]
    have hsub_eq : (∑ w ∈ S, (G.mult (some v) (some w) : ℤ)) =
        ∑ w ∈ S, (G.mult (some v) (some w) : ℤ) * (1 - (l₁.count w : ℤ)) :=
      Finset.sum_congr rfl fun w hwS ↦ by rw [List.count_eq_zero.mpr (hdisj w hwS)]; ring
    rw [hsub_eq]; exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun w ↦
      mul_nonneg (Nat.cast_nonneg _) (by have := hl₁_le w; omega)) hsum_le
  have hlap_lb : (G.deg (some v) : ℤ) - ∑ w ∈ S, (G.mult (some v) (some w) : ℤ) ≤
      (G.reducedLapMatrix *ᵥ (fun w ↦ (d w : ℤ))) v := by
    rw [G.reducedLapMatrix_mulVec_apply, hv_d]
    have hterm : ∀ w : V, (G.mult (some v) (some w) : ℤ) * (d w : ℤ) ≤
        (G.mult (some v) (some w) : ℤ) * ((M : ℤ) - 1) +
          if w ∈ S then (G.mult (some v) (some w) : ℤ) else 0 := fun w ↦ by
      by_cases hwS : w ∈ S
      · simp only [hwS, ↓reduceIte, (Finset.mem_filter.mp hwS).2]; linarith
      · simp only [hwS, ↓reduceIte, add_zero]
        have hleM : d w ≤ M := Finset.le_sup' d (Finset.mem_univ w)
        have hneM : d w ≠ M := fun he ↦ hwS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, he⟩)
        exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
    have h1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const_zero, add_zero] at h1
    have hdeg_le : (∑ w : V, (G.mult (some v) (some w) : ℤ)) ≤ (G.deg (some v) : ℤ) := by
      exact_mod_cast (by have := G.deg_some_eq_add_sum v; omega :
        ∑ w : V, G.mult (some v) (some w) ≤ G.deg (some v))
    nlinarith [mul_le_mul_of_nonneg_right hdeg_le (by omega : 0 ≤ (M : ℤ) - 1)]
  have hη'_stab : (η'.1 v : ℤ) < (G.deg (some v) : ℤ) := by exact_mod_cast η'.2 v
  linarith [heq v]

/-- Dhar's stabilization theorem (odometer): for burning `η` and `Δ̃ w ≥ 0`,
`odometer (η + Δ̃ w) = w`. -/
theorem dhar_odometer_eq [DecidableEq V] (G : SandpileGraph V) {η : G.StableConfig}
    (hη : G.IsBurningConfig η)
    {w : V → ℕ} (hw : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v) :
    G.odometer (fun v ↦ η.1 v + ((G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v).toNat) = w := by
  let τ : V → ℕ := fun v ↦ ((G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v).toNat
  have hτ_cast : ∀ v : V, (τ v : ℤ) = (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v :=
    fun v ↦ Int.toNat_of_nonneg (hw v)
  have hstab_w : G.IsStabilizing (fun v ↦ η.1 v + τ v) w := by
    rw [isStabilizing_iff]; intro v
    have hηv : (η.1 v : ℤ) < (G.deg (some v) : ℤ) := by exact_mod_cast η.2 v
    have hsub : ((η.1 v + τ v : ℕ) : ℤ) - (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v =
        (η.1 v : ℤ) := by push_cast; rw [hτ_cast v]; ring
    linarith
  have hm_le : ∀ u : V, G.odometer (fun v ↦ η.1 v + τ v) u ≤ w u :=
    G.odometer_le_of_isStabilizing hstab_w
  let d : V → ℕ := fun u ↦ w u - G.odometer (fun v ↦ η.1 v + τ v) u
  have hd_eq : ∀ v : V, ((G.stabilize (fun u ↦ η.1 u + τ u)).1 v : ℤ) =
      (η.1 v : ℤ) + (G.reducedLapMatrix *ᵥ (fun u ↦ (d u : ℤ))) v := fun v ↦ by
    have hcast := G.stabilize_cast_eq (fun u ↦ η.1 u + τ u) v
    have hd_sub : (fun u ↦ (d u : ℤ)) =
        (fun u ↦ (w u : ℤ)) - (fun u ↦ (G.odometer (fun x ↦ η.1 x + τ x) u : ℤ)) := by
      ext u; dsimp [d]; have := hm_le u; omega
    rw [hd_sub, Matrix.mulVec_sub, Pi.sub_apply]; push_cast at hcast; rw [hτ_cast v] at hcast
    linarith
  have hd0 : d = 0 := G.eq_zero_of_isBurningConfig_of_add_mulVec_eq hη hd_eq
  change G.odometer (fun v ↦ η.1 v + τ v) = w
  ext u; have hdu : d u = 0 := congrFun hd0 u; have hmu := hm_le u; dsimp [d] at hdu; omega

/-- Dhar's stabilization theorem (state): for burning `η` and `Δ̃ w ≥ 0`, `(η + Δ̃ w)° = η`. -/
theorem dhar_stabilize_eq [DecidableEq V] (G : SandpileGraph V) {η : G.StableConfig}
    (hη : G.IsBurningConfig η)
    {w : V → ℕ} (hw : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v) :
    G.stabilize (fun v ↦ η.1 v + ((G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v).toNat) = η := by
  let τ : V → ℕ := fun v ↦ ((G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v).toNat
  apply Subtype.ext; ext v; have hcast := G.stabilize_cast_eq (fun u ↦ η.1 u + τ u) v
  rw [G.dhar_odometer_eq hη hw] at hcast
  push_cast at hcast; rw [Int.toNat_of_nonneg (hw v)] at hcast
  exact Nat.cast_injective
    (by linarith : ((G.stabilize (fun u ↦ η.1 u + τ u)).1 v : ℤ) = (η.1 v : ℤ))

/-- Equivalence of recurrence and Dhar's burning criterion on `G`. -/
theorem isRecurrentConfig_iff_isBurningConfig (G : SandpileGraph V) (η : G.StableConfig) :
    G.IsRecurrentConfig η ↔ G.IsBurningConfig η := by
  classical
  constructor
  · intro hη
    rcases (G.sandpileReachable_iff_exists_stabilize _ _).mp
      ((G.isRecurrentConfig_iff_sandpileReachable_maxConfig η).mp hη) with ⟨τ, rfl⟩
    rw [isBurningConfig_iff, G.stabilize_add_left,
      show (fun v ↦ G.maxConfig.1 v + τ v + G.burningVector v) =
        fun v ↦ (G.maxConfig.1 v + G.burningVector v) + τ v from funext fun _ ↦ by omega,
      ← G.stabilize_add_left, (G.isBurningConfig_iff G.maxConfig).mp G.maxConfig_isBurningConfig]
  · intro hη σ; rw [sandpileReachable_iff_exists_stabilize]
    obtain ⟨w, hw_nn, hw_ge⟩ := G.exists_mulVec_ge fun v ↦ (σ.1 v : ℤ)
    let τ_w : V → ℕ := fun v ↦ ((G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v).toNat
    have hσ_le : ∀ v : V, σ.1 v ≤ η.1 v + τ_w v := fun v ↦ by
      have := hw_ge v; have := Int.toNat_of_nonneg (hw_nn v); dsimp [τ_w]; omega
    exact ⟨fun v ↦ η.1 v + τ_w v - σ.1 v, by
      rw [show (fun v ↦ σ.1 v + (η.1 v + τ_w v - σ.1 v)) = fun v ↦ η.1 v + τ_w v from
        funext fun v ↦ Nat.add_sub_of_le (hσ_le v)]; exact G.dhar_stabilize_eq hη hw_nn⟩
end Burning

/-! ### Sandpile Group Isomorphism and Cardinality -/
section SandpileGroup
variable {V : Type*} [Fintype V]

private lemma quotient_mk_stabilize_add [DecidableEq V] (G : SandpileGraph V) (σ τ : V → ℕ) :
    (Submodule.Quotient.mk (fun v ↦ ((G.stabilize (fun x ↦ σ x + τ x)).1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) =
      Submodule.Quotient.mk (fun v ↦ (σ v : ℤ)) + Submodule.Quotient.mk (fun v ↦ (τ v : ℤ)) := by
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  refine ⟨-(fun u ↦ (G.odometer (fun x ↦ σ x + τ x) u : ℤ)), ?_⟩
  change G.reducedLapMatrix *ᵥ _ = _; rw [Matrix.mulVec_neg]; ext v
  have hcast := G.stabilize_cast_eq (fun x ↦ σ x + τ x) v
  push_cast at hcast; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; linarith

private lemma quotient_mk_bijective [DecidableEq V] (G : SandpileGraph V) :
    Function.Bijective (fun η : G.RecurrentConfig ↦
      (Submodule.Quotient.mk (fun v ↦ (η.1.1 v : ℤ)) :
        (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin)) := by
  constructor
  · intro η₁ η₂ hq; rcases (Submodule.Quotient.eq _).mp hq with ⟨z, hz⟩
    change G.reducedLapMatrix *ᵥ z = (fun v ↦ (η₁.1.1 v : ℤ)) - (fun v ↦ (η₂.1.1 v : ℤ)) at hz
    obtain ⟨w₂, hw₂_nn, hw₂_ge⟩ := G.exists_mulVec_ge fun v ↦ -((G.reducedLapMatrix *ᵥ z) v)
    let w₁_int : V → ℤ := fun u ↦ z u + (w₂ u : ℤ)
    have hw₁_mul_nn : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ w₁_int) v := fun v ↦ by
      rw [show w₁_int = z + fun u ↦ (w₂ u : ℤ) from rfl, Matrix.mulVec_add, Pi.add_apply]
      linarith [hw₂_ge v]
    let w₁ : V → ℕ := fun u ↦ (w₁_int u).toNat
    have hw₁_cast : (fun u ↦ (w₁ u : ℤ)) = w₁_int :=
      funext fun u ↦ Int.toNat_of_nonneg (G.nonneg_of_reducedLapMatrix_mulVec_nonneg hw₁_mul_nn u)
    have hw₁_lap_nn : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ (fun u ↦ (w₁ u : ℤ))) v := by
      rw [hw₁_cast]; exact hw₁_mul_nn
    have hstart : (fun v ↦ η₂.1.1 v + ((G.reducedLapMatrix *ᵥ (fun u ↦ (w₁ u : ℤ))) v).toNat) =
        fun v ↦ η₁.1.1 v + ((G.reducedLapMatrix *ᵥ (fun u ↦ (w₂ u : ℤ))) v).toNat := by
      ext v; apply Nat.cast_injective (R := ℤ); push_cast
      rw [Int.toNat_of_nonneg (hw₁_lap_nn v), Int.toNat_of_nonneg (hw₂_nn v), hw₁_cast,
        show w₁_int = z + fun u ↦ (w₂ u : ℤ) from rfl, Matrix.mulVec_add, Pi.add_apply]
      have hzv := congrFun hz v; simp only [Pi.sub_apply] at hzv; linarith
    exact Subtype.ext ((G.dhar_stabilize_eq ((G.isRecurrentConfig_iff_isBurningConfig _).mp η₁.2)
      hw₂_nn).symm.trans (hstart ▸ G.dhar_stabilize_eq
        ((G.isRecurrentConfig_iff_isBurningConfig _).mp η₂.2) hw₁_lap_nn))
  · intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨w, _, hw_ge⟩ := G.exists_mulVec_ge fun v ↦ (G.maxConfig.1 v : ℤ) - z v
    let τ : V → ℕ :=
      fun v ↦ (z v + (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v - G.maxConfig.1 v).toNat
    let η : G.StableConfig := G.stabilize (fun v ↦ G.maxConfig.1 v + τ v)
    refine ⟨⟨η, (G.isRecurrentConfig_iff_sandpileReachable_maxConfig η).mpr
      ((G.sandpileReachable_iff_exists_stabilize G.maxConfig η).mpr ⟨τ, rfl⟩)⟩, ?_⟩
    rw [Submodule.Quotient.eq]; refine ⟨(fun u ↦ (w u : ℤ)) -
      (fun u ↦ (G.odometer (fun x ↦ G.maxConfig.1 x + τ x) u : ℤ)), ?_⟩
    change G.reducedLapMatrix *ᵥ _ = (fun v ↦ (η.1 v : ℤ)) - z; rw [Matrix.mulVec_sub]; ext v
    have hcast := G.stabilize_cast_eq (fun x ↦ G.maxConfig.1 x + τ x) v
    have hτv : (τ v : ℤ) =
        z v + (G.reducedLapMatrix *ᵥ (fun u ↦ (w u : ℤ))) v - (G.maxConfig.1 v : ℤ) :=
      Int.toNat_of_nonneg (by linarith [hw_ge v])
    change _ = ((G.stabilize fun x ↦ G.maxConfig.1 x + τ x).1 v : ℤ) - z v
    simp only [Pi.sub_apply]; push_cast at hcast; rw [hτv] at hcast; linarith

private lemma quotient_mk_sandpileAdd [DecidableEq V] (G : SandpileGraph V)
    (η₁ η₂ : G.RecurrentConfig) :
    (Submodule.Quotient.mk (fun v ↦ ((G.sandpileAdd η₁.1 η₂.1).1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) =
      Submodule.Quotient.mk (fun v ↦ (η₁.1.1 v : ℤ)) +
        Submodule.Quotient.mk (fun v ↦ (η₂.1.1 v : ℤ)) := by
  rw [G.sandpileAdd_def]; exact G.quotient_mk_stabilize_add η₁.1.1 η₂.1.1

/-- Identity element of the sandpile group `G.RecurrentConfig`. -/
noncomputable def recurrentZero (G : SandpileGraph V) : G.RecurrentConfig := by
  classical exact (Equiv.ofBijective _ G.quotient_mk_bijective).symm 0

/-- Group inverse in the sandpile group `G.RecurrentConfig`. -/
noncomputable def recurrentNeg (G : SandpileGraph V) (η : G.RecurrentConfig) :
    G.RecurrentConfig := by
  classical let e := Equiv.ofBijective _ G.quotient_mk_bijective; exact e.symm (-e η)

private lemma quotient_mk_recurrentZero [inst : DecidableEq V] (G : SandpileGraph V) :
    (Submodule.Quotient.mk (fun v ↦ (G.recurrentZero.1.1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) = 0 := by
  cases Subsingleton.elim inst (Classical.decEq V); classical
  change Equiv.ofBijective _ G.quotient_mk_bijective G.recurrentZero = 0
  dsimp [recurrentZero]; exact (Equiv.ofBijective _ G.quotient_mk_bijective).apply_symm_apply 0

private lemma quotient_mk_recurrentNeg [inst : DecidableEq V] (G : SandpileGraph V)
    (η : G.RecurrentConfig) : (Submodule.Quotient.mk (fun v ↦ ((G.recurrentNeg η).1.1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) =
      -(Submodule.Quotient.mk (fun v ↦ (η.1.1 v : ℤ))) := by
  cases Subsingleton.elim inst (Classical.decEq V); classical
  change Equiv.ofBijective _ G.quotient_mk_bijective (G.recurrentNeg η) =
    -(Equiv.ofBijective _ G.quotient_mk_bijective η)
  dsimp [recurrentNeg]; exact (Equiv.ofBijective _ G.quotient_mk_bijective).apply_symm_apply _

/-- Zero instance on `G.RecurrentConfig`. -/
noncomputable instance instZeroRecurrentConfig (G : SandpileGraph V) : Zero G.RecurrentConfig :=
  ⟨G.recurrentZero⟩

/-- Addition instance on `G.RecurrentConfig` via `G.sandpileAdd`. -/
noncomputable instance instAddRecurrentConfig (G : SandpileGraph V) : Add G.RecurrentConfig :=
  ⟨fun a b ↦ ⟨G.sandpileAdd a.1 b.1, a.2.sandpileAdd_right b.1⟩⟩

/-- Negation instance on `G.RecurrentConfig`. -/
noncomputable instance instNegRecurrentConfig (G : SandpileGraph V) : Neg G.RecurrentConfig :=
  ⟨G.recurrentNeg⟩

/-- The sandpile group structure on `G.RecurrentConfig`, with addition `G.sandpileAdd`. -/
noncomputable instance instAddCommGroupRecurrentConfig (G : SandpileGraph V) :
    AddCommGroup G.RecurrentConfig where
  add := (· + ·); zero := 0; neg := (- ·); sub a b := a + -b; sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul := zsmulRec; zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc a b c := Subtype.ext (G.sandpileAdd_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (G.sandpileAdd_comm a.1 b.1)
  zero_add a := by
    classical
    refine G.quotient_mk_bijective.injective ?_
    change (Submodule.Quotient.mk (fun v ↦ ((G.sandpileAdd G.recurrentZero.1 a.1).1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) = _
    rw [G.quotient_mk_sandpileAdd G.recurrentZero a, G.quotient_mk_recurrentZero, zero_add]
  add_zero a := by
    classical
    refine G.quotient_mk_bijective.injective ?_
    change (Submodule.Quotient.mk (fun v ↦ ((G.sandpileAdd a.1 G.recurrentZero.1).1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) = _
    rw [G.quotient_mk_sandpileAdd a G.recurrentZero, G.quotient_mk_recurrentZero, add_zero]
  neg_add_cancel a := by
    classical
    refine G.quotient_mk_bijective.injective ?_
    change (Submodule.Quotient.mk (fun v ↦ ((G.sandpileAdd (G.recurrentNeg a).1 a.1).1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) =
      Submodule.Quotient.mk (fun v ↦ (G.recurrentZero.1.1 v : ℤ))
    rw [G.quotient_mk_sandpileAdd (G.recurrentNeg a) a, G.quotient_mk_recurrentNeg,
      G.quotient_mk_recurrentZero, neg_add_cancel]

@[simp, grind =] theorem recurrentConfig_coe_add (G : SandpileGraph V)
    (η₁ η₂ : G.RecurrentConfig) : (η₁ + η₂).1 = G.sandpileAdd η₁.1 η₂.1 := by rfl

/-- Explicit additive group isomorphism between the sandpile group `G.RecurrentConfig` and the
integer Laplacian cokernel `(V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin`. -/
noncomputable def recurrentConfigAddEquivQuotient [DecidableEq V] (G : SandpileGraph V) :
    G.RecurrentConfig ≃+ ((V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) :=
  { Equiv.ofBijective (fun η : G.RecurrentConfig ↦ Submodule.Quotient.mk (fun v ↦ (η.1.1 v : ℤ)))
      G.quotient_mk_bijective with map_add' := fun η₁ η₂ ↦ G.quotient_mk_sandpileAdd η₁ η₂ }

@[simp, grind =] theorem recurrentConfigAddEquivQuotient_apply [DecidableEq V]
    (G : SandpileGraph V) (η : G.RecurrentConfig) :
    G.recurrentConfigAddEquivQuotient η = (Submodule.Quotient.mk (fun v ↦ (η.1.1 v : ℤ)) :
      (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin) := by
  dsimp [recurrentConfigAddEquivQuotient]

/-- Characterization of `G.recurrentZero` via `G.recurrentConfigAddEquivQuotient`. -/
theorem recurrentZero_def [DecidableEq V] (G : SandpileGraph V) :
    G.recurrentZero = G.recurrentConfigAddEquivQuotient.symm 0 := by
  apply G.recurrentConfigAddEquivQuotient.injective
  rw [AddEquiv.apply_symm_apply, recurrentConfigAddEquivQuotient_apply]
  exact G.quotient_mk_recurrentZero

/-- Characterization of `G.recurrentNeg` via `G.recurrentConfigAddEquivQuotient`. -/
theorem recurrentNeg_def [DecidableEq V] (G : SandpileGraph V) (η : G.RecurrentConfig) :
    G.recurrentNeg η =
      G.recurrentConfigAddEquivQuotient.symm (-G.recurrentConfigAddEquivQuotient η) := by
  apply G.recurrentConfigAddEquivQuotient.injective
  rw [AddEquiv.apply_symm_apply, recurrentConfigAddEquivQuotient_apply,
    recurrentConfigAddEquivQuotient_apply]
  exact G.quotient_mk_recurrentNeg η

/-- Single-particle addition `G.addParticle v` restricts to a bijection on `G.RecurrentConfig`. -/
noncomputable def addParticleRecurrentEquiv (G : SandpileGraph V) (v : V) :
    G.RecurrentConfig ≃ G.RecurrentConfig := by
  classical
  let q_v : (V → ℤ) ⧸ LinearMap.range G.reducedLapMatrix.mulVecLin :=
    Submodule.Quotient.mk (Pi.single v 1 : V → ℤ)
  let g_v : G.RecurrentConfig := G.recurrentConfigAddEquivQuotient.symm q_v
  have himg : ∀ ξ : G.RecurrentConfig,
      G.recurrentConfigAddEquivQuotient ⟨G.addParticle v ξ.1, ξ.2.addParticle v⟩ =
        G.recurrentConfigAddEquivQuotient ξ + q_v := fun ξ ↦ by
    rw [recurrentConfigAddEquivQuotient_apply, recurrentConfigAddEquivQuotient_apply,
      congrArg Subtype.val (G.addParticle_def v ξ.1), G.quotient_mk_stabilize_add]
    congr 2; ext w; by_cases hw : w = v <;> simp [hw]
  exact { toFun := fun η ↦ ⟨G.addParticle v η.1, η.2.addParticle v⟩, invFun := fun η ↦ η - g_v
          left_inv := fun η ↦ G.recurrentConfigAddEquivQuotient.injective (by
            rw [map_sub, himg η, G.recurrentConfigAddEquivQuotient.apply_symm_apply,
              add_sub_cancel_right])
          right_inv := fun η ↦ G.recurrentConfigAddEquivQuotient.injective (by
            rw [himg (η - g_v), map_sub, G.recurrentConfigAddEquivQuotient.apply_symm_apply,
              sub_add_cancel]) }

@[simp, grind =] theorem addParticleRecurrentEquiv_apply_val (G : SandpileGraph V) (v : V)
    (η : G.RecurrentConfig) : (G.addParticleRecurrentEquiv v η).1 = G.addParticle v η.1 := by
  dsimp [addParticleRecurrentEquiv]

private lemma sum_recurrentConfig_addParticle_ite [DecidableEq V] {α : Type*} [AddCommMonoid α]
    (G : SandpileGraph V) (v : V) (η : G.RecurrentConfig) (f : G.RecurrentConfig → α) :
    (∑ ξ : G.RecurrentConfig, if G.addParticle v ξ.1 = η.1 then f ξ else 0) =
      f ((G.addParticleRecurrentEquiv v).symm η) := by
  have heq : (∑ ξ : G.RecurrentConfig, if G.addParticle v ξ.1 = η.1 then f ξ else 0) =
      ∑ ξ : G.RecurrentConfig, if ξ = (G.addParticleRecurrentEquiv v).symm η then f ξ else 0 :=
    Finset.sum_congr rfl fun ξ _ ↦ by
      simp [show G.addParticle v ξ.1 = η.1 ↔ ξ = (G.addParticleRecurrentEquiv v).symm η from
        ⟨fun h ↦ (Equiv.eq_symm_apply _).mpr (Subtype.ext h),
          fun h ↦ congrArg Subtype.val ((Equiv.eq_symm_apply _).mp h)⟩]
  rw [heq, Finset.sum_ite_eq']; simp

private lemma sum_stableConfig_eq_sum_recurrentConfig [DecidableEq V] {α : Type*}
    [AddCommMonoid α] (G : SandpileGraph V) (f : G.StableConfig → α)
    (hf : ∀ σ, ¬ G.IsRecurrentConfig σ → f σ = 0) :
    (∑ σ : G.StableConfig, f σ) = ∑ ξ : G.RecurrentConfig, f ξ.1 := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.filter G.IsRecurrentConfig),
    Finset.sum_eq_zero (s := (Finset.univ.filter G.IsRecurrentConfig)ᶜ)
      (fun σ hσ ↦ hf σ (by simpa using hσ)), add_zero]
  exact Finset.sum_subtype _ (p := G.IsRecurrentConfig) (fun _ ↦ by simp) f

/-- The number of recurrent configurations on `G` is strictly positive. -/
theorem card_recurrentConfig_pos [DecidableEq V] (G : SandpileGraph V) :
    0 < Fintype.card G.RecurrentConfig := Fintype.card_pos

/-- Sandpile Group Cardinality Formula: `Fintype.card G.RecurrentConfig = |det(Δ̃)|`. -/
theorem card_recurrentConfig [DecidableEq V] (G : SandpileGraph V) :
    Fintype.card G.RecurrentConfig = G.reducedLapMatrix.det.natAbs := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr G.recurrentConfigAddEquivQuotient.toEquiv,
    Matrix.card_quotient_range_mulVecLin_eq_card_quotient_span_det
      (ne_of_gt G.reducedLapMatrix_det_pos),
    Nat.card_congr (Int.quotientSpanEquivZMod G.reducedLapMatrix.det).toEquiv, Nat.card_zmod]
end SandpileGroup

/-! ### Abelian Sandpile Markov Chain and Unique Stationary Measure -/
section MarkovChain
variable {V : Type*} [Fintype V]

/-- Transition kernel of the Abelian sandpile Markov chain on `G.StableConfig`. -/
noncomputable def markovKernel (G : SandpileGraph V) : Kernel G.StableConfig G.StableConfig :=
  Kernel.ofFunOfCountable fun σ ↦
    (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (G.addParticle v σ)

theorem markovKernel_def (G : SandpileGraph V) : G.markovKernel = Kernel.ofFunOfCountable fun σ ↦
      (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (G.addParticle v σ) := by rfl

@[simp, grind =] theorem markovKernel_apply (G : SandpileGraph V) (σ : G.StableConfig) :
    G.markovKernel σ =
      (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (G.addParticle v σ) := by
  dsimp [markovKernel]; rfl

/-- Singleton transition mass of `G.markovKernel`. -/
theorem markovKernel_apply_singleton (G : SandpileGraph V) (σ τ : G.StableConfig) :
    G.markovKernel σ {τ} =
      (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ v : V, if G.addParticle v σ = τ then 1 else 0 := by
  rw [markovKernel_apply, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton τ)]
  by_cases h : G.addParticle v σ = τ <;> simp [h]

/-- When `V` is nonempty, `G.markovKernel` is a Markov kernel on `G.StableConfig`. -/
instance instIsMarkovKernelMarkovKernel (G : SandpileGraph V) [Nonempty V] :
    IsMarkovKernel G.markovKernel := by
  refine ⟨fun σ ↦ ⟨?_⟩⟩
  rw [markovKernel_apply, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Canonical stationary probability law of `G.markovKernel`, uniform on `G.IsRecurrentConfig`. -/
noncomputable def stationaryMeasure (G : SandpileGraph V) : Measure G.StableConfig :=
  _root_.ProbabilityTheory.uniformOn {η : G.StableConfig | G.IsRecurrentConfig η}

theorem stationaryMeasure_def (G : SandpileGraph V) : G.stationaryMeasure =
      _root_.ProbabilityTheory.uniformOn {η : G.StableConfig | G.IsRecurrentConfig η} := by rfl

/-- `G.stationaryMeasure` is a probability measure on `G.StableConfig`. -/
instance instIsProbabilityMeasureStationaryMeasure (G : SandpileGraph V) :
    IsProbabilityMeasure G.stationaryMeasure := by
  classical
  rw [stationaryMeasure_def]; exact _root_.ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Set.toFinite _) ⟨G.maxConfig, G.maxConfig_isRecurrentConfig⟩

/-- Explicit `ℝ≥0∞`-evaluation of `G.stationaryMeasure A` on `A : Set G.StableConfig`. -/
theorem stationaryMeasure_apply [DecidableEq V] (G : SandpileGraph V) (A : Set G.StableConfig)
    [DecidablePred (· ∈ A)] : G.stationaryMeasure A =
      ((Finset.univ.filter fun η : G.RecurrentConfig ↦ η.1 ∈ A).card : ℝ≥0∞) /
        (Fintype.card G.RecurrentConfig : ℝ≥0∞) := by
  rw [stationaryMeasure_def]
  let s : Finset G.StableConfig := Finset.univ.filter G.IsRecurrentConfig
  let t : Finset G.StableConfig := Finset.univ.filter (· ∈ A)
  have hs : (s : Set G.StableConfig) = {η : G.StableConfig | G.IsRecurrentConfig η} := by
    ext σ; simp [s]
  have ht : (t : Set G.StableConfig) = A := by ext σ; simp [t]
  conv_lhs => rw [← hs, ← ht]; rw [_root_.ProbabilityTheory.uniformOn_apply_finset]
  have hmap : (Finset.univ.filter fun η : G.RecurrentConfig ↦ η.1 ∈ A).map
      ⟨Subtype.val, Subtype.val_injective⟩ = s ∩ t := by ext σ; simp [s, t, and_comm]
  rw [← hmap, Finset.card_map, Fintype.card_subtype G.IsRecurrentConfig]

/-- Explicit `ℝ`-evaluation of `(G.stationaryMeasure).real A` on `A : Set G.StableConfig`. -/
@[simp, grind =] theorem stationaryMeasure_real_apply [DecidableEq V] (G : SandpileGraph V)
    (A : Set G.StableConfig) [DecidablePred (· ∈ A)] : (G.stationaryMeasure).real A =
      ((Finset.univ.filter fun η : G.RecurrentConfig ↦ η.1 ∈ A).card : ℝ) /
        (Fintype.card G.RecurrentConfig : ℝ) := by
  rw [Measure.real, G.stationaryMeasure_apply A,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Singleton mass of `G.stationaryMeasure` in `ℝ≥0∞`. -/
theorem stationaryMeasure_apply_singleton [DecidableEq V] (G : SandpileGraph V)
    (σ : G.StableConfig) : G.stationaryMeasure {σ} =
      if G.IsRecurrentConfig σ then (Fintype.card G.RecurrentConfig : ℝ≥0∞)⁻¹ else 0 := by
  rw [G.stationaryMeasure_apply {σ}]; split_ifs with hσ
  · rw [Finset.card_eq_one.mpr ⟨⟨σ, hσ⟩, by ext η; simp [Subtype.ext_iff]⟩, Nat.cast_one, one_div]
  · have h0 : (Finset.univ.filter fun η : G.RecurrentConfig ↦ η.1 ∈ ({σ} : Set _)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun η _ h ↦
        hσ ((Set.mem_singleton_iff.mp h) ▸ η.2))
    rw [h0]; simp

/-- Stationarity: `G.stationaryMeasure` is invariant under `G.markovKernel`. -/
theorem markovKernel_invariant_stationaryMeasure (G : SandpileGraph V) [Nonempty V] :
    G.markovKernel.Invariant G.stationaryMeasure := by
  classical
  rw [Kernel.invariant_iff_singleton]; intro τ; rw [tsum_fintype,
    G.sum_stableConfig_eq_sum_recurrentConfig _ fun σ hσ ↦ by
      simp [G.stationaryMeasure_apply_singleton, hσ], G.stationaryMeasure_apply_singleton τ]
  have hrec_eq : (∑ η : G.RecurrentConfig, G.stationaryMeasure {η.1} * G.markovKernel η.1 {τ}) =
      ∑ η : G.RecurrentConfig,
        (Fintype.card G.RecurrentConfig : ℝ≥0∞)⁻¹ * G.markovKernel η.1 {τ} :=
    Finset.sum_congr rfl fun η _ ↦ by simp [G.stationaryMeasure_apply_singleton, η.2]
  rw [hrec_eq]; by_cases hτ : G.IsRecurrentConfig τ
  · simp only [hτ, ↓reduceIte]
    have hinner : (∑ η : G.RecurrentConfig,
        (Fintype.card G.RecurrentConfig : ℝ≥0∞)⁻¹ * G.markovKernel η.1 {τ}) =
        (Fintype.card G.RecurrentConfig : ℝ≥0∞)⁻¹ * (Fintype.card V : ℝ≥0∞)⁻¹ *
          ∑ v : V, ∑ η : G.RecurrentConfig,
            (if G.addParticle v η.1 = τ then (1 : ℝ≥0∞) else 0) := by
      simp_rw [G.markovKernel_apply_singleton, ← mul_assoc, ← Finset.mul_sum]
      exact congrArg _ Finset.sum_comm
    rw [hinner]
    have hbij : ∀ v : V,
        (∑ η : G.RecurrentConfig, (if G.addParticle v η.1 = τ then (1 : ℝ≥0∞) else 0)) = 1 :=
      fun v ↦ G.sum_recurrentConfig_addParticle_ite v ⟨τ, hτ⟩ fun _ ↦ (1 : ℝ≥0∞)
    simp_rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  · simp only [hτ, ↓reduceIte]; refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [G.markovKernel_apply_singleton]
    have hz : (∑ v : V, if G.addParticle v η.1 = τ then (1 : ℝ≥0∞) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        simp [show G.addParticle v η.1 ≠ τ from fun he ↦ hτ (he ▸ η.2.addParticle v)]
    simp [hz]

private lemma invariant_real_step [DecidableEq V] (G : SandpileGraph V) [Nonempty V]
    {π : Measure G.StableConfig} [IsFiniteMeasure π] (hπ : G.markovKernel.Invariant π)
    (τ : G.StableConfig) : π.real {τ} = (Fintype.card V : ℝ)⁻¹ *
      ∑ v : V, ∑ σ : G.StableConfig, if G.addParticle v σ = τ then π.real {σ} else 0 := by
  have hinv := (Kernel.invariant_iff_singleton.mp hπ) τ; rw [tsum_fintype] at hinv
  rw [show π.real {τ} = (∑ σ : G.StableConfig, π {σ} * G.markovKernel σ {τ}).toReal by
      rw [Measure.real, ← hinv],
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top π _) (measure_ne_top _ _))]
  have hrew : (∑ σ : G.StableConfig, (π {σ} * G.markovKernel σ {τ}).toReal) =
      ∑ σ : G.StableConfig, π.real {σ} * ((Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, if G.addParticle v σ = τ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [ENNReal.toReal_mul, G.markovKernel_apply_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
      congr 2; exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [hrew]
  simp_rw [← mul_assoc, mul_comm (π.real _) (Fintype.card V : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum, mul_boole]; exact Finset.sum_comm

private lemma invariant_real_eq_zero_of_not_recurrent (G : SandpileGraph V) [Nonempty V]
    {π : Measure G.StableConfig} [IsFiniteMeasure π] (hπ : G.markovKernel.Invariant π)
    {σ₀ : G.StableConfig} (hσ₀ : ¬ G.IsRecurrentConfig σ₀) : π.real {σ₀} = 0 := by
  classical
  let p : G.StableConfig → ℝ := fun σ ↦ π.real {σ}
  have hp_nn : ∀ σ : G.StableConfig, 0 ≤ p σ := fun _ ↦ measureReal_nonneg
  have hcardV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpos_step : ∀ (σ : G.StableConfig) (v : V), 0 < p σ → 0 < p (G.addParticle v σ) := by
    intro σ v₀ hσ; change 0 < π.real {G.addParticle v₀ σ}
    rw [G.invariant_real_step hπ (G.addParticle v₀ σ)]; refine mul_pos (inv_pos.mpr hcardV_pos) ?_
    have hv₀ := le_sum_ite_of_mem Finset.univ (fun x _ ↦ hp_nn x) (Finset.mem_univ σ)
      (P := fun σ' ↦ G.addParticle v₀ σ' = G.addParticle v₀ σ) rfl
    have hsum_v := Finset.single_le_sum (f := fun v : V ↦ ∑ σ' : G.StableConfig,
        if G.addParticle v σ' = G.addParticle v₀ σ then p σ' else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun σ' _ ↦ by split_ifs; exacts [hp_nn σ', le_refl 0])
      (Finset.mem_univ v₀)
    dsimp [p] at hσ hv₀ hsum_v; linarith
  by_contra hne0; have hp₀ : 0 < p σ₀ := lt_of_le_of_ne (hp_nn σ₀) (Ne.symm hne0)
  obtain ⟨l, hl⟩ := G.sandpileReachable_maxConfig σ₀
  have hex_edge : ∃ (σ : G.StableConfig) (v₀ : V),
      ¬ G.IsRecurrentConfig σ ∧ 0 < p σ ∧ G.IsRecurrentConfig (G.addParticle v₀ σ) := by
    have hrec_end : G.IsRecurrentConfig (l.foldl (fun acc v ↦ G.addParticle v acc) σ₀) := by
      rw [hl]; exact G.maxConfig_isRecurrentConfig
    clear hl hne0; induction l generalizing σ₀ with
    | nil => exact (hσ₀ hrec_end).elim
    | cons v₀ l ih =>
      by_cases hnext : G.IsRecurrentConfig (G.addParticle v₀ σ₀)
      · exact ⟨σ₀, v₀, hσ₀, hp₀, hnext⟩
      · exact ih hnext (hpos_step σ₀ v₀ hp₀) hrec_end
  obtain ⟨σ_t, v₀, hσ_t_not, hp_t, hσ_t_in⟩ := hex_edge
  let R_fin : Finset G.StableConfig := Finset.univ.filter G.IsRecurrentConfig
  have hsum_R : (∑ τ ∈ R_fin, p τ) = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ σ : G.StableConfig,
        if G.IsRecurrentConfig (G.addParticle v σ) then p σ else 0 := by
    rw [show (∑ τ ∈ R_fin, p τ) = (Fintype.card V : ℝ)⁻¹ * ∑ τ ∈ R_fin, ∑ v : V,
        ∑ σ : G.StableConfig, if G.addParticle v σ = τ then p σ else 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ G.invariant_real_step hπ τ]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [Finset.sum_ite_eq]; simp [R_fin]
  have hsplit : ∀ v : V,
      (∑ σ : G.StableConfig, if G.IsRecurrentConfig (G.addParticle v σ) then p σ else 0) =
        (∑ τ ∈ R_fin, p τ) +
          ∑ σ ∈ R_finᶜ, if G.IsRecurrentConfig (G.addParticle v σ) then p σ else 0 := fun v ↦ by
    rw [← Finset.sum_add_sum_compl R_fin]; congr 1
    exact Finset.sum_congr rfl fun τ hτ ↦ by simp [(Finset.mem_filter.mp hτ).2.addParticle v]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at hsum_R
  have hpos_compl : 0 < ∑ v : V, ∑ σ ∈ R_finᶜ,
      if G.IsRecurrentConfig (G.addParticle v σ) then p σ else 0 := by
    have h1 := le_sum_ite_of_mem R_finᶜ (fun x _ ↦ hp_nn x)
      (by simp [R_fin, hσ_t_not] : σ_t ∈ R_finᶜ)
      (P := fun σ ↦ G.IsRecurrentConfig (G.addParticle v₀ σ)) hσ_t_in
    have h2 := Finset.single_le_sum (f := fun v : V ↦ ∑ σ ∈ R_finᶜ,
        if G.IsRecurrentConfig (G.addParticle v σ) then p σ else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun σ _ ↦ by split_ifs; exacts [hp_nn σ, le_refl 0])
      (Finset.mem_univ v₀)
    linarith
  rw [mul_add, inv_mul_cancel_left₀ (ne_of_gt hcardV_pos)] at hsum_R
  linarith [mul_pos (inv_pos.mpr hcardV_pos) hpos_compl]

/-- Uniqueness of stationary probability measure: every probability measure on `G.StableConfig`
invariant under `G.markovKernel` equals `G.stationaryMeasure`. -/
theorem eq_stationaryMeasure_of_invariant (G : SandpileGraph V) [Nonempty V]
    {π : Measure G.StableConfig} [IsProbabilityMeasure π] (hπ : G.markovKernel.Invariant π) :
    π = G.stationaryMeasure := by
  classical
  let p : G.StableConfig → ℝ := fun σ ↦ π.real {σ}
  have hcardV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have htrans_zero : ∀ σ : G.StableConfig, ¬ G.IsRecurrentConfig σ → π.real {σ} = 0 :=
    fun _ h ↦ G.invariant_real_eq_zero_of_not_recurrent hπ h
  have hrec_avg : ∀ η : G.RecurrentConfig, p η.1 = (Fintype.card V : ℝ)⁻¹ *
      ∑ v : V, p ((G.addParticleRecurrentEquiv v).symm η).1 := fun η ↦ by
    dsimp [p]; rw [G.invariant_real_step hπ η.1]; congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.sum_stableConfig_eq_sum_recurrentConfig _ fun σ hσ ↦ by rw [htrans_zero σ hσ, ite_self]]
    exact G.sum_recurrentConfig_addParticle_ite v η fun ξ ↦ π.real {ξ.1}
  let M_p : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun η : G.RecurrentConfig ↦ p η.1)
  obtain ⟨η₀, -, hη₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun η : G.RecurrentConfig ↦ p η.1)
  have hle_M : ∀ ξ : G.RecurrentConfig, p ξ.1 ≤ M_p :=
    fun ξ ↦ Finset.le_sup' (fun η : G.RecurrentConfig ↦ p η.1) (Finset.mem_univ ξ)
  have hconst_path : ∀ (l : List V) (ξ : G.RecurrentConfig),
      l.foldl (fun acc v ↦ G.addParticle v acc) ξ.1 = η₀.1 → p ξ.1 = M_p := by
    intro l; induction l with
    | nil => intro ξ hξ; rw [show ξ.1 = η₀.1 from hξ, ← hη₀]
    | cons v₀ l ih =>
      intro ξ hξ; let ξ' : G.RecurrentConfig := ⟨G.addParticle v₀ ξ.1, ξ.2.addParticle v₀⟩
      have havg := hrec_avg ξ'; rw [ih ξ' hξ] at havg
      have hsum0 : ∑ v : V, (M_p - p ((G.addParticleRecurrentEquiv v).symm ξ').1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hmul : (Fintype.card V : ℝ) * M_p =
            ∑ v : V, p ((G.addParticleRecurrentEquiv v).symm ξ').1 := by
          rw [havg, mul_inv_cancel_left₀ (ne_of_gt hcardV_pos)]
        linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sub_nonneg.mpr (hle_M _)).mp hsum0 v₀ (Finset.mem_univ v₀)
      have hsymm : (G.addParticleRecurrentEquiv v₀).symm ξ' = ξ :=
        (Equiv.symm_apply_eq _).mpr (Subtype.ext (G.addParticleRecurrentEquiv_apply_val _ _))
      rw [hsymm] at hall0; linarith
  have hconst : ∀ ξ : G.RecurrentConfig, p ξ.1 = M_p := fun ξ ↦ by
    obtain ⟨l, hl⟩ := η₀.2 ξ.1; exact hconst_path l ξ hl
  have htot : (∑ σ : G.StableConfig, p σ) = 1 := by
    have h1 : (∑ σ ∈ (Finset.univ : Finset G.StableConfig), π {σ}) = 1 := by
      rw [MeasureTheory.sum_measure_singleton, Finset.coe_univ, measure_univ]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)] at h2
  rw [G.sum_stableConfig_eq_sum_recurrentConfig p htrans_zero] at htot
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hM_eq : M_p = (Fintype.card G.RecurrentConfig : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right htot
  rw [Measure.ext_iff_singleton]; intro σ
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π _) (measure_ne_top _ _)).mp ?_
  change p σ = (G.stationaryMeasure {σ}).toReal; rw [G.stationaryMeasure_apply_singleton σ]
  by_cases hσ : G.IsRecurrentConfig σ
  · simp only [hσ, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact (hconst ⟨σ, hσ⟩).trans hM_eq
  · simp only [hσ, ↓reduceIte, ENNReal.toReal_zero]; exact htrans_zero σ hσ
end MarkovChain
end SandpileGraph

/-! ### Two-Vertex Triangle Sandpile Benchmark (`Fin 2`) -/
section Fin2Benchmark

/-- `triangleSandpileGraph` has `4` stable configurations. -/
theorem triangleSandpileGraph_card_stableConfig :
    Fintype.card triangleSandpileGraph.StableConfig = 4 := by
  rw [triangleSandpileGraph.card_stableConfig]; decide

/-- `triangleSandpileGraph` has `3` recurrent configurations (`det Δ̃ = 3`). -/
theorem triangleSandpileGraph_card_recurrentConfig :
    Fintype.card triangleSandpileGraph.RecurrentConfig = 3 := by
  rw [triangleSandpileGraph.card_recurrentConfig, show triangleSandpileGraph.reducedLapMatrix.det =
    3 by rw [Matrix.det_fin_two]; simp [triangleSandpileGraph_def]]; rfl

/-- Explicit classification of all `4` stable states on `triangleSandpileGraph`:
`![1, 1]`, `![1, 0]`, and `![0, 1]` are recurrent (each with stationary probability `1 / 3`),
whereas `![0, 0]` is transient (with stationary probability `0`). -/
theorem triangleSandpileGraph_recurrent_and_transient :
    let η11 : triangleSandpileGraph.StableConfig := triangleSandpileGraph.maxConfig
    let η10 : triangleSandpileGraph.StableConfig := ⟨![1, 0], fun i ↦ by fin_cases i <;> simp⟩
    let η01 : triangleSandpileGraph.StableConfig := ⟨![0, 1], fun i ↦ by fin_cases i <;> simp⟩
    let η00 : triangleSandpileGraph.StableConfig := triangleSandpileGraph.zeroConfig
    triangleSandpileGraph.IsRecurrentConfig η11 ∧ triangleSandpileGraph.IsRecurrentConfig η10 ∧
      triangleSandpileGraph.IsRecurrentConfig η01 ∧
      ¬ triangleSandpileGraph.IsRecurrentConfig η00 ∧
      triangleSandpileGraph.stationaryMeasure.real {η11} = 1 / 3 ∧
      triangleSandpileGraph.stationaryMeasure.real {η00} = 0 := by
  dsimp only
  let η11 : triangleSandpileGraph.StableConfig := triangleSandpileGraph.maxConfig
  let η10 : triangleSandpileGraph.StableConfig := ⟨![1, 0], fun i ↦ by fin_cases i <;> simp⟩
  let η01 : triangleSandpileGraph.StableConfig := ⟨![0, 1], fun i ↦ by fin_cases i <;> simp⟩
  let η00 : triangleSandpileGraph.StableConfig := triangleSandpileGraph.zeroConfig
  have h11 : triangleSandpileGraph.IsRecurrentConfig η11 :=
    triangleSandpileGraph.maxConfig_isRecurrentConfig
  have h10 : triangleSandpileGraph.IsRecurrentConfig η10 := by
    have hadd : triangleSandpileGraph.addParticle 0 η11 = η10 := by
      rw [triangleSandpileGraph.addParticle_def]; apply Subtype.ext
      rw [show (fun w : Fin 2 ↦ η11.1 w + (Pi.single 0 1 : Fin 2 → ℕ) w) = ![2, 1] by
        ext i; fin_cases i <;> simp [η11], triangleSandpileGraph_avalanche_cascade.2.1]
    exact hadd ▸ h11.addParticle 0
  have h01 : triangleSandpileGraph.IsRecurrentConfig η01 := by
    have hadd : triangleSandpileGraph.addParticle 0 η10 = η01 := by
      rw [triangleSandpileGraph.addParticle_def,
        show (fun w : Fin 2 ↦ η10.1 w + (Pi.single 0 1 : Fin 2 → ℕ) w) = ![2, 0] by
          ext i; fin_cases i <;> simp [η10]]
      have hl : triangleSandpileGraph.IsLegalTopplingSeq ![2, 0] [0] := by
        simp [SandpileGraph.isLegalTopplingSeq_cons, SandpileGraph.isLegalTopplingSeq_nil]
      have happ : triangleSandpileGraph.applySeq ![2, 0] [0] = ![0, 1] := by
        rw [SandpileGraph.applySeq_cons, SandpileGraph.applySeq_nil]
        ext i; fin_cases i <;> simp [triangleSandpileGraph_def]
      have hs : triangleSandpileGraph.IsStable (triangleSandpileGraph.applySeq ![2, 0] [0]) := by
        rw [happ]; exact η01.2
      apply Subtype.ext
      rw [← triangleSandpileGraph.applySeq_eq_stabilize_of_complete hl hs, happ]
    exact hadd ▸ h10.addParticle 0
  have h00 : ¬ triangleSandpileGraph.IsRecurrentConfig η00 := by
    rw [triangleSandpileGraph.isRecurrentConfig_iff_isBurningConfig,
      triangleSandpileGraph.isBurningConfig_iff,
      show (fun v : Fin 2 ↦ η00.1 v + triangleSandpileGraph.burningVector v) = η11.1 by
        ext i; fin_cases i <;> simp [η00, η11, triangleSandpileGraph_def],
      triangleSandpileGraph.stabilize_coe η11]
    intro heq; have h0 := congrFun (congrArg Subtype.val heq) 0; simp [η11, η00] at h0
  refine ⟨h11, h10, h01, h00, ?_, ?_⟩
  · rw [Measure.real, triangleSandpileGraph.stationaryMeasure_apply_singleton η11,
      triangleSandpileGraph_card_recurrentConfig]; simp [h11]
  · rw [Measure.real, triangleSandpileGraph.stationaryMeasure_apply_singleton η00]; simp [h00]
end Fin2Benchmark
end PaperLib.ProbabilityTheory
