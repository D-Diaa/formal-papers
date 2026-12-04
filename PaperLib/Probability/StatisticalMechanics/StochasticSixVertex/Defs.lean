module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Six-Vertex and Complemented Six-Vertex Coin Environments and Vertex Rules

This module develops the probability-space and single-vertex combinatorial foundations of the
inhomogeneous Stochastic Six-Vertex (S6V) model and Complemented Stochastic Six-Vertex (CS6V)
model on the planar quadrant:

1. **Quadrant coin environment and lattice shifts**: `PaperLib.ProbabilityTheory.S6VCoinEnv`
   indexing two independent Boolean coins at each `0`-indexed lattice site `p = (i, j) : ℕ × ℕ`
   (representing `(i + 1, j + 1) ∈ ℤ_{≥ 1}²`), together with first-quadrant lattice translations
   `PaperLib.ProbabilityTheory.s6vShift`.
2. **Clamped Bernoulli coin laws and quadrant product measure**:
   `PaperLib.ProbabilityTheory.clampUnitProb`, single-coin law
   `PaperLib.ProbabilityTheory.s6vBernoulliMeasure`, single-site two-coin product law
   `PaperLib.ProbabilityTheory.s6vSiteMeasure`, full-quadrant product law
   `PaperLib.ProbabilityTheory.s6vMeasure`, mutual independence, finite-set restriction laws, and
   shift pushforwards.
3. **Admissible and bi-periodic weight fields**: `PaperLib.ProbabilityTheory.IsS6VWeightField`
   and `PaperLib.ProbabilityTheory.IsPeriodicS6VWeights`, shift invariance of `s6vMeasure` along
   period multiples, and `[Nontrivial]` positive and negative witnesses.
4. **Deterministic single-vertex rules and six-vertex transition weights**:
   `PaperLib.ProbabilityTheory.s6vVertexStep`, `PaperLib.ProbabilityTheory.cs6vVertexStep`,
   horizontal complementation, single-vertex flux conservation,
   `PaperLib.ProbabilityTheory.s6vVertexWeight`, `PaperLib.ProbabilityTheory.cs6vVertexWeight`,
   and exact pushforward probability identities under `PaperLib.ProbabilityTheory.s6vSiteMeasure`.

## Main declarations

- `PaperLib.ProbabilityTheory.S6VCoinEnv`, `PaperLib.ProbabilityTheory.s6vShift`: quadrant coin
  environment and translation map.
- `PaperLib.ProbabilityTheory.clampUnitProb`, `PaperLib.ProbabilityTheory.s6vBernoulliMeasure`,
  `PaperLib.ProbabilityTheory.s6vSiteMeasure`, `PaperLib.ProbabilityTheory.s6vMeasure`: clamped
  `[0, 1]` parameter, single-coin law, single-site product coin law, and full quadrant product
  probability measure.
- `PaperLib.ProbabilityTheory.IsS6VWeightField`,
  `PaperLib.ProbabilityTheory.IsPeriodicS6VWeights`: `[0, 1]`-valued and `(I, J)`-bi-periodic
  parameter predicates with measure shift invariance.
- `PaperLib.ProbabilityTheory.s6vVertexStep`, `PaperLib.ProbabilityTheory.cs6vVertexStep`,
  `PaperLib.ProbabilityTheory.s6vVertexWeight`, `PaperLib.ProbabilityTheory.cs6vVertexWeight`:
  deterministic coin updates, horizontal complementation, single-vertex conservation, and
  six-vertex transition weights.

## References

- A. Borodin, I. Corwin, and V. Gorin, *Stochastic six-vertex model*, Duke Math. J. 165 (2016),
  563–624, DOI `10.1215/00127094-3166843`.
- A. Aggarwal, *Convergence of the stochastic six-vertex model to the ASEP*, Math. Phys. Anal.
  Geom. 20 (2017), DOI `10.1007/s11040-016-9235-8`.
- L.-H. Gwa and H. Spohn, *Six-vertex model, roughened surfaces, and an asymmetric spin
  Hamiltonian*, Phys. Rev. Lett. 68 (1992), 725–728, DOI `10.1103/physrevlett.68.725`.
- P. Bleher and K. Liechty, *Random Matrices and the Six-Vertex Model*, CRM Monograph Series,
  American Mathematical Society, 2013, DOI `10.1090/crmm/032`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Quadrant Coin Environment and Lattice Shifts -/

section CoinEnvAndShift

/-- Canonical quadrant coin environment `(ℕ × ℕ) → Bool × Bool` for the inhomogeneous S6V and CS6V
models. Each `0`-indexed pair `p = (i, j) : ℕ × ℕ` represents the first-quadrant lattice vertex
`(i + 1, j + 1) ∈ ℤ_{≥ 1}²`; `(ω p).1` is the Type-III `b₁`-coin and `(ω p).2` is the Type-V
`b₂`-coin at that vertex. -/
abbrev S6VCoinEnv : Type := (ℕ × ℕ) → Bool × Bool

/-- Lattice translation on `S6VCoinEnv` shifting coordinates by `(dx, dy) ∈ ℕ × ℕ`. -/
def s6vShift (dx dy : ℕ) (ω : S6VCoinEnv) : S6VCoinEnv :=
  fun p ↦ ω (p.1 + dx, p.2 + dy)

/-- Definitional expansion of `s6vShift`. -/
theorem s6vShift_def (dx dy : ℕ) (ω : S6VCoinEnv) :
    s6vShift dx dy ω = fun p ↦ ω (p.1 + dx, p.2 + dy) := by rfl

@[simp, grind =]
theorem s6vShift_apply (dx dy : ℕ) (ω : S6VCoinEnv) (p : ℕ × ℕ) :
    s6vShift dx dy ω p = ω (p.1 + dx, p.2 + dy) := by rfl

@[simp, grind =]
theorem s6vShift_zero (ω : S6VCoinEnv) : s6vShift 0 0 ω = ω := by
  funext p; simp

@[simp, grind =]
theorem s6vShift_s6vShift (dx₁ dy₁ dx₂ dy₂ : ℕ) (ω : S6VCoinEnv) :
    s6vShift dx₁ dy₁ (s6vShift dx₂ dy₂ ω) = s6vShift (dx₁ + dx₂) (dy₁ + dy₂) ω := by
  funext p; simp [Nat.add_assoc]

/-- Every lattice shift `s6vShift dx dy` is measurable with respect to the product `σ`-algebra. -/
theorem measurable_s6vShift (dx dy : ℕ) : Measurable (s6vShift dx dy) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (p.1 + dx, p.2 + dy)

end CoinEnvAndShift

/-! ### 2. Clamped Probability, Single-Coin Law, and Single-Site Coin Measure -/

section SiteMeasure

/-- Real parameter `p : ℝ` clamped into `[0, 1]` as a nonnegative real `min (max p 0) 1`. -/
noncomputable def clampUnitProb (p : ℝ) : ℝ≥0 :=
  ⟨min (max p 0) 1, le_min (le_max_right p 0) zero_le_one⟩

/-- Definitional expansion of `clampUnitProb`. -/
theorem clampUnitProb_def (p : ℝ) :
    clampUnitProb p = ⟨min (max p 0) 1, le_min (le_max_right p 0) zero_le_one⟩ := by rfl

/-- Real coercion of `clampUnitProb p`. -/
theorem clampUnitProb_coe (p : ℝ) : (clampUnitProb p : ℝ) = min (max p 0) 1 := by rfl

/-- Every clamped probability satisfies `clampUnitProb p ≤ 1`. -/
theorem clampUnitProb_le_one (p : ℝ) : clampUnitProb p ≤ 1 := by
  exact_mod_cast min_le_right (max p 0) 1

/-- The real coercion of `clampUnitProb p` always lies in `Set.Icc 0 1`. -/
theorem clampUnitProb_coe_mem_Icc (p : ℝ) : (clampUnitProb p : ℝ) ∈ Set.Icc 0 1 :=
  ⟨(clampUnitProb p).2, by exact_mod_cast clampUnitProb_le_one p⟩

@[simp, grind =]
theorem clampUnitProb_coe_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (clampUnitProb p : ℝ) = p := by
  rw [clampUnitProb_coe, max_eq_left hp.1, min_eq_left hp.2]

@[grind =]
theorem clampUnitProb_of_nonpos {p : ℝ} (hp : p ≤ 0) : clampUnitProb p = 0 := by
  ext; simp [clampUnitProb_coe, max_eq_right hp]

@[grind =]
theorem clampUnitProb_of_one_le {p : ℝ} (hp : 1 ≤ p) : clampUnitProb p = 1 := by
  ext
  have hmax : 1 ≤ max p 0 := hp.trans (le_max_left p 0)
  simp [clampUnitProb_coe, min_eq_right hmax]

@[simp, grind =]
theorem clampUnitProb_zero : clampUnitProb 0 = 0 :=
  clampUnitProb_of_nonpos le_rfl

@[simp, grind =]
theorem clampUnitProb_one : clampUnitProb 1 = 1 :=
  clampUnitProb_of_one_le le_rfl

/-- Single-coin Bernoulli probability measure on `Bool` assigning mass `clampUnitProb p` to `true`
and `1 - clampUnitProb p` to `false`. -/
noncomputable def s6vBernoulliMeasure (p : ℝ) : Measure Bool :=
  bernoulliMeasure true false ⟨(clampUnitProb p : ℝ), clampUnitProb_coe_mem_Icc p⟩

/-- Definitional expansion of `s6vBernoulliMeasure`. -/
theorem s6vBernoulliMeasure_def (p : ℝ) :
    s6vBernoulliMeasure p =
      bernoulliMeasure true false ⟨(clampUnitProb p : ℝ), clampUnitProb_coe_mem_Icc p⟩ := by rfl

/-- `s6vBernoulliMeasure p` is a probability measure for every `p : ℝ`. -/
instance instIsProbabilityMeasureS6vBernoulliMeasure (p : ℝ) :
    IsProbabilityMeasure (s6vBernoulliMeasure p) := by
  rw [s6vBernoulliMeasure_def]; infer_instance

@[simp]
theorem s6vBernoulliMeasure_zero : s6vBernoulliMeasure 0 = Measure.dirac false := by
  have hu : (⟨(clampUnitProb 0 : ℝ), clampUnitProb_coe_mem_Icc 0⟩ : unitInterval) = 0 := by
    ext; simp
  rw [s6vBernoulliMeasure_def, hu, bernoulliMeasure_zero]

@[simp]
theorem s6vBernoulliMeasure_one : s6vBernoulliMeasure 1 = Measure.dirac true := by
  have hu : (⟨(clampUnitProb 1 : ℝ), clampUnitProb_coe_mem_Icc 1⟩ : unitInterval) = 1 := by
    ext; simp
  rw [s6vBernoulliMeasure_def, hu, bernoulliMeasure_one]

/-- Real singleton probability under `s6vBernoulliMeasure p` in terms of `clampUnitProb p`. -/
theorem s6vBernoulliMeasure_real_singleton_clamp (p : ℝ) (c : Bool) :
    (s6vBernoulliMeasure p).real {c} =
      if c then (clampUnitProb p : ℝ) else 1 - (clampUnitProb p : ℝ) := by
  rw [s6vBernoulliMeasure_def]
  cases c <;> simp

@[simp]
theorem s6vBernoulliMeasure_real_singleton {p : ℝ} (hp : p ∈ Set.Icc 0 1) (c : Bool) :
    (s6vBernoulliMeasure p).real {c} = if c then p else 1 - p := by
  rw [s6vBernoulliMeasure_real_singleton_clamp, clampUnitProb_coe_of_mem_Icc hp]

/-- Single-site product coin measure on `Bool × Bool` with independent `b₁`-coin parameter `p₁`
and `b₂`-coin parameter `p₂`. -/
noncomputable def s6vSiteMeasure (p₁ p₂ : ℝ) : Measure (Bool × Bool) :=
  (s6vBernoulliMeasure p₁).prod (s6vBernoulliMeasure p₂)

/-- Definitional expansion of `s6vSiteMeasure`. -/
theorem s6vSiteMeasure_def (p₁ p₂ : ℝ) :
    s6vSiteMeasure p₁ p₂ = (s6vBernoulliMeasure p₁).prod (s6vBernoulliMeasure p₂) := by rfl

/-- `s6vSiteMeasure p₁ p₂` is unconditionally a probability measure for all `p₁, p₂ : ℝ`. -/
instance instIsProbabilityMeasureS6vSiteMeasure (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (s6vSiteMeasure p₁ p₂) := by
  rw [s6vSiteMeasure_def]; infer_instance

/-- Under `s6vSiteMeasure p₁ p₂`, the two Boolean coin coordinates `Prod.fst` and `Prod.snd` are
independent. -/
theorem indepFun_fst_snd_s6vSiteMeasure (p₁ p₂ : ℝ) :
    IndepFun Prod.fst Prod.snd (s6vSiteMeasure p₁ p₂) := by
  rw [s6vSiteMeasure_def]
  exact indepFun_prod measurable_id measurable_id

@[simp]
theorem map_fst_s6vSiteMeasure (p₁ p₂ : ℝ) :
    (s6vSiteMeasure p₁ p₂).map Prod.fst = s6vBernoulliMeasure p₁ := by
  rw [s6vSiteMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

@[simp]
theorem map_snd_s6vSiteMeasure (p₁ p₂ : ℝ) :
    (s6vSiteMeasure p₁ p₂).map Prod.snd = s6vBernoulliMeasure p₂ := by
  rw [s6vSiteMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Real singleton mass of `(c₁, c₂)` under `s6vSiteMeasure p₁ p₂` for arbitrary `p₁, p₂ : ℝ`. -/
theorem s6vSiteMeasure_real_singleton_clamp (p₁ p₂ : ℝ) (c₁ c₂ : Bool) :
    (s6vSiteMeasure p₁ p₂).real {(c₁, c₂)} =
      (if c₁ then (clampUnitProb p₁ : ℝ) else 1 - (clampUnitProb p₁ : ℝ)) *
        (if c₂ then (clampUnitProb p₂ : ℝ) else 1 - (clampUnitProb p₂ : ℝ)) := by
  have hsing : ({(c₁, c₂)} : Set (Bool × Bool)) = ({c₁} : Set Bool) ×ˢ ({c₂} : Set Bool) := by
    ext ⟨a, b⟩; simp
  rw [s6vSiteMeasure_def, hsing, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, s6vBernoulliMeasure_real_singleton_clamp,
    s6vBernoulliMeasure_real_singleton_clamp]

@[simp]
theorem s6vSiteMeasure_real_singleton {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1)
    (hp₂ : p₂ ∈ Set.Icc 0 1) (c₁ c₂ : Bool) :
    (s6vSiteMeasure p₁ p₂).real {(c₁, c₂)} =
      (if c₁ then p₁ else 1 - p₁) * (if c₂ then p₂ else 1 - p₂) := by
  rw [s6vSiteMeasure_real_singleton_clamp, clampUnitProb_coe_of_mem_Icc hp₁,
    clampUnitProb_coe_of_mem_Icc hp₂]

@[simp]
theorem s6vSiteMeasure_real_fst_eq_true {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (p₂ : ℝ) :
    (s6vSiteMeasure p₁ p₂).real {c | c.1 = true} = p₁ := by
  have hpre : {c : Bool × Bool | c.1 = true} = Prod.fst ⁻¹' ({true} : Set Bool) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton true),
    map_fst_s6vSiteMeasure, ← measureReal_def, s6vBernoulliMeasure_real_singleton hp₁ true]
  simp

@[simp]
theorem s6vSiteMeasure_real_fst_eq_false {p₁ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (p₂ : ℝ) :
    (s6vSiteMeasure p₁ p₂).real {c | c.1 = false} = 1 - p₁ := by
  have hpre : {c : Bool × Bool | c.1 = false} = Prod.fst ⁻¹' ({false} : Set Bool) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton false),
    map_fst_s6vSiteMeasure, ← measureReal_def, s6vBernoulliMeasure_real_singleton hp₁ false]
  simp

@[simp]
theorem s6vSiteMeasure_real_snd_eq_true (p₁ : ℝ) {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Icc 0 1) :
    (s6vSiteMeasure p₁ p₂).real {c | c.2 = true} = p₂ := by
  have hpre : {c : Bool × Bool | c.2 = true} = Prod.snd ⁻¹' ({true} : Set Bool) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd (measurableSet_singleton true),
    map_snd_s6vSiteMeasure, ← measureReal_def, s6vBernoulliMeasure_real_singleton hp₂ true]
  simp

@[simp]
theorem s6vSiteMeasure_real_snd_eq_false (p₁ : ℝ) {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Icc 0 1) :
    (s6vSiteMeasure p₁ p₂).real {c | c.2 = false} = 1 - p₂ := by
  have hpre : {c : Bool × Bool | c.2 = false} = Prod.snd ⁻¹' ({false} : Set Bool) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd (measurableSet_singleton false),
    map_snd_s6vSiteMeasure, ← measureReal_def, s6vBernoulliMeasure_real_singleton hp₂ false]
  simp

/-- Finite-sum expansion of `(s6vSiteMeasure p₁ p₂).real` over the four outcomes in
`Bool × Bool`. -/
theorem s6vSiteMeasure_real_apply_pred (p₁ p₂ : ℝ) (P : Bool × Bool → Prop)
    [DecidablePred P] :
    (s6vSiteMeasure p₁ p₂).real {c | P c} =
      ∑ c : Bool × Bool, if P c then (s6vSiteMeasure p₁ p₂).real {c} else 0 := by
  have hset : {c : Bool × Bool | P c} = ↑(Finset.univ.filter P) := by
    ext c; simp
  rw [hset, measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun c _ ↦ measure_ne_top _ _), Finset.sum_filter]
  simp [measureReal_def]

/-- Almost surely under `s6vSiteMeasure p₁ 1`, the second coin equals `true`. -/
theorem s6vSiteMeasure_ae_snd_eq_true (p₁ : ℝ) :
    ∀ᵐ c ∂s6vSiteMeasure p₁ 1, c.2 = true := by
  have hpre : {c : Bool × Bool | c.2 ≠ true} = Prod.snd ⁻¹' ({false} : Set Bool) := by
    ext ⟨a, b⟩; cases b <;> simp
  rw [ae_iff, show {c : Bool × Bool | ¬c.2 = true} = {c | c.2 ≠ true} from rfl, hpre,
    ← Measure.map_apply measurable_snd (measurableSet_singleton false), map_snd_s6vSiteMeasure,
    s6vBernoulliMeasure_one]
  simp

/-- Almost surely under `s6vSiteMeasure p₁ 0`, the second coin equals `false`. -/
theorem s6vSiteMeasure_ae_snd_eq_false (p₁ : ℝ) :
    ∀ᵐ c ∂s6vSiteMeasure p₁ 0, c.2 = false := by
  have hpre : {c : Bool × Bool | c.2 ≠ false} = Prod.snd ⁻¹' ({true} : Set Bool) := by
    ext ⟨a, b⟩; cases b <;> simp
  rw [ae_iff, show {c : Bool × Bool | ¬c.2 = false} = {c | c.2 ≠ false} from rfl, hpre,
    ← Measure.map_apply measurable_snd (measurableSet_singleton true), map_snd_s6vSiteMeasure,
    s6vBernoulliMeasure_zero]
  simp

end SiteMeasure

/-! ### 3. Full Quadrant Product Measure and Lattice Shift Invariance -/

section QuadrantMeasure

/-- Full-quadrant inhomogeneous S6V/CS6V product probability measure on `S6VCoinEnv` with parameter
fields `b₁ b₂ : ℕ → ℕ → ℝ`. -/
noncomputable def s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) : Measure S6VCoinEnv :=
  Measure.infinitePi (fun p : ℕ × ℕ ↦ s6vSiteMeasure (b₁ p.1 p.2) (b₂ p.1 p.2))

/-- Definitional expansion of `s6vMeasure`. -/
theorem s6vMeasure_def (b₁ b₂ : ℕ → ℕ → ℝ) :
    s6vMeasure b₁ b₂ =
      Measure.infinitePi (fun p : ℕ × ℕ ↦ s6vSiteMeasure (b₁ p.1 p.2) (b₂ p.1 p.2)) := by rfl

/-- `s6vMeasure b₁ b₂` is a probability measure for arbitrary `b₁ b₂ : ℕ → ℕ → ℝ`. -/
instance instIsProbabilityMeasureS6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) :
    IsProbabilityMeasure (s6vMeasure b₁ b₂) := by
  rw [s6vMeasure_def]; infer_instance

/-- Coordinate evaluation at `p : ℕ × ℕ` is measure-preserving from `s6vMeasure b₁ b₂` to
`s6vSiteMeasure (b₁ p.1 p.2) (b₂ p.1 p.2)`. -/
theorem measurePreserving_eval_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    MeasurePreserving (fun ω : S6VCoinEnv ↦ ω p) (s6vMeasure b₁ b₂)
      (s6vSiteMeasure (b₁ p.1 p.2) (b₂ p.1 p.2)) := by
  rw [s6vMeasure_def]
  exact measurePreserving_eval_infinitePi _ p

@[simp]
theorem map_eval_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    (s6vMeasure b₁ b₂).map (fun ω ↦ ω p) = s6vSiteMeasure (b₁ p.1 p.2) (b₂ p.1 p.2) :=
  (measurePreserving_eval_s6vMeasure b₁ b₂ p).map_eq

/-- Under `s6vMeasure b₁ b₂`, the site coin pairs `ω ↦ ω p` (`p : ℕ × ℕ`) are mutually
independent. -/
theorem iIndepFun_eval_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) :
    iIndepFun (fun (p : ℕ × ℕ) (ω : S6VCoinEnv) ↦ ω p) (s6vMeasure b₁ b₂) := by
  rw [s6vMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Restrictions of `ω : S6VCoinEnv` to disjoint sets of lattice sites are independent under
`s6vMeasure b₁ b₂`. -/
theorem indepFun_domRestrict_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) {S T : Set (ℕ × ℕ)}
    (hST : Disjoint S T) :
    IndepFun (fun ω : S6VCoinEnv ↦ S.domRestrict ω)
      (fun ω : S6VCoinEnv ↦ T.domRestrict ω) (s6vMeasure b₁ b₂) := by
  rw [s6vMeasure_def]
  exact TauCeti.Probability.indepFun_domRestrict_infinitePi _ hST

/-- Projecting `s6vMeasure b₁ b₂` onto any finite set of lattice sites `S : Finset (ℕ × ℕ)` yields
the finite product `Measure.pi` of the corresponding single-site coin measures. -/
@[simp]
theorem map_finsetRestrict_s6vMeasure (b₁ b₂ : ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ)) :
    Measure.map (fun (ω : S6VCoinEnv) (p : S) ↦ ω p.1) (s6vMeasure b₁ b₂) =
      Measure.pi (fun p : S ↦ s6vSiteMeasure (b₁ p.1.1 p.1.2) (b₂ p.1.1 p.1.2)) := by
  have hres : (fun (ω : S6VCoinEnv) (p : S) ↦ ω p.1) = S.restrict := rfl
  rw [s6vMeasure_def, hres]
  exact Measure.infinitePi_map_restrict _

/-- Pushing `s6vMeasure b₁ b₂` forward along the lattice shift `s6vShift dx dy` shifts both
parameter fields `b₁` and `b₂` by `(dx, dy)`. -/
@[simp]
theorem map_s6vShift_s6vMeasure (dx dy : ℕ) (b₁ b₂ : ℕ → ℕ → ℝ) :
    (s6vMeasure b₁ b₂).map (s6vShift dx dy) =
      s6vMeasure (fun i j ↦ b₁ (i + dx) (j + dy)) (fun i j ↦ b₂ (i + dx) (j + dy)) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + dx, p.2 + dy)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.add_right_cancel h.1) (Nat.add_right_cancel h.2)
  rw [s6vMeasure_def, s6vMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj hinj

/-- Lattice translation `s6vShift dx dy` is measure-preserving from `s6vMeasure b₁ b₂` to the
`(dx, dy)`-shifted quadrant product measure. -/
theorem measurePreserving_s6vShift (dx dy : ℕ) (b₁ b₂ : ℕ → ℕ → ℝ) :
    MeasurePreserving (s6vShift dx dy) (s6vMeasure b₁ b₂)
      (s6vMeasure (fun i j ↦ b₁ (i + dx) (j + dy)) (fun i j ↦ b₂ (i + dx) (j + dy))) :=
  ⟨measurable_s6vShift dx dy, map_s6vShift_s6vMeasure dx dy b₁ b₂⟩

/-- When `b₂` is identically `1`, almost surely under `s6vMeasure b₁ (fun _ _ ↦ 1)` every site's
second coin equals `true`. -/
theorem ae_snd_eq_true_s6vMeasure_const_one (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 1), ∀ i j, (ω (i, j)).2 = true := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval_s6vMeasure b₁ (fun _ _ ↦ 1) (i, j)).quasiMeasurePreserving.ae
    (s6vSiteMeasure_ae_snd_eq_true (b₁ i j))

/-- When `b₂` is identically `0`, almost surely under `s6vMeasure b₁ (fun _ _ ↦ 0)` every site's
second coin equals `false`, regardless of `b₁`. -/
theorem ae_snd_eq_false_s6vMeasure_const_zero (b₁ : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂s6vMeasure b₁ (fun _ _ ↦ 0), ∀ i j, (ω (i, j)).2 = false := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval_s6vMeasure b₁ (fun _ _ ↦ 0) (i, j)).quasiMeasurePreserving.ae
    (s6vSiteMeasure_ae_snd_eq_false (b₁ i j))

end QuadrantMeasure

/-! ### 4. Admissible Weight Fields and Bi-Periodic Weight Fields -/

section WeightPredicates

/-- Predicate asserting that both inhomogeneous weight fields `b₁` and `b₂` take values in
`[0, 1]` at every lattice site. -/
def IsS6VWeightField (b₁ b₂ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, b₁ i j ∈ Set.Icc 0 1 ∧ b₂ i j ∈ Set.Icc 0 1

/-- Definitional expansion of `IsS6VWeightField`. -/
theorem isS6VWeightField_def (b₁ b₂ : ℕ → ℕ → ℝ) :
    IsS6VWeightField b₁ b₂ = (∀ i j, b₁ i j ∈ Set.Icc 0 1 ∧ b₂ i j ∈ Set.Icc 0 1) := by rfl

@[grind =]
theorem isS6VWeightField_iff {b₁ b₂ : ℕ → ℕ → ℝ} :
    IsS6VWeightField b₁ b₂ ↔ ∀ i j, b₁ i j ∈ Set.Icc 0 1 ∧ b₂ i j ∈ Set.Icc 0 1 := Iff.rfl

theorem IsS6VWeightField.mem_Icc_left {b₁ b₂ : ℕ → ℕ → ℝ} (h : IsS6VWeightField b₁ b₂)
    (i j : ℕ) : b₁ i j ∈ Set.Icc 0 1 :=
  (h i j).1

theorem IsS6VWeightField.mem_Icc_right {b₁ b₂ : ℕ → ℕ → ℝ} (h : IsS6VWeightField b₁ b₂)
    (i j : ℕ) : b₂ i j ∈ Set.Icc 0 1 :=
  (h i j).2

/-- Shifting `[0, 1]`-valued weight fields by `(dx, dy)` preserves `IsS6VWeightField`. -/
theorem IsS6VWeightField.shift {b₁ b₂ : ℕ → ℕ → ℝ} (h : IsS6VWeightField b₁ b₂) (dx dy : ℕ) :
    IsS6VWeightField (fun i j ↦ b₁ (i + dx) (j + dy)) (fun i j ↦ b₂ (i + dx) (j + dy)) :=
  fun i j ↦ h (i + dx) (j + dy)

/-- Constant weight fields satisfy `IsS6VWeightField` iff both constants lie in `[0, 1]`. -/
theorem isS6VWeightField_const {p₁ p₂ : ℝ} :
    IsS6VWeightField (fun _ _ ↦ p₁) (fun _ _ ↦ p₂) ↔ p₁ ∈ Set.Icc 0 1 ∧ p₂ ∈ Set.Icc 0 1 :=
  ⟨fun h ↦ h 0 0, fun h _ _ ↦ h⟩

/-- Predicate asserting that `(b₁, b₂)` are bi-periodic with positive periods `I ≥ 1` horizontally
and `J ≥ 1` vertically. -/
def IsPeriodicS6VWeights (I J : ℕ) (b₁ b₂ : ℕ → ℕ → ℝ) : Prop :=
  1 ≤ I ∧ 1 ≤ J ∧
    (∀ i j, b₁ (i + I) j = b₁ i j ∧ b₁ i (j + J) = b₁ i j) ∧
    (∀ i j, b₂ (i + I) j = b₂ i j ∧ b₂ i (j + J) = b₂ i j)

/-- Definitional expansion of `IsPeriodicS6VWeights`. -/
theorem isPeriodicS6VWeights_def (I J : ℕ) (b₁ b₂ : ℕ → ℕ → ℝ) :
    IsPeriodicS6VWeights I J b₁ b₂ =
      (1 ≤ I ∧ 1 ≤ J ∧
        (∀ i j, b₁ (i + I) j = b₁ i j ∧ b₁ i (j + J) = b₁ i j) ∧
        (∀ i j, b₂ (i + I) j = b₂ i j ∧ b₂ i (j + J) = b₂ i j)) := by rfl

@[grind =]
theorem isPeriodicS6VWeights_iff {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ} :
    IsPeriodicS6VWeights I J b₁ b₂ ↔
      1 ≤ I ∧ 1 ≤ J ∧
        (∀ i j, b₁ (i + I) j = b₁ i j ∧ b₁ i (j + J) = b₁ i j) ∧
        (∀ i j, b₂ (i + I) j = b₂ i j ∧ b₂ i (j + J) = b₂ i j) := Iff.rfl

theorem IsPeriodicS6VWeights.one_le_left {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) : 1 ≤ I := h.1

theorem IsPeriodicS6VWeights.one_le_right {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) : 1 ≤ J := h.2.1

/-- Under `IsPeriodicS6VWeights I J b₁ b₂`, `b₁` is invariant under arbitrary integer multiples
`(k * I, m * J)` of the fundamental periods. -/
theorem IsPeriodicS6VWeights.add_mul_left {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) (k m i j : ℕ) :
    b₁ (i + k * I) (j + m * J) = b₁ i j := by
  induction k with
  | zero =>
    simp only [zero_mul, add_zero]
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, ← Nat.add_assoc, (h.2.2.1 i (j + m * J)).2, ihm]
  | succ k ihk =>
    rw [Nat.succ_mul, ← Nat.add_assoc, (h.2.2.1 (i + k * I) (j + m * J)).1, ihk]

/-- Under `IsPeriodicS6VWeights I J b₁ b₂`, `b₂` is invariant under arbitrary integer multiples
`(k * I, m * J)` of the fundamental periods. -/
theorem IsPeriodicS6VWeights.add_mul_right {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) (k m i j : ℕ) :
    b₂ (i + k * I) (j + m * J) = b₂ i j := by
  induction k with
  | zero =>
    simp only [zero_mul, add_zero]
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, ← Nat.add_assoc, (h.2.2.2 i (j + m * J)).2, ihm]
  | succ k ihk =>
    rw [Nat.succ_mul, ← Nat.add_assoc, (h.2.2.2 (i + k * I) (j + m * J)).1, ihk]

/-- Under `IsPeriodicS6VWeights I J b₁ b₂`, shifting the weight fields by `(k * I, m * J)` leaves
the quadrant product measure `s6vMeasure` unchanged. -/
theorem IsPeriodicS6VWeights.s6vMeasure_shift_eq {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) (k m : ℕ) :
    s6vMeasure (fun i j ↦ b₁ (i + k * I) (j + m * J))
      (fun i j ↦ b₂ (i + k * I) (j + m * J)) = s6vMeasure b₁ b₂ := by
  congr 1 <;> ext i j
  · exact h.add_mul_left k m i j
  · exact h.add_mul_right k m i j

/-- Under `IsPeriodicS6VWeights I J b₁ b₂`, the period-multiple shift `s6vShift (k * I) (m * J)`
preserves `s6vMeasure b₁ b₂`. -/
theorem IsPeriodicS6VWeights.measurePreserving_s6vShift {I J : ℕ} {b₁ b₂ : ℕ → ℕ → ℝ}
    (h : IsPeriodicS6VWeights I J b₁ b₂) (k m : ℕ) :
    MeasurePreserving (s6vShift (k * I) (m * J)) (s6vMeasure b₁ b₂) (s6vMeasure b₁ b₂) := by
  simpa [h.s6vMeasure_shift_eq k m] using
    PaperLib.ProbabilityTheory.measurePreserving_s6vShift (k * I) (m * J) b₁ b₂

/-- Constant weight fields are `(I, J)`-bi-periodic for any `1 ≤ I` and `1 ≤ J`. -/
theorem isPeriodicS6VWeights_const {I J : ℕ} (hI : 1 ≤ I) (hJ : 1 ≤ J) (p₁ p₂ : ℝ) :
    IsPeriodicS6VWeights I J (fun _ _ ↦ p₁) (fun _ _ ↦ p₂) :=
  ⟨hI, hJ, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Nontrivial positive witness exhibiting genuinely inhomogeneous `(2, 3)`-bi-periodic `[0, 1]`
weight fields on `ℕ → ℕ → ℝ`. -/
theorem exists_isS6VWeightField_and_isPeriodicS6VWeights :
    ∃ b₁ b₂ : ℕ → ℕ → ℝ,
      IsS6VWeightField b₁ b₂ ∧ IsPeriodicS6VWeights 2 3 b₁ b₂ ∧ b₁ 0 0 ≠ b₁ 1 0 := by
  refine ⟨fun i _ ↦ if i % 2 = 0 then (1 / 4 : ℝ) else 3 / 4,
    fun _ j ↦ if j % 3 = 0 then (1 / 3 : ℝ) else 2 / 3, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    constructor <;> split_ifs <;> constructor <;> norm_num
  · refine ⟨by omega, by omega, fun i j ↦ ⟨?_, rfl⟩, fun i j ↦ ⟨rfl, ?_⟩⟩
    · simp [Nat.add_mod_right]
    · simp [Nat.add_mod_right]
  · norm_num

/-- Nontrivial negative witness exhibiting weight fields on `ℕ → ℕ → ℝ` outside `[0, 1]`. -/
theorem exists_not_isS6VWeightField :
    ∃ b₁ b₂ : ℕ → ℕ → ℝ, ¬ IsS6VWeightField b₁ b₂ := by
  refine ⟨fun _ _ ↦ 2, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have h0 := (h 0 0).1.2
  norm_num at h0

/-- Nontrivial sharpness witness exhibiting an admissible `[0, 1]`-valued weight field that fails
`IsPeriodicS6VWeights I J` for all periods `I, J : ℕ`. -/
theorem exists_isS6VWeightField_not_isPeriodicS6VWeights :
    ∃ b₁ b₂ : ℕ → ℕ → ℝ,
      IsS6VWeightField b₁ b₂ ∧ ∀ I J : ℕ, ¬ IsPeriodicS6VWeights I J b₁ b₂ := by
  refine ⟨fun i _ ↦ 1 / ((i : ℝ) + 2), fun _ _ ↦ 1 / 2, ?_, ?_⟩
  · intro i j
    refine ⟨⟨by positivity, ?_⟩, by constructor <;> norm_num⟩
    have hge : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_le_one_of_le₀ hge (by positivity)
  · intro I J hper
    have hI : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hper.1
    have heq := (hper.2.2.1 0 0).1
    simp only [zero_add, Nat.cast_zero] at heq
    have hlt : (2 : ℝ) < (I : ℝ) + 2 := by linarith
    have hne : (1 : ℝ) / ((I : ℝ) + 2) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hlt
    linarith

end WeightPredicates

/-! ### 5. Deterministic Single-Vertex Rules and Six-Vertex Transition Weights -/

section SingleVertexRules

/-- Deterministic single-vertex update `(iv, ih) ↦ (ov, oh)` for the complemented S6V (CS6V)
model given coin pair `c = (c₁, c₂) : Bool × Bool`, bottom vertical input `iv`, and left horizontal
input `ih`, producing top vertical output `ov` and right horizontal output `oh`. -/
def cs6vVertexStep (c : Bool × Bool) (iv ih : Bool) : Bool × Bool :=
  match iv, ih with
  | true, false => (true, false)
  | false, true => (false, true)
  | true, true => if c.1 then (true, true) else (false, false)
  | false, false => if c.2 then (false, false) else (true, true)

/-- Definitional expansion of `cs6vVertexStep`. -/
theorem cs6vVertexStep_def (c : Bool × Bool) (iv ih : Bool) :
    cs6vVertexStep c iv ih =
      match iv, ih with
      | true, false => (true, false)
      | false, true => (false, true)
      | true, true => if c.1 then (true, true) else (false, false)
      | false, false => if c.2 then (false, false) else (true, true) := by rfl

@[simp, grind =]
theorem cs6vVertexStep_true_false (c : Bool × Bool) :
    cs6vVertexStep c true false = (true, false) := by rfl

@[simp, grind =]
theorem cs6vVertexStep_false_true (c : Bool × Bool) :
    cs6vVertexStep c false true = (false, true) := by rfl

@[simp, grind =]
theorem cs6vVertexStep_true_true (c : Bool × Bool) :
    cs6vVertexStep c true true = if c.1 then (true, true) else (false, false) := by rfl

@[simp, grind =]
theorem cs6vVertexStep_false_false (c : Bool × Bool) :
    cs6vVertexStep c false false = if c.2 then (false, false) else (true, true) := by rfl

/-- Deterministic single-vertex update `(sv, sh) ↦ (ov, oh)` for the S6V model given coin pair
`c = (c₁, c₂) : Bool × Bool`, south vertical input `sv`, and west horizontal input `sh`, producing
north vertical output `ov` and east horizontal output `oh`. -/
def s6vVertexStep (c : Bool × Bool) (sv sh : Bool) : Bool × Bool :=
  match sv, sh with
  | true, true => (true, true)
  | false, false => (false, false)
  | true, false => if c.1 then (true, false) else (false, true)
  | false, true => if c.2 then (false, true) else (true, false)

/-- Definitional expansion of `s6vVertexStep`. -/
theorem s6vVertexStep_def (c : Bool × Bool) (sv sh : Bool) :
    s6vVertexStep c sv sh =
      match sv, sh with
      | true, true => (true, true)
      | false, false => (false, false)
      | true, false => if c.1 then (true, false) else (false, true)
      | false, true => if c.2 then (false, true) else (true, false) := by rfl

@[simp, grind =]
theorem s6vVertexStep_true_true (c : Bool × Bool) :
    s6vVertexStep c true true = (true, true) := by rfl

@[simp, grind =]
theorem s6vVertexStep_false_false (c : Bool × Bool) :
    s6vVertexStep c false false = (false, false) := by rfl

@[simp, grind =]
theorem s6vVertexStep_true_false (c : Bool × Bool) :
    s6vVertexStep c true false = if c.1 then (true, false) else (false, true) := by rfl

@[simp, grind =]
theorem s6vVertexStep_false_true (c : Bool × Bool) :
    s6vVertexStep c false true = if c.2 then (false, true) else (true, false) := by rfl

/-- Horizontal complementation conjugates `s6vVertexStep` into `cs6vVertexStep` on every coin pair
and input configuration. -/
@[simp, grind =]
theorem cs6vVertexStep_not_right (c : Bool × Bool) (sv sh : Bool) :
    cs6vVertexStep c sv (!sh) = ((s6vVertexStep c sv sh).1, !(s6vVertexStep c sv sh).2) := by
  cases c with
  | mk c₁ c₂ => cases c₁ <;> cases c₂ <;> cases sv <;> cases sh <;> rfl

/-- Horizontal complementation conjugates `cs6vVertexStep` into `s6vVertexStep` on every coin pair
and input configuration. -/
@[simp, grind =]
theorem s6vVertexStep_not_right (c : Bool × Bool) (iv ih : Bool) :
    s6vVertexStep c iv (!ih) = ((cs6vVertexStep c iv ih).1, !(cs6vVertexStep c iv ih).2) := by
  cases c with
  | mk c₁ c₂ => cases c₁ <;> cases c₂ <;> cases iv <;> cases ih <;> rfl

/-- Single-vertex upright path conservation for `s6vVertexStep`: the number of exiting lines equals
the number of entering lines. -/
theorem s6vVertexStep_toNat_add (c : Bool × Bool) (sv sh : Bool) :
    (s6vVertexStep c sv sh).1.toNat + (s6vVertexStep c sv sh).2.toNat =
      sv.toNat + sh.toNat := by
  cases c with
  | mk c₁ c₂ => cases c₁ <;> cases c₂ <;> cases sv <;> cases sh <;> rfl

/-- Destructured single-vertex path conservation for `s6vVertexStep`. -/
theorem s6vVertexStep_conservation {c : Bool × Bool} {sv sh ov oh : Bool}
    (h : s6vVertexStep c sv sh = (ov, oh)) :
    ov.toNat + oh.toNat = sv.toNat + sh.toNat := by
  have hsum := s6vVertexStep_toNat_add c sv sh
  rw [h] at hsum
  exact hsum

/-- Single-vertex downright level-line conservation for `cs6vVertexStep`: top vertical output plus
left horizontal input equals bottom vertical input plus right horizontal output. -/
theorem cs6vVertexStep_toNat_add (c : Bool × Bool) (iv ih : Bool) :
    (cs6vVertexStep c iv ih).1.toNat + ih.toNat =
      iv.toNat + (cs6vVertexStep c iv ih).2.toNat := by
  cases c with
  | mk c₁ c₂ => cases c₁ <;> cases c₂ <;> cases iv <;> cases ih <;> rfl

/-- Destructured single-vertex conservation for `cs6vVertexStep`. -/
theorem cs6vVertexStep_conservation {c : Bool × Bool} {iv ih ov oh : Bool}
    (h : cs6vVertexStep c iv ih = (ov, oh)) :
    ov.toNat + ih.toNat = iv.toNat + oh.toNat := by
  have hsum := cs6vVertexStep_toNat_add c iv ih
  rw [h] at hsum
  exact hsum

/-- Single-vertex transition weight `(sv, sh) ↦ (ov, oh)` of the S6V model with parameters
`(p₁, p₂)`. -/
def s6vVertexWeight (p₁ p₂ : ℝ) (sv sh ov oh : Bool) : ℝ :=
  match sv, sh, ov, oh with
  | true, true, true, true => 1
  | false, false, false, false => 1
  | true, false, true, false => p₁
  | true, false, false, true => 1 - p₁
  | false, true, false, true => p₂
  | false, true, true, false => 1 - p₂
  | _, _, _, _ => 0

/-- Definitional expansion of `s6vVertexWeight`. -/
theorem s6vVertexWeight_def (p₁ p₂ : ℝ) (sv sh ov oh : Bool) :
    s6vVertexWeight p₁ p₂ sv sh ov oh =
      match sv, sh, ov, oh with
      | true, true, true, true => 1
      | false, false, false, false => 1
      | true, false, true, false => p₁
      | true, false, false, true => 1 - p₁
      | false, true, false, true => p₂
      | false, true, true, false => 1 - p₂
      | _, _, _, _ => 0 := by rfl

@[simp, grind =]
theorem s6vVertexWeight_true_true_true_true (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ true true true true = 1 := by rfl

@[simp, grind =]
theorem s6vVertexWeight_false_false_false_false (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ false false false false = 1 := by rfl

@[simp, grind =]
theorem s6vVertexWeight_true_false_true_false (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ true false true false = p₁ := by rfl

@[simp, grind =]
theorem s6vVertexWeight_true_false_false_true (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ true false false true = 1 - p₁ := by rfl

@[simp, grind =]
theorem s6vVertexWeight_false_true_false_true (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ false true false true = p₂ := by rfl

@[simp, grind =]
theorem s6vVertexWeight_false_true_true_false (p₁ p₂ : ℝ) :
    s6vVertexWeight p₁ p₂ false true true false = 1 - p₂ := by rfl

/-- Single-vertex transition weight `L¹(iv, ih; ov, oh)` of the CS6V model with parameters
`(p₁, p₂)`. -/
def cs6vVertexWeight (p₁ p₂ : ℝ) (iv ih ov oh : Bool) : ℝ :=
  match iv, ih, ov, oh with
  | true, false, true, false => 1
  | false, true, false, true => 1
  | true, true, true, true => p₁
  | true, true, false, false => 1 - p₁
  | false, false, false, false => p₂
  | false, false, true, true => 1 - p₂
  | _, _, _, _ => 0

/-- Definitional expansion of `cs6vVertexWeight`. -/
theorem cs6vVertexWeight_def (p₁ p₂ : ℝ) (iv ih ov oh : Bool) :
    cs6vVertexWeight p₁ p₂ iv ih ov oh =
      match iv, ih, ov, oh with
      | true, false, true, false => 1
      | false, true, false, true => 1
      | true, true, true, true => p₁
      | true, true, false, false => 1 - p₁
      | false, false, false, false => p₂
      | false, false, true, true => 1 - p₂
      | _, _, _, _ => 0 := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_true_false_true_false (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ true false true false = 1 := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_false_true_false_true (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ false true false true = 1 := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_true_true_true_true (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ true true true true = p₁ := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_true_true_false_false (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ true true false false = 1 - p₁ := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_false_false_false_false (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ false false false false = p₂ := by rfl

@[simp, grind =]
theorem cs6vVertexWeight_false_false_true_true (p₁ p₂ : ℝ) :
    cs6vVertexWeight p₁ p₂ false false true true = 1 - p₂ := by rfl

/-- Horizontal complementation identifies the CS6V and S6V transition weights. -/
theorem cs6vVertexWeight_not_horiz (p₁ p₂ : ℝ) (sv sh ov oh : Bool) :
    cs6vVertexWeight p₁ p₂ sv (!sh) ov (!oh) = s6vVertexWeight p₁ p₂ sv sh ov oh := by
  cases sv <;> cases sh <;> cases ov <;> cases oh <;> rfl

/-- For fixed inputs `(sv, sh)`, the S6V transition weights over all four output pairs sum to
`1`. -/
@[simp]
theorem sum_s6vVertexWeight (p₁ p₂ : ℝ) (sv sh : Bool) :
    (∑ o : Bool × Bool, s6vVertexWeight p₁ p₂ sv sh o.1 o.2) = 1 := by
  rw [Fintype.sum_prod_type]
  cases sv <;> cases sh <;> simp [s6vVertexWeight_def]

/-- For fixed inputs `(iv, ih)`, the CS6V transition weights over all four output pairs sum to
`1`. -/
@[simp]
theorem sum_cs6vVertexWeight (p₁ p₂ : ℝ) (iv ih : Bool) :
    (∑ o : Bool × Bool, cs6vVertexWeight p₁ p₂ iv ih o.1 o.2) = 1 := by
  rw [Fintype.sum_prod_type]
  cases iv <;> cases ih <;> simp [cs6vVertexWeight_def]

/-- When `p₁, p₂ ∈ [0, 1]`, every S6V transition weight is nonnegative. -/
theorem s6vVertexWeight_nonneg {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1)
    (sv sh ov oh : Bool) : 0 ≤ s6vVertexWeight p₁ p₂ sv sh ov oh := by
  cases sv <;> cases sh <;> cases ov <;> cases oh <;>
    simp [s6vVertexWeight_def, hp₁.1, hp₂.1] <;> linarith [hp₁.2, hp₂.2]

/-- When `p₁, p₂ ∈ [0, 1]`, every CS6V transition weight is nonnegative. -/
theorem cs6vVertexWeight_nonneg {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1)
    (iv ih ov oh : Bool) : 0 ≤ cs6vVertexWeight p₁ p₂ iv ih ov oh := by
  cases iv <;> cases ih <;> cases ov <;> cases oh <;>
    simp [cs6vVertexWeight_def, hp₁.1, hp₂.1] <;> linarith [hp₁.2, hp₂.2]

/-- Under `s6vSiteMeasure p₁ p₂` with `p₁, p₂ ∈ [0, 1]`, `s6vVertexStep · sv sh` transitions to
`(ov, oh)` with exact probability `s6vVertexWeight p₁ p₂ sv sh ov oh`. -/
@[simp]
theorem s6vSiteMeasure_real_s6vVertexStep_eq {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1)
    (hp₂ : p₂ ∈ Set.Icc 0 1) (sv sh ov oh : Bool) :
    (s6vSiteMeasure p₁ p₂).real {c | s6vVertexStep c sv sh = (ov, oh)} =
      s6vVertexWeight p₁ p₂ sv sh ov oh := by
  rw [s6vSiteMeasure_real_apply_pred, Fintype.sum_prod_type]
  cases sv <;> cases sh <;> cases ov <;> cases oh <;>
    simp [hp₁, hp₂, s6vVertexStep_def, s6vVertexWeight_def] <;> ring

/-- Under `s6vSiteMeasure p₁ p₂` with `p₁, p₂ ∈ [0, 1]`, `cs6vVertexStep · iv ih` transitions to
`(ov, oh)` with exact probability `cs6vVertexWeight p₁ p₂ iv ih ov oh`. -/
@[simp]
theorem s6vSiteMeasure_real_cs6vVertexStep_eq {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1)
    (hp₂ : p₂ ∈ Set.Icc 0 1) (iv ih ov oh : Bool) :
    (s6vSiteMeasure p₁ p₂).real {c | cs6vVertexStep c iv ih = (ov, oh)} =
      cs6vVertexWeight p₁ p₂ iv ih ov oh := by
  rw [s6vSiteMeasure_real_apply_pred, Fintype.sum_prod_type]
  cases iv <;> cases ih <;> cases ov <;> cases oh <;>
    simp [hp₁, hp₂, cs6vVertexStep_def, cs6vVertexWeight_def] <;> ring

end SingleVertexRules

end PaperLib.ProbabilityTheory
