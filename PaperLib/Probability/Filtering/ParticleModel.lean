module

public import PaperLib.Probability.Filtering.FeynmanKacSemigroup
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Sequential Multinomial Feynman–Kac Particle Trajectory Model and Genealogical Laws

This module constructs the canonical sequential trajectory probability space and Ionescu–Tulcea
probability law for an $S$-particle multinomial Feynman–Kac particle system over measurable state
spaces $(E_t)_{t \in \mathbb{N}}$ under standard Lean axioms, together with its empirical
prediction measures, Boltzmann–Gibbs updated measures, sequential and generation filtrations, and
conditional parent-selection and transition expectations.

## Main declarations

- `ProbabilityTheory.FeynmanKacParticleSpace`: canonical sequential trajectory space for an
  $S$-particle multinomial Feynman–Kac system.
- `ProbabilityTheory.feynmanKacParticle`, `ProbabilityTheory.feynmanKacParentIndex`: state
  $\xi_t^{(j)}(\omega) \in E_t$ and parent index $I_t^{(j)}(\omega) \in \mathrm{Fin}\,S$.
- `ProbabilityTheory.feynmanKacParticleLaw`,
  `ProbabilityTheory.isProbabilityMeasure_feynmanKacParticleLaw`: Ionescu–Tulcea trajectory law
  and probability-measure instance under `IsRegularFeynmanKac`.
- `ProbabilityTheory.feynmanKacParticleEmpirical`, `ProbabilityTheory.feynmanKacParticleWeighted`:
  prediction empirical measure $\eta_t^S$ and updated weighted measure $\widehat{\eta}_t^S =
  \Psi_{G_t}(\eta_t^S)$.
- `ProbabilityTheory.feynmanKacParticleFiltration`,
  `ProbabilityTheory.feynmanKacGenerationFiltration`: sequential step filtration and generation
  filtration.
- `ProbabilityTheory.condExp_indicator_feynmanKacParentIndex_ae_eq`,
  `ProbabilityTheory.condExp_feynmanKacParticle_succ_ae_eq`,
  `ProbabilityTheory.condExp_measureEval_feynmanKacParticleEmpirical_succ_ae_eq`: conditional
  genealogical parent-selection and one-step Feynman–Kac transition laws.
-/

public section

open Filter MeasureTheory Preorder Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators Topology

namespace ProbabilityTheory

section SequentialParticleModel

/-- Stepwise coordinate space of an $S$-particle sequential Feynman–Kac trajectory: for $S = 0$
every coordinate is `PUnit`, while for $S = k + 1$, index $0$ is `PUnit` and index $m + 1$ is
`Fin (k + 1) × E (m / (k + 1))`. -/
@[expose] def feynmanKacStepCoord (E : ℕ → Type*) : ℕ → ℕ → Type _
  | 0, _ => PUnit
  | _ + 1, 0 => PUnit
  | k + 1, m + 1 => Fin (k + 1) × E (m / (k + 1))

instance instMeasurableSpaceFeynmanKacStepCoord {E : ℕ → Type*}
    [∀ t, MeasurableSpace (E t)] : ∀ S n, MeasurableSpace (feynmanKacStepCoord E S n)
  | 0, _ => inferInstanceAs (MeasurableSpace PUnit)
  | _ + 1, 0 => inferInstanceAs (MeasurableSpace PUnit)
  | k + 1, m + 1 => inferInstanceAs (MeasurableSpace (Fin (k + 1) × E (m / (k + 1))))

/-- Canonical sequential trajectory probability space for an $S$-particle multinomial Feynman–Kac
system over $(E_t)_{t \in \mathbb{N}}$. -/
abbrev FeynmanKacParticleSpace (E : ℕ → Type*) (S : ℕ) : Type _ :=
  ∀ n : ℕ, feynmanKacStepCoord E S n

/-- Division identity `(t * S + j.1) / S = t` for `j : Fin S`. -/
lemma feynmanKacStep_div (S t : ℕ) (j : Fin S) :
    (t * S + j.1) / S = t := by
  have hS : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
  rw [mul_comm t S, Nat.mul_add_div hS, Nat.div_eq_of_lt j.2, add_zero]

private lemma cast_measurable {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)] {a b : ℕ} (h : a = b) :
    Measurable (cast (congrArg α h) : α a → α b) := by
  subst h; exact measurable_id

/-- State $\xi_t^{(j)}(\omega) \in E_t$ of particle $j \in \mathrm{Fin}\,S$ at generation $t$ in
`FeynmanKacParticleSpace E S`. -/
def feynmanKacParticle (E : ℕ → Type*) : ∀ (S t : ℕ) (_ : Fin S),
    FeynmanKacParticleSpace E S → E t
  | 0, _, j, _ => j.elim0
  | k + 1, t, j, ω =>
      cast (congrArg E (feynmanKacStep_div (k + 1) t j))
        (show Fin (k + 1) × E ((t * (k + 1) + j.1) / (k + 1)) from
          ω (t * (k + 1) + j.1 + 1)).2

/-- Definitional unfolding of `feynmanKacParticle` for $S = k + 1$. -/
lemma feynmanKacParticle_def (E : ℕ → Type*) (k t : ℕ) (j : Fin (k + 1))
    (ω : FeynmanKacParticleSpace E (k + 1)) :
    feynmanKacParticle E (k + 1) t j ω =
      cast (congrArg E (feynmanKacStep_div (k + 1) t j))
        (show Fin (k + 1) × E ((t * (k + 1) + j.1) / (k + 1)) from
          ω (t * (k + 1) + j.1 + 1)).2 := by
  rfl

/-- Parent index $I_t^{(j)}(\omega) \in \mathrm{Fin}\,S$ in generation $t$ selected by particle
$j \in \mathrm{Fin}\,S$ of generation $t + 1$. -/
def feynmanKacParentIndex (E : ℕ → Type*) : ∀ (S : ℕ) (_ : ℕ) (_ : Fin S),
    FeynmanKacParticleSpace E S → Fin S
  | 0, _, j, _ => j.elim0
  | k + 1, t, j, ω =>
      (show Fin (k + 1) × E (((t + 1) * (k + 1) + j.1) / (k + 1)) from
        ω ((t + 1) * (k + 1) + j.1 + 1)).1

/-- Definitional unfolding of `feynmanKacParentIndex` for $S = k + 1$. -/
lemma feynmanKacParentIndex_def (E : ℕ → Type*) (k t : ℕ) (j : Fin (k + 1))
    (ω : FeynmanKacParticleSpace E (k + 1)) :
    feynmanKacParentIndex E (k + 1) t j ω =
      (show Fin (k + 1) × E (((t + 1) * (k + 1) + j.1) / (k + 1)) from
        ω ((t + 1) * (k + 1) + j.1 + 1)).1 := by
  rfl

section ModelConstruction
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- `feynmanKacParticle E S t j` is measurable on `FeynmanKacParticleSpace E S`. -/
@[fun_prop]
lemma measurable_feynmanKacParticle (S t : ℕ) (j : Fin S) :
    Measurable (feynmanKacParticle E S t j) := by
  cases S with
  | zero => exact j.elim0
  | succ k =>
    have hpi : Measurable (fun ω : FeynmanKacParticleSpace E (k + 1) ↦
        (show Fin (k + 1) × E ((t * (k + 1) + j.1) / (k + 1)) from
          ω (t * (k + 1) + j.1 + 1))) :=
      measurable_pi_apply (a := t * (k + 1) + j.1 + 1)
    exact (cast_measurable (α := E) (feynmanKacStep_div (k + 1) t j)).comp hpi.snd

/-- `feynmanKacParentIndex E S t j` is measurable on `FeynmanKacParticleSpace E S`. -/
@[fun_prop]
lemma measurable_feynmanKacParentIndex (S t : ℕ) (j : Fin S) :
    Measurable (feynmanKacParentIndex E S t j) := by
  cases S with
  | zero => exact j.elim0
  | succ k =>
    have hpi : Measurable (fun ω : FeynmanKacParticleSpace E (k + 1) ↦
        (show Fin (k + 1) × E (((t + 1) * (k + 1) + j.1) / (k + 1)) from
          ω ((t + 1) * (k + 1) + j.1 + 1))) :=
      measurable_pi_apply (a := (t + 1) * (k + 1) + j.1 + 1)
    exact hpi.fst

private def stepCoordEquiv (k m q : ℕ) (hq : m / (k + 1) = q) :
    (Fin (k + 1) × E q) ≃ᵐ feynmanKacStepCoord E (k + 1) (m + 1) :=
  MeasurableEquiv.cast (by rw [feynmanKacStepCoord, hq]) (by subst hq; rfl)

private lemma prefix_idx_le {S' q m : ℕ} (hqm : (q + 1) * S' ≤ m) (r : Fin S') :
    q * S' + r.1 + 1 ≤ m := by
  have hr : r.1 + 1 ≤ S' := Nat.succ_le_of_lt r.2
  have h1 : q * S' + (r.1 + 1) ≤ q * S' + S' := Nat.add_le_add_left hr (q * S')
  have h2 : q * S' + S' = (q + 1) * S' := by ring
  omega

private def prefixParticle {k q m : ℕ} (hqm : (q + 1) * (k + 1) ≤ m) (r : Fin (k + 1))
    (x : ∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i) : E q :=
  cast (congrArg E (feynmanKacStep_div (k + 1) q r))
    (show Fin (k + 1) × E ((q * (k + 1) + r.1) / (k + 1)) from
      x ⟨q * (k + 1) + r.1 + 1, Finset.mem_Iic.mpr (prefix_idx_le hqm r)⟩).2

private lemma measurable_prefixParticle {k q m : ℕ} (hqm : (q + 1) * (k + 1) ≤ m)
    (r : Fin (k + 1)) :
    Measurable (prefixParticle (E := E) hqm r) := by
  let idx : Finset.Iic m := ⟨q * (k + 1) + r.1 + 1, Finset.mem_Iic.mpr (prefix_idx_le hqm r)⟩
  have hpi : Measurable (fun x : ∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i ↦
      (show Fin (k + 1) × E ((q * (k + 1) + r.1) / (k + 1)) from x idx)) :=
    measurable_pi_apply (a := idx)
  exact (cast_measurable (α := E) (feynmanKacStep_div (k + 1) q r)).comp hpi.snd

omit [∀ t, MeasurableSpace (E t)] in
private lemma prefixParticle_frestrictLe {k q m : ℕ} (hqm : (q + 1) * (k + 1) ≤ m)
    (r : Fin (k + 1)) (ω : FeynmanKacParticleSpace E (k + 1)) :
    prefixParticle (E := E) hqm r (frestrictLe m ω) =
      feynmanKacParticle E (k + 1) q r ω := rfl

/-- Canonical initial prefix on `Finset.Iic 0` for `FeynmanKacParticleSpace E S`. -/
def feynmanKacInitPrefix (E : ℕ → Type*) (S : ℕ) :
    ∀ i : Finset.Iic 0, feynmanKacStepCoord E S i :=
  fun i ↦ by
    have hi : i.1 = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp i.2)
    cases S <;> exact cast (by rw [hi, feynmanKacStepCoord]) PUnit.unit

private noncomputable def particleSelectionMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {K : ℕ} [NeZero K]
    (μdef : Measure Y) (M : Kernel X Y) (G : X → ℝ) (ξ : Fin K → X) :
    Measure (Fin K × Y) :=
  let Z : ℝ := ∑ r : Fin K, G (ξ r)
  if (∀ r, 0 ≤ G (ξ r)) ∧ 0 < Z then
    ∑ i : Fin K,
      ENNReal.ofReal (G (ξ i) / Z) • (Measure.dirac i).prod (M (ξ i))
  else
    (Measure.dirac (0 : Fin K)).prod μdef

private lemma particleSelectionMeasure_of_pos {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {K : ℕ} [NeZero K]
    (μdef : Measure Y) (M : Kernel X Y) {G : X → ℝ} {ξ : Fin K → X}
    (hpos : ∀ r, 0 < G (ξ r)) :
    particleSelectionMeasure (K := K) μdef M G ξ =
      ∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) •
        (Measure.dirac i).prod (M (ξ i)) := by
  have hnn : ∀ r, 0 ≤ G (ξ r) := fun r ↦ (hpos r).le
  have hZ : 0 < ∑ r : Fin K, G (ξ r) :=
    Finset.sum_pos (fun r _ ↦ hpos r) Finset.univ_nonempty
  dsimp [particleSelectionMeasure]
  rw [ite_eq_left ⟨hnn, hZ⟩]

private lemma measurable_particleSelectionMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {K : ℕ} [NeZero K]
    (μdef : Measure Y) (M : Kernel X Y) [IsFiniteKernel M]
    {G : X → ℝ} (hG : Measurable G) :
    Measurable (particleSelectionMeasure (K := K) μdef M G) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hcond : MeasurableSet {ξ : Fin K → X | (∀ r, 0 ≤ G (ξ r)) ∧ 0 < ∑ r : Fin K, G (ξ r)} := by
    have h1 : MeasurableSet {ξ : Fin K → X | ∀ r : Fin K, 0 ≤ G (ξ r)} := by
      rw [show {ξ : Fin K → X | ∀ r : Fin K, 0 ≤ G (ξ r)} =
          ⋂ r : Fin K, {ξ | 0 ≤ G (ξ r)} by ext ξ; simp]
      exact MeasurableSet.iInter fun r ↦ measurableSet_le measurable_const
        (hG.comp (measurable_pi_apply r))
    have h2 : MeasurableSet {ξ : Fin K → X | 0 < ∑ r : Fin K, G (ξ r)} :=
      measurableSet_lt measurable_const
        (Finset.measurable_sum Finset.univ fun r _ ↦ hG.comp (measurable_pi_apply r))
    exact h1.inter h2
  have hsum : Measurable (fun ξ : Fin K → X ↦
      (∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) •
        ((Measure.dirac i).prod (M (ξ i)))) A) := by
    have hpt : (fun ξ : Fin K → X ↦
        (∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) •
          ((Measure.dirac i).prod (M (ξ i)))) A) =
        fun ξ : Fin K → X ↦ ∑ i : Fin K,
          ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) *
            ((Measure.dirac i).prod (M (ξ i))) A := by
      ext ξ; simp [smul_apply, smul_eq_mul]
    rw [hpt]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have htot : Measurable (fun ξ : Fin K → X ↦ ∑ r : Fin K, G (ξ r)) :=
      Finset.measurable_sum Finset.univ fun r _ ↦ hG.comp (measurable_pi_apply r)
    have hw : Measurable (fun ξ : Fin K → X ↦
        ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r))) :=
      ((hG.comp (measurable_pi_apply i)).div htot).ennreal_ofReal
    have hm : Measurable (fun ξ : Fin K → X ↦ ((Measure.dirac i).prod (M (ξ i))) A) := by
      let κ : Kernel X (Fin K × Y) := Kernel.const X (Measure.dirac i) ×ₖ M
      have hK : Measurable (fun x : X ↦ ((Measure.dirac i).prod (M x)) A) := by
        simpa [κ, Kernel.prod_apply] using κ.measurable_coe hA
      exact hK.comp (measurable_pi_apply i)
    exact hw.mul hm
  have hdef : Measurable (fun _ : Fin K → X ↦ ((Measure.dirac (0 : Fin K)).prod μdef) A) :=
    measurable_const
  have heq : (fun ξ : Fin K → X ↦ particleSelectionMeasure (K := K) μdef M G ξ A) =
      fun ξ ↦ if (∀ r, 0 ≤ G (ξ r)) ∧ 0 < ∑ r : Fin K, G (ξ r) then
        (∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) •
          ((Measure.dirac i).prod (M (ξ i)))) A
      else ((Measure.dirac (0 : Fin K)).prod μdef) A := by
    ext ξ; dsimp [particleSelectionMeasure]; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hcond hsum hdef

private lemma isProbabilityMeasure_particleSelectionMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {K : ℕ} [NeZero K]
    (μdef : Measure Y) [IsProbabilityMeasure μdef] (M : Kernel X Y) [IsMarkovKernel M]
    (G : X → ℝ) (ξ : Fin K → X) :
    IsProbabilityMeasure (particleSelectionMeasure (K := K) μdef M G ξ) := by
  dsimp [particleSelectionMeasure]
  split_ifs with h
  · rcases h with ⟨hnn, hZpos⟩
    constructor
    have huniv : ∀ i : Fin K, ((Measure.dirac i).prod (M (ξ i))) Set.univ = 1 := fun i ↦ by
      rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]
    have hsum : (∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) •
        ((Measure.dirac i).prod (M (ξ i)))) Set.univ =
        ∑ i : Fin K, ENNReal.ofReal (G (ξ i) / ∑ r : Fin K, G (ξ r)) := by
      simp [smul_apply, smul_eq_mul, huniv]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hnn i) hZpos.le,
      ← Finset.sum_div, div_self hZpos.ne', ENNReal.ofReal_one]
  · infer_instance

private lemma defaultFlow_isProbabilityMeasure {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} (hη : IsProbabilityMeasure η₀)
    (hM : ∀ t, IsMarkovKernel (M t)) :
    ∀ t, IsProbabilityMeasure (feynmanKacCompKernel M 0 t ∘ₘ η₀) := fun t ↦ by
  have := hη
  have := isMarkovKernel_feynmanKacCompKernel hM (Nat.zero_le t)
  infer_instance

private noncomputable def regularStepKernelPosAux {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k m : ℕ) :
    ∀ q : ℕ, (m / (k + 1) = q) →
      Kernel (∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i)
        (feynmanKacStepCoord E (k + 1) (m + 1))
  | 0, hq =>
      let j0 : Fin (k + 1) := ⟨m % (k + 1), Nat.mod_lt m (Nat.succ_pos k)⟩
      (Kernel.const _ ((Measure.dirac j0).prod η₀)).map (stepCoordEquiv k m 0 hq)
  | q + 1, hq =>
      have hqm : (q + 1) * (k + 1) ≤ m := by
        have hdiv := Nat.div_mul_le_self m (k + 1)
        rwa [hq] at hdiv
      have := hreg.2.1 q
      have := defaultFlow_isProbabilityMeasure hreg.1 hreg.2.1 (q + 1)
      let extract : (∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i) →
          (Fin (k + 1) → E q) :=
        fun x r ↦ prefixParticle (E := E) hqm r x
      have hextract : Measurable extract :=
        Measurable.of_eval fun r ↦ measurable_prefixParticle hqm r
      let baseK : Kernel (∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i)
          (Fin (k + 1) × E (q + 1)) :=
        ⟨fun x ↦ particleSelectionMeasure (K := k + 1)
            (feynmanKacCompKernel M 0 (q + 1) ∘ₘ η₀) (M q) (G q) (extract x),
          (measurable_particleSelectionMeasure _ (M q) (hreg.2.2.1 q).1).comp hextract⟩
      baseK.map (stepCoordEquiv k m (q + 1) hq)

private lemma isMarkovKernel_regularStepKernelPosAux {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k m : ℕ) :
    ∀ (q : ℕ) (hq : m / (k + 1) = q),
      IsMarkovKernel (regularStepKernelPosAux hreg k m q hq)
  | 0, hq => by
      dsimp [regularStepKernelPosAux]
      have := hreg.1
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)
  | q + 1, hq => by
      dsimp [regularStepKernelPosAux]
      have := hreg.2.1 q
      have := defaultFlow_isProbabilityMeasure hreg.1 hreg.2.1 (q + 1)
      have hqm : (q + 1) * (k + 1) ≤ m := by
        have hdiv := Nat.div_mul_le_self m (k + 1)
        rwa [hq] at hdiv
      have hbase : IsMarkovKernel
          (⟨fun x ↦ particleSelectionMeasure (K := k + 1)
              (feynmanKacCompKernel M 0 (q + 1) ∘ₘ η₀) (M q) (G q)
              (fun r ↦ prefixParticle (E := E) hqm r x),
            (measurable_particleSelectionMeasure _ (M q) (hreg.2.2.1 q).1).comp
              (Measurable.of_eval fun r ↦ measurable_prefixParticle hqm r)⟩ :
            Kernel (∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i)
              (Fin (k + 1) × E (q + 1))) :=
        ⟨fun x ↦ isProbabilityMeasure_particleSelectionMeasure _ (M q) (G q) _⟩
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- Stepwise transition kernel of an $S$-particle sequential multinomial Feynman–Kac trajectory
under `IsRegularFeynmanKac η₀ M G`. -/
noncomputable def feynmanKacRegularStepKernel {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) : ∀ (S m : ℕ),
    Kernel (∀ i : Finset.Iic m, feynmanKacStepCoord E S i)
      (feynmanKacStepCoord E S (m + 1))
  | 0, m => Kernel.const _
      (show Measure (feynmanKacStepCoord E 0 (m + 1)) from Measure.dirac PUnit.unit)
  | k + 1, m => regularStepKernelPosAux hreg k m (m / (k + 1)) rfl

/-- Every `feynmanKacRegularStepKernel hreg S m` is a Markov kernel. -/
instance instIsMarkovKernelFeynmanKacRegularStepKernel {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S m : ℕ) :
    IsMarkovKernel (feynmanKacRegularStepKernel hreg S m) := by
  cases S with
  | zero =>
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change (Measure.dirac PUnit.unit : Measure PUnit) Set.univ = 1
    exact measure_univ
  | succ k => exact isMarkovKernel_regularStepKernelPosAux hreg k m (m / (k + 1)) rfl

/-- Canonical probability law on `FeynmanKacParticleSpace E S` of an $S$-particle sequential
multinomial Feynman–Kac system, constructed via Ionescu–Tulcea's `Kernel.traj` when
`IsRegularFeynmanKac η₀ M G` holds (and a fallback Dirac measure when inhabited). -/
noncomputable def feynmanKacParticleLaw (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (S : ℕ) :
    Measure (FeynmanKacParticleSpace E S) :=
  @dite (Measure (FeynmanKacParticleSpace E S)) (IsRegularFeynmanKac η₀ M G) (Classical.dec _)
    (fun hreg ↦
      Kernel.traj (fun m ↦ feynmanKacRegularStepKernel hreg S m) 0
        (feynmanKacInitPrefix E S))
    (fun _ ↦ @dite _ (Nonempty (FeynmanKacParticleSpace E S)) (Classical.dec _)
      (fun hne ↦ Measure.dirac (Classical.choice hne))
      (fun _ ↦ 0))

/-- Definitional unfolding of `feynmanKacParticleLaw` under `IsRegularFeynmanKac`. -/
lemma feynmanKacParticleLaw_of_regular {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S : ℕ) :
    feynmanKacParticleLaw η₀ M G S =
      (Kernel.traj (fun m ↦ feynmanKacRegularStepKernel hreg S m) 0
        (feynmanKacInitPrefix E S) : Measure (FeynmanKacParticleSpace E S)) := by
  unfold feynmanKacParticleLaw
  exact dite_eq_left hreg

/-- Under `IsRegularFeynmanKac`, `feynmanKacParticleLaw η₀ M G S` is a probability measure for
every `S : ℕ` (including `S = 0`). -/
theorem isProbabilityMeasure_feynmanKacParticleLaw {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S : ℕ) :
    IsProbabilityMeasure (feynmanKacParticleLaw η₀ M G S) := by
  rw [feynmanKacParticleLaw_of_regular hreg S]
  change IsProbabilityMeasure
    ((Kernel.traj (fun m ↦ feynmanKacRegularStepKernel hreg S m) 0)
      (feynmanKacInitPrefix E S))
  infer_instance

end ModelConstruction

end SequentialParticleModel

section EmpiricalAndGenealogy
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- Empirical prediction measure $\eta_t^S(\omega) = S^{-1} \sum_{j \in \mathrm{Fin}\,S}
\delta_{\xi_t^{(j)}(\omega)}$ on $E_t$ (yielding `0` when $S = 0$). -/
noncomputable def feynmanKacParticleEmpirical (E : ℕ → Type*) [∀ t, MeasurableSpace (E t)]
    (S t : ℕ) (ω : FeynmanKacParticleSpace E S) : Measure (E t) :=
  (ENNReal.ofReal (S : ℝ))⁻¹ •
    ∑ j : Fin S, Measure.dirac (feynmanKacParticle E S t j ω)

/-- Definitional unfolding of `feynmanKacParticleEmpirical`. -/
lemma feynmanKacParticleEmpirical_def (S t : ℕ) (ω : FeynmanKacParticleSpace E S) :
    feynmanKacParticleEmpirical E S t ω =
      (ENNReal.ofReal (S : ℝ))⁻¹ •
        ∑ j : Fin S, Measure.dirac (feynmanKacParticle E S t j ω) := by
  rfl

/-- At $S = 0$, `feynmanKacParticleEmpirical E 0 t ω = 0`. -/
@[simp, grind =]
lemma feynmanKacParticleEmpirical_zero (t : ℕ) (ω : FeynmanKacParticleSpace E 0) :
    feynmanKacParticleEmpirical E 0 t ω = 0 := by
  simp [feynmanKacParticleEmpirical_def]

/-- For $1 \le S$, `feynmanKacParticleEmpirical E S t ω` is a probability measure on $E_t$. -/
theorem isProbabilityMeasure_feynmanKacParticleEmpirical {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    IsProbabilityMeasure (feynmanKacParticleEmpirical E S t ω) := by
  constructor
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [feynmanKacParticleEmpirical_def, smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin S, Measure.dirac (feynmanKacParticle E S t j ω)) Set.univ =
      ENNReal.ofReal (S : ℝ) := by
    simp [ENNReal.ofReal_natCast]
  rw [hsum, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hSpos).ne' ENNReal.ofReal_ne_top]

/-- Exact sample-average pairing formula for `feynmanKacParticleEmpirical` when $1 \le S$:
$\eta_t^S(\omega)(f) = S^{-1} \sum_{j \in \mathrm{Fin}\,S} f(\xi_t^{(j)}(\omega))$ for any
measurable $f : E_t \to \mathbb{R}$. -/
theorem measureEval_feynmanKacParticleEmpirical {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) {f : E t → ℝ} (hf : Measurable f) :
    measureEval (feynmanKacParticleEmpirical E S t ω) f =
      (S : ℝ)⁻¹ * ∑ j : Fin S, f (feynmanKacParticle E S t j ω) := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [feynmanKacParticleEmpirical_def, measureEval_smul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hSpos.le,
    measureEval_finset_sum Finset.univ _
      (fun j _ ↦ integrable_dirac' (a := feynmanKacParticle E S t j ω) hf.stronglyMeasurable
        (by simp))]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ measureEval_dirac hf (feynmanKacParticle E S t j ω)

/-- Potential-weighted updated empirical measure $\widehat{\eta}_t^S(\omega) =
\Psi_{G_t}(\eta_t^S(\omega))$ on $E_t$. -/
noncomputable def feynmanKacParticleWeighted (E : ℕ → Type*) [∀ t, MeasurableSpace (E t)]
    (G : ∀ t, E t → ℝ) (S t : ℕ) (ω : FeynmanKacParticleSpace E S) : Measure (E t) :=
  boltzmannGibbs (G t) (feynmanKacParticleEmpirical E S t ω)

/-- Definitional unfolding of `feynmanKacParticleWeighted`. -/
lemma feynmanKacParticleWeighted_def (G : ∀ t, E t → ℝ) (S t : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    feynmanKacParticleWeighted E G S t ω =
      boltzmannGibbs (G t) (feynmanKacParticleEmpirical E S t ω) := by
  rfl

/-- Under `IsRegularFeynmanKac` and $1 \le S$, `feynmanKacParticleWeighted E G S t ω` is a
probability measure on $E_t$. -/
theorem isProbabilityMeasure_feynmanKacParticleWeighted {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    IsProbabilityMeasure (feynmanKacParticleWeighted E G S t ω) := by
  have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
  have hGt := hreg.2.2.1 t
  have hpos : 0 < measureEval (feynmanKacParticleEmpirical E S t ω) (G t) := by
    rw [measureEval_feynmanKacParticleEmpirical hS t ω hGt.1]
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    exact mul_pos (inv_pos.mpr hSpos)
      (Finset.sum_pos (fun j _ ↦ hreg.2.2.2 t _) Finset.univ_nonempty)
  exact isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hreg.2.2.2 t x).le)
    hGt.integrable_finite hpos

/-- Normalized self-normalized importance ratio formula for `feynmanKacParticleWeighted`:
$\widehat{\eta}_t^S(\omega)(f) = (\sum_j G_t(\xi_t^{(j)}(\omega)) f(\xi_t^{(j)}(\omega))) /
(\sum_j G_t(\xi_t^{(j)}(\omega)))$. -/
theorem measureEval_feynmanKacParticleWeighted {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) {f : E t → ℝ} (hf : Measurable f) :
    measureEval (feynmanKacParticleWeighted E G S t ω) f =
      (∑ j : Fin S, G t (feynmanKacParticle E S t j ω) * f (feynmanKacParticle E S t j ω)) /
        (∑ j : Fin S, G t (feynmanKacParticle E S t j ω)) := by
  have hGt := hreg.2.2.1 t
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have hZpos : 0 < ∑ j : Fin S, G t (feynmanKacParticle E S t j ω) :=
    Finset.sum_pos (fun j _ ↦ hreg.2.2.2 t _) Finset.univ_nonempty
  have hpos : 0 < measureEval (feynmanKacParticleEmpirical E S t ω) (G t) := by
    rw [measureEval_feynmanKacParticleEmpirical hS t ω hGt.1]
    exact mul_pos (inv_pos.mpr hSpos) hZpos
  rw [feynmanKacParticleWeighted_def,
    measureEval_boltzmannGibbs hGt.1 (fun x ↦ (hreg.2.2.2 t x).le) hpos f,
    measureEval_feynmanKacParticleEmpirical hS t ω (f := fun x ↦ G t x * f x) (hGt.1.mul hf),
    measureEval_feynmanKacParticleEmpirical hS t ω hGt.1,
    mul_div_mul_left _ _ (inv_ne_zero hSpos.ne')]

private lemma lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, g x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih,
      Finset.sum_insert ha]

/-- Explicit weighted-Dirac decomposition of `feynmanKacParticleWeighted`:
$\widehat{\eta}_t^S(\omega) = \sum_{j \in \mathrm{Fin}\,S}
\frac{G_t(\xi_t^{(j)}(\omega))}{\sum_r G_t(\xi_t^{(r)}(\omega))} \delta_{\xi_t^{(j)}(\omega)}$. -/
theorem feynmanKacParticleWeighted_eq_sum {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    feynmanKacParticleWeighted E G S t ω =
      ∑ j : Fin S, ENNReal.ofReal
        (G t (feynmanKacParticle E S t j ω) /
          ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) •
        Measure.dirac (feynmanKacParticle E S t j ω) := by
  have hGt := hreg.2.2.1 t
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let Z := ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)
  have hZpos : 0 < Z := Finset.sum_pos (fun r _ ↦ hreg.2.2.2 t _) Finset.univ_nonempty
  have hpos : 0 < measureEval (feynmanKacParticleEmpirical E S t ω) (G t) := by
    rw [measureEval_feynmanKacParticleEmpirical hS t ω hGt.1]
    exact mul_pos (inv_pos.mpr hSpos) hZpos
  ext A hA
  rw [feynmanKacParticleWeighted_def, boltzmannGibbs_of_pos hpos,
    measureEval_feynmanKacParticleEmpirical hS t ω hGt.1,
    smul_apply, smul_eq_mul, withDensity_apply _ hA,
    ← lintegral_indicator hA, feynmanKacParticleEmpirical_def,
    lintegral_smul_measure, lintegral_finset_sum_measure_aux]
  have hrhs : (∑ j : Fin S, ENNReal.ofReal
      (G t (feynmanKacParticle E S t j ω) / Z) •
      Measure.dirac (feynmanKacParticle E S t j ω)) A =
      ∑ j : Fin S, ENNReal.ofReal (G t (feynmanKacParticle E S t j ω) / Z) *
        (Measure.dirac (feynmanKacParticle E S t j ω)) A := by
    simp [smul_apply, smul_eq_mul]
  rw [hrhs, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_dirac' _ (hGt.1.ennreal_ofReal.indicator hA), Measure.dirac_apply' _ hA]
  by_cases hj : feynmanKacParticle E S t j ω ∈ A
  · simp only [Set.indicator_of_mem hj, Pi.one_apply, mul_one]
    have hGnn := (hreg.2.2.2 t (feynmanKacParticle E S t j ω)).le
    rw [← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hSpos) hZpos),
      ← ENNReal.ofReal_inv_of_pos hSpos, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hSpos.ne', hZpos.ne']
  · simp [Set.indicator_of_notMem hj]

/-- Exact mixture-of-transitions identity for the one-step Feynman–Kac operator on the empirical
measure: $\Phi_{t+1}(\eta_t^S(\omega)) = \sum_{j \in \mathrm{Fin}\,S}
\frac{G_t(\xi_t^{(j)}(\omega))}{\sum_r G_t(\xi_t^{(r)}(\omega))}
M_t(\xi_t^{(j)}(\omega), \cdot)$. -/
theorem feynmanKacStep_feynmanKacParticleEmpirical_eq_sum {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    (ω : FeynmanKacParticleSpace E S) :
    feynmanKacStep (M t) (G t) (feynmanKacParticleEmpirical E S t ω) =
      ∑ j : Fin S, ENNReal.ofReal
        (G t (feynmanKacParticle E S t j ω) /
          ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) •
        M t (feynmanKacParticle E S t j ω) := by
  rw [feynmanKacStep_def, ← feynmanKacParticleWeighted_def,
    feynmanKacParticleWeighted_eq_sum hreg hS t ω]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_finset_sum_measure_aux]
  have hrhs : (∑ j : Fin S, ENNReal.ofReal
      (G t (feynmanKacParticle E S t j ω) /
        ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) •
      M t (feynmanKacParticle E S t j ω)) A =
      ∑ j : Fin S, ENNReal.ofReal
        (G t (feynmanKacParticle E S t j ω) /
          ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) *
        M t (feynmanKacParticle E S t j ω) A := by
    simp [smul_apply, smul_eq_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ ((M t).measurable_coe hA)]

/-- Sequential natural filtration $\mathcal{F}_m^S$ on `FeynmanKacParticleSpace E S` generated by
trajectory coordinates at indices $\le m$. -/
def feynmanKacParticleFiltration (E : ℕ → Type*) [∀ t, MeasurableSpace (E t)] (S : ℕ) :
    @Filtration (FeynmanKacParticleSpace E S) ℕ _ inferInstance :=
  Filtration.piLE (X := feynmanKacStepCoord E S)

/-- Definitional unfolding of `feynmanKacParticleFiltration`. -/
lemma feynmanKacParticleFiltration_def (S : ℕ) :
    feynmanKacParticleFiltration E S = Filtration.piLE (X := feynmanKacStepCoord E S) := by
  rfl

/-- Generation filtration $\mathcal{G}_t^S := \mathcal{F}_{(t+1)S}^S$ generated by all particles
through generation $t$ (and parent selections up to generation $t$). -/
def feynmanKacGenerationFiltration (E : ℕ → Type*) [∀ t, MeasurableSpace (E t)] (S : ℕ) :
    @Filtration (FeynmanKacParticleSpace E S) ℕ _ inferInstance where
  seq t := feynmanKacParticleFiltration E S ((t + 1) * S)
  mono' _ _ hst := (feynmanKacParticleFiltration E S).mono
    (Nat.mul_le_mul_right S (Nat.add_le_add_right hst 1))
  le' t := (feynmanKacParticleFiltration E S).le ((t + 1) * S)

/-- Definitional evaluation of `feynmanKacGenerationFiltration`. -/
@[simp, grind =]
lemma feynmanKacGenerationFiltration_apply (S t : ℕ) :
    feynmanKacGenerationFiltration E S t = feynmanKacParticleFiltration E S ((t + 1) * S) := by
  rfl

private lemma isBoundedMeasurable_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : β → ℝ} (hg : IsBoundedMeasurable g) {f : α → β} (hf : Measurable f) :
    IsBoundedMeasurable (fun x ↦ g (f x)) := by
  rcases hg with ⟨hgm, M, hM⟩
  exact ⟨hgm.comp hf, M, fun x ↦ hM (f x)⟩

private lemma stepCoordEquiv_fst (k m q : ℕ) (hq : m / (k + 1) = q)
    (p : Fin (k + 1) × E q) :
    (show Fin (k + 1) × E (m / (k + 1)) from stepCoordEquiv k m q hq p).1 = p.1 := by
  dsimp [stepCoordEquiv]; subst hq; rfl

private lemma stepCoordEquiv_snd (k m q : ℕ) (hq : m / (k + 1) = q)
    (p : Fin (k + 1) × E q) :
    cast (congrArg E hq)
      (show Fin (k + 1) × E (m / (k + 1)) from stepCoordEquiv k m q hq p).2 = p.2 := by
  dsimp [stepCoordEquiv]; subst hq; rfl

omit [∀ t, MeasurableSpace (E t)] in
private lemma coord_snd_heq (k : ℕ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (ω : FeynmanKacParticleSpace E (k + 1)) :
    (show Fin (k + 1) × E (n₁ / (k + 1)) from ω (n₁ + 1)).2 ≍
      (show Fin (k + 1) × E (n₂ / (k + 1)) from ω (n₂ + 1)).2 := by
  subst hn; rfl

/-- Every particle $\xi_q^{(r)}$ for $q \le t$ is measurable with respect to
`feynmanKacParticleFiltration E S m` whenever $(q + 1) S \le m$. -/
lemma measurable_feynmanKacParticle_filtration {S q m : ℕ} (hqm : (q + 1) * S ≤ m) (r : Fin S) :
    Measurable[feynmanKacParticleFiltration E S m] (feynmanKacParticle E S q r) := by
  cases S with
  | zero => exact r.elim0
  | succ k =>
    rw [feynmanKacParticleFiltration_def, Filtration.piLE_eq_comap_frestrictLe]
    have hfn : feynmanKacParticle E (k + 1) q r =
        prefixParticle (E := E) hqm r ∘ frestrictLe m := by
      ext ω; exact (prefixParticle_frestrictLe hqm r ω).symm
    rw [hfn]
    exact (measurable_prefixParticle hqm r).comp (Measurable.of_comap_le le_rfl)

/-- Every particle $\xi_q^{(r)}$ for $q \le t$ is measurable with respect to
`feynmanKacGenerationFiltration E S t`. -/
lemma measurable_feynmanKacParticle_generation {S q t : ℕ} (hqt : q ≤ t) (r : Fin S) :
    Measurable[feynmanKacGenerationFiltration E S t] (feynmanKacParticle E S q r) :=
  measurable_feynmanKacParticle_filtration
    (Nat.mul_le_mul_right S (Nat.add_le_add_right hqt 1)) r

/-- Particle $\xi_i^{(j)}$ is measurable with respect to the immediate post-step filtration
`feynmanKacParticleFiltration E S (i * S + j.1 + 1)`. -/
lemma measurable_feynmanKacParticle_immediate {S i : ℕ} (j : Fin S) :
    Measurable[feynmanKacParticleFiltration E S (i * S + j.1 + 1)]
      (feynmanKacParticle E S i j) := by
  cases S with
  | zero => exact j.elim0
  | succ k =>
    rw [feynmanKacParticleFiltration_def, Filtration.piLE_eq_comap_frestrictLe]
    let m1 := i * (k + 1) + j.1 + 1
    let idx : Finset.Iic m1 := ⟨m1, Finset.mem_Iic.mpr le_rfl⟩
    have hfn : feynmanKacParticle E (k + 1) i j =
        (fun x : ∀ r : Finset.Iic m1, feynmanKacStepCoord E (k + 1) r ↦
          cast (congrArg E (feynmanKacStep_div (k + 1) i j))
            (show Fin (k + 1) × E ((i * (k + 1) + j.1) / (k + 1)) from x idx).2) ∘
          frestrictLe m1 := rfl
    rw [hfn]
    have hpi : Measurable (fun x : ∀ r : Finset.Iic m1, feynmanKacStepCoord E (k + 1) r ↦
        (show Fin (k + 1) × E ((i * (k + 1) + j.1) / (k + 1)) from x idx)) :=
      measurable_pi_apply (a := idx)
    exact ((cast_measurable (α := E) (feynmanKacStep_div (k + 1) i j)).comp
      hpi.snd).comp (Measurable.of_comap_le le_rfl)

private lemma integral_dirac_prod_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (μ : Measure β) [IsFiniteMeasure μ] {f : α × β → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂(Measure.dirac a).prod μ = ∫ y, f (a, y) ∂μ := by
  rw [Measure.dirac_prod,
    integral_map (φ := Prod.mk a) (measurable_const.prodMk measurable_id).aemeasurable
      hf.aestronglyMeasurable]

private lemma condExp_finset_sum_aux {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ) ∧
      (μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hs_int, hs_eq⟩
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hpt]
    refine ⟨ha_int.add hs_int, ?_⟩
    filter_upwards [condExp_add ha_int hs_int m, hs_eq] with ω h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2, Finset.sum_insert ha]

private lemma integral_regularStepKernelPosAux_zero {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k m : ℕ) (hq : m / (k + 1) = 0)
    (x : ∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i)
    {φ : feynmanKacStepCoord E (k + 1) (m + 1) → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∫ z, φ z ∂regularStepKernelPosAux hreg k m 0 hq x =
      ∫ y, φ (stepCoordEquiv k m 0 hq (⟨m % (k + 1), Nat.mod_lt m (Nat.succ_pos k)⟩, y)) ∂η₀ := by
  have := hreg.1
  dsimp [regularStepKernelPosAux]
  rw [Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.const_apply,
    integral_map (MeasurableEquiv.measurable _).aemeasurable hφ.1.aestronglyMeasurable]
  exact integral_dirac_prod_apply _ η₀ (hφ.1.comp (MeasurableEquiv.measurable _))

private lemma integral_particleSelectionMeasure_of_pos {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {K : ℕ} [NeZero K]
    (μdef : Measure Y) (M : Kernel X Y) [IsMarkovKernel M]
    {G : X → ℝ} {ξ : Fin K → X} (hpos : ∀ r, 0 < G (ξ r))
    {ψ : Fin K × Y → ℝ} (hψ : IsBoundedMeasurable ψ) :
    ∫ p, ψ p ∂particleSelectionMeasure (K := K) μdef M G ξ =
      ∑ i : Fin K, (G (ξ i) / ∑ r : Fin K, G (ξ r)) * ∫ y, ψ (i, y) ∂M (ξ i) := by
  have hZ : 0 < ∑ r : Fin K, G (ξ r) :=
    Finset.sum_pos (fun r _ ↦ hpos r) Finset.univ_nonempty
  rw [particleSelectionMeasure_of_pos μdef M hpos]
  rw [integral_finsetSum_measure fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (hpos i).le hZ.le), smul_eq_mul,
      integral_dirac_prod_apply i (M (ξ i)) hψ.1]
  · exact hψ.integrable_finite.smul_measure ENNReal.ofReal_ne_top

private lemma integral_regularStepKernelPosAux_succ {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k m q : ℕ) (hq : m / (k + 1) = q + 1)
    (x : ∀ i : Finset.Iic m, feynmanKacStepCoord E (k + 1) i)
    {φ : feynmanKacStepCoord E (k + 1) (m + 1) → ℝ} (hφ : IsBoundedMeasurable φ) :
    have hqm : (q + 1) * (k + 1) ≤ m := by
      have hdiv := Nat.div_mul_le_self m (k + 1); rwa [hq] at hdiv
    ∫ z, φ z ∂regularStepKernelPosAux hreg k m (q + 1) hq x =
      ∑ i : Fin (k + 1),
        (G q (prefixParticle (E := E) hqm i x) /
          ∑ r : Fin (k + 1), G q (prefixParticle (E := E) hqm r x)) *
          ∫ y, φ (stepCoordEquiv k m (q + 1) hq (i, y))
            ∂M q (prefixParticle (E := E) hqm i x) := by
  intro hqm
  have := hreg.2.1 q
  have := defaultFlow_isProbabilityMeasure hreg.1 hreg.2.1 (q + 1)
  dsimp [regularStepKernelPosAux]
  rw [Kernel.map_apply _ (MeasurableEquiv.measurable _),
    integral_map (MeasurableEquiv.measurable _).aemeasurable hφ.1.aestronglyMeasurable]
  exact integral_particleSelectionMeasure_of_pos _ (M q) (fun r ↦ hreg.2.2.2 q _)
    (isBoundedMeasurable_comp hφ (MeasurableEquiv.measurable _))

private lemma condExp_step_coord_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k m : ℕ)
    {φ : feynmanKacStepCoord E (k + 1) (m + 1) → ℝ} (hφ : IsBoundedMeasurable φ) :
    (feynmanKacParticleLaw η₀ M G (k + 1))[fun ω ↦ φ (ω (m + 1)) |
        feynmanKacParticleFiltration E (k + 1) m] =ᵐ[feynmanKacParticleLaw η₀ M G (k + 1)]
      fun ω ↦ ∫ z, φ z ∂feynmanKacRegularStepKernel hreg (k + 1) m (frestrictLe m ω) := by
  let P := feynmanKacParticleLaw η₀ M G (k + 1)
  have hP : P = Kernel.traj (fun n ↦ feynmanKacRegularStepKernel hreg (k + 1) n) 0
      (feynmanKacInitPrefix E (k + 1)) := feynmanKacParticleLaw_of_regular hreg (k + 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg (k + 1)
  let F : FeynmanKacParticleSpace E (k + 1) → ℝ := fun ω ↦ φ (ω (m + 1))
  have hF_bm : IsBoundedMeasurable F := isBoundedMeasurable_comp hφ (measurable_pi_apply (m + 1))
  have hcond := Kernel.condExp_traj (κ := fun n ↦ feynmanKacRegularStepKernel hreg (k + 1) n)
    (a := 0) (b := m) (Nat.zero_le m) (x₀ := feynmanKacInitPrefix E (k + 1))
    (f := F) (by rw [← hP]; exact hF_bm.integrable_finite)
  rw [← hP, ← feynmanKacParticleFiltration_def] at hcond
  refine hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [F]
  have hmap := Kernel.map_traj_succ_self
    (κ := fun n ↦ feynmanKacRegularStepKernel hreg (k + 1) n) (a := m)
  have happ : ((Kernel.traj (fun n ↦ feynmanKacRegularStepKernel hreg (k + 1) n) m)
      (frestrictLe m ω)).map (fun y ↦ y (m + 1)) =
      feynmanKacRegularStepKernel hreg (k + 1) m (frestrictLe m ω) := by
    rw [← Kernel.map_apply _ (measurable_pi_apply (m + 1)), hmap]
  rw [← happ, integral_map (measurable_pi_apply (m + 1)).aemeasurable hφ.1.aestronglyMeasurable]

private lemma regularStepKernel_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (k d m : ℕ) (hq : m / (k + 1) = d) :
    feynmanKacRegularStepKernel hreg (k + 1) m = regularStepKernelPosAux hreg k m d hq := by
  dsimp [feynmanKacRegularStepKernel]
  subst hq
  rfl

/-- Conditional expectation of $h(\xi_0^{(j)})$ given the pre-particle $\sigma$-algebra
$\mathcal{F}_{j.1}^S$ equals $\eta_0(h)$ almost surely: initial particles are independent draws
from $\eta_0$. -/
theorem condExp_feynmanKacParticle_zero_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S : ℕ) (j : Fin S)
    {h : E 0 → ℝ} (hh : IsBoundedMeasurable h) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦ h (feynmanKacParticle E S 0 j ω) |
        feynmanKacParticleFiltration E S j.1] =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun _ ↦ measureEval η₀ h := by
  cases S with
  | zero => exact j.elim0
  | succ k =>
    have hdiv : j.1 / (k + 1) = 0 := Nat.div_eq_of_lt j.2
    let φ : feynmanKacStepCoord E (k + 1) (j.1 + 1) → ℝ := fun z ↦
      h (cast (congrArg E hdiv) (show Fin (k + 1) × E (j.1 / (k + 1)) from z).2)
    have hφ : IsBoundedMeasurable φ :=
      isBoundedMeasurable_comp hh ((cast_measurable (α := E) hdiv).comp measurable_snd)
    have hobs : (fun ω : FeynmanKacParticleSpace E (k + 1) ↦
        h (feynmanKacParticle E (k + 1) 0 j ω)) = fun ω ↦ φ (ω (j.1 + 1)) := by
      ext ω
      dsimp [feynmanKacParticle_def, φ]
      congr 1
      have hn : 0 * (k + 1) + j.1 = j.1 := by simp
      exact eq_of_heq ((cast_heq _ _).trans ((coord_snd_heq k hn ω).trans (cast_heq _ _).symm))
    rw [hobs]
    refine (condExp_step_coord_ae_eq hreg k j.1 hφ).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [regularStepKernel_eq hreg k 0 j.1 hdiv,
      integral_regularStepKernelPosAux_zero hreg k j.1 hdiv (frestrictLe j.1 ω) hφ,
      measureEval_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [stepCoordEquiv_snd]

/-- Conditional joint parent-and-state expectation at generation $t + 1$: given the sequential
history $\mathcal{F}_{(t+1)S + j.1}^S$, the pair $(I_t^{(j)}, \xi_{t+1}^{(j)})$ has conditional
expectation $\sum_{i \in \mathrm{Fin}\,S} \frac{G_t(\xi_t^{(i)})}{\sum_r G_t(\xi_t^{(r)})}
\int_{E_{t+1}} \psi(i, y)\,M_t(\xi_t^{(i)}, \mathrm{d}y)$ almost surely. -/
theorem condExp_feynmanKacParent_and_particle_succ_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S t : ℕ) (j : Fin S)
    {ψ : Fin S × E (t + 1) → ℝ} (hψ : IsBoundedMeasurable ψ) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦
        ψ (feynmanKacParentIndex E S t j ω, feynmanKacParticle E S (t + 1) j ω) |
        feynmanKacParticleFiltration E S ((t + 1) * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦ ∑ i : Fin S,
        (G t (feynmanKacParticle E S t i ω) /
          ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) *
          ∫ y, ψ (i, y) ∂M t (feynmanKacParticle E S t i ω) := by
  cases S with
  | zero => exact j.elim0
  | succ k =>
    let m := (t + 1) * (k + 1) + j.1
    have hq : m / (k + 1) = t + 1 := feynmanKacStep_div (k + 1) (t + 1) j
    let φ : feynmanKacStepCoord E (k + 1) (m + 1) → ℝ := fun z ↦
      let p : Fin (k + 1) × E (m / (k + 1)) := z
      ψ (p.1, cast (congrArg E hq) p.2)
    have hφ : IsBoundedMeasurable φ :=
      isBoundedMeasurable_comp hψ
        (measurable_fst.prodMk ((cast_measurable (α := E) hq).comp measurable_snd))
    have hobs : (fun ω : FeynmanKacParticleSpace E (k + 1) ↦
        ψ (feynmanKacParentIndex E (k + 1) t j ω, feynmanKacParticle E (k + 1) (t + 1) j ω)) =
        fun ω ↦ φ (ω (m + 1)) := rfl
    rw [hobs]
    refine (condExp_step_coord_ae_eq hreg k m hφ).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [regularStepKernel_eq hreg k (t + 1) m hq,
      integral_regularStepKernelPosAux_succ hreg k m t hq (frestrictLe m ω) hφ]
    have hqm : (t + 1) * (k + 1) ≤ m := Nat.le_add_right _ _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [prefixParticle_frestrictLe hqm _ ω]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [stepCoordEquiv_fst, stepCoordEquiv_snd]

/-- Genealogical parent-selection probability: given $\mathcal{F}_{(t+1)S + j.1}^S$ (and likewise
given $\mathcal{G}_t^S$), particle $j$ of generation $t + 1$ selects parent $i \in \mathrm{Fin}\,S$
with conditional probability $G_t(\xi_t^{(i)}) / \sum_r G_t(\xi_t^{(r)})$ almost surely. -/
theorem condExp_indicator_feynmanKacParentIndex_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S t : ℕ) (j i : Fin S) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦
        if feynmanKacParentIndex E S t j ω = i then (1 : ℝ) else 0 |
        feynmanKacParticleFiltration E S ((t + 1) * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦ G t (feynmanKacParticle E S t i ω) /
        ∑ r : Fin S, G t (feynmanKacParticle E S t r ω) := by
  let ψ : Fin S × E (t + 1) → ℝ := fun p ↦ if p.1 = i then 1 else 0
  have hψ : IsBoundedMeasurable ψ := by
    refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const, 1, fun p ↦ ?_⟩
    dsimp [ψ]; split_ifs <;> norm_num
  have := hreg.2.1 t
  refine (condExp_feynmanKacParent_and_particle_succ_ae_eq hreg S t j hψ).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hterm : ∀ a : Fin S,
      (G t (feynmanKacParticle E S t a ω) /
        ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) *
        (∫ y, ψ (a, y) ∂M t (feynmanKacParticle E S t a ω)) =
      if a = i then G t (feynmanKacParticle E S t i ω) /
        ∑ r : Fin S, G t (feynmanKacParticle E S t r ω) else 0 := fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp [ψ]
    · simp [ψ, ha]
  simp_rw [hterm]
  simp

/-- Conditional state expectation at generation $t + 1$: given $\mathcal{F}_{(t+1)S + j.1}^S$,
$\mathbb{E}[h(\xi_{t+1}^{(j)}) \mid \mathcal{F}_{(t+1)S + j.1}^S] = \Phi_{t+1}(\eta_t^S)(h)$
almost surely. -/
theorem condExp_feynmanKacParticle_succ_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (S t : ℕ) (j : Fin S)
    {h : E (t + 1) → ℝ} (hh : IsBoundedMeasurable h) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦ h (feynmanKacParticle E S (t + 1) j ω) |
        feynmanKacParticleFiltration E S ((t + 1) * S + j.1)]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦ measureEval (feynmanKacStep (M t) (G t) (feynmanKacParticleEmpirical E S t ω)) h := by
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact j.elim0
  have := hreg.2.1 t
  let ψ : Fin S × E (t + 1) → ℝ := fun p ↦ h p.2
  have hψ : IsBoundedMeasurable ψ := isBoundedMeasurable_comp hh measurable_snd
  refine (condExp_feynmanKacParent_and_particle_succ_ae_eq hreg S t j hψ).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [ψ]
  have hZ : 0 < ∑ r : Fin S, G t (feynmanKacParticle E S t r ω) :=
    Finset.sum_pos (fun r _ ↦ hreg.2.2.2 t _) ⟨j, Finset.mem_univ j⟩
  rw [feynmanKacStep_feynmanKacParticleEmpirical_eq_sum hreg hS t ω,
    measureEval_finset_sum Finset.univ _ fun i _ ↦
      hh.integrable_finite.smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureEval_smul, ENNReal.toReal_ofReal (div_nonneg (hreg.2.2.2 t _).le hZ.le),
    measureEval_apply]

/-- Conditional expectation of the empirical prediction average $\eta_{t+1}^S(h)$ given the
generation-$t$ filtration $\mathcal{G}_t^S$ equals $\Phi_{t+1}(\eta_t^S)(h)$ almost surely. -/
theorem condExp_measureEval_feynmanKacParticleEmpirical_succ_ae_eq {η₀ : Measure (E 0)}
    {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) {S : ℕ} (hS : 1 ≤ S) (t : ℕ)
    {h : E (t + 1) → ℝ} (hh : IsBoundedMeasurable h) :
    (feynmanKacParticleLaw η₀ M G S)[fun ω ↦
        measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h |
        feynmanKacGenerationFiltration E S t]
      =ᵐ[feynmanKacParticleLaw η₀ M G S]
      fun ω ↦ measureEval (feynmanKacStep (M t) (G t) (feynmanKacParticleEmpirical E S t ω)) h := by
  let P := feynmanKacParticleLaw η₀ M G S
  have : IsProbabilityMeasure P := isProbabilityMeasure_feynmanKacParticleLaw hreg S
  have hpt : (fun ω ↦ measureEval (feynmanKacParticleEmpirical E S (t + 1) ω) h) =
      (S : ℝ)⁻¹ • fun ω ↦ ∑ j : Fin S, h (feynmanKacParticle E S (t + 1) j ω) := by
    ext ω; exact measureEval_feynmanKacParticleEmpirical hS (t + 1) ω hh.1
  rw [hpt]
  have hlin : P[(S : ℝ)⁻¹ • fun ω ↦ ∑ j : Fin S, h (feynmanKacParticle E S (t + 1) j ω) |
        feynmanKacGenerationFiltration E S t] =ᵐ[P]
      fun ω ↦ (S : ℝ)⁻¹ * ∑ j : Fin S,
        (P[fun ω' ↦ h (feynmanKacParticle E S (t + 1) j ω') |
          feynmanKacGenerationFiltration E S t]) ω := by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin S)),
        Integrable (fun ω ↦ h (feynmanKacParticle E S (t + 1) j ω)) P :=
      fun j _ ↦ (isBoundedMeasurable_comp hh (measurable_feynmanKacParticle S (t + 1) j))
        |>.integrable_finite
    filter_upwards [condExp_smul (S : ℝ)⁻¹
        (fun ω ↦ ∑ j : Fin S, h (feynmanKacParticle E S (t + 1) j ω))
        (feynmanKacGenerationFiltration E S t),
      (condExp_finset_sum_aux Finset.univ
        (fun j ω ↦ h (feynmanKacParticle E S (t + 1) j ω)) hint).2] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, h2]
  have hj_ae : ∀ j : Fin S,
      (P[fun ω' ↦ h (feynmanKacParticle E S (t + 1) j ω') |
        feynmanKacGenerationFiltration E S t]) =ᵐ[P]
      fun ω ↦ measureEval (feynmanKacStep (M t) (G t)
        (feynmanKacParticleEmpirical E S t ω)) h := fun j ↦ by
    have hle : feynmanKacGenerationFiltration E S t ≤
        feynmanKacParticleFiltration E S ((t + 1) * S + j.1) :=
      (feynmanKacParticleFiltration E S).mono (Nat.le_add_right _ _)
    have htower := condExp_condExp_of_le hle
      ((feynmanKacParticleFiltration E S).le ((t + 1) * S + j.1))
      (μ := P) (f := fun ω' ↦ h (feynmanKacParticle E S (t + 1) j ω'))
    have hstep := condExp_feynmanKacParticle_succ_ae_eq hreg S t j hh
    have hcond_congr := condExp_congr_ae (m := feynmanKacGenerationFiltration E S t) hstep
    let rhs : FeynmanKacParticleSpace E S → ℝ :=
      fun ω ↦ measureEval (feynmanKacStep (M t) (G t) (feynmanKacParticleEmpirical E S t ω)) h
    have hrhs_eq : rhs = fun ω ↦
        (∑ i : Fin S, G t (feynmanKacParticle E S t i ω) *
          kernelMarkovOp (M t) h (feynmanKacParticle E S t i ω)) /
        ∑ r : Fin S, G t (feynmanKacParticle E S t r ω) := by
      ext ω
      have := hreg.2.1 t
      dsimp only [rhs]
      rw [feynmanKacStep_def, ← feynmanKacParticleWeighted_def]
      have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS t ω
      rw [measureEval_bind hh.integrable_finite,
        measureEval_feynmanKacParticleWeighted hreg hS t ω
          (isBoundedMeasurable_kernelMarkovOp (M t) hh).1]
    have hrhs_meas : StronglyMeasurable[feynmanKacGenerationFiltration E S t] rhs := by
      rw [hrhs_eq]
      have := hreg.2.1 t
      have hGt := hreg.2.2.1 t
      have hMh := (isBoundedMeasurable_kernelMarkovOp (M t) hh).1
      have hnum : Measurable[feynmanKacGenerationFiltration E S t]
          (fun ω ↦ ∑ i : Fin S, G t (feynmanKacParticle E S t i ω) *
            kernelMarkovOp (M t) h (feynmanKacParticle E S t i ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (hGt.1.comp (measurable_feynmanKacParticle_generation le_rfl i)).mul
            (hMh.comp (measurable_feynmanKacParticle_generation le_rfl i))
      have hden : Measurable[feynmanKacGenerationFiltration E S t]
          (fun ω ↦ ∑ r : Fin S, G t (feynmanKacParticle E S t r ω)) :=
        Finset.measurable_sum Finset.univ fun r _ ↦
          hGt.1.comp (measurable_feynmanKacParticle_generation le_rfl r)
      exact (hnum.div hden).stronglyMeasurable
    have hrhs_int : Integrable rhs P := by
      refine Integrable.of_bound
        (hrhs_meas.mono ((feynmanKacGenerationFiltration E S).le t)).aestronglyMeasurable
        (supNorm h) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have := hreg.2.1 t
      have := isProbabilityMeasure_feynmanKacParticleEmpirical (E := E) hS t ω
      have := isProbabilityMeasure_feynmanKacParticleWeighted hreg hS t ω
      have : IsProbabilityMeasure (feynmanKacStep (M t) (G t)
          (feynmanKacParticleEmpirical E S t ω)) := by
        rw [feynmanKacStep_def, ← feynmanKacParticleWeighted_def]; infer_instance
      rw [Real.norm_eq_abs]
      exact abs_measureEval_le_supNorm _ hh.bddAbove_abs
    exact htower.symm.trans (hcond_congr.trans (condExp_of_stronglyMeasurable
      ((feynmanKacGenerationFiltration E S).le t) hrhs_meas hrhs_int).eventuallyEq)
  filter_upwards [hlin, eventually_all.mpr hj_ae] with ω hω1 hω2
  rw [hω1, Finset.sum_congr rfl fun j _ ↦ hω2 j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hS).ne', one_mul]

end EmpiricalAndGenealogy

end ProbabilityTheory
