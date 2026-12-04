module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.Probability.RandomWalk.PoissonBoundary.Harmonic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.ProductMeasure

/-!
# Convolution Powers, Stationary Group Actions, and the Poisson Transform

In Lean with standard axioms, $n$-fold convolution powers $p^{*n}$ and the right random walk
$Z_n(\omega) = \omega_0 \omega_1 \cdots \omega_{n-1}$ on the path space $(\Gamma^{\mathbb{N}},
p^{\otimes\mathbb{N}})$, together with $p$-stationary and ergodic $\Gamma$-actions and the
Poisson transform $\mathcal{P}_m : L^\infty(B, m) \to \mathscr{H}_r^\infty(\Gamma, p)$.

## Main declarations

- `ProbabilityTheory.measureConv`, `ProbabilityTheory.convPower`,
  `ProbabilityTheory.groupWalk`: convolution of measures on a group, $n$-fold convolution powers
  $p^{*n}$, positivity of $p^{*n}\{\gamma\}$ for symmetric generating measures, and the path-space
  random walk.
- `ProbabilityTheory.IsStationaryActionMeasure`, `ProbabilityTheory.IsErgodicStationaryMeasure`:
  $p$-stationary and ergodic $\Gamma$-actions on measurable spaces.
- `ProbabilityTheory.poissonTransform`, `ProbabilityTheory.poissonTransformCLM`,
  `ProbabilityTheory.poissonTransformLI`: the Poisson transform into
  `ProbabilityTheory.BoundedRightHarmonic`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

section ConvolutionPowersAndWalk

/-- Convolution of two measures `μ` and `ν` on a type with multiplication. -/
def measureConv {Γ : Type*} [Mul Γ] [MeasurableSpace Γ] (μ ν : Measure Γ) : Measure Γ :=
  μ.bind (fun γ₁ ↦ ν.map (fun γ₂ ↦ γ₁ * γ₂))

theorem measureConv_def {Γ : Type*} [Mul Γ] [MeasurableSpace Γ] (μ ν : Measure Γ) :
    measureConv μ ν = μ.bind (fun γ₁ ↦ ν.map (fun γ₂ ↦ γ₁ * γ₂)) := rfl

theorem measureConv_eq_mconv {Γ : Type*} [Monoid Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ ν : Measure Γ) :
    measureConv μ ν = μ ∗ₘ ν := by
  refine Measure.ext fun s hs ↦ ?_
  have hmul : Measurable (fun x : Γ × Γ ↦ x.1 * x.2) := measurable_of_countable _
  rw [measureConv_def, Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    Measure.mconv, Measure.map_apply hmul hs, Measure.prod_apply (hs.preimage hmul)]
  congr 1
  ext γ₁
  rw [Measure.map_apply (measurable_of_countable _) hs]
  rfl

section MeasureConvProps

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

instance instIsProbabilityMeasureMeasureConv (μ ν : Measure Γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (measureConv μ ν) := by
  refine ⟨?_⟩
  rw [measureConv_def,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp only [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, lintegral_const, one_mul]

theorem measureConv_singleton (μ ν : Measure Γ) (γ : Γ) :
    measureConv μ ν {γ} = ∑' γ₁ : Γ, ν {γ₁⁻¹ * γ} * μ {γ₁} := by
  rw [measureConv_def,
    Measure.bind_apply (MeasurableSet.singleton γ) (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  congr 1
  ext γ₁
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton γ)]
  have hpre : (fun γ₂ : Γ ↦ γ₁ * γ₂) ⁻¹' {γ} = {γ₁⁻¹ * γ} := by
    ext γ₂
    simp [eq_inv_mul_iff_mul_eq]
  rw [hpre]

@[simp]
theorem measureConv_dirac_left (μ : Measure Γ) :
    measureConv (Measure.dirac 1) μ = μ := by
  rw [measureConv_def, Measure.dirac_bind (measurable_of_countable _)]
  simp

@[simp]
theorem measureConv_dirac_right (μ : Measure Γ) :
    measureConv μ (Measure.dirac 1) = μ := by
  classical
  refine Measure.ext_of_singleton fun γ ↦ ?_
  rw [measureConv_singleton]
  have hterm : ∀ γ₁ : Γ, (Measure.dirac (1 : Γ)) {γ₁⁻¹ * γ} * μ {γ₁} =
      if γ₁ = γ then μ {γ} else 0 := by
    intro γ₁
    by_cases h : γ₁ = γ
    · subst h
      simp [Measure.dirac_apply']
    · have hne : (1 : Γ) ≠ γ₁⁻¹ * γ := fun heq ↦ h (inv_mul_eq_one.mp heq.symm)
      simp [Measure.dirac_apply', h, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq]

theorem measureConv_assoc (μ ν ρ : Measure Γ) :
    measureConv (measureConv μ ν) ρ = measureConv μ (measureConv ν ρ) := by
  refine Measure.ext_of_singleton fun γ ↦ ?_
  rw [measureConv_singleton, measureConv_singleton]
  simp_rw [measureConv_singleton, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  congr 1
  ext x
  rw [← (Equiv.mulLeft x).tsum_eq]
  congr 1
  ext y
  simp [mul_inv_rev, mul_assoc]

end MeasureConvProps

/-- The `n`-fold convolution power `p^{*n}` of a measure `p`. -/
def convPower {Γ : Type*} [Mul Γ] [One Γ] [MeasurableSpace Γ] (p : Measure Γ) : ℕ → Measure Γ
  | 0 => Measure.dirac 1
  | n + 1 => (convPower p n).bind (fun γ₁ ↦ p.map (fun γ₂ ↦ γ₁ * γ₂))

@[simp]
theorem convPower_zero {Γ : Type*} [Mul Γ] [One Γ] [MeasurableSpace Γ] (p : Measure Γ) :
    convPower p 0 = Measure.dirac 1 := rfl

@[simp]
theorem convPower_succ {Γ : Type*} [Mul Γ] [One Γ] [MeasurableSpace Γ] (p : Measure Γ) (n : ℕ) :
    convPower p (n + 1) = (convPower p n).bind (fun γ₁ ↦ p.map (fun γ₂ ↦ γ₁ * γ₂)) := rfl

theorem convPower_succ_eq_measureConv {Γ : Type*} [Mul Γ] [One Γ] [MeasurableSpace Γ]
    (p : Measure Γ) (n : ℕ) :
    convPower p (n + 1) = measureConv (convPower p n) p := rfl

section ConvPowerProps

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem convPower_one (p : Measure Γ) : convPower p 1 = p := by
  rw [convPower_succ_eq_measureConv, convPower_zero, measureConv_dirac_left]

instance instIsProbabilityMeasureConvPower (p : Measure Γ) [IsProbabilityMeasure p] (n : ℕ) :
    IsProbabilityMeasure (convPower p n) := by
  induction n with
  | zero =>
    rw [convPower_zero]
    infer_instance
  | succ n _ =>
    rw [convPower_succ_eq_measureConv]
    infer_instance

theorem convPower_add (p : Measure Γ) (m n : ℕ) :
    convPower p (m + n) = measureConv (convPower p m) (convPower p n) := by
  induction n generalizing m with
  | zero =>
    simp
  | succ n ih =>
    rw [← add_assoc, convPower_succ_eq_measureConv, ih m,
      convPower_succ_eq_measureConv p n, measureConv_assoc]

theorem convPower_succ_comm (p : Measure Γ) (n : ℕ) :
    measureConv (convPower p n) p = measureConv p (convPower p n) := by
  calc
    measureConv (convPower p n) p = convPower p (n + 1) := (convPower_succ_eq_measureConv p n).symm
    _ = convPower p (1 + n) := by rw [add_comm]
    _ = measureConv (convPower p 1) (convPower p n) := convPower_add p 1 n
    _ = measureConv p (convPower p n) := by rw [convPower_one]

theorem IsSymmetricMeasure.convPower {p : Measure Γ} (hp : IsSymmetricMeasure p) (n : ℕ) :
    IsSymmetricMeasure (convPower p n) := by
  induction n with
  | zero =>
    intro γ
    rw [convPower_zero]
    by_cases h : γ = 1
    · subst h
      simp
    · have h1 : (1 : Γ) ∉ ({γ} : Set Γ) := Set.mem_singleton_iff.not.mpr (Ne.symm h)
      have h2 : (1 : Γ) ∉ ({γ⁻¹} : Set Γ) :=
        Set.mem_singleton_iff.not.mpr (Ne.symm (inv_ne_one.mpr h))
      simp [Measure.dirac_apply', h1, h2]
  | succ n ih =>
    intro γ
    nth_rw 1 [convPower_succ_eq_measureConv, convPower_succ_comm, measureConv_singleton]
    nth_rw 1 [convPower_succ_eq_measureConv, measureConv_singleton]
    have hinj : Function.Injective (fun η₁ : Γ ↦ γ⁻¹ * η₁) := mul_right_injective γ⁻¹
    have hsurj : Function.Surjective (fun η₁ : Γ ↦ γ⁻¹ * η₁) := fun x ↦ ⟨γ * x, by simp⟩
    let e : Γ ≃ Γ := Equiv.ofBijective (fun η₁ : Γ ↦ γ⁻¹ * η₁) ⟨hinj, hsurj⟩
    rw [← e.tsum_eq]
    congr 1
    ext η₁
    change (_root_.ProbabilityTheory.convPower p n) {(γ⁻¹ * η₁)⁻¹ * γ⁻¹} * p {γ⁻¹ * η₁} =
      p {η₁⁻¹ * γ} * (_root_.ProbabilityTheory.convPower p n) {η₁}
    have harg1 : (γ⁻¹ * η₁)⁻¹ * γ⁻¹ = η₁⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    have harg2 : p {γ⁻¹ * η₁} = p {η₁⁻¹ * γ} := by
      rw [← hp.apply_inv (γ⁻¹ * η₁), mul_inv_rev, inv_inv]
    rw [harg1, ih.apply_inv η₁, harg2, mul_comm]

theorem exists_pos_convPower_singleton {p : Measure Γ} [IsProbabilityMeasure p]
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) (γ : Γ) :
    ∃ n ≥ 1, (convPower p n) {γ} ≠ 0 := by
  let S : Set Γ := {g : Γ | p {g} ≠ 0}
  let H : Subgroup Γ :=
    { carrier := {x : Γ | ∃ n ≥ 1, (convPower p n) {x} ≠ 0}
      mul_mem' := by
        rintro x y ⟨nx, hnx, hx⟩ ⟨ny, hny, hy⟩
        refine ⟨nx + ny, by omega, fun hzero ↦ ?_⟩
        rw [convPower_add, measureConv_singleton] at hzero
        have hterm := le_tsum (f := fun z : Γ ↦ (convPower p ny) {z⁻¹ * (x * y)} *
          (convPower p nx) {z}) x
        rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at hterm
        simp only [inv_mul_cancel_left] at hterm
        rcases hterm with hy' | hx'
        · exact hy hy'
        · exact hx hx'
      one_mem' := by
        have hex : ∃ g : Γ, p {g} ≠ 0 := by
          by_contra hall
          push Not at hall
          have huniv : p Set.univ = 0 := by
            rw [← Measure.sum_smul_dirac p]
            simp [hall]
          exact one_ne_zero (measure_univ.symm.trans huniv)
        obtain ⟨g, hg⟩ := hex
        have hg_inv : p {g⁻¹} ≠ 0 := by rwa [hsym.apply_inv]
        refine ⟨1 + 1, by omega, fun hzero ↦ ?_⟩
        rw [convPower_add, convPower_one, measureConv_singleton] at hzero
        have hterm := le_tsum (f := fun z : Γ ↦ p {z⁻¹ * 1} * p {z}) g
        rw [hzero, nonpos_iff_eq_zero, mul_eq_zero, mul_one] at hterm
        rcases hterm with h1 | h2
        · exact hg_inv h1
        · exact hg h2
      inv_mem' := by
        rintro x ⟨n, hn, hx⟩
        refine ⟨n, hn, ?_⟩
        rwa [(hsym.convPower n).apply_inv] }
  have hSH : Subgroup.closure S ≤ H := by
    refine (Subgroup.closure_le H).mpr fun g hg ↦ ⟨1, le_rfl, ?_⟩
    rw [convPower_one]
    exact hg
  exact hSH (hgen.mem_closure γ)

end ConvPowerProps

/-- The right random walk `Z_n(ω) = ω_0 * ω_1 * ... * ω_{n-1}` on `ℕ → Γ`. -/
def groupWalk {Γ : Type*} [Mul Γ] [One Γ] : ℕ → (ℕ → Γ) → Γ
  | 0, _ => 1
  | n + 1, ω => groupWalk n ω * ω n

@[simp]
theorem groupWalk_zero {Γ : Type*} [Mul Γ] [One Γ] (ω : ℕ → Γ) : groupWalk 0 ω = 1 := rfl

@[simp]
theorem groupWalk_succ {Γ : Type*} [Mul Γ] [One Γ] (n : ℕ) (ω : ℕ → Γ) :
    groupWalk (n + 1) ω = groupWalk n ω * ω n := rfl

theorem groupWalk_add {Γ : Type*} [Monoid Γ] (m n : ℕ) (ω : ℕ → Γ) :
    groupWalk (m + n) ω = groupWalk m ω * groupWalk n (fun k ↦ ω (m + k)) := by
  induction n with
  | zero =>
    rw [add_zero, groupWalk_zero, mul_one]
  | succ n ih =>
    rw [← add_assoc, groupWalk_succ, ih, groupWalk_succ, mul_assoc]

theorem measurable_groupWalk {Γ : Type*} [Monoid Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] (n : ℕ) :
    Measurable (groupWalk n : (ℕ → Γ) → Γ) := by
  induction n with
  | zero =>
    have h0 : (groupWalk 0 : (ℕ → Γ) → Γ) = fun _ ↦ 1 := rfl
    rw [h0]
    exact measurable_const
  | succ n ih =>
    have hs : (groupWalk (n + 1) : (ℕ → Γ) → Γ) = fun ω ↦ groupWalk n ω * ω n := rfl
    rw [hs]
    exact (measurable_of_countable (fun x : Γ × Γ ↦ x.1 * x.2)).comp
      (ih.prodMk (measurable_pi_apply n))

theorem map_groupWalk_infinitePi {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ p)).map (groupWalk n) = convPower p n := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  change P.map (groupWalk n) = convPower p n
  induction n with
  | zero =>
    have h0 : (groupWalk 0 : (ℕ → Γ) → Γ) = fun _ ↦ 1 := funext groupWalk_zero
    rw [h0, Measure.map_const]
    simp
  | succ n ih =>
    have hind : IndepFun (groupWalk n) (fun ω : ℕ → Γ ↦ ω n) P := by
      have hsub : IndepFun (fun ω (i : Fin n) ↦ ω i) (fun ω ↦ ω n) P :=
        (iIndepFun_infinitePi (X := fun _ (x : Γ) ↦ x) (fun _ ↦ measurable_id)).indepFun_prefix
          measurable_pi_apply n
      have hfactor : (groupWalk n : (ℕ → Γ) → Γ) =
          (fun f : Fin n → Γ ↦ (List.ofFn f).prod) ∘ (fun ω (i : Fin n) ↦ ω i) := by
        suffices ∀ m (ω : ℕ → Γ), groupWalk m ω = (List.ofFn fun i : Fin m ↦ ω i).prod from
          funext (this n)
        intro m ω
        induction m with
        | zero => simp
        | succ k ihk =>
          simp only [groupWalk_succ, List.ofFn_succ', List.concat_eq_append,
            List.prod_append, List.prod_singleton, Fin.val_castSucc, Fin.val_last] at ihk ⊢
          rw [ihk]
      rw [hfactor]
      exact hsub.comp (measurable_of_countable _) measurable_id
    have hprod : P.map (fun ω ↦ (groupWalk n ω, ω n)) = (convPower p n).prod p := by
      rw [hind.map_prod_eq_prod_map_map (measurable_groupWalk n).aemeasurable
        (measurable_pi_apply n).aemeasurable, ih, Measure.infinitePi_map_eval]
    have hcomp : (groupWalk (n + 1) : (ℕ → Γ) → Γ) =
        (fun x : Γ × Γ ↦ x.1 * x.2) ∘ (fun ω ↦ (groupWalk n ω, ω n)) :=
      funext (groupWalk_succ n)
    rw [hcomp, ← Measure.map_map (measurable_of_countable _)
      ((measurable_groupWalk n).prodMk (measurable_pi_apply n)), hprod,
      convPower_succ_eq_measureConv, measureConv_def]
    refine Measure.ext_of_singleton fun γ ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton γ),
      Measure.bind_apply (MeasurableSet.singleton γ) (measurable_of_countable _).aemeasurable,
      Measure.prod_apply (measurable_of_countable _ (MeasurableSet.singleton γ))]
    congr 1
    ext γ₁
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton γ)]
    rfl

theorem exists_pos_prob_groupWalk_eq {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {p : Measure Γ} [IsProbabilityMeasure p]
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) (γ : Γ) :
    ∃ n ≥ 1, (Measure.infinitePi (fun _ : ℕ ↦ p)) {ω | groupWalk n ω = γ} ≠ 0 := by
  obtain ⟨n, hn, hpos⟩ := exists_pos_convPower_singleton hsym hgen γ
  refine ⟨n, hn, ?_⟩
  rw [← map_groupWalk_infinitePi p n,
    Measure.map_apply (measurable_groupWalk n) (MeasurableSet.singleton γ)] at hpos
  exact hpos

end ConvolutionPowersAndWalk

section StationaryAndPoissonTransform

/-- A measure `m` on a measurable `Γ`-space `B` is `p`-stationary if both `p` and `m` are
probability measures and `∫⁻ γ, m ((fun b ↦ γ • b) ⁻¹' E) ∂p = m E` for all measurable `E`. -/
abbrev IsStationaryActionMeasure {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] (p : Measure Γ) (m : Measure B) : Prop :=
  Dynamics.IsStationaryMeasure p m

private theorem null_preimage_of_isStationaryActionMeasure {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ} {m : Measure B}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    (hm : IsStationaryActionMeasure p m) (γ : Γ) {E : Set B} (hE : MeasurableSet E)
    (hE0 : m E = 0) : m ((fun b : B ↦ γ • b) ⁻¹' E) = 0 := by
  have hmeas : ∀ g : Γ, Measurable (fun b : B ↦ g • b) := measurable_const_smul
  let H : Subgroup Γ :=
    { carrier := {g : Γ |
        (∀ F : Set B, MeasurableSet F → m F = 0 → m ((fun b : B ↦ g • b) ⁻¹' F) = 0) ∧
        (∀ F : Set B, MeasurableSet F → m F = 0 → m ((fun b : B ↦ g⁻¹ • b) ⁻¹' F) = 0)}
      one_mem' := ⟨fun F _ hF0 ↦ by simpa using hF0, fun F _ hF0 ↦ by simpa using hF0⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, hg₁_inv⟩ ⟨hg₂, hg₂_inv⟩
        refine ⟨fun F hF hF0 ↦ ?_, fun F hF hF0 ↦ ?_⟩
        · have hpre : (fun b : B ↦ (g₁ * g₂) • b) ⁻¹' F =
              (fun b : B ↦ g₂ • b) ⁻¹' ((fun b : B ↦ g₁ • b) ⁻¹' F) := by
            ext b
            simp [mul_smul]
          rw [hpre]
          exact hg₂ _ (hF.preimage (hmeas g₁)) (hg₁ F hF hF0)
        · have hpre : (fun b : B ↦ (g₁ * g₂)⁻¹ • b) ⁻¹' F =
              (fun b : B ↦ g₁⁻¹ • b) ⁻¹' ((fun b : B ↦ g₂⁻¹ • b) ⁻¹' F) := by
            ext b
            simp [mul_inv_rev, mul_smul]
          rw [hpre]
          exact hg₁_inv _ (hF.preimage (hmeas g₂⁻¹)) (hg₂_inv F hF hF0)
      inv_mem' := by
        rintro g ⟨hg, hg_inv⟩
        exact ⟨hg_inv, fun F hF hF0 ↦ by simpa using hg F hF hF0⟩ }
  have hstep : ∀ g : Γ, p {g} ≠ 0 →
      ∀ F : Set B, MeasurableSet F → m F = 0 → m ((fun b : B ↦ g • b) ⁻¹' F) = 0 := by
    intro g hg F hF hF0
    have hsum : ∑' x : Γ, m ((fun b : B ↦ x • b) ⁻¹' F) * p {x} = 0 := by
      rw [← lintegral_countable', hm.lintegral_preimage_eq hF, hF0]
    have hle := le_tsum (f := fun x : Γ ↦ m ((fun b : B ↦ x • b) ⁻¹' F) * p {x}) g
    rw [hsum, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_right hg
  have hSH : Subgroup.closure {g : Γ | p {g} ≠ 0} ≤ H := by
    refine (Subgroup.closure_le H).mpr fun g hg ↦ ⟨hstep g hg, hstep g⁻¹ ?_⟩
    rwa [hsym.apply_inv]
  exact (hSH (hgen.mem_closure γ)).1 E hE hE0

theorem IsStationaryActionMeasure.quasiMeasurePreserving {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ} {m : Measure B}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    (hm : IsStationaryActionMeasure p m) (γ : Γ) :
    QuasiMeasurePreserving (fun b : B ↦ γ • b) m m := by
  refine ⟨(measurable_const_smul γ).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_smul γ) hE]
  exact null_preimage_of_isStationaryActionMeasure hsym hgen hm γ hE hE0

theorem measurable_smul_prod_of_countable {Γ B : Type*} [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B] [SMul Γ B]
    [MeasurableConstSMul Γ B] :
    Measurable (fun x : Γ × B ↦ x.1 • x.2) := by
  intro s hs
  have hpre : (fun x : Γ × B ↦ x.1 • x.2) ⁻¹' s =
      ⋃ γ : Γ, ({γ} : Set Γ) ×ˢ ((fun b : B ↦ γ • b) ⁻¹' s) := by
    ext ⟨γ, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun γ ↦
    (MeasurableSet.singleton γ).prod (hs.preimage (measurable_const_smul γ))

private theorem map_prod_smul_eq_of_isStationaryActionMeasure {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ} {m : Measure B}
    (hm : IsStationaryActionMeasure p m) :
    (p.prod m).map (fun x : Γ × B ↦ x.1 • x.2) = m := by
  have : IsProbabilityMeasure p := hm.isProbabilityMeasure_left
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_smul_prod_of_countable hE,
    Measure.prod_apply (hE.preimage measurable_smul_prod_of_countable)]
  have hslice : ∀ γ : Γ, Prod.mk γ ⁻¹' ((fun x : Γ × B ↦ x.1 • x.2) ⁻¹' E) =
      (fun b : B ↦ γ • b) ⁻¹' E := fun _ ↦ rfl
  simp_rw [hslice]
  exact hm.lintegral_preimage_eq hE

theorem IsStationaryActionMeasure.integral_smul {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ} {m : Measure B}
    (hm : IsStationaryActionMeasure p m) {g : B → ℝ} (hg_meas : AEStronglyMeasurable g m)
    (hg_int : Integrable (fun x : Γ × B ↦ g (x.1 • x.2)) (p.prod m)) :
    ∫ γ : Γ, (∫ b : B, g (γ • b) ∂m) ∂p = ∫ b : B, g b ∂m := by
  have : IsProbabilityMeasure p := hm.isProbabilityMeasure_left
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  have hmap := map_prod_smul_eq_of_isStationaryActionMeasure hm
  have hg_meas_map :
      AEStronglyMeasurable g ((p.prod m).map (fun x : Γ × B ↦ x.1 • x.2)) := by
    rw [hmap]
    exact hg_meas
  calc
    ∫ γ : Γ, (∫ b : B, g (γ • b) ∂m) ∂p
      = ∫ x : Γ × B, g (x.1 • x.2) ∂(p.prod m) :=
        (integral_prod (fun x : Γ × B ↦ g (x.1 • x.2)) hg_int).symm
    _ = ∫ b : B, g b ∂((p.prod m).map (fun x : Γ × B ↦ x.1 • x.2)) :=
        (integral_map measurable_smul_prod_of_countable.aemeasurable hg_meas_map).symm
    _ = ∫ b : B, g b ∂m := by rw [hmap]

theorem IsStationaryActionMeasure.integral_smul_of_bounded {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ} {m : Measure B}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    (hm : IsStationaryActionMeasure p m) {g : B → ℝ}
    (hg_meas : AEStronglyMeasurable g m) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ᵐ b ∂m, |g b| ≤ C) :
    ∫ γ : Γ, (∫ b : B, g (γ • b) ∂m) ∂p = ∫ b : B, g b ∂m := by
  have : IsProbabilityMeasure p := hm.isProbabilityMeasure_left
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  let g₀ : B → ℝ := hg_meas.mk g
  let g₁ : B → ℝ := fun b ↦ max (-C) (min C (g₀ b))
  have hg₁_meas : Measurable g₁ :=
    measurable_const.max (measurable_const.min hg_meas.stronglyMeasurable_mk.measurable)
  have hg₁_bdd : ∀ b : B, |g₁ b| ≤ C := by
    intro b
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩
  have hgg₁ : g =ᵐ[m] g₁ := by
    filter_upwards [hg_meas.ae_eq_mk, hg_bdd] with b hb_eq hb_bdd
    dsimp only [g₁, g₀]
    rw [← hb_eq]
    rw [abs_le] at hb_bdd
    simp only [min_eq_right hb_bdd.2, max_eq_right hb_bdd.1]
  have hsmul_ae : ∀ γ : Γ, (fun b : B ↦ g (γ • b)) =ᵐ[m] (fun b : B ↦ g₁ (γ • b)) :=
    fun γ ↦ (hm.quasiMeasurePreserving hsym hgen γ).ae_eq_comp hgg₁
  have hint_prod : Integrable (fun x : Γ × B ↦ g₁ (x.1 • x.2)) (p.prod m) :=
    Integrable.of_bound (hg₁_meas.comp measurable_smul_prod_of_countable).aestronglyMeasurable
      C (ae_of_all _ fun x ↦ hg₁_bdd (x.1 • x.2))
  calc
    ∫ γ : Γ, (∫ b : B, g (γ • b) ∂m) ∂p
      = ∫ γ : Γ, (∫ b : B, g₁ (γ • b) ∂m) ∂p := by
        congr 1
        ext γ
        exact integral_congr_ae (hsmul_ae γ)
    _ = ∫ b : B, g₁ b ∂m := hm.integral_smul hg₁_meas.aestronglyMeasurable hint_prod
    _ = ∫ b : B, g b ∂m := integral_congr_ae hgg₁.symm

/-- A `p`-stationary measure `m` on a measurable `Γ`-space `B` is ergodic if every `p`-a.e.
`m`-invariant measurable subset of `B` has measure `0` or `1`. -/
abbrev IsErgodicStationaryMeasure {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] (p : Measure Γ) (m : Measure B) : Prop :=
  Dynamics.IsStationaryErgodicMeasure p m

theorem IsErgodicStationaryMeasure.measure_eq_zero_or_one_of_forall_smul_ae_eq {Γ B : Type*}
    [Group Γ] [MeasurableSpace Γ] [MeasurableSpace B] [MulAction Γ B]
    {p : Measure Γ} {m : Measure B} (h : IsErgodicStationaryMeasure p m)
    {E : Set B} (hE : MeasurableSet E)
    (hinv : ∀ γ : Γ, ((fun b : B ↦ γ • b) ⁻¹' E : Set B) =ᵐ[m] E) : m E = 0 ∨ m E = 1 :=
  h.measure_eq_zero_or_one hE (ae_of_all p hinv)

theorem IsErgodicStationaryMeasure.measure_eq_zero_or_one_of_forall_smul_eq {Γ B : Type*}
    [Group Γ] [MeasurableSpace Γ] [MeasurableSpace B] [MulAction Γ B]
    {p : Measure Γ} {m : Measure B} (h : IsErgodicStationaryMeasure p m)
    {E : Set B} (hE : MeasurableSet E)
    (hinv : ∀ γ : Γ, (fun b : B ↦ γ • b) ⁻¹' E = E) : m E = 0 ∨ m E = 1 :=
  h.measure_eq_zero_or_one_of_forall_smul_ae_eq hE fun γ ↦ by rw [hinv γ]

theorem isErgodicStationaryMeasure_iff_forall_smul_ae_eq {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [MeasurableSpace B]
    [MulAction Γ B] [MeasurableConstSMul Γ B] {p : Measure Γ}
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) (m : Measure B) :
    IsErgodicStationaryMeasure p m ↔ IsStationaryActionMeasure p m ∧
      ∀ E : Set B, MeasurableSet E →
        (∀ γ : Γ, ((fun b : B ↦ γ • b) ⁻¹' E : Set B) =ᵐ[m] E) → m E = 0 ∨ m E = 1 := by
  refine ⟨fun h ↦ ⟨h.isStationaryMeasure,
      fun E hE hinv ↦ h.measure_eq_zero_or_one_of_forall_smul_ae_eq hE hinv⟩,
    fun ⟨hm, herg⟩ ↦ Dynamics.isStationaryErgodicMeasure_iff.mpr
      ⟨hm, fun E hE hae ↦ herg E hE fun γ ↦ ?_⟩⟩
  have hqmp := hm.quasiMeasurePreserving hsym hgen
  let H : Subgroup Γ :=
    { carrier := {g : Γ | ((fun b : B ↦ g • b) ⁻¹' E : Set B) =ᵐ[m] E}
      one_mem' := by simp
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        change ((fun b : B ↦ (g₁ * g₂) • b) ⁻¹' E : Set B) =ᵐ[m] E
        have hpre : ((fun b : B ↦ (g₁ * g₂) • b) ⁻¹' E : Set B) =
            (fun b : B ↦ g₂ • b) ⁻¹' ((fun b : B ↦ g₁ • b) ⁻¹' E) := by
          ext b
          simp [mul_smul]
        rw [hpre]
        exact ((hqmp g₂).preimage_ae_eq hg₁).trans hg₂
      inv_mem' := by
        intro g hg
        change ((fun b : B ↦ g⁻¹ • b) ⁻¹' E : Set B) =ᵐ[m] E
        have hpre : E = (fun b : B ↦ g⁻¹ • b) ⁻¹' ((fun b : B ↦ g • b) ⁻¹' E) := by
          ext b
          simp only [Set.mem_preimage, smul_inv_smul]
        have h1 : (fun b : B ↦ g⁻¹ • b) ⁻¹' ((fun b : B ↦ g • b) ⁻¹' E) =ᵐ[m]
            (fun b : B ↦ g⁻¹ • b) ⁻¹' E :=
          (hqmp g⁻¹).preimage_ae_eq hg
        rw [← hpre] at h1
        exact h1.symm }
  have hS : ∀ g ∈ ({x : Γ | p {x} ≠ 0} : Set Γ), g ∈ H := by
    intro g hg
    by_contra hnot
    have hsub : ({g} : Set Γ) ⊆ {x : Γ | ¬ ((fun b : B ↦ x • b) ⁻¹' E : Set B) =ᵐ[m] E} :=
      Set.singleton_subset_iff.mpr hnot
    exact hg (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) zero_le)
  exact (Subgroup.closure_le H).mpr hS (hgen.mem_closure γ)

/-- The Poisson transform `(𝒫_m f)(γ) = ∫ b, f (γ • b) ∂m` for `f ∈ L^∞(B, m)`. -/
def poissonTransform {Γ B : Type*} [SMul Γ B] [MeasurableSpace B]
    (m : Measure B) (f : Lp ℝ ⊤ m) (γ : Γ) : ℝ :=
  ∫ b, f (γ • b) ∂m

theorem poissonTransform_def {Γ B : Type*} [SMul Γ B] [MeasurableSpace B]
    (m : Measure B) (f : Lp ℝ ⊤ m) (γ : Γ) :
    poissonTransform m f γ = ∫ b, f (γ • b) ∂m := rfl

@[simp, grind =]
theorem poissonTransform_apply {Γ B : Type*} [SMul Γ B] [MeasurableSpace B]
    (m : Measure B) (f : Lp ℝ ⊤ m) (γ : Γ) :
    poissonTransform m f γ = ∫ b, f (γ • b) ∂m := rfl

theorem ae_abs_le_norm_lp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, |f x| ≤ ‖f‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact ae_le_eLpNormEssSup
  filter_upwards [h1] with x hx
  rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), ← Real.eNorm_eq_ofReal_abs]
  exact hx

section PoissonTransformProps

variable {Γ B : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [MeasurableSpace B] [MulAction Γ B] [MeasurableConstSMul Γ B]
  {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
  {m : Measure B} (hm : IsStationaryActionMeasure p m)

include hsym hgen hm in
private theorem ae_abs_le_norm_smul (f : Lp ℝ ⊤ m) (γ : Γ) :
    ∀ᵐ b ∂m, |f (γ • b)| ≤ ‖f‖ :=
  (hm.quasiMeasurePreserving hsym hgen γ).ae (ae_abs_le_norm_lp m f)

include hsym hgen hm in
private theorem integrable_smul_lp (f : Lp ℝ ⊤ m) (γ : Γ) :
    Integrable (fun b : B ↦ f (γ • b)) m := by
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  exact Integrable.of_bound
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_const_smul γ)).aestronglyMeasurable
    ‖f‖ (ae_abs_le_norm_smul hsym hgen hm f γ)

include hsym hgen hm in
theorem abs_poissonTransform_le (f : Lp ℝ ⊤ m) (γ : Γ) :
    |poissonTransform m f γ| ≤ ‖f‖ := by
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  rw [poissonTransform_apply]
  have hbdd : ∀ᵐ b : B ∂m, ‖f (γ • b)‖ ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ae_abs_le_norm_smul hsym hgen hm f γ
  have h := norm_integral_le_of_norm_le_const hbdd
  simpa [Real.norm_eq_abs] using h

include hsym hgen hm in
theorem poissonTransform_add (f g : Lp ℝ ⊤ m) :
    poissonTransform (Γ := Γ) m (f + g) =
      poissonTransform (Γ := Γ) m f + poissonTransform (Γ := Γ) m g := by
  ext γ
  simp only [poissonTransform_apply, Pi.add_apply]
  have hcoe := Lp.coeFn_add f g
  have hae : (fun b : B ↦ (f + g) (γ • b)) =ᵐ[m] (fun b : B ↦ f (γ • b) + g (γ • b)) :=
    (hm.quasiMeasurePreserving hsym hgen γ).ae_eq_comp hcoe
  rw [integral_congr_ae hae,
    integral_add (integrable_smul_lp hsym hgen hm f γ) (integrable_smul_lp hsym hgen hm g γ)]

include hsym hgen hm in
theorem poissonTransform_smul (c : ℝ) (f : Lp ℝ ⊤ m) :
    poissonTransform (Γ := Γ) m (c • f) = c • poissonTransform (Γ := Γ) m f := by
  ext γ
  simp only [poissonTransform_apply, Pi.smul_apply, smul_eq_mul]
  have hcoe := Lp.coeFn_smul c f
  have hae : (fun b : B ↦ (c • f) (γ • b)) =ᵐ[m] (fun b : B ↦ c * f (γ • b)) :=
    (hm.quasiMeasurePreserving hsym hgen γ).ae_eq_comp hcoe
  rw [integral_congr_ae hae, integral_const_mul]

include hsym hgen hm in
theorem isRightHarmonic_poissonTransform (f : Lp ℝ ⊤ m) :
    IsRightHarmonic p (poissonTransform m f) := by
  have : IsProbabilityMeasure p := hm.isProbabilityMeasure_left
  refine ⟨fun γ ↦ Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun γ' ↦ abs_poissonTransform_le hsym hgen hm f (γ * γ')), funext fun γ ↦ ?_⟩
  simp only [rightConv_apply, poissonTransform_apply]
  let g : B → ℝ := fun b ↦ f (γ • b)
  have hg_meas : AEStronglyMeasurable g m :=
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_const_smul γ)).aestronglyMeasurable
  have hg_bdd : ∀ᵐ b ∂m, |g b| ≤ ‖f‖ := ae_abs_le_norm_smul hsym hgen hm f γ
  have hint := hm.integral_smul_of_bounded hsym hgen hg_meas (norm_nonneg f) hg_bdd
  simpa only [g, mul_smul] using hint

/-- The Poisson transform as a continuous linear map `Lp ℝ ⊤ m →L[ℝ] BoundedRightHarmonic Γ p`. -/
def poissonTransformCLM : Lp ℝ ⊤ m →L[ℝ] BoundedRightHarmonic Γ p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨poissonTransform m f, isRightHarmonic_poissonTransform hsym hgen hm f,
          ⟨‖f‖, abs_poissonTransform_le hsym hgen hm f⟩⟩
      map_add' := fun f g ↦ by ext γ; exact congr_fun (poissonTransform_add hsym hgen hm f g) γ
      map_smul' := fun c f ↦ by ext γ; exact congr_fun (poissonTransform_smul hsym hgen hm c f) γ }
    1
    (fun f ↦ by
      rw [one_mul]
      exact (BoundedRightHarmonic.norm_le_iff _ (norm_nonneg f)).2
        (abs_poissonTransform_le hsym hgen hm f))

@[simp]
theorem poissonTransformCLM_apply (f : Lp ℝ ⊤ m) (γ : Γ) :
    poissonTransformCLM hsym hgen hm f γ = poissonTransform m f γ := rfl

theorem norm_poissonTransformCLM_le (f : Lp ℝ ⊤ m) :
    ‖poissonTransformCLM hsym hgen hm f‖ ≤ ‖f‖ :=
  (BoundedRightHarmonic.norm_le_iff _ (norm_nonneg f)).2
    (abs_poissonTransform_le hsym hgen hm f)

/-- Upgrade `poissonTransformCLM` to a linear isometry when `‖f‖ ≤ ‖𝒫_m f‖` for all `f`. -/
def poissonTransformLI
    (hiso : ∀ f : Lp ℝ ⊤ m, ‖f‖ ≤ ‖poissonTransformCLM hsym hgen hm f‖) :
    Lp ℝ ⊤ m →ₗᵢ[ℝ] BoundedRightHarmonic Γ p where
  toLinearMap := (poissonTransformCLM hsym hgen hm).toLinearMap
  norm_map' f := le_antisymm (norm_poissonTransformCLM_le hsym hgen hm f) (hiso f)

@[simp]
theorem poissonTransformLI_apply
    (hiso : ∀ f : Lp ℝ ⊤ m, ‖f‖ ≤ ‖poissonTransformCLM hsym hgen hm f‖)
    (f : Lp ℝ ⊤ m) (γ : Γ) :
    poissonTransformLI hsym hgen hm hiso f γ = poissonTransform m f γ := rfl

end PoissonTransformProps

end StationaryAndPoissonTransform

end ProbabilityTheory

end

end
