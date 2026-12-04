module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

/-!
# Shannon–Khinchin Axiomatic Characterization of Discrete Entropy and Base-$D$ Rényi Continuity

Rational grid approximation of finite probability mass functions, sequential continuity and
partition grouping calculus for base-$D$ Shannon entropy, the Erdős–Khinchin monotone
multiplicative arithmetic function theorem, the universe-polymorphic Shannon–Khinchin uniqueness
theorem characterizing base-$2$ Shannon entropy via continuity, uniform monotonicity, and
coarse-graining, and base-$D$ Rényi entropy continuity at order $1$ together with a counterexample
separating independent-product additivity from coarse-graining.

## Main declarations

- `PMF.ratApproxNum`, `PMF.ratApprox`, `PMF.sum_ratApproxNum`, `PMF.toReal_ratApprox_apply`,
  `PMF.abs_toReal_ratApprox_sub_le`, `PMF.tendsto_toReal_ratApprox_succ`: rational grid
  approximations of finite probability mass functions.
- `InformationTheory.tendsto_pmfShannonEntropyReal_of_tendsto`,
  `InformationTheory.tendsto_pmfEntropyBase_of_tendsto`,
  `InformationTheory.pmfEntropyBase_uniformFintype`,
  `InformationTheory.pmfEntropyBase_uniformFintype_mono`,
  `InformationTheory.pmfEntropyBase_grouping`,
  `InformationTheory.pmfEntropyBase_two_uniformFintype_ulift_fin_two`,
  `InformationTheory.pmfEntropyBase_two_uniformFintype_fin_two`,
  `InformationTheory.pmfEntropyBase_two_uniformFintype_bool`: forward properties of base-$D$
  discrete Shannon entropy.
- `InformationTheory.eq_mul_log_of_mono_mul`,
  `InformationTheory.khinchin_pure_eq_zero`,
  `InformationTheory.khinchin_map_of_injective`,
  `InformationTheory.khinchin_restrictSupport_eq`,
  `InformationTheory.eq_mul_pmfEntropyBase_two_of_khinchin`,
  `InformationTheory.eq_pmfEntropyBase_two_of_khinchin`,
  `InformationTheory.eq_pmfEntropyBase_two_of_khinchin_type`: Erdős–Khinchin arithmetic lemma and
  Shannon–Khinchin uniqueness theorems.
- `InformationTheory.pmfRenyiEntropyBase`, `InformationTheory.pmfRenyiEntropyBase_prod`,
  `InformationTheory.pmfRenyiEntropyBase_uniformFintype`,
  `InformationTheory.tendsto_pmfRenyiEntropyBase_one`,
  `InformationTheory.exists_pmfRenyiEntropyBase_two_not_grouping`: real-valued base-$D$ Rényi
  entropy, continuity at order $1$, and strict separation from coarse-graining.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace PMF

section RationalApproximation

variable {X : Type*} [Fintype X]

private lemma sum_toReal_eq_one (p : PMF X) : ∑ x : X, (p x).toReal = 1 := by
  have hsum : ∑ x : X, p x = 1 := (hasSum_fintype p).unique p.property
  have htop : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ∞ := fun x _ ↦ p.apply_ne_top x
  have h := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_sum htop, ENNReal.toReal_one] at h

private lemma sum_erase_floor_le (p : PMF X) (N : ℕ) (x₀ : X) :
    (by classical exact
      ∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊) ≤ N := by
  classical
  have hle :
      ((∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.cast_sum]
    calc
      ∑ y ∈ Finset.univ.erase x₀, (⌊(N : ℝ) * (p y).toReal⌋₊ : ℝ)
          ≤ ∑ y ∈ Finset.univ.erase x₀, (N : ℝ) * (p y).toReal := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact Nat.floor_le (by positivity)
      _ = (N : ℝ) * ∑ y ∈ Finset.univ.erase x₀, (p y).toReal := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * ∑ y : X, (p y).toReal :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg)
              (Nat.cast_nonneg N)
      _ = (N : ℝ) := by rw [sum_toReal_eq_one, mul_one]
  exact Nat.cast_le.mp hle

/-- Integer numerator counts summing to `N` that approximate a finite `p : PMF X` on the rational
grid with denominator `N`. -/
def ratApproxNum (p : PMF X) (N : ℕ) (x : X) : ℕ := by
  classical
  let x₀ : X := Classical.choose p.support_nonempty
  exact if x = x₀ then
    N - ∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊
  else
    ⌊(N : ℝ) * (p x).toReal⌋₊

/-- Definitional unfolding of `PMF.ratApproxNum`. -/
lemma ratApproxNum_def (p : PMF X) (N : ℕ) (x : X) :
    ratApproxNum p N x = (by
      classical
      let x₀ : X := Classical.choose p.support_nonempty
      exact if x = x₀ then
        N - ∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊
      else
        ⌊(N : ℝ) * (p x).toReal⌋₊) := by
  rfl

/-- The integer numerator counts `PMF.ratApproxNum p N` sum to `N`. -/
@[simp]
theorem sum_ratApproxNum (p : PMF X) (N : ℕ) : ∑ x : X, ratApproxNum p N x = N := by
  classical
  let x₀ : X := Classical.choose p.support_nonempty
  have hx₀ : x₀ ∈ (Finset.univ : Finset X) := Finset.mem_univ x₀
  rw [← Finset.add_sum_erase Finset.univ _ hx₀]
  have hhead : ratApproxNum p N x₀ =
      N - ∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊ := by
    simp [ratApproxNum_def, x₀]
  have htail : ∑ y ∈ Finset.univ.erase x₀, ratApproxNum p N y =
      ∑ y ∈ Finset.univ.erase x₀, ⌊(N : ℝ) * (p y).toReal⌋₊ := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
    simp [ratApproxNum_def, x₀, hne]
  rw [hhead, htail]
  exact Nat.sub_add_cancel (sum_erase_floor_le p N x₀)

/-- Rational grid approximation of `p : PMF X` with positive integer denominator `N`, assigning
mass `ratApproxNum p N x / N` to each `x : X`. -/
def ratApprox (p : PMF X) (N : ℕ) [NeZero N] : PMF X :=
  PMF.ofFintype (fun x ↦ (ratApproxNum p N x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_ratApproxNum]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N))

/-- Definitional unfolding of `PMF.ratApprox`. -/
lemma ratApprox_def (p : PMF X) (N : ℕ) [NeZero N] :
    ratApprox p N = PMF.ofFintype (fun x ↦ (ratApproxNum p N x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) (by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_ratApproxNum]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
        (ENNReal.natCast_ne_top N)) := by
  rfl

/-- Pointwise evaluation of `p.ratApprox N` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma ratApprox_apply (p : PMF X) (N : ℕ) [NeZero N] (x : X) :
    p.ratApprox N x = (ratApproxNum p N x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
  rfl

/-- Real-valued mass of `p.ratApprox N` at `x` equals `ratApproxNum p N x / N`. -/
theorem toReal_ratApprox_apply (p : PMF X) (N : ℕ) [NeZero N] (x : X) :
    (p.ratApprox N x).toReal = (ratApproxNum p N x : ℝ) / (N : ℝ) := by
  rw [ratApprox_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Uniform error bound between `p.ratApprox N` and `p`: every coordinate differs by at most
`|X| / N`. -/
theorem abs_toReal_ratApprox_sub_le (p : PMF X) (N : ℕ) [NeZero N] (x : X) :
    |(p.ratApprox N x).toReal - (p x).toReal| ≤ (Fintype.card X : ℝ) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let x₀ : X := Classical.choose p.support_nonempty
  have hoff : ∀ y ∈ Finset.univ.erase x₀,
      0 ≤ (p y).toReal - (p.ratApprox N y).toReal ∧
        (p y).toReal - (p.ratApprox N y).toReal ≤ 1 / (N : ℝ) := by
    intro y hy
    have hne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
    have hnum : ratApproxNum p N y = ⌊(N : ℝ) * (p y).toReal⌋₊ := by
      simp [ratApproxNum_def, x₀, hne]
    rw [toReal_ratApprox_apply, hnum]
    have hfl_le : (⌊(N : ℝ) * (p y).toReal⌋₊ : ℝ) ≤ (N : ℝ) * (p y).toReal :=
      Nat.floor_le (by positivity)
    have hlt_fl : (N : ℝ) * (p y).toReal - 1 < (⌊(N : ℝ) * (p y).toReal⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    constructor
    · rw [sub_nonneg, div_le_iff₀ hNpos]
      linarith
    · rw [le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
      linarith
  have hcard_pos : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by
    have : Nonempty X := ⟨x₀⟩
    exact_mod_cast Fintype.card_pos
  by_cases hx : x = x₀
  · subst hx
    have hdiff :
        (p.ratApprox N x₀).toReal - (p x₀).toReal =
          ∑ y ∈ Finset.univ.erase x₀, ((p y).toReal - (p.ratApprox N y).toReal) := by
      have h1 := sum_toReal_eq_one (p.ratApprox N)
      have h2 := sum_toReal_eq_one p
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)] at h1 h2
      have hsub :
          ∑ y ∈ Finset.univ.erase x₀, ((p y).toReal - (p.ratApprox N y).toReal) =
            (∑ y ∈ Finset.univ.erase x₀, (p y).toReal) -
              ∑ y ∈ Finset.univ.erase x₀, (p.ratApprox N y).toReal :=
        Finset.sum_sub_distrib _ _
      linarith
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun y hy ↦ (hoff y hy).1)]
    calc
      ∑ y ∈ Finset.univ.erase x₀, ((p y).toReal - (p.ratApprox N y).toReal)
          ≤ ∑ _y ∈ Finset.univ.erase x₀, (1 / (N : ℝ)) :=
            Finset.sum_le_sum fun y hy ↦ (hoff y hy).2
      _ = ((Finset.univ.erase x₀).card : ℝ) * (1 / (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card X : ℝ) / (N : ℝ) := by
            have hce : (Finset.univ.erase x₀).card ≤ Fintype.card X :=
              (Finset.card_erase_le).trans (by simp)
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hce) hNpos.le
  · have hy : x ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
    rw [abs_sub_comm, abs_of_nonneg (hoff x hy).1]
    exact (hoff x hy).2.trans (div_le_div_of_nonneg_right hcard_pos hNpos.le)

/-- Pointwise convergence of the rational grid approximations `p.ratApprox (n + 1)` to `p`. -/
theorem tendsto_toReal_ratApprox_succ (p : PMF X) (x : X) :
    Tendsto (fun n : ℕ ↦ (p.ratApprox (n + 1) x).toReal) atTop (𝓝 (p x).toReal) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_toReal_ratApprox_sub_le p (n + 1) x) ?_
  have hcast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop hcast

end RationalApproximation

end PMF

namespace InformationTheory

section ForwardAndContinuity

universe u
variable {ι X Y : Type*}

private lemma tendsto_sum_real {α : Type*} (s : Finset α) {l : Filter ι} {f : α → ι → ℝ}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hbt ih =>
      simp only [Finset.sum_insert hbt]
      exact (hf b (Finset.mem_insert_self b t)).add
        (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

/-- Continuity of `pmfShannonEntropyReal` on a finite type under pointwise convergence of
probability masses along any filter. -/
theorem tendsto_pmfShannonEntropyReal_of_tendsto [Fintype X] {l : Filter ι} {p : ι → PMF X}
    {q : PMF X} (hp : ∀ x : X, Tendsto (fun i ↦ (p i x).toReal) l (𝓝 (q x).toReal)) :
    Tendsto (fun i ↦ pmfShannonEntropyReal (p i)) l (𝓝 (pmfShannonEntropyReal q)) := by
  simp only [pmfShannonEntropyReal_def]
  exact tendsto_sum_real Finset.univ fun x _ ↦
    (Real.continuous_negMulLog.tendsto (q x).toReal).comp (hp x)

/-- Continuity of base-`D` Shannon entropy `pmfEntropyBase D` on a finite type under pointwise
convergence of probability masses along any filter. -/
theorem tendsto_pmfEntropyBase_of_tendsto [Fintype X] (D : ℕ) {l : Filter ι} {p : ι → PMF X}
    {q : PMF X} (hp : ∀ x : X, Tendsto (fun i ↦ (p i x).toReal) l (𝓝 (q x).toReal)) :
    Tendsto (fun i ↦ pmfEntropyBase D (p i)) l (𝓝 (pmfEntropyBase D q)) := by
  have h := (tendsto_pmfShannonEntropyReal_of_tendsto hp).div_const (Real.log D)
  simpa only [pmfEntropyBase_def, pmfShannonEntropyReal_def] using h

/-- Base-`D` Shannon entropy of the uniform distribution on a finite nonempty type `X` equals
`log |X| / log D`. -/
theorem pmfEntropyBase_uniformFintype [Fintype X] [Nonempty X] (D : ℕ) :
    pmfEntropyBase D (PMF.uniformFintype X) = Real.log (Fintype.card X) / Real.log D := by
  have hunif : pmfShannonEntropyReal (PMF.uniformFintype X) = Real.log (Fintype.card X) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, hunif]

/-- Monotonicity of base-`D` Shannon entropy on uniform distributions over finite sets of
increasing positive cardinality. -/
theorem pmfEntropyBase_uniformFintype_mono [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (D : ℕ) (hcard : Fintype.card X ≤ Fintype.card Y) :
    pmfEntropyBase D (PMF.uniformFintype X) ≤ pmfEntropyBase D (PMF.uniformFintype Y) := by
  rw [pmfEntropyBase_uniformFintype, pmfEntropyBase_uniformFintype]
  have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  exact div_le_div_of_nonneg_right (Real.log_le_log hXpos (Nat.cast_le.mpr hcard)) hlogD

/-- Partition grouping (coarse-graining) identity for base-`D` discrete Shannon entropy. -/
theorem pmfEntropyBase_grouping [Fintype X] [Fintype Y] (D : ℕ) (p : PMF X) (f : X → Y) :
    pmfEntropyBase D p = pmfEntropyBase D (p.map f) +
      ∑ y : Y, if hy : p.map f y ≠ 0 then
        (p.map f y).toReal * pmfEntropyBase D (p.fiberCond f y hy)
      else 0 := by
  have hg := congrArg (fun r : ℝ ↦ r / Real.log D) (pmfShannonEntropyReal_grouping p f)
  simp only [pmfEntropyBase_def, ← pmfShannonEntropyReal_def]
  rw [hg, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [mul_div_assoc]
  · simp

/-- Base-`2` Shannon entropy of the uniform distribution on `ULift.{u} (Fin 2)` equals `1` bit. -/
@[simp]
theorem pmfEntropyBase_two_uniformFintype_ulift_fin_two :
    pmfEntropyBase 2 (PMF.uniformFintype (ULift.{u} (Fin 2))) = 1 := by
  rw [pmfEntropyBase_uniformFintype, Fintype.card_ulift, Fintype.card_fin, Nat.cast_two,
    div_self (Real.log_pos one_lt_two).ne']

/-- Base-`2` Shannon entropy of the uniform distribution on `Fin 2` equals `1` bit. -/
@[simp]
theorem pmfEntropyBase_two_uniformFintype_fin_two :
    pmfEntropyBase 2 (PMF.uniformFintype (Fin 2)) = 1 := by
  rw [pmfEntropyBase_uniformFintype, Fintype.card_fin, Nat.cast_two,
    div_self (Real.log_pos one_lt_two).ne']

/-- Base-`2` Shannon entropy of the uniform distribution on `Bool` equals `1` bit. -/
@[simp]
theorem pmfEntropyBase_two_uniformFintype_bool :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  rw [pmfEntropyBase_uniformFintype, Fintype.card_bool, Nat.cast_two,
    div_self (Real.log_pos one_lt_two).ne']

end ForwardAndContinuity

section ErdosKhinchin

private lemma mono_on_pos_of_step {g : ℕ → ℝ} (hmono : ∀ n ≥ 1, g n ≤ g (n + 1)) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → g a ≤ g b := by
  intro a b ha hab
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih => exact ih.trans (hmono m (ha.trans ham))

private lemma apply_pow_of_mul {g : ℕ → ℝ} (hmul : ∀ m ≥ 1, ∀ n ≥ 1, g (m * n) = g m + g n)
    {n : ℕ} (hn : 1 ≤ n) : ∀ k : ℕ, g (n ^ k) = (k : ℝ) * g n
  | 0 => by
      have h1 : g (1 * 1) = g 1 + g 1 := hmul 1 le_rfl 1 le_rfl
      simp only [mul_one, pow_zero, Nat.cast_zero, zero_mul] at h1 ⊢
      linarith
  | k + 1 => by
      rw [pow_succ, hmul (n ^ k) (Nat.one_le_pow k n hn) n hn, apply_pow_of_mul hmul hn k,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Erdős–Khinchin monotone multiplicative lemma: any real-valued sequence `g : ℕ → ℝ` that is
nondecreasing on positive integers and converts multiplication into addition satisfies
`g n = g 2 * (log n / log 2)` for every `n ≥ 1`. -/
theorem eq_mul_log_of_mono_mul {g : ℕ → ℝ} (hmono : ∀ n ≥ 1, g n ≤ g (n + 1))
    (hmul : ∀ m ≥ 1, ∀ n ≥ 1, g (m * n) = g m + g n) {n : ℕ} (hn : 1 ≤ n) :
    g n = g 2 * (Real.log n / Real.log 2) := by
  have hg1 : g 1 = 0 := by
    have h1 := hmul 1 le_rfl 1 le_rfl
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [hg1]
  · have hg2_nonneg : 0 ≤ g 2 := by
      have := hmono 1 le_rfl
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hbound : ∀ m : ℕ,
        |g n - g 2 * (Real.log n / Real.log 2)| ≤ g 2 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      let r : ℕ := m + 1
      have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le m)
      have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hnr_ne : n ^ r ≠ 0 := pow_ne_zero r (by omega)
      let k : ℕ := Nat.log 2 (n ^ r)
      have hlo : 2 ^ k ≤ n ^ r := Nat.pow_log_le_self 2 hnr_ne
      have hhi : n ^ r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (n ^ r)
      have hg_lo : (k : ℝ) * g 2 ≤ (r : ℝ) * g n := by
        calc
          (k : ℝ) * g 2 = g (2 ^ k) := (apply_pow_of_mul hmul (by omega) k).symm
          _ ≤ g (n ^ r) := mono_on_pos_of_step hmono (Nat.one_le_pow k 2 (by omega)) hlo
          _ = (r : ℝ) * g n := apply_pow_of_mul hmul hn r
      have hg_hi : (r : ℝ) * g n ≤ ((k : ℝ) + 1) * g 2 := by
        calc
          (r : ℝ) * g n = g (n ^ r) := (apply_pow_of_mul hmul hn r).symm
          _ ≤ g (2 ^ (k + 1)) :=
              mono_on_pos_of_step hmono (Nat.one_le_pow r n hn) hhi.le
          _ = ((k + 1 : ℕ) : ℝ) * g 2 := apply_pow_of_mul hmul (by omega) (k + 1)
          _ = ((k : ℝ) + 1) * g 2 := by push_cast; rfl
      have hlo_real : ((2 : ℝ) ^ k) ≤ ((n : ℝ) ^ r) := by exact_mod_cast hlo
      have hhi_real : ((n : ℝ) ^ r) ≤ ((2 : ℝ) ^ (k + 1)) := by exact_mod_cast hhi.le
      have hlog_lo : (k : ℝ) * Real.log 2 ≤ (r : ℝ) * Real.log n := by
        have h := Real.log_le_log (by positivity) hlo_real
        rw [Real.log_pow, Real.log_pow] at h
        exact h
      have hlog_hi : (r : ℝ) * Real.log n ≤ ((k : ℝ) + 1) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) hhi_real
        rw [Real.log_pow, Real.log_pow] at h
        have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hk1] at h
        exact h
      have ht_lo : (k : ℝ) * g 2 ≤ (r : ℝ) * (g 2 * (Real.log n / Real.log 2)) := by
        have hmul_lo := mul_le_mul_of_nonneg_left hlog_lo (div_nonneg hg2_nonneg hlog2_pos.le)
        have hlhs : (g 2 / Real.log 2) * ((k : ℝ) * Real.log 2) = (k : ℝ) * g 2 := by
          field_simp [hlog2_pos.ne']
        have hrhs :
            (g 2 / Real.log 2) * ((r : ℝ) * Real.log n) =
              (r : ℝ) * (g 2 * (Real.log n / Real.log 2)) := by
          ring
        linarith
      have ht_hi : (r : ℝ) * (g 2 * (Real.log n / Real.log 2)) ≤ ((k : ℝ) + 1) * g 2 := by
        have hmul_hi := mul_le_mul_of_nonneg_left hlog_hi (div_nonneg hg2_nonneg hlog2_pos.le)
        have hlhs :
            (g 2 / Real.log 2) * ((r : ℝ) * Real.log n) =
              (r : ℝ) * (g 2 * (Real.log n / Real.log 2)) := by
          ring
        have hrhs : (g 2 / Real.log 2) * (((k : ℝ) + 1) * Real.log 2) = ((k : ℝ) + 1) * g 2 := by
          field_simp [hlog2_pos.ne']
        linarith
      change |g n - g 2 * (Real.log n / Real.log 2)| ≤ g 2 / (r : ℝ)
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ hr_real]
        linarith
      · rw [le_div_iff₀ hr_real]
        linarith
    have htend : Tendsto (fun m : ℕ ↦ g 2 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have hle0 : |g n - g 2 * (Real.log n / Real.log 2)| ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hbound)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end ErdosKhinchin

section KhinchinUniqueness

universe u

/-- Any functional satisfying the coarse-graining grouping identity vanishes on point masses. -/
theorem khinchin_pure_eq_zero {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    {X : Type u} [Fintype X] (x : X) :
    H (PMF.pure x) = 0 := by
  classical
  have hg := hgroup (PMF.pure x) (id : X → X)
  have hmap : (PMF.pure x).map (id : X → X) = PMF.pure x := PMF.map_id (PMF.pure x)
  have hHmap : H ((PMF.pure x).map (id : X → X)) = H (PMF.pure x) := by rw [hmap]
  have hfib : ∀ (a : X) (ha : (PMF.pure x).map (id : X → X) a ≠ 0),
      a = x ∧ (PMF.pure x).fiberCond (id : X → X) a ha = PMF.pure x := by
    intro a ha
    have ha' : PMF.pure x a ≠ 0 := hmap ▸ ha
    have hax : a = x := by
      by_contra hne
      exact ha' (PMF.pure_apply_of_ne x a hne)
    subst hax
    refine ⟨rfl, ?_⟩
    ext y
    rw [PMF.fiberCond_apply, hmap]
    by_cases hy : y = a <;> simp [hy]
  have hsum : (∑ a : X, if ha : (PMF.pure x).map (id : X → X) a ≠ 0 then
      ((PMF.pure x).map (id : X → X) a).toReal *
        H ((PMF.pure x).fiberCond (id : X → X) a ha) else 0) = H (PMF.pure x) := by
    rw [Finset.sum_eq_single x]
    · have hx : (PMF.pure x).map (id : X → X) x ≠ 0 := by simp [hmap]
      rw [dite_eq_left_of_eq_true (eq_true hx), (hfib x hx).2, hmap, PMF.pure_apply_self,
        ENNReal.toReal_one, one_mul]
    · intro a _ hne
      have ha0 : ¬ (PMF.pure x).map (id : X → X) a ≠ 0 := by
        rw [hmap, PMF.pure_apply_of_ne x a hne]
        exact not_not.mpr rfl
      rw [dite_eq_right_of_eq_false (eq_false ha0)]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hHmap, hsum] at hg
  linarith

/-- Any functional satisfying the coarse-graining grouping identity is invariant under pushforward
along injective maps between finite types. -/
theorem khinchin_map_of_injective {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) {f : C → A} (hf : Function.Injective f) :
    H (r.map f) = H r := by
  have hg := hgroup r f
  have hsum : (∑ a : A, if ha : r.map f a ≠ 0 then
      (r.map f a).toReal * H (r.fiberCond f a ha) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with ha
    · obtain ⟨c, hc, hfc⟩ :=
        (PMF.mem_support_map_iff f r a).mp (((r.map f).mem_support_iff a).mpr ha)
      have hmap_eq : r.map f a = r c := by
        rw [PMF.map_apply, tsum_eq_single c]
        · simp [hfc]
        · intro c' hc'
          have hfc' : f c' ≠ a := fun h ↦ hc' (hf (h.trans hfc.symm))
          simp [hfc'.symm]
      have hfib : r.fiberCond f a ha = PMF.pure c := by
        ext c'
        rw [PMF.fiberCond_apply, hmap_eq]
        by_cases hcc : c' = c
        · subst hcc
          have hmem : c' ∈ f ⁻¹' {a} := hfc
          rw [Set.indicator_of_mem hmem, PMF.pure_apply_self]
          exact ENNReal.mul_inv_cancel ((r.mem_support_iff c').mp hc) (r.apply_ne_top c')
        · have hnot : c' ∉ f ⁻¹' {a} := fun h ↦ hcc (hf (h.trans hfc.symm))
          rw [Set.indicator_of_notMem hnot, zero_mul, PMF.pure_apply_of_ne c c' hcc]
      rw [hfib, khinchin_pure_eq_zero hgroup c, mul_zero]
    · rfl
  linarith

/-- Any functional satisfying the coarse-graining grouping identity is unchanged upon omitting
events of probability zero via `PMF.restrictSupport`. -/
theorem khinchin_restrictSupport_eq {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    {X : Type u} [Fintype X] (p : PMF X) [Fintype p.support] :
    H p.restrictSupport = H p := by
  classical
  have hmap : p.restrictSupport.map (Subtype.val : p.support → X) = p := by
    ext x
    rw [PMF.map_apply, tsum_fintype]
    by_cases hx : x ∈ p.support
    · let s₀ : p.support := ⟨x, hx⟩
      rw [Finset.sum_eq_single s₀]
      · simp [s₀]
      · rintro ⟨y, hy⟩ _ hne
        have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h.symm)
        simp [hxy]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · have hzero : Finset.sum Finset.univ
          (fun s : p.support ↦ if x = s.1 then p.restrictSupport s else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hxy : x ≠ s.1 := fun h ↦ hx (h ▸ s.2)
        simp [hxy]
      rw [hzero]
      exact ((p.mem_support_iff x).not.mp hx |> not_not.mp).symm
  rw [← khinchin_map_of_injective hgroup p.restrictSupport Subtype.val_injective, hmap]

private lemma map_uniformFintype_equiv {X Y : Type u} [Fintype X] [Nonempty X] [Fintype Y]
    [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformFintype X).map e = PMF.uniformFintype Y := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [Fintype.card_congr e]
  · intro x hx
    have hne : y ≠ e x := fun h ↦ hx (by simp [h])
    simp [hne]

private lemma khinchin_uniform_mul {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    (m n : ℕ) [NeZero m] [NeZero n] :
    H (PMF.uniformFintype (ULift.{u} (Fin (m * n)))) =
      H (PMF.uniformFintype (ULift.{u} (Fin m))) +
        H (PMF.uniformFintype (ULift.{u} (Fin n))) := by
  let M := ULift.{u} (Fin m)
  let N := ULift.{u} (Fin n)
  let r : PMF (M × N) := PMF.uniformFintype (M × N)
  let e : M × N ≃ ULift.{u} (Fin (m * n)) :=
    (Equiv.prodCongr Equiv.ulift Equiv.ulift).trans
      (finProdFinEquiv.trans Equiv.ulift.symm)
  have hMN : H r = H (PMF.uniformFintype (ULift.{u} (Fin (m * n)))) := by
    rw [← map_uniformFintype_equiv e]
    exact (khinchin_map_of_injective hgroup r e.injective).symm
  have hfst : r.map Prod.fst = PMF.uniformFintype M := by
    ext i
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hrow : ∀ i' : M,
        (∑ j : N, if i = i' then r (i', j) else 0) =
          if i = i' then (n : ℝ≥0∞) * ((m * n : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
      intro i'
      split_ifs with h
      · simp [r, M, N, Fintype.card_prod, Fintype.card_ulift, Fintype.card_fin]
      · simp
    simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PMF.uniformFintype_apply,
      M, Fintype.card_ulift, Fintype.card_fin, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne m)))
      (Or.inl (ENNReal.natCast_ne_top m)), mul_comm ((m : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
      one_mul]
  have hfib : ∀ (i : M) (hi : r.map Prod.fst i ≠ 0),
      r.fiberCond Prod.fst i hi =
        (PMF.uniformFintype N).map (fun j : N ↦ (i, j)) := by
    intro i hi
    ext ⟨i', j'⟩
    rw [PMF.fiberCond_apply, hfst, PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype]
    by_cases hii : i' = i
    · subst hii
      have hmem : (i', j') ∈ (Prod.fst : M × N → M) ⁻¹' {i'} := rfl
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single j']
      · simp only [↓reduceIte, r, PMF.uniformFintype_apply, M, N, Fintype.card_prod,
          Fintype.card_ulift, Fintype.card_fin, Nat.cast_mul, inv_inv]
        rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne m)))
          (Or.inl (ENNReal.natCast_ne_top m)), mul_right_comm,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m),
          one_mul]
      · intro j _ hj
        have hne : (i', j') ≠ (i', j) := fun h ↦ hj (Prod.mk.inj h).2.symm
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j') hj
    · have hnot : (i', j') ∉ (Prod.fst : M × N → M) ⁻¹' {i} := hii
      rw [Set.indicator_of_notMem hnot, zero_mul]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (i', j') ≠ (i, j) := fun h ↦ hii (Prod.mk.inj h).1
      simp [hne]
  have hg := hgroup r Prod.fst
  have hHmap : H (r.map Prod.fst) = H (PMF.uniformFintype M) := by rw [hfst]
  have hsum : (∑ i : M, if hi : r.map Prod.fst i ≠ 0 then
      (r.map Prod.fst i).toReal * H (r.fiberCond Prod.fst i hi) else 0) =
      H (PMF.uniformFintype N) := by
    have hterm : ∀ i : M,
        (if hi : r.map Prod.fst i ≠ 0 then
          (r.map Prod.fst i).toReal * H (r.fiberCond Prod.fst i hi) else 0) =
          (m : ℝ)⁻¹ * H (PMF.uniformFintype N) := by
      intro i
      have hi : r.map Prod.fst i ≠ 0 := by
        rw [hfst]
        simp [M, Fintype.card_ulift, ENNReal.natCast_ne_top]
      rw [dite_eq_left_of_eq_true (eq_true hi), hfib i hi,
        khinchin_map_of_injective hgroup (PMF.uniformFintype N) (Prod.mk_right_injective i),
        hfst]
      simp [M, Fintype.card_ulift]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, M]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul]
  rw [hMN, hHmap, hsum] at hg
  linarith

private lemma khinchin_rat_grid {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    (hunif : ∀ (n : ℕ) [NeZero n],
      H (PMF.uniformFintype (ULift.{u} (Fin n))) =
        H (PMF.uniformFintype (ULift.{u} (Fin 2))) * (Real.log n / Real.log 2))
    {X : Type u} [Fintype X] (p : PMF X) (N : ℕ) [NeZero N] :
    H (p.ratApprox N) =
      H (PMF.uniformFintype (ULift.{u} (Fin 2))) * pmfEntropyBase 2 (p.ratApprox N) := by
  classical
  let k : X → ℕ := PMF.ratApproxNum p N
  let q : PMF X := p.ratApprox N
  let C : Type u := Σ x : X, ULift.{u} (Fin (k x))
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcardC : Fintype.card C = N := by
    simp [C, k, Fintype.card_sigma, Fintype.card_ulift]
  have : Nonempty C := Fintype.card_pos_iff.mp (hcardC.symm ▸ hNpos)
  let r : PMF C := PMF.uniformFintype C
  let eC : C ≃ ULift.{u} (Fin N) :=
    (Fintype.equivFinOfCardEq hcardC).trans Equiv.ulift.symm
  have hHr : H r = H (PMF.uniformFintype (ULift.{u} (Fin 2))) * (Real.log N / Real.log 2) := by
    rw [← hunif N, ← map_uniformFintype_equiv eC]
    exact (khinchin_map_of_injective hgroup r eC.injective).symm
  have hmap : r.map Sigma.fst = q := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma]
    have hinner : ∀ x' : X,
        (∑ i : ULift.{u} (Fin (k x')), if x = x' then r ⟨x', i⟩ else 0) =
          if x = x' then (k x' : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ else 0 := by
      intro x'
      split_ifs with h
      · simp [r, hcardC]
      · simp
    simp [hinner, q, k]
  have hfib : ∀ (x : X) (hx : r.map Sigma.fst x ≠ 0),
      H (r.fiberCond Sigma.fst x hx) =
        H (PMF.uniformFintype (ULift.{u} (Fin 2))) * (Real.log (k x) / Real.log 2) := by
    intro x hx
    have hqx : q x ≠ 0 := hmap ▸ hx
    have hkx_ne : k x ≠ 0 := fun hk0 ↦ hqx (by simp [q, k, hk0])
    have : NeZero (k x) := ⟨hkx_ne⟩
    let ι : ULift.{u} (Fin (k x)) → C := fun i ↦ ⟨x, i⟩
    have hι : Function.Injective ι := fun i₁ i₂ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have hcond_eq : r.fiberCond Sigma.fst x hx =
        (PMF.uniformFintype (ULift.{u} (Fin (k x)))).map ι := by
      ext ⟨y, j⟩
      rw [PMF.fiberCond_apply, hmap, PMF.ratApprox_apply, PMF.map_apply, tsum_fintype]
      by_cases hyx : y = x
      · subst hyx
        have hmem : (⟨y, j⟩ : C) ∈ (Sigma.fst : C → X) ⁻¹' {y} := rfl
        rw [Set.indicator_of_mem hmem, Finset.sum_eq_single j]
        · simp only [ι, ↓reduceIte, r, PMF.uniformFintype_apply, hcardC, Fintype.card_ulift,
            Fintype.card_fin]
          rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hkx_ne))
            (Or.inl (ENNReal.natCast_ne_top (k y))),
            inv_inv, mul_comm ((k y : ℝ≥0∞)⁻¹) (N : ℝ≥0∞), ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N),
            one_mul]
        · intro j' _ hj'
          have hne : (⟨y, j⟩ : C) ≠ ⟨y, j'⟩ := fun h ↦ hj' (eq_of_heq (Sigma.mk.inj h).2).symm
          simp [ι, hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · have hnot : (⟨y, j⟩ : C) ∉ (Sigma.fst : C → X) ⁻¹' {x} := hyx
        rw [Set.indicator_of_notMem hnot, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : (⟨y, j⟩ : C) ≠ ⟨x, j'⟩ := fun h ↦ hyx (Sigma.mk.inj h).1
        simp [ι, hne]
    rw [hcond_eq, khinchin_map_of_injective hgroup _ hι, hunif (k x)]
  have hg := hgroup r Sigma.fst
  have hHmap : H (r.map Sigma.fst) = H q := by rw [hmap]
  have hsum :
      (∑ x : X, if hx : r.map Sigma.fst x ≠ 0 then
        (r.map Sigma.fst x).toReal * H (r.fiberCond Sigma.fst x hx) else 0) =
      H (PMF.uniformFintype (ULift.{u} (Fin 2))) *
        ((Real.log N - ∑ x : X, Real.negMulLog (q x).toReal) / Real.log 2) := by
    have hq_sum : ∑ x : X, (q x).toReal = 1 := PMF.sum_toReal_eq_one q
    have hlogN : Real.log N = ∑ x : X, (q x).toReal * Real.log N := by
      rw [← Finset.sum_mul, hq_sum, one_mul]
    have hterm : ∀ x : X,
        (if hx : r.map Sigma.fst x ≠ 0 then
          (r.map Sigma.fst x).toReal * H (r.fiberCond Sigma.fst x hx) else 0) =
        H (PMF.uniformFintype (ULift.{u} (Fin 2))) *
          (((q x).toReal * Real.log N - Real.negMulLog (q x).toReal) / Real.log 2) := by
      intro x
      by_cases hx : r.map Sigma.fst x ≠ 0
      · rw [dite_eq_left_of_eq_true (eq_true hx), hfib x hx, hmap]
        have hqx : q x ≠ 0 := hmap ▸ hx
        have hkx_ne : k x ≠ 0 := fun hk0 ↦ hqx (by simp [q, k, hk0])
        have hqr : (q x).toReal = (k x : ℝ) / (N : ℝ) := PMF.toReal_ratApprox_apply p N x
        rw [hqr, Real.negMulLog, Real.log_div (Nat.cast_ne_zero.mpr hkx_ne)
          (Nat.cast_ne_zero.mpr (NeZero.ne N))]
        ring
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        have hq0 : q x = 0 := not_not.mp (hmap ▸ hx)
        simp [hq0]
    simp only [hterm, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← hlogN]
  rw [hHr, hHmap, hsum, sub_div, mul_sub] at hg
  rw [pmfEntropyBase_def, Nat.cast_two]
  change H q = H (PMF.uniformFintype (ULift.{u} (Fin 2))) *
    ((∑ x : X, (q x).toReal.negMulLog) / Real.log 2)
  linarith

/-- Universe-polymorphic Shannon–Khinchin proportionality theorem: any real-valued functional on
finite probability mass functions satisfying sequential mass-continuity, uniform monotonicity, and
coarse-graining is a nonnegative scalar multiple of base-`2` Shannon entropy `pmfEntropyBase 2`. -/
theorem eq_mul_pmfEntropyBase_two_of_khinchin {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hcont : ∀ {X : Type u} [Fintype X] (p : ℕ → PMF X) (q : PMF X),
      (∀ x : X, Tendsto (fun n ↦ (p n x).toReal) atTop (𝓝 (q x).toReal)) →
        Tendsto (fun n ↦ H (p n)) atTop (𝓝 (H q)))
    (hmono : ∀ n : ℕ,
      H (PMF.uniformFintype (ULift.{u} (Fin (n + 1)))) ≤
        H (PMF.uniformFintype (ULift.{u} (Fin (n + 2)))))
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    {X : Type u} [Fintype X] (p : PMF X) :
    H p = H (PMF.uniformFintype (ULift.{u} (Fin 2))) * pmfEntropyBase 2 p := by
  let g : ℕ → ℝ := fun n ↦
    if hn : n = 0 then 0
    else
      have : NeZero n := ⟨hn⟩
      H (PMF.uniformFintype (ULift.{u} (Fin n)))
  have hg_pos : ∀ (n : ℕ) [NeZero n],
      g n = H (PMF.uniformFintype (ULift.{u} (Fin n))) := by
    intro n _
    have hn : n ≠ 0 := NeZero.ne n
    simp only [g, dite_eq_right_of_eq_false (eq_false hn)]
  have hg_mono : ∀ n ≥ 1, g n ≤ g (n + 1) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hg_pos (k + 1), hg_pos (k + 2)]
    exact hmono k
  have hg_mul : ∀ m ≥ 1, ∀ n ≥ 1, g (m * n) = g m + g n := by
    intro m hm n hn
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    rw [hg_pos (m * n), hg_pos m, hg_pos n]
    exact khinchin_uniform_mul hgroup m n
  have hunif : ∀ (n : ℕ) [NeZero n],
      H (PMF.uniformFintype (ULift.{u} (Fin n))) =
        H (PMF.uniformFintype (ULift.{u} (Fin 2))) * (Real.log n / Real.log 2) := by
    intro n _
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← hg_pos n, ← hg_pos 2]
    exact eq_mul_log_of_mono_mul hg_mono hg_mul hn
  have hseq : ∀ n : ℕ, H (p.ratApprox (n + 1)) =
      H (PMF.uniformFintype (ULift.{u} (Fin 2))) * pmfEntropyBase 2 (p.ratApprox (n + 1)) :=
    fun n ↦ khinchin_rat_grid hgroup hunif p (n + 1)
  have hlhs : Tendsto (fun n : ℕ ↦ H (p.ratApprox (n + 1))) atTop (𝓝 (H p)) :=
    hcont (fun n ↦ p.ratApprox (n + 1)) p (PMF.tendsto_toReal_ratApprox_succ p)
  have hrhs : Tendsto (fun n : ℕ ↦
      H (PMF.uniformFintype (ULift.{u} (Fin 2))) * pmfEntropyBase 2 (p.ratApprox (n + 1)))
      atTop (𝓝 (H (PMF.uniformFintype (ULift.{u} (Fin 2))) * pmfEntropyBase 2 p)) :=
    (tendsto_pmfEntropyBase_of_tendsto 2 (PMF.tendsto_toReal_ratApprox_succ p)).const_mul _
  exact tendsto_nhds_unique hlhs (by simpa only [← hseq] using hrhs)

/-- Universe-polymorphic Shannon–Khinchin uniqueness theorem: any functional on finite probability
mass functions satisfying sequential continuity, uniform monotonicity, coarse-graining, and bit
normalization `H (uniform (ULift (Fin 2))) = 1` equals `pmfEntropyBase 2`. -/
theorem eq_pmfEntropyBase_two_of_khinchin {H : ∀ {X : Type u} [Fintype X], PMF X → ℝ}
    (hcont : ∀ {X : Type u} [Fintype X] (p : ℕ → PMF X) (q : PMF X),
      (∀ x : X, Tendsto (fun n ↦ (p n x).toReal) atTop (𝓝 (q x).toReal)) →
        Tendsto (fun n ↦ H (p n)) atTop (𝓝 (H q)))
    (hmono : ∀ n : ℕ,
      H (PMF.uniformFintype (ULift.{u} (Fin (n + 1)))) ≤
        H (PMF.uniformFintype (ULift.{u} (Fin (n + 2)))))
    (hgroup : ∀ {C A : Type u} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    (hbit : H (PMF.uniformFintype (ULift.{u} (Fin 2))) = 1)
    {X : Type u} [Fintype X] (p : PMF X) :
    H p = pmfEntropyBase 2 p := by
  rw [eq_mul_pmfEntropyBase_two_of_khinchin hcont hmono hgroup p, hbit, one_mul]

/-- Small-universe specialization of `eq_pmfEntropyBase_two_of_khinchin` stated directly on
`Fin (n + 1)` and `Fin 2`. -/
theorem eq_pmfEntropyBase_two_of_khinchin_type {H : ∀ {X : Type} [Fintype X], PMF X → ℝ}
    (hcont : ∀ {X : Type} [Fintype X] (p : ℕ → PMF X) (q : PMF X),
      (∀ x : X, Tendsto (fun n ↦ (p n x).toReal) atTop (𝓝 (q x).toReal)) →
        Tendsto (fun n ↦ H (p n)) atTop (𝓝 (H q)))
    (hmono : ∀ n : ℕ,
      H (PMF.uniformFintype (Fin (n + 1))) ≤ H (PMF.uniformFintype (Fin (n + 2))))
    (hgroup : ∀ {C A : Type} [Fintype C] [Fintype A] (r : PMF C) (f : C → A),
      H r = H (r.map f) + ∑ a : A, if ha : r.map f a ≠ 0 then
        (r.map f a).toReal * H (r.fiberCond f a ha) else 0)
    (hbit : H (PMF.uniformFintype (Fin 2)) = 1)
    {X : Type} [Fintype X] (p : PMF X) :
    H p = pmfEntropyBase 2 p := by
  refine eq_pmfEntropyBase_two_of_khinchin hcont ?_ hgroup ?_ p
  · intro n
    have h1 :
        H (PMF.uniformFintype (ULift.{0} (Fin (n + 1)))) =
          H (PMF.uniformFintype (Fin (n + 1))) := by
      rw [← map_uniformFintype_equiv (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))]
      exact (khinchin_map_of_injective hgroup _ Equiv.ulift.injective).symm
    have h2 :
        H (PMF.uniformFintype (ULift.{0} (Fin (n + 2)))) =
          H (PMF.uniformFintype (Fin (n + 2))) := by
      rw [← map_uniformFintype_equiv (Equiv.ulift : ULift.{0} (Fin (n + 2)) ≃ Fin (n + 2))]
      exact (khinchin_map_of_injective hgroup _ Equiv.ulift.injective).symm
    rw [h1, h2]
    exact hmono n
  · rw [← map_uniformFintype_equiv (Equiv.ulift : ULift.{0} (Fin 2) ≃ Fin 2)] at hbit
    rwa [khinchin_map_of_injective hgroup _ Equiv.ulift.injective] at hbit

end KhinchinUniqueness

section RenyiBaseAndSeparation

private lemma pos_rpow_sum {Z : Type*} [Fintype Z] (t : ℝ) (r : PMF Z) :
    0 < ∑ z : Z, if r z = 0 then (0 : ℝ) else (r z).toReal ^ t := by
  obtain ⟨z₀, hz₀⟩ := r.support_nonempty
  have hz₀_ne : r z₀ ≠ 0 := (r.mem_support_iff z₀).mp hz₀
  have hz₀_pos : 0 < (r z₀).toReal := ENNReal.toReal_pos hz₀_ne (r.apply_ne_top z₀)
  refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨z₀, Finset.mem_univ z₀, ?_⟩
  · split_ifs with hz
    · exact le_rfl
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg t
  · simp [hz₀_ne, Real.rpow_pos_of_pos hz₀_pos t]

variable {X Y : Type*}

/-- Real-valued base-`D` Rényi entropy of order `t : ℝ` on a finite type `X`, continuously extended
at `t = 1` by `pmfEntropyBase D p`. -/
def pmfRenyiEntropyBase [Fintype X] (D : ℕ) (t : ℝ) (p : PMF X) : ℝ :=
  if t = 1 then
    pmfEntropyBase D p
  else
    ((1 - t)⁻¹ * Real.log (∑ x : X, if p x = 0 then 0 else (p x).toReal ^ t)) / Real.log D

/-- Definitional unfolding of `pmfRenyiEntropyBase`. -/
lemma pmfRenyiEntropyBase_def [Fintype X] (D : ℕ) (t : ℝ) (p : PMF X) :
    pmfRenyiEntropyBase D t p =
      if t = 1 then
        pmfEntropyBase D p
      else
        ((1 - t)⁻¹ * Real.log (∑ x : X, if p x = 0 then 0 else (p x).toReal ^ t)) /
          Real.log D := by
  rfl

/-- At `t = 1`, `pmfRenyiEntropyBase D 1 p` coincides with `pmfEntropyBase D p`. -/
@[simp]
lemma pmfRenyiEntropyBase_one [Fintype X] (D : ℕ) (p : PMF X) :
    pmfRenyiEntropyBase D 1 p = pmfEntropyBase D p := by
  simp [pmfRenyiEntropyBase_def]

/-- For positive `t ≠ 1`, `pmfRenyiEntropyBase D t p` simplifies to the unguarded power sum
`((1 - t)⁻¹ * log (∑ x, p(x)^t)) / log D`. -/
theorem pmfRenyiEntropyBase_of_pos_of_ne_one [Fintype X] (D : ℕ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≠ 1) (p : PMF X) :
    pmfRenyiEntropyBase D t p =
      ((1 - t)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ t)) / Real.log D := by
  rw [pmfRenyiEntropyBase_def]
  simp only [ht1, ↓reduceIte]
  congr 3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · simp [hx, Real.zero_rpow ht0.ne']
  · rfl

/-- Base-`D` Rényi entropy is additive on independent product distributions `p.prod q`. -/
theorem pmfRenyiEntropyBase_prod [Fintype X] [Fintype Y] (D : ℕ) (t : ℝ) (p : PMF X)
    (q : PMF Y) :
    pmfRenyiEntropyBase D t (p.prod q) =
      pmfRenyiEntropyBase D t p + pmfRenyiEntropyBase D t q := by
  by_cases ht1 : t = 1
  · subst ht1
    simp only [pmfRenyiEntropyBase_one]
    rw [pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, ← add_div]
    congr 1
    have hp1 : ∑ x : X, (p x).toReal = 1 := PMF.sum_toReal_eq_one p
    have hq1 : ∑ y : Y, (q y).toReal = 1 := PMF.sum_toReal_eq_one q
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (x : X) (y : Y),
        Real.negMulLog ((p.prod q (x, y)).toReal) =
          (q y).toReal * Real.negMulLog (p x).toReal +
            (p x).toReal * Real.negMulLog (q y).toReal := by
      intro x y
      rw [PMF.prod_apply, ENNReal.toReal_mul]
      by_cases hpx : (p x).toReal = 0
      · simp [hpx]
      · by_cases hqy : (q y).toReal = 0
        · simp [hqy]
        · simp only [Real.negMulLog, Real.log_mul hpx hqy]
          ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq1, hp1,
      one_mul]
  · simp only [pmfRenyiEntropyBase_def, ht1, ↓reduceIte]
    have hprod_sum :
        (∑ z : X × Y, if p.prod q z = 0 then (0 : ℝ) else (p.prod q z).toReal ^ t) =
          (∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ t) *
            (∑ y : Y, if q y = 0 then (0 : ℝ) else (q y).toReal ^ t) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PMF.prod_apply]
      by_cases hpx : p x = 0
      · simp [hpx]
      · by_cases hqy : q y = 0
        · simp [hpx, hqy]
        · have hmul : p x * q y ≠ 0 := mul_ne_zero hpx hqy
          simp only [hmul, hpx, hqy, ↓reduceIte, ENNReal.toReal_mul]
          exact Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hprod_sum, Real.log_mul (pos_rpow_sum t p).ne' (pos_rpow_sum t q).ne', mul_add, add_div]

/-- Base-`D` Rényi entropy of the uniform distribution on a finite nonempty type `X` equals
`log |X| / log D` for every real order `t`. -/
theorem pmfRenyiEntropyBase_uniformFintype [Fintype X] [Nonempty X] (D : ℕ) (t : ℝ) :
    pmfRenyiEntropyBase D t (PMF.uniformFintype X) =
      Real.log (Fintype.card X) / Real.log D := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [pmfRenyiEntropyBase_one]
    exact pmfEntropyBase_uniformFintype (X := X) D
  · rw [pmfRenyiEntropyBase_def]
    simp only [ht1, ↓reduceIte]
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hne : ∀ x : X, PMF.uniformFintype X x ≠ 0 := fun _ ↦ by
      simp [ENNReal.natCast_ne_top]
    have htr : ∀ x : X, (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := fun _ ↦ by
      simp
    simp only [hne, ↓reduceIte, htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have h1nt : 1 + -t ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le,
      ← Real.rpow_one_add' hcard_pos.le h1nt, Real.log_rpow hcard_pos]
    congr 1
    field_simp [h1t]
    ring

/-- Continuity of base-`D` Rényi entropy at order `t = 1`: as `t → 1`, `pmfRenyiEntropyBase D t p`
converges to `pmfEntropyBase D p`. -/
theorem tendsto_pmfRenyiEntropyBase_one [Fintype X] (D : ℕ) (p : PMF X) :
    Tendsto (fun t : ℝ ↦ pmfRenyiEntropyBase D t p) (𝓝 1) (𝓝 (pmfEntropyBase D p)) := by
  let Φ : ℝ → ℝ := fun t ↦ ∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ t
  have hΦ1 : Φ 1 = 1 := by
    have hterm : ∀ x : X,
        (if p x = 0 then (0 : ℝ) else (p x).toReal ^ (1 : ℝ)) = (p x).toReal := by
      intro x
      split_ifs with hx <;> simp [hx]
    change (∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ (1 : ℝ)) = 1
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, PMF.sum_toReal_eq_one p]
  have hderiv_term : ∀ x ∈ (Finset.univ : Finset X),
      HasDerivAt (fun t : ℝ ↦ if p x = 0 then (0 : ℝ) else (p x).toReal ^ t)
        (-Real.negMulLog (p x).toReal) 1 := by
    intro x _
    by_cases hx : p x = 0
    · simp only [hx, ↓reduceIte, ENNReal.toReal_zero, Real.negMulLog_zero, neg_zero]
      exact hasDerivAt_const (1 : ℝ) (0 : ℝ)
    · simp only [hx, ↓reduceIte]
      have hr : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
      have heq : (fun t : ℝ ↦ (p x).toReal ^ t) =
          fun t : ℝ ↦ Real.exp (Real.log (p x).toReal * t) :=
        funext fun t ↦ Real.rpow_def_of_pos hr t
      rw [heq]
      have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (p x).toReal * t) (Real.log (p x).toReal) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.log (p x).toReal)
      have hd2 := hd1.exp
      rw [mul_one, Real.exp_log hr] at hd2
      simpa [Real.negMulLog] using hd2
  have hderivΦ : HasDerivAt Φ (- ∑ x : X, Real.negMulLog (p x).toReal) 1 := by
    have hs := HasDerivAt.sum hderiv_term
    rw [← Finset.sum_neg_distrib]
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [Φ, Finset.sum_apply])
  have hderiv_log :
      HasDerivAt (fun t : ℝ ↦ Real.log (Φ t)) (- ∑ x : X, Real.negMulLog (p x).toReal) 1 := by
    have h := hderivΦ.log (by rw [hΦ1]; exact one_ne_zero)
    simpa [hΦ1] using h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_log
  have hpunct : Tendsto (fun t : ℝ ↦ pmfRenyiEntropyBase D t p) (𝓝[≠] 1)
      (𝓝 (pmfEntropyBase D p)) := by
    have hneg := (hslope.neg).div_const (Real.log D)
    rw [neg_neg, ← pmfEntropyBase_def] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 1 := Set.mem_compl_singleton_iff.mp ht
    simp only [slope_def_field, hΦ1, Real.log_one, sub_zero, pmfRenyiEntropyBase_def, ht',
      ↓reduceIte, Φ]
    have hsub : -(Real.log (∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ t) / (t - 1)) =
        (1 - t)⁻¹ * Real.log (∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ t) := by
      have h1t : t - 1 ≠ 0 := sub_ne_zero.mpr ht'
      have h2t : 1 - t ≠ 0 := sub_ne_zero.mpr ht'.symm
      field_simp [h1t, h2t]
      ring
    rw [hsub]
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨u, hu_open, h1_mem, hu_sub⟩ := mem_nhdsWithin.mp (Filter.tendsto_def.mp hpunct s hs)
  refine Filter.mem_of_superset (hu_open.mem_nhds h1_mem) fun t ht ↦ ?_
  by_cases ht1 : t = 1
  · subst ht1
    simpa [pmfRenyiEntropyBase_one] using mem_of_mem_nhds hs
  · exact hu_sub ⟨ht, ht1⟩

/-- Order-`2` binary Rényi entropy `pmfRenyiEntropyBase 2 2` satisfies uniform normalization,
monotonicity, and product additivity, yet strictly violates the coarse-graining grouping identity
on `Fin 3 → Bool`. -/
theorem exists_pmfRenyiEntropyBase_two_not_grouping :
    ∃ (r : PMF (Fin 3)) (f : Fin 3 → Bool),
      pmfRenyiEntropyBase 2 2 r ≠ pmfRenyiEntropyBase 2 2 (r.map f) +
        ∑ b : Bool, if hb : r.map f b ≠ 0 then
          (r.map f b).toReal * pmfRenyiEntropyBase 2 2 (r.fiberCond f b hb) else 0 := by
  classical
  let r : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let f : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
  refine ⟨r, f, ?_⟩
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hr : pmfRenyiEntropyBase 2 2 r = Real.log 3 / Real.log 2 := by
    simpa using pmfRenyiEntropyBase_uniformFintype (X := Fin 3) 2 2
  have hmap_t : r.map f true = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp [r, f, two_mul]
  have hmap_f : r.map f false = (3 : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp [r, f]
  have ht_ne : r.map f true ≠ 0 := by simp [hmap_t]
  have hf_ne : r.map f false ≠ 0 := by simp [hmap_f]
  have hmap_tr_t : (r.map f true).toReal = 2 / 3 := by
    rw [hmap_t, ENNReal.toReal_mul, ENNReal.toReal_inv]
    norm_num
  have hmap_tr_f : (r.map f false).toReal = 1 / 3 := by
    rw [hmap_f, ENNReal.toReal_inv]
    norm_num
  have hR_map :
      pmfRenyiEntropyBase 2 2 (r.map f) =
        (-Real.log (5 / 9)) / Real.log 2 := by
    rw [pmfRenyiEntropyBase_of_pos_of_ne_one 2 two_pos (by norm_num) (r.map f),
      Fintype.sum_bool, hmap_tr_t, hmap_tr_f]
    norm_num
  have hfib_t :
      pmfRenyiEntropyBase 2 2 (r.fiberCond f true ht_ne) = 1 := by
    rw [pmfRenyiEntropyBase_of_pos_of_ne_one 2 two_pos (by norm_num), Fin.sum_univ_three]
    have h0 : (r.fiberCond f true ht_ne 0).toReal = 1 / 2 := by
      rw [PMF.fiberCond_apply, hmap_t]
      have hmem : (0 : Fin 3) ∈ f ⁻¹' {true} := by simp [f]
      rw [Set.indicator_of_mem hmem]
      simp [r, ENNReal.mul_inv]
      norm_num
    have h1 : (r.fiberCond f true ht_ne 1).toReal = 1 / 2 := by
      rw [PMF.fiberCond_apply, hmap_t]
      have hmem : (1 : Fin 3) ∈ f ⁻¹' {true} := by simp [f]
      rw [Set.indicator_of_mem hmem]
      simp [r, ENNReal.mul_inv]
      norm_num
    have h2 : (r.fiberCond f true ht_ne 2).toReal = 0 := by
      rw [PMF.fiberCond_apply]
      have hnot : (2 : Fin 3) ∉ f ⁻¹' {true} := by simp [f]
      simp [Set.indicator_of_notMem hnot]
    rw [h0, h1, h2]
    have hsum : (1 / 2 : ℝ) ^ (2 : ℝ) + (1 / 2 : ℝ) ^ (2 : ℝ) + (0 : ℝ) ^ (2 : ℝ) = 2⁻¹ := by
      norm_num
    rw [hsum, Real.log_inv, Nat.cast_two]
    field_simp [hlog2]
    ring
  have hfib_f :
      pmfRenyiEntropyBase 2 2 (r.fiberCond f false hf_ne) = 0 := by
    rw [pmfRenyiEntropyBase_of_pos_of_ne_one 2 two_pos (by norm_num), Fin.sum_univ_three]
    have h0 : (r.fiberCond f false hf_ne 0).toReal = 0 := by
      rw [PMF.fiberCond_apply]
      have hnot : (0 : Fin 3) ∉ f ⁻¹' {false} := by simp [f]
      simp [Set.indicator_of_notMem hnot]
    have h1 : (r.fiberCond f false hf_ne 1).toReal = 0 := by
      rw [PMF.fiberCond_apply]
      have hnot : (1 : Fin 3) ∉ f ⁻¹' {false} := by simp [f]
      simp [Set.indicator_of_notMem hnot]
    have h2 : (r.fiberCond f false hf_ne 2).toReal = 1 := by
      rw [PMF.fiberCond_apply, hmap_f]
      have hmem : (2 : Fin 3) ∈ f ⁻¹' {false} := by simp [f]
      rw [Set.indicator_of_mem hmem]
      simp [r]
    rw [h0, h1, h2]
    have hsum : (0 : ℝ) ^ (2 : ℝ) + (0 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    rw [hsum]
    simp
  intro heq
  rw [hr, hR_map, Fintype.sum_bool, dite_eq_left_of_eq_true (eq_true ht_ne),
    dite_eq_left_of_eq_true (eq_true hf_ne), hmap_tr_t, hmap_tr_f, hfib_t, hfib_f] at heq
  have hlog59 : Real.log (5 / 9 : ℝ) = Real.log 5 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    push_cast
    rfl
  rw [hlog59] at heq
  have hlin : 3 * Real.log 5 - 3 * Real.log 3 = 2 * Real.log 2 := by
    have hm := congrArg (fun z : ℝ ↦ 3 * Real.log 2 * z) heq
    field_simp [hlog2] at hm
    linarith
  have hexp : Real.exp (3 * Real.log 5) = Real.exp (3 * Real.log 3 + 2 * Real.log 2) :=
    congrArg Real.exp (by linarith)
  have he1 : Real.exp (3 * Real.log 5) = 125 := by
    rw [show (3 : ℝ) * Real.log 5 = Real.log ((5 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    norm_num
  have he2 : Real.exp (3 * Real.log 3 + 2 * Real.log 2) = 108 := by
    rw [Real.exp_add,
      show (3 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
      show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    norm_num
  linarith

end RenyiBaseAndSeparation

end InformationTheory

end

end
