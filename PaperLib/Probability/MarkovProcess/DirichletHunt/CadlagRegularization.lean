/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagFiltration
public import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalPathMeasure
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalTransition
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UrysohnsLemma

/-!
# Càdlàg Regularization of Rational Markov Path Measures for Dirichlet Forms

This module upgrades the rational-time Markov path measures constructed from a
`RationalTransitionSemigroup ℰ` on `(OnePoint E, borel (OnePoint E))` to canonical càdlàg
absorbed path measures `huntProb` on `(CadlagAbsorbedPath E, cadlagMeasurableSpace E)`:

1. **Borel-measurable finite-oscillation and good-path events**: defines `hasFiniteOscillations`,
   proves its Borel measurability and exact equivalence with existence of right and left rational
   limits for bounded functions, and defines the Borel event `goodRatEvent rts ⊆ GoodRatPath E`
   having full measure under `ratProb rts y` for every `y ∉ OnePoint.some '' rts.exc`.
2. **Regularized càdlàg path measures `huntProb` and rational Markov property**: defines
   `huntProb rts x`, proves probability measure and kernel measurability, trap laws on `exc` and
   `OnePoint.infty`, rational-time identification `regularizeRatPathOf_eval_rat_ae`, starting point
   and rational-time marginals, almost-sure nest retention and avoidance of `exc` (including left
   limits), and the rational-time Markov property `huntProb_markov_rat`.

All results are proved under standard Lean axioms with zero external axioms.
-/

public section

universe u

open CompactlySupportedContinuousMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal MeasureTheory NNReal ProbabilityTheory Topology

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

/-! ### Private Helpers -/

section Helpers

private lemma countable_nnrat : Countable ℚ≥0 :=
  Function.Injective.countable fun _ _ ↦ NNRat.ext

private lemma option_elim_infty {E : Type u} {α : Type*} (a : α) (f : E → α) :
    Option.elim (OnePoint.infty : OnePoint E) a f = a := rfl

private lemma option_elim_some {E : Type u} {α : Type*} (a : α) (f : E → α) (x : E) :
    Option.elim (OnePoint.some x : OnePoint E) a f = f x := rfl

private lemma measurable_option_elim_onePoint {E : Type u} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {g : E → ℝ} (hg : Measurable g) :
    @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _ (fun y ↦ Option.elim y 0 g) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  intro A hA
  by_cases h0 : (0 : ℝ) ∈ A
  · convert ((measurableSet_onePoint_some_image_iff (E := E)).mpr (hg hA)).union
      (isClosed_singleton (x := (OnePoint.infty : OnePoint E))).measurableSet using 1
    ext y; cases y <;> simp [option_elim_infty, option_elim_some, h0, OnePoint.coe_injective.eq_iff]
  · convert (measurableSet_onePoint_some_image_iff (E := E)).mpr (hg hA) using 1
    ext y; cases y <;> simp [option_elim_infty, option_elim_some, h0, OnePoint.coe_injective.eq_iff]

private lemma eventually_ratFilter_le {s : Set ℝ≥0} {t : ℝ≥0} {T : ℚ≥0} (htT : t < (T : ℝ≥0)) :
    ∀ᶠ q : ℚ≥0 in Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t), q ≤ T :=
  Filter.Eventually.mono (Filter.preimage_mem_comap (m := fun q : ℚ≥0 ↦ (q : ℝ≥0))
    (nhdsWithin_le_nhds (Iic_mem_nhds htT))) fun q hq ↦ by
      exact_mod_cast (show (q : ℝ≥0) ≤ (T : ℝ≥0) from hq)

private lemma tendsto_exp_mul_ratFilter (α : ℝ) (s : Set ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun q : ℚ≥0 ↦ Real.exp (α * (q : ℝ)))
      (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)) (𝓝 (Real.exp (α * (t : ℝ)))) :=
  ((((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).tendsto
    t).mono_left nhdsWithin_le_nhds).comp tendsto_comap).congr fun q ↦
      congrArg (fun x ↦ Real.exp (α * x)) (map_nnratCast NNReal.toRealHom q)

private lemma exists_alt_chain {R : ℚ≥0 → ℚ≥0 → Prop} (hR : ∀ {x y z}, R x y → R y z → R x z)
    {Bnd P₁ P₂ : ℚ≥0 → Prop} (hinit : ∃ q, P₁ q ∧ Bnd q)
    (hstep₁ : ∀ s, Bnd s → ∃ q, P₁ q ∧ Bnd q ∧ R s q)
    (hstep₂ : ∀ s, Bnd s → ∃ q, P₂ q ∧ Bnd q ∧ R s q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, (∀ {i j}, i < j → R (q i) (q j)) ∧ (∀ i, Bnd (q i)) ∧
      ∀ j : Fin k, P₁ (q ⟨2 * j.1, by omega⟩) ∧ P₂ (q ⟨2 * j.1 + 1, by omega⟩) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨q, hq_rel, hq_bnd, hq_alt⟩ := ih
    obtain ⟨q₁, hq₁, hq₁b, hq₁rel⟩ : ∃ q₁, P₁ q₁ ∧ Bnd q₁ ∧ ∀ i : Fin (2 * k), R (q i) q₁ := by
      rcases eq_or_ne k 0 with rfl | hk
      · obtain ⟨q₁, h1, hb⟩ := hinit; exact ⟨q₁, h1, hb, fun i ↦ Fin.elim0 i⟩
      · let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
        obtain ⟨q₁, h1, hb, hrel⟩ := hstep₁ (q last) (hq_bnd last)
        exact ⟨q₁, h1, hb, fun i ↦ (Nat.le_sub_one_of_lt i.2).eq_or_lt.elim
          (fun heq ↦ (show i = last from Fin.ext heq) ▸ hrel)
          (fun hlt ↦ hR (hq_rel (show i < last from hlt)) hrel)⟩
    obtain ⟨q₂, hq₂, hq₂b, hq₁₂⟩ := hstep₂ q₁ hq₁b
    let q' : Fin (2 * (k + 1)) → ℚ≥0 := fun i ↦
      if hi : i.1 < 2 * k then q ⟨i.1, hi⟩ else if i.1 = 2 * k then q₁ else q₂
    refine ⟨q', fun {i j} hij ↦ ?_,
      fun i ↦ by dsimp [q']; split_ifs <;> [exact hq_bnd _; exact hq₁b; exact hq₂b], fun j ↦ ?_⟩
    · dsimp [q']; by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
      · simp only [hi, hj, ↓reduceDIte]; exact hq_rel hij
      · simp only [hi, hj, ↓reduceDIte]; split_ifs
        · exact hq₁rel ⟨i.1, hi⟩
        · exact hR (hq₁rel ⟨i.1, hi⟩) hq₁₂
      · omega
      · simp only [hi, hj, ↓reduceDIte]
        split_ifs <;> first | exact hq₁₂ | (have := hij; have := j.2; omega)
    · by_cases hj : j.1 < k
      · simpa [q', show 2 * j.1 < 2 * k by omega, show 2 * j.1 + 1 < 2 * k by omega] using
          hq_alt ⟨j.1, hj⟩
      · simpa [q', show ¬2 * j.1 < 2 * k by omega, show 2 * j.1 = 2 * k by omega,
          show ¬2 * j.1 + 1 < 2 * k by omega, show 2 * j.1 + 1 ≠ 2 * k by omega] using
          And.intro hq₁ hq₂

private lemma exists_alt_in_Iio {g : ℚ≥0 → ℝ} {a b : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hfa : ∃ᶠ q in ratLeftFilter t, g q < a) (hfb : ∃ᶠ q in ratLeftFilter t, b < g q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, (q i : ℝ≥0) < t) ∧
      ∀ j : Fin k, b < g (q ⟨2 * j.1, by omega⟩) ∧ g (q ⟨2 * j.1 + 1, by omega⟩) < a := by
  have pick : ∀ {P : ℚ≥0 → Prop}, (∃ᶠ q in ratLeftFilter t, P q) →
      ∀ {l : ℝ≥0}, l < t → ∃ q : ℚ≥0, P q ∧ l < (q : ℝ≥0) ∧ (q : ℝ≥0) < t := fun hP l hl ↦ by
    obtain ⟨q, h1, h2⟩ := (hP.and_eventually (ratLeftFilter_def t ▸ Filter.preimage_mem_comap
      (m := fun q : ℚ≥0 ↦ (q : ℝ≥0))
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hl)) self_mem_nhdsWithin))).exists
    exact ⟨q, h1, h2.1, h2.2⟩
  exact exists_alt_chain (R := (· < ·)) (Bnd := fun q : ℚ≥0 ↦ (q : ℝ≥0) < t) lt_trans
    (let ⟨q, hq, _, hqt⟩ := pick hfb ht; ⟨q, hq, hqt⟩)
    (fun s hs ↦ let ⟨q, hq, hsq, hqt⟩ := pick hfb hs; ⟨q, hq, hqt, by exact_mod_cast hsq⟩)
    (fun s hs ↦ let ⟨q, hq, hsq, hqt⟩ := pick hfa hs; ⟨q, hq, hqt, by exact_mod_cast hsq⟩) k

private lemma exists_alt_in_Ioi {g : ℚ≥0 → ℝ} {a b : ℝ} {t T : ℝ≥0} (htT : t < T)
    (hfa : ∃ᶠ q in ratRightFilter t, g q < a) (hfb : ∃ᶠ q in ratRightFilter t, b < g q) (k : ℕ) :
    ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, (q i : ℝ≥0) < T) ∧
      ∀ j : Fin k, b < g (q ⟨2 * j.1, by omega⟩) ∧ g (q ⟨2 * j.1 + 1, by omega⟩) < a := by
  have pick : ∀ {P : ℚ≥0 → Prop}, (∃ᶠ q in ratRightFilter t, P q) →
      ∀ {r : ℝ≥0}, t < r → ∃ q : ℚ≥0, P q ∧ t < (q : ℝ≥0) ∧ (q : ℝ≥0) < r := fun hP r hr ↦ by
    obtain ⟨q, h1, h2⟩ := (hP.and_eventually (ratRightFilter_def t ▸ Filter.preimage_mem_comap
      (m := fun q : ℚ≥0 ↦ (q : ℝ≥0))
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hr))))).exists
    exact ⟨q, h1, h2.1, h2.2⟩
  obtain ⟨d, hd_anti, hd_bnd, hd_alt⟩ := exists_alt_chain (R := (· > ·))
    (Bnd := fun q : ℚ≥0 ↦ t < (q : ℝ≥0) ∧ (q : ℝ≥0) < T) (fun h1 h2 ↦ h2.trans h1)
    (let ⟨q, hq, htq, hqT⟩ := pick hfa htT; ⟨q, hq, htq, hqT⟩)
    (fun s hs ↦ let ⟨q, hq, htq, hqs⟩ := pick hfa hs.1
      ⟨q, hq, ⟨htq, hqs.trans hs.2⟩, by exact_mod_cast hqs⟩)
    (fun s hs ↦ let ⟨q, hq, htq, hqs⟩ := pick hfb hs.1
      ⟨q, hq, ⟨htq, hqs.trans hs.2⟩, by exact_mod_cast hqs⟩) k
  let q : Fin (2 * k) → ℚ≥0 := fun i ↦ d ⟨2 * k - 1 - i.1, by omega⟩
  refine ⟨q, fun i j hij ↦ hd_anti (show (⟨2 * k - 1 - j.1, by omega⟩ : Fin (2 * k)) <
      ⟨2 * k - 1 - i.1, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega),
    fun i ↦ (hd_bnd _).2, fun j ↦ ?_⟩
  have hspec := hd_alt ⟨k - 1 - j.1, by omega⟩
  exact ⟨by simpa [q, show (⟨2 * k - 1 - 2 * j.1, by omega⟩ : Fin (2 * k)) =
      ⟨2 * (k - 1 - j.1) + 1, by omega⟩ by ext; simp; omega] using hspec.2,
    by simpa [q, show (⟨2 * k - 1 - (2 * j.1 + 1), by omega⟩ : Fin (2 * k)) =
      ⟨2 * (k - 1 - j.1), by omega⟩ by ext; simp; omega] using hspec.1⟩

private lemma exists_tendsto_of_uniform_approx {α : Type*} {l : Filter α} [l.NeBot]
    {g : ℕ → α → ℝ} {f : α → ℝ} {s : Set α} (hs : s ∈ l)
    (hunif : ∀ ε > 0, ∃ r : ℕ, ∀ a ∈ s, |g r a - f a| < ε)
    (hlim : ∀ r : ℕ, ∃ L : ℝ, Tendsto (g r) l (𝓝 L)) : ∃ L : ℝ, Tendsto f l (𝓝 L) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  obtain ⟨r, hr⟩ := hunif (ε / 3) (by linarith)
  obtain ⟨L, hL⟩ := hlim r
  refine ⟨f '' (s ∩ {a | |g r a - L| < ε / 6}),
    Filter.image_mem_map (Filter.inter_mem hs (hL (Metric.ball_mem_nhds L (by linarith)))), ?_⟩
  rintro _ ⟨a, ⟨ha_s, ha_L⟩, rfl⟩ _ ⟨b, ⟨hb_s, hb_L⟩, rfl⟩
  simp only [mem_ofPred_eq] at ha_L hb_L; rw [Real.dist_eq]
  have h1 : |f a - g r a| < ε / 3 := by rw [abs_sub_comm]; exact hr a ha_s
  have h2 : |g r b - f b| < ε / 3 := hr b hb_s
  have h3 := abs_sub_le (g r a) L (g r b); rw [abs_sub_comm L (g r b)] at h3
  have h4 := abs_sub_le (f a) (g r a) (f b); have h5 := abs_sub_le (g r a) (g r b) (f b)
  linarith

end Helpers

/-! ### Section 1: Borel-Measurable Good Rational Path Event -/

section GoodRatEventSection

/-- The Borel-measurable event that the discounted process `q ↦ exp(-α q) u(ω q)` makes only
finitely many downcrossings of every rational interval `[a, b]` on every bounded rational
horizon `[0, T]`. -/
def hasFiniteOscillations {E : Type u} (u : OnePoint E → ℝ) (α : ℝ) :
    Set (ℚ≥0 → OnePoint E) :=
  ⋂ T : ℕ, ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : a < b), ⋃ k : ℕ,
    {ω | ¬ ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, q i ≤ (T : ℚ≥0)) ∧
      ∀ j : Fin k,
        (b : ℝ) < Real.exp (-α * (q ⟨2 * j.1, by omega⟩ : ℝ)) *
          u (ω (q ⟨2 * j.1, by omega⟩)) ∧
        Real.exp (-α * (q ⟨2 * j.1 + 1, by omega⟩ : ℝ)) *
          u (ω (q ⟨2 * j.1 + 1, by omega⟩)) < (a : ℝ)}

/-- Definitional equation for `hasFiniteOscillations`. -/
theorem hasFiniteOscillations_def {E : Type u} (u : OnePoint E → ℝ) (α : ℝ) :
    hasFiniteOscillations u α =
      ⋂ T : ℕ, ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : a < b), ⋃ k : ℕ,
        {ω | ¬ ∃ q : Fin (2 * k) → ℚ≥0, StrictMono q ∧ (∀ i, q i ≤ (T : ℚ≥0)) ∧
          ∀ j : Fin k,
            (b : ℝ) < Real.exp (-α * (q ⟨2 * j.1, by omega⟩ : ℝ)) *
              u (ω (q ⟨2 * j.1, by omega⟩)) ∧
            Real.exp (-α * (q ⟨2 * j.1 + 1, by omega⟩ : ℝ)) *
              u (ω (q ⟨2 * j.1 + 1, by omega⟩)) < (a : ℝ)} := by
  rfl

/-- `hasFiniteOscillations u α` is measurable in the product Borel σ-algebra on
`ℚ≥0 → OnePoint E` whenever `u` is Borel measurable. -/
theorem measurableSet_hasFiniteOscillations {E : Type u} [TopologicalSpace E]
    {u : OnePoint E → ℝ} (hu : @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _ u) (α : ℝ) :
    @MeasurableSet (ℚ≥0 → OnePoint E)
      (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E)))
      (hasFiniteOscillations u α) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have hCountQ : Countable ℚ≥0 := countable_nnrat
  rw [hasFiniteOscillations_def]
  refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun a ↦
    MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦ ?_
  convert (MeasurableSet.iUnion fun q : Fin (2 * k) → ℚ≥0 ↦
    MeasurableSet.iUnion fun (_ : StrictMono q ∧ ∀ i, q i ≤ (T : ℚ≥0)) ↦
      MeasurableSet.iInter fun j : Fin k ↦
        (((measurable_const (a := Real.exp (-α * (q ⟨2 * j.1, by omega⟩ : ℝ)))).mul
            (hu.comp (measurable_pi_apply (X := fun _ : ℚ≥0 ↦ OnePoint E)
              (q ⟨2 * j.1, by omega⟩))))
            (measurableSet_Ioi (a := (b : ℝ)))).inter
          (((measurable_const (a := Real.exp (-α * (q ⟨2 * j.1 + 1, by omega⟩ : ℝ)))).mul
            (hu.comp (measurable_pi_apply (X := fun _ : ℚ≥0 ↦ OnePoint E)
              (q ⟨2 * j.1 + 1, by omega⟩))))
            (measurableSet_Iio (a := (a : ℝ))))).compl using 1
  ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_iInter, mem_inter_iff,
    mem_preimage, mem_Ioi, mem_Iio, Function.comp_apply, Pi.mul_apply, exists_prop, and_assoc]

/-- Boundedness and finite oscillations imply existence of right and left rational limits at
every `t : ℝ≥0`. -/
theorem hasRightAndLeftLimits_of_mem_hasFiniteOscillations
    {E : Type u} {u : OnePoint E → ℝ} {α M : ℝ} (hu : ∀ y, |u y| ≤ M)
    {ω : ℚ≥0 → OnePoint E} (hω : ω ∈ hasFiniteOscillations u α) (t : ℝ≥0) :
    (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q)) (ratRightFilter t) (𝓝 L)) ∧
    (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q)) (ratLeftFilter t) (𝓝 L)) := by
  let g : ℚ≥0 → ℝ := fun q ↦ Real.exp (-α * (q : ℝ)) * u (ω q)
  obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
  have htT : t < ((T : ℚ≥0) : ℝ≥0) := by exact_mod_cast hT
  let B : ℝ := Real.exp (|α| * (T : ℝ)) * M
  have hg_bdd : ∀ q : ℚ≥0, q ≤ (T : ℚ≥0) → |g q| ≤ B := fun q hqT ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right (neg_le_abs α) (NNRat.cast_nonneg q)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqT) (abs_nonneg α)))
      (hu (ω q)) (abs_nonneg _) (Real.exp_pos _).le
  have hrecover : ∀ s : Set ℝ≥0,
      (∃ L' : ℝ, Tendsto g (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)) (𝓝 L')) →
      ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q))
        (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)) (𝓝 L) := fun s ⟨L', hL'⟩ ↦
    ⟨Real.exp (α * (t : ℝ)) * L', ((tendsto_exp_mul_ratFilter α s t).mul hL').congr fun q ↦ by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add,
        show α * (q : ℝ) + -α * (q : ℝ) = 0 by ring, Real.exp_zero, one_mul]⟩
  rw [hasFiniteOscillations_def] at hω; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hω
  rw [ratRightFilter_def, ratLeftFilter_def]
  have hbd : ∀ s : Set ℝ≥0,
      (∃ M, ∀ᶠ x in Filter.map g (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)), x ≤ M) ∧
      (∃ m, ∀ᶠ x in Filter.map g (Filter.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[s] t)), m ≤ x) :=
    fun s ↦ ⟨⟨B, eventually_map.mpr
        ((eventually_ratFilter_le htT).mono fun q h ↦ (abs_le.mp (hg_bdd q h)).2)⟩,
      ⟨-B, eventually_map.mpr
        ((eventually_ratFilter_le htT).mono fun q h ↦ (abs_le.mp (hg_bdd q h)).1)⟩⟩
  refine ⟨hrecover (Set.Ioi t) (tendsto_of_no_upcrossings Rat.denseRange_cast ?_
      (hbd _).1 (hbd _).2),
    fun ht_pos ↦ hrecover (Set.Iio t) (tendsto_of_no_upcrossings Rat.denseRange_cast ?_
      (hbd _).1 (hbd _).2)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hfa, hfb⟩
    obtain ⟨k, hk⟩ := hω T a b (by exact_mod_cast hab); rw [← ratRightFilter_def] at hfa hfb
    obtain ⟨q, hqm, hqT, hqA⟩ := exists_alt_in_Ioi htT hfa hfb k
    exact hk ⟨q, hqm, fun i ↦ by exact_mod_cast (hqT i).le, hqA⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hfa, hfb⟩
    obtain ⟨k, hk⟩ := hω T a b (by exact_mod_cast hab); rw [← ratLeftFilter_def] at hfa hfb
    obtain ⟨q, hqm, hqt, hqA⟩ := exists_alt_in_Iio ht_pos hfa hfb k
    exact hk ⟨q, hqm, fun i ↦ by exact_mod_cast ((hqt i).trans htT).le, hqA⟩

/-- Conversely, existence of right and left rational limits at every `t : ℝ≥0` implies membership
in `hasFiniteOscillations u α` for every `α : ℝ`. -/
theorem mem_hasFiniteOscillations_of_hasRightAndLeftLimits
    {E : Type u} {u : OnePoint E → ℝ} (α : ℝ) {ω : ℚ≥0 → OnePoint E}
    (hlim : ∀ t : ℝ≥0,
      (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q)) (ratRightFilter t) (𝓝 L)) ∧
      (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ u (ω q)) (ratLeftFilter t) (𝓝 L))) :
    ω ∈ hasFiniteOscillations u α := by
  classical
  let g : ℚ≥0 → ℝ := fun q ↦ Real.exp (-α * (q : ℝ)) * u (ω q)
  have hglim : ∀ t : ℝ≥0, (∃ L : ℝ, Tendsto g (ratRightFilter t) (𝓝 L)) ∧
      (0 < t → ∃ L : ℝ, Tendsto g (ratLeftFilter t) (𝓝 L)) := fun t ↦
    ⟨let ⟨_, hL⟩ := (hlim t).1
     ⟨_, ratRightFilter_def t ▸
       (tendsto_exp_mul_ratFilter (-α) _ t).mul (ratRightFilter_def t ▸ hL)⟩,
     fun ht ↦ let ⟨_, hL⟩ := (hlim t).2 ht
     ⟨_, ratLeftFilter_def t ▸
       (tendsto_exp_mul_ratFilter (-α) _ t).mul (ratLeftFilter_def t ▸ hL)⟩⟩
  rw [hasFiniteOscillations_def]; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
  intro T a b hab
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  let ε : ℝ := ((b : ℝ) - (a : ℝ)) / 2
  have hε : 0 < ε := by positivity
  have hloc : ∀ c : ℝ, ∃ δ : ℝ, 0 < δ ∧
      (∀ q₁ q₂ : ℚ≥0, c < (q₁ : ℝ) → (q₁ : ℝ) < c + δ → c < (q₂ : ℝ) → (q₂ : ℝ) < c + δ →
        |g q₁ - g q₂| < (b : ℝ) - (a : ℝ)) ∧
      (∀ q₁ q₂ : ℚ≥0, c - δ < (q₁ : ℝ) → (q₁ : ℝ) < c → c - δ < (q₂ : ℝ) → (q₂ : ℝ) < c →
        |g q₁ - g q₂| < (b : ℝ) - (a : ℝ)) := fun c ↦ by
    by_cases hc : 0 ≤ c
    · let t : ℝ≥0 := ⟨c, hc⟩
      obtain ⟨L₁, hL₁⟩ := (hglim t).1
      obtain ⟨U₁, hU₁, hUs₁⟩ :=
        Filter.mem_comap.mp (ratRightFilter_def t ▸ hL₁ (Metric.ball_mem_nhds L₁ hε))
      obtain ⟨u₁, htu₁, huU₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU₁
      have hL : ∃ δ₂ > 0, ∃ L₂, ∀ q : ℚ≥0, c - δ₂ < (q : ℝ) → (q : ℝ) < c → |g q - L₂| < ε := by
        rcases hc.eq_or_lt with rfl | hc_pos
        · exact ⟨1, one_pos, 0, fun q _ hq ↦ absurd (NNRat.cast_nonneg q) (not_le_of_gt hq)⟩
        · have ht_pos : (0 : ℝ≥0) < t := by exact_mod_cast hc_pos
          obtain ⟨L₂, hL₂⟩ := (hglim t).2 ht_pos
          obtain ⟨U₂, hU₂, hUs₂⟩ :=
            Filter.mem_comap.mp (ratLeftFilter_def t ▸ hL₂ (Metric.ball_mem_nhds L₂ hε))
          obtain ⟨u₂, hut₂, huU₂⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht_pos).mp hU₂
          refine ⟨c - (u₂ : ℝ), sub_pos.mpr (by exact_mod_cast hut₂), L₂, fun q h1 h2 ↦ ?_⟩
          simpa [Real.dist_eq] using hUs₂ (huU₂
            ⟨by exact_mod_cast (show (u₂ : ℝ) < q by linarith), by exact_mod_cast h2⟩)
      obtain ⟨δ₂, hδ₂, L₂, hLspec⟩ := hL; let δ₁ : ℝ := (u₁ : ℝ) - c
      refine ⟨min δ₁ δ₂, lt_min (sub_pos.mpr (by exact_mod_cast htu₁)) hδ₂,
        fun q₁ q₂ h1 h2 h3 h4 ↦ ?_, fun q₁ q₂ h1 h2 h3 h4 ↦ ?_⟩
      · have hR : ∀ q : ℚ≥0, c < (q : ℝ) → (q : ℝ) < c + min δ₁ δ₂ → |g q - L₁| < ε :=
          fun q ha hb ↦ by
            have hq_u : (q : ℝ) < (u₁ : ℝ) := by dsimp [δ₁] at hb; linarith [min_le_left δ₁ δ₂]
            simpa [Real.dist_eq] using hUs₁ (huU₁ ⟨by exact_mod_cast ha, by exact_mod_cast hq_u⟩)
        have htri := abs_sub_le (g q₁) L₁ (g q₂); rw [abs_sub_comm L₁ (g q₂)] at htri
        linarith [hR q₁ h1 h2, hR q₂ h3 h4, show ε = ((b : ℝ) - (a : ℝ)) / 2 from rfl]
      · have a1 := hLspec q₁ (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) c) h1) h2
        have a2 := hLspec q₂ (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) c) h3) h4
        have htri := abs_sub_le (g q₁) L₂ (g q₂); rw [abs_sub_comm L₂ (g q₂)] at htri
        linarith [show ε = ((b : ℝ) - (a : ℝ)) / 2 from rfl]
    · refine ⟨-c, by linarith, fun q₁ _ _ hq2 _ _ ↦ ?_, fun q₁ _ _ hq2 _ _ ↦ ?_⟩ <;>
        exact absurd (NNRat.cast_nonneg q₁) (not_le_of_gt (show (q₁ : ℝ) < 0 by linarith))
  choose δ hδ_pos hδR hδL using hloc
  obtain ⟨S, hScov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).elim_finite_subcover
    (fun c : ℝ ↦ Set.Ioo (c - δ c) (c + δ c)) (fun _ ↦ isOpen_Ioo) fun x _ ↦
      mem_iUnion.mpr ⟨x, by linarith [hδ_pos x], by linarith [hδ_pos x]⟩
  let E : Finset ℝ := S ∪ S.image (fun c ↦ c + δ c)
  refine ⟨E.card + 1, fun ⟨q, hq_mono, hq_le, hq_alt⟩ ↦ ?_⟩
  have hhit : ∀ j : Fin (E.card + 1), ∃ e ∈ E,
      (q ⟨2 * j.1, by omega⟩ : ℝ) ≤ e ∧ e ≤ (q ⟨2 * j.1 + 1, by omega⟩ : ℝ) := fun j ↦ by
    by_contra hno; push Not at hno
    let q₁ := q ⟨2 * j.1, by omega⟩; let q₂ := q ⟨2 * j.1 + 1, by omega⟩
    have hq12 : (q₁ : ℝ) < (q₂ : ℝ) := by
      exact_mod_cast hq_mono (show (⟨2 * j.1, by omega⟩ : Fin (2 * (E.card + 1))) <
        (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * (E.card + 1))) from Nat.lt_succ_self _)
    obtain ⟨c, hcS, hc1, hc2⟩ :=
      mem_iUnion₂.mp (hScov ⟨NNRat.cast_nonneg q₁, by exact_mod_cast hq_le ⟨2 * j.1, by omega⟩⟩)
    rcases lt_trichotomy (q₁ : ℝ) c with hlt | heq | hgt
    · have hq2_lt : (q₂ : ℝ) < c := not_le.mp fun hge ↦
        (not_le_of_gt (hno c (Finset.mem_union_left _ hcS) hlt.le)) hge
      linarith [hδL c q₁ q₂ hc1 hlt (hc1.trans hq12) hq2_lt, (hq_alt j).1, (hq_alt j).2,
        le_abs_self (g q₁ - g q₂)]
    · exact (not_le_of_gt (hno c (Finset.mem_union_left _ hcS) heq.le)) (heq ▸ hq12.le)
    · have hq2_lt : (q₂ : ℝ) < c + δ c := not_le.mp fun hge ↦
        (not_le_of_gt (hno (c + δ c) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcS))
          hc2.le)) hge
      linarith [hδR c q₁ q₂ hgt hc2 (hgt.trans hq12) hq2_lt, (hq_alt j).1, (hq_alt j).2,
        le_abs_self (g q₁ - g q₂)]
  choose e heE he_lo he_hi using hhit
  have hφ_inj : Function.Injective (fun j : Fin (E.card + 1) ↦ (⟨e j, heE j⟩ : {x : ℝ // x ∈ E})) :=
    fun j₁ j₂ hφ ↦ by
      have he_eq : e j₁ = e j₂ := congrArg Subtype.val hφ
      by_contra hne
      wlog hlt : j₁ < j₂ generalizing j₁ j₂
      · exact this j₂ j₁ hφ.symm he_eq.symm (fun h ↦ hne h.symm)
          (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne h.symm))
      have : (q ⟨2 * j₁.1 + 1, by omega⟩ : ℝ) < (q ⟨2 * j₂.1, by omega⟩ : ℝ) := by
        exact_mod_cast hq_mono (show (⟨2 * j₁.1 + 1, by omega⟩ : Fin (2 * (E.card + 1))) <
          (⟨2 * j₂.1, by omega⟩ : Fin (2 * (E.card + 1))) from by simp only [Fin.mk_lt_mk]; omega)
      linarith [he_hi j₁, he_lo j₂]
  have hcard := Fintype.card_le_of_injective _ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

section RationalPathMeasureSetup

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m] {ℰ : SymmetricDirichletForm m}

/-- The Kolmogorov rational-time path measure on `ℚ≥0 → OnePoint E` associated with
`rts : RationalTransitionSemigroup ℰ` started at `x : OnePoint E`. -/
noncomputable def ratProb (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E) :
    @Measure (ℚ≥0 → OnePoint E)
      (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E))) :=
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  rationalPathMeasure rts.kernel rts.kernel_chapman_kolmogorov x

/-- Definitional equation for `ratProb`. -/
theorem ratProb_def (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E) :
    ratProb rts x =
      let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
      have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
      have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
      rationalPathMeasure rts.kernel rts.kernel_chapman_kolmogorov x := by rfl

private lemma isProbabilityMeasure_ratProb (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) :
    @IsProbabilityMeasure (ℚ≥0 → OnePoint E)
      (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E)))
      (ratProb rts x) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  rw [ratProb_def]
  exact isProbabilityMeasure_rationalPathMeasure rts.kernel rts.kernel_chapman_kolmogorov x

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
private lemma kernel_inv_compl_exc (rts : RationalTransitionSemigroup ℰ)
    (q : {q : ℚ // 0 < q}) {y : OnePoint E} (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    rts.kernel q y ((OnePoint.some '' rts.exc)ᶜ)ᶜ = 0 := by
  rw [compl_compl]
  cases y with
  | infty =>
    let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
    rw [rts.kernel_infty q, Measure.dirac_apply' _
      ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable)]; simp
  | coe x => exact rts.kernel_invariant_compl_exc q x fun h ↦ hy (mem_image_of_mem _ h)

/-- For any bounded nonnegative `(rts.kernel, α)`-supermedian Borel function `u` on
`(OnePoint.some '' rts.exc)ᶜ` and starting point `x ∈ (OnePoint.some '' rts.exc)ᶜ`, the
finite-oscillation event `hasFiniteOscillations u α` has full measure under `ratProb rts x`. -/
theorem ratProb_mem_hasFiniteOscillations_ae (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {α M : ℝ} (hα : 0 ≤ α) {u : OnePoint E → ℝ}
    (hu_meas : @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _ u)
    (hu_bounds : ∀ y, 0 ≤ u y ∧ u y ≤ M)
    (hsuper : ∀ (q : {q : ℚ // 0 < q}), ∀ y ∈ (OnePoint.some '' rts.exc)ᶜ,
      ∫ z, u z ∂(rts.kernel q y) ≤ Real.exp (α * (q.1 : ℝ)) * u y) :
    ratProb rts x (hasFiniteOscillations u α)ᶜ = 0 := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  have hS₀ : MeasurableSet (OnePoint.some '' rts.exc)ᶜ :=
    ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable).compl
  rw [ratProb_def]
  change rationalPathMeasure rts.kernel rts.kernel_chapman_kolmogorov x
    {ω | ¬ ω ∈ hasFiniteOscillations u α} = 0
  rw [← ae_iff]
  filter_upwards [rationalPathMeasure_ae_hasRightAndLeftLimits rts.kernel
    rts.kernel_chapman_kolmogorov hS₀ (fun q _ hy ↦ kernel_inv_compl_exc rts q hy)
    hx hα hu_meas hu_bounds hsuper] with ω hω
  exact mem_hasFiniteOscillations_of_hasRightAndLeftLimits α fun t ↦ by
    rw [ratRightFilter_def, ratLeftFilter_def]; exact hω t

end RationalPathMeasureSetup

section GoodRatEventDef

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m] {ℰ : SymmetricDirichletForm m}

/-- The Borel-measurable event of good rational paths for `rts`: finite oscillations of all
nonnegative core resolvents, bounded-horizon retention in the regular core nest and in the open
exhaustions of the exceptional set, no post-near-zero jumps for the 1-resolvent, and permanence in
`(OnePoint.some '' rts.exc)ᶜ`. -/
def goodRatEvent (rts : RationalTransitionSemigroup ℰ) : Set (ℚ≥0 → OnePoint E) :=
  (⋂ α : {q : ℚ // 0 < q}, ⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x),
      hasFiniteOscillations (fun y ↦ Option.elim y 0 (rts.resBorel α f)) (α.1 : ℝ)) ∩
  (⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
      {ω | ω q ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ}) ∩
  (⋂ n : ℕ, ⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
      {ω | ω q ∈ (OnePoint.some '' rts.excOpen n k)ᶜ}) ∩
  (⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x), ⋂ T : ℕ, ⋂ m : ℕ, ⋃ r : ℕ,
      {ω | ¬ ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ (T : ℚ≥0) ∧
        Real.exp (-(q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
          1 / ((r : ℝ) + 1) ∧
        1 / ((m : ℝ) + 1) <
          Real.exp (-(q₂ : ℝ)) * Option.elim (ω q₂) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f)}) ∩
  (⋂ q : ℚ≥0, {ω | ω q ∈ (OnePoint.some '' rts.exc)ᶜ})

/-- Definitional equation for `goodRatEvent`. -/
theorem goodRatEvent_def (rts : RationalTransitionSemigroup ℰ) :
    goodRatEvent rts =
      (⋂ α : {q : ℚ // 0 < q}, ⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x),
          hasFiniteOscillations (fun y ↦ Option.elim y 0 (rts.resBorel α f)) (α.1 : ℝ)) ∩
      (⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
          {ω | ω q ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ}) ∩
      (⋂ n : ℕ, ⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
          {ω | ω q ∈ (OnePoint.some '' rts.excOpen n k)ᶜ}) ∩
      (⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x), ⋂ T : ℕ, ⋂ m : ℕ, ⋃ r : ℕ,
          {ω | ¬ ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ (T : ℚ≥0) ∧
            Real.exp (-(q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
              1 / ((r : ℝ) + 1) ∧
            1 / ((m : ℝ) + 1) <
              Real.exp (-(q₂ : ℝ)) * Option.elim (ω q₂) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f)}) ∩
      (⋂ q : ℚ≥0, {ω | ω q ∈ (OnePoint.some '' rts.exc)ᶜ}) := by rfl

/-- `goodRatEvent rts` is measurable in the product Borel σ-algebra on `ℚ≥0 → OnePoint E`. -/
theorem measurableSet_goodRatEvent [T2Space E]
    (rts : RationalTransitionSemigroup ℰ) :
    @MeasurableSet (ℚ≥0 → OnePoint E)
      (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E)))
      (goodRatEvent rts) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have hCountQ : Countable ℚ≥0 := countable_nnrat
  have _ : Countable rts.core := rts.core_countable.to_subtype
  rw [goodRatEvent_def]
  refine (((MeasurableSet.iInter fun α ↦ MeasurableSet.iInter fun f ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_hasFiniteOscillations
        (measurable_option_elim_onePoint (rts.resBorel_measurable α f)) (α.1 : ℝ)).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun _ ↦ measurable_pi_apply q
        (OnePoint.isOpen_image_coe.mpr (rts.rcn.isOpen_nest k)).isClosed_compl.measurableSet)).inter
    (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ measurable_pi_apply q
        (OnePoint.isOpen_image_coe.mpr
          (rts.isOpen_excOpen n k)).isClosed_compl.measurableSet)).inter
    ?_ |>.inter (MeasurableSet.iInter fun q ↦ measurable_pi_apply q
      ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable).compl)
  refine MeasurableSet.iInter fun f ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun r ↦ ?_
  have hres := measurable_option_elim_onePoint (rts.resBorel_measurable ⟨1, zero_lt_one⟩ f)
  convert (MeasurableSet.iUnion fun q₁ : ℚ≥0 ↦ MeasurableSet.iUnion fun q₂ : ℚ≥0 ↦
    MeasurableSet.iUnion fun (_ : q₁ ≤ q₂ ∧ q₂ ≤ (T : ℚ≥0)) ↦
      (((measurable_const (a := Real.exp (-(q₁ : ℝ)))).mul
          (hres.comp (measurable_pi_apply q₁)))
          (measurableSet_Iio (a := 1 / ((r : ℝ) + 1)))).inter
        (((measurable_const (a := Real.exp (-(q₂ : ℝ)))).mul
          (hres.comp (measurable_pi_apply q₂)))
          (measurableSet_Ioi (a := 1 / ((m : ℝ) + 1))))).compl using 1
  ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_preimage,
    mem_Iio, mem_Ioi, Function.comp_apply, Pi.mul_apply, exists_prop, and_assoc]

private lemma resBorel_option_elim_eq_resMod (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : rts.core) {y : OnePoint E}
    (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    Option.elim y 0 (rts.resBorel α f) = Option.elim y 0 (rts.rcn.resMod α f) := by
  cases y with
  | infty => rfl
  | coe x => exact rts.resBorel_eq_on_compl α f x fun hx ↦ hy (mem_image_of_mem _ hx)

private lemma core_pos_neg_decomp
    (rts : RationalTransitionSemigroup ℰ) (f : rts.core) :
    ∃ fp fn : rts.core, (∀ x, 0 ≤ fp.1 x) ∧ (∀ x, 0 ≤ fn.1 x) ∧
      ∀ y : OnePoint E,
        onePointExtendCc f.1 y = onePointExtendCc fp.1 y - onePointExtendCc fn.1 y := by
  refine ⟨⟨f.1 ⊔ 0, (rts.core_closed_ops f.1 f.2 0 rts.core_zero).2.2.2.1⟩,
    ⟨(0 - f.1) ⊔ 0, (rts.core_closed_ops _
      (rts.core_closed_ops 0 rts.core_zero f.1 f.2).2.1 0 rts.core_zero).2.2.2.1⟩,
    fun _ ↦ le_sup_right, fun _ ↦ le_sup_right, fun y ↦ ?_⟩
  cases y with
  | infty => simp
  | coe x =>
    simp only [onePointExtendCc_some]; change f.1 x = max (f.1 x) 0 - max (0 - f.1 x) 0
    rcases le_total 0 (f.1 x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Every rational path in `goodRatEvent rts` belongs to `GoodRatPath E`: it has right limits at
all `t ≥ 0`, left limits at all `t > 0`, and stays absorbed at `OnePoint.infty` after reaching
`OnePoint.infty` as a right or left limit. -/
theorem goodRatEvent_subset_goodRatPath [LocallyCompactSpace E] [T2Space E]
    (rts : RationalTransitionSemigroup ℰ) :
    goodRatEvent rts ⊆ GoodRatPath E := by
  intro ω hω
  rw [GoodRatPath_def]; rw [goodRatEvent_def] at hω
  obtain ⟨⟨⟨⟨hosc, hnest⟩, hexc⟩, hcem⟩, hinv⟩ := hω
  simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hosc hnest hexc hcem hinv
  have hcc_lim : ∀ (f : rts.core) (t : ℝ≥0),
      (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ onePointExtendCc f.1 (ω q)) (ratRightFilter t) (𝓝 L)) ∧
      (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ onePointExtendCc f.1 (ω q))
        (ratLeftFilter t) (𝓝 L)) := by
    have hnn_lim : ∀ (f : rts.core), (∀ x, 0 ≤ f.1 x) → ∀ (t : ℝ≥0),
        (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ onePointExtendCc f.1 (ω q)) (ratRightFilter t) (𝓝 L)) ∧
        (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ onePointExtendCc f.1 (ω q))
          (ratLeftFilter t) (𝓝 L)) := fun f hf t ↦ by
      obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
      have htT : t < ((T : ℚ≥0) : ℝ≥0) := by exact_mod_cast hT
      obtain ⟨k, hk⟩ := hnest T
      have happrox : ∀ ε > 0, ∃ r : ℕ, ∀ q : ℚ≥0, q ≤ (T : ℚ≥0) →
          |((rts.rcn.alphaSeq r).1 : ℝ) *
            Option.elim (ω q) 0 (rts.resBorel (rts.rcn.alphaSeq r) f) -
            onePointExtendCc f.1 (ω q)| < ε := fun ε hε ↦ by
        obtain ⟨r, hr⟩ := (Metric.tendstoUniformlyOn_iff.mp
          (rts.rcn.tendstoUniformlyOn_resMod k f) ε hε).exists
        refine ⟨r, fun q hqT ↦ ?_⟩
        rw [resBorel_option_elim_eq_resMod rts _ f (hinv q), abs_sub_comm]
        simpa [Real.dist_eq] using hr (ω q) (hk q hqT)
      have hlim_r : ∀ r : ℕ,
          (∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ ((rts.rcn.alphaSeq r).1 : ℝ) *
            Option.elim (ω q) 0 (rts.resBorel (rts.rcn.alphaSeq r) f))
              (ratRightFilter t) (𝓝 L)) ∧
          (0 < t → ∃ L : ℝ, Tendsto (fun q : ℚ≥0 ↦ ((rts.rcn.alphaSeq r).1 : ℝ) *
            Option.elim (ω q) 0 (rts.resBorel (rts.rcn.alphaSeq r) f))
              (ratLeftFilter t) (𝓝 L)) := fun r ↦ by
        obtain ⟨M, hM0, hM⟩ := rts.resBorel_bdd (rts.rcn.alphaSeq r) f
        have hrl := hasRightAndLeftLimits_of_mem_hasFiniteOscillations
          (fun y ↦ by cases y with
            | infty => simpa [option_elim_infty] using hM0
            | coe x => exact hM x) (hosc (rts.rcn.alphaSeq r) f hf) t
        exact ⟨let ⟨_, hL⟩ := hrl.1; ⟨_, tendsto_const_nhds.mul hL⟩,
          fun ht ↦ let ⟨_, hL⟩ := hrl.2 ht; ⟨_, tendsto_const_nhds.mul hL⟩⟩
      have _ : (ratRightFilter t).NeBot := ratRightFilter_neBot t
      refine ⟨exists_tendsto_of_uniform_approx (ratRightFilter_def t ▸ eventually_ratFilter_le htT)
          happrox fun r ↦ (hlim_r r).1, fun ht ↦ ?_⟩
      have _ : (ratLeftFilter t).NeBot := ratLeftFilter_neBot ht
      exact exists_tendsto_of_uniform_approx (ratLeftFilter_def t ▸ eventually_ratFilter_le htT)
        happrox fun r ↦ (hlim_r r).2 ht
    intro f t; obtain ⟨fp, fn, hfp, hfn, hf_eq⟩ := core_pos_neg_decomp rts f
    exact ⟨let ⟨_, hLp⟩ := (hnn_lim fp hfp t).1; let ⟨_, hLn⟩ := (hnn_lim fn hfn t).1
           ⟨_, (hLp.sub hLn).congr fun q ↦ (hf_eq (ω q)).symm⟩,
      fun ht ↦ let ⟨_, hLp⟩ := (hnn_lim fp hfp t).2 ht; let ⟨_, hLn⟩ := (hnn_lim fn hfn t).2 ht
               ⟨_, (hLp.sub hLn).congr fun q ↦ (hf_eq (ω q)).symm⟩⟩
  have hright : ∀ t : ℝ≥0, ∃ y : OnePoint E, Tendsto ω (ratRightFilter t) (𝓝 y) := fun t ↦
    exists_ratRightLimit_of_dense_cc (fun g ε hε ↦ rts.core_dense g ε hε)
      fun f hf ↦ (hcc_lim ⟨f, hf⟩ t).1
  refine ⟨hright, fun t ht ↦ exists_ratLeftLimit_of_dense_cc (fun g ε hε ↦ rts.core_dense g ε hε)
    ht fun f hf ↦ (hcc_lim ⟨f, hf⟩ t).2 ht, fun s t hst hinf ↦ ?_⟩
  obtain ⟨y, hy⟩ := hright t
  suffices hy_eq : y = OnePoint.infty by rwa [← hy_eq]
  obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
  have htT : t < ((T : ℚ≥0) : ℝ≥0) := by exact_mod_cast hT
  have hsT : s < ((T : ℚ≥0) : ℝ≥0) := lt_of_le_of_lt hst htT
  obtain ⟨k, hk⟩ := hnest T
  have hev_t : ∀ᶠ q : ℚ≥0 in ratRightFilter t, q ≤ (T : ℚ≥0) :=
    ratRightFilter_def t ▸ eventually_ratFilter_le htT
  have _ : (ratRightFilter t).NeBot := ratRightFilter_neBot t
  have hy_nest : y ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ :=
    (OnePoint.isOpen_image_coe.mpr (rts.rcn.isOpen_nest k)).isClosed_compl.mem_of_tendsto hy
      (hev_t.mono fun q hq ↦ hk q hq)
  have hy_exc : y ∈ (OnePoint.some '' rts.exc)ᶜ := by
    rw [rts.exc_eq_iUnion, image_iUnion, compl_iUnion, mem_iInter]; intro n
    obtain ⟨kn, hkn⟩ := hexc n T
    exact compl_subset_compl.mpr (image_mono (rts.excSeq_subset_excOpen n kn))
      ((OnePoint.isOpen_image_coe.mpr (rts.isOpen_excOpen n kn)).isClosed_compl.mem_of_tendsto hy
        (hev_t.mono fun q hq ↦ hkn q hq))
  have hres1_zero : ∀ (f : rts.core), (∀ x, 0 ≤ f.1 x) →
      Option.elim y 0 (rts.rcn.resMod ⟨1, zero_lt_one⟩ f) = 0 := fun f hf ↦ by
    let u : OnePoint E → ℝ := fun z ↦ Option.elim z 0 (rts.rcn.resMod ⟨1, zero_lt_one⟩ f)
    have hu_cont : ContinuousOn u (OnePoint.some '' rts.rcn.nest k)ᶜ :=
      rts.rcn.continuousOn_resMod k ⟨1, zero_lt_one⟩ f
    have hu_nn : ∀ z ∈ (OnePoint.some '' rts.exc)ᶜ, 0 ≤ u z := fun z hz ↦ by
      dsimp only [u]; rw [← resBorel_option_elim_eq_resMod rts ⟨1, zero_lt_one⟩ f hz]
      cases z with | infty => exact le_rfl | coe w => exact rts.resBorel_nonneg_of_nonneg _ f hf w
    have h_small : ∀ (r : ℕ) (q₂ : ℚ≥0), t < (q₂ : ℝ≥0) →
        ∃ q₁ : ℚ≥0, q₁ ≤ q₂ ∧
          Real.exp (-(q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
            1 / ((r : ℝ) + 1) := fun r q₂ hq₂ ↦ by
      have hsub : ∀ {l : Filter ℚ≥0} [l.NeBot], Tendsto ω l (𝓝 OnePoint.infty) →
          (∀ᶠ q : ℚ≥0 in l, q ≤ (T : ℚ≥0)) → (∀ᶠ q : ℚ≥0 in l, q ≤ q₂) →
          ∃ q₁ : ℚ≥0, q₁ ≤ q₂ ∧
            Real.exp (-(q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
              1 / ((r : ℝ) + 1) := fun {l} _ hω_l hleT hleq₂ ↦ by
        have hu_l : Tendsto (fun q : ℚ≥0 ↦ u (ω q)) l (𝓝 0) :=
          (hu_cont OnePoint.infty OnePoint.infty_notMem_image_coe).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω_l
              (hleT.mono fun q hq ↦ hk q hq))
        refine (hleq₂.and ?_).exists
        filter_upwards [hu_l (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1)))]
          with q hq
        rw [resBorel_option_elim_eq_resMod rts ⟨1, zero_lt_one⟩ f (hinv q)]
        have hexp : Real.exp (-(q : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNRat.cast_nonneg q))
        have hq' : u (ω q) < 1 / ((r : ℝ) + 1) := hq
        have hnn := hu_nn (ω q) (hinv q)
        change Real.exp (-(q : ℝ)) * u (ω q) < 1 / ((r : ℝ) + 1); nlinarith
      rcases hinf with hinfR | ⟨hs0, hinfL⟩
      · have _ : (ratRightFilter s).NeBot := ratRightFilter_neBot s
        exact hsub hinfR (ratRightFilter_def s ▸ eventually_ratFilter_le hsT)
          (ratRightFilter_def s ▸ eventually_ratFilter_le (lt_of_le_of_lt hst hq₂))
      · have _ : (ratLeftFilter s).NeBot := ratLeftFilter_neBot hs0
        exact hsub hinfL (ratLeftFilter_def s ▸ eventually_ratFilter_le hsT)
          (ratLeftFilter_def s ▸ eventually_ratFilter_le (lt_of_le_of_lt hst hq₂))
    have hle_m : ∀ m : ℕ, Real.exp (-(t : ℝ)) * u y ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
      obtain ⟨r, hr⟩ := hcem f hf T m
      have hq_le : ∀ᶠ q : ℚ≥0 in ratRightFilter t,
          Real.exp (-(q : ℝ)) * u (ω q) ≤ 1 / ((m : ℝ) + 1) := by
        filter_upwards [hev_t, ratRightFilter_def t ▸ Filter.preimage_mem_comap
          (m := fun q : ℚ≥0 ↦ (q : ℝ≥0)) self_mem_nhdsWithin] with q₂ hq₂T hq₂t
        obtain ⟨q₁, hq₁₂, hq₁lt⟩ := h_small r q₂ hq₂t
        by_contra hgt; push Not at hgt; dsimp only [u] at hgt
        rw [← resBorel_option_elim_eq_resMod rts ⟨1, zero_lt_one⟩ f (hinv q₂)] at hgt
        exact hr ⟨q₁, q₂, hq₁₂, hq₂T, hq₁lt, hgt⟩
      have hexp_t : Tendsto (fun q : ℚ≥0 ↦ Real.exp (-(q : ℝ))) (ratRightFilter t)
          (𝓝 (Real.exp (-(t : ℝ)))) := by
        rw [ratRightFilter_def]
        simpa only [neg_one_mul] using tendsto_exp_mul_ratFilter (-1) (Set.Ioi t) t
      exact le_of_tendsto (hexp_t.mul ((hu_cont y hy_nest).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
          (hev_t.mono fun q hq ↦ hk q hq)))) hq_le
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hle_m) (Real.exp_pos _))
      (hu_nn y hy_exc)
  cases y with
  | infty => rfl
  | coe z =>
    exfalso
    have hz_exc : z ∉ rts.exc := fun h ↦ hy_exc (mem_image_of_mem _ h)
    obtain ⟨g₀, hg₀_one, hg₀_comp, _, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_univ
        (subset_univ {z})
    obtain ⟨f₀, hf₀, hf₀g⟩ := rts.core_dense ⟨g₀, hg₀_comp⟩ (1 / 4) (by norm_num)
    let f : rts.core := ⟨f₀ ⊔ 0, (rts.core_closed_ops f₀ hf₀ 0 rts.core_zero).2.2.2.1⟩
    have hfz_pos : (0 : ℝ) < f.1 z := lt_of_lt_of_le (by
      have h1 : |f₀ z - 1| < 1 / 4 := by
        have := hf₀g z; change |f₀ z - g₀ z| < 1 / 4 at this; rwa [hg₀_one rfl] at this
      linarith [(abs_lt.mp h1).1]) (le_sup_left : f₀ z ≤ f.1 z)
    have htend_z := (rts.rcn.tendstoUniformlyOn_resMod k f).tendsto_at hy_nest
    simp only [onePointExtendCc_some, option_elim_some] at htend_z
    obtain ⟨r, hr_pos, hr_ge1⟩ := ((htend_z.eventually (Ioi_mem_nhds hfz_pos)).and
      (rts.rcn.tendsto_alphaSeq.eventually_ge_atTop (1 : ℝ))).exists
    have hres_pos := pos_of_mul_pos_right hr_pos (Rat.cast_pos.mpr (rts.rcn.alphaSeq r).2).le
    have hle1 := rts.resBorel_le_one_of_ge_one (rts.rcn.alphaSeq r) f (by exact_mod_cast hr_ge1)
      (fun _ ↦ le_sup_right) z hz_exc
    rw [rts.resBorel_eq_on_compl _ f z hz_exc, rts.resBorel_eq_on_compl _ f z hz_exc] at hle1
    linarith [show rts.rcn.resMod ⟨1, zero_lt_one⟩ f z = 0 from hres1_zero f (fun _ ↦ le_sup_right)]

private lemma ratProb_avoid_open_family_ae
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    (rts : RationalTransitionSemigroup ℰ) {y : OnePoint E}
    (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) {W : ℕ → Set E} {pot : ℕ → E → ℝ}
    (hpot_m : ∀ k, Measurable (pot k)) (hpot_b : ∀ k x, 0 ≤ pot k x ∧ pot k x ≤ 1)
    (hpot_one : ∀ k x, x ∈ W k → x ∉ rts.exc → pot k x = 1)
    (hpot_zero : ∀ x, x ∉ rts.exc → Tendsto (fun k ↦ pot k x) atTop (𝓝 0))
    (hpot_sup : ∀ (k : ℕ) (q : {q : ℚ // 0 < q}), ∀ z ∈ (OnePoint.some '' rts.exc)ᶜ,
      ∫ w, Option.elim w 0 (pot k) ∂(rts.kernel q z) ≤ Real.exp (q.1 : ℝ) * Option.elim z 0 (pot k))
    (T : ℕ) :
    ∀ᵐ ω ∂(ratProb rts y), ∃ k : ℕ, ∀ q : ℚ≥0, q ≤ (T : ℚ≥0) → ω q ∈ (OnePoint.some '' W k)ᶜ := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  have hS₀ : MeasurableSet (OnePoint.some '' rts.exc)ᶜ :=
    ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable).compl
  have hinv_ae : ∀ᵐ ω ∂(ratProb rts y), ∀ q : ℚ≥0, ω q ∈ (OnePoint.some '' rts.exc)ᶜ := by
    rw [ratProb_def]
    exact rationalPathMeasure_mem_invariant_ae rts.kernel rts.kernel_chapman_kolmogorov
      hS₀ (fun q _ hz ↦ kernel_inv_compl_exc rts q hz) hy
  let lam : ℝ := (1 / 2 : ℝ) * Real.exp (-(T : ℝ))
  let Bad : Set (ℚ≥0 → OnePoint E) := ⋂ k : ℕ, {ω | ∃ q : ℚ≥0, q ≤ (T : ℚ≥0) ∧
    lam < Real.exp (-(1 : ℝ) * (q : ℝ)) * Option.elim (ω q) 0 (pot k)}
  have hBad_zero : ratProb rts y Bad = 0 := by
    have h0 : Tendsto (fun k ↦ Option.elim y 0 (pot k)) atTop (𝓝 0) := by
      cases y with
      | infty => exact tendsto_const_nhds
      | coe x => exact hpot_zero x fun hx ↦ hy (mem_image_of_mem _ hx)
    refine le_antisymm (ge_of_tendsto' (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa only [zero_div] using h0.div_const lam))
      fun k ↦ ?_) bot_le
    rw [ratProb_def]
    exact (measure_mono (Set.iInter_subset _ k)).trans
      (rationalPathMeasure_doob_maximal rts.kernel rts.kernel_chapman_kolmogorov
        hS₀ (fun q _ hz ↦ kernel_inv_compl_exc rts q hz) hy zero_le_one
        (measurable_option_elim_onePoint (hpot_m k))
        (fun z ↦ by cases z with | infty => exact ⟨le_rfl, zero_le_one⟩ | coe x => exact hpot_b k x)
        (fun q z hz ↦ by simpa only [one_mul] using hpot_sup k q z hz) (T : ℚ≥0) (by positivity))
  have hnotBad : ∀ᵐ ω ∂(ratProb rts y), ω ∉ Bad := by
    rw [ae_iff]; convert hBad_zero using 2; ext ω; simp
  filter_upwards [hinv_ae, hnotBad] with ω hω_inv hω_nb
  simp only [Bad, mem_iInter, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hω_nb
  obtain ⟨k, hk⟩ := hω_nb
  refine ⟨k, fun q hqT ⟨x, hxW, hqx⟩ ↦ ?_⟩
  have hle := hk q hqT
  rw [show Option.elim (ω q) 0 (pot k) = 1 by
      rw [← hqx, option_elim_some,
        hpot_one k x hxW fun hx ↦ hω_inv q (hqx ▸ mem_image_of_mem _ hx)],
    mul_one, neg_one_mul] at hle
  have hexp_ge : Real.exp (-(T : ℝ)) ≤ Real.exp (-(q : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hqT))
  dsimp [lam] at hle; linarith [Real.exp_pos (-(T : ℝ))]

/-- For every starting point `y ∈ (OnePoint.some '' rts.exc)ᶜ`, `goodRatEvent rts` has full
measure under `ratProb rts y`. -/
theorem ratProb_goodRatEvent_compl_eq_zero
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    (rts : RationalTransitionSemigroup ℰ) {y : OnePoint E}
    (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    ratProb rts y (goodRatEvent rts)ᶜ = 0 := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  have _ : Countable rts.core := rts.core_countable.to_subtype
  have hS₀ : MeasurableSet (OnePoint.some '' rts.exc)ᶜ :=
    ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable).compl
  change ratProb rts y {ω | ¬ ω ∈ goodRatEvent rts} = 0
  rw [← ae_iff, goodRatEvent_def]
  have h1 : ∀ᵐ ω ∂(ratProb rts y), ω ∈
      ⋂ α : {q : ℚ // 0 < q}, ⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x),
        hasFiniteOscillations (fun z ↦ Option.elim z 0 (rts.resBorel α f)) (α.1 : ℝ) := by
    simp only [mem_iInter]
    rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro f; rw [ae_all_iff]; intro hf
    obtain ⟨M, hM0, hM⟩ := rts.resBorel_bdd α f
    exact ae_iff.mpr (ratProb_mem_hasFiniteOscillations_ae rts hy (Rat.cast_pos.mpr α.2).le
      (measurable_option_elim_onePoint (rts.resBorel_measurable α f))
      (fun z ↦ match z with
        | OnePoint.infty => ⟨le_rfl, hM0⟩
        | OnePoint.some x => ⟨rts.resBorel_nonneg_of_nonneg α f hf x, (abs_le.mp (hM x)).2⟩)
      (rts.resBorel_supermedian α · f hf))
  have h2 : ∀ᵐ ω ∂(ratProb rts y), ω ∈ ⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
      {ω | ω q ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ} := by
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]; rw [ae_all_iff]; intro T
    exact ratProb_avoid_open_family_ae rts hy rts.nestPot_measurable rts.nestPot_bounds
      rts.nestPot_eq_one rts.nestPot_tendsto_zero rts.nestPot_supermedian T
  have h3 : ∀ᵐ ω ∂(ratProb rts y), ω ∈ ⋂ n : ℕ, ⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : q ≤ (T : ℚ≥0)),
      {ω | ω q ∈ (OnePoint.some '' rts.excOpen n k)ᶜ} := by
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro T
    exact ratProb_avoid_open_family_ae rts hy (rts.excPot_measurable n) (rts.excPot_bounds n)
      (rts.excPot_eq_one n) (rts.excPot_tendsto_zero n) (rts.excPot_supermedian n) T
  have h4 : ∀ᵐ ω ∂(ratProb rts y), ω ∈
      ⋂ f : rts.core, ⋂ (_ : ∀ x, 0 ≤ f.1 x), ⋂ T : ℕ, ⋂ m : ℕ, ⋃ r : ℕ,
        {ω | ¬ ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ (T : ℚ≥0) ∧
          Real.exp (-(q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
            1 / ((r : ℝ) + 1) ∧
          1 / ((m : ℝ) + 1) <
            Real.exp (-(q₂ : ℝ)) * Option.elim (ω q₂) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f)} := by
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [ae_all_iff]; intro f; rw [ae_all_iff]; intro hf
    rw [ae_all_iff]; intro T; rw [ae_all_iff]; intro m
    obtain ⟨M, hM0, hM⟩ := rts.resBorel_bdd ⟨1, zero_lt_one⟩ f
    let Bad : Set (ℚ≥0 → OnePoint E) := ⋂ r : ℕ, {ω | ∃ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ ∧ q₂ ≤ (T : ℚ≥0) ∧
      Real.exp (-(1 : ℝ) * (q₁ : ℝ)) * Option.elim (ω q₁) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f) <
        1 / ((r : ℝ) + 1) ∧
      1 / ((m : ℝ) + 1) <
        Real.exp (-(1 : ℝ) * (q₂ : ℝ)) * Option.elim (ω q₂) 0 (rts.resBorel ⟨1, zero_lt_one⟩ f)}
    have hBad0 : ratProb rts y Bad = 0 := by
      have htend : Tendsto (fun r : ℕ ↦
          ENNReal.ofReal ((1 / ((r : ℝ) + 1)) / (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [zero_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.div_const (1 / ((m : ℝ) + 1)))
      refine le_antisymm (ge_of_tendsto' htend fun r ↦ ?_) bot_le
      rw [ratProb_def]
      exact (measure_mono (Set.iInter_subset _ r)).trans
        (rationalPathMeasure_doob_post_stopping_maximal rts.kernel rts.kernel_chapman_kolmogorov
          hS₀ (fun q _ hz ↦ kernel_inv_compl_exc rts q hz) hy zero_le_one
          (measurable_option_elim_onePoint (rts.resBorel_measurable ⟨1, zero_lt_one⟩ f))
          (fun z ↦ match z with
            | OnePoint.infty => ⟨le_rfl, hM0⟩
            | OnePoint.some x => ⟨rts.resBorel_nonneg_of_nonneg _ f hf x, (abs_le.mp (hM x)).2⟩)
          (fun q z hz ↦ by simpa only [Rat.cast_one, one_mul] using
            rts.resBorel_supermedian ⟨1, zero_lt_one⟩ q f hf z hz)
          (T : ℚ≥0) (by positivity) (by positivity))
    rw [ae_iff]; refine le_antisymm ((measure_mono fun ω hω ↦ ?_).trans hBad0.le) bot_le
    simp only [mem_ofPred_eq] at hω; push Not at hω
    simpa only [Bad, mem_iInter, mem_ofPred_eq, neg_one_mul] using hω
  have h5 : ∀ᵐ ω ∂(ratProb rts y), ω ∈ ⋂ q : ℚ≥0, {ω | ω q ∈ (OnePoint.some '' rts.exc)ᶜ} := by
    simp only [mem_iInter, mem_ofPred_eq]; rw [ratProb_def]
    exact rationalPathMeasure_mem_invariant_ae rts.kernel rts.kernel_chapman_kolmogorov
      hS₀ (fun q _ hz ↦ kernel_inv_compl_exc rts q hz) hy
  filter_upwards [h1, h2, h3, h4, h5] with ω a b c d e; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

end GoodRatEventDef

end GoodRatEventSection

/-! ### Section 2: Regularized Càdlàg Path Measure `huntProb` and Rational Markov Property -/

section HuntProbSection

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m] {ℰ : SymmetricDirichletForm m}

/-- The regularized càdlàg absorbed path measure `huntProb rts x` on
`(CadlagAbsorbedPath E, cadlagMeasurableSpace E)`: points of `OnePoint.some '' rts.exc` are
trapped at the constant path, while points outside `OnePoint.some '' rts.exc` receive the
pushforward of `ratProb rts x` under `regularizeRatPathOf (goodRatEvent rts)`. -/
noncomputable def huntProb (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E) :
    @Measure (CadlagAbsorbedPath E) (cadlagMeasurableSpace E) := by
  classical
  exact if x ∈ OnePoint.some '' rts.exc then
    @Measure.dirac (CadlagAbsorbedPath E) (cadlagMeasurableSpace E) (cadlagConst x)
  else
    @Measure.map (ℚ≥0 → OnePoint E) (CadlagAbsorbedPath E)
      (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E)))
      (cadlagMeasurableSpace E)
      (regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts))
      (ratProb rts x)

private lemma huntProb_of_notMem_exc (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) :
    huntProb rts x =
      @Measure.map (ℚ≥0 → OnePoint E) (CadlagAbsorbedPath E)
        (@MeasurableSpace.pi ℚ≥0 (fun _ ↦ OnePoint E) (fun _ ↦ borel (OnePoint E)))
        (cadlagMeasurableSpace E)
        (regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts))
        (ratProb rts x) := by
  classical
  have hx' : x ∉ OnePoint.some '' rts.exc := hx
  simp only [huntProb, hx', ↓reduceIte]

/-- Every `huntProb rts x` is a probability measure on
`(CadlagAbsorbedPath E, cadlagMeasurableSpace E)`. -/
instance isProbabilityMeasure_huntProb (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E) :
    @IsProbabilityMeasure (CadlagAbsorbedPath E) (cadlagMeasurableSpace E) (huntProb rts x) := by
  classical
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  have _ : IsProbabilityMeasure (ratProb rts x) := isProbabilityMeasure_ratProb rts x
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · simp only [huntProb, hx, ↓reduceIte]; infer_instance
  · rw [huntProb_of_notMem_exc rts hx]
    have hreg := measurable_regularizeRatPathOf (goodRatEvent_subset_goodRatPath rts)
      (measurableSet_goodRatEvent rts)
    exact ⟨by rw [Measure.map_apply hreg MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- For every measurable path event `A` in `cadlagMeasurableSpace E`, the probability
`x ↦ huntProb rts x A` is Borel measurable on `OnePoint E`. -/
theorem measurable_huntProb_apply (rts : RationalTransitionSemigroup ℰ)
    {A : Set (CadlagAbsorbedPath E)} (hA : MeasurableSet[cadlagMeasurableSpace E] A) :
    @Measurable (OnePoint E) ℝ≥0∞ (borel (OnePoint E)) _ (fun x ↦ huntProb rts x A) := by
  classical
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  have hreg := measurable_regularizeRatPathOf (goodRatEvent_subset_goodRatPath rts)
    (measurableSet_goodRatEvent rts)
  rw [show (fun x : OnePoint E ↦ huntProb rts x A) = fun x ↦
      if x ∈ OnePoint.some '' rts.exc then (cadlagConst ⁻¹' A).indicator 1 x
      else rationalPathMeasure rts.kernel rts.kernel_chapman_kolmogorov x
        (regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts) ⁻¹' A) by
    ext x; by_cases hx : x ∈ OnePoint.some '' rts.exc
    · simp only [huntProb, hx, ↓reduceIte, Measure.dirac_apply' _ hA]; rfl
    · simp only [huntProb, hx, ↓reduceIte, Measure.map_apply hreg hA, ratProb_def]]
  exact Measurable.ite ((measurableSet_onePoint_some_image_iff (E := E)).mpr rts.exc_measurable)
    (measurable_const.indicator (measurable_cadlagConst hA))
    (measurable_rationalPathMeasure_apply rts.kernel rts.kernel_chapman_kolmogorov (hreg hA))

/-- Starting at any point `x ∈ rts.exc`, `huntProb rts (OnePoint.some x)` is the Dirac mass at the
constant path `cadlagConst (OnePoint.some x)`. -/
@[simp]
theorem huntProb_trap_of_mem_exc (rts : RationalTransitionSemigroup ℰ) {x : E} (hx : x ∈ rts.exc) :
    huntProb rts (OnePoint.some x) =
      @Measure.dirac (CadlagAbsorbedPath E) (cadlagMeasurableSpace E)
        (cadlagConst (OnePoint.some x)) := by
  classical
  have hmem : OnePoint.some x ∈ OnePoint.some '' rts.exc := mem_image_of_mem _ hx
  simp only [huntProb, hmem, ↓reduceIte]

/-- Starting at the cemetery state `OnePoint.infty`, `huntProb rts OnePoint.infty` is the Dirac
mass at the constant cemetery path `cadlagConst OnePoint.infty`. -/
@[simp]
theorem huntProb_infty (rts : RationalTransitionSemigroup ℰ) :
    huntProb rts OnePoint.infty =
      @Measure.dirac (CadlagAbsorbedPath E) (cadlagMeasurableSpace E)
        (cadlagConst OnePoint.infty) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q, IsMarkovKernel (rts.kernel q) := rts.isMarkovKernel
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  have _ : IsProbabilityMeasure (ratProb rts OnePoint.infty) :=
    isProbabilityMeasure_ratProb rts OnePoint.infty
  rw [huntProb_of_notMem_exc rts OnePoint.infty_notMem_image_coe]
  have hinv : ∀ᵐ ω ∂(ratProb rts OnePoint.infty), ∀ q : ℚ≥0, ω q = OnePoint.infty := by
    rw [ratProb_def]
    refine rationalPathMeasure_mem_invariant_ae rts.kernel rts.kernel_chapman_kolmogorov
      (S₀ := {OnePoint.infty}) isClosed_singleton.measurableSet (fun q y hy ↦ ?_) rfl
    rcases mem_singleton_iff.mp hy with rfl
    rw [rts.kernel_infty q, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]; simp
  have hreg_ae : regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts) =ᵐ[
      ratProb rts OnePoint.infty] fun _ ↦ cadlagConst OnePoint.infty := by
    filter_upwards [hinv, ae_iff.mpr (ratProb_goodRatEvent_compl_eq_zero rts
      OnePoint.infty_notMem_image_coe)] with ω hω_inf hω_good
    apply Subtype.ext; ext t; rw [← cadlagEval_apply, ← cadlagEval_apply, cadlagEval_cadlagConst]
    have _ : (ratRightFilter t).NeBot := ratRightFilter_neBot t
    exact tendsto_nhds_unique
      (tendsto_regularizeRatPathOf (hG := goodRatEvent_subset_goodRatPath rts) hω_good t)
      (tendsto_const_nhds.congr fun q ↦ (hω_inf q).symm)
  rw [Measure.map_congr hreg_ae, Measure.map_const, measure_univ, one_smul]

omit [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts m] in
private lemma measurable_eval_ratPastFilt {s d : ℚ≥0} (hsd : s ≤ d) :
    @Measurable (ℚ≥0 → OnePoint E) (OnePoint E)
      (@ratPastFilt (OnePoint E) (borel (OnePoint E)) d) (borel (OnePoint E)) (fun ω ↦ ω s) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  intro A hA
  have hsup := rationalPathMeasure_supermartingale_of_monotone
    (p := fun _ : {q : ℚ // 0 < q} ↦ (Kernel.id : Kernel (OnePoint E) (OnePoint E)))
    (fun _ _ ↦ Kernel.id_comp _) (S₀ := Set.univ) MeasurableSet.univ (fun _ _ _ ↦ by simp)
    (x := OnePoint.infty) (mem_univ _) (α := 0) (M := 1) le_rfl
    ((measurable_const (a := (1 : ℝ))).indicator hA)
    (fun y ↦ by by_cases hy : y ∈ A <;> simp [hy, zero_le_one])
    (fun _ y _ ↦ by simp [Kernel.id_apply]) (t := fun _ : ℕ ↦ s) monotone_const
  have hm := (hsup.stronglyAdapted 0).measurable (measurableSet_Ioi (a := (0 : ℝ)))
  rw [show (fun ω : ℚ≥0 → OnePoint E ↦
      Real.exp (-(0 : ℝ) * (s : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) (ω s)) ⁻¹' Set.Ioi 0 =
      (fun ω : ℚ≥0 → OnePoint E ↦ ω s) ⁻¹' A by
    ext ω; simp only [mem_preimage, mem_Ioi, neg_zero, zero_mul, Real.exp_zero, one_mul]
    by_cases h : ω s ∈ A <;> simp [h]] at hm
  exact ratPastFilt_mono hsd _ hm

/-- Rational-time identification: for any starting point `x ∈ (OnePoint.some '' rts.exc)ᶜ` and any
rational time `q : ℚ≥0`, the regularized càdlàg path agrees with the underlying rational path at
time `q` almost surely under `ratProb rts x`. -/
theorem regularizeRatPathOf_eval_rat_ae (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) (q : ℚ≥0) :
    ∀ᵐ ω ∂(ratProb rts x),
      cadlagEval (q : ℝ≥0)
        (regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts) ω) = ω q := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q', IsMarkovKernel (rts.kernel q') := rts.isMarkovKernel
  have _ : IsProbabilityMeasure (ratProb rts x) := isProbabilityMeasure_ratProb rts x
  have _ : Countable rts.core := rts.core_countable.to_subtype
  let μ := ratProb rts x
  let reg := regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts)
  have hgood : ∀ᵐ ω ∂μ, ω ∈ goodRatEvent rts :=
    ae_iff.mpr (ratProb_goodRatEvent_compl_eq_zero rts hx)
  let qSeq := rts.rcn.qSeq; let qNN : ℕ → ℚ≥0 := fun r ↦ ⟨(qSeq r).1, (qSeq r).2.le⟩
  have hq_tend : Tendsto (fun r ↦ q + qNN r) atTop (ratRightFilter (q : ℝ≥0)) := by
    rw [ratRightFilter_def, Filter.tendsto_comap_iff, tendsto_nhdsWithin_iff]
    refine ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall fun r ↦ by
      change (q : ℝ≥0) < ((q + qNN r : ℚ≥0) : ℝ≥0)
      exact_mod_cast lt_add_of_pos_right q (show (0 : ℚ≥0) < qNN r from (qSeq r).2)⟩
    rw [Function.comp_def, show ((q : ℝ≥0) : ℝ) = (q : ℝ) from map_nnratCast NNReal.toRealHom q,
      show (fun r ↦ (((q + qNN r : ℚ≥0) : ℝ≥0) : ℝ)) = fun r ↦ (q : ℝ) + ((qSeq r).1 : ℝ) from
        funext fun r ↦ by
          change (((q + qNN r : ℚ≥0) : ℚ) : ℝ) = (q : ℝ) + ((qSeq r).1 : ℝ); push_cast; rfl]
    simpa only [add_zero] using tendsto_const_nhds.add rts.rcn.tendsto_qSeq
  have hcore_ae : ∀ f : rts.core,
      ∀ᵐ ω ∂μ, onePointExtendCc f.1 (cadlagEval (q : ℝ≥0) (reg ω)) =
        onePointExtendCc f.1 (ω q) := fun f ↦ by
    let ft : C(OnePoint E, ℝ) := onePointExtendCc f.1
    obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : OnePoint E, |ft y| ≤ M :=
      let ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn ft.continuous.continuousOn
      ⟨max M 0, le_max_right _ _, fun y ↦ (hM y (mem_univ y)).trans (le_max_left _ _)⟩
    let f2 : rts.core := ⟨f.1 * f.1, (rts.core_closed_ops f.1 f.2 f.1 f.2).2.2.1⟩
    have hf2_eq : ∀ y : OnePoint E, onePointExtendCc f2.1 y = ft y ^ 2 :=
      fun y ↦ by simp [f2, ft, onePointExtendCc_mul, sq]
    have hsep_ae : ∀ (S A : Set (OnePoint E)) (δ : ℝ), 0 < δ → MeasurableSet S → IsOpen A →
        (∀ y ∈ S, ∀ z ∈ A, δ ≤ |ft z - ft y|) →
        ∀ᵐ ω ∂μ, ¬ (ω q ∈ S ∧ cadlagEval (q : ℝ≥0) (reg ω) ∈ A) := fun S A δ hδ hS hA_open hsep ↦ by
      let B : Set (ℚ≥0 → OnePoint E) := (fun ω : ℚ≥0 → OnePoint E ↦ ω q) ⁻¹' S
      have hB_past : MeasurableSet[ratPastFilt q] B :=
        measurable_eval_ratPastFilt (E := E) le_rfl hS
      have hB : MeasurableSet B := ratPastFilt_le q B hB_past
      have hlim_zero : Tendsto (fun r ↦ μ (B ∩ {ω | ω (q + qNN r) ∈ A})) atTop (𝓝 0) := by
        simp_rw [show ∀ r, μ (B ∩ {ω | ω (q + qNN r) ∈ A}) =
            ∫⁻ ω in B, rts.kernel (qSeq r) (ω q) A ∂μ from fun r ↦ by
          dsimp only [μ, qNN]; rw [ratProb_def]
          exact rationalPathMeasure_markov rts.kernel rts.kernel_chapman_kolmogorov x q (qSeq r)
            hB_past hA_open.measurableSet]
        suffices hdom : Tendsto (fun r ↦ ∫⁻ ω in B, rts.kernel (qSeq r) (ω q) A ∂μ) atTop
            (𝓝 (∫⁻ _ in B, (0 : ℝ≥0∞) ∂μ)) by simpa only [lintegral_zero] using hdom
        refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
          (fun r ↦ (Kernel.measurable_coe (rts.kernel (qSeq r)) hA_open.measurableSet).comp
            (measurable_pi_apply q)) (fun _ ↦ Eventually.of_forall fun _ ↦ prob_le_one)
          (by rw [lintegral_const, one_mul]; exact measure_ne_top _ _) ?_
        filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hB] with ω hω hωB
        rw [goodRatEvent_def] at hω; obtain ⟨⟨⟨⟨_, hnest⟩, _⟩, _⟩, hinv⟩ := hω
        simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at hnest hinv
        obtain ⟨T, hT⟩ := exists_nat_ge (q : ℝ); obtain ⟨k, hk⟩ := hnest T
        have hωq_nest : ω q ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ := hk q (by exact_mod_cast hT)
        have hker_sg : ∀ (h : rts.core) (r : ℕ),
            ∫ z, onePointExtendCc h.1 z ∂(rts.kernel (qSeq r) (ω q)) =
              Option.elim (ω q) 0 (rts.rcn.sgMod (qSeq r) h) := fun h r ↦ by
          simp_rw [onePointExtendCc_eq_option_elim]
          cases hq_val : ω q with
          | infty => rw [rts.kernel_infty, integral_dirac, option_elim_infty, option_elim_infty]
          | coe w =>
            exact rts.kernel_integral_core (qSeq r) h w fun hm ↦
              hinv q (hq_val ▸ mem_image_of_mem _ hm)
        have hft_int : ∀ r, Integrable (fun z ↦ ft z) (rts.kernel (qSeq r) (ω q)) := fun _ ↦
          Integrable.of_bound ft.continuous.measurable.aestronglyMeasurable M
            (Eventually.of_forall hM)
        have hft2_int : ∀ r, Integrable (fun z ↦ ft z ^ 2) (rts.kernel (qSeq r) (ω q)) := fun _ ↦
          Integrable.of_bound (ft.continuous.measurable.pow_const 2).aestronglyMeasurable (M ^ 2)
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (ft z)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2)
        have hmark : ∀ r, rts.kernel (qSeq r) (ω q) A ≤
            ENNReal.ofReal ((∫ z, (ft z - ft (ω q)) ^ 2 ∂(rts.kernel (qSeq r) (ω q))) / δ ^ 2) :=
          fun r ↦ by
            let K := rts.kernel (qSeq r) (ω q)
            have hsq_int : Integrable (fun z ↦ (ft z - ft (ω q)) ^ 2 / δ ^ 2) K :=
              (Integrable.of_bound
                ((ft.continuous.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable
                ((2 * M) ^ 2) (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  change |ft z - ft (ω q)| ≤ 2 * M
                  linarith [abs_sub (ft z) (ft (ω q)), hM z, hM (ω q)])).div_const _
            calc K A = ∫⁻ _ in A, 1 ∂K := by rw [setLIntegral_one]
              _ ≤ ∫⁻ z in A, ENNReal.ofReal ((ft z - ft (ω q)) ^ 2 / δ ^ 2) ∂K :=
                  setLIntegral_mono' hA_open.measurableSet fun z hz ↦ by
                    rw [← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal ((one_le_div (sq_pos_of_pos hδ)).mpr
                      (by rw [← sq_abs (ft z - ft (ω q))]
                          exact pow_le_pow_left₀ hδ.le (hsep (ω q) hωB z hz) 2))
              _ ≤ ∫⁻ z, ENNReal.ofReal ((ft z - ft (ω q)) ^ 2 / δ ^ 2) ∂K :=
                  setLIntegral_le_lintegral A _
              _ = ENNReal.ofReal (∫ z, (ft z - ft (ω q)) ^ 2 / δ ^ 2 ∂K) :=
                  (ofReal_integral_eq_lintegral_ofReal hsq_int
                    (Eventually.of_forall fun _ ↦ by positivity)).symm
              _ = ENNReal.ofReal ((∫ z, (ft z - ft (ω q)) ^ 2 ∂K) / δ ^ 2) := by rw [integral_div]
        have ht1 : Tendsto (fun r ↦ ∫ z, ft z ^ 2 ∂(rts.kernel (qSeq r) (ω q))) atTop
            (𝓝 (ft (ω q) ^ 2)) :=
          (hf2_eq (ω q) ▸ (rts.rcn.tendstoUniformlyOn_sgMod k f2).tendsto_at hωq_nest).congr
            fun r ↦ by rw [← hker_sg f2 r]; exact integral_congr_ae (Eventually.of_forall hf2_eq)
        have ht2 : Tendsto (fun r ↦ ∫ z, ft z ∂(rts.kernel (qSeq r) (ω q))) atTop (𝓝 (ft (ω q))) :=
          ((rts.rcn.tendstoUniformlyOn_sgMod k f).tendsto_at hωq_nest).congr fun r ↦
            (hker_sg f r).symm
        have hsq_t : Tendsto (fun r ↦ ∫ z, (ft z - ft (ω q)) ^ 2 ∂(rts.kernel (qSeq r) (ω q)))
            atTop (𝓝 0) := by
          have h := (ht1.sub ((tendsto_const_nhds (x := 2 * ft (ω q))).mul ht2)).add
            (tendsto_const_nhds (x := ft (ω q) ^ 2))
          rw [show ft (ω q) ^ 2 - 2 * ft (ω q) * ft (ω q) + ft (ω q) ^ 2 = 0 by ring] at h
          refine h.congr fun r ↦ ?_
          have h2 := (hft_int r).const_mul (2 * ft (ω q))
          have h12 : Integrable (fun z ↦ ft z ^ 2 - 2 * ft (ω q) * ft z)
              (rts.kernel (qSeq r) (ω q)) := (hft2_int r).sub h2
          rw [show (fun z ↦ (ft z - ft (ω q)) ^ 2) =
              fun z ↦ (ft z ^ 2 - 2 * ft (ω q) * ft z) + ft (ω q) ^ 2 from funext fun _ ↦ by ring,
            integral_add h12 (integrable_const _), integral_sub (hft2_int r) h2,
            integral_const_mul, integral_const, probReal_univ, one_smul]
        have htop : Tendsto (fun r ↦ ENNReal.ofReal
            ((∫ z, (ft z - ft (ω q)) ^ 2 ∂(rts.kernel (qSeq r) (ω q))) / δ ^ 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp
              (by simpa only [zero_div] using hsq_t.div_const (δ ^ 2))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
          (fun _ ↦ bot_le) hmark
      have hbad0 : μ (⋃ N : ℕ, ⋂ r : ℕ, ⋂ (_ : N ≤ r), (B ∩ {ω | ω (q + qNN r) ∈ A})) = 0 :=
        measure_iUnion_null fun N ↦ le_antisymm (ge_of_tendsto hlim_zero
          (Filter.eventually_atTop.mpr ⟨N, fun r hr ↦
            measure_mono (Set.iInter_subset_of_subset r (Set.iInter_subset _ hr))⟩)) bot_le
      have hnot_bad : ∀ᵐ ω ∂μ, ω ∉ ⋃ N : ℕ, ⋂ r : ℕ, ⋂ (_ : N ≤ r),
          (B ∩ {ω | ω (q + qNN r) ∈ A}) := by
        rw [ae_iff]; convert hbad0 using 2; ext ω; simp
      filter_upwards [hgood, hnot_bad] with ω hω hnb ⟨hS_mem, hA_mem⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (((tendsto_regularizeRatPathOf (hG := goodRatEvent_subset_goodRatPath rts)
          hω (q : ℝ≥0)).comp hq_tend) (hA_open.mem_nhds hA_mem))
      exact hnb (mem_iUnion.mpr ⟨N, mem_iInter.mpr fun r ↦ mem_iInter.mpr fun hr ↦
        ⟨hS_mem, hN r hr⟩⟩)
    have hrat_all : ∀ᵐ ω ∂μ, ∀ (a b : ℚ), a < b →
        ¬ (ft (ω q) < (a : ℝ) ∧ (b : ℝ) < ft (cadlagEval (q : ℝ≥0) (reg ω))) ∧
        ¬ ((b : ℝ) < ft (ω q) ∧ ft (cadlagEval (q : ℝ≥0) (reg ω)) < (a : ℝ)) := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b; rw [ae_all_iff]; intro hab
      have hδ : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
      have h1 := hsep_ae {y | ft y < (a : ℝ)} {z | (b : ℝ) < ft z} ((b : ℝ) - (a : ℝ)) hδ
        (isOpen_lt ft.continuous continuous_const).measurableSet
        (isOpen_lt continuous_const ft.continuous) fun y hy z hz ↦ by
          linarith [show ft y < a from hy, show (b : ℝ) < ft z from hz, le_abs_self (ft z - ft y)]
      have h2 := hsep_ae {y | (b : ℝ) < ft y} {z | ft z < (a : ℝ)} ((b : ℝ) - (a : ℝ)) hδ
        (isOpen_lt continuous_const ft.continuous).measurableSet
        (isOpen_lt ft.continuous continuous_const) fun y hy z hz ↦ by
          linarith [show (b : ℝ) < ft y from hy, show ft z < a from hz, neg_le_abs (ft z - ft y)]
      filter_upwards [h1, h2] with ω h1' h2'; exact ⟨h1', h2'⟩
    filter_upwards [hrat_all] with ω hω
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt; obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      exact (hω a b (by exact_mod_cast hb1)).2 ⟨hb2, ha1⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hgt; obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      exact (hω a b (by exact_mod_cast hb1)).1 ⟨ha1, hb2⟩
  filter_upwards [ae_all_iff.mpr hcore_ae] with ω hω
  exact eq_of_forall_onePointExtendCc_eq (fun g ε hε ↦ rts.core_dense g ε hε) fun f hf ↦ hω ⟨f, hf⟩

/-- Under `huntProb rts x`, the canonical càdlàg path starts at `x` almost surely. -/
theorem huntProb_start_ae (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E) :
    ∀ᵐ γ ∂(huntProb rts x), cadlagEval 0 γ = x := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q', IsMarkovKernel (rts.kernel q') := rts.isMarkovKernel
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  have hmeas : MeasurableSet {γ : CadlagAbsorbedPath E | cadlagEval 0 γ = x} :=
    (cadlagEval_measurable 0) isClosed_singleton.measurableSet
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [huntProb_trap_of_mem_exc rts hx₀, ae_dirac_iff hmeas]; exact cadlagEval_cadlagConst 0 _
  · rw [huntProb_of_notMem_exc rts hx, ae_map_iff (measurable_regularizeRatPathOf
      (goodRatEvent_subset_goodRatPath rts) (measurableSet_goodRatEvent rts)).aemeasurable hmeas]
    filter_upwards [regularizeRatPathOf_eval_rat_ae rts hx 0,
      ratProb_def rts x ▸ rationalPathMeasure_eval_zero_ae rts.kernel
        rts.kernel_chapman_kolmogorov x] with ω h1 h2
    exact (by simpa using h1 : cadlagEval 0 _ = ω 0).trans h2

/-- For every starting point `x : OnePoint E` and positive rational time `q`, the marginal of
`huntProb rts x` at time `q` equals `rts.kernel q x`. -/
theorem huntProb_map_eval_rat (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E)
    (q : {q : ℚ // 0 < q}) :
    @Measure.map (CadlagAbsorbedPath E) (OnePoint E) (cadlagMeasurableSpace E)
      (borel (OnePoint E)) (cadlagEval ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩)
      (huntProb rts x) = rts.kernel q x := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q', IsMarkovKernel (rts.kernel q') := rts.isMarkovKernel
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  let t : ℝ≥0 := ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [huntProb_trap_of_mem_exc rts hx₀, Measure.map_dirac' (cadlagEval_measurable t),
      cadlagEval_cadlagConst, rts.kernel_trap_exc q x₀ hx₀]
  · rw [huntProb_of_notMem_exc rts hx, Measure.map_map (cadlagEval_measurable t)
      (measurable_regularizeRatPathOf (goodRatEvent_subset_goodRatPath rts)
        (measurableSet_goodRatEvent rts))]
    let q' : ℚ≥0 := ⟨q.1, q.2.le⟩
    rw [Measure.map_congr (show (cadlagEval t ∘ regularizeRatPathOf (goodRatEvent rts)
        (goodRatEvent_subset_goodRatPath rts)) =ᵐ[ratProb rts x] (fun ω ↦ ω q') by
        rw [show t = (q' : ℝ≥0) by ext; rfl]; exact regularizeRatPathOf_eval_rat_ae rts hx q'),
      ratProb_def]
    exact rationalPathMeasure_map_eval rts.kernel rts.kernel_chapman_kolmogorov x q

private lemma huntProb_ae_stay_in_open_compl_family (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {U : ℕ → Set E} (hUo : ∀ k, IsOpen (U k))
    (hgood_sub : ∀ ω ∈ goodRatEvent rts, ∀ T : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, q ≤ (T : ℚ≥0) →
      ω q ∈ (OnePoint.some '' U k)ᶜ) :
    ∀ᵐ γ ∂(huntProb rts x), ∀ T : ℕ, ∃ k : ℕ,
      (∀ t : ℝ≥0, t < (T : ℝ≥0) → cadlagEval t γ ∈ (OnePoint.some '' U k)ᶜ) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ (T : ℝ≥0) → ∀ y : OnePoint E,
        Tendsto (fun s ↦ cadlagEval s γ) (𝓝[Set.Iio t] t) (𝓝 y) →
          y ∈ (OnePoint.some '' U k)ᶜ) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  have hCountQ : Countable ℚ≥0 := countable_nnrat
  let B : Set (CadlagAbsorbedPath E) :=
    ⋂ T : ℕ, ⋃ k : ℕ, ⋂ q : ℚ≥0, ⋂ (_ : (q : ℝ≥0) < (T : ℝ≥0)),
      {γ | cadlagEval (q : ℝ≥0) γ ∈ (OnePoint.some '' U k)ᶜ}
  have hB_meas : MeasurableSet {γ : CadlagAbsorbedPath E | γ ∈ B} :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun _ ↦ (cadlagEval_measurable (q : ℝ≥0))
        (OnePoint.isOpen_image_coe.mpr (hUo k)).isClosed_compl.measurableSet
  have hB_ae : ∀ᵐ γ ∂(huntProb rts x), γ ∈ B := by
    rw [huntProb_of_notMem_exc rts hx, ae_map_iff (measurable_regularizeRatPathOf
      (goodRatEvent_subset_goodRatPath rts) (measurableSet_goodRatEvent rts)).aemeasurable hB_meas]
    filter_upwards [ae_iff.mpr (ratProb_goodRatEvent_compl_eq_zero rts hx)] with ω hω
    simp only [B, mem_iInter, mem_iUnion, mem_ofPred_eq]; intro T
    obtain ⟨k, hk⟩ := hgood_sub ω hω T
    exact ⟨k, fun q hq ↦ (cadlagEval_mem_closed_of_rat_mem
      (hG := goodRatEvent_subset_goodRatPath rts) hω
      (OnePoint.isOpen_image_coe.mpr (hUo k)).isClosed_compl
      (T := (T : ℝ≥0)) (fun r hr ↦ hk r (by exact_mod_cast hr))).1 (q : ℝ≥0) hq⟩
  filter_upwards [hB_ae] with γ hγ
  simp only [B, mem_iInter, mem_iUnion, mem_ofPred_eq] at hγ; intro T
  obtain ⟨k, hk⟩ := hγ T
  have hcl : IsClosed (OnePoint.some '' U k)ᶜ :=
    (OnePoint.isOpen_image_coe.mpr (hUo k)).isClosed_compl
  have hright : ∀ t : ℝ≥0, t < (T : ℝ≥0) → cadlagEval t γ ∈ (OnePoint.some '' U k)ᶜ := fun t ht ↦ by
    have _ : (ratRightFilter t).NeBot := ratRightFilter_neBot t
    exact hcl.mem_of_tendsto
      (ratRightFilter_def t ▸ ((isCadlag_cadlagEval γ).isRightContinuous t).tendsto.comp
        tendsto_comap)
      (Filter.Eventually.mono (ratRightFilter_def t ▸ Filter.preimage_mem_comap
        (m := fun q : ℚ≥0 ↦ (q : ℝ≥0)) (nhdsWithin_le_nhds (Iio_mem_nhds ht))) fun q hq ↦ hk q hq)
  refine ⟨k, hright, fun t ht0 htT y hy ↦ ?_⟩
  have _ : (𝓝[Set.Iio t] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  exact hcl.mem_of_tendsto hy
    (eventually_nhdsWithin_of_forall fun s hs ↦ hright s (lt_of_lt_of_le hs htT))

/-- Starting outside `OnePoint.some '' rts.exc`, almost every càdlàg path and its left limits stay
inside `(OnePoint.some '' rts.rcn.nest k)ᶜ` on each bounded horizon `[0, T]` for some `k`. -/
theorem huntProb_ae_stay_in_nest (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) :
    ∀ᵐ γ ∂(huntProb rts x), ∀ T : ℕ, ∃ k : ℕ,
      (∀ t : ℝ≥0, t < (T : ℝ≥0) → cadlagEval t γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ (T : ℝ≥0) → ∀ y : OnePoint E,
        Tendsto (fun s ↦ cadlagEval s γ) (𝓝[Set.Iio t] t) (𝓝 y) →
          y ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ) :=
  huntProb_ae_stay_in_open_compl_family rts hx rts.rcn.isOpen_nest fun ω hω ↦ by
    rw [goodRatEvent_def] at hω; simpa only [mem_iInter, mem_iUnion, mem_ofPred_eq] using hω.1.1.1.2

/-- Starting outside `OnePoint.some '' rts.exc`, almost every càdlàg path and all of its left
limits avoid `OnePoint.some '' rts.exc` at every time. -/
theorem huntProb_ae_avoid_exc (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) :
    ∀ᵐ γ ∂(huntProb rts x),
      (∀ t : ℝ≥0, cadlagEval t γ ∈ (OnePoint.some '' rts.exc)ᶜ) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ y : OnePoint E,
        Tendsto (fun s ↦ cadlagEval s γ) (𝓝[Set.Iio t] t) (𝓝 y) →
          y ∈ (OnePoint.some '' rts.exc)ᶜ) := by
  have hall : ∀ n : ℕ, ∀ᵐ γ ∂(huntProb rts x), ∀ T : ℕ, ∃ k : ℕ,
      (∀ t : ℝ≥0, t < (T : ℝ≥0) → cadlagEval t γ ∈ (OnePoint.some '' rts.excOpen n k)ᶜ) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ (T : ℝ≥0) → ∀ y : OnePoint E,
        Tendsto (fun s ↦ cadlagEval s γ) (𝓝[Set.Iio t] t) (𝓝 y) →
          y ∈ (OnePoint.some '' rts.excOpen n k)ᶜ) := fun n ↦
    huntProb_ae_stay_in_open_compl_family rts hx (rts.isOpen_excOpen n) fun ω hω ↦ by
      rw [goodRatEvent_def] at hω
      have h3 := hω.1.1.2; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq] at h3; exact h3 n
  filter_upwards [ae_all_iff.mpr hall] with γ hγ
  refine ⟨fun t ↦ ?_, fun t ht0 y hy ↦ ?_⟩
  · rw [rts.exc_eq_iUnion, image_iUnion, compl_iUnion, mem_iInter]; intro n
    obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ); obtain ⟨k, hk, _⟩ := hγ n T
    exact compl_subset_compl.mpr (image_mono (rts.excSeq_subset_excOpen n k))
      (hk t (by exact_mod_cast hT))
  · rw [rts.exc_eq_iUnion, image_iUnion, compl_iUnion, mem_iInter]; intro n
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ); obtain ⟨k, _, hk⟩ := hγ n T
    exact compl_subset_compl.mpr (image_mono (rts.excSeq_subset_excOpen n k))
      (hk t ht0 (by exact_mod_cast hT) y hy)

private lemma exists_ratPastFilt_ae_eq_preimage (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) (d : ℚ≥0)
    {B : Set (CadlagAbsorbedPath E)} (hB : MeasurableSet[cadlagNatFilt E (d : ℝ≥0)] B) :
    ∃ B' : Set (ℚ≥0 → OnePoint E),
      MeasurableSet[@ratPastFilt (OnePoint E) (borel (OnePoint E)) d] B' ∧
      regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts) ⁻¹' B =ᵐ[
        ratProb rts x] B' := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let μ := ratProb rts x
  let reg := regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts)
  let mB : MeasurableSpace (CadlagAbsorbedPath E) :=
    { MeasurableSet' := fun S ↦ ∃ S', MeasurableSet[ratPastFilt d] S' ∧ reg ⁻¹' S =ᵐ[μ] S'
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ (ratPastFilt d), by rw [Set.preimage_empty]⟩
      measurableSet_compl := fun _ ⟨S', hS', hEq⟩ ↦ ⟨S'ᶜ, hS'.compl, hEq.compl⟩
      measurableSet_iUnion := fun _ hf ↦ by
        choose g hg hEq using hf
        refine ⟨⋃ n, g n, @MeasurableSet.iUnion _ _ (ratPastFilt d) _ _ hg, ?_⟩
        filter_upwards [ae_all_iff.mpr hEq] with ω hω
        simp only [mem_preimage, mem_iUnion]; exact exists_congr hω }
  have hle : cadlagNatFilt E (d : ℝ≥0) ≤ mB := by
    rw [cadlagNatFilt_apply]; refine iSup₂_le fun s hs ↦ ?_; rintro _ ⟨S, hS, rfl⟩
    rcases hs.eq_or_lt with rfl | hsd
    · refine ⟨(fun ω : ℚ≥0 → OnePoint E ↦ ω d) ⁻¹' S,
        measurable_eval_ratPastFilt (E := E) le_rfl hS, ?_⟩
      filter_upwards [regularizeRatPathOf_eval_rat_ae rts hx d] with ω hω
      change cadlagEval (d : ℝ≥0) (reg ω) ∈ S ↔ ω d ∈ S; rw [hω]
    · have hq_ex : ∀ n : ℕ, ∃ q : ℚ≥0, s < (q : ℝ≥0) ∧ q ≤ d ∧
          (q : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨r, hsr, hr_hi⟩ := exists_rat_btwn
          (lt_min (by exact_mod_cast hsd : (s : ℝ) < (d : ℝ))
            (lt_add_of_pos_right (s : ℝ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
        exact ⟨⟨r, by exact_mod_cast le_trans s.2 hsr.le⟩, by exact_mod_cast hsr,
          by exact_mod_cast (hr_hi.trans_le (min_le_left _ _)).le,
          hr_hi.trans_le (min_le_right _ _)⟩
      choose qSeq hq_gt hq_le hq_hi using hq_ex
      have hq_tend : Tendsto qSeq atTop (ratRightFilter s) := by
        rw [ratRightFilter_def, Filter.tendsto_comap_iff, tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hq_gt⟩
        rw [← NNReal.tendsto_coe]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using
            tendsto_const_nhds (x := (s : ℝ)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ by exact_mod_cast (hq_gt n).le) (fun n ↦ (hq_hi n).le)
      have _ : SecondCountableTopology (OnePoint E) := onePoint_secondCountableTopology
      have _ : TopologicalSpace.MetrizableSpace (OnePoint E) := onePoint_metrizableSpace
      let _ : MetricSpace (OnePoint E) := TopologicalSpace.metrizableSpaceMetric (OnePoint E)
      have _ : CompleteSpace (OnePoint E) :=
        completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
      have hcoord_m : ∀ n, @Measurable (ℚ≥0 → OnePoint E) (OnePoint E) (ratPastFilt d)
          (borel (OnePoint E)) (fun ω ↦ ω (qSeq n)) :=
        fun n ↦ measurable_eval_ratPastFilt (E := E) (hq_le n)
      let C : Set (ℚ≥0 → OnePoint E) := ⋂ m : ℕ, ⋃ K : ℕ, ⋂ i : ℕ, ⋂ (_ : K ≤ i),
        ⋂ j : ℕ, ⋂ (_ : K ≤ j), {ω | dist (ω (qSeq i)) (ω (qSeq j)) < 1 / ((m : ℝ) + 1)}
      have hC_meas : MeasurableSet[ratPastFilt d] C := by
        let _ : MeasurableSpace (ℚ≥0 → OnePoint E) := ratPastFilt d
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦
          MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
            ((hcoord_m i).dist (hcoord_m j)) measurableSet_Iio
      let Y : (ℚ≥0 → OnePoint E) → OnePoint E := fun ω ↦
        @ite _ (ω ∈ C) (Classical.propDecidable _)
          (limUnder atTop (fun n ↦ ω (qSeq n))) OnePoint.infty
      have hY_meas : @Measurable (ℚ≥0 → OnePoint E) (OnePoint E) (ratPastFilt d)
          (borel (OnePoint E)) Y := by
        let _ : MeasurableSpace (ℚ≥0 → OnePoint E) := ratPastFilt d
        refine measurable_of_tendsto_metrizable
          (f := fun n ω ↦ @ite _ (ω ∈ C) (Classical.propDecidable _) (ω (qSeq n)) OnePoint.infty)
          (fun n ↦ Measurable.ite hC_meas (hcoord_m n) measurable_const)
          (tendsto_pi_nhds.mpr fun ω ↦ ?_)
        by_cases hωC : ω ∈ C
        · simp only [Y, hωC, ↓reduceIte]
          refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
            (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_))
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          simp only [C, mem_iInter, mem_iUnion, mem_ofPred_eq] at hωC
          obtain ⟨K, hK⟩ := hωC m; exact ⟨K, fun i hi j hj ↦ (hK i hi j hj).trans hm⟩
        · simp only [Y, hωC, ↓reduceIte]; exact tendsto_const_nhds
      refine ⟨Y ⁻¹' S, hY_meas hS, ?_⟩
      filter_upwards [ae_iff.mpr (ratProb_goodRatEvent_compl_eq_zero rts hx)] with ω hω
      have hconv :=
        (tendsto_regularizeRatPathOf (hG := goodRatEvent_subset_goodRatPath rts) hω s).comp hq_tend
      have hωC : ω ∈ C := by
        simp only [C, mem_iInter, mem_iUnion, mem_ofPred_eq]; intro m
        exact Metric.cauchySeq_iff.mp hconv.cauchySeq (1 / ((m : ℝ) + 1)) (by positivity)
      change cadlagEval s (reg ω) ∈ S ↔ Y ω ∈ S
      rw [show Y ω =
        cadlagEval s (reg ω) by simp only [Y, hωC, ↓reduceIte]; exact hconv.limUnder_eq]
  exact hle B hB

/-- Rational-time Markov property of `huntProb rts x` with respect to the natural filtration
`cadlagNatFilt E (d : ℝ≥0)`. -/
theorem huntProb_markov_rat (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) (d : ℚ≥0) (r : {r : ℚ // 0 < r})
    {B : Set (CadlagAbsorbedPath E)} {A : Set (OnePoint E)}
    (hB : MeasurableSet[cadlagNatFilt E (d : ℝ≥0)] B)
    (hA : MeasurableSet[borel (OnePoint E)] A) :
    huntProb rts x (B ∩ {γ | cadlagEval ((d : ℝ≥0) +
        ⟨(r.1 : ℝ), (Rat.cast_pos.mpr r.2).le⟩) γ ∈ A}) =
      ∫⁻ γ in B, rts.kernel r (cadlagEval (d : ℝ≥0) γ) A ∂(huntProb rts x) := by
  let _ : MeasurableSpace (OnePoint E) := borel (OnePoint E)
  have _ : StandardBorelSpace (OnePoint E) := onePoint_standardBorelSpace
  have _ : ∀ q', IsMarkovKernel (rts.kernel q') := rts.isMarkovKernel
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagMeasurableSpace E
  let r' : ℚ≥0 := ⟨r.1, r.2.le⟩; let dr : ℝ≥0 := (d : ℝ≥0) + ⟨(r.1 : ℝ), (Rat.cast_pos.mpr r.2).le⟩
  have hB_full : MeasurableSet B := (cadlagNatFilt E).le (d : ℝ≥0) B hB
  have hA_ev : MeasurableSet {γ : CadlagAbsorbedPath E | cadlagEval dr γ ∈ A} :=
    cadlagEval_measurable dr hA
  have hker_m : Measurable (fun γ : CadlagAbsorbedPath E ↦
      rts.kernel r (cadlagEval (d : ℝ≥0) γ) A) :=
    (Kernel.measurable_coe (rts.kernel r) hA).comp (cadlagEval_measurable (d : ℝ≥0))
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [huntProb_trap_of_mem_exc rts hx₀, Measure.dirac_apply' _ (hB_full.inter hA_ev),
      ← lintegral_indicator hB_full, lintegral_dirac' _ (hker_m.indicator hB_full)]
    by_cases hmem : cadlagConst (OnePoint.some x₀) ∈ B
    · rw [Set.indicator_of_mem hmem, cadlagEval_cadlagConst, rts.kernel_trap_exc r x₀ hx₀,
        Measure.dirac_apply' _ hA]
      by_cases hA_mem : OnePoint.some x₀ ∈ A <;>
        simp [hmem, hA_mem, cadlagEval_cadlagConst, -cadlagEval_apply]
    · simp [hmem]
  · rw [huntProb_of_notMem_exc rts hx]
    have hreg_m := measurable_regularizeRatPathOf (goodRatEvent_subset_goodRatPath rts)
      (measurableSet_goodRatEvent rts)
    let μ := ratProb rts x
    let reg := regularizeRatPathOf (goodRatEvent rts) (goodRatEvent_subset_goodRatPath rts)
    obtain ⟨B', hB'_past, hBB'⟩ := exists_ratPastFilt_ae_eq_preimage rts hx d hB
    have hdr_eq : dr = ((d + r' : ℚ≥0) : ℝ≥0) := by
      ext; change (d : ℝ) + (r.1 : ℝ) = (((d + r' : ℚ≥0) : ℚ) : ℝ); push_cast; rfl
    have hLHS_ae : (reg ⁻¹' (B ∩ {γ | cadlagEval dr γ ∈ A})) =ᵐ[μ]
        (B' ∩ {ω : ℚ≥0 → OnePoint E | ω (d + r') ∈ A}) := by
      filter_upwards [hBB', regularizeRatPathOf_eval_rat_ae rts hx (d + r')] with ω hωB hωdr
      change (ω ∈ reg ⁻¹' B ∧ cadlagEval dr (reg ω) ∈ A) ↔ (ω ∈ B' ∧ ω (d + r') ∈ A)
      rw [hdr_eq, hωdr]; exact and_congr_left' hωB
    rw [Measure.map_apply hreg_m (hB_full.inter hA_ev), measure_congr hLHS_ae,
      setLIntegral_map hB_full hker_m hreg_m, setLIntegral_congr hBB']
    have hRHS_eq : ∫⁻ ω in B', rts.kernel r (cadlagEval (d : ℝ≥0) (reg ω)) A ∂μ =
        ∫⁻ ω in B', rts.kernel r (ω d) A ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae
        ((regularizeRatPathOf_eval_rat_ae rts hx d).mono fun ω hω ↦ by dsimp only [reg]; rw [hω]))
    rw [hRHS_eq]; dsimp only [μ]; rw [ratProb_def]
    exact rationalPathMeasure_markov rts.kernel rts.kernel_chapman_kolmogorov x d r hB'_past hA

end HuntProbSection

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
