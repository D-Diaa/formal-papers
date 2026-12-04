module

public import PaperLib.Probability.MarkovProcess.PathLawFamily

/-!
# Clamped Finite-Horizon Stopping Times and Strong Markov Path Disintegration

This module develops clamped finite-horizon stopping times $\tau^{\wedge t}$ on the continuous path
space $C(\mathbb{R}_{\ge 0}, S)$, strong Markov integral disintegration (`HasStrongMarkovAt`) for
jointly measurable bounded prefix and tail path functionals, deterministic-time and two-valued
pre-$s_1$ random-time strong Markov disintegration instances for `IsMarkovPathLawFamily`, Bochner
integrability of stopped FKPP Feynman–Kac payoffs (`integrable_fkppStoppedPayoff`), and nontrivial
positive and negative witnesses on `ℝ` via `wienerPathLaw`.

## Main declarations

- `ProbabilityTheory.clampedStopTime`, `ProbabilityTheory.clampedStopTime_def`,
  `ProbabilityTheory.clampedStopTime_apply`, `ProbabilityTheory.clampedStopTime_le`,
  `ProbabilityTheory.clampedStopTime_top`, `ProbabilityTheory.clampedStopTime_zero`,
  `ProbabilityTheory.clampedStopTime_const_of_le`, `ProbabilityTheory.measurable_clampedStopTime`:
  clamped finite-horizon stopping times projecting $\min(t, \tau(\omega)) \in [0, \infty]$ to
  $\mathbb{R}_{\ge 0}$ and their measurability and boundary properties.
- `ProbabilityTheory.HasStrongMarkovAt`,
  `ProbabilityTheory.hasStrongMarkovAt_iff`, `ProbabilityTheory.HasStrongMarkovAt.mk`,
  `ProbabilityTheory.HasStrongMarkovAt.measurable`,
  `ProbabilityTheory.HasStrongMarkovAt.markov_integral`:
  strong Markov integral disintegration of a path law family at a finite-valued random time
  $\sigma : C(\mathbb{R}_{\ge 0}, S) \to \mathbb{R}_{\ge 0}$.
- `ProbabilityTheory.IsMarkovPathLawFamily.hasStrongMarkovAt_const`,
  `ProbabilityTheory.IsMarkovPathLawFamily.hasStrongMarkovAt_of_two_values`,
  `ProbabilityTheory.integrable_fkppStoppedPayoff`:
  strong Markov disintegration at deterministic and two-valued pre-$s_1$ random times, and Bochner
  integrability of the stopped FKPP Feynman–Kac payoff under any finite Borel path measure.
- `ProbabilityTheory.exists_hasStrongMarkovAt_real`,
  `ProbabilityTheory.exists_not_hasStrongMarkovAt_real`:
  genuine non-constant two-valued stopping-time witness for `wienerPathLaw` on `ℝ` and negative
  counterexample witness.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped NNReal ENNReal

/-! ### Clamped finite-horizon stopping times and strong Markov disintegration -/

section ClampedStoppingTimes

variable {S : Type*} [TopologicalSpace S]

/-- For a finite horizon $t \in \mathbb{R}_{\ge 0}$ and an extended-time functional
$\tau : C(\mathbb{R}_{\ge 0}, S) \to [0, \infty]$, `clampedStopTime t τ ω` clamps
$\min(t, \tau(\omega))$ in $\mathbb{R}_{\ge 0}^\infty$ before projecting to $\mathbb{R}_{\ge 0}$,
sending $\tau(\omega) = \top$ cleanly to $t$. -/
noncomputable def clampedStopTime (t : ℝ≥0) (τ : C(ℝ≥0, S) → ℝ≥0∞) (ω : C(ℝ≥0, S)) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (τ ω)).toNNReal

/-- Unfolding formula for `ProbabilityTheory.clampedStopTime`. -/
theorem clampedStopTime_def (t : ℝ≥0) (τ : C(ℝ≥0, S) → ℝ≥0∞) :
    clampedStopTime t τ = fun ω ↦ (min (t : ℝ≥0∞) (τ ω)).toNNReal :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampedStopTime`. -/
@[simp, grind =]
theorem clampedStopTime_apply (t : ℝ≥0) (τ : C(ℝ≥0, S) → ℝ≥0∞) (ω : C(ℝ≥0, S)) :
    clampedStopTime t τ ω = (min (t : ℝ≥0∞) (τ ω)).toNNReal :=
  rfl

/-- Every clamped stopping time `clampedStopTime t τ ω` is bounded above by the horizon `t`. -/
theorem clampedStopTime_le (t : ℝ≥0) (τ : C(ℝ≥0, S) → ℝ≥0∞) (ω : C(ℝ≥0, S)) :
    clampedStopTime t τ ω ≤ t := by
  rw [clampedStopTime_apply, ← ENNReal.toNNReal_coe (r := t)]
  exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)

/-- Clamping the identically infinite time `⊤` at horizon `t` evaluates everywhere to `t`. -/
theorem clampedStopTime_top (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    clampedStopTime t (fun _ ↦ ⊤) ω = t := by
  simp

/-- Clamping the identically zero time `0` at horizon `t` evaluates everywhere to `0`. -/
theorem clampedStopTime_zero (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    clampedStopTime t 0 ω = 0 := by
  simp

/-- Clamping a constant time `s ≤ t` at horizon `t` evaluates everywhere to `s`. -/
theorem clampedStopTime_const_of_le {s t : ℝ≥0} (hst : s ≤ t) (ω : C(ℝ≥0, S)) :
    clampedStopTime t (fun _ ↦ (s : ℝ≥0∞)) ω = s := by
  rw [clampedStopTime_apply, min_eq_right (ENNReal.coe_le_coe.mpr hst), ENNReal.toNNReal_coe]

/-- If an extended-time functional `τ : C(ℝ≥0, S) → ℝ≥0∞` is Borel measurable, then its clamped
stopping time `clampedStopTime t τ` is Borel measurable for every horizon `t : ℝ≥0`. -/
theorem measurable_clampedStopTime {τ : C(ℝ≥0, S) → ℝ≥0∞} (hτ : Measurable τ) (t : ℝ≥0) :
    Measurable (clampedStopTime t τ) :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min hτ)

/-- Strong Markov integral disintegration of a path law family `P` on a topological space `S` at a
finite-valued random time `σ : C(ℝ≥0, S) → ℝ≥0` for bounded jointly measurable pre-`σ` and
post-`σ` functionals. -/
def HasStrongMarkovAt (P : S → Measure C(ℝ≥0, S)) (σ : C(ℝ≥0, S) → ℝ≥0) : Prop :=
  Measurable σ ∧ ∀ (x : S) (G H : ℝ≥0 × C(ℝ≥0, S) → ℝ) (M₁ M₂ : ℝ),
    Measurable G → Measurable H → (∀ p, |G p| ≤ M₁) → (∀ p, |H p| ≤ M₂) →
    ∫ ω, G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) ∂P x =
      ∫ ω, G (σ ω, pathStop (σ ω) ω) * (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) ∂P x

/-- Characterization of `ProbabilityTheory.HasStrongMarkovAt`. -/
@[simp, grind =]
theorem hasStrongMarkovAt_iff (P : S → Measure C(ℝ≥0, S)) (σ : C(ℝ≥0, S) → ℝ≥0) :
    HasStrongMarkovAt P σ ↔ Measurable σ ∧ ∀ (x : S) (G H : ℝ≥0 × C(ℝ≥0, S) → ℝ) (M₁ M₂ : ℝ),
        Measurable G → Measurable H → (∀ p, |G p| ≤ M₁) → (∀ p, |H p| ≤ M₂) →
        ∫ ω, G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) ∂P x =
          ∫ ω, G (σ ω, pathStop (σ ω) ω) * (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) ∂P x :=
  Iff.rfl

/-- Constructor for `ProbabilityTheory.HasStrongMarkovAt` from measurability of `σ` and the strong
Markov integral factorization identity. -/
theorem HasStrongMarkovAt.mk {P : S → Measure C(ℝ≥0, S)} {σ : C(ℝ≥0, S) → ℝ≥0}
    (hσ : Measurable σ)
    (hmarkov : ∀ (x : S) (G H : ℝ≥0 × C(ℝ≥0, S) → ℝ) (M₁ M₂ : ℝ),
      Measurable G → Measurable H → (∀ p, |G p| ≤ M₁) → (∀ p, |H p| ≤ M₂) →
      ∫ ω, G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) ∂P x =
        ∫ ω, G (σ ω, pathStop (σ ω) ω) * (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) ∂P x) :
    HasStrongMarkovAt P σ :=
  ⟨hσ, hmarkov⟩

/-- Every random time `σ` satisfying `HasStrongMarkovAt P σ` is Borel measurable. -/
theorem HasStrongMarkovAt.measurable {P : S → Measure C(ℝ≥0, S)} {σ : C(ℝ≥0, S) → ℝ≥0}
    (hSM : HasStrongMarkovAt P σ) : Measurable σ :=
  hSM.1

/-- Strong Markov integral disintegration identity for bounded jointly measurable prefix and tail
functionals under `HasStrongMarkovAt P σ`. -/
theorem HasStrongMarkovAt.markov_integral {P : S → Measure C(ℝ≥0, S)} {σ : C(ℝ≥0, S) → ℝ≥0}
    (hSM : HasStrongMarkovAt P σ) (x : S) {G H : ℝ≥0 × C(ℝ≥0, S) → ℝ} {M₁ M₂ : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hG_bdd : ∀ p, |G p| ≤ M₁) (hH_bdd : ∀ p, |H p| ≤ M₂) :
    ∫ ω, G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) ∂P x =
      ∫ ω, G (σ ω, pathStop (σ ω) ω) * (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) ∂P x :=
  hSM.2 x G H M₁ M₂ hG hH hG_bdd hH_bdd

private lemma abs_intervalIntegral_one_sub_le {u : ℝ≥0 → S → ℝ}
    (hu_mem : ∀ r y, 0 ≤ u r y ∧ u r y ≤ 1) (t b : ℝ≥0) (ω : C(ℝ≥0, S)) :
    |∫ s in (0 : ℝ)..(b : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))| ≤ (b : ℝ) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ ↦ ?_).trans ?_
  · rcases hu_mem (t - Real.toNNReal s) (ω (Real.toNNReal s)) with ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [one_mul, sub_zero, abs_of_nonneg (NNReal.coe_nonneg b)]

end ClampedStoppingTimes

/-! ### Strong Markov disintegration instances and stopped payoff integrability -/

section StrongMarkovDisintegrationInstances

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- On any topological space `S` with a measurable structure, every Markov path law family `P`
satisfies `HasStrongMarkovAt` at any deterministic time `s : ℝ≥0`. -/
theorem IsMarkovPathLawFamily.hasStrongMarkovAt_const {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (s : ℝ≥0) : HasStrongMarkovAt P (fun _ ↦ s) :=
  HasStrongMarkovAt.mk measurable_const fun x _ _ _ _ hG hH hG_b hH_b ↦
    hP.markov_integral s x (hG.comp (measurable_prodMk_left (m := inferInstance)))
      (hH.comp (measurable_prodMk_left (m := inferInstance)))
      (fun ω ↦ hG_b (s, ω)) (fun ω ↦ hH_b (s, ω))

/-- On a topological Borel space `S`, every Markov path law family `P` satisfies `HasStrongMarkovAt`
at any two-valued random time `σ` taking value `s₁` on a measurable pre-`s₁` event
`pathStop s₁ ⁻¹' B` and value `s₂ ≥ s₁` on its complement. -/
theorem IsMarkovPathLawFamily.hasStrongMarkovAt_of_two_values [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂)
    {B : Set C(ℝ≥0, S)} (hB : MeasurableSet B) {σ : C(ℝ≥0, S) → ℝ≥0}
    (hσ₁ : ∀ ω, pathStop s₁ ω ∈ B → σ ω = s₁)
    (hσ₂ : ∀ ω, pathStop s₁ ω ∉ B → σ ω = s₂) :
    HasStrongMarkovAt P σ := by
  classical
  let A : Set C(ℝ≥0, S) := pathStop s₁ ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (measurable_pathStop s₁)
  have hσ_eq : σ = A.piecewise (fun _ ↦ s₁) (fun _ ↦ s₂) := by
    ext ω
    by_cases h : ω ∈ A
    · simp [Set.piecewise, h, hσ₁ ω h]
    · simp [Set.piecewise, h, hσ₂ ω h]
  have hσ_meas : Measurable σ := by
    rw [hσ_eq]
    exact Measurable.piecewise hA measurable_const measurable_const
  refine HasStrongMarkovAt.mk hσ_meas fun x G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_
  have := hP.isProbabilityMeasure x
  let ω₀ : C(ℝ≥0, S) := ContinuousMap.const ℝ≥0 x
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd (0, ω₀))
  let Lfun (ω : C(ℝ≥0, S)) : ℝ := G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω)
  let Rfun (ω : C(ℝ≥0, S)) : ℝ := G (σ ω, pathStop (σ ω) ω) * ∫ ω', H (σ ω, ω') ∂P (ω (σ ω))
  have hL_meas : Measurable Lfun :=
    (hG.comp (hσ_meas.prodMk
      (measurable_uncurry_pathStop.comp (hσ_meas.prodMk measurable_id)))).mul
      (hH.comp (hσ_meas.prodMk
        (measurable_uncurry_pathShift.comp (hσ_meas.prodMk measurable_id))))
  have hpos_eval : Measurable (fun ω : C(ℝ≥0, S) ↦ ω (σ ω)) := by
    have hev : (fun ω : C(ℝ≥0, S) ↦ ω (σ ω)) = A.piecewise (fun ω ↦ ω s₁) (fun ω ↦ ω s₂) := by
      ext ω
      by_cases h : ω ∈ A
      · simp [Set.piecewise, h, hσ₁ ω h]
      · simp [Set.piecewise, h, hσ₂ ω h]
    rw [hev]
    exact Measurable.piecewise hA (ContinuousMap.measurable_eval s₁)
      (ContinuousMap.measurable_eval s₂)
  have hR_meas : Measurable Rfun := by
    have hK_int : Measurable (fun q : ℝ≥0 × S ↦ ∫ ω', H (q.1, ω') ∂P q.2) :=
      measurable_integral_pathLaw hP (F := fun r : ℝ≥0 × S × C(ℝ≥0, S) ↦ H (r.1, r.2.2))
        (hH.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (hG.comp (hσ_meas.prodMk
      (measurable_uncurry_pathStop.comp (hσ_meas.prodMk measurable_id)))).mul
      (hK_int.comp (hσ_meas.prodMk hpos_eval))
  have hL_int : Integrable Lfun (P x) :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hL_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Lfun]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁)
  have hR_int : Integrable Rfun (P x) :=
    Integrable.mono' (integrable_const (M₁ * M₂)) hR_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have := hP.isProbabilityMeasure (ω (σ ω))
        dsimp only [Rfun]
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |∫ ω', H (σ ω, ω') ∂P (ω (σ ω))| ≤ M₂ := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_of_norm_le_const (C := M₂) (Filter.Eventually.of_forall fun ω' ↦
            (Real.norm_eq_abs _).trans_le (hH_bdd (σ ω, ω')))).trans_eq (by simp)
        exact mul_le_mul (hG_bdd _) hi (abs_nonneg _) hM₁)
  have hsplit (f : C(ℝ≥0, S) → ℝ) (hf : Integrable f (P x)) :
      ∫ ω, f ω ∂P x = (∫ ω, A.indicator f ω ∂P x) + ∫ ω, Aᶜ.indicator f ω ∂P x := by
    rw [← integral_add (hf.indicator hA) (hf.indicator hA.compl)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : ω ∈ A <;> simp [h]
  rw [hsplit Lfun hL_int, hsplit Rfun hR_int]
  let G₁ (w : C(ℝ≥0, S)) : ℝ := B.indicator (fun w' ↦ G (s₁, w')) w
  let H₁ (w : C(ℝ≥0, S)) : ℝ := H (s₁, w)
  have hG₁_meas : Measurable G₁ :=
    (hG.comp (measurable_prodMk_left (m := inferInstance))).indicator hB
  have hG₁_bdd : ∀ w, |G₁ w| ≤ M₁ := fun w ↦ by
    by_cases hw : w ∈ B <;> simp [G₁, hw, hM₁, hG_bdd (s₁, w)]
  have hA_L : A.indicator Lfun = fun ω ↦ G₁ (pathStop s₁ ω) * H₁ (pathShift s₁ ω) := by
    ext ω
    by_cases h : pathStop s₁ ω ∈ B
    · have hAω : ω ∈ A := h
      simp [A, hAω, Lfun, G₁, H₁, hσ₁ ω h, h]
    · have hAω : ω ∉ A := h
      simp [A, hAω, G₁, h]
  have hA_R : A.indicator Rfun = fun ω ↦ G₁ (pathStop s₁ ω) * ∫ ω', H₁ ω' ∂P (ω s₁) := by
    ext ω
    by_cases h : pathStop s₁ ω ∈ B
    · have hAω : ω ∈ A := h
      simp [A, hAω, Rfun, G₁, H₁, hσ₁ ω h, h]
    · have hAω : ω ∉ A := h
      simp [A, hAω, G₁, h]
  let B₂ : Set C(ℝ≥0, S) := pathStop s₁ ⁻¹' Bᶜ
  have hB₂ : MeasurableSet B₂ := hB.compl.preimage (measurable_pathStop s₁)
  let G₂ (w : C(ℝ≥0, S)) : ℝ := B₂.indicator (fun w' ↦ G (s₂, w')) w
  let H₂ (w : C(ℝ≥0, S)) : ℝ := H (s₂, w)
  have hG₂_meas : Measurable G₂ :=
    (hG.comp (measurable_prodMk_left (m := inferInstance))).indicator hB₂
  have hG₂_bdd : ∀ w, |G₂ w| ≤ M₁ := fun w ↦ by
    by_cases hw : w ∈ B₂ <;> simp [G₂, hw, hM₁, hG_bdd (s₂, w)]
  have hB₂_mem (ω : C(ℝ≥0, S)) : pathStop s₂ ω ∈ B₂ ↔ pathStop s₁ ω ∉ B := by
    simp [B₂, pathStop_pathStop, min_eq_left hs]
  have hAc_L : Aᶜ.indicator Lfun = fun ω ↦ G₂ (pathStop s₂ ω) * H₂ (pathShift s₂ ω) := by
    ext ω
    by_cases h : pathStop s₁ ω ∈ B
    · have hAcω : ω ∉ Aᶜ := fun hc ↦ hc h
      have hnotB₂ : pathStop s₂ ω ∉ B₂ := fun hb ↦ ((hB₂_mem ω).mp hb) h
      simp [hAcω, G₂, hnotB₂]
    · have hAcω : ω ∈ Aᶜ := h
      have hmB₂ : pathStop s₂ ω ∈ B₂ := (hB₂_mem ω).mpr h
      simp [hAcω, Lfun, G₂, H₂, hσ₂ ω h, hmB₂]
  have hAc_R : Aᶜ.indicator Rfun = fun ω ↦ G₂ (pathStop s₂ ω) * ∫ ω', H₂ ω' ∂P (ω s₂) := by
    ext ω
    by_cases h : pathStop s₁ ω ∈ B
    · have hAcω : ω ∉ Aᶜ := fun hc ↦ hc h
      have hnotB₂ : pathStop s₂ ω ∉ B₂ := fun hb ↦ ((hB₂_mem ω).mp hb) h
      simp [hAcω, G₂, hnotB₂]
    · have hAcω : ω ∈ Aᶜ := h
      have hmB₂ : pathStop s₂ ω ∈ B₂ := (hB₂_mem ω).mpr h
      simp [hAcω, Rfun, G₂, H₂, hσ₂ ω h, hmB₂]
  have hH₁_meas : Measurable H₁ := hH.comp (measurable_prodMk_left (m := inferInstance))
  have hH₂_meas : Measurable H₂ := hH.comp (measurable_prodMk_left (m := inferInstance))
  rw [hA_L, hA_R, hAc_L, hAc_R]
  dsimp only
  rw [hP.markov_integral s₁ x hG₁_meas hH₁_meas hG₁_bdd (fun w ↦ hH_bdd (s₁, w)),
    hP.markov_integral s₂ x hG₂_meas hH₂_meas hG₂_bdd (fun w ↦ hH_bdd (s₂, w))]

/-- Let `S` be a topological Borel space and let `μ` be a finite Borel measure on `C(ℝ≥0, S)`. For
any `β : ℝ`, jointly measurable `[0, 1]`-valued `u : ℝ≥0 → S → ℝ`, horizon `t : ℝ≥0`, and Borel
measurable random time `σ : C(ℝ≥0, S) → ℝ≥0` with `σ ω ≤ t` everywhere, the stopped FKPP
Feynman–Kac payoff is Bochner integrable under `μ`. -/
theorem integrable_fkppStoppedPayoff [BorelSpace S] (μ : Measure C(ℝ≥0, S)) [IsFiniteMeasure μ]
    (β : ℝ) {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ r y, 0 ≤ u r y ∧ u r y ≤ 1) (t : ℝ≥0)
    {σ : C(ℝ≥0, S) → ℝ≥0} (hσ_meas : Measurable σ) (hσ_le : ∀ ω, σ ω ≤ t) :
    Integrable (fun ω ↦ u (t - σ ω) (ω (σ ω)) *
      Real.exp (β * ∫ s in (0 : ℝ)..(σ ω : ℝ),
        (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))))) μ := by
  have hval_meas : Measurable (fun ω : C(ℝ≥0, S) ↦ u (t - σ ω) (ω (σ ω))) :=
    hu_meas.comp ((measurable_const.sub hσ_meas).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp (hσ_meas.prodMk measurable_id)))
  have hexp_meas : Measurable (fun ω : C(ℝ≥0, S) ↦ Real.exp (β * ∫ s in (0 : ℝ)..(σ ω : ℝ),
      (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))))) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_intervalIntegral_zero (g := fun ω : C(ℝ≥0, S) ↦ (σ ω : ℝ))
        (NNReal.continuous_coe.measurable.comp hσ_meas) (fun ω ↦ NNReal.coe_nonneg (σ ω)) ?_))
    exact measurable_const.sub (hu_meas.comp
      ((measurable_const.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))))
  refine Integrable.mono' (integrable_const (Real.exp (|β| * (t : ℝ))))
    (hval_meas.mul hexp_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rcases hu_mem (t - σ ω) (ω (σ ω)) with ⟨hu0, hu1⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (β * ∫ s in (0 : ℝ)..(σ ω : ℝ),
      (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ≤ Real.exp (|β| * (t : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc β * ∫ s in (0 : ℝ)..(σ ω : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))
        ≤ |β| * |∫ s in (0 : ℝ)..(σ ω : ℝ),
            (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ |β| * (σ ω : ℝ) := mul_le_mul_of_nonneg_left
          (abs_intervalIntegral_one_sub_le hu_mem t (σ ω) ω) (abs_nonneg β)
      _ ≤ |β| * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hσ_le ω)) (abs_nonneg β)
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) hu1).trans hexp_le

end StrongMarkovDisintegrationInstances

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section StrongMarkovWitnesses

/-- Positive witness on `ℝ`: the translated Wiener path law family `wienerPathLaw` satisfies
`HasStrongMarkovAt` at a genuinely non-constant two-valued clamped stopping time
`clampedStopTime 2 τ` that is not almost everywhere constant under `wienerPathLaw 0`. -/
theorem exists_hasStrongMarkovAt_real :
    ∃ (P : ℝ → Measure C(ℝ≥0, ℝ)) (t : ℝ≥0) (τ : C(ℝ≥0, ℝ) → ℝ≥0∞),
      IsMarkovPathLawFamily P ∧ HasStrongMarkovAt P (clampedStopTime t τ) ∧
        (∃ ω₁ ω₂, clampedStopTime t τ ω₁ ≠ clampedStopTime t τ ω₂) ∧
        ∀ c : ℝ≥0, ¬ (clampedStopTime t τ =ᵐ[P 0] fun _ ↦ c) := by
  classical
  let B : Set C(ℝ≥0, ℝ) := {ω | 0 ≤ ω 1}
  have hB : MeasurableSet B := measurableSet_Ici.preimage (ContinuousMap.measurable_eval 1)
  let τ : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun ω ↦ if 0 ≤ ω 1 then 1 else 2
  have hcl₁ : ∀ ω : C(ℝ≥0, ℝ), 0 ≤ ω 1 → clampedStopTime 2 τ ω = 1 := fun ω hω ↦ by
    simp [clampedStopTime_apply, τ, hω]
  have hcl₂ : ∀ ω : C(ℝ≥0, ℝ), ¬ 0 ≤ ω 1 → clampedStopTime 2 τ ω = 2 := fun ω hω ↦ by
    simp [clampedStopTime_apply, τ, hω, ENNReal.toNNReal_ofNat]
  have hSM : HasStrongMarkovAt wienerPathLaw (clampedStopTime 2 τ) :=
    isMarkovPathLawFamily_wienerPathLaw.hasStrongMarkovAt_of_two_values (s₁ := 1) (s₂ := 2)
      (by norm_num) hB
      (fun ω hω ↦ hcl₁ ω (by simpa [B] using hω))
      (fun ω hω ↦ hcl₂ ω (by simpa [B] using hω))
  refine ⟨wienerPathLaw, 2, τ, isMarkovPathLawFamily_wienerPathLaw, hSM,
    ⟨ContinuousMap.const ℝ≥0 0, ContinuousMap.const ℝ≥0 (-1), ?_⟩, fun c hae ↦ ?_⟩
  · rw [hcl₁ _ le_rfl, hcl₂ _ (by norm_num)]
    norm_num
  · have hmap1 : (wienerPathLaw 0).map (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) = gaussianReal 0 1 :=
      (hasLaw_eval_wienerPathLaw 0 1).map_eq
    have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    by_cases hc1 : c = 1
    · subst hc1
      have hnull : wienerPathLaw 0 ((fun ω : C(ℝ≥0, ℝ) ↦ ω 1) ⁻¹' Iio (0 : ℝ)) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
        have hval := hcl₂ ω (not_le.mpr hω)
        intro heq
        dsimp only at heq
        rw [hval] at heq
        exact absurd heq (by norm_num)
      rw [← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Iio, hmap1] at hnull
      exact absurd (hac hnull) (by simp)
    · have hnull : wienerPathLaw 0 ((fun ω : C(ℝ≥0, ℝ) ↦ ω 1) ⁻¹' Ici (0 : ℝ)) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
        have hval := hcl₁ ω hω
        intro heq
        dsimp only at heq
        rw [hval] at heq
        exact hc1 heq.symm
      rw [← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Ici, hmap1] at hnull
      exact absurd (hac hnull) (by simp)

/-- Negative witness on `ℝ`: there exist a family of probability measures
`P : ℝ → Measure C(ℝ≥0, ℝ)` and a measurable time `σ : C(ℝ≥0, ℝ) → ℝ≥0` failing
`HasStrongMarkovAt P σ`. -/
theorem exists_not_hasStrongMarkovAt_real :
    ∃ (P : ℝ → Measure C(ℝ≥0, ℝ)) (σ : C(ℝ≥0, ℝ) → ℝ≥0),
      (∀ x, IsProbabilityMeasure (P x)) ∧ Measurable σ ∧ ¬ HasStrongMarkovAt P σ := by
  let ω₀ : C(ℝ≥0, ℝ) := ⟨fun t ↦ (t : ℝ), NNReal.continuous_coe⟩
  let P : ℝ → Measure C(ℝ≥0, ℝ) := fun _ ↦ Measure.dirac ω₀
  refine ⟨P, fun _ ↦ 1, fun _ ↦ inferInstance, measurable_const, fun hSM ↦ ?_⟩
  let H : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun p ↦ max 0 (min 3 (p.2 1))
  have hH_meas : Measurable H := measurable_const.max
    (measurable_const.min ((ContinuousMap.measurable_eval 1).comp measurable_snd))
  have hH_bdd : ∀ p, |H p| ≤ 3 := fun p ↦
    abs_le.mpr ⟨by linarith [le_max_left 0 (min 3 (p.2 1))], max_le (by norm_num) (min_le_left _ _)⟩
  have h := hSM.markov_integral 0 (G := fun _ ↦ 1) (M₁ := 1) measurable_const hH_meas
    (fun _ ↦ by norm_num) hH_bdd
  simp only [P, one_mul, integral_dirac, pathShift_apply, H, ω₀, ContinuousMap.coe_mk] at h
  norm_num at h

end StrongMarkovWitnesses

end ProbabilityTheory
