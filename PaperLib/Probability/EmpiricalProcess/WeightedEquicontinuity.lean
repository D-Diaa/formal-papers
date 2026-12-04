module

public import PaperLib.Probability.EmpiricalProcess.PollardULLN
public import TauCeti.Probability.Independence.InfinitePi

import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Pollard–Lopuhaä Weighted Empirical Process Equicontinuity

Weighted $1/\sqrt{n}$-scaled empirical process equicontinuity for countable `HasL2PolyCovering`
classes under an $L^2(P)$ weight $w$, building on
`PaperLib.Probability.EmpiricalProcess.PollardULLN`.

## Main declarations

- `ProbabilityTheory.tendsto_measureReal_sup_weightedProcess_ge_zero_of_hasL2PolyCovering`,
  `ProbabilityTheory.tendsto_measureReal_sup_weightedProcess_ge_zero_of_tendsto_l2`,
  `ProbabilityTheory.tendstoInMeasure_sqrt_weightedProcess_of_hasL2PolyCovering`,
  `ProbabilityTheory.exists_nontrivial_hasL2PolyCovering_and_weightedEquicontinuity`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

section WeightedEquicontinuity
variable {α : Type*} [MeasurableSpace α]

private lemma map_iid_prefix_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure α}
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i, μ.map (X i) = P) (m : ℕ) :
    μ.map (fun ω (k : Fin m) ↦ X k ω) = Measure.pi (fun _ : Fin m ↦ P) := by
  rw [iIndepFun.map_fun_eq_pi_map (fun k : Fin m ↦ (hX k).aemeasurable)
    (hindep.precomp Fin.val_injective)]; simp [hmap]

private lemma isProbabilityMeasure_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure α}
    [IsProbabilityMeasure P] {μ : Measure Ω} {X : Ω → α} (hX : Measurable X)
    (hmap : μ.map X = P) : IsProbabilityMeasure μ :=
  ⟨by rw [← Set.preimage_univ (f := X), ← Measure.map_apply hX MeasurableSet.univ,
    hmap, measure_univ]⟩

private lemma exists_finset_exhaustion {𝒢 : Set (α → ℝ)} (hcount : 𝒢.Countable)
    {g₀ : α → ℝ} (hg₀ : g₀ ∈ 𝒢) :
    ∃ u : ℕ → α → ℝ, u 0 = g₀ ∧ Set.range u = 𝒢 ∧
      ∀ {κ : Type*} [Fintype κ] (P : Measure α) (x : κ → α),
        BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' 𝒢) →
        (let S : ℕ → Finset (α → ℝ) :=
          let _ := Classical.decEq (α → ℝ); fun k ↦ (Finset.range (k + 1)).image u
        (⨆ k : ℕ, empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) =
          empiricalSupDiscrepancy P 𝒢 x ∧
        Tendsto (fun k : ℕ ↦ empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x)
          atTop (𝓝 (empiricalSupDiscrepancy P 𝒢 x))) := by
  classical
  obtain ⟨e, he⟩ := (Set.countable_iff_exists_surjective ⟨g₀, hg₀⟩).mp hcount
  let u : ℕ → α → ℝ := fun k ↦ Nat.casesOn k g₀ (fun j ↦ (e j).1)
  have hrange : Set.range u = 𝒢 := by
    ext g; constructor
    · rintro ⟨(_ | k), rfl⟩ <;> [exact hg₀; exact (e k).2]
    · intro hg; obtain ⟨k, hk⟩ := he ⟨g, hg⟩; exact ⟨k + 1, congrArg Subtype.val hk⟩
  refine ⟨u, rfl, hrange, fun {κ} _ P x hbdd ↦ ?_⟩
  let S : ℕ → Finset (α → ℝ) := fun k ↦ (Finset.range (k + 1)).image u
  have hS_sub (k : ℕ) : (S k : Set (α → ℝ)) ⊆ 𝒢 := fun g hg ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg; rw [← hrange]; exact ⟨j, rfl⟩
  have hub : BddAbove (Set.range fun k : ℕ ↦ empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) :=
    ⟨empiricalSupDiscrepancy P 𝒢 x, by
      rintro _ ⟨k, rfl⟩; exact empiricalSupDiscrepancy_mono (hS_sub k) hbdd⟩
  have hsup_eq : (⨆ k : ℕ, empiricalSupDiscrepancy P (S k : Set (α → ℝ)) x) =
      empiricalSupDiscrepancy P 𝒢 x := by
    refine le_antisymm (ciSup_le fun k ↦ empiricalSupDiscrepancy_mono (hS_sub k) hbdd) ?_
    rw [empiricalSupDiscrepancy_def]; refine csSup_le (Set.Nonempty.image _ ⟨g₀, hg₀⟩) ?_
    rintro _ ⟨g, hg, rfl⟩; rw [← hrange] at hg; obtain ⟨k, rfl⟩ := hg
    exact (le_csSup (hbdd.mono (Set.image_mono (hS_sub k)))
      ⟨u k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩, rfl⟩).trans
      (by rw [← empiricalSupDiscrepancy_def]; exact le_ciSup hub k)
  exact ⟨hsup_eq, hsup_eq ▸ tendsto_atTop_ciSup (fun i j hij ↦ empiricalSupDiscrepancy_mono
    (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono (by omega))))
    (hbdd.mono (Set.image_mono (hS_sub j)))) hub⟩

private lemma integrable_mul_of_bdd {P : Measure α} {w u f : α → ℝ} (hw : Measurable w)
    (hwu : ∀ a, |w a| ≤ u a) (hu : Integrable u P) {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f)
    (hbdd : ∀ a, |f a| ≤ M) : Integrable (w * f) P :=
  (hu.const_mul M).mono' (hw.mul hf).aestronglyMeasurable (ae_of_all P fun a ↦ by
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm |w a|]
    exact mul_le_mul (hbdd a) (hwu a) (abs_nonneg _) hM)

private lemma integrable_abs_of_integrable_sq (P : Measure α) [IsProbabilityMeasure P]
    {w : α → ℝ} (hw : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P) :
    Integrable (fun a ↦ |w a|) P :=
  ((integrable_const (1 : ℝ)).add hw_sq).mono' hw.norm.aestronglyMeasurable
    (ae_of_all P fun a ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|w a| - 1), sq_abs (w a)])

private lemma empiricalSupDiscrepancy_mul_le_of_bound {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure α) {w u : α → ℝ} (hw : Measurable w)
    (hwu : ∀ a, |w a| ≤ u a) (hu : Integrable u P) {ℱ : Set (α → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M) (x : κ → α) :
    BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' ((w * ·) '' ℱ)) ∧
      empiricalSupDiscrepancy P ((w * ·) '' ℱ) x ≤
        M * (empiricalExpectation x u + ∫ a, u a ∂P) := by
  have hu_nn (a : α) : 0 ≤ u a := (abs_nonneg _).trans (hwu a)
  have hdev (f : α → ℝ) (hf : f ∈ ℱ) :
      |empiricalExpectation x (w * f) - ∫ a, (w * f) a ∂P| ≤
        M * (empiricalExpectation x u + ∫ a, u a ∂P) := by
    have h1 : |empiricalExpectation x (w * f)| ≤ M * empiricalExpectation x u := by
      rw [empiricalExpectation_def, empiricalExpectation_def, abs_mul,
        abs_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
      rw [Pi.mul_apply, abs_mul, mul_comm |w (x i)|]
      exact mul_le_mul (hbdd f hf (x i)) (hwu (x i)) (abs_nonneg _) hM
    have h2 : |∫ a, (w * f) a ∂P| ≤ M * ∫ a, u a ∂P :=
      abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_mul_of_bdd hw hwu hu hM (hm f hf) (hbdd f hf)).abs (hu.const_mul M)
        fun a ↦ by
          rw [Pi.mul_apply, abs_mul, mul_comm |w a|]
          exact mul_le_mul (hbdd f hf a) (hwu a) (abs_nonneg _) hM).trans_eq
        (integral_const_mul M u))
    linarith [abs_sub (empiricalExpectation x (w * f)) (∫ a, (w * f) a ∂P)]
  have hBdd :
      BddAbove ((fun g ↦ |empiricalExpectation x g - ∫ a, g a ∂P|) '' ((w * ·) '' ℱ)) :=
    ⟨M * (empiricalExpectation x u + ∫ a, u a ∂P),
      by rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact hdev f hf⟩
  have h0u : 0 ≤ empiricalExpectation x u :=
    (empiricalExpectation_zero x).symm.trans_le (empiricalExpectation_mono fun i ↦ hu_nn (x i))
  exact ⟨hBdd, (empiricalSupDiscrepancy_le_iff
    (mul_nonneg hM (add_nonneg h0u (integral_nonneg hu_nn))) hBdd).mpr
    fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hdev f hf⟩

private def dudleyC₁ (K : ℝ) (p : ℕ) : ℝ := √(Real.log (2 * (K + 1))) + 2 * √(p : ℝ)

private def dudleyC₃ (B K : ℝ) (p : ℕ) : ℝ := 2 * B * dudleyC₁ K p + 2 * √(p : ℝ) * √B

private lemma rademacher_finset_mul_le_of_l2 (P : Measure α)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ} (hℱ₁ : HasL2PolyCovering (insert 0 ℱ) B (K + 1) p)
    {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hl2 : ∀ f ∈ ℱ, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2)
    {n : ℕ} (E : Set (Fin (n + 1) → α)) {S : Finset (α → ℝ)}
    (hS : (S : Set (α → ℝ)) ⊆ insert 0 ℱ) (h0 : (0 : α → ℝ) ∈ S) (x : Fin (n + 1) → α)
    (hE : empiricalSupDiscrepancy P
      ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x ≤ η ^ 2 ∨ x ∈ E) :
    √((n + 1 : ℕ) : ℝ) * absEmpiricalRademacherComplexity ((w * ·) '' (S : Set (α → ℝ))) x ≤
      12 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η)) +
        12 * (√(p : ℝ) * √(2 * √2 * η) + dudleyC₃ B K p * (γ / 2)) *
          empiricalExpectation x (fun a ↦ w a ^ 2) +
        12 * (dudleyC₃ B K p / (2 * γ)) * E.indicator 1 x := by
  obtain ⟨hB, hK₁, hm₁, hbdd₁, _⟩ := hasL2PolyCovering_iff.mp hℱ₁
  let ux := empiricalExpectation x (fun a ↦ w a ^ 2)
  have hux : 0 ≤ ux := (empiricalExpectation_zero x).symm.trans_le
    (empiricalExpectation_mono fun i ↦ sq_nonneg (w (x i)))
  have hC₁ : 0 ≤ dudleyC₁ K p := by dsimp [dudleyC₁]; positivity
  have hC₃ : 0 ≤ dudleyC₃ B K p := by dsimp [dudleyC₃, dudleyC₁]; positivity
  have hrad_le {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ f ∈ S, empiricalL2Dist x (w * f) 0 ≤ D) :
      √((n + 1 : ℕ) : ℝ) * absEmpiricalRademacherComplexity ((w * ·) '' (S : Set (α → ℝ))) x ≤
        12 * dudleyPolyBound (K + 1) p (2 * √ux) (2 * D) := by
    have hn : (0 : ℝ) < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    refine (mul_le_mul_of_nonneg_left (absEmpiricalRademacherComplexity_finset_mul_le
      hℱ₁ w x hS h0 hD hdiam) hn.le).trans_eq ?_
    rw [Fintype.card_fin]; field_simp [hn.ne']; rfl
  rcases hE with hΔ | hxE
  · have hdiam : ∀ f ∈ S, empiricalL2Dist x (w * f) 0 ≤ √2 * η := fun f hf ↦ by
      have hl2f : ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2 := by
        rcases Set.mem_insert_iff.mp (hS hf) with rfl | hf' <;>
          [simp [sq_nonneg η]; exact hl2 f hf']
      have hbdd_Q := (empiricalSupDiscrepancy_mul_le_of_bound P (hw_meas.pow_const 2)
        (fun a ↦ (abs_of_nonneg (sq_nonneg (w a))).le) hw_sq
        (ℱ := Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) (sq_nonneg B)
        (by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩; exact (hm₁ f₁ hf₁).mul (hm₁ f₂ hf₂))
        (by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ a; dsimp only; rw [Pi.mul_apply, abs_mul, sq]
            exact mul_le_mul (hbdd₁ f₁ hf₁ a) (hbdd₁ f₂ hf₂ a) (abs_nonneg _) hB) x).1
      have hdev := (abs_le.mp ((abs_sub_le_empiricalSupDiscrepancy hbdd_Q
        ⟨f * f, ⟨f, hS hf, f, hS hf, rfl⟩, rfl⟩).trans hΔ)).2
      dsimp only at hdev
      rw [show (fun a ↦ w a ^ 2) * (f * f) = fun a ↦ (w a * f a) ^ 2 by ext a; simp; ring]
        at hdev
      dsimp only at hdev
      rw [empiricalL2Dist_def, show (fun a ↦ ((w * f) a - (0 : α → ℝ) a) ^ 2) =
        fun a ↦ (w a * f a) ^ 2 by ext a; simp]
      exact (Real.sqrt_le_sqrt (y := 2 * η ^ 2) (by linarith)).trans_eq
        (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hη.le])
    have hsqrt_ux : √(|2 * √ux| * (2 * (√2 * η))) ≤ √(2 * √2 * η) * (1 + ux) := by
      rw [abs_of_nonneg (by positivity),
        show 2 * √ux * (2 * (√2 * η)) = (2 * √2 * η) * (2 * √ux) by ring,
        Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (y := (1 + ux) ^ 2) (by
        nlinarith [sq_nonneg (√ux - 1), Real.mul_self_sqrt hux, sq_nonneg ux, hux])).trans_eq
        (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _)
    have hterm := mul_le_mul_of_nonneg_left hsqrt_ux (Real.sqrt_nonneg (p : ℝ))
    have hC₃g : 0 ≤ dudleyC₃ B K p * (γ / 2) * ux := by positivity
    have hE_ind : 0 ≤ 12 * (dudleyC₃ B K p / (2 * γ)) * E.indicator 1 x :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (by simp) x)
    refine (hrad_le (by positivity) hdiam).trans ((mul_le_mul_of_nonneg_left
      (dudleyPolyBound_le hK₁ p (2 * √ux) (by positivity : 0 ≤ 2 * (√2 * η)))
      (by positivity)).trans ?_)
    change _ ≤ 12 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η)) +
      12 * (√(p : ℝ) * √(2 * √2 * η) + dudleyC₃ B K p * (γ / 2)) * ux + _
    dsimp [dudleyC₁] at hterm ⊢; linarith
  · have hdiam : ∀ f ∈ S, empiricalL2Dist x (w * f) 0 ≤ B * √ux := fun f hf ↦ by
      rw [empiricalL2Dist_def, show (fun a ↦ ((w * f) a - (0 : α → ℝ) a) ^ 2) =
        fun a ↦ (w a * f a) ^ 2 by ext a; simp]
      refine (Real.sqrt_le_sqrt (y := B ^ 2 * ux) ?_).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB])
      rw [← empiricalExpectation_const_mul x (B ^ 2) (fun a ↦ w a ^ 2)]
      exact empiricalExpectation_mono fun i ↦ by
        rw [mul_pow, mul_comm (w (x i) ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hbdd₁ f (hS hf) (x i))) (sq_nonneg _)
    have hsq_term : √(|2 * √ux| * (2 * (B * √ux))) = 2 * √B * √ux := by
      rw [abs_of_nonneg (by positivity),
        show 2 * √ux * (2 * (B * √ux)) = (2 ^ 2 * B) * (√ux) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _),
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, mul_assoc]
    have hamgm : √ux ≤ (γ / 2) * ux + 1 / (2 * γ) := by
      have h0 : 0 ≤ (γ * √ux - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, Real.sq_sqrt hux] at h0
      rw [← sub_nonneg, show (γ / 2) * ux + 1 / (2 * γ) - √ux =
        (γ ^ 2 * ux - 2 * γ * √ux + 1) / (2 * γ) by field_simp [hγ.ne']; ring]
      exact div_nonneg (by linarith) (by positivity)
    have h1 : dudleyC₃ B K p * √ux ≤
        dudleyC₃ B K p * (γ / 2) * ux + dudleyC₃ B K p / (2 * γ) * E.indicator 1 x := by
      rw [Set.indicator_of_mem hxE 1, Pi.one_apply, mul_one]
      exact (mul_le_mul_of_nonneg_left hamgm hC₃).trans_eq (by ring)
    have hC₁p : 0 ≤ 2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η) := by positivity
    have hC₂u : 0 ≤ √(p : ℝ) * √(2 * √2 * η) * ux := by positivity
    refine (hrad_le (by positivity) hdiam).trans ((mul_le_mul_of_nonneg_left
      (((dudleyPolyBound_le hK₁ p (2 * √ux) (by positivity : 0 ≤ 2 * (B * √ux))).trans_eq
        (by rw [hsq_term]; dsimp [dudleyC₃, dudleyC₁]; ring)).trans h1)
      (by positivity)).trans ?_)
    change _ ≤ _ + _ * ux + _; linarith

private lemma integral_empiricalSupDiscrepancy_mul_le (P : Measure α) [IsProbabilityMeasure P]
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ} (hℱ : HasL2PolyCovering ℱ B K p)
    {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hl2 : ∀ f ∈ ℱ, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2)
    (n : ℕ) :
    √((n + 1 : ℕ) : ℝ) *
        ∫ x, empiricalSupDiscrepancy P ((w * ·) '' ℱ) x ∂Measure.pi (fun _ : Fin (n + 1) ↦ P) ≤
      24 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η) * (1 + ∫ a, w a ^ 2 ∂P) +
        dudleyC₃ B K p * (γ / 2) * ∫ a, w a ^ 2 ∂P +
        dudleyC₃ B K p / (2 * γ) * (Measure.pi fun _ : Fin (n + 1) ↦ P).real
          {x | η ^ 2 < empiricalSupDiscrepancy P
            ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x}) := by
  classical
  let πP := Measure.pi (fun _ : Fin (n + 1) ↦ P)
  obtain ⟨hB, _, _, _, _⟩ := hasL2PolyCovering_iff.mp hℱ
  let ℱ₁ : Set (α → ℝ) := insert 0 ℱ
  have hℱ₁ : HasL2PolyCovering ℱ₁ B (K + 1) p := hℱ.insert_zero
  obtain ⟨_, _, hm₁, hbdd₁, _⟩ := hasL2PolyCovering_iff.mp hℱ₁
  have hcount₁ : ℱ₁.Countable := hcount.insert 0
  have hw_abs := integrable_abs_of_integrable_sq P hw_meas hw_sq
  let 𝒬 := Set.image2 (· * ·) ℱ₁ ℱ₁
  let E : Set (Fin (n + 1) → α) := {x | η ^ 2 < empiricalSupDiscrepancy P ((w ^ 2 * ·) '' 𝒬) x}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_empiricalSupDiscrepancy P ((hcount₁.image2 hcount₁ (· * ·)).image _) (by
      rintro _ ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩
      exact (hw_meas.pow_const 2).mul ((hm₁ f₁ hf₁).mul (hm₁ f₂ hf₂))))
  have hfin_int (S : Finset (α → ℝ)) (hS : (S : Set (α → ℝ)) ⊆ ℱ₁) (h0 : (0 : α → ℝ) ∈ S) :
      √((n + 1 : ℕ) : ℝ) *
          ∫ x, empiricalSupDiscrepancy P ((w * ·) '' (S : Set (α → ℝ))) x ∂πP ≤
        24 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η) * (1 + ∫ a, w a ^ 2 ∂P) +
          dudleyC₃ B K p * (γ / 2) * ∫ a, w a ^ 2 ∂P + dudleyC₃ B K p / (2 * γ) * πP.real E) := by
    let Sw := S.image (w * ·)
    have hSw_coe : (Sw : Set (α → ℝ)) = (w * ·) '' (S : Set (α → ℝ)) := Finset.coe_image
    have hm_S : ∀ g ∈ Sw, Measurable g := fun g hg ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg; exact hw_meas.mul (hm₁ f (hS hf))
    have hi_S : ∀ g ∈ Sw, Integrable g P := fun g hg ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      exact integrable_mul_of_bdd hw_meas (fun _ ↦ le_rfl) hw_abs hB (hm₁ f (hS hf))
        (hbdd₁ f (hS hf))
    let A₀ := 12 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η))
    let A₁ := 12 * (√(p : ℝ) * √(2 * √2 * η) + dudleyC₃ B K p * (γ / 2))
    let A₂ := 12 * (dudleyC₃ B K p / (2 * γ))
    have hint_ux := integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
      (fun k ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) k).map_eq) hw_sq
    have hi_c : Integrable (fun _ : Fin (n + 1) → α ↦ A₀) πP := integrable_const _
    have hi_u : Integrable (fun x ↦ A₁ * empiricalExpectation x (fun a ↦ w a ^ 2)) πP :=
      hint_ux.const_mul A₁
    have hi_cu : Integrable (fun x ↦ A₀ + A₁ * empiricalExpectation x (fun a ↦ w a ^ 2)) πP :=
      hi_c.add hi_u
    have hi_e : Integrable (fun x ↦ A₂ * E.indicator 1 x) πP :=
      ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul _
    have hsup_int : ∫ x, √((n + 1 : ℕ) : ℝ) *
        absEmpiricalRademacherComplexity (Sw : Set (α → ℝ)) x ∂πP ≤
        12 * (2 * √2 * η * dudleyC₁ K p + √(p : ℝ) * √(2 * √2 * η) * (1 + ∫ a, w a ^ 2 ∂P) +
          dudleyC₃ B K p * (γ / 2) * ∫ a, w a ^ 2 ∂P + dudleyC₃ B K p / (2 * γ) * πP.real E) := by
      refine (integral_mono
        ((integrable_absEmpiricalRademacherComplexity_finset P hm_S hi_S).const_mul _)
        (hi_cu.add hi_e) fun x ↦ by
          rw [hSw_coe]
          exact rademacher_finset_mul_le_of_l2 P hw_meas hw_sq hℱ₁ hη hγ hl2 E hS h0 x
            (le_or_gt _ _)).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [MeasureTheory.integral_add
          (f := fun x ↦ A₀ + A₁ * empiricalExpectation x (fun a ↦ w a ^ 2))
          (g := fun x ↦ A₂ * E.indicator 1 x) hi_cu hi_e,
        MeasureTheory.integral_add (f := fun _ ↦ A₀)
          (g := fun x ↦ A₁ * empiricalExpectation x (fun a ↦ w a ^ 2)) hi_c hi_u,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_empiricalExpectation_pi hw_sq, integral_const_mul,
        integral_indicator_one hE_meas]
      dsimp [A₀, A₁, A₂]; ring
    have hsym := integral_empiricalSupDiscrepancy_finset_le (κ := Fin (n + 1)) P
      ⟨0, Finset.mem_image.mpr ⟨0, h0, mul_zero w⟩⟩ hm_S hi_S
    rw [absPopulationRademacherComplexity_def] at hsym
    have h1 : √((n + 1 : ℕ) : ℝ) *
        ∫ x, empiricalSupDiscrepancy P ((w * ·) '' (S : Set (α → ℝ))) x ∂πP ≤
        2 * ∫ x, √((n + 1 : ℕ) : ℝ) *
          absEmpiricalRademacherComplexity (Sw : Set (α → ℝ)) x ∂πP := by
      rw [integral_const_mul, ← hSw_coe]
      nlinarith [mul_le_mul_of_nonneg_left hsym (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ))]
    linarith
  obtain ⟨v, hv0, hv_range, hexh⟩ := exists_finset_exhaustion (hcount₁.image (w * ·))
    ⟨0, Set.mem_insert 0 ℱ, mul_zero w⟩
  choose f_seq hf_mem hf_eq using
    fun j : ℕ ↦ (hv_range ▸ Set.mem_range_self j : v j ∈ (w * ·) '' ℱ₁)
  let S : ℕ → Finset (α → ℝ) := fun k ↦ insert 0 ((Finset.range (k + 1)).image f_seq)
  have hS_sub (k : ℕ) : (S k : Set (α → ℝ)) ⊆ ℱ₁ := fun f hf ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf'
    · exact Set.mem_insert 0 ℱ
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf'; exact hf_mem j
  have hImg (k : ℕ) : (w * ·) '' (S k : Set (α → ℝ)) =
      (((Finset.range (k + 1)).image v : Finset (α → ℝ)) : Set (α → ℝ)) := by
    ext g; simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_insert_iff, Set.mem_Iio]
    refine ⟨?_, fun ⟨j, hj, hEq⟩ ↦ ⟨f_seq j, Or.inr ⟨j, hj, rfl⟩, (hf_eq j).trans hEq⟩⟩
    rintro ⟨f, rfl | ⟨j, hj, rfl⟩, rfl⟩ <;>
      [exact ⟨0, Nat.succ_pos k, by rw [hv0, mul_zero]⟩; exact ⟨j, hj, (hf_eq j).symm⟩]
  let env : (Fin (n + 1) → α) → ℝ := fun x ↦
    B * (empiricalExpectation x (fun a ↦ |w a|) + ∫ a, |w a| ∂P)
  have henv_int : Integrable env πP :=
    ((integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
      (fun k ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) k).map_eq) hw_abs).add
      (integrable_const _)).const_mul B
  have hdisc_sub {𝒢 : Set (α → ℝ)} (hsub : 𝒢 ⊆ ℱ₁) (x : Fin (n + 1) → α) :=
    empiricalSupDiscrepancy_mul_le_of_bound P hw_meas (fun _ ↦ le_rfl) hw_abs hB
      (fun f hf ↦ hm₁ f (hsub hf)) (fun f hf a ↦ hbdd₁ f (hsub hf) a) x
  have hm_sub {𝒢 : Set (α → ℝ)} (hsub : 𝒢 ⊆ ℱ₁) (hc : 𝒢.Countable) :
      Measurable (fun x : Fin (n + 1) → α ↦ empiricalSupDiscrepancy P ((w * ·) '' 𝒢) x) :=
    measurable_empiricalSupDiscrepancy P (hc.image _) fun _ ⟨f, hf, hEq⟩ ↦
      hEq ▸ hw_meas.mul (hm₁ f (hsub hf))
  have hi_sub {𝒢 : Set (α → ℝ)} (hsub : 𝒢 ⊆ ℱ₁) (hc : 𝒢.Countable) :
      Integrable (fun x : Fin (n + 1) → α ↦ empiricalSupDiscrepancy P ((w * ·) '' 𝒢) x) πP :=
    henv_int.mono' (hm_sub hsub hc).aestronglyMeasurable (ae_of_all πP fun x ↦ by
      rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ x)]
      exact (hdisc_sub hsub x).2)
  have hmono_ℱ : ∫ x, empiricalSupDiscrepancy P ((w * ·) '' ℱ) x ∂πP ≤
      ∫ x, empiricalSupDiscrepancy P ((w * ·) '' ℱ₁) x ∂πP :=
    integral_mono (hi_sub (Set.subset_insert 0 ℱ) hcount) (hi_sub subset_rfl hcount₁)
      fun x ↦ empiricalSupDiscrepancy_mono (Set.image_mono (Set.subset_insert 0 ℱ))
        (hdisc_sub subset_rfl x).1
  have htend : Tendsto (fun k : ℕ ↦
      ∫ x, empiricalSupDiscrepancy P ((w * ·) '' (S k : Set (α → ℝ))) x ∂πP)
      atTop (𝓝 (∫ x, empiricalSupDiscrepancy P ((w * ·) '' ℱ₁) x ∂πP)) :=
    tendsto_integral_of_dominated_convergence env
      (fun k ↦ (hm_sub (hS_sub k) (S k).finite_toSet.countable).aestronglyMeasurable) henv_int
      (fun k ↦ ae_of_all πP fun x ↦ by
        rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ x)]
        exact (hdisc_sub (hS_sub k) x).2)
      (ae_of_all πP fun x ↦ by simp_rw [hImg]; exact (hexh P x (hdisc_sub subset_rfl x).1).2)
  exact (mul_le_mul_of_nonneg_left hmono_ℱ (Real.sqrt_nonneg _)).trans
    (le_of_tendsto (tendsto_const_nhds.mul htend)
      (Eventually.of_forall fun k ↦ hfin_int (S k) (hS_sub k) (Finset.mem_insert_self 0 _)))

private lemma weighted_equicontinuity_arith {C₁ C₂ C₃ M₂ ε δ γ s η p_tail : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hγ : γ = (ε * δ / 4) / (24 * (C₃ / 2) * M₂ + 1))
    (hs : s = min 1 ((ε * δ / 4) / (24 * (C₁ + C₂ * (1 + M₂) + 1))))
    (hη : η = s ^ 2 / (2 * √2)) (hp_nn : 0 ≤ p_tail)
    (hp_tail : p_tail ≤ (ε * δ / 4) / (24 * C₃ / (2 * γ) + 1)) :
    24 * (2 * √2 * η * C₁ + C₂ * √(2 * √2 * η) * (1 + M₂) +
      C₃ * (γ / 2) * M₂ + C₃ / (2 * γ) * p_tail) ≤ ε * δ := by
  have hA₃ : 0 < 24 * (C₃ / 2) * M₂ + 1 := by positivity
  have hγ_pos : 0 < γ := hγ ▸ div_pos (by positivity) hA₃
  have hden : 0 < C₁ + C₂ * (1 + M₂) + 1 := by positivity
  have hs_pos : 0 < s := hs ▸ lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  have hc_tail : 0 < 24 * C₃ / (2 * γ) + 1 := by positivity
  have heq : 2 * √2 * η = s ^ 2 := by rw [hη]; field_simp [(by positivity : 0 < 2 * √2).ne']
  have hs2_le : s ^ 2 ≤ s := by
    have hs1 : s ≤ 1 := hs ▸ min_le_left _ _
    nlinarith [hs_pos.le]
  have ht1 : 24 * (2 * √2 * η * C₁ + C₂ * √(2 * √2 * η) * (1 + M₂)) ≤ ε * δ / 2 :=
    calc 24 * (2 * √2 * η * C₁ + C₂ * √(2 * √2 * η) * (1 + M₂))
        ≤ 24 * (s * C₁ + C₂ * s * (1 + M₂)) := by
          rw [heq, Real.sqrt_sq hs_pos.le]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hs2_le hC₁) le_rfl) (by positivity)
      _ = (24 * (C₁ + C₂ * (1 + M₂))) * s := by ring
      _ ≤ (24 * (C₁ + C₂ * (1 + M₂) + 1)) * ((ε * δ / 4) / (24 * (C₁ + C₂ * (1 + M₂) + 1))) :=
          mul_le_mul (by linarith) (hs ▸ min_le_right _ _) hs_pos.le (by positivity)
      _ = ε * δ / 4 := by field_simp [hden.ne']
      _ ≤ ε * δ / 2 := by linarith [mul_pos hε hδ]
  have ht2 : 24 * (C₃ * (γ / 2) * M₂) ≤ ε * δ / 4 := by
    rw [show 24 * (C₃ * (γ / 2) * M₂) = (24 * (C₃ / 2) * M₂) * γ by ring, hγ]
    calc (24 * (C₃ / 2) * M₂) * ((ε * δ / 4) / (24 * (C₃ / 2) * M₂ + 1))
        ≤ (24 * (C₃ / 2) * M₂ + 1) * ((ε * δ / 4) / (24 * (C₃ / 2) * M₂ + 1)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg (by positivity) hA₃.le)
      _ = ε * δ / 4 := by field_simp [hA₃.ne']
  have ht3 : 24 * (C₃ / (2 * γ) * p_tail) ≤ ε * δ / 4 :=
    calc 24 * (C₃ / (2 * γ) * p_tail) = (24 * C₃ / (2 * γ)) * p_tail := by ring
      _ ≤ (24 * C₃ / (2 * γ) + 1) * ((ε * δ / 4) / (24 * C₃ / (2 * γ) + 1)) :=
          mul_le_mul (by linarith) hp_tail hp_nn (by positivity)
      _ = ε * δ / 4 := by field_simp [hc_tail.ne']
  linarith

private lemma weighted_equicontinuity_tail_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ} (hℱ : HasL2PolyCovering ℱ B K p)
    {ε δ γ s η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) (hγ : 0 < γ)
    (hγ_eq : γ = (ε * δ / 4) / (24 * (dudleyC₃ B K p / 2) * (∫ a, w a ^ 2 ∂P) + 1))
    (hs_eq : s = min 1 ((ε * δ / 4) / (24 * (dudleyC₁ K p + √(p : ℝ) * (1 + ∫ a, w a ^ 2 ∂P) + 1))))
    (hη_eq : η = s ^ 2 / (2 * √2))
    (hl2 : ∀ f ∈ ℱ, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2) (n : ℕ)
    (hp_tail : (Measure.pi (fun _ : Fin (n + 1) ↦ P)).real
      {x | η ^ 2 < empiricalSupDiscrepancy P
        ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x} ≤
      (ε * δ / 4) / (24 * dudleyC₃ B K p / (2 * γ) + 1)) :
    μ.real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
      empiricalSupDiscrepancy P ((w * ·) '' ℱ) (fun k : Fin (n + 1) ↦ X k ω)} ≤ δ := by
  have hB_nn := (hasL2PolyCovering_iff.mp hℱ).1
  have hmℱ_mem := (hasL2PolyCovering_iff.mp hℱ).2.2.1
  have hbddℱ_mem := (hasL2PolyCovering_iff.mp hℱ).2.2.2.1
  have hK₀ : 1 ≤ K := (hasL2PolyCovering_iff.mp hℱ).2.1
  have hC₁ : 0 ≤ dudleyC₁ K p := by dsimp [dudleyC₁]; positivity
  have hC₃ : 0 ≤ dudleyC₃ B K p := by dsimp [dudleyC₃, dudleyC₁]; positivity
  have hM₂ : 0 ≤ ∫ a, w a ^ 2 ∂P := integral_nonneg fun a ↦ sq_nonneg (w a)
  have hint_bnd := integral_empiricalSupDiscrepancy_mul_le P hw_meas hw_sq hcount hℱ hη hγ hl2 n
  have harith := weighted_equicontinuity_arith hC₁ (Real.sqrt_nonneg _) hC₃ hM₂ hε hδ
    hγ_eq hs_eq hη_eq measureReal_nonneg hp_tail
  have hsum_int : √((n + 1 : ℕ) : ℝ) *
      ∫ x, empiricalSupDiscrepancy P ((w * ·) '' ℱ) x ∂Measure.pi (fun _ : Fin (n + 1) ↦ P) ≤
      ε * δ := hint_bnd.trans harith
  have hw_abs := integrable_abs_of_integrable_sq P hw_meas hw_sq
  have hmℱ : Measurable (fun x : Fin (n + 1) → α ↦ empiricalSupDiscrepancy P ((w * ·) '' ℱ) x) :=
    measurable_empiricalSupDiscrepancy P (hcount.image _) fun _ ⟨f, hf, hEq⟩ ↦
      hEq ▸ hw_meas.mul (hmℱ_mem f hf)
  have hℱ_int : Integrable (fun x : Fin (n + 1) → α ↦
      √((n + 1 : ℕ) : ℝ) * empiricalSupDiscrepancy P ((w * ·) '' ℱ) x)
      (Measure.pi fun _ : Fin (n + 1) ↦ P) :=
    ((((integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
        (fun k ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) k).map_eq) hw_abs).add
        (integrable_const _)).const_mul B).mono' hmℱ.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (empiricalSupDiscrepancy_nonneg P _ x)]
        exact (empiricalSupDiscrepancy_mul_le_of_bound P hw_meas (fun _ ↦ le_rfl) hw_abs hB_nn
          hmℱ_mem hbddℱ_mem x).2)).const_mul _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦
    mul_nonneg (Real.sqrt_nonneg _) (empiricalSupDiscrepancy_nonneg P _ x)) hℱ_int ε
  rw [integral_const_mul] at hmarkov
  have hmap_target : μ.real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
      empiricalSupDiscrepancy P ((w * ·) '' ℱ) (fun k : Fin (n + 1) ↦ X k ω)} =
      (Measure.pi fun _ : Fin (n + 1) ↦ P).real
        {x | ε ≤ √((n + 1 : ℕ) : ℝ) * empiricalSupDiscrepancy P ((w * ·) '' ℱ) x} := by
    have hU : MeasurableSet {x : Fin (n + 1) → α |
        ε ≤ √((n + 1 : ℕ) : ℝ) * empiricalSupDiscrepancy P ((w * ·) '' ℱ) x} :=
      measurableSet_le measurable_const (measurable_const.mul hmℱ)
    rw [Measure.real, Measure.real,
      ← map_iid_prefix_eq_pi hX hindep hmap (n + 1),
      Measure.map_apply (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ hX k) hU]; rfl
  rw [hmap_target]; exact le_of_mul_le_mul_left (hmarkov.trans hsum_int) hε

private lemma exists_weighted_equicontinuity_params
    (B K M₂ ε δ : ℝ) (p : ℕ) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ γ s η : ℝ, 0 < γ ∧ 0 < s ∧ 0 < η ∧
      (0 ≤ B → 1 ≤ K →
        γ = (ε * δ / 4) / (24 * (dudleyC₃ B K p / 2) * M₂ + 1) ∧
        s = min 1 ((ε * δ / 4) / (24 * (dudleyC₁ K p + √(p : ℝ) * (1 + M₂) + 1))) ∧
        η = s ^ 2 / (2 * √2)) := by
  let B₀ := max 0 B; let K₀ := max 1 K
  let C₁ := dudleyC₁ K₀ p; let C₂ := √(p : ℝ); let C₃ := dudleyC₃ B₀ K₀ p
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, dudleyC₁]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃, dudleyC₃, dudleyC₁]; positivity
  let A₃ := 24 * (C₃ / 2) * M₂ + 1; have hA₃ : 0 < A₃ := by dsimp [A₃]; positivity
  let γ := (ε * δ / 4) / A₃; have hγ : 0 < γ := div_pos (by positivity) hA₃
  let s := min 1 ((ε * δ / 4) / (24 * (C₁ + C₂ * (1 + M₂) + 1)))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (by positivity) (by dsimp [C₂]; positivity))
  let η := s ^ 2 / (2 * √2); have hη : 0 < η := div_pos (sq_pos_of_pos hs) (by positivity)
  refine ⟨γ, s, η, hγ, hs, hη, fun hB hK ↦ ?_⟩
  have hB₀ : B₀ = B := max_eq_right hB; have hK₀ : K₀ = K := max_eq_right hK
  refine ⟨?_, ?_, rfl⟩
  · dsimp [γ, A₃, C₃]; rw [hB₀, hK₀]
  · dsimp [s, C₁, C₂]; rw [hK₀]

private lemma weighted_equicontinuity_tail_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ} (hℱ : HasL2PolyCovering ℱ B K p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empiricalSupDiscrepancy P
      ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
      (fun k : Fin (n + 1) ↦ X k ω)) atTop (𝓝 0) :=
  ae_tendsto_empiricalSupDiscrepancy_mul_zero_of_hasL2PolyCovering hX hindep hmap
    (hw_meas.pow_const 2) hw_sq ((hcount.insert 0).image2 (hcount.insert 0) (· * ·))
    (hℱ.insert_zero.mul hℱ.insert_zero)

private lemma weighted_equicontinuity_tail_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ} (hℱ : HasL2PolyCovering ℱ B K p)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (μ {ω | η ^ 2 ≤ dist (empiricalSupDiscrepancy P
      ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
      (fun k : Fin (n + 1) ↦ X k ω)) 0}).toReal) atTop (𝓝 0) := by
  have := isProbabilityMeasure_of_map_eq (hX 0) (hmap 0)
  have hℱ₁ : HasL2PolyCovering (insert 0 ℱ) B (K + 1) p := hℱ.insert_zero
  obtain ⟨_, _, hm₁, _, _⟩ := hasL2PolyCovering_iff.mp hℱ₁
  have h𝒬_count : (Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)).Countable :=
    (hcount.insert 0).image2 (hcount.insert 0) (· * ·)
  have h𝒬_meas : ∀ g ∈ (w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ),
      Measurable g := by
    rintro _ ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩
    exact (hw_meas.pow_const 2).mul ((hm₁ f₁ hf₁).mul (hm₁ f₂ hf₂))
  have hΔ_ae := weighted_equicontinuity_tail_ae hX hindep hmap hw_meas hw_sq hcount hℱ
  have hΔ_meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ empiricalSupDiscrepancy P
      ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
      (fun k : Fin (n + 1) ↦ X k ω)) μ := fun n ↦ by
    have hm : Measurable (empiricalSupDiscrepancy P
        ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) :
        (Fin (n + 1) → α) → ℝ) :=
      measurable_empiricalSupDiscrepancy P (h𝒬_count.image _) h𝒬_meas
    have hp : Measurable (fun ω (k : Fin (n + 1)) ↦ X k ω) :=
      measurable_pi_iff.mpr fun k ↦ hX k
    exact (hm.comp hp).aestronglyMeasurable
  have hΔ_in := tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_of_tendsto_ae hΔ_meas hΔ_ae) (η ^ 2) (sq_pos_of_pos hη)
  have hres := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΔ_in
  simp only [ENNReal.toReal_zero, Function.comp_def] at hres
  exact hres

private lemma weighted_equicontinuity_tail_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) {B K : ℝ} {p : ℕ} (hℱ : HasL2PolyCovering ℱ B K p)
    {η bound : ℝ} (hη : 0 < η) (hbound : 0 < bound) :
    ∃ N : ℕ, ∀ n ≥ N, (Measure.pi (fun _ : Fin (n + 1) ↦ P)).real
      {x | η ^ 2 < empiricalSupDiscrepancy P
        ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x} ≤ bound := by
  have := isProbabilityMeasure_of_map_eq (hX 0) (hmap 0)
  have hℱ₁ : HasL2PolyCovering (insert 0 ℱ) B (K + 1) p := hℱ.insert_zero
  obtain ⟨_, _, hm₁, _, _⟩ := hasL2PolyCovering_iff.mp hℱ₁
  have h𝒬_count : (Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)).Countable :=
    (hcount.insert 0).image2 (hcount.insert 0) (· * ·)
  have h𝒬_meas : ∀ g ∈ (w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ),
      Measurable g := by
    rintro _ ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, rfl⟩
    exact (hw_meas.pow_const 2).mul ((hm₁ f₁ hf₁).mul (hm₁ f₂ hf₂))
  have hΔ_tend := weighted_equicontinuity_tail_tendsto hX hindep hmap hw_meas hw_sq hcount hℱ hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΔ_tend bound hbound
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : {ω | η ^ 2 < empiricalSupDiscrepancy P
      ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
      (fun k : Fin (n + 1) ↦ X k ω)} ⊆ {ω | η ^ 2 ≤ dist
      (empiricalSupDiscrepancy P ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
        (fun k : Fin (n + 1) ↦ X k ω)) 0} :=
    fun ω (hω : η ^ 2 < _) ↦ by
      change η ^ 2 ≤ dist _ 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalSupDiscrepancy_nonneg P _ _)]
      exact hω.le
  have hmap_real : (Measure.pi (fun _ : Fin (n + 1) ↦ P)).real
      {x | η ^ 2 < empiricalSupDiscrepancy P
        ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x} =
      μ.real {ω | η ^ 2 < empiricalSupDiscrepancy P
        ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ))
        (fun k : Fin (n + 1) ↦ X k ω)} := by
    have hU : MeasurableSet {x : Fin (n + 1) → α |
        η ^ 2 < empiricalSupDiscrepancy P
          ((w ^ 2 * ·) '' Set.image2 (· * ·) (insert 0 ℱ) (insert 0 ℱ)) x} :=
      measurableSet_lt measurable_const (measurable_empiricalSupDiscrepancy P
        (h𝒬_count.image _) h𝒬_meas)
    rw [Measure.real, Measure.real,
      ← map_iid_prefix_eq_pi hX hindep hmap (n + 1),
      Measure.map_apply (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ hX k) hU]; rfl
  have hd := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
  rw [hmap_real]
  exact (measureReal_mono hsub).trans hd.le

/-- **Pollard / Lopuhaä weighted empirical process equicontinuity** (uniform modulus form):
for any i.i.d. sequence $X : \mathbb{N} \to \Omega \to \alpha$ with common law $P$, weight
$w \in L^2(P)$, and fixed covering parameters $(B, K, p)$, given any $\varepsilon, \delta > 0$
there exists $\eta > 0$ such that every countable class $\mathcal{F}$ satisfying
`HasL2PolyCovering ℱ B K p` and $\int (w f)^2\,\mathrm{d}P \le \eta^2$ for all $f \in \mathcal{F}$
has $\mu\{\omega : \sqrt{n + 1}\,\|\hat{P}_n - P\|_{w \mathcal{F}} \ge \varepsilon\} \le \delta$
for all sufficiently large $n$. -/
theorem tendsto_measureReal_sup_weightedProcess_ge_zero_of_hasL2PolyCovering
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    (B K : ℝ) (p : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ℱ : Set (α → ℝ)}, ℱ.Countable → HasL2PolyCovering ℱ B K p →
      (∀ f ∈ ℱ, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2) →
      ∃ N : ℕ, ∀ n ≥ N,
        μ.real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
          empiricalSupDiscrepancy P ((w * ·) '' ℱ) (fun k : Fin (n + 1) ↦ X k ω)} ≤ δ := by
  have hM₂ : 0 ≤ ∫ a, w a ^ 2 ∂P := integral_nonneg fun a ↦ sq_nonneg (w a)
  obtain ⟨γ, s, η, hγ, _, hη, hparams⟩ :=
    exists_weighted_equicontinuity_params B K (∫ a, w a ^ 2 ∂P) ε δ p hM₂ hε hδ
  refine ⟨η, hη, fun {ℱ} hcount hℱ hl2 ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hemp : {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
        empiricalSupDiscrepancy P ((w * ·) '' (∅ : Set (α → ℝ))) (fun k : Fin (n + 1) ↦ X k ω)} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.image_empty, empiricalSupDiscrepancy_empty, mul_zero,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    rw [hemp, measureReal_empty]; exact hδ.le
  obtain ⟨hB_nn, hK_ge, _, _, _⟩ := hasL2PolyCovering_iff.mp hℱ
  obtain ⟨hγ_eq, hs_eq, hη_eq⟩ := hparams hB_nn hK_ge
  have hc_tail : 0 < 24 * dudleyC₃ B K p / (2 * γ) + 1 := by
    have hC₃ : 0 ≤ dudleyC₃ B K p := by dsimp [dudleyC₃, dudleyC₁]; positivity
    positivity
  obtain ⟨N, hN⟩ := weighted_equicontinuity_tail_prob hX hindep hmap hw_meas hw_sq hcount hℱ
    hη (bound := (ε * δ / 4) / (24 * dudleyC₃ B K p / (2 * γ) + 1))
    (div_pos (by positivity) hc_tail)
  exact ⟨N, fun n hn ↦ weighted_equicontinuity_tail_step hX hindep hmap hw_meas hw_sq hcount hℱ
    hε hδ hη hγ hγ_eq hs_eq hη_eq hl2 n (hN n hn)⟩

/-- Shrinking-class corollary of weighted equicontinuity: if $\mathcal{G}_m$ are countable with
uniform `HasL2PolyCovering (𝒢 m) B K p` and vanishing $L^2(P)$ weighted envelopes
$\sup_{f \in \mathcal{G}_m} \int (w f)^2\,\mathrm{d}P \to 0$, then for every $\varepsilon,
\delta > 0$ the tail probabilities of $\sqrt{n + 1}\,\|\hat{P}_n - P\|_{w \mathcal{G}_m}$
drop below $\delta$ for all sufficiently large $m$ and $n \ge N(m)$. -/
theorem tendsto_measureReal_sup_weightedProcess_ge_zero_of_tendsto_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {𝒢 : ℕ → Set (α → ℝ)} (hcount : ∀ m, (𝒢 m).Countable) {B K : ℝ} {p : ℕ}
    (hcov : ∀ m, HasL2PolyCovering (𝒢 m) B K p)
    (hl2 : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f ∈ 𝒢 m, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N,
      μ.real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
        empiricalSupDiscrepancy P ((w * ·) '' 𝒢 m) (fun k : Fin (n + 1) ↦ X k ω)} ≤ δ := by
  obtain ⟨η, hη, hU⟩ := tendsto_measureReal_sup_weightedProcess_ge_zero_of_hasL2PolyCovering
    hX hindep hmap hw_meas hw_sq B K p hε hδ
  obtain ⟨m₀, hm₀⟩ := hl2 η hη; exact ⟨m₀, fun m hm ↦ hU (hcount m) (hcov m) (hm₀ m hm)⟩

/-- **Random-parameter weighted equicontinuity**: if $g_\xi$ has vanishing $L^2(P)$ weighted
moment as $\xi \to \xi_0$, every small closed ball around $\xi_0$ admits a countable core $D_r$
with uniform `HasL2PolyCovering (g '' D_r) B K p` controlling all empirical deviations on the
ball, and $\hat{\xi}_n \to \xi_0$ in probability, then
$\sqrt{n + 1}\,|\hat{P}_n(w g_{\hat{\xi}_n}) - P(w g_{\hat{\xi}_n})| \to 0$ in probability. -/
theorem tendstoInMeasure_sqrt_weightedProcess_of_hasL2PolyCovering
    {Ω Ξ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ξ] {P : Measure α}
    [IsProbabilityMeasure P] {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = P)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_sq : Integrable (fun a ↦ w a ^ 2) P)
    {ξ₀ : Ξ} {g : Ξ → α → ℝ} {B K r₀ : ℝ} {p : ℕ} (hr₀ : 0 < r₀)
    (hg_l2 : Tendsto (fun ξ ↦ ∫ a, (w a * g ξ a) ^ 2 ∂P) (𝓝 ξ₀) (𝓝 0))
    (hball : ∀ r ∈ Set.Ioc 0 r₀, ∃ D ⊆ Metric.closedBall ξ₀ r,
      D.Countable ∧ HasL2PolyCovering (g '' D) B K p ∧
      ∀ (n : ℕ), ∀ ξ ∈ Metric.closedBall ξ₀ r, ∀ x : Fin (n + 1) → α,
        |empiricalExpectation x (w * g ξ) - ∫ a, w a * g ξ a ∂P| ≤
          empiricalSupDiscrepancy P ((w * ·) '' (g '' D)) x)
    {ξ_hat : ℕ → Ω → Ξ}
    (hξ_conv : ∀ r > 0, Tendsto (fun n ↦ μ.real {ω | r < dist (ξ_hat n ω) ξ₀}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
      |empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) (w * g (ξ_hat n ω)) -
        ∫ a, w a * g (ξ_hat n ω) a ∂P|}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_of_map_eq (hX 0) (hmap 0)
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨η, hη, hU⟩ := tendsto_measureReal_sup_weightedProcess_ge_zero_of_hasL2PolyCovering
    hX hindep hmap hw_meas hw_sq B K p hε (half_pos hδ)
  obtain ⟨r₁, hr₁, hr₁_le⟩ := Metric.tendsto_nhds_nhds.mp hg_l2 (η ^ 2) (sq_pos_of_pos hη)
  let r := min r₀ (r₁ / 2); have hr_pos : 0 < r := lt_min hr₀ (half_pos hr₁)
  obtain ⟨D, hD_sub, hD_count, hD_cov, hD_dom⟩ := hball r ⟨hr_pos, min_le_left _ _⟩
  have hl2 : ∀ f ∈ g '' D, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hd := hr₁_le ((Metric.mem_closedBall.mp (hD_sub hξ)).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun a ↦ sq_nonneg _)] at hd
    exact hd.le
  obtain ⟨N₁, hN₁⟩ := hU (hD_count.image g) hD_cov hl2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hξ_conv r hr_pos) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
      |empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) (w * g (ξ_hat n ω)) -
        ∫ a, w a * g (ξ_hat n ω) a ∂P|} ⊆
      {ω | r < dist (ξ_hat n ω) ξ₀} ∪ {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
        empiricalSupDiscrepancy P ((w * ·) '' (g '' D)) (fun k : Fin (n + 1) ↦ X k ω)} :=
    fun ω hω ↦ (lt_or_ge r (dist (ξ_hat n ω) ξ₀)).imp id fun hdist ↦ hω.trans
      (mul_le_mul_of_nonneg_left (hD_dom n (ξ_hat n ω) (Metric.mem_closedBall.mpr hdist) _)
        (Real.sqrt_nonneg _))
  have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have h2 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 ⊢
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Non-degenerate weighted equicontinuity witness on $\mathbb{R}$: under the uniform probability
measure $P = \mathrm{Leb}|_{[0, 1]}$ and unbounded weight $w = \mathrm{id}$
($0 < \int w^2\,\mathrm{d}P$), the shrinking countable half-ray indicator classes
$\mathcal{G}_m = \{\mathbf{1}_{(-\infty, q]} : q \in \mathbb{Q} \cap [0, (m+1)^{-1}]\}$ satisfy
uniform `HasL2PolyCovering`, strictly positive $L^2(P)$ weighted moments at every $m$ shrinking
to $0$, and $1/\sqrt{n+1}$-scaled equicontinuity along i.i.d. draws on $\mathbb{R}^{\mathbb{N}}$.
-/
theorem exists_nontrivial_hasL2PolyCovering_and_weightedEquicontinuity :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (w : ℝ → ℝ)
        (𝒢 : ℕ → Set (ℝ → ℝ)) (B K : ℝ) (p : ℕ),
        Measurable w ∧ Integrable (fun a ↦ w a ^ 2) P ∧ 0 < ∫ a, w a ^ 2 ∂P ∧
        (∀ m, (𝒢 m).Countable) ∧ (∀ m, HasL2PolyCovering (𝒢 m) B K p) ∧
        (∀ m, ∃ f ∈ 𝒢 m, 0 < ∫ a, (w a * f a) ^ 2 ∂P) ∧
        (∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f ∈ 𝒢 m, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2) ∧
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N,
          (Measure.infinitePi (fun _ : ℕ ↦ P)).real {ω | ε ≤ √((n + 1 : ℕ) : ℝ) *
            empiricalSupDiscrepancy P ((w * ·) '' 𝒢 m) (fun k : Fin (n + 1) ↦ ω k)} ≤ δ := by
  classical
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  let w : ℝ → ℝ := id
  let 𝒢 : ℕ → Set (ℝ → ℝ) := fun m ↦
    (fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) ''
      {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / ((m : ℝ) + 1)}
  have hw_sq : Integrable (fun a ↦ w a ^ 2) P := Integrable.of_bound
    (measurable_id.pow_const 2).aestronglyMeasurable 1 (ae_restrict_of_forall_mem
      measurableSet_Icc fun a ha ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp [w]; nlinarith [ha.1, ha.2])
  have hw_pos : 0 < ∫ a, w a ^ 2 ∂P := by
    have hlow : (1 / 8 : ℝ) ≤
        ∫ a, (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) a ∂P := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
        Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (by intro _ ha; exact ⟨by linarith [ha.1], ha.2⟩), Real.volume_Icc]
      norm_num
    refine (lt_of_lt_of_le (by norm_num) hlow).trans_le (integral_mono
      ((integrable_const (μ := P) _).indicator measurableSet_Icc) hw_sq fun a ↦ ?_)
    by_cases ha : a ∈ Set.Icc (1 / 2 : ℝ) 1 <;> simp only [ha, Set.indicator_of_mem,
      Set.indicator_of_notMem, not_false_eq_true, sq_nonneg]
    dsimp [w]; nlinarith [ha.1, ha.2]
  have htr (m : ℕ) : HasPolynomialTraceGrowth (subgraphClass (𝒢 m)) 1 1 := fun N z ↦ by
    let φ : Finset (Fin N) → Finset (Fin N) := fun t ↦
      (Finset.univ.filter fun i : Fin N ↦ (z i).2 < 0) ∪
        (t ∩ Finset.univ.filter fun i : Fin N ↦ (z i).2 < 1)
    have hsub : tupleTrace (subgraphClass (𝒢 m)) z ⊆
        (tupleTrace closedLeftHalfRays (fun i ↦ (z i).1)).image φ := fun s hs ↦ by
      obtain ⟨_, ⟨_, ⟨q, _, rfl⟩, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
      refine Finset.mem_image.mpr ⟨Finset.univ.filter fun i : Fin N ↦ (z i).1 ≤ (q : ℝ),
        mem_tupleTrace_iff.mpr ⟨Set.Iic (q : ℝ), mem_closedLeftHalfRays_iff.mpr ⟨_, rfl⟩,
          fun i ↦ by simp⟩, ?_⟩
      ext i; simp only [φ, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, hEq i, mem_subgraphSet_iff, Set.indicator_apply, mem_Iic, Pi.one_apply]
      by_cases h1 : (z i).2 < 0 <;> by_cases h2 : (z i).2 < 1 <;>
        by_cases h3 : (z i).1 ≤ (q : ℝ) <;> simp [h1, h2, h3]; linarith
    exact ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsub).trans
      Finset.card_image_le)).trans (by
        simpa using (Nat.cast_le (α := ℝ)).mpr (card_tupleTrace_closedLeftHalfRays_le N _))
  have hcov_m (m : ℕ) := (htr m).hasL2PolyCovering
    (by rintro _ ⟨q, _, rfl⟩; exact measurable_one.indicator measurableSet_Iic) zero_le_one
    (by rintro _ ⟨q, _, rfl⟩ a; by_cases h : a ∈ Set.Iic (q : ℝ) <;> simp [h]) le_rfl
  have hpos_m (m : ℕ) : ∃ f ∈ 𝒢 m, 0 < ∫ a, (w a * f a) ^ 2 ∂P := by
    let q : ℚ := ((m + 1 : ℕ) : ℚ)⁻¹
    have hq_eq : (q : ℝ) = 1 / ((m : ℝ) + 1) := by push_cast [q]; ring
    have hq_pos : 0 < (q : ℝ) := hq_eq ▸ by positivity
    have hq_le1 : (q : ℝ) ≤ 1 :=
      hq_eq ▸ div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    refine ⟨(Set.Iic (q : ℝ)).indicator 1, ⟨q, ⟨hq_pos.le, hq_eq.le⟩, rfl⟩, ?_⟩
    have hint_f : Integrable (fun a ↦ (w a * (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) a) ^ 2) P :=
      hw_sq.mono' (Measurable.pow_const
          (measurable_id.mul (measurable_one.indicator measurableSet_Iic)) 2).aestronglyMeasurable
        (ae_of_all P fun a ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases h : a ∈ Set.Iic (q : ℝ) <;> simp [w, h, sq_nonneg])
    have hlow : ((q : ℝ) / 2) ^ 3 ≤
        ∫ a, (Set.Icc ((q : ℝ) / 2) q).indicator (fun _ ↦ ((q : ℝ) / 2) ^ 2) a ∂P := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
        Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (by intro _ ha; exact ⟨by linarith [ha.1], ha.2.trans hq_le1⟩),
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      nlinarith
    refine (lt_of_lt_of_le (by positivity) hlow).trans_le (integral_mono
      ((integrable_const (μ := P) _).indicator measurableSet_Icc) hint_f fun a ↦ ?_)
    by_cases ha : a ∈ Set.Icc ((q : ℝ) / 2) q
    · have hi : a ∈ Set.Iic (q : ℝ) := ha.2
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hi, Pi.one_apply, mul_one]
      exact pow_le_pow_left₀ (by positivity) ha.1 2
    · rw [Set.indicator_of_notMem ha]; exact sq_nonneg _
  have hl2 :
      ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f ∈ 𝒢 m, ∫ a, (w a * f a) ^ 2 ∂P ≤ η ^ 2 := by
    intro η hη; obtain ⟨m₀, hm₀⟩ := exists_nat_gt (η ^ 2)⁻¹
    refine ⟨m₀, fun m hm f hf ↦ ?_⟩
    obtain ⟨q, ⟨hq_nn, hq_le⟩, rfl⟩ := hf
    have h1 : ∫ a, (w a * (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) a) ^ 2 ∂P ≤
        ∫ a, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) a ∂P := by
      refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
        ((integrable_const (μ := P) (1 : ℝ)).indicator measurableSet_Iic)
        (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ ?_)
      by_cases hq : a ∈ Set.Iic (q : ℝ) <;> simp only [w, id_eq, Set.indicator_apply, hq,
        ↓reduceIte, Pi.one_apply, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, le_refl]
      nlinarith [ha.1, ha.2]
    have h2 : ∫ a, (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ) a ∂P ≤ 1 / ((m : ℝ) + 1) := by
      rw [integral_indicator_one measurableSet_Iic, Measure.real,
        Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
      have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (q : ℝ) ⊆ Set.Icc 0 (q : ℝ) :=
        fun _ ⟨ha, hq⟩ ↦ ⟨ha.1, hq⟩
      exact ((ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub)).trans_eq (by
          rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hq_nn])).trans hq_le
    exact h1.trans (h2.trans (by
      rw [one_div, inv_le_comm₀ (by positivity) (sq_pos_of_pos hη)]
      exact hm₀.le.trans (by exact_mod_cast Nat.le_succ_of_le hm)))
  refine ⟨inferInstance, P, hP, w, 𝒢, 1, _, 4 * 1, measurable_id, hw_sq, hw_pos,
    fun m ↦ (Set.to_countable _).image _, hcov_m, hpos_m, hl2, fun hε hδ ↦
      tendsto_measureReal_sup_weightedProcess_ge_zero_of_tendsto_l2
        (fun n ↦ measurable_pi_apply n) (TauCeti.Probability.iIndepFun_eval_infinitePi _)
        (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
        measurable_id hw_sq (fun m ↦ (Set.to_countable _).image _) hcov_m hl2 hε hδ⟩

end WeightedEquicontinuity

end ProbabilityTheory
