module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Grand Lebesgue Spaces

This module defines the tail measure function $T[f](t) = \mu\{x \mid |f(x)| > t\}$ and Grand
Lebesgue Spaces $G\psi[a,b]$ on arbitrary measurable spaces $(X, \mathcal{M}, \mu)$ (including
infinite-measure spaces $\mu(X) = \infty$), together with their basic seminorm, membership,
scaling, monotonicity, and layer-cake moment properties.

## Main declarations

* `MeasureTheory.tailMeasure`: the extended-real tail measure $t \mapsto \mu\{x \mid |f(x)| > t\}$.
* `MeasureTheory.glsSupp`: the open exponent interval $(a, b) \subseteq \mathbb{R}$, parameterized
  by $a \in \mathbb{R}$ and $b \in \mathbb{R}_{\ge 0\infty}$.
* `MeasureTheory.IsGLSGenerating`: positivity and positive-infimum predicate for a generating
  function $\psi$ on $(a, b)$.
* `MeasureTheory.glsENorm`, `MeasureTheory.MemGLS`, `MeasureTheory.glsNorm`: the extended-real
  Grand Lebesgue seminorm $\sup_{p \in (a,b)} \|f\|_p / \psi(p)$, membership predicate, and
  real-valued seminorm.
* `MeasureTheory.mul_rpow_tailMeasure_le_eLpNorm_rpow`: Chebyshev–Markov tail estimate in terms of
  `eLpNorm`.
* `MeasureTheory.eLpNorm_rpow_eq_lintegral_tailMeasure`: layer-cake moment identity expressing
  $\|f\|_p^p$ as $p \int_0^\infty t^{p-1} T[f](t)\,dt$.
* `MeasureTheory.glsENorm_natural_eq_one`: unit Grand Lebesgue seminorm under the natural
  generating function $\psi_f(p) = \|f\|_p$.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section TailMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The tail measure function $T[f](t) = \mu\{x \mid |f(x)| > t\}$ taking values in
$\mathbb{R}_{\ge 0\infty}$. -/
@[expose] noncomputable def tailMeasure (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {x | t < |f x|}

lemma tailMeasure_def (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ f t = μ {x | t < |f x|} := rfl

@[simp]
lemma tailMeasure_zero (μ : Measure α) {t : ℝ} (ht : 0 ≤ t) :
    tailMeasure μ (0 : α → ℝ) t = 0 := by
  have hset : {x : α | t < |(0 : α → ℝ) x|} = ∅ := by
    ext x
    simp [not_lt.mpr ht]
  rw [tailMeasure_def, hset, measure_empty]

@[simp]
lemma tailMeasure_neg (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (-f) t = tailMeasure μ f t := by
  simp [tailMeasure_def]

@[simp]
lemma tailMeasure_abs (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (fun x ↦ |f x|) t = tailMeasure μ f t := by
  simp [tailMeasure_def]

lemma tailMeasure_antitone (μ : Measure α) (f : α → ℝ) :
    Antitone (tailMeasure μ f) := by
  intro s t hst
  exact measure_mono fun x hx ↦ lt_of_le_of_lt hst hx

lemma tailMeasure_le_univ (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ f t ≤ μ univ :=
  measure_mono (subset_univ _)

lemma tailMeasure_const_smul (μ : Measure α) {c : ℝ} (hc : c ≠ 0) (f : α → ℝ) (t : ℝ) :
    tailMeasure μ (c • f) t = tailMeasure μ f (t / |c|) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  simp only [tailMeasure_def, Pi.smul_apply, smul_eq_mul, abs_mul]
  congr 1
  ext x
  simp only [mem_ofPred_eq, div_lt_iff₀ hc_pos, mul_comm]

lemma meas_le_ae_eq_tailMeasure (μ : Measure α) (f : α → ℝ) :
    (fun t : ℝ ↦ μ {x | t ≤ |f x|}) =ᵐ[volume.restrict (Ioi 0)] tailMeasure μ f :=
  meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) (fun x ↦ |f x|)

/-- Right-continuity of the tail measure function at every real threshold $t$. -/
theorem tendsto_tailMeasure_nhdsGT (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    Tendsto (tailMeasure μ f) (𝓝[>] t) (𝓝 (tailMeasure μ f t)) := by
  have h_seq : Tendsto (fun n : ℕ ↦ tailMeasure μ f (t + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (tailMeasure μ f t)) := by
    have hunion : (⋃ n : ℕ, {x : α | t + 1 / ((n : ℝ) + 1) < |f x|}) = {x | t < |f x|} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        refine ⟨n, ?_⟩
        linarith
    have hmono : Monotone (fun n : ℕ ↦ {x : α | t + 1 / ((n : ℝ) + 1) < |f x|}) := by
      intro m n hmn x hx
      simp only [mem_ofPred_eq] at hx ⊢
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith
    rw [tailMeasure_def, ← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((tendsto_order.1 h_seq).1 a ha).exists
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hpos)] with s hs
    exact lt_of_lt_of_le hN (tailMeasure_antitone μ f hs.2.le)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_le_of_lt (tailMeasure_antitone μ f (le_of_lt hs)) ha

/-- Continuity from below as $t \to 0^+$: $T[f](t) \to \mu\{x \mid |f(x)| > 0\}$. -/
theorem tendsto_tailMeasure_zero_nhdsGT (μ : Measure α) (f : α → ℝ) :
    Tendsto (tailMeasure μ f) (𝓝[>] 0) (𝓝 (μ {x | 0 < |f x|})) := by
  simpa [tailMeasure_def] using tendsto_tailMeasure_nhdsGT μ f 0

/-- Chebyshev–Markov inequality in terms of `eLpNorm`:
$t^p T[f](t) \le \|f\|_p^p$ for $t \in \mathbb{R}$ and $p > 0$. -/
theorem mul_rpow_tailMeasure_le_eLpNorm_rpow (μ : Measure α) {f : α → ℝ}
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ENNReal.ofReal t ^ p * tailMeasure μ f t ≤ eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  calc
    ENNReal.ofReal t ^ p * tailMeasure μ f t
      ≤ ENNReal.ofReal t ^ (ENNReal.ofReal p).toReal * μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
        rw [htoReal, tailMeasure_def]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact fun h ↦ ENNReal.ofReal_le_ofReal (le_of_lt h)
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ ^ (ENNReal.ofReal p).toReal :=
        mul_meas_ge_le_pow_eLpNorm' μ hp0 hptop (ENNReal.ofReal t)
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by rw [htoReal]

/-- Layer-cake moment formula: for `AEMeasurable f μ` and $p > 0$,
$\|f\|_p^p = p \int_0^\infty t^{p-1} T[f](t)\,dt$. -/
theorem eLpNorm_rpow_eq_lintegral_tailMeasure (μ : Measure α) {f : α → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, tailMeasure μ f t * ENNReal.ofReal (t ^ (p - 1)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable, htoReal,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = (fun x ↦ ENNReal.ofReal (|f x| ^ p)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [heq]
  exact lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf.norm hp

end TailMeasure

section GrandLebesgue

variable {α : Type*} [MeasurableSpace α]

/-- The open exponent support interval $(a, b) \subseteq \mathbb{R}$, parameterized by a real
lower endpoint $a$ and an extended-real upper endpoint $b \in \mathbb{R}_{\ge 0\infty}$. -/
@[expose] def glsSupp (a : ℝ) (b : ℝ≥0∞) : Set ℝ :=
  {p : ℝ | a < p ∧ ENNReal.ofReal p < b}

@[simp]
lemma mem_glsSupp_iff {a : ℝ} {b : ℝ≥0∞} {p : ℝ} :
    p ∈ glsSupp a b ↔ a < p ∧ ENNReal.ofReal p < b := Iff.rfl

@[simp]
lemma glsSupp_top (a : ℝ) : glsSupp a ⊤ = Ioi a := by
  ext p
  simp [glsSupp]

lemma glsSupp_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    glsSupp a (ENNReal.ofReal b) = Ioo a b := by
  ext p
  simp only [mem_glsSupp_iff, mem_Ioo, and_congr_right_iff]
  intro hap
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans ha hap.le)

lemma glsSupp_nonempty {a : ℝ} {b : ℝ≥0∞} (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) :
    (glsSupp a b).Nonempty := by
  rcases eq_top_or_lt_top b with rfl | hb
  · exact ⟨a + 1, by simp⟩
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (pos_of_gt hab).ne' hb.ne
    have hab_real : a < b.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha hb.ne).mp hab
    refine ⟨(a + b.toReal) / 2, ?_⟩
    rw [mem_glsSupp_iff]
    refine ⟨by linarith, ?_⟩
    rw [← ENNReal.ofReal_toReal hb.ne, ENNReal.ofReal_lt_ofReal_iff hb_pos,
      ENNReal.toReal_ofReal hb_pos.le]
    linarith

/-- Predicate stating that $\psi : \mathbb{R} \to \mathbb{R}$ is a valid generating function on
$(a, b)$: $0 \le a$, $a < b$, $\psi(p) > 0$ on $(a, b)$, and $\inf_{p \in (a,b)} \psi(p) > 0$. -/
@[expose] def IsGLSGenerating (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  0 ≤ a ∧ ENNReal.ofReal a < b ∧ (∀ p ∈ glsSupp a b, 0 < ψ p) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p

lemma isGLSGenerating_iff {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} :
    IsGLSGenerating a b ψ ↔ 0 ≤ a ∧ ENNReal.ofReal a < b ∧ (∀ p ∈ glsSupp a b, 0 < ψ p) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p := Iff.rfl

lemma IsGLSGenerating.pos {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) {p : ℝ} (hp : p ∈ glsSupp a b) : 0 < ψ p :=
  hψ.2.2.1 p hp

lemma IsGLSGenerating.exists_pos_le {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ glsSupp a b, c ≤ ψ p :=
  hψ.2.2.2

/-- The extended-real Grand Lebesgue Space seminorm
$\|f\|_{G\psi[a,b]} = \sup_{p \in (a,b)} \|f\|_p / \psi(p)$. -/
@[expose] noncomputable def glsENorm (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (f : α → ℝ) : ℝ≥0∞ :=
  ⨆ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)

/-- Membership of a measurable function $f$ in the Grand Lebesgue Space $G\psi[a,b]$. -/
@[expose] def MemGLS (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ glsENorm μ a b ψ f < ⊤

/-- The real-valued Grand Lebesgue Space seminorm $\|f\|_{G\psi[a,b]} \in [0, \infty)$. -/
@[expose] noncomputable def glsNorm (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (f : α → ℝ) : ℝ :=
  (glsENorm μ a b ψ f).toReal

lemma glsENorm_def (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ f =
      ⨆ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) := rfl

lemma memGLS_iff {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ} :
    MemGLS μ a b ψ f ↔ AEStronglyMeasurable f μ ∧ glsENorm μ a b ψ f < ⊤ := Iff.rfl

lemma glsNorm_def (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsNorm μ a b ψ f = (glsENorm μ a b ψ f).toReal := rfl

@[simp]
lemma glsNorm_nonneg (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    0 ≤ glsNorm μ a b ψ f :=
  ENNReal.toReal_nonneg

lemma ofReal_glsNorm {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : glsENorm μ a b ψ f ≠ ⊤) :
    ENNReal.ofReal (glsNorm μ a b ψ f) = glsENorm μ a b ψ f :=
  ENNReal.ofReal_toReal hf

lemma glsENorm_le_iff {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    {C : ℝ≥0∞} :
    glsENorm μ a b ψ f ≤ C ↔
      ∀ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) ≤ C := by
  simp [glsENorm_def]

lemma eLpNorm_le_glsENorm_mul {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    {p : ℝ} (hp : p ∈ glsSupp a b) (hψp : 0 < ψ p) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ glsENorm μ a b ψ f * ENNReal.ofReal (ψ p) := by
  have hpos : ENNReal.ofReal (ψ p) ≠ 0 := (ENNReal.ofReal_pos.mpr hψp).ne'
  have htop : ENNReal.ofReal (ψ p) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.div_le_iff hpos htop]
  exact le_iSup₂ (f := fun p _ ↦ eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)) p hp

lemma MemGLS.memLp {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : MemGLS μ a b ψ f) {p : ℝ} (hp : p ∈ glsSupp a b) (hψp : 0 < ψ p) :
    MemLp f (ENNReal.ofReal p) μ :=
  lt_of_le_of_lt (eLpNorm_le_glsENorm_mul hp hψp)
    (ENNReal.mul_lt_top (memGLS_iff.mp hf).2 ENNReal.ofReal_lt_top)

lemma lpNorm_le_glsNorm_mul {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} {f : α → ℝ}
    (hf : glsENorm μ a b ψ f ≠ ⊤) {p : ℝ} (hp : p ∈ glsSupp a b) (hψp : 0 < ψ p) :
    lpNorm f (ENNReal.ofReal p) μ ≤ glsNorm μ a b ψ f * ψ p := by
  have h1 := eLpNorm_le_glsENorm_mul (μ := μ) (f := f) hp hψp
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h1
  rwa [toReal_eLpNorm, ENNReal.toReal_mul, ← glsNorm_def, ENNReal.toReal_ofReal hψp.le] at h2

@[simp]
lemma glsENorm_zero (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) :
    glsENorm μ a b ψ (0 : α → ℝ) = 0 := by
  simp [glsENorm_def]

@[simp]
lemma glsENorm_neg (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ (-f) = glsENorm μ a b ψ f := by
  simp [glsENorm_def]

lemma glsENorm_const_smul (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (c : ℝ) (f : α → ℝ) :
    glsENorm μ a b ψ (c • f) = ENNReal.ofReal |c| * glsENorm μ a b ψ f := by
  simp only [glsENorm_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, mul_div_assoc]
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [ENNReal.mul_iSup]

lemma glsNorm_const_smul (μ : Measure α) (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ)
    (c : ℝ) (f : α → ℝ) :
    glsNorm μ a b ψ (c • f) = |c| * glsNorm μ a b ψ f := by
  simp [glsNorm_def, glsENorm_const_smul, ENNReal.toReal_mul]

/-- Tail domination implies Grand Lebesgue seminorm domination for measurable functions. -/
theorem glsENorm_mono_tail {β : Type*} [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {a : ℝ} {b : ℝ≥0∞} (ha : 0 ≤ a) {ψ : ℝ → ℝ}
    {f : α → ℝ} {g : β → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (htail : ∀ t > 0, tailMeasure μ f t ≤ tailMeasure ν g t) :
    glsENorm μ a b ψ f ≤ glsENorm ν a b ψ g := by
  rw [glsENorm_le_iff]
  intro p hp
  have hp_pos : 0 < p := lt_of_le_of_lt ha hp.1
  have h_rpow : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤ eLpNorm g (ENNReal.ofReal p) ν ^ p := by
    rw [eLpNorm_rpow_eq_lintegral_tailMeasure μ hf hp_pos,
      eLpNorm_rpow_eq_lintegral_tailMeasure ν hg hp_pos]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
    exact mul_le_mul_left (htail t ht) _
  have h_eLp : eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) ν := by
    have h1 := ENNReal.rpow_le_rpow h_rpow (one_div_nonneg.mpr hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h1
  exact le_trans (ENNReal.div_le_div_right h_eLp _)
    (le_iSup₂ (f := fun q _ ↦ eLpNorm g (ENNReal.ofReal q) ν / ENNReal.ofReal (ψ q)) p hp)

/-- Under the natural generating function $\psi_f(p) = \|f\|_p$, any function with finite nonzero
$L^p$ norms on $(a, b)$ has Grand Lebesgue seminorm equal to $1$. -/
theorem glsENorm_natural_eq_one {μ : Measure α} {a : ℝ} {b : ℝ≥0∞}
    (ha : 0 ≤ a) (hab : ENNReal.ofReal a < b) {f : α → ℝ}
    (hf : ∀ p ∈ glsSupp a b, eLpNorm f (ENNReal.ofReal p) μ ≠ 0 ∧
      eLpNorm f (ENNReal.ofReal p) μ ≠ ∞) :
    glsENorm μ a b (fun p ↦ lpNorm f (ENNReal.ofReal p) μ) f = 1 := by
  have h_term : ∀ p ∈ glsSupp a b,
      eLpNorm f (ENNReal.ofReal p) μ /
        ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) μ) = 1 := by
    intro p hp
    have h0 : eLpNorm f (ENNReal.ofReal p) μ ≠ 0 := (hf p hp).1
    have htop : eLpNorm f (ENNReal.ofReal p) μ ≠ ∞ := (hf p hp).2
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal htop]
    exact ENNReal.div_self h0 htop
  apply le_antisymm
  · rw [glsENorm_le_iff]
    intro p hp
    rw [h_term p hp]
  · obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty ha hab
    calc
      (1 : ℝ≥0∞)
        = eLpNorm f (ENNReal.ofReal p₀) μ /
            ENNReal.ofReal (lpNorm f (ENNReal.ofReal p₀) μ) := (h_term p₀ hp₀).symm
      _ ≤ glsENorm μ a b (fun p ↦ lpNorm f (ENNReal.ofReal p) μ) f :=
          le_iSup₂ (f := fun p _ ↦
            eLpNorm f (ENNReal.ofReal p) μ /
              ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) μ)) p₀ hp₀

end GrandLebesgue

end MeasureTheory
