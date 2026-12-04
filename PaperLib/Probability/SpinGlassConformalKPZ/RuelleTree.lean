module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-`B` Inductive Ruelle Probability Tree and Laplace Asymptotics

Inductive `k`-level Ruelle probability cascade tree `RuelleState k B` with branching factor
`B : Fin k → ℕ`, product probability measure `ruelleMeasure k B`, leaf weights and fields,
log-partition integrability, uniform small-`t` Laplace bound, and `IteratedLim` machinery.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Iterated limits along `Fin k → ℕ` and Dominated Convergence -/

section IteratedLimits

/-- Iterated limit `lim_{b₀ → ∞} ... lim_{b_{k-1} → ∞} F(b₀, ..., b_{k-1}) = L`, where
each inner coordinate ranges over `ℕ` (`b ≥ 1`). -/
def IteratedLim : (k : ℕ) → ((Fin k → ℕ) → ℝ) → ℝ → Prop
  | 0, F, L => F Fin.elim0 = L
  | k + 1, F, L => ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 L) ∧
      ∀ b₀ : ℕ, 1 ≤ b₀ → IteratedLim k (fun bTail ↦ F (Fin.cons b₀ bTail)) (G b₀)

lemma iteratedLim_unique : ∀ {k : ℕ} {F : (Fin k → ℕ) → ℝ} {L₁ L₂ : ℝ},
    IteratedLim k F L₁ → IteratedLim k F L₂ → L₁ = L₂
  | 0, _, _, _, h1, h2 => h1.symm.trans h2
  | _ + 1, _, _, _, ⟨G1, hG1, h1⟩, ⟨G2, hG2, h2⟩ => by
    have hEq : ∀ᶠ b₀ : ℕ in atTop, G1 b₀ = G2 b₀ :=
      eventually_atTop.mpr
        ⟨1, fun b₀ hb₀ ↦ iteratedLim_unique (h1 b₀ hb₀) (h2 b₀ hb₀)⟩
    exact tendsto_nhds_unique hG1 (hG2.congr' (hEq.mono fun _ h ↦ h.symm))

lemma iteratedLim_const : ∀ (k : ℕ) (c : ℝ), IteratedLim k (fun _ ↦ c) c
  | 0, _ => rfl
  | k + 1, c => ⟨fun _ ↦ c, tendsto_const_nhds, fun _ _ ↦ iteratedLim_const k c⟩

lemma iteratedLim_congr : ∀ {k : ℕ} {F₁ F₂ : (Fin k → ℕ) → ℝ} {L : ℝ},
    (∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → F₁ b = F₂ b) →
    IteratedLim k F₁ L → IteratedLim k F₂ L
  | 0, _, _, _, heq, h1 => (heq Fin.elim0 (fun r ↦ Fin.elim0 r)).symm.trans h1
  | _ + 1, _, _, _, heq, ⟨G, hG, h1⟩ => ⟨G, hG, fun b₀ hb₀ ↦
      iteratedLim_congr (fun bTail hbTail ↦ heq (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail))
        (h1 b₀ hb₀)⟩

lemma iteratedLim_add : ∀ {k : ℕ} {F₁ F₂ : (Fin k → ℕ) → ℝ} {L₁ L₂ : ℝ},
    IteratedLim k F₁ L₁ → IteratedLim k F₂ L₂ →
    IteratedLim k (fun b ↦ F₁ b + F₂ b) (L₁ + L₂)
  | 0, _, _, _, _, h1, h2 => by simpa [IteratedLim] using congrArg₂ (· + ·) h1 h2
  | _ + 1, _, _, _, _, ⟨G1, hG1, h1⟩, ⟨G2, hG2, h2⟩ =>
      ⟨fun b₀ ↦ G1 b₀ + G2 b₀, hG1.add hG2,
        fun b₀ hb₀ ↦ iteratedLim_add (h1 b₀ hb₀) (h2 b₀ hb₀)⟩

lemma iteratedLim_sub : ∀ {k : ℕ} {F₁ F₂ : (Fin k → ℕ) → ℝ} {L₁ L₂ : ℝ},
    IteratedLim k F₁ L₁ → IteratedLim k F₂ L₂ →
    IteratedLim k (fun b ↦ F₁ b - F₂ b) (L₁ - L₂)
  | 0, _, _, _, _, h1, h2 => by simpa [IteratedLim] using congrArg₂ (· - ·) h1 h2
  | _ + 1, _, _, _, _, ⟨G1, hG1, h1⟩, ⟨G2, hG2, h2⟩ =>
      ⟨fun b₀ ↦ G1 b₀ - G2 b₀, hG1.sub hG2,
        fun b₀ hb₀ ↦ iteratedLim_sub (h1 b₀ hb₀) (h2 b₀ hb₀)⟩

lemma iteratedLim_const_mul : ∀ {k : ℕ} (c : ℝ) {F : (Fin k → ℕ) → ℝ} {L : ℝ},
    IteratedLim k F L → IteratedLim k (fun b ↦ c * F b) (c * L)
  | 0, c, _, _, h => by simpa [IteratedLim] using congrArg (c * ·) h
  | _ + 1, c, _, _, ⟨G, hG, h⟩ =>
      ⟨fun b₀ ↦ c * G b₀, hG.const_mul c,
        fun b₀ hb₀ ↦ iteratedLim_const_mul c (h b₀ hb₀)⟩

lemma iteratedLim_mul : ∀ {k : ℕ} {F₁ F₂ : (Fin k → ℕ) → ℝ} {L₁ L₂ : ℝ},
    IteratedLim k F₁ L₁ → IteratedLim k F₂ L₂ →
    IteratedLim k (fun b ↦ F₁ b * F₂ b) (L₁ * L₂)
  | 0, _, _, _, _, h1, h2 => by simpa [IteratedLim] using congrArg₂ (· * ·) h1 h2
  | _ + 1, _, _, _, _, ⟨G1, hG1, h1⟩, ⟨G2, hG2, h2⟩ =>
      ⟨fun b₀ ↦ G1 b₀ * G2 b₀, hG1.mul hG2,
        fun b₀ hb₀ ↦ iteratedLim_mul (h1 b₀ hb₀) (h2 b₀ hb₀)⟩

lemma iteratedLim_pow : ∀ {k : ℕ} (n : ℕ) {F : (Fin k → ℕ) → ℝ} {L : ℝ},
    IteratedLim k F L → IteratedLim k (fun b ↦ F b ^ n) (L ^ n)
  | 0, n, _, _, h => by simpa [IteratedLim] using congrArg (· ^ n) h
  | _ + 1, n, _, _, ⟨G, hG, h⟩ =>
      ⟨fun b₀ ↦ G b₀ ^ n, hG.pow n, fun b₀ hb₀ ↦ iteratedLim_pow n (h b₀ hb₀)⟩

lemma iteratedLim_exp : ∀ {k : ℕ} {F : (Fin k → ℕ) → ℝ} {L : ℝ},
    IteratedLim k F L → IteratedLim k (fun b ↦ Real.exp (F b)) (Real.exp L)
  | 0, _, _, h => by simpa [IteratedLim] using congrArg Real.exp h
  | _ + 1, _, _, ⟨G, hG, h⟩ =>
      ⟨fun b₀ ↦ Real.exp (G b₀), Real.continuous_exp.continuousAt.tendsto.comp hG,
        fun b₀ hb₀ ↦ iteratedLim_exp (h b₀ hb₀)⟩

lemma iteratedLim_abs_le : ∀ {k : ℕ} {F : (Fin k → ℕ) → ℝ} {L C : ℝ},
    (∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → |F b| ≤ C) → IteratedLim k F L → |L| ≤ C
  | 0, _, _, _, hC, h => h ▸ hC Fin.elim0 (fun r ↦ Fin.elim0 r)
  | _ + 1, _, _, _, hC, ⟨_, hG, h⟩ =>
      le_of_tendsto hG.abs (eventually_atTop.mpr ⟨1, fun b₀ hb₀ ↦
        iteratedLim_abs_le (fun bTail hbTail ↦ hC (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail))
          (h b₀ hb₀)⟩)

lemma iteratedLim_norm_le {k : ℕ} {F : (Fin k → ℕ) → ℝ} {L C : ℝ}
    (hC : ∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → ‖F b‖ ≤ C) (h : IteratedLim k F L) :
    ‖L‖ ≤ C := by
  simpa only [Real.norm_eq_abs] using iteratedLim_abs_le (by simpa [Real.norm_eq_abs] using hC) h

private lemma aestronglyMeasurable_of_iteratedLim {α : Type*}
    [MeasurableSpace α] {μ : Measure α} :
    ∀ {k : ℕ} {f : (Fin k → ℕ) → α → ℝ} {g : α → ℝ},
      (∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → AEStronglyMeasurable (f b) μ) →
      (∀ᵐ x ∂μ, IteratedLim k (fun b ↦ f b x) (g x)) →
      AEStronglyMeasurable g μ
  | 0, f, g, hf, hae =>
      (hf Fin.elim0 (fun r ↦ Fin.elim0 r)).congr (hae.mono fun _ hx ↦ hx)
  | k + 1, f, g, hf, hae => by
      classical
      let G : ℕ → α → ℝ := fun b₀ x ↦
        if h : IteratedLim (k + 1) (fun b ↦ f b x) (g x) then Classical.choose h b₀ else 0
      have hG_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ G (n + 1) x) atTop (𝓝 (g x)) := by
        filter_upwards [hae] with x hx
        have ht : Tendsto (fun b₀ ↦ Classical.choose hx b₀) atTop (𝓝 (g x)) :=
          (Classical.choose_spec hx).1
        have hcomp := ht.comp (tendsto_add_atTop_nat 1)
        exact hcomp.congr fun n ↦ by simp [G, hx]
      have hG_meas (b₀ : ℕ) (hb₀ : 1 ≤ b₀) : AEStronglyMeasurable (G b₀) μ := by
        refine aestronglyMeasurable_of_iteratedLim (k := k)
          (f := fun bTail x ↦ f (Fin.cons b₀ bTail) x) (g := G b₀)
          (fun bTail hbTail ↦ hf (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail)) ?_
        filter_upwards [hae] with x hx
        simpa [G, hx] using (Classical.choose_spec hx).2 b₀ hb₀
      exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hG_meas (n + 1) (by omega)) hG_lim

/-- Dominated convergence theorem for `IteratedLim`. -/
theorem iteratedLim_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {k : ℕ} {f : (Fin k → ℕ) → α → ℝ} {g bound : α → ℝ},
      (∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → AEStronglyMeasurable (f b) μ) →
      Integrable bound μ →
      (∀ b : Fin k → ℕ, (∀ r, 1 ≤ b r) → ∀ᵐ x ∂μ, ‖f b x‖ ≤ bound x) →
      (∀ᵐ x ∂μ, IteratedLim k (fun b ↦ f b x) (g x)) →
      IteratedLim k (fun b ↦ ∫ x, f b x ∂μ) (∫ x, g x ∂μ)
  | 0, f, g, _, hf, _, _, hae =>
      integral_congr_ae (hae.mono fun _ hx ↦ hx)
  | k + 1, f, g, bound, hf, hbound_int, hbound, hae => by
      classical
      let G : ℕ → α → ℝ := fun b₀ x ↦
        if h : IteratedLim (k + 1) (fun b ↦ f b x) (g x) then Classical.choose h b₀ else 0
      have hG_lim : ∀ᵐ x ∂μ, Tendsto (fun b₀ ↦ G b₀ x) atTop (𝓝 (g x)) := by
        filter_upwards [hae] with x hx
        exact (Classical.choose_spec hx).1.congr fun b₀ ↦ by simp [G, hx]
      have hG_iter (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
          ∀ᵐ x ∂μ, IteratedLim k (fun bTail ↦ f (Fin.cons b₀ bTail) x) (G b₀ x) := by
        filter_upwards [hae] with x hx
        simpa [G, hx] using (Classical.choose_spec hx).2 b₀ hb₀
      have hG_meas (b₀ : ℕ) (hb₀ : 1 ≤ b₀) : AEStronglyMeasurable (G b₀) μ :=
        aestronglyMeasurable_of_iteratedLim
          (fun bTail hbTail ↦ hf (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail))
          (hG_iter b₀ hb₀)
      have hG_bound (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
          ∀ᵐ x ∂μ, ‖G b₀ x‖ ≤ bound x := by
        have hall : ∀ᵐ x ∂μ, ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
            ‖f (Fin.cons b₀ bTail) x‖ ≤ bound x := by
          rw [ae_all_iff]; intro bTail; rw [ae_all_iff]; intro hbTail
          exact hbound (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail)
        filter_upwards [hG_iter b₀ hb₀, hall] with x hx hbx
        exact iteratedLim_norm_le hbx hx
      have hG_bound_nat : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖G (n + 1) x‖ ≤ bound x :=
        fun n ↦ hG_bound (n + 1) (by omega)
      have hG_lim_nat :
          ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ G (n + 1) x) atTop (𝓝 (g x)) :=
        hG_lim.mono fun _ hx ↦ hx.comp (tendsto_add_atTop_nat 1)
      have hdom_nat :
          Tendsto (fun n : ℕ ↦ ∫ x, G (n + 1) x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
        tendsto_integral_of_dominated_convergence bound (fun n ↦ hG_meas (n + 1) (by omega))
          hbound_int hG_bound_nat hG_lim_nat
      have hdom :
          Tendsto (fun b₀ : ℕ ↦ ∫ x, G b₀ x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
        rw [Metric.tendsto_atTop] at hdom_nat ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hdom_nat ε hε
        refine ⟨N + 1, fun b₀ hb₀ ↦ ?_⟩
        have hbn : N ≤ b₀ - 1 := by omega
        simpa [show b₀ - 1 + 1 = b₀ by omega] using hN (b₀ - 1) hbn
      refine ⟨fun b₀ ↦ ∫ x, G b₀ x ∂μ, hdom, fun b₀ hb₀ ↦ ?_⟩
      exact iteratedLim_integral_of_dominated
        (fun bTail hbTail ↦ hf (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail))
        hbound_int
        (fun bTail hbTail ↦ hbound (Fin.cons b₀ bTail) (Fin.cases hb₀ hbTail))
        (hG_iter b₀ hb₀)

/-- Simultaneous finite extraction from `IteratedLim`: given finitely many targets converging in
iterated limit, there exists `b : Fin k → ℕ` with `∀ r, M ≤ b r` achieving `< ε` error for
all indices simultaneously. -/
theorem exists_of_iteratedLim_fin_ge {ι : Type*} [Finite ι] :
    ∀ {k : ℕ} {F : ι → (Fin k → ℕ) → ℝ} {L : ι → ℝ} (M : ℕ) (_ : 1 ≤ M),
      (∀ j, IteratedLim k (F j) (L j)) → ∀ {ε : ℝ}, 0 < ε →
      ∃ b : Fin k → ℕ, (∀ r, M ≤ b r) ∧ ∀ j, |F j b - L j| < ε
  | 0, _, _, _, _, hlim, ε, hε => ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun j ↦ by
      rw [show _ = _ from hlim j, sub_self, abs_zero]; exact hε⟩
  | _ + 1, F, L, M, hM, hlim, ε, hε => by
      classical
      let G : ι → ℕ → ℝ := fun j b₀ ↦ Classical.choose (hlim j) b₀
      have hG_spec (j : ι) := Classical.choose_spec (hlim j)
      have hG_ev (j : ι) : ∀ᶠ b₀ : ℕ in atTop, |G j b₀ - L j| < ε / 2 := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hG_spec j).1 (ε / 2) (half_pos hε)
        exact eventually_atTop.mpr
          ⟨N, fun b₀ hb₀ ↦ by simpa [Real.dist_eq] using hN b₀ hb₀⟩
      have h_all : ∀ᶠ b₀ : ℕ in atTop, ∀ j : ι, |G j b₀ - L j| < ε / 2 :=
        eventually_all.mpr hG_ev
      obtain ⟨N, hN⟩ := eventually_atTop.mp h_all
      set b₀ := max N M
      have hb₀M : M ≤ b₀ := le_max_right N M
      have hb₀1 : 1 ≤ b₀ := hM.trans hb₀M
      have hb₀_err (j : ι) : |G j b₀ - L j| < ε / 2 := hN b₀ (le_max_left N M) j
      obtain ⟨bTail, hbTailM, hbTail_err⟩ :=
        exists_of_iteratedLim_fin_ge (F := fun j bTail ↦ F j (Fin.cons b₀ bTail))
          (L := fun j ↦ G j b₀) M hM (fun j ↦ (hG_spec j).2 b₀ hb₀1) (half_pos hε)
      refine ⟨Fin.cons b₀ bTail, Fin.cases hb₀M hbTailM, fun j ↦ ?_⟩
      exact (abs_sub_le (F j (Fin.cons b₀ bTail)) (G j b₀) (L j)).trans_lt
        (by linarith [hbTail_err j, hb₀_err j])

end IteratedLimits

/-! ### Finite-`B` inductive Ruelle tree state, measure, and total weight -/

section RuelleTreeDef

/-- Restriction of `volume` to `(0, 1)`, serving as the uniform Pareto sampling law. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

lemma unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure_def, Real.volume_Ioo]⟩

/-- Recursive state space of a `k`-level finite-`B` Ruelle tree. -/
abbrev RuelleState : (k : ℕ) → (Fin k → ℕ) → Type
  | 0, _ => Unit
  | k + 1, B => Fin (B 0) → ℝ × ℝ × RuelleState k (B ∘ Fin.succ)

instance instMeasurableSpaceRuelleState :
    ∀ {k : ℕ} (B : Fin k → ℕ), MeasurableSpace (RuelleState k B)
  | 0, _ => inferInstanceAs (MeasurableSpace Unit)
  | _ + 1, B =>
    @MeasurableSpace.pi _ _ fun _ ↦
      @Prod.instMeasurableSpace _ _ _
        (@Prod.instMeasurableSpace _ _ _ (instMeasurableSpaceRuelleState (B ∘ Fin.succ)))

/-- Product probability measure on `RuelleState k B` with i.i.d. `Unif(0, 1)` weights, `N(0, 1)`
Gaussian increments, and recursive subtrees. -/
noncomputable def ruelleMeasure : (k : ℕ) → (B : Fin k → ℕ) → Measure (RuelleState k B)
  | 0, _ => Measure.dirac ()
  | k + 1, B =>
    Measure.pi fun _ : Fin (B 0) ↦
      unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))

instance instIsProbabilityMeasureRuelleMeasure :
    ∀ (k : ℕ) (B : Fin k → ℕ), IsProbabilityMeasure (ruelleMeasure k B)
  | 0, _ => Measure.dirac.isProbabilityMeasure
  | k + 1, B =>
    let μ₀ :=
      unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))
    have hsub : IsProbabilityMeasure (ruelleMeasure k (B ∘ Fin.succ)) :=
      instIsProbabilityMeasureRuelleMeasure k (B ∘ Fin.succ)
    have hprod : IsProbabilityMeasure μ₀ :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        instIsProbabilityMeasureUnitIntervalMeasure
        (@Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ inferInstance hsub)
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ : Fin (B 0) ↦ μ₀) (fun _ ↦ hprod)

/-- Strict positivity condition on branching counts `B : Fin k → ℕ`. -/
def PosBranching {k : ℕ} (B : Fin k → ℕ) : Prop := ∀ r : Fin k, 1 ≤ B r

lemma posBranching_succ {k : ℕ} {B : Fin (k + 1) → ℕ} (hB : PosBranching B) :
    PosBranching (B ∘ Fin.succ) := fun r ↦ hB r.succ

/-- Strict ordering and `(0, 1)` interior membership for Ruelle weights `m : Fin k → ℝ`. -/
def StrictRuelleWeights {k : ℕ} (m : Fin k → ℝ) : Prop :=
  (∀ r : Fin k, 0 < m r ∧ m r < 1) ∧ StrictMono m

lemma strictRuelleWeights_succ {k : ℕ} {m : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) :
    StrictRuelleWeights (fun r ↦ m r.succ) :=
  ⟨fun r ↦ hm.1 r.succ, fun _ _ h ↦ hm.2 (Fin.succ_lt_succ_iff.mpr h)⟩

/-- Admissibility condition on a leaf response `G : ℝ → ℝ` with at most exponential growth and
decay constants `A, C`. -/
def AdmissibleLeaf (G : ℝ → ℝ) (A C : ℝ) : Prop :=
  Continuous G ∧ 0 ≤ C ∧
    ∀ y : ℝ, Real.exp (-A - C * |y|) ≤ G y ∧ G y ≤ Real.exp (A + C * |y|)

lemma admissibleLeaf_pos {G : ℝ → ℝ} {A C : ℝ} (hG : AdmissibleLeaf G A C) (y : ℝ) :
    0 < G y :=
  lt_of_lt_of_le (Real.exp_pos _) (hG.2.2 y).1

lemma admissibleLeaf_abs_log_le {G : ℝ → ℝ} {A C : ℝ}
    (hG : AdmissibleLeaf G A C) (y : ℝ) :
    |Real.log (G y)| ≤ |A| + C * |y| := by
  have h1 := Real.log_le_log (Real.exp_pos _) (hG.2.2 y).1
  have h2 := Real.log_le_log (admissibleLeaf_pos hG y) (hG.2.2 y).2
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨by linarith [le_abs_self A], by linarith [le_abs_self A]⟩

/-- Good event where all `Unif(0, 1)` Pareto draws lie strictly in `(0, 1)`. -/
def RuelleGood : {k : ℕ} → {B : Fin k → ℕ} → RuelleState k B → Prop
  | 0, _, _ => True
  | _ + 1, _, ω => ∀ i, (ω i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleGood (ω i).2.2

lemma ae_ruelleGood : ∀ {k : ℕ} (B : Fin k → ℕ),
    ∀ᵐ ω ∂(ruelleMeasure k B), RuelleGood ω
  | 0, _ => ae_of_all _ fun _ ↦ trivial
  | k + 1, B => by
    let μ₀ : Measure (ℝ × ℝ × RuelleState k (B ∘ Fin.succ)) :=
      unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))
    have hchild : ∀ᵐ x ∂μ₀, x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleGood x.2.2 := by
      have h1 : ∀ᵐ x ∂μ₀, x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have h2 : ∀ᵐ x ∂μ₀, RuelleGood x.2.2 :=
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood (B ∘ Fin.succ)))
      exact h1.and h2
    change ∀ᵐ ω ∂(Measure.pi fun _ : Fin (B 0) ↦ μ₀), ∀ i : Fin (B 0),
      (ω i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleGood (ω i).2.2
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) i).quasiMeasurePreserving.ae hchild

/-- Total cascade weight `Z_0(ω)` at root field `x`, increment vector `a`, and leaf function `G`.
-/
noncomputable def ruelleTreeZ :
    {k : ℕ} → (m a : Fin k → ℝ) → (B : Fin k → ℕ) →
      (G : ℝ → ℝ) → ℝ → RuelleState k B → ℝ
  | 0, _, _, _, G, x, _ => G x
  | _ + 1, m, a, B, G, x, ω =>
    ∑ i : Fin (B 0), paretoWeight (m 0) (B 0) (ω i).1 *
      ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (x + a 0 * (ω i).2.1) (ω i).2.2

lemma measurable_ruelleTreeZ_pair :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}, Continuous G →
      Measurable (fun p : ℝ × RuelleState k B ↦ ruelleTreeZ m a B G p.1 p.2)
  | 0, _, _, _, _, hG => hG.measurable.comp measurable_fst
  | _ + 1, m, a, B, _, hG => by
      dsimp only [ruelleTreeZ]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hw : Measurable (fun p : ℝ × RuelleState _ B ↦
          paretoWeight (m 0) (B 0) (p.2 i).1) :=
        ((measurable_const.mul (measurable_fst.comp ((measurable_pi_apply i).comp
          measurable_snd))).pow_const (-1 / m 0))
      have ih := measurable_ruelleTreeZ_pair
        (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) hG
      have harg : Measurable (fun p : ℝ × RuelleState _ B ↦
          (p.1 + a 0 * (p.2 i).2.1, (p.2 i).2.2)) :=
        (measurable_fst.add (measurable_const.mul
          (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp
            measurable_snd))))).prodMk
          (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
      exact hw.mul (ih.comp harg)

@[fun_prop]
lemma measurable_ruelleTreeZ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}
    (hG : Continuous G) (x : ℝ) : Measurable (ruelleTreeZ m a B G x) :=
  (measurable_ruelleTreeZ_pair m a B hG).comp (measurable_const.prodMk measurable_id)

lemma ruelleTreeZ_pos_of_good :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}, (∀ y, 0 < G y) →
      PosBranching B → ∀ (x : ℝ) {ω : RuelleState k B}, RuelleGood ω →
      0 < ruelleTreeZ m a B G x ω
  | 0, _, _, _, _, hG, _, x, _, _ => hG x
  | _ + 1, m, a, B, G, hG, hB, x, ω, hgood => by
      dsimp only [ruelleTreeZ]
      have hne : (Finset.univ : Finset (Fin (B 0))).Nonempty := by
        have := hB 0
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine Finset.sum_pos (fun i _ ↦ ?_) hne
      have hw : 0 < paretoWeight (m 0) (B 0) (ω i).1 :=
        paretoWeight_pos (hB 0) (hgood i).1.1
      have hsub := ruelleTreeZ_pos_of_good (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        (B ∘ Fin.succ) hG (posBranching_succ hB) (x + a 0 * (ω i).2.1) (hgood i).2
      exact mul_pos hw hsub

lemma ae_ruelleTreeZ_pos {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}
    (hG : ∀ y, 0 < G y) (hB : PosBranching B) (x : ℝ) :
    ∀ᵐ ω ∂(ruelleMeasure k B), 0 < ruelleTreeZ m a B G x ω :=
  (ae_ruelleGood B).mono fun _ hω ↦ ruelleTreeZ_pos_of_good m a B hG hB x hω

end RuelleTreeDef

/-! ### Gaussian exponential moment bounds and cascade limit function `cascadeExp` -/

section CascadeExp

private lemma integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |c|).add
    (integrable_exp_mul_gaussianReal (-|c|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  have h2 : Real.exp (|c| * |z|) ≤ Real.exp (|c| * z) + Real.exp (-|c| * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-|c| * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * z)]
  exact (Real.exp_le_exp.mpr h1).trans h2

private lemma integrable_abs_gaussianReal_std :
    Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  refine (integrable_exp_abs_mul_gaussianReal 1).mono'
    continuous_abs.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg z), one_mul]
  linarith [Real.add_one_le_exp |z|]

private lemma integral_exp_pos_gaussianReal (f : ℝ → ℝ)
    (hf_pos : ∀ z, 0 < f z) (hf_int : Integrable f (gaussianReal 0 1)) :
    0 < ∫ z : ℝ, f z ∂(gaussianReal 0 1) := by
  refine (integral_pos_iff_support_of_nonneg (fun z ↦ (hf_pos z).le) hf_int).mpr ?_
  have hsupp : Function.support f = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hf_pos z).ne'
  rw [hsupp]
  simp

/-- Recursive limiting cascade value `L_k(m, a, G, x) = exp(Φ_0(x))` for leaf function `G`. -/
noncomputable def cascadeExp :
    {k : ℕ} → (m a : Fin k → ℝ) → (G : ℝ → ℝ) → ℝ → ℝ
  | 0, _, _, G, x => G x
  | _ + 1, m, a, G, x =>
    (∫ z : ℝ, (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x + a 0 * z)) ^ (m 0)
      ∂(gaussianReal 0 1)) ^ (1 / m 0)

/-- Top-level exponent `(if k = 0 then 1 else m 0)`. -/
def topWeight : (k : ℕ) → (Fin k → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, m => m 0

@[simp]
lemma ruelleTreeZ_zero (m a : Fin 0 → ℝ) (B : Fin 0 → ℕ) (G : ℝ → ℝ) (x : ℝ)
    (ω : RuelleState 0 B) : ruelleTreeZ m a B G x ω = G x := rfl

@[simp]
lemma cascadeExp_zero (m a : Fin 0 → ℝ) (G : ℝ → ℝ) (x : ℝ) :
    cascadeExp m a G x = G x := rfl

@[simp]
lemma topWeight_zero (m : Fin 0 → ℝ) : topWeight 0 m = 1 := rfl

@[simp]
lemma topWeight_succ {k : ℕ} (m : Fin (k + 1) → ℝ) : topWeight (k + 1) m = m 0 := rfl

lemma topWeight_pos {k : ℕ} {m : Fin k → ℝ} (hm : StrictRuelleWeights m) :
    0 < topWeight k m :=
  match k with
  | 0 => zero_lt_one
  | _ + 1 => (hm.1 0).1

lemma topWeight_le_one {k : ℕ} {m : Fin k → ℝ} (hm : StrictRuelleWeights m) :
    topWeight k m ≤ 1 :=
  match k with
  | 0 => le_rfl
  | _ + 1 => (hm.1 0).2.le

/-- Normalization constant `τ_k(m)` in the limiting Laplace transform
`exp(-(t * cascadeExp m a G x)^{topWeight k m} * ruelleTau k m)`. -/
noncomputable def ruelleTau : (k : ℕ) → (Fin k → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, m =>
    if hk : k = 0 then Real.Gamma (1 - m 0)
    else Real.Gamma (1 - m 0 / m ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hk)⟩) *
      (ruelleTau k (fun r ↦ m r.succ)) ^
        (m 0 / m ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hk)⟩)

@[simp]
lemma ruelleTau_zero (m : Fin 0 → ℝ) : ruelleTau 0 m = 1 := rfl

lemma ruelleTau_pos : ∀ {k : ℕ} {m : Fin k → ℝ}, StrictRuelleWeights m → 0 < ruelleTau k m
  | 0, _, _ => zero_lt_one
  | k + 1, m, hm => by
    dsimp only [ruelleTau]
    split_ifs with hk
    · exact Real.Gamma_pos_of_pos (sub_pos.mpr (hm.1 0).2)
    · have h1 : m 0 < m ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hk)⟩ :=
        hm.2 (Fin.mk_lt_mk.mpr zero_lt_one)
      have hm1_pos : 0 < m ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hk)⟩ :=
        (hm.1 _).1
      have hratio : m 0 / m ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hk)⟩ < 1 :=
        (div_lt_one hm1_pos).mpr h1
      have htau := ruelleTau_pos (strictRuelleWeights_succ hm)
      exact mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hratio)) (Real.rpow_pos_of_pos htau _)

lemma ruelleTau_succ {k : ℕ} {m : Fin (k + 1) → ℝ} :
    ruelleTau (k + 1) m =
      Real.Gamma (1 - m 0 / topWeight k (fun r ↦ m r.succ)) *
        (ruelleTau k (fun r ↦ m r.succ)) ^ (m 0 / topWeight k (fun r ↦ m r.succ)) := by
  cases k with
  | zero => simp [ruelleTau, topWeight]
  | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [ruelleTau, hk, ↓reduceDIte, topWeight]
      rfl

lemma admissibleLeaf_cascadeExp :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (G : ℝ → ℝ) {A C : ℝ},
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → AdmissibleLeaf G A C →
      ∃ A' : ℝ, AdmissibleLeaf (cascadeExp m a G) A' C
  | 0, _, _, _, A, _, _, hG => ⟨A, hG⟩
  | _ + 1, m, a, G, A, C, hm, hG => by
      have hm0 : 0 < m 0 := (hm 0).1
      obtain ⟨A_sub, hG_sub⟩ := admissibleLeaf_cascadeExp
        (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (fun r ↦ hm r.succ) hG
      set φ := cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
      have hφ_pos (y : ℝ) : 0 < φ y := admissibleLeaf_pos hG_sub y
      have hupper (x z : ℝ) :
          φ (x + a 0 * z) ^ m 0 ≤
            Real.exp (m 0 * A_sub + m 0 * C * |x|) * Real.exp (m 0 * C * |a 0| * |z|) := by
        have h1 := Real.rpow_le_rpow (hφ_pos (x + a 0 * z)).le
          (hG_sub.2.2 (x + a 0 * z)).2 hm0.le
        rw [← Real.exp_mul] at h1
        have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
        have hexp : (A_sub + C * |x + a 0 * z|) * m 0 ≤
            (m 0 * A_sub + m 0 * C * |x|) + m 0 * C * |a 0| * |z| := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hG_sub.2.1) hm0.le
          linarith
        exact h1.trans ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _))
      have hint (x : ℝ) :
          Integrable (fun z : ℝ ↦ φ (x + a 0 * z) ^ m 0) (gaussianReal 0 1) := by
        refine ((integrable_exp_abs_mul_gaussianReal (m 0 * C * |a 0|)).const_mul
          (Real.exp (m 0 * A_sub + m 0 * C * |x|))).mono'
          ((hG_sub.1.comp (continuous_const.add (continuous_const.mul continuous_id))).rpow_const
            (fun z ↦ Or.inl (hφ_pos _).ne')).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hφ_pos _) _)]
        exact hupper x z
      have hcont_inner : Continuous
          (fun x : ℝ ↦ ∫ z : ℝ, φ (x + a 0 * z) ^ m 0 ∂gaussianReal 0 1) := by
        refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
        let bound : ℝ → ℝ := fun z ↦
          Real.exp (m 0 * A_sub + m 0 * C * (|x₀| + 1)) * Real.exp (m 0 * C * |a 0| * |z|)
        refine continuousAt_of_dominated (bound := bound)
          (Eventually.of_forall fun x ↦ (hint x).aestronglyMeasurable)
          ?_
          ((integrable_exp_abs_mul_gaussianReal (m 0 * C * |a 0|)).const_mul _)
          ?_
        · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
          refine ae_of_all _ fun z ↦ ?_
          have hxb : |x| ≤ |x₀| + 1 := by
            have h1 : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
            linarith [abs_sub_abs_le_abs_sub x x₀]
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hφ_pos _) _)]
          refine (hupper x z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le)
          have hmC : 0 ≤ m 0 * C := mul_nonneg hm0.le hG_sub.2.1
          linarith [mul_le_mul_of_nonneg_left hxb hmC]
        · filter_upwards with z
          exact ((hG_sub.1.comp (continuous_id.add continuous_const)).rpow_const
            fun x ↦ Or.inl (hφ_pos _).ne').continuousAt
      have hinner_pos (x : ℝ) : 0 < ∫ z : ℝ, φ (x + a 0 * z) ^ m 0 ∂gaussianReal 0 1 :=
        integral_exp_pos_gaussianReal _
          (fun z ↦ Real.rpow_pos_of_pos (hφ_pos _) _) (hint x)
      have hcont : Continuous (cascadeExp m a G) :=
        hcont_inner.rpow_const fun x ↦ Or.inl (hinner_pos x).ne'
      set I_up := ∫ z : ℝ, Real.exp (m 0 * C * |a 0| * |z|) ∂gaussianReal 0 1
      set I_lo := ∫ z : ℝ, Real.exp (-(m 0 * C * |a 0|) * |z|) ∂gaussianReal 0 1
      have hIup_pos : 0 < I_up := integral_exp_pos_gaussianReal _
        (fun _ ↦ Real.exp_pos _) (integrable_exp_abs_mul_gaussianReal _)
      have hIlo_pos : 0 < I_lo := integral_exp_pos_gaussianReal _
        (fun _ ↦ Real.exp_pos _) (integrable_exp_abs_mul_gaussianReal _)
      refine ⟨max (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0), hcont, hG_sub.2.1,
        fun x ↦ ⟨?_, ?_⟩⟩
      · have hlow (z : ℝ) : Real.exp (-m 0 * A_sub - m 0 * C * |x|) *
            Real.exp (-(m 0 * C * |a 0|) * |z|) ≤ φ (x + a 0 * z) ^ m 0 := by
          have h1 := Real.rpow_le_rpow (Real.exp_pos _).le (hG_sub.2.2 (x + a 0 * z)).1 hm0.le
          rw [← Real.exp_mul] at h1
          have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          have hexp : (-m 0 * A_sub - m 0 * C * |x|) + (-(m 0 * C * |a 0|) * |z|) ≤
              (-A_sub - C * |x + a 0 * z|) * m 0 := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hG_sub.2.1) hm0.le
            linarith
          exact ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr hexp)).trans h1
        have hint_lo :=
          integral_mono ((integrable_exp_abs_mul_gaussianReal _).const_mul _) (hint x) hlow
        rw [integral_const_mul] at hint_lo
        have hr := Real.rpow_le_rpow (mul_pos (Real.exp_pos _) hIlo_pos).le hint_lo
          (one_div_nonneg.mpr hm0.le)
        refine le_trans ?_ hr
        rw [Real.mul_rpow (Real.exp_pos _).le hIlo_pos.le, ← Real.exp_mul]
        conv_rhs => rw [← Real.exp_log hIlo_pos, ← Real.exp_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (-m 0 * A_sub - m 0 * C * |x|) * (1 / m 0) + Real.log I_lo * (1 / m 0) =
            -(A_sub - Real.log I_lo / m 0) - C * |x| := by
          field_simp [hm0.ne']; ring
        rw [h1]
        linarith [le_max_right (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0)]
      · have hint_hi :=
          integral_mono (hint x) ((integrable_exp_abs_mul_gaussianReal _).const_mul _) (hupper x)
        rw [integral_const_mul] at hint_hi
        have hr := Real.rpow_le_rpow (hinner_pos x).le hint_hi (one_div_nonneg.mpr hm0.le)
        refine hr.trans ?_
        rw [Real.mul_rpow (Real.exp_pos _).le hIup_pos.le, ← Real.exp_mul]
        conv_lhs => rw [← Real.exp_log hIup_pos, ← Real.exp_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (m 0 * A_sub + m 0 * C * |x|) * (1 / m 0) + Real.log I_up * (1 / m 0) =
            (A_sub + Real.log I_up / m 0) + C * |x| := by
          field_simp [hm0.ne']; ring
        rw [h1]
        linarith [le_max_left (A_sub + Real.log I_up / m 0) (A_sub - Real.log I_lo / m 0)]

end CascadeExp

/-! ### Log-partition integrability for fixed `B` -/

section LogIntegrable

private lemma abs_log_finset_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    |Real.log (∑ i ∈ s, f i)| ≤ Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)| := by
  have ⟨i₀, hi₀⟩ := hs
  have hsum_pos : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have hlo : -|Real.log (f i₀)| ≤ Real.log (∑ i ∈ s, f i) := by
    have h1 := Real.log_le_log (hf i₀ hi₀)
      (Finset.single_le_sum (fun i hi ↦ (hf i hi).le) hi₀)
    linarith [neg_abs_le (Real.log (f i₀))]
  have hlo' : -(Real.log (s.card : ℝ) + ∑ i ∈ s, |Real.log (f i)|) ≤
      Real.log (∑ i ∈ s, f i) := by
    have hc : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hs.card_pos)
    have hsi : |Real.log (f i₀)| ≤ ∑ i ∈ s, |Real.log (f i)| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi₀
    linarith
  set M := ∑ i ∈ s, |Real.log (f i)|
  have hhi_sum : ∑ i ∈ s, f i ≤ (s.card : ℝ) * Real.exp M := by
    calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, Real.exp M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← Real.exp_log (hf i hi)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.log (f j))) hi))
      _ = (s.card : ℝ) * Real.exp M := by simp
  have hhi := Real.log_le_log hsum_pos hhi_sum
  rw [Real.log_mul (Nat.cast_pos.mpr hs.card_pos).ne' (Real.exp_ne_zero _), Real.log_exp] at hhi
  exact abs_le.mpr ⟨hlo', hhi⟩

private lemma integrable_log_unitInterval :
    Integrable (fun u : ℝ ↦ Real.log u) unitIntervalMeasure := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.log u) (Set.Ioc 0 1) volume := by
    simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)
  exact h1.mono_set Set.Ioo_subset_Ioc_self

private lemma integrable_abs_log_paretoWeight (α : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    Integrable (fun u : ℝ ↦ |Real.log (paretoWeight α B u)|) unitIntervalMeasure := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hcont : Integrable (fun u : ℝ ↦ |-1 / α * Real.log (B : ℝ) + -1 / α * Real.log u|)
      unitIntervalMeasure :=
    ((integrable_const _).add (integrable_log_unitInterval.const_mul _)).abs
  refine hcont.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  simp only [paretoWeight_def]
  rw [Real.log_rpow (mul_pos hBp hu.1), Real.log_mul hBp.ne' hu.1.ne', mul_add]

private def ruelleLogSlope : ∀ {k : ℕ}, (Fin k → ℕ) → ℝ → ℝ
  | 0, _, C => C
  | _ + 1, B, C => (B 0 : ℝ) * ruelleLogSlope (B ∘ Fin.succ) C

private lemma ruelleLogSlope_nonneg :
    ∀ {k : ℕ} (B : Fin k → ℕ) {C : ℝ}, 0 ≤ C → 0 ≤ ruelleLogSlope B C
  | 0, _, _, hC => hC
  | _ + 1, B, _, hC => mul_nonneg (Nat.cast_nonneg _) (ruelleLogSlope_nonneg (B ∘ Fin.succ) hC)

private noncomputable def ruelleLogBound :
    {k : ℕ} → (m a : Fin k → ℝ) → (B : Fin k → ℕ) →
      ℝ → ℝ → RuelleState k B → ℝ
  | 0, _, _, _, A, _, _ => |A|
  | _ + 1, m, a, B, A, C, ω =>
      Real.log (B 0 : ℝ) + ∑ i : Fin (B 0),
        (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
          ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |(ω i).2.1| +
          ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C (ω i).2.2)

lemma integrable_const_ruelle {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    Integrable (fun _ : RuelleState k B ↦ c) (ruelleMeasure k B) :=
  integrable_const c

lemma integral_one_sub_ruelle {k : ℕ} (B : Fin k → ℕ) (f : RuelleState k B → ℝ)
    (hf : Integrable f (ruelleMeasure k B)) :
    ∫ ω, (1 - f ω) ∂ruelleMeasure k B = 1 - ∫ ω, f ω ∂ruelleMeasure k B := by
  rw [integral_sub (integrable_const (1 : ℝ)) hf, integral_const, probReal_univ, one_smul]

private lemma integrable_ruelleLogBound :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) (A : ℝ) {C : ℝ},
      0 ≤ C → PosBranching B → Integrable (ruelleLogBound m a B A C) (ruelleMeasure k B)
  | 0, _, _, B, A, _, _, _ => integrable_const_ruelle B |A|
  | k + 1, m, a, B, A, C, hC, hB => by
      let μ₀ : Measure (ℝ × ℝ × RuelleState k (B ∘ Fin.succ)) :=
        unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))
      have h1 : Integrable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
          |Real.log (paretoWeight (m 0) (B 0) p.1)|) μ₀ :=
        (integrable_abs_log_paretoWeight (m 0) (hB 0)).comp_fst _
      have h2 : Integrable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
          ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |p.2.1|) μ₀ :=
        ((integrable_abs_gaussianReal_std.const_mul _).comp_fst _).comp_snd _
      have h3 : Integrable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
          ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ)
            (B ∘ Fin.succ) A C p.2.2) μ₀ :=
        ((integrable_ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (B ∘ Fin.succ) A hC (posBranching_succ hB)).comp_snd _).comp_snd _
      have hchild : Integrable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
          |Real.log (paretoWeight (m 0) (B 0) p.1)| +
            ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |p.2.1| +
            ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ)
              (B ∘ Fin.succ) A C p.2.2) μ₀ :=
        (h1.add h2).add h3
      dsimp only [ruelleLogBound, ruelleMeasure]
      refine (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦ ?_)
      exact integrable_comp_eval (μ := fun _ : Fin (B 0) ↦ μ₀) hchild

private lemma abs_log_ruelleTreeZ_le :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ} {A C : ℝ},
      AdmissibleLeaf G A C → PosBranching B →
      ∀ (x : ℝ) {ω : RuelleState k B}, RuelleGood ω →
        |Real.log (ruelleTreeZ m a B G x ω)| ≤
          ruelleLogSlope B C * |x| + ruelleLogBound m a B A C ω
  | 0, _, _, _, _, _, _, hG, _, x, _, _ => by
      simpa [ruelleTreeZ, ruelleLogSlope, ruelleLogBound, add_comm] using
        admissibleLeaf_abs_log_le hG x
  | _ + 1, m, a, B, G, A, C, hG, hB, x, ω, hgood => by
      have hB0 : 0 < B 0 := hB 0
      have hne : (Finset.univ : Finset (Fin (B 0))).Nonempty :=
        ⟨⟨0, hB0⟩, Finset.mem_univ _⟩
      have hterm_pos (i : Fin (B 0)) (_ : i ∈ (Finset.univ : Finset (Fin (B 0)))) :
          0 < paretoWeight (m 0) (B 0) (ω i).1 *
            ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (x + a 0 * (ω i).2.1) (ω i).2.2 :=
        mul_pos (paretoWeight_pos (hB 0) (hgood i).1.1)
          (ruelleTreeZ_pos_of_good _ _ _ (admissibleLeaf_pos hG) (posBranching_succ hB) _
            (hgood i).2)
      have hlog := abs_log_finset_sum_le Finset.univ hne hterm_pos
      simp only [Finset.card_univ, Fintype.card_fin] at hlog
      have ih_sum : ∑ i : Fin (B 0), |Real.log (paretoWeight (m 0) (B 0) (ω i).1 *
          ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
            (x + a 0 * (ω i).2.1) (ω i).2.2)| ≤
          ruelleLogSlope B C * |x| + ∑ i : Fin (B 0),
            (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
              ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |(ω i).2.1| +
              ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                (ω i).2.2) := by
        have hstep (i : Fin (B 0)) :
            |Real.log (paretoWeight (m 0) (B 0) (ω i).1 *
              ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
                (x + a 0 * (ω i).2.1) (ω i).2.2)| ≤
              ruelleLogSlope (B ∘ Fin.succ) C * |x| +
              (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
                ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |(ω i).2.1| +
                ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                  (ω i).2.2) := by
          have hwpos := paretoWeight_pos (α := m 0) (hB 0) (hgood i).1.1
          have hzpos := ruelleTreeZ_pos_of_good (fun r ↦ m r.succ) (fun r ↦ a r.succ)
            (B ∘ Fin.succ) (admissibleLeaf_pos hG) (posBranching_succ hB)
            (x + a 0 * (ω i).2.1) (hgood i).2
          rw [Real.log_mul hwpos.ne' hzpos.ne']
          have hsub := abs_log_ruelleTreeZ_le (fun r ↦ m r.succ) (fun r ↦ a r.succ)
            (B ∘ Fin.succ) hG (posBranching_succ hB) (x + a 0 * (ω i).2.1) (hgood i).2
          have htri : |x + a 0 * (ω i).2.1| ≤ |x| + |a 0| * |(ω i).2.1| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          have hmul :=
            mul_le_mul_of_nonneg_left htri (ruelleLogSlope_nonneg (B ∘ Fin.succ) hG.2.1)
          linarith [abs_add_le (Real.log (paretoWeight (m 0) (B 0) (ω i).1))
            (Real.log (ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (x + a 0 * (ω i).2.1) (ω i).2.2))]
        calc ∑ i : Fin (B 0), _ ≤ ∑ i : Fin (B 0),
              (ruelleLogSlope (B ∘ Fin.succ) C * |x| +
                (|Real.log (paretoWeight (m 0) (B 0) (ω i).1)| +
                  ruelleLogSlope (B ∘ Fin.succ) C * |a 0| * |(ω i).2.1| +
                  ruelleLogBound (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) A C
                    (ω i).2.2)) := Finset.sum_le_sum fun i _ ↦ hstep i
          _ = ruelleLogSlope B C * |x| + ∑ i : Fin (B 0), _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc]
              change ↑(B 0) * ruelleLogSlope (B ∘ Fin.succ) C * |x| + _ = _
              rfl
      dsimp only [ruelleTreeZ, ruelleLogBound]
      linarith

/-- For fixed branching `B` (`PosBranching B`) and admissible leaf function `G`,
`ω ↦ Real.log (ruelleTreeZ m a B G x ω)` is integrable under `ruelleMeasure k B`. -/
theorem integrable_log_ruelleTreeZ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ)
    {G : ℝ → ℝ} {A C : ℝ} (hG : AdmissibleLeaf G A C) (hB : PosBranching B) (x : ℝ) :
    Integrable (fun ω ↦ Real.log (ruelleTreeZ m a B G x ω)) (ruelleMeasure k B) := by
  have hmeas : Measurable (fun ω ↦ Real.log (ruelleTreeZ m a B G x ω)) :=
    Real.measurable_log.comp (measurable_ruelleTreeZ m a B hG.1 x)
  have hdom := (integrable_const (ruelleLogSlope B C * |x|)).add
    (integrable_ruelleLogBound m a B A hG.2.1 hB)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ruelleGood B] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_log_ruelleTreeZ_le m a B hG hB x hω

end LogIntegrable

/-! ### Uniform small-`t` bound for `𝔼[1 - exp(-t * ruelleTreeZ)]` -/

section LaplaceAsymptotics

lemma one_sub_pow_le_mul_of_mem_Icc :
    ∀ (n : ℕ) {p : ℝ}, p ∈ Set.Icc 0 1 → 1 - (1 - p) ^ n ≤ (n : ℝ) * p
  | 0, _, _ => by simp
  | n + 1, p, hp => by
      have ih := one_sub_pow_le_mul_of_mem_Icc n hp
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      have h1ple : (1 - p) ^ n ≤ 1 := pow_le_one₀ h1p (sub_le_self 1 hp.1)
      have hp_mul : (1 - p) ^ n * p ≤ p := mul_le_of_le_one_left hp.1 h1ple
      push_cast
      linarith [show 1 - (1 - p) ^ (n + 1) = (1 - (1 - p) ^ n) + (1 - p) ^ n * p by ring]

lemma integrable_ruelle_exp_neg {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ)
    {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y) (hB : PosBranching B)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-t * ruelleTreeZ m a B G x ω)) (ruelleMeasure k B) := by
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_ruelleTreeZ m a B hG_cont x)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_ruelleTreeZ_pos m a B hG_pos hB x] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma integrable_ruelle_exp_neg_child {k : ℕ} (m a : Fin (k + 1) → ℝ)
    (B : Fin (k + 1) → ℕ) {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y)
    (hB : PosBranching B) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
          ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
            (x + a 0 * p.2.1) p.2.2))
      (unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))) := by
  let μ₀ := unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))
  have hsub := measurable_ruelleTreeZ_pair (fun r ↦ m r.succ) (fun r ↦ a r.succ)
    (B ∘ Fin.succ) hG_cont
  have hw : Measurable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
      paretoWeight (m 0) (B 0) p.1) :=
    (measurable_const.mul measurable_fst).pow_const (-1 / m 0)
  have harg : Measurable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
      (x + a 0 * p.2.1, p.2.2)) :=
    (measurable_const.add (measurable_const.mul (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hmeas : Measurable (fun p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ) ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
        ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (x + a 0 * p.2.1) p.2.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul hw).mul (hsub.comp harg))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have h2 : ∀ᵐ p ∂μ₀, RuelleGood p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood (B ∘ Fin.succ)))
  filter_upwards [h1, h2] with p hp1 hp2
  have hw_pos : 0 < paretoWeight (m 0) (B 0) p.1 := paretoWeight_pos (hB 0) hp1.1
  have hz_pos : 0 < ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
      (x + a 0 * p.2.1) p.2.2 :=
    ruelleTreeZ_pos_of_good _ _ _ hG_pos (posBranching_succ hB) _ hp2
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [mul_pos hw_pos hz_pos]

lemma ruelle_exp_neg_succ_prod_eq {k : ℕ} (m a : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ)
    (G : ℝ → ℝ) (x t : ℝ) :
    (∫ ω : RuelleState (k + 1) B, Real.exp (-t * ruelleTreeZ m a B G x ω)
        ∂ruelleMeasure (k + 1) B) =
      (∫ p : ℝ × ℝ × RuelleState k (B ∘ Fin.succ),
          Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
            ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (x + a 0 * p.2.1) p.2.2)
          ∂(unitIntervalMeasure.prod
            ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ))))) ^ (B 0) := by
  let μ₀ : Measure (ℝ × ℝ × RuelleState k (B ∘ Fin.succ)) :=
    unitIntervalMeasure.prod ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ)))
  let f : (ℝ × ℝ × RuelleState k (B ∘ Fin.succ)) → ℝ := fun p ↦
    Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
      ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (x + a 0 * p.2.1) p.2.2)
  have hrew : (fun ω : RuelleState (k + 1) B ↦ Real.exp (-t * ruelleTreeZ m a B G x ω)) =
      fun ω ↦ ∏ i : Fin (B 0), f (ω i) := by
    ext ω
    dsimp only [ruelleTreeZ, f]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hrew]
  change ∫ ω : Fin (B 0) → ℝ × ℝ × RuelleState k (B ∘ Fin.succ), ∏ i, f (ω i)
      ∂(Measure.pi fun _ : Fin (B 0) ↦ μ₀) = (∫ p, f p ∂μ₀) ^ (B 0)
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_ : Fin (B 0)) ↦ f)]
  simp

lemma ruelle_exp_neg_succ_eq {k : ℕ} (m a : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ)
    {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y) (hB : PosBranching B)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω : RuelleState (k + 1) B, Real.exp (-t * ruelleTreeZ m a B G x ω)
        ∂ruelleMeasure (k + 1) B) =
      (∫ u : ℝ, ∫ z : ℝ, ∫ ω' : RuelleState k (B ∘ Fin.succ),
          Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (x + a 0 * z) ω')
          ∂ruelleMeasure k (B ∘ Fin.succ) ∂gaussianReal 0 1
          ∂unitIntervalMeasure) ^ (B 0) := by
  rw [ruelle_exp_neg_succ_prod_eq]
  congr 1
  have hf_int := integrable_ruelle_exp_neg_child m a B hG_cont hG_pos hB x ht
  rw [integral_prod _ hf_int]
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have hw_pos : 0 < paretoWeight (m 0) (B 0) u := paretoWeight_pos (hB 0) hu.1
  have hsub := measurable_ruelleTreeZ_pair (fun r ↦ m r.succ) (fun r ↦ a r.succ)
    (B ∘ Fin.succ) hG_cont
  have harg : Measurable (fun p : ℝ × RuelleState k (B ∘ Fin.succ) ↦ (x + a 0 * p.1, p.2)) :=
    (measurable_const.add (measurable_const.mul measurable_fst)).prodMk measurable_snd
  have hu_meas : Measurable (fun p : ℝ × RuelleState k (B ∘ Fin.succ) ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (x + a 0 * p.1) p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul (hsub.comp harg))
  have hu_int : Integrable (fun p : ℝ × RuelleState k (B ∘ Fin.succ) ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (x + a 0 * p.1) p.2))
      ((gaussianReal 0 1).prod (ruelleMeasure k (B ∘ Fin.succ))) := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
      ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood (B ∘ Fin.succ))).mono
        fun p hp ↦ ?_)
    have hz := ruelleTreeZ_pos_of_good (fun r ↦ m r.succ) (fun r ↦ a r.succ)
      (B ∘ Fin.succ) hG_pos (posBranching_succ hB) (x + a 0 * p.1) hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hw_pos hz]
  exact integral_prod _ hu_int

/-- Uniform small-`t` upper bound on `𝔼[1 - exp(-t * ruelleTreeZ)]` across all branching
vectors `B` (`PosBranching B`). -/
theorem ruelle_one_sub_exp_le :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C →
      ∃ D₀ ≥ 0, ∀ (B : Fin k → ℕ), PosBranching B →
        ∀ (x : ℝ) {t : ℝ}, 0 ≤ t →
        ∫ ω : RuelleState k B, (1 - Real.exp (-t * ruelleTreeZ m a B G x ω))
          ∂ruelleMeasure k B ≤
          D₀ * Real.exp (C * |x|) * t ^ topWeight k m
  | 0, _, _, G, A, C, _, hG =>
      ⟨Real.exp A, (Real.exp_pos _).le, fun _ _ x t ht ↦ by
        simp only [ruelleMeasure, ruelleTreeZ, topWeight, Real.rpow_one]
        rw [integral_dirac _ (0 : RuelleState 0 _)]
        have h1 : 1 - Real.exp (-t * G x) ≤ t * G x := by
          linarith [Real.add_one_le_exp (-t * G x)]
        have h2 : t * G x ≤ Real.exp A * Real.exp (C * |x|) * t := by
          have hg := (hG.2.2 x).2
          rw [Real.exp_add] at hg
          nlinarith [Real.exp_pos A, Real.exp_pos (C * |x|)]
        exact h1.trans h2⟩
  | k + 1, m, a, G, A, C, hm, hG => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      obtain ⟨D_sub, hD_sub_nn, hsub⟩ := ruelle_one_sub_exp_le m' a' hm' hG
      have hm0 : 0 < m 0 := (hm.1 0).1
      have hm0_lt_one : m 0 < 1 := (hm.1 0).2
      have hm0_lt_top : m 0 < topWeight k m' := by
        cases k with
        | zero => simpa [topWeight] using hm0_lt_one
        | succ k' => exact hm.2 (Fin.succ_pos 0)
      set C_pow := (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0)
      have hC_pow_nn : 0 ≤ C_pow := by
        have hp := paretoPowConst_pos hm0 hm0_lt_one
        have hd : 0 < topWeight k m' - m 0 := sub_pos.mpr hm0_lt_top
        positivity
      set I_z := ∫ z : ℝ, Real.exp (C * |a 0| * |z|) ∂(gaussianReal 0 1)
      have hIz_nn : 0 ≤ I_z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      refine ⟨Real.Gamma (1 - m 0) * C_pow * I_z,
        mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le hC_pow_nn)
          hIz_nn, fun B hB x t ht ↦ ?_⟩
      let B' := B ∘ Fin.succ
      have hB' : PosBranching B' := posBranching_succ hB
      have hrpow_bound (y : ℝ) :
          Integrable (fun ω' ↦ ruelleTreeZ m' a' B' G y ω' ^ m 0) (ruelleMeasure k B') ∧
            ∫ ω', ruelleTreeZ m' a' B' G y ω' ^ m 0 ∂ruelleMeasure k B' ≤
              C_pow * Real.exp (C * |y|) := by
        let μ₁ := ruelleMeasure k B'
        let μ₂ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
        let F : RuelleState k B' × ℝ → ℝ := fun q ↦
          q.2 ^ (-m 0 - 1) * (1 - Real.exp (-q.2 * ruelleTreeZ m' a' B' G y q.1))
        have hF_meas : Measurable F :=
          (measurable_snd.pow_const (-m 0 - 1)).mul
            (measurable_const.sub (Real.measurable_exp.comp
              ((measurable_snd.neg).mul ((measurable_ruelleTreeZ m' a' B' hG.1 y).comp
                measurable_fst))))
        have h1_ioc : IntegrableOn (fun s : ℝ ↦ (D_sub * Real.exp (C * |y|)) *
            s ^ (topWeight k m' - m 0 - 1)) (Set.Ioc 0 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < topWeight k m' - m 0 - 1)).1.const_mul _
        have h2_ioi : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
          · intro hs; exact (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ h)
          · rintro (⟨hs, _⟩ | hs)
            · exact hs
            · linarith
        have hint_ioc : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioc 0 1) volume :=
          h1_ioc.congr_fun (fun s hs ↦ by dsimp only; simp [hs.2]) measurableSet_Ioc
        have hint_ioi : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
          h2_ioi.congr_fun (fun s hs ↦ by dsimp only; simp [not_le.mpr hs]) measurableSet_Ioi
        have hbound_int : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioi (0 : ℝ)) volume := by
          rw [hsplit]
          exact hint_ioc.union hint_ioi
        have hbound_val : ∫ s in Set.Ioi (0 : ℝ),
            (if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
             else s ^ (-m 0 - 1)) =
            D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) + 1 / m 0 := by
          have hI1 : ∫ s in Set.Ioc (0 : ℝ) 1,
              (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1) =
              D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
              _root_.integral_rpow (Or.inl (by linarith))]
            have hne : topWeight k m' - m 0 ≠ 0 := (sub_pos.mpr hm0_lt_top).ne'
            have hex : topWeight k m' - m 0 - 1 + 1 = topWeight k m' - m 0 := by ring
            rw [hex, Real.one_rpow, Real.zero_rpow hne]; ring
          have hI2 : ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) = 1 / m 0 := by
            have := integral_Ioi_rpow_of_lt (a := -m 0 - 1) (c := 1) (by linarith) zero_lt_one
            rw [this, Real.one_rpow]
            have hne : m 0 ≠ 0 := hm0.ne'
            field_simp [hne]; ring
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
            Set.disjoint_left.mpr fun s hs1 hs2 ↦ by linarith [hs1.2, Set.mem_Ioi.mp hs2]
          have hc1 : ∫ s in Set.Ioc (0 : ℝ) 1,
              (if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
               else s ^ (-m 0 - 1)) =
              ∫ s in Set.Ioc (0 : ℝ) 1,
                (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1) :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
          have hc2 : ∫ s in Set.Ioi (1 : ℝ),
              (if s ≤ 1 then (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
               else s ^ (-m 0 - 1)) =
              ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) :=
            setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp [not_le.mpr hs]
          rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
            hc1, hc2, hI1, hI2]
        have hF_lint : ∫⁻ q, ‖F q‖ₑ ∂(μ₁.prod μ₂) < ⊤ := by
          rw [lintegral_prod_symm (fun q ↦ ‖F q‖ₑ) hF_meas.eNorm.aemeasurable]
          have hinner_le : ∀ s ∈ Set.Ioi (0 : ℝ),
              ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ≤ ENNReal.ofReal (if s ≤ 1 then
                (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
                else s ^ (-m 0 - 1)) := by
            intro s hs
            have hs0 : 0 < s := hs
            have hs_int : Integrable (fun ω' ↦ F (ω', s)) μ₁ :=
              ((integrable_const (1 : ℝ)).sub (integrable_ruelle_exp_neg m' a' B' hG.1
                (admissibleLeaf_pos hG) hB' y hs0.le)).const_mul (s ^ (-m 0 - 1))
            have hae_nn : ∀ᵐ ω' ∂μ₁, 0 ≤ F (ω', s) :=
              (ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB' y).mono fun ω' hω' ↦ by
                refine mul_nonneg (Real.rpow_nonneg hs0.le _) ?_
                have hneg : -s * ruelleTreeZ m' a' B' G y ω' ≤ 0 := by nlinarith
                linarith [Real.exp_le_one_iff.mpr hneg]
            have heq : ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ =
                ENNReal.ofReal (∫ ω', F (ω', s) ∂μ₁) := by
              calc ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁
                  = ∫⁻ ω', ENNReal.ofReal (F (ω', s)) ∂μ₁ := by
                    refine lintegral_congr_ae (hae_nn.mono fun ω' hω' ↦ ?_)
                    dsimp only
                    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
                _ = ENNReal.ofReal (∫ ω', F (ω', s) ∂μ₁) :=
                    (ofReal_integral_eq_lintegral_ofReal hs_int hae_nn).symm
            rw [heq]
            apply ENNReal.ofReal_le_ofReal
            have hid : ∫ ω', F (ω', s) ∂μ₁ =
                s ^ (-m 0 - 1) *
                  ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁ := by
              dsimp only [F]
              rw [integral_const_mul]
            rw [hid]
            split_ifs with hs1
            · have hsub_s := hsub B' hB' y hs0.le
              have hle :=
                mul_le_mul_of_nonneg_left hsub_s (Real.rpow_nonneg hs0.le (-m 0 - 1))
              refine hle.trans_eq ?_
              have hpow : s ^ (-m 0 - 1) * s ^ topWeight k m' = s ^ (topWeight k m' - m 0 - 1) := by
                rw [← Real.rpow_add hs0]; ring_nf
              calc s ^ (-m 0 - 1) * (D_sub * Real.exp (C * |y|) * s ^ topWeight k m')
                  = (D_sub * Real.exp (C * |y|)) * (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
                _ = (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1) := by rw [hpow]
            · have hle1 :
                  ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁ ≤ 1 := by
                have hpt :
                    ∀ᵐ ω' ∂μ₁, 1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω') ≤ 1 :=
                  (ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB' y).mono
                    fun ω' _ ↦ by linarith [Real.exp_pos (-s * ruelleTreeZ m' a' B' G y ω')]
                have hint1 := (integrable_const (1 : ℝ)).sub
                  (integrable_ruelle_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG) hB' y hs0.le)
                exact (integral_mono_ae hint1 (integrable_const _) hpt).trans_eq (by
                  rw [integral_const, probReal_univ, one_smul])
              nlinarith [Real.rpow_nonneg hs0.le (-m 0 - 1)]
          calc ∫⁻ s, ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ∂μ₂
              ≤ ∫⁻ s, ENNReal.ofReal (if s ≤ 1 then
                  (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
                  else s ^ (-m 0 - 1)) ∂μ₂ :=
                lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_le)
            _ < ⊤ := by
                rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                    dsimp only
                    split_ifs
                    · exact mul_nonneg (mul_nonneg hD_sub_nn (Real.exp_pos _).le)
                        (Real.rpow_nonneg hs.le _)
                    · exact Real.rpow_nonneg hs.le _)]
                exact ENNReal.ofReal_lt_top
        have hF_int : Integrable F (μ₁.prod μ₂) := ⟨hF_meas.aestronglyMeasurable, hF_lint⟩
        have hleft :
            (fun ω' ↦ paretoPowConst (m 0) * ruelleTreeZ m' a' B' G y ω' ^ m 0) =ᵐ[μ₁]
            fun ω' ↦ ∫ s, F (ω', s) ∂μ₂ := by
          filter_upwards [ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB' y] with ω' hω'
          exact (integral_rpow_one_sub_exp hm0 hm0_lt_one hω'.le).symm
        have hint_pow : Integrable (fun ω' ↦ ruelleTreeZ m' a' B' G y ω' ^ m 0) μ₁ := by
          have := (hF_int.integral_prod_left).congr hleft.symm
            |>.const_mul (paretoPowConst (m 0))⁻¹
          refine this.congr (ae_of_all _ fun ω' ↦ ?_)
          have hp := (paretoPowConst_pos hm0 hm0_lt_one).ne'
          field_simp [hp]
        refine ⟨hint_pow, ?_⟩
        have heq_pow : ∫ ω', ruelleTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁ =
            (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
              s ^ (-m 0 - 1) *
                ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁ := by
          calc ∫ ω', ruelleTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁
              = (paretoPowConst (m 0))⁻¹ * ∫ ω',
                  paretoPowConst (m 0) * ruelleTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁ := by
                  rw [integral_const_mul]; field_simp [(paretoPowConst_pos hm0 hm0_lt_one).ne']
            _ = (paretoPowConst (m 0))⁻¹ * ∫ ω', ∫ s, F (ω', s) ∂μ₂ ∂μ₁ := by
                  rw [integral_congr_ae hleft]
            _ = (paretoPowConst (m 0))⁻¹ * ∫ s, ∫ ω', F (ω', s) ∂μ₁ ∂μ₂ := by
                  rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
            _ = _ := by
                  congr 1
                  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
                  dsimp only [F]
                  exact integral_const_mul _ _
        rw [heq_pow]
        have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1) *
            ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁)
            (Set.Ioi 0) volume :=
          hF_int.integral_prod_right.congr
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
            dsimp only [F]
            exact integral_const_mul _ _)
        have hmono_s : ∫ s in Set.Ioi (0 : ℝ),
            s ^ (-m 0 - 1) *
              ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁ ≤
            ∫ s in Set.Ioi (0 : ℝ), (if s ≤ 1 then
              (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1)) := by
          refine setIntegral_mono_on hint_s hbound_int measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 < s := hs
          split_ifs with hs1
          · have hle :=
              mul_le_mul_of_nonneg_left (hsub B' hB' y hs0.le) (Real.rpow_nonneg hs0.le (-m 0 - 1))
            refine hle.trans_eq ?_
            have hpow : s ^ (-m 0 - 1) * s ^ topWeight k m' = s ^ (topWeight k m' - m 0 - 1) := by
              rw [← Real.rpow_add hs0]; ring_nf
            calc s ^ (-m 0 - 1) * (D_sub * Real.exp (C * |y|) * s ^ topWeight k m')
                = (D_sub * Real.exp (C * |y|)) * (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
              _ = (D_sub * Real.exp (C * |y|)) * s ^ (topWeight k m' - m 0 - 1) := by rw [hpow]
          · have hle1 :
                ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁ ≤ 1 := by
              have hpt :
                  ∀ᵐ ω' ∂μ₁, 1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω') ≤ 1 :=
                (ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB' y).mono fun ω' _ ↦ by
                  linarith [Real.exp_pos (-s * ruelleTreeZ m' a' B' G y ω')]
              have hint1 := (integrable_const (1 : ℝ)).sub
                (integrable_ruelle_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG) hB' y hs0.le)
              exact (integral_mono_ae hint1 (integrable_const _) hpt).trans_eq (by
                rw [integral_const, probReal_univ, one_smul])
            nlinarith [Real.rpow_nonneg hs0.le (-m 0 - 1)]
        have hexp_ge : 1 ≤ Real.exp (C * |y|) :=
          Real.one_le_exp (mul_nonneg hG.2.1 (abs_nonneg y))
        calc (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
              s ^ (-m 0 - 1) * ∫ ω', (1 - Real.exp (-s * ruelleTreeZ m' a' B' G y ω')) ∂μ₁
            ≤ (paretoPowConst (m 0))⁻¹ *
                (D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) + 1 / m 0) := by
              rw [← hbound_val]
              exact mul_le_mul_of_nonneg_left hmono_s
                (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
          _ ≤ C_pow * Real.exp (C * |y|) := by
              dsimp only [C_pow]
              have hle_e : 1 / m 0 ≤ (1 / m 0) * Real.exp (C * |y|) :=
                le_mul_of_one_le_right (by positivity) hexp_ge
              have hstep1 : (paretoPowConst (m 0))⁻¹ *
                  (D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) + 1 / m 0) ≤
                  (paretoPowConst (m 0))⁻¹ *
                    (D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) +
                      (1 / m 0) * Real.exp (C * |y|)) :=
                mul_le_mul_of_nonneg_left (by linarith)
                  (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
              have hstep2 : (paretoPowConst (m 0))⁻¹ *
                  (D_sub * Real.exp (C * |y|) / (topWeight k m' - m 0) +
                    (1 / m 0) * Real.exp (C * |y|)) =
                  (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0) *
                    Real.exp (C * |y|) := by ring
              linarith
      let μ₂ : Measure (ℝ × RuelleState k B') := (gaussianReal 0 1).prod (ruelleMeasure k B')
      let μ₀ : Measure (ℝ × ℝ × RuelleState k B') := unitIntervalMeasure.prod μ₂
      let f : ℝ × ℝ × RuelleState k B' → ℝ := fun q ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
          ruelleTreeZ m' a' B' G (x + a 0 * q.2.1) q.2.2)
      have hf_int : Integrable f μ₀ :=
        integrable_ruelle_exp_neg_child m a B hG.1 (admissibleLeaf_pos hG) hB x ht
      let p : ℝ := 1 - ∫ q, f q ∂μ₀
      have hp_eq_int : p = ∫ q, (1 - f q) ∂μ₀ := by
        dsimp only [p]
        rw [integral_sub (integrable_const (1 : ℝ)) hf_int, integral_const, probReal_univ,
          one_smul]
      have hf_le_one : ∀ᵐ q ∂μ₀, f q ≤ 1 := by
        have h1 : ∀ᵐ q ∂μ₀, q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        have h2 : ∀ᵐ q ∂μ₀, RuelleGood q.2.2 :=
          Measure.quasiMeasurePreserving_snd.ae
            (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood B'))
        filter_upwards [h1, h2] with q hq1 hq2
        have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
        have hz := ruelleTreeZ_pos_of_good m' a' B' (admissibleLeaf_pos hG) hB'
          (x + a 0 * q.2.1) hq2
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hw hz]
      have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨sub_nonneg.mpr ?_,
          sub_le_self 1 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)⟩
        exact (integral_mono_ae hf_int (integrable_const (1 : ℝ)) hf_le_one).trans_eq (by
          rw [integral_const, probReal_univ, one_smul])
      have hLHS_le :
          ∫ ω : RuelleState (k + 1) B, (1 - Real.exp (-t * ruelleTreeZ m a B G x ω))
              ∂ruelleMeasure (k + 1) B ≤ (B 0 : ℝ) * p := by
        rw [integral_one_sub_ruelle B _
            (integrable_ruelle_exp_neg m a B hG.1 (admissibleLeaf_pos hG) hB x ht),
          ruelle_exp_neg_succ_prod_eq]
        have heq : 1 - (∫ q, f q ∂μ₀) ^ (B 0) = 1 - (1 - p) ^ (B 0) := by
          simp only [p, sub_sub_cancel]
        rw [heq]
        exact one_sub_pow_le_mul_of_mem_Icc (B 0) hp_mem
      let Gpow : ℝ × RuelleState k B' → ℝ :=
        fun q2 ↦ ruelleTreeZ m' a' B' G (x + a 0 * q2.1) q2.2 ^ m 0
      have hGpow_meas : Measurable Gpow :=
        ((measurable_ruelleTreeZ_pair m' a' B' hG.1).comp
          ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk
            measurable_snd)).pow_const (m 0)
      have hGpow_int : Integrable Gpow μ₂ := by
        refine ⟨hGpow_meas.aestronglyMeasurable, ?_⟩
        dsimp only [HasFiniteIntegral]
        rw [lintegral_prod _ hGpow_meas.eNorm.aemeasurable]
        have hinner : ∀ z : ℝ,
            ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleMeasure k B' ≤
              ENNReal.ofReal (C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|)) := by
          intro z
          have hae_nn : ∀ᵐ ω' ∂ruelleMeasure k B', 0 ≤ Gpow (z, ω') :=
            (ae_ruelleTreeZ_pos m' a' B' (admissibleLeaf_pos hG) hB' _).mono fun ω' hω' ↦ by
              dsimp only [Gpow]
              exact Real.rpow_nonneg hω'.le _
          rw [show (∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleMeasure k B') =
                ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleMeasure k B') from by
              calc ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleMeasure k B'
                  = ∫⁻ ω', ENNReal.ofReal (Gpow (z, ω')) ∂ruelleMeasure k B' := by
                    refine lintegral_congr_ae (hae_nn.mono fun ω' hω' ↦ ?_)
                    dsimp only
                    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
                _ = ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleMeasure k B') :=
                    (ofReal_integral_eq_lintegral_ofReal (hrpow_bound (x + a 0 * z)).1
                      hae_nn).symm]
          apply ENNReal.ofReal_le_ofReal
          refine (hrpow_bound (x + a 0 * z)).2.trans ?_
          have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          calc C_pow * Real.exp (C * |x + a 0 * z|)
              ≤ C_pow * Real.exp (C * (|x| + |a 0| * |z|)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left htri hG.2.1)) hC_pow_nn
            _ = C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|) := by
                rw [mul_add, Real.exp_add]; ring_nf
        have hdom_g : Integrable (fun z : ℝ ↦
            C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|)) (gaussianReal 0 1) :=
          (integrable_exp_abs_mul_gaussianReal (C * |a 0|)).const_mul _
        calc ∫⁻ z, ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleMeasure k B' ∂gaussianReal 0 1
            ≤ ∫⁻ z, ENNReal.ofReal (C_pow * Real.exp (C * |x|) *
                Real.exp (C * |a 0| * |z|)) ∂gaussianReal 0 1 :=
              lintegral_mono hinner
          _ < ⊤ := by
              rw [← ofReal_integral_eq_lintegral_ofReal hdom_g
                (ae_of_all _ fun z ↦ by positivity)]
              exact ENNReal.ofReal_lt_top
      have hGpow_le : ∫ q2, Gpow q2 ∂μ₂ ≤ C_pow * Real.exp (C * |x|) * I_z := by
        rw [integral_prod _ hGpow_int]
        have h1 : ∀ z : ℝ,
            ∫ ω', Gpow (z, ω') ∂ruelleMeasure k B' ≤
              C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|) := by
          intro z
          refine (hrpow_bound (x + a 0 * z)).2.trans ?_
          have htri : |x + a 0 * z| ≤ |x| + |a 0| * |z| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          calc C_pow * Real.exp (C * |x + a 0 * z|)
              ≤ C_pow * Real.exp (C * (|x| + |a 0| * |z|)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left htri hG.2.1)) hC_pow_nn
            _ = C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|) := by
                rw [mul_add, Real.exp_add]; ring_nf
        have hint1 : Integrable (fun z : ℝ ↦ ∫ ω', Gpow (z, ω') ∂ruelleMeasure k B')
            (gaussianReal 0 1) := hGpow_int.integral_prod_left
        have hdom_g : Integrable (fun z : ℝ ↦
            C_pow * Real.exp (C * |x|) * Real.exp (C * |a 0| * |z|)) (gaussianReal 0 1) :=
          (integrable_exp_abs_mul_gaussianReal (C * |a 0|)).const_mul _
        refine (integral_mono hint1 hdom_g h1).trans_eq ?_
        rw [integral_const_mul]
      have hp_fubini : p =
          ∫ q2 : ℝ × RuelleState k B',
            (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ∂μ₂ := by
        rw [hp_eq_int]
        exact integral_prod_symm _ ((integrable_const (1 : ℝ)).sub hf_int)
      have hp_int_u : Integrable (fun q2 : ℝ × RuelleState k B' ↦
          ∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) μ₂ :=
        ((integrable_const (1 : ℝ)).sub hf_int).integral_prod_right
      have hp_bound_ae : ∀ᵐ q2 ∂μ₂,
          (B 0 : ℝ) * (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ≤
            (Real.Gamma (1 - m 0) * t ^ m 0) * Gpow q2 := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ruelleGood B')] with q2 hq2
        have hz : 0 < ruelleTreeZ m' a' B' G (x + a 0 * q2.1) q2.2 :=
          ruelleTreeZ_pos_of_good m' a' B' (admissibleLeaf_pos hG) hB' _ hq2
        have hpar := pareto_zero_moment_le hm0 hm0_lt_one (hB 0) (mul_nonneg ht hz.le)
        have heq_f : ∀ u : ℝ,
            1 - Real.exp (-(t * ruelleTreeZ m' a' B' G (x + a 0 * q2.1) q2.2) *
              paretoWeight (m 0) (B 0) u) = 1 - f (u, q2) := by
          intro u; dsimp only [f]; ring_nf
        simp only [unitIntervalMeasure_def]
        have hpar' : (B 0 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - f (u, q2)) ≤
            Real.Gamma (1 - m 0) * (t * ruelleTreeZ m' a' B' G (x + a 0 * q2.1) q2.2) ^ m 0 := by
          simpa only [heq_f] using hpar
        refine hpar'.trans_eq ?_
        rw [Real.mul_rpow ht hz.le]
        dsimp only [Gpow]
        ring
      have hBp_le : (B 0 : ℝ) * p ≤
          Real.Gamma (1 - m 0) * C_pow * I_z * Real.exp (C * |x|) * t ^ topWeight (k + 1) m := by
        rw [hp_fubini]
        have hmono := integral_mono_ae (hp_int_u.const_mul (B 0 : ℝ))
          (hGpow_int.const_mul (Real.Gamma (1 - m 0) * t ^ m 0)) hp_bound_ae
        simp_rw [integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hGpow_le
          (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le
            (Real.rpow_nonneg ht (m 0)))
        refine hmono.trans (hmul.trans_eq ?_)
        change (Real.Gamma (1 - m 0) * t ^ m 0) * (C_pow * Real.exp (C * |x|) * I_z) =
          Real.Gamma (1 - m 0) * C_pow * I_z * Real.exp (C * |x|) * t ^ m 0
        ring
      exact hLHS_le.trans hBp_le

end LaplaceAsymptotics

end ProbabilityTheory
