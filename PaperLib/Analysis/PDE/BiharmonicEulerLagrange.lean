module

public import PaperLib.Analysis.Sobolev.CriticalRellichSobolev

import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Variational Compactness and Weak Euler–Lagrange Equation for Critical Biharmonic Inequalities

This module establishes sequential weak compactness on the real homogeneous second-order Sobolev
space `BiharmonicSchrodinger.DotH2 E`, compactness of radial antitone maximizing sequences for the
critical weighted Rellich–Sobolev inequality, and the weak Euler–Lagrange equation (with unit
Lagrange multiplier rescaling) for maximizers:

1. **Sequential weak compactness on `DotH2 E`** (`DotH2.exists_subseq_tendsto_weak`):
   every norm-bounded sequence in `DotH2 E` admits a weakly convergent subsequence whose weak limit
   preserves the norm bound, proved via isometric separability into `Lp ℝ 2 volume`, diagonal
   extraction, and Riesz representation.
2. **Compactness of radial antitone maximizing sequences**
   (`exists_minimizer_of_radial_antitone_maximizing_seq`):
   for `5 ≤ Module.finrank ℝ E` and `0 < b < 4`, any unit-norm sequence of radial, nonnegative,
   radially antitone elements of `DotH2 E` attaining the optimal constant
   `rellichSobolevOptimalConst E b` in the limit yields a nonzero unit-norm maximizer `W₀ : DotH2 E`
   via uniform pointwise decay, Rellich-based lower bounds, dilation normalization, Helly selection,
   distributional identification, Brezis–Lieb splitting, and strict convexity of `t ↦ t ^ (p / 2)`.
3. **First variation and weak ground-state Euler–Lagrange equation**
   (`integral_weightedRellichSobolev_first_variation`, `exists_pos_smul_weak_groundState_pde`):
   for `5 ≤ Module.finrank ℝ E` and `0 ≤ b < 4`, any nonzero maximizer `W₁ : DotH2 E` satisfies
   the weak Euler–Lagrange identity via dominated differentiation under the integral sign, and a
   positive scalar multiple `c • W₁` solves the unit-multiplier weak PDE
   `⟪c • W₁, v⟫_ℝ = ∫ x, ‖x‖ ^ (-b) * |u x| ^ (p - 2) * u x * v x`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.BiharmonicSchrodinger.DotH2.exists_subseq_tendsto_weak`
* `PaperLib.BiharmonicSchrodinger.exists_minimizer_of_radial_antitone_maximizing_seq`
* `PaperLib.BiharmonicSchrodinger.integral_weightedRellichSobolev_first_variation`
* `PaperLib.BiharmonicSchrodinger.exists_pos_smul_weak_groundState_pde`
-/

public section

noncomputable section

open BiharmonicSchrodinger Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace Topology

namespace PaperLib.BiharmonicSchrodinger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Sequential weak compactness on `DotH2 E` -/

section WeakCompactness

/-- Diagonal extraction for a countable family of bounded real sequences. -/
private lemma exists_subseq_forall_tendsto_of_bdd {f : ℕ → ℕ → ℝ}
    (hbdd : ∀ m, ∃ C : ℝ, ∀ k, |f m k| ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, ∃ l : ℝ, Tendsto (fun j ↦ f m (σ j)) atTop (𝓝 l) := by
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (l : ℝ), StrictMono ψ ∧ Tendsto (fun j ↦ f m (φ (ψ j))) atTop (𝓝 l) := by
    intro m φ
    obtain ⟨C, hC⟩ := hbdd m
    have hmem : ∀ j, f m (φ j) ∈ Icc (-C) C := fun j ↦ abs_le.1 (hC (φ j))
    obtain ⟨l, _, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, l, hψ, hlim⟩
  let next : ℕ → { φ : ℕ → ℕ // StrictMono φ } → { φ : ℕ → ℕ // StrictMono φ } :=
    fun m φ ↦ ⟨φ.1 ∘ (hstep m φ.1).choose, φ.2.comp (hstep m φ.1).choose_spec.choose_spec.1⟩
  let seq : ℕ → { φ : ℕ → ℕ // StrictMono φ } := fun m ↦ Nat.rec ⟨id, strictMono_id⟩ next m
  have hseq_succ : ∀ m,
      ∃ (ψ : ℕ → ℕ) (l : ℝ), StrictMono ψ ∧ (seq (m + 1)).1 = (seq m).1 ∘ ψ ∧
        Tendsto (fun j ↦ f m ((seq (m + 1)).1 j)) atTop (𝓝 l) := by
    intro m
    refine ⟨(hstep m (seq m).1).choose, (hstep m (seq m).1).choose_spec.choose,
      (hstep m (seq m).1).choose_spec.choose_spec.1, rfl,
      (hstep m (seq m).1).choose_spec.choose_spec.2⟩
  have hsub : ∀ {a b : ℕ}, a ≤ b →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq b).1 = (seq a).1 ∘ ρ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ k _ ih =>
      obtain ⟨ρ₁, hρ₁, h1⟩ := ih
      obtain ⟨ψ, _, hψ, h2, _⟩ := hseq_succ k
      exact ⟨ρ₁ ∘ ψ, hρ₁.comp hψ, by rw [h2, h1]; rfl⟩
  let σ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hσ : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨ψ, _, hψ, h2, _⟩ := hseq_succ n
    have h1 : (seq n).1 n < (seq n).1 (n + 1) := (seq n).2 (Nat.lt_succ_self n)
    have h3 : (seq n).1 (n + 1) ≤ (seq n).1 (ψ (n + 1)) :=
      (seq n).2.monotone (hψ.id_le (n + 1))
    have h4 : (seq (n + 1)).1 (n + 1) = (seq n).1 (ψ (n + 1)) := congrFun h2 (n + 1)
    exact lt_of_lt_of_le h1 (by
      change (seq n).1 (n + 1) ≤ (seq (n + 1)).1 (n + 1)
      rw [h4]
      exact h3)
  refine ⟨σ, hσ, fun m ↦ ?_⟩
  obtain ⟨_, l, _, _, hlim⟩ := hseq_succ m
  refine ⟨l, ?_⟩
  have hidx : ∀ j, m + 1 ≤ j → ∃ k, j ≤ k ∧ σ j = (seq (m + 1)).1 k := by
    intro j hj
    obtain ⟨ρ, hρ, heq⟩ := hsub hj
    exact ⟨ρ j, hρ.id_le j, congrFun heq j⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N (m + 1), fun j hj ↦ ?_⟩
  obtain ⟨k, hjk, hσj⟩ := hidx j (le_trans (le_max_right N (m + 1)) hj)
  rw [hσj]
  exact hN k (le_trans (le_max_left N (m + 1)) (le_trans hj hjk))

private lemma dotH2_separableSpace : SeparableSpace (DotH2 E) := by
  have hisom : Isometry (DotH2.laplacian (E := E)) :=
    AddMonoidHomClass.isometry_of_norm DotH2.laplacian.toLinearMap.toAddMonoidHom
      DotH2.norm_laplacian
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (DotH2 E) :=
    hisom.isUniformInducing.isInducing.secondCountableTopology
  infer_instance

/-- **Sequential weak compactness on `DotH2 E`**: every norm-bounded sequence `u : ℕ → DotH2 E`
with `∀ k, ‖u k‖ ≤ M` admits a strictly monotone subsequence converging weakly to some
`u₀ : DotH2 E` satisfying `‖u₀‖ ≤ M`. -/
theorem DotH2.exists_subseq_tendsto_weak {u : ℕ → DotH2 E} {M : ℝ}
    (hbdd : ∀ k, ‖u k‖ ≤ M) :
    ∃ (u₀ : DotH2 E) (σ : ℕ → ℕ), StrictMono σ ∧ ‖u₀‖ ≤ M ∧
      (∀ w : DotH2 E, Tendsto (fun j ↦ ⟪u (σ j), w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ)) := by
  let _ : SeparableSpace (DotH2 E) := dotH2_separableSpace (E := E)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (DotH2 E)
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hbdd 0)
  have hfbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℕ, |⟪u k, d m⟫_ℝ| ≤ C := fun m ↦
    ⟨M * ‖d m‖, fun k ↦
      (abs_real_inner_le_norm (u k) (d m)).trans
        (mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _))⟩
  obtain ⟨σ, hσ, hconv_d⟩ := exists_subseq_forall_tendsto_of_bdd hfbdd
  have hconv : ∀ w : DotH2 E, ∃ l : ℝ, Tendsto (fun j ↦ ⟪u (σ j), w⟫_ℝ) atTop (𝓝 l) := by
    intro w
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    have hδ : 0 < ε / (3 * (M + 1)) := by positivity
    obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.1 (hd w) (ε / (3 * (M + 1))) hδ
    obtain ⟨lm, hlm⟩ := hconv_d m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlm.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |⟪u (σ j₁), w - d m⟫_ℝ| ≤ M * ‖w - d m‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
    have h2 : |⟪u (σ j₂), w - d m⟫_ℝ| ≤ M * ‖w - d m‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
    have h3 : |⟪u (σ j₁), d m⟫_ℝ - ⟪u (σ j₂), d m⟫_ℝ| < ε / 3 := by
      simpa [Real.dist_eq] using hN j₁ hj₁ j₂ hj₂
    have hdist : ‖w - d m‖ < ε / (3 * (M + 1)) := by
      simpa [dist_eq_norm] using hm
    have hMw : M * ‖w - d m‖ < ε / 3 := by
      calc M * ‖w - d m‖ ≤ M * (ε / (3 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hdist.le hM0
        _ < (M + 1) * (ε / (3 * (M + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one M) hδ
        _ = ε / 3 := by field_simp [(by linarith : M + 1 ≠ 0)]
    have hsplit : ⟪u (σ j₁), w⟫_ℝ - ⟪u (σ j₂), w⟫_ℝ =
        ⟪u (σ j₁), w - d m⟫_ℝ + (⟪u (σ j₁), d m⟫_ℝ - ⟪u (σ j₂), d m⟫_ℝ) -
          ⟪u (σ j₂), w - d m⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; ring
    have htri := abs_add_le
      (⟪u (σ j₁), w - d m⟫_ℝ) (⟪u (σ j₁), d m⟫_ℝ - ⟪u (σ j₂), d m⟫_ℝ)
    calc |⟪u (σ j₁), w⟫_ℝ - ⟪u (σ j₂), w⟫_ℝ|
        ≤ |⟪u (σ j₁), w - d m⟫_ℝ + (⟪u (σ j₁), d m⟫_ℝ - ⟪u (σ j₂), d m⟫_ℝ)| +
            |⟪u (σ j₂), w - d m⟫_ℝ| := by rw [hsplit]; exact abs_sub _ _
      _ ≤ |⟪u (σ j₁), w - d m⟫_ℝ| + |⟪u (σ j₁), d m⟫_ℝ - ⟪u (σ j₂), d m⟫_ℝ| +
            |⟪u (σ j₂), w - d m⟫_ℝ| := by linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let f : DotH2 E → ℝ := fun w ↦ (hconv w).choose
  have hf_lim : ∀ w : DotH2 E, Tendsto (fun j ↦ ⟪u (σ j), w⟫_ℝ) atTop (𝓝 (f w)) :=
    fun w ↦ (hconv w).choose_spec
  have hf_add : ∀ w₁ w₂ : DotH2 E, f (w₁ + w₂) = f w₁ + f w₂ := fun w₁ w₂ ↦ by
    have h1 := hf_lim (w₁ + w₂)
    have h2 : Tendsto (fun j ↦ ⟪u (σ j), w₁ + w₂⟫_ℝ) atTop (𝓝 (f w₁ + f w₂)) := by
      simpa only [inner_add_right] using (hf_lim w₁).add (hf_lim w₂)
    exact tendsto_nhds_unique h1 h2
  have hf_smul : ∀ (c : ℝ) (w : DotH2 E), f (c • w) = c * f w := fun c w ↦ by
    have h1 := hf_lim (c • w)
    have h2 : Tendsto (fun j ↦ ⟪u (σ j), c • w⟫_ℝ) atTop (𝓝 (c * f w)) := by
      simpa only [inner_smul_right] using (hf_lim w).const_mul c
    exact tendsto_nhds_unique h1 h2
  have hf_bound : ∀ w : DotH2 E, ‖f w‖ ≤ M * ‖w‖ := fun w ↦ by
    have hlim_abs : Tendsto (fun j ↦ ‖⟪u (σ j), w⟫_ℝ‖) atTop (𝓝 ‖f w‖) :=
      (hf_lim w).norm
    exact le_of_tendsto hlim_abs (.of_forall fun j ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)))
  let L : DotH2 E →L[ℝ] ℝ :=
    LinearMap.mkContinuous ⟨⟨f, hf_add⟩, hf_smul⟩ M hf_bound
  let u₀ : DotH2 E := (InnerProductSpace.toDual ℝ (DotH2 E)).symm L
  have hu₀_norm : ‖u₀‖ ≤ M := by
    have heq : ‖u₀‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (DotH2 E)).symm.norm_map L
    rw [heq]
    exact LinearMap.mkContinuous_norm_le _ hM0 hf_bound
  refine ⟨u₀, σ, hσ, hu₀_norm, fun w ↦ ?_⟩
  have hinner : ⟪u₀, w⟫_ℝ = f w := by
    change InnerProductSpace.toDual ℝ (DotH2 E) u₀ w = f w
    simp [u₀, L]
  rw [hinner]
  exact hf_lim w

end WeakCompactness

/-! ### Part 2: Compactness of radial antitone maximizing sequences -/

section RadialCompactness

/-- Uniform pointwise decay bound for unit-norm radial antitone functions in `DotH2 E`. -/
private lemma radial_antitone_pointwise_decay (hn : 5 ≤ Module.finrank ℝ E) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u : DotH2 E) (φ : ℝ → ℝ),
      ‖u‖ = 1 → AntitoneOn φ (Ioi 0) → (∀ r, 0 < r → 0 ≤ φ r) →
      ((DotH2.toCriticalLp hn u : E → ℝ) =ᵐ[volume] fun x ↦ φ ‖x‖) →
      ∀ r : ℝ, 0 < r → r ^ (((Module.finrank ℝ E : ℝ) - 4) / 2) * φ r ≤ C₁ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let n : ℕ := Module.finrank ℝ E
  set q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 4)
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hq_toReal :
      (ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 4))).toReal =
        q := ENNReal.toReal_ofReal hq_pos.le
  obtain ⟨CS, hCSpos, hCS⟩ := DotH2.exists_const_norm_toCriticalLp_le (E := E) hn
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  refine ⟨CS * ω ^ (-(1 / q)), mul_pos hCSpos (Real.rpow_pos_of_pos hω_pos _), ?_⟩
  intro u φ hnorm hanti hnn hae r hr
  have hball_vol : volume.real (ball (0 : E) r) = r ^ n * ω := by
    dsimp [ω, Measure.real]
    rw [Measure.addHaar_ball_of_pos volume (0 : E) hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hint_q : Integrable (fun x : E ↦ |DotH2.toCriticalLp hn u x| ^ q) volume := by
    have h := (Lp.memLp (DotH2.toCriticalLp hn u)).integrable_norm_rpow hq_ne ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, hq_toReal] using h
  have hnorm_q : ∫ x : E, |DotH2.toCriticalLp hn u x| ^ q = ‖DotH2.toCriticalLp hn u‖ ^ q := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow hq_ne ENNReal.ofReal_ne_top
      (DotH2.toCriticalLp hn u)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using h
  have hzero_ae : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  have hle_ball : (fun _ : E ↦ (φ r) ^ q) ≤ᵐ[volume.restrict (ball (0 : E) r)]
      fun x : E ↦ |DotH2.toCriticalLp hn u x| ^ q := by
    have hae_r := ae_restrict_of_ae (s := ball (0 : E) r) (hae.and hzero_ae)
    filter_upwards [hae_r, ae_restrict_mem measurableSet_ball] with x ⟨hux, hx0⟩ hxball
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have hφle : φ r ≤ φ ‖x‖ := hanti hxpos hr hxr.le
    rw [hux, abs_of_nonneg (hnn ‖x‖ hxpos)]
    exact Real.rpow_le_rpow (hnn r hr) hφle hq_pos.le
  have hint_const : IntegrableOn (fun _ : E ↦ (φ r) ^ q) (ball (0 : E) r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_ne_top)
  have hstep1 : (φ r) ^ q * (r ^ n * ω) ≤ CS ^ q := by
    have h1 : ∫ _ in ball (0 : E) r, (φ r) ^ q ≤
        ∫ x in ball (0 : E) r, |DotH2.toCriticalLp hn u x| ^ q :=
      integral_mono_ae hint_const hint_q.integrableOn hle_ball
    rw [setIntegral_const, smul_eq_mul, hball_vol, mul_comm] at h1
    have h2 : ∫ x in ball (0 : E) r, |DotH2.toCriticalLp hn u x| ^ q ≤
        ∫ x : E, |DotH2.toCriticalLp hn u x| ^ q :=
      setIntegral_le_integral hint_q (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have h3 : ‖DotH2.toCriticalLp hn u‖ ^ q ≤ CS ^ q := by
      have hle := hCS u
      rw [hnorm, mul_one] at hle
      exact Real.rpow_le_rpow (norm_nonneg _) hle hq_pos.le
    exact h1.trans (h2.trans (hnorm_q ▸ h3))
  have hstep2 : ((r ^ n) * (φ r) ^ q) ≤ CS ^ q * ω⁻¹ := by
    have hmul : (r ^ n * (φ r) ^ q) * ω ≤ CS ^ q := by linarith
    exact (le_mul_inv_iff₀ hω_pos).2 hmul
  have hexp : (n : ℝ) * (1 / q) = ((n : ℝ) - 4) / 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    dsimp [q]; field_simp [hn4.ne', hn0]
  have hstep3 := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr.le n) (Real.rpow_nonneg (hnn r hr) q))
    hstep2 (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [Real.mul_rpow (pow_nonneg hr.le n) (Real.rpow_nonneg (hnn r hr) q),
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, hexp,
    ← Real.rpow_mul (hnn r hr), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hCSpos.le q) (inv_nonneg.2 hω_pos.le),
    ← Real.rpow_mul hCSpos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    Real.inv_rpow hω_pos.le, ← Real.rpow_neg hω_pos.le] at hstep3
  exact hstep3

/-- Continuous linear functional `w ↦ ∫ x, χ x * DotH2.toCriticalLp hn w x` for compactly supported
continuous `χ : E → ℝ`. -/
private lemma exists_clm_integral_mul_toCriticalLp (hn : 5 ≤ Module.finrank ℝ E)
    {χ : E → ℝ} (hχ_cont : Continuous χ) (hχ_supp : HasCompactSupport χ) :
    ∃ T : DotH2 E →L[ℝ] ℝ, ∀ w : DotH2 E,
      T w = ∫ x : E, χ x * DotH2.toCriticalLp hn w x := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let n : ℕ := Module.finrank ℝ E
  set q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 4)
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hq_gt1 : 1 < q := by dsimp [q]; rw [one_lt_div hn4]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  set q' : ℝ := q / (q - 1)
  have hpq : Real.HolderConjugate q' q := (Real.holderConjugate_iff.2
    ⟨hq_gt1, by dsimp [q']; field_simp [(sub_pos.2 hq_gt1).ne']; ring⟩).symm
  have hq'_pos : 0 < q' := hpq.pos
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q') (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.2 <| by
      rw [← ENNReal.ofReal_inv_of_pos hq'_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.2 hq'_pos.le) (inv_nonneg.2 hq_pos.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hχ_mem : MemLp χ (ENNReal.ofReal q') volume := by
    rw [← integrable_norm_rpow_iff hχ_cont.aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hq'_pos).ne' ENNReal.ofReal_ne_top]
    have hcont : Continuous (fun x : E ↦ ‖χ x‖ ^ (ENNReal.ofReal q').toReal) :=
      hχ_cont.norm.rpow_const fun _ ↦ Or.inr (ENNReal.toReal_nonneg)
    have hsupp : HasCompactSupport (fun x : E ↦ ‖χ x‖ ^ (ENNReal.ofReal q').toReal) :=
      hχ_supp.comp_left (g := fun y : ℝ ↦ ‖y‖ ^ (ENNReal.ofReal q').toReal)
        (by simp [ENNReal.toReal_ofReal hq'_pos.le, Real.zero_rpow hq'_pos.ne'])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint : ∀ w : DotH2 E, Integrable (fun x : E ↦ χ x * DotH2.toCriticalLp hn w x) volume :=
    fun w ↦ hχ_mem.integrable_mul (Lp.memLp (DotH2.toCriticalLp hn w))
  obtain ⟨CS, hCSpos, hCS⟩ := DotH2.exists_const_norm_toCriticalLp_le (E := E) hn
  set Cχ : ℝ := (∫ x : E, |χ x| ^ q') ^ (1 / q')
  have hCχ_nn : 0 ≤ Cχ := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hadd : ∀ w₁ w₂ : DotH2 E,
      (∫ x : E, χ x * DotH2.toCriticalLp hn (w₁ + w₂) x) =
        (∫ x : E, χ x * DotH2.toCriticalLp hn w₁ x) +
        (∫ x : E, χ x * DotH2.toCriticalLp hn w₂ x) := fun w₁ w₂ ↦ by
    have hae : (fun x : E ↦ χ x * DotH2.toCriticalLp hn (w₁ + w₂) x) =ᵐ[volume]
        fun x : E ↦ χ x * DotH2.toCriticalLp hn w₁ x + χ x * DotH2.toCriticalLp hn w₂ x := by
      have h := Lp.coeFn_add (DotH2.toCriticalLp hn w₁) (DotH2.toCriticalLp hn w₂)
      rw [← map_add] at h
      filter_upwards [h] with x hx
      simp only [Pi.add_apply] at hx
      rw [hx, mul_add]
    rw [integral_congr_ae hae, integral_add (hint w₁) (hint w₂)]
  have hsmul : ∀ (c : ℝ) (w : DotH2 E),
      (∫ x : E, χ x * DotH2.toCriticalLp hn (c • w) x) =
        c * ∫ x : E, χ x * DotH2.toCriticalLp hn w x := fun c w ↦ by
    have hae : (fun x : E ↦ χ x * DotH2.toCriticalLp hn (c • w) x) =ᵐ[volume]
        fun x : E ↦ c * (χ x * DotH2.toCriticalLp hn w x) := by
      have h := Lp.coeFn_smul c (DotH2.toCriticalLp hn w)
      rw [← map_smul] at h
      filter_upwards [h] with x hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul]
  have hbound : ∀ w : DotH2 E,
      ‖∫ x : E, χ x * DotH2.toCriticalLp hn w x‖ ≤ (Cχ * CS) * ‖w‖ := fun w ↦ by
    have hnorm_q : (∫ x : E, |DotH2.toCriticalLp hn w x| ^ q) ^ (1 / q) =
        ‖DotH2.toCriticalLp hn w‖ := by
      have h := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne'
        ENNReal.ofReal_ne_top (DotH2.toCriticalLp hn w)
      have h' : ∫ x : E, |DotH2.toCriticalLp hn w x| ^ q = ‖DotH2.toCriticalLp hn w‖ ^ q := by
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using h
      rw [h', ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have h1 : ‖∫ x : E, χ x * DotH2.toCriticalLp hn w x‖ ≤
        ∫ x : E, |χ x| * |DotH2.toCriticalLp hn w x| := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext x; rw [Real.norm_eq_abs, abs_mul]
    have h2 : ∫ x : E, |χ x| * |DotH2.toCriticalLp hn w x| ≤
        (∫ x : E, |χ x| ^ q') ^ (1 / q') *
          (∫ x : E, |DotH2.toCriticalLp hn w x| ^ q) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall fun _ ↦ abs_nonneg _)
        (.of_forall fun _ ↦ abs_nonneg _) hχ_mem.norm (Lp.memLp (DotH2.toCriticalLp hn w)).norm
    calc ‖∫ x : E, χ x * DotH2.toCriticalLp hn w x‖
        ≤ Cχ * ‖DotH2.toCriticalLp hn w‖ := by
          simpa only [Cχ, hnorm_q] using h1.trans h2
      _ ≤ Cχ * (CS * ‖w‖) := mul_le_mul_of_nonneg_left (hCS w) hCχ_nn
      _ = (Cχ * CS) * ‖w‖ := by ring
  exact ⟨LinearMap.mkContinuous ⟨⟨fun w ↦ ∫ x, χ x * DotH2.toCriticalLp hn w x, hadd⟩, hsmul⟩
    (Cχ * CS) hbound, fun _ ↦ rfl⟩

/-- Distributional identification of the weak limit with the pointwise a.e. radial limit. -/
private lemma toCriticalLp_weak_limit_ae_eq (hn : 5 ≤ Module.finrank ℝ E)
    {v : ℕ → DotH2 E} {W₀ : DotH2 E} {ψ : ℕ → ℝ → ℝ} {ψ_lim : ℝ → ℝ} {C₁ : ℝ}
    (hweak : ∀ w : DotH2 E, Tendsto (fun m ↦ ⟪v m, w⟫_ℝ) atTop (𝓝 ⟪W₀, w⟫_ℝ))
    (hae_v : ∀ m, (DotH2.toCriticalLp hn (v m) : E → ℝ) =ᵐ[volume] fun x ↦ ψ m ‖x‖)
    (hbound : ∀ m, ∀ r, 0 < r → |ψ m r| ≤ C₁ * r ^ (-(((Module.finrank ℝ E : ℝ) - 4) / 2)))
    (hlim : ∀ r, 0 < r → Tendsto (fun m ↦ ψ m r) atTop (𝓝 (ψ_lim r))) :
    (DotH2.toCriticalLp hn W₀ : E → ℝ) =ᵐ[volume] fun x ↦ ψ_lim ‖x‖ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let n : ℕ := Module.finrank ℝ E
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hzero_ae : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hae_lim : ∀ᵐ x : E ∂volume,
      Tendsto (fun m ↦ DotH2.toCriticalLp hn (v m) x) atTop (𝓝 (ψ_lim ‖x‖)) := by
    filter_upwards [ae_all_iff.2 hae_v, hzero_ae] with x hx hx0
    have h1 := hlim ‖x‖ (norm_pos_iff.2 hx0)
    exact h1.congr fun m ↦ (hx m).symm
  have hlim_meas : AEStronglyMeasurable (fun x : E ↦ ψ_lim ‖x‖) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ Lp.aestronglyMeasurable (DotH2.toCriticalLp hn (v m))) hae_lim
  have hlim_bound : ∀ r, 0 < r → |ψ_lim r| ≤ C₁ * r ^ (-(((n : ℝ) - 4) / 2)) := fun r hr ↦
    le_of_tendsto (hlim r hr).abs (.of_forall fun m ↦ hbound m r hr)
  have hexp_gt : -(n : ℝ) < -(((n : ℝ) - 4) / 2) := by linarith
  have hloc_lim : LocallyIntegrable (fun x : E ↦ ψ_lim ‖x‖) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
    have hint_R : IntegrableOn (fun x : E ↦ C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2)))
        (ball (0 : E) R) volume :=
      (TauCeti.integrableOn_norm_rpow_ball hexp_gt).const_mul C₁
    refine (hint_R.mono_set hKR).mono' hlim_meas.restrict ?_
    filter_upwards [ae_restrict_of_ae hzero_ae] with x hx0
    rw [Real.norm_eq_abs]
    exact hlim_bound ‖x‖ (norm_pos_iff.2 hx0)
  have hloc_W₀ : LocallyIntegrable (DotH2.toCriticalLp hn W₀ : E → ℝ) volume :=
    (Lp.memLp (DotH2.toCriticalLp hn W₀)).locallyIntegrable (one_le_criticalSobolevExponent hn)
  have hdiff_ae : ∀ᵐ x : E ∂volume, DotH2.toCriticalLp hn W₀ x - ψ_lim ‖x‖ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_W₀.sub hloc_lim) ?_
    intro χ hχ_smooth hχ_supp
    obtain ⟨T, hT⟩ := exists_clm_integral_mul_toCriticalLp hn hχ_smooth.continuous hχ_supp
    let wχ : DotH2 E := (InnerProductSpace.toDual ℝ (DotH2 E)).symm T
    have hlim_weak : Tendsto (fun m ↦ ∫ x : E, χ x * DotH2.toCriticalLp hn (v m) x)
        atTop (𝓝 (∫ x : E, χ x * DotH2.toCriticalLp hn W₀ x)) := by
      have hTw : ∀ w : DotH2 E, ∫ x : E, χ x * DotH2.toCriticalLp hn w x = ⟪w, wχ⟫_ℝ := fun w ↦ by
        rw [← hT w, real_inner_comm]
        change T w = InnerProductSpace.toDual ℝ (DotH2 E) wχ w
        simp [wχ]
      simp_rw [hTw]
      exact hweak wχ
    obtain ⟨R, hR⟩ := hχ_supp.isBounded.subset_ball (0 : E)
    obtain ⟨B, hB⟩ := hχ_supp.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
    set B' : ℝ := max B 0
    have hB'_nn : 0 ≤ B' := le_max_right B 0
    have hχ_le : ∀ x : E, |χ x| ≤ B' := fun x ↦ by
      by_cases hx : x ∈ tsupport χ
      · have hBx : |χ x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
        exact hBx.trans (le_max_left B 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hB'_nn
    let bound : E → ℝ := (ball (0 : E) R).indicator
      (fun x : E ↦ B' * C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2)))
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact (TauCeti.integrableOn_norm_rpow_ball hexp_gt).const_mul (B' * C₁)
    have hlim_dom : Tendsto (fun m ↦ ∫ x : E, χ x * DotH2.toCriticalLp hn (v m) x)
        atTop (𝓝 (∫ x : E, χ x * ψ_lim ‖x‖)) := by
      refine tendsto_integral_of_dominated_convergence bound
        (fun m ↦ hχ_smooth.continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (DotH2.toCriticalLp hn (v m))))
        hbound_int (fun m ↦ ?_) ?_
      · filter_upwards [hae_v m, hzero_ae] with x hxm hx0
        rw [Real.norm_eq_abs, abs_mul, hxm]
        dsimp only [bound]
        by_cases hxR : x ∈ ball (0 : E) R
        · rw [indicator_of_mem hxR]
          calc |χ x| * |ψ m ‖x‖|
              ≤ B' * (C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2))) :=
                mul_le_mul (hχ_le x) (hbound m ‖x‖ (norm_pos_iff.2 hx0))
                  (abs_nonneg _) hB'_nn
            _ = B' * C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2)) := by ring
        · have hxnot : x ∉ tsupport χ := fun h ↦ hxR (hR h)
          rw [indicator_of_notMem hxR, image_eq_zero_of_notMem_tsupport hxnot, abs_zero, zero_mul]
      · filter_upwards [hae_lim] with x hx
        exact hx.const_mul (χ x)
    have heq_int : ∫ x : E, χ x * DotH2.toCriticalLp hn W₀ x =
        ∫ x : E, χ x * ψ_lim ‖x‖ := tendsto_nhds_unique hlim_weak hlim_dom
    have hint1 : Integrable (fun x : E ↦ χ x * DotH2.toCriticalLp hn W₀ x) volume := by
      have hdom : Integrable ((ball (0 : E) R).indicator
          (fun x : E ↦ B' * ‖DotH2.toCriticalLp hn W₀ x‖)) volume :=
        (integrable_indicator_iff measurableSet_ball).2
          (((hloc_W₀.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).mono_set
            ball_subset_closedBall).norm.const_mul B')
      refine hdom.mono' (hχ_smooth.continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hxR : x ∈ ball (0 : E) R
      · rw [indicator_of_mem hxR, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hχ_le x) (abs_nonneg _)
      · have hxnot : x ∉ tsupport χ := fun h ↦ hxR (hR h)
        rw [indicator_of_notMem hxR, image_eq_zero_of_notMem_tsupport hxnot, abs_zero, zero_mul]
    have hint2 : Integrable (fun x : E ↦ χ x * ψ_lim ‖x‖) volume := by
      refine hbound_int.mono' (hχ_smooth.continuous.aestronglyMeasurable.mul hlim_meas) ?_
      filter_upwards [hzero_ae] with x hx0
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [bound]
      by_cases hxR : x ∈ ball (0 : E) R
      · rw [indicator_of_mem hxR]
        calc |χ x| * |ψ_lim ‖x‖|
            ≤ B' * (C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2))) :=
              mul_le_mul (hχ_le x) (hlim_bound ‖x‖ (norm_pos_iff.2 hx0))
                (abs_nonneg _) hB'_nn
          _ = B' * C₁ * ‖x‖ ^ (-(((n : ℝ) - 4) / 2)) := by ring
      · have hxnot : x ∉ tsupport χ := fun h ↦ hxR (hR h)
        rw [indicator_of_notMem hxR, image_eq_zero_of_notMem_tsupport hxnot, abs_zero, zero_mul]
    have hsub_eq : (fun x : E ↦ χ x • (DotH2.toCriticalLp hn W₀ x - ψ_lim ‖x‖)) =
        fun x : E ↦ χ x * DotH2.toCriticalLp hn W₀ x - χ x * ψ_lim ‖x‖ := by
      ext x; simp [smul_eq_mul, mul_sub]
    rw [hsub_eq, integral_sub hint1 hint2, heq_int, sub_self]
  exact hdiff_ae.mono fun x hx ↦ sub_eq_zero.1 hx

/-- Brezis–Lieb splitting for the critical weighted Rellich–Sobolev integral on `DotH2 E`. -/
private lemma tendsto_weightedRellichSobolev_sub (hn : 5 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4)
    {v : ℕ → DotH2 E} {W₀ : DotH2 E} (hv_norm : ∀ m, ‖v m‖ = 1)
    (hae_lim : ∀ᵐ x : E ∂volume,
      Tendsto (fun m ↦ DotH2.toCriticalLp hn (v m) x) atTop
        (𝓝 (DotH2.toCriticalLp hn W₀ x))) :
    Tendsto
      (fun m ↦
        (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (v m) x| ^
            rellichSobolevExp (Module.finrank ℝ E) b) -
        (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (v m - W₀) x| ^
            rellichSobolevExp (Module.finrank ℝ E) b))
      atTop
      (𝓝 (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₀ x| ^
            rellichSobolevExp (Module.finrank ℝ E) b)) := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  set K : ℝ := rellichSobolevOptimalConst E b
  have hKpos : 0 < K := rellichSobolevOptimalConst_pos hn hb0 hb4
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (-b))
  have hw_meas : Measurable w := (continuous_norm.measurable.pow_const (-b)).ennreal_ofReal
  have hw_lt : ∀ᵐ x : E ∂volume, w x < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let μ : Measure E := (volume : Measure E).withDensity w
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume w
  have hint_eq : ∀ u : DotH2 E,
      (∫ x : E, ‖DotH2.toCriticalLp hn u x‖ ^ p ∂μ) =
        ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn u x| ^ p := fun u ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
    congr 1; ext x
    rw [smul_eq_mul, Real.norm_eq_abs, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _)]
  have hmem_μ : ∀ u : DotH2 E, MemLp (DotH2.toCriticalLp hn u : E → ℝ) (ENNReal.ofReal p) μ :=
    fun u ↦ by
      have hmeas : AEStronglyMeasurable (DotH2.toCriticalLp hn u : E → ℝ) μ :=
        (Lp.aestronglyMeasurable (DotH2.toCriticalLp hn u)).mono_ac hμ_ac
      rw [← integrable_norm_rpow_iff hmeas hp_ne ENNReal.ofReal_ne_top]
      rw [integrable_withDensity_iff hw_meas hw_lt]
      refine (DotH2.integrable_weightedRellichSobolev hn hb0 hb4 u).congr (.of_forall fun x ↦ ?_)
      dsimp only [w]
      rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _), mul_comm]
  have hbdd_eLp : ∃ M < ∞, ∀ᶠ m in atTop,
      eLpNorm (DotH2.toCriticalLp hn (v m) : E → ℝ) (ENNReal.ofReal p) μ ≤ M := by
    refine ⟨ENNReal.ofReal (K ^ p⁻¹), ENNReal.ofReal_lt_top, .of_forall fun m ↦ ?_⟩
    have hm := hmem_μ (v m)
    have hfin : eLpNorm (DotH2.toCriticalLp hn (v m) : E → ℝ) (ENNReal.ofReal p) μ ≠ ∞ :=
      hm.eLpNorm_lt_top.ne
    have hpow : (eLpNorm (DotH2.toCriticalLp hn (v m) : E → ℝ) (ENNReal.ofReal p) μ).toReal ^ p =
        ∫ x : E, ‖DotH2.toCriticalLp hn (v m) x‖ ^ p ∂μ := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable
      have hint_m : Integrable (fun x : E ↦ ‖DotH2.toCriticalLp hn (v m) x‖ ^ p) μ := by
        simpa only [ENNReal.toReal_ofReal hp_pos.le] using
          hm.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_m.aestronglyMeasurable, h, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    have hle_K : (eLpNorm (DotH2.toCriticalLp hn (v m) : E → ℝ) (ENNReal.ofReal p) μ).toReal ^ p ≤
        K := by
      rw [hpow, hint_eq (v m)]
      have h := DotH2.integral_weightedRellichSobolev_le_optimal hn hb0 hb4 (v m)
      simpa only [hv_norm m, Real.one_rpow, mul_one] using h
    have hle_real : (eLpNorm (DotH2.toCriticalLp hn (v m) : E → ℝ) (ENNReal.ofReal p) μ).toReal ≤
        K ^ p⁻¹ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) hle_K
        (inv_nonneg.2 hp_pos.le)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at h
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hbl := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal hp_pos
    (fun m ↦ (Lp.aestronglyMeasurable (DotH2.toCriticalLp hn (v m))).mono_ac hμ_ac)
    (hmem_μ W₀) (hμ_ac.ae_le hae_lim) hbdd_eLp
  rw [hint_eq W₀] at hbl
  refine hbl.congr fun m ↦ ?_
  rw [hint_eq (v m), ← hint_eq (v m - W₀)]
  congr 1
  have hsub_ae : (DotH2.toCriticalLp hn (v m - W₀) : E → ℝ) =ᵐ[volume]
      fun x ↦ DotH2.toCriticalLp hn (v m) x - DotH2.toCriticalLp hn W₀ x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  refine integral_congr_ae ((hμ_ac.ae_eq hsub_ae).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]

/-- Pointwise-bounded Helly selection for antitone sequences on `ℝ`. -/
private lemma helly_antitone_subseq {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, Antitone (f n)) (hB : ∀ x, ∃ M, ∀ n, |f n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧ Antitone g ∧ ∀ x : ℝ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  classical
  have hcount : ∀ {D : Set ℝ}, D.Countable → ∀ {h : ℕ → ℝ → ℝ} {B : ℝ → ℝ},
      (∀ n, ∀ x ∈ D, |h n x| ≤ B x) →
      ∃ (ψ : ℕ → ℕ) (l : ℝ → ℝ), StrictMono ψ ∧
        ∀ x ∈ D, Tendsto (fun k ↦ h (ψ k) x) atTop (𝓝 (l x)) := by
    intro D hD h B hBD
    have : Countable D := hD.to_subtype
    let P : Set (D → ℝ) := Set.pi univ fun d : D ↦ Icc (-B d.1) (B d.1)
    have hP_seq : IsSeqCompact P := (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact
    have hmem : ∀ n, (fun d : D ↦ h n d.1) ∈ P := fun n d _ ↦ abs_le.mp (hBD n d.1 d.2)
    obtain ⟨l₀, -, ψ, hψ_mono, hψ_tendsto⟩ := hP_seq hmem
    refine ⟨ψ, fun x ↦ if hx : x ∈ D then l₀ ⟨x, hx⟩ else 0, hψ_mono, fun x hx ↦ ?_⟩
    dsimp only; rw [dite_eq_left hx]
    exact (tendsto_pi_nhds.mp hψ_tendsto) ⟨x, hx⟩
  choose B hB using hB
  let f' : ℕ → ℝ → ℝ := fun n x ↦ -f n x
  have hf'_mono : ∀ n, Monotone (f' n) := fun n ↦ (hanti n).neg
  have hf'_B : ∀ n x, |f' n x| ≤ B x := fun n x ↦ by simpa [f'] using hB x n
  obtain ⟨ψ, l₀, hψ_mono, hl₀⟩ := hcount (countable_range (Rat.cast : ℚ → ℝ))
    (fun n x _ ↦ hf'_B n x)
  let u : ℕ → ℝ → ℝ := fun k ↦ f' (ψ k)
  have hu_mono : ∀ k, Monotone (u k) := fun k ↦ hf'_mono (ψ k)
  have hu_B : ∀ k x, |u k x| ≤ B x := fun k x ↦ hf'_B (ψ k) x
  have hsup_le_inf : ∀ {x y : ℝ}, x < y →
      limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k y) atTop := by
    intro x y hxy
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    have hq_tendsto : Tendsto (fun k ↦ u k q) atTop (𝓝 (l₀ q)) := hl₀ q ⟨q, rfl⟩
    have h1 : limsup (fun k ↦ u k x) atTop ≤ limsup (fun k ↦ u k q) atTop :=
      limsup_le_limsup (Eventually.of_forall fun k ↦ hu_mono k hxq.le)
        (isBoundedUnder_of ⟨-B x, fun k ↦ (abs_le.mp (hu_B k x)).1⟩).isCobounded_le
        (isBoundedUnder_of ⟨B q, fun k ↦ (abs_le.mp (hu_B k q)).2⟩)
    have h2 : liminf (fun k ↦ u k q) atTop ≤ liminf (fun k ↦ u k y) atTop :=
      liminf_le_liminf (Eventually.of_forall fun k ↦ hu_mono k hqy.le)
        (isBoundedUnder_of ⟨-B q, fun k ↦ (abs_le.mp (hu_B k q)).1⟩)
        (isBoundedUnder_of ⟨B y, fun k ↦ (abs_le.mp (hu_B k y)).2⟩).isCobounded_ge
    rw [hq_tendsto.limsup_eq] at h1
    rw [hq_tendsto.liminf_eq] at h2
    exact h1.trans h2
  let S : Set ℝ := {x : ℝ | liminf (fun k ↦ u k x) atTop < limsup (fun k ↦ u k x) atTop}
  have hS_count : S.Countable := by
    have hxS : ∀ x : S, liminf (fun k ↦ u k x.1) atTop < limsup (fun k ↦ u k x.1) atTop :=
      fun x ↦ x.2
    let r : S → ℚ := fun x ↦ (exists_rat_btwn (hxS x)).choose
    have hr : ∀ x : S,
        liminf (fun k ↦ u k x.1) atTop < r x ∧ (r x : ℝ) < limsup (fun k ↦ u k x.1) atTop :=
      fun x ↦ (exists_rat_btwn (hxS x)).choose_spec
    have hstrict : StrictMono r := fun x y hxy ↦
      Rat.cast_lt.mp <| (hr x).2.trans <| (hsup_le_inf hxy).trans_lt (hr y).1
    have : Countable S := hstrict.injective.countable
    exact to_countable S
  obtain ⟨χ, l₁, hχ_mono, hl₁⟩ := hcount hS_count (fun k x _ ↦ hu_B k x)
  let g₀ : ℝ → ℝ := fun x ↦ if x ∈ S then l₁ x else liminf (fun k ↦ u k x) atTop
  have hconv₀ : ∀ x : ℝ, Tendsto (fun k ↦ f' (ψ (χ k)) x) atTop (𝓝 (g₀ x)) := by
    intro x; dsimp [g₀]; split_ifs with hxS
    · exact hl₁ x hxS
    · have hle : limsup (fun k ↦ u k x) atTop ≤ liminf (fun k ↦ u k x) atTop := not_lt.mp hxS
      have hut : Tendsto (fun k ↦ u k x) atTop (𝓝 (liminf (fun k ↦ u k x) atTop)) :=
        tendsto_of_le_liminf_of_limsup_le le_rfl hle
          (isBoundedUnder_of ⟨B x, fun k ↦ (abs_le.mp (hu_B k x)).2⟩)
          (isBoundedUnder_of ⟨-B x, fun k ↦ (abs_le.mp (hu_B k x)).1⟩)
      exact hut.comp hχ_mono.tendsto_atTop
  have hg₀_mono : Monotone g₀ := fun x y hxy ↦
    le_of_tendsto_of_tendsto (hconv₀ x) (hconv₀ y)
      (Eventually.of_forall fun k ↦ hf'_mono (ψ (χ k)) hxy)
  refine ⟨ψ ∘ χ, fun x ↦ -g₀ x, hψ_mono.comp hχ_mono, hg₀_mono.neg, fun x ↦ ?_⟩
  simpa only [f', neg_neg, Function.comp_apply] using (hconv₀ x).neg

/-- **Compactness of radial antitone maximizing sequences**: for `5 ≤ finrank ℝ E` and `0 < b < 4`,
every unit-norm maximizing sequence of nonnegative, radially antitone elements of `DotH2 E` yields
a nonzero unit-norm maximizer `W₀ : DotH2 E` achieving `rellichSobolevOptimalConst E b`. -/
theorem exists_minimizer_of_radial_antitone_maximizing_seq
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 < b) (hb4 : b < 4)
    (u : ℕ → DotH2 E) (φ : ℕ → ℝ → ℝ)
    (hnorm : ∀ k, ‖u k‖ = 1)
    (hanti : ∀ k, AntitoneOn (φ k) (Set.Ioi 0))
    (hnn : ∀ k, ∀ r, 0 < r → 0 ≤ φ k r)
    (hae : ∀ k, (DotH2.toCriticalLp hn (u k) : E → ℝ) =ᵐ[volume] fun x ↦ φ k ‖x‖)
    (hmax : Tendsto
      (fun k ↦ ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (u k) x| ^
        rellichSobolevExp (Module.finrank ℝ E) b)
      atTop (𝓝 (rellichSobolevOptimalConst E b))) :
    ∃ W₀ : DotH2 E, W₀ ≠ 0 ∧ ‖W₀‖ = 1 ∧
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₀ x| ^
        rellichSobolevExp (Module.finrank ℝ E) b =
      rellichSobolevOptimalConst E b := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let n : ℕ := Module.finrank ℝ E
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set K : ℝ := rellichSobolevOptimalConst E b
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  have hp2 : 2 < p := two_lt_rellichSobolevExp hn hb4
  have hp2_pos : 0 < p - 2 := sub_pos.2 hp2
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4.le
  have hKpos : 0 < K := rellichSobolevOptimalConst_pos hn hb0.le hb4.le
  -- Step A: Uniform pointwise decay bound
  obtain ⟨C₁, _, hdecay⟩ := radial_antitone_pointwise_decay (E := E) hn
  have hdecay_u : ∀ k, ∀ r, 0 < r → r ^ (((n : ℝ) - 4) / 2) * φ k r ≤ C₁ :=
    fun k r hr ↦ hdecay (u k) (φ k) (hnorm k) (hanti k) (hnn k) (hae k) r hr
  -- Step B: Positive lower bound on M_k = sSup_{r > 0} r^{(n-4)/2} φ_k(r)
  let S : ℕ → Set ℝ := fun k ↦ { t : ℝ | ∃ r : ℝ, 0 < r ∧ t = r ^ (((n : ℝ) - 4) / 2) * φ k r }
  let M : ℕ → ℝ := fun k ↦ sSup (S k)
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ ⟨_, 1, zero_lt_one, rfl⟩
  have hS_bdd : ∀ k, BddAbove (S k) := fun k ↦ ⟨C₁, by rintro _ ⟨r, hr, rfl⟩; exact hdecay_u k r hr⟩
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦
    le_trans (mul_nonneg (Real.rpow_nonneg zero_le_one _) (hnn k 1 zero_lt_one))
      (le_csSup (hS_bdd k) ⟨1, zero_lt_one, rfl⟩)
  set CR : ℝ := 16 / ((n : ℝ) ^ 2 * ((n : ℝ) - 4) ^ 2)
  have hCR_pos : 0 < CR := by dsimp [CR]; positivity
  have hexp_R : (((n : ℝ) - 4) / 2) * (p - 2) - 4 = -b := by
    have hp_def : p = 2 * ((n : ℝ) - b) / ((n : ℝ) - 4) := rellichSobolevExp_def n b
    rw [hp_def]; field_simp [hn4.ne']; ring
  have hI_le_M : ∀ k,
      ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (u k) x| ^ p ≤ M k ^ (p - 2) * CR := fun k ↦ by
    have hzero_ae : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have hle_ae : (fun x : E ↦ ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (u k) x| ^ p) ≤ᵐ[volume]
        fun x : E ↦ M k ^ (p - 2) * ((DotH2.toCriticalLp hn (u k) x) ^ 2 / ‖x‖ ^ 4) := by
      filter_upwards [hae k, hzero_ae] with x hux hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [hux]
      have hφ_nn : 0 ≤ φ k ‖x‖ := hnn k ‖x‖ hxpos
      rw [abs_of_nonneg hφ_nn]
      rcases eq_or_lt_of_le hφ_nn with h0 | hφ_pos
      · rw [← h0, Real.zero_rpow hp_pos.ne', mul_zero, zero_pow two_ne_zero, zero_div, mul_zero]
      · have hleM : ‖x‖ ^ (((n : ℝ) - 4) / 2) * φ k ‖x‖ ≤ M k :=
          le_csSup (hS_bdd k) ⟨‖x‖, hxpos, rfl⟩
        have hpow_le : (‖x‖ ^ (((n : ℝ) - 4) / 2) * φ k ‖x‖) ^ (p - 2) ≤ M k ^ (p - 2) :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hxpos.le _) hφ_nn) hleM hp2_pos.le
        have hfactor : ‖x‖ ^ (-b) * (φ k ‖x‖) ^ p =
            (‖x‖ ^ (((n : ℝ) - 4) / 2) * φ k ‖x‖) ^ (p - 2) * ((φ k ‖x‖) ^ 2 / ‖x‖ ^ 4) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hxpos.le _) hφ_nn, ← Real.rpow_mul hxpos.le]
          have hinv : (φ k ‖x‖) ^ 2 / ‖x‖ ^ 4 =
              (φ k ‖x‖) ^ (2 : ℝ) * ‖x‖ ^ (-(4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg hxpos.le, ← Real.rpow_natCast ‖x‖ 4,
              ← Real.rpow_natCast (φ k ‖x‖) 2]
            norm_num
          rw [hinv]
          calc ‖x‖ ^ (-b) * (φ k ‖x‖) ^ p
              = (‖x‖ ^ ((((n : ℝ) - 4) / 2) * (p - 2)) * ‖x‖ ^ (-(4 : ℝ))) *
                  ((φ k ‖x‖) ^ (p - 2) * (φ k ‖x‖) ^ (2 : ℝ)) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hφ_pos]
                congr 2
                · linarith [hexp_R]
                · ring
            _ = ‖x‖ ^ ((((n : ℝ) - 4) / 2) * (p - 2)) * (φ k ‖x‖) ^ (p - 2) *
                  ((φ k ‖x‖) ^ (2 : ℝ) * ‖x‖ ^ (-(4 : ℝ))) := by ring
        rw [hfactor]
        exact mul_le_mul_of_nonneg_right hpow_le (div_nonneg (sq_nonneg _) (pow_nonneg hxpos.le 4))
    have h1 := integral_mono_ae (DotH2.integrable_weightedRellichSobolev hn hb0.le hb4.le (u k))
      ((DotH2.integrable_value_sq_div_norm_pow_four hn (u k)).const_mul (M k ^ (p - 2))) hle_ae
    rw [integral_const_mul] at h1
    have h2 := DotH2.integral_value_sq_div_norm_pow_four_le hn (u k)
    rw [hnorm k, one_pow, mul_one] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hM_nn k) _))
  obtain ⟨k₀, hk₀⟩ :=
    Filter.eventually_atTop.1 (hmax.eventually (Ioi_mem_nhds (half_lt_self hKpos)))
  set c₀ : ℝ := (K / (2 * CR)) ^ (p - 2)⁻¹ / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hM_gt : ∀ k, k₀ ≤ k → c₀ < M k := fun k hk ↦ by
    have hK2 : K / 2 < M k ^ (p - 2) * CR := lt_of_lt_of_le (hk₀ k hk) (hI_le_M k)
    have hdiv : K / (2 * CR) < M k ^ (p - 2) := by
      rw [div_lt_iff₀ (mul_pos two_pos hCR_pos)]
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2)).1 hK2]
    have hpow := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ K / (2 * CR)) hdiv
      (inv_pos.2 hp2_pos)
    rw [← Real.rpow_mul (hM_nn k), mul_inv_cancel₀ hp2_pos.ne', Real.rpow_one] at hpow
    have hbase_pos : 0 < (K / (2 * CR)) ^ (p - 2)⁻¹ :=
      Real.rpow_pos_of_pos (div_pos hKpos (mul_pos two_pos hCR_pos)) _
    dsimp [c₀]; linarith
  -- Step C: Dilation normalization
  have hr_exists : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧
      c₀ ≤ r ^ (((n : ℝ) - 4) / 2) * φ (k + k₀) r := fun k ↦ by
    have hlt : c₀ < sSup (S (k + k₀)) := hM_gt (k + k₀) (Nat.le_add_left k₀ k)
    obtain ⟨t, ⟨r, hr, rfl⟩, hct⟩ := (lt_csSup_iff (hS_bdd (k + k₀)) (hS_ne (k + k₀))).1 hlt
    exact ⟨r, hr, hct.le⟩
  let rseq : ℕ → ℝ := fun k ↦ (hr_exists k).choose
  have hrseq_pos : ∀ k, 0 < rseq k := fun k ↦ (hr_exists k).choose_spec.1
  have hrseq_ge : ∀ k, c₀ ≤ (rseq k) ^ (((n : ℝ) - 4) / 2) * φ (k + k₀) (rseq k) :=
    fun k ↦ (hr_exists k).choose_spec.2
  let v : ℕ → DotH2 E := fun k ↦ DotH2.dilate (rseq k) (hrseq_pos k) (u (k + k₀))
  let ψ : ℕ → ℝ → ℝ := fun k r ↦ (rseq k) ^ (((n : ℝ) - 4) / 2) * φ (k + k₀) (rseq k * r)
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    dsimp [v]; rw [DotH2.norm_dilate, hnorm]
  have hv_max : Tendsto
      (fun k ↦ ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (v k) x| ^ p)
      atTop (𝓝 K) := by
    have hshift : Tendsto
        (fun k ↦ ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (u (k + k₀)) x| ^ p)
        atTop (𝓝 K) := hmax.comp (tendsto_add_atTop_nat k₀)
    exact hshift.congr fun k ↦
      (DotH2.integral_weightedRellichSobolev_dilate hn hb0.le hb4.le (hrseq_pos k) _).symm
  have hψ_anti : ∀ k, AntitoneOn (ψ k) (Ioi 0) := fun k r₁ hr₁ r₂ hr₂ h12 ↦
    mul_le_mul_of_nonneg_left
      (hanti (k + k₀) (mul_pos (hrseq_pos k) hr₁) (mul_pos (hrseq_pos k) hr₂)
        (mul_le_mul_of_nonneg_left h12 (hrseq_pos k).le))
      (Real.rpow_nonneg (hrseq_pos k).le _)
  have hψ_nn : ∀ k, ∀ r, 0 < r → 0 ≤ ψ k r := fun k r hr ↦
    mul_nonneg (Real.rpow_nonneg (hrseq_pos k).le _) (hnn (k + k₀) _ (mul_pos (hrseq_pos k) hr))
  have hψ_bound : ∀ k, ∀ r, 0 < r → |ψ k r| ≤ C₁ * r ^ (-(((n : ℝ) - 4) / 2)) := fun k r hr ↦ by
    rw [abs_of_nonneg (hψ_nn k r hr)]
    have hdec := hdecay_u (k + k₀) (rseq k * r) (mul_pos (hrseq_pos k) hr)
    rw [Real.mul_rpow (hrseq_pos k).le hr.le] at hdec
    have hmul : r ^ (((n : ℝ) - 4) / 2) * ψ k r ≤ C₁ := by
      dsimp [ψ]; linarith
    have hrpow_pos : 0 < r ^ (((n : ℝ) - 4) / 2) := Real.rpow_pos_of_pos hr _
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hrpow_pos).2 (by linarith)
  have hψ_one : ∀ k, c₀ ≤ ψ k 1 := fun k ↦ by
    dsimp [ψ]; rw [mul_one]; exact hrseq_ge k
  have hae_v : ∀ k, (DotH2.toCriticalLp hn (v k) : E → ℝ) =ᵐ[volume] fun x ↦ ψ k ‖x‖ := fun k ↦ by
    have h1 := DotH2.toCriticalLp_dilate_ae hn (hrseq_pos k) (u (k + k₀))
    have h2 : (fun x : E ↦ DotH2.toCriticalLp hn (u (k + k₀)) (rseq k • x)) =ᵐ[volume]
        fun x : E ↦ φ (k + k₀) ‖rseq k • x‖ :=
      (Measure.quasiMeasurePreserving_smul volume (hrseq_pos k).ne').ae_eq_comp (hae (k + k₀))
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp [v, ψ]
    rw [hx1, hx2, norm_smul, Real.norm_of_nonneg (hrseq_pos k).le]
  -- Step D: Weak limit + Helly selection + distributional identification
  obtain ⟨W₀, σ₁, hσ₁, hW₀_norm_le, hweak₁⟩ :=
    DotH2.exists_subseq_tendsto_weak (u := v) (M := 1) (fun k ↦ (hv_norm k).le)
  let f_helly : ℕ → ℝ → ℝ := fun j t ↦ ψ (σ₁ j) (Real.exp t)
  have hf_anti : ∀ j, Antitone (f_helly j) := fun j t₁ t₂ h12 ↦
    hψ_anti (σ₁ j) (Real.exp_pos t₁) (Real.exp_pos t₂) (Real.exp_le_exp.2 h12)
  have hf_bdd : ∀ t : ℝ, ∃ M_t : ℝ, ∀ j : ℕ, |f_helly j t| ≤ M_t := fun t ↦
    ⟨C₁ * (Real.exp t) ^ (-(((n : ℝ) - 4) / 2)), fun j ↦ hψ_bound (σ₁ j) _ (Real.exp_pos t)⟩
  obtain ⟨σ₂, g, hσ₂, hg_anti, hg_lim⟩ :=
    helly_antitone_subseq hf_anti hf_bdd
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ : StrictMono σ := hσ₁.comp hσ₂
  let ψ_lim : ℝ → ℝ := fun r ↦ g (Real.log r)
  have hψ_lim : ∀ r, 0 < r → Tendsto (fun m ↦ ψ (σ m) r) atTop (𝓝 (ψ_lim r)) := fun r hr ↦ by
    have h := hg_lim (Real.log r)
    simpa only [f_helly, Real.exp_log hr, σ, Function.comp_apply] using h
  have hweak : ∀ w : DotH2 E, Tendsto (fun m ↦ ⟪v (σ m), w⟫_ℝ) atTop (𝓝 ⟪W₀, w⟫_ℝ) := fun w ↦
    (hweak₁ w).comp hσ₂.tendsto_atTop
  have hW₀_ae : (DotH2.toCriticalLp hn W₀ : E → ℝ) =ᵐ[volume] fun x ↦ ψ_lim ‖x‖ :=
    toCriticalLp_weak_limit_ae_eq hn hweak (fun m ↦ hae_v (σ m))
      (fun m r hr ↦ hψ_bound (σ m) r hr) hψ_lim
  have hψ_lim_one : c₀ ≤ ψ_lim 1 :=
    ge_of_tendsto (hψ_lim 1 zero_lt_one) (.of_forall fun m ↦ hψ_one (σ m))
  have hW₀_ne : W₀ ≠ 0 := by
    intro h0
    have hzero : (DotH2.toCriticalLp hn W₀ : E → ℝ) =ᵐ[volume] 0 := by
      rw [h0, map_zero]; exact Lp.coeFn_zero _ _ _
    have hψ0 : ∀ᵐ x : E ∂volume, ψ_lim ‖x‖ = 0 :=
      (hW₀_ae.symm.trans hzero).mono fun x hx ↦ hx
    have hU_pos : volume (ball (0 : E) 1 \ ({0} : Set E)) ≠ 0 := by
      rw [measure_sdiff_null (measure_singleton (0 : E))]
      exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    have hnot_all : ¬ ∀ᵐ x : E ∂volume, x ∉ ball (0 : E) 1 \ ({0} : Set E) := by
      intro h
      apply hU_pos
      rw [ae_iff] at h
      simpa only [Classical.not_not, ofPred_mem_eq] using h
    have hex : ∃ x ∈ ball (0 : E) 1 \ ({0} : Set E), ψ_lim ‖x‖ = 0 := by
      by_contra hall
      push Not at hall
      apply hnot_all
      filter_upwards [hψ0] with x hx hmem
      exact hall x hmem hx
    obtain ⟨x, ⟨hxball, hx0⟩, hxval⟩ := hex
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxle1 : ‖x‖ ≤ 1 := by
      have : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
      exact this.le
    have hge : c₀ ≤ ψ_lim ‖x‖ := by
      have hlog : Real.log ‖x‖ ≤ Real.log 1 := Real.log_le_log hxpos hxle1
      exact hψ_lim_one.trans (hg_anti hlog)
    linarith
  -- Step E: Brezis–Lieb splitting + strict convexity
  have hzero_ae : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hae_lim : ∀ᵐ x : E ∂volume,
      Tendsto (fun m ↦ DotH2.toCriticalLp hn (v (σ m)) x) atTop
        (𝓝 (DotH2.toCriticalLp hn W₀ x)) := by
    filter_upwards [ae_all_iff.2 (fun m ↦ hae_v (σ m)), hW₀_ae, hzero_ae] with x hxm hxW hx0
    rw [hxW]
    exact (hψ_lim ‖x‖ (norm_pos_iff.2 hx0)).congr fun m ↦ (hxm m).symm
  have hbl := tendsto_weightedRellichSobolev_sub hn hb0.le hb4.le (fun m ↦ hv_norm (σ m)) hae_lim
  have hnorm_sub_sq : Tendsto (fun m ↦ ‖v (σ m) - W₀‖ ^ 2) atTop (𝓝 (1 - ‖W₀‖ ^ 2)) := by
    have h1 : Tendsto (fun m ↦ 1 - 2 * ⟪v (σ m), W₀⟫_ℝ + ‖W₀‖ ^ 2) atTop
        (𝓝 (1 - 2 * ⟪W₀, W₀⟫_ℝ + ‖W₀‖ ^ 2)) :=
      ((tendsto_const_nhds.sub ((hweak W₀).const_mul 2)).add tendsto_const_nhds)
    have hlim_eq : 1 - 2 * ⟪W₀, W₀⟫_ℝ + ‖W₀‖ ^ 2 = 1 - ‖W₀‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [hlim_eq] at h1
    exact h1.congr fun m ↦ by
      rw [norm_sub_sq_real, hv_norm (σ m), one_pow]
  have hp_half_gt1 : 1 < p / 2 := by linarith
  have hp_half_pos : 0 < p / 2 := zero_lt_one.trans hp_half_gt1
  have hnorm_sub_p : Tendsto (fun m ↦ ‖v (σ m) - W₀‖ ^ p) atTop
      (𝓝 ((1 - ‖W₀‖ ^ 2) ^ (p / 2))) := by
    have h1 : Tendsto (fun m ↦ (‖v (σ m) - W₀‖ ^ 2) ^ (p / 2)) atTop
        (𝓝 ((1 - ‖W₀‖ ^ 2) ^ (p / 2))) :=
      (Real.continuous_rpow_const hp_half_pos.le).continuousAt.tendsto.comp hnorm_sub_sq
    exact h1.congr fun m ↦ by
      rw [← Real.rpow_natCast ‖v (σ m) - W₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
  have hI_W₀_le : K ≤
      (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₀ x| ^ p) +
        K * (1 - ‖W₀‖ ^ 2) ^ (p / 2) := by
    have hlim_lhs : Tendsto
        (fun m ↦ ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (v (σ m)) x| ^ p)
        atTop (𝓝 K) := hv_max.comp hσ.tendsto_atTop
    have hlim_rhs := hbl.add (hnorm_sub_p.const_mul K)
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun m ↦ ?_
    have hopt := DotH2.integral_weightedRellichSobolev_le_optimal hn hb0.le hb4.le (v (σ m) - W₀)
    linarith
  have hW₀_sq_pos : 0 < ‖W₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hW₀_ne)
  have hW₀_sq_le : ‖W₀‖ ^ 2 ≤ 1 := by
    have h : ‖W₀‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₀_norm_le 2
    simpa using h
  have hW₀_norm_eq : ‖W₀‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖W₀‖ < 1 := lt_of_le_of_ne hW₀_norm_le hne1
    have ht_lt1 : ‖W₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg W₀]
    have hW₀_rpow : ‖W₀‖ ^ p = (‖W₀‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖W₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hopt_W₀ : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₀ x| ^ p ≤
        K * (‖W₀‖ ^ 2) ^ (p / 2) := by
      rw [← hW₀_rpow]
      exact DotH2.integral_weightedRellichSobolev_le_optimal hn hb0.le hb4.le W₀
    have hsum_ge : K ≤ K * (‖W₀‖ ^ 2) ^ (p / 2) + K * (1 - ‖W₀‖ ^ 2) ^ (p / 2) := by
      linarith [hI_W₀_le, hopt_W₀]
    have h1_le : 1 ≤ (‖W₀‖ ^ 2) ^ (p / 2) + (1 - ‖W₀‖ ^ 2) ^ (p / 2) := by
      nlinarith
    have ha_lt : (‖W₀‖ ^ 2) ^ (p / 2) < ‖W₀‖ ^ 2 := by
      have h := Real.rpow_lt_rpow_of_exponent_gt hW₀_sq_pos ht_lt1 hp_half_gt1
      simpa only [Real.rpow_one] using h
    have hb_lt : (1 - ‖W₀‖ ^ 2) ^ (p / 2) < 1 - ‖W₀‖ ^ 2 := by
      have h := Real.rpow_lt_rpow_of_exponent_gt (sub_pos.2 ht_lt1) (by linarith) hp_half_gt1
      simpa only [Real.rpow_one] using h
    linarith
  have hI_eq : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₀ x| ^ p = K := by
    have hle := DotH2.integral_weightedRellichSobolev_le_optimal hn hb0.le hb4.le W₀
    rw [hW₀_norm_eq, Real.one_rpow, mul_one] at hle
    rw [hW₀_norm_eq, one_pow, sub_self, Real.zero_rpow hp_half_pos.ne', mul_zero,
      add_zero] at hI_W₀_le
    exact le_antisymm hle hI_W₀_le
  exact ⟨W₀, hW₀_ne, hW₀_norm_eq, hI_eq⟩

end RadialCompactness

/-! ### Part 3: First variation (weak Euler–Lagrange PDE) and unit-multiplier rescaling -/

section FirstVariation

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ p) (p * |y| ^ (p - 2) * y) y := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 y] fun z : ℝ ↦ (-z) ^ p := by
      filter_upwards [Iio_mem_nhds hy_neg] with z hz
      rw [abs_of_neg hz]
    have hderiv : HasDerivAt (fun z : ℝ ↦ (-z) ^ p) (p * (-y) ^ (p - 1) * (-1)) y :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.2 hy_neg).ne')).comp y
        (hasDerivAt_neg y)
    have hval : p * (-y) ^ (p - 1) * (-1) = p * |y| ^ (p - 2) * y := by
      rw [abs_of_neg hy_neg]
      have hsub : (-y) ^ (p - 1) = (-y) ^ (p - 2) * (-y) := by
        conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
        rw [Real.rpow_add (neg_pos.2 hy_neg), Real.rpow_one]
      rw [hsub]; ring
    exact (hval ▸ hderiv).congr_of_eventuallyEq hev
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
      have h0 : |0| ^ (p - 1) = (0 : ℝ) := by simp [Real.zero_rpow hp1.ne']
      exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    have ht_pos : 0 < |t| := abs_pos.2 ht
    rw [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      inv_mul_eq_div, Real.rpow_sub ht_pos, Real.rpow_one]
  · have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ p := by
      filter_upwards [Ioi_mem_nhds hy_pos] with z hz
      rw [abs_of_pos hz]
    have hderiv : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
    have hval : p * y ^ (p - 1) = p * |y| ^ (p - 2) * y := by
      rw [abs_of_pos hy_pos]
      have hsub : y ^ (p - 1) = y ^ (p - 2) * y := by
        conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
        rw [Real.rpow_add hy_pos, Real.rpow_one]
      rw [hsub]; ring
    exact (hval ▸ hderiv).congr_of_eventuallyEq hev

private lemma abs_add_mul_rpow_mul_le {p : ℝ} (hp : 2 < p) {t : ℝ} (ht : |t| < 1) (a c : ℝ) :
    |a + t * c| ^ (p - 1) * |c| ≤ 2 ^ (p - 1) * (|a| ^ p + |c| ^ p) := by
  have hp1 : 0 < p - 1 := by linarith
  set M : ℝ := max |a| |c|
  have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  have h1 : |a + t * c| ≤ 2 * M := by
    calc |a + t * c| ≤ |a| + |t * c| := abs_add_le a (t * c)
      _ = |a| + |t| * |c| := by rw [abs_mul]
      _ ≤ |a| + 1 * |c| := by gcongr
      _ ≤ M + M := by linarith [le_max_left |a| |c|, le_max_right |a| |c|]
      _ = 2 * M := by ring
  have h2 : |a + t * c| ^ (p - 1) ≤ 2 ^ (p - 1) * M ^ (p - 1) :=
    (Real.rpow_le_rpow (abs_nonneg _) h1 hp1.le).trans_eq (Real.mul_rpow two_pos.le hM_nn)
  have h3 : M ^ (p - 1) * M = M ^ p := by
    rcases eq_or_lt_of_le hM_nn with h0 | hM_pos
    · rw [← h0, Real.zero_rpow hp1.ne', mul_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    · conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hM_pos, Real.rpow_one]
  have h4 : M ^ p ≤ |a| ^ p + |c| ^ p := by
    rcases le_total |a| |c| with hle | hle
    · rw [show M = |c| from max_eq_right hle]
      linarith [Real.rpow_nonneg (abs_nonneg a) p]
    · rw [show M = |a| from max_eq_left hle]
      linarith [Real.rpow_nonneg (abs_nonneg c) p]
  calc |a + t * c| ^ (p - 1) * |c|
      ≤ (2 ^ (p - 1) * M ^ (p - 1)) * M :=
        mul_le_mul h2 (le_max_right |a| |c|) (abs_nonneg c) (by positivity)
    _ = 2 ^ (p - 1) * (M ^ (p - 1) * M) := by ring
    _ = 2 ^ (p - 1) * M ^ p := by rw [h3]
    _ ≤ 2 ^ (p - 1) * (|a| ^ p + |c| ^ p) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg two_pos.le _)

private lemma hasDerivAt_norm_add_smul_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℝ} {W₁ : H} (hW₁ : W₁ ≠ 0) (v : H) :
    HasDerivAt (fun t : ℝ ↦ ‖W₁ + t • v‖ ^ p) (p * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ) 0 := by
  have hsq_eq : (fun t : ℝ ↦ ‖W₁ + t • v‖ ^ 2) =
      fun t : ℝ ↦ ‖W₁‖ ^ 2 + 2 * t * ⟪W₁, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
    ext t
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hderiv_sq : HasDerivAt (fun t : ℝ ↦ ‖W₁ + t • v‖ ^ 2) (2 * ⟪W₁, v⟫_ℝ) 0 := by
    rw [hsq_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ ‖W₁‖ ^ 2 + 2 * t * ⟪W₁, v⟫_ℝ) (2 * ⟪W₁, v⟫_ℝ) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t * ⟪W₁, v⟫_ℝ) (2 * 1 * ⟪W₁, v⟫_ℝ) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪W₁, v⟫_ℝ
      have h1' : HasDerivAt (fun t : ℝ ↦ ‖W₁‖ ^ 2 + 2 * t * ⟪W₁, v⟫_ℝ)
          (0 + 2 * 1 * ⟪W₁, v⟫_ℝ) 0 := (hasDerivAt_const (0 : ℝ) (‖W₁‖ ^ 2)).add hlin
      rwa [zero_add, mul_one] at h1'
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖v‖ ^ 2) 0 0 := by
      have h2' := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)
      simpa using h2'
    have h12 : HasDerivAt (fun t : ℝ ↦ ‖W₁‖ ^ 2 + 2 * t * ⟪W₁, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)
        (2 * ⟪W₁, v⟫_ℝ + 0) 0 := h1.add h2
    rwa [add_zero] at h12
  have hW₁_pos : 0 < ‖W₁‖ := norm_pos_iff.2 hW₁
  have hW₁_sq_pos : 0 < ‖W₁‖ ^ 2 := sq_pos_of_pos hW₁_pos
  have hcomp : HasDerivAt (fun t : ℝ ↦ (‖W₁ + t • v‖ ^ 2) ^ (p / 2))
      ((p / 2) * (‖W₁‖ ^ 2) ^ (p / 2 - 1) * (2 * ⟪W₁, v⟫_ℝ)) 0 := by
    have houter := Real.hasDerivAt_rpow_const (p := p / 2) (x := ‖W₁ + (0 : ℝ) • v‖ ^ 2)
      (Or.inl (by simpa using hW₁_sq_pos.ne'))
    have hc := houter.comp 0 hderiv_sq
    rw [zero_smul, add_zero] at hc
    exact hc
  have heq_fn : (fun t : ℝ ↦ (‖W₁ + t • v‖ ^ 2) ^ (p / 2)) = fun t : ℝ ↦ ‖W₁ + t • v‖ ^ p := by
    ext t
    rw [← Real.rpow_natCast ‖W₁ + t • v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have heq_val : (p / 2) * (‖W₁‖ ^ 2) ^ (p / 2 - 1) * (2 * ⟪W₁, v⟫_ℝ) =
      p * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ := by
    rw [← Real.rpow_natCast ‖W₁‖ 2, ← Real.rpow_mul hW₁_pos.le]
    have hexp : (2 : ℝ) * (p / 2 - 1) = p - 2 := by ring
    push_cast; rw [hexp]; ring
  rw [heq_fn, heq_val] at hcomp
  exact hcomp

/-- **First variation (weak Euler–Lagrange equation) for critical Rellich–Sobolev maximizers**:
for `5 ≤ finrank ℝ E`, `0 ≤ b < 4`, and any nonzero maximizer `W₁ : DotH2 E` achieving
`∫ x, ‖x‖ ^ (-b) * |u x| ^ p = K * ‖W₁‖ ^ p`, every test direction `v : DotH2 E` satisfies
`∫ x, ‖x‖ ^ (-b) * |u x| ^ (p - 2) * u x * v x = K * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ`. -/
theorem integral_weightedRellichSobolev_first_variation
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b < 4)
    {W₁ : DotH2 E} (hW₁ : W₁ ≠ 0)
    (hmin : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₁ x| ^
        rellichSobolevExp (Module.finrank ℝ E) b =
      rellichSobolevOptimalConst E b * ‖W₁‖ ^ rellichSobolevExp (Module.finrank ℝ E) b)
    (v : DotH2 E) :
    ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₁ x| ^
        (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
        DotH2.toCriticalLp hn W₁ x * DotH2.toCriticalLp hn v x =
      rellichSobolevOptimalConst E b *
        ‖W₁‖ ^ (rellichSobolevExp (Module.finrank ℝ E) b - 2) * ⟪W₁, v⟫_ℝ := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set K : ℝ := rellichSobolevOptimalConst E b
  have hp2 : 2 < p := two_lt_rellichSobolevExp hn hb4
  have hp_pos : 0 < p := rellichSobolevExp_pos hn hb4.le
  let a : E → ℝ := DotH2.toCriticalLp hn W₁
  let c : E → ℝ := DotH2.toCriticalLp hn v
  have ha_meas : AEStronglyMeasurable a volume := Lp.aestronglyMeasurable _
  have hc_meas : AEStronglyMeasurable c volume := Lp.aestronglyMeasurable _
  let F_int : ℝ → E → ℝ := fun t x ↦ ‖x‖ ^ (-b) * |a x + t * c x| ^ p
  let F'_int : ℝ → E → ℝ :=
    fun t x ↦ ‖x‖ ^ (-b) * (p * |a x + t * c x| ^ (p - 2) * (a x + t * c x) * c x)
  let bound : E → ℝ :=
    fun x ↦ (p * 2 ^ (p - 1)) * (‖x‖ ^ (-b) * |a x| ^ p + ‖x‖ ^ (-b) * |c x| ^ p)
  have hbound_int : Integrable bound volume :=
    ((DotH2.integrable_weightedRellichSobolev hn hb0 hb4.le W₁).add
      (DotH2.integrable_weightedRellichSobolev hn hb0 hb4.le v)).const_mul (p * 2 ^ (p - 1))
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F_int t) volume := fun t ↦
    ((continuous_norm.measurable.pow_const (-b)).aestronglyMeasurable).mul
      (((ha_meas.add (hc_meas.const_mul t)).norm.aemeasurable.pow_const p).aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F'_int 0) volume := by
    have h1 : AEStronglyMeasurable (fun x : E ↦ |a x| ^ (p - 2)) volume :=
      (ha_meas.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun x : E ↦ ‖x‖ ^ (-b) * (p * |a x| ^ (p - 2) * a x * c x)) volume :=
      (continuous_norm.measurable.pow_const (-b)).aestronglyMeasurable.mul
        (((h1.const_mul p).mul ha_meas).mul hc_meas)
    simpa only [F'_int, zero_mul, add_zero] using h2
  have hderiv_pt : ∀ x : E, ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F_int s x) (F'_int t x) t := fun x t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a x + s * c x) (0 + 1 * c x) t :=
      (hasDerivAt_const t (a x)).add ((hasDerivAt_id t).mul_const (c x))
    rw [zero_add, one_mul] at hlin
    have hcomp := (hasDerivAt_abs_rpow hp2 (a x + t * c x)).comp t hlin
    exact hcomp.const_mul (‖x‖ ^ (-b))
  have hbound_pt : ∀ x : E, ∀ t ∈ ball (0 : ℝ) 1, ‖F'_int t x‖ ≤ bound x := fun x t ht ↦ by
    have ht1 : |t| < 1 := by simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using ht
    have hw_nn : 0 ≤ ‖x‖ ^ (-b) := Real.rpow_nonneg (norm_nonneg x) (-b)
    have hmerge : |a x + t * c x| ^ (p - 2) * |a x + t * c x| = |a x + t * c x| ^ (p - 1) := by
      rcases eq_or_ne (a x + t * c x) 0 with h0 | hne
      · rw [h0, abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero,
          Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
        rw [Real.rpow_add (abs_pos.2 hne), Real.rpow_one]
    have habs_F' : ‖F'_int t x‖ = ‖x‖ ^ (-b) * (p * (|a x + t * c x| ^ (p - 1) * |c x|)) := by
      dsimp only [F'_int]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, abs_mul, abs_mul, abs_mul,
        abs_of_pos hp_pos, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc ‖x‖ ^ (-b) * (p * |a x + t * c x| ^ (p - 2) * |a x + t * c x| * |c x|)
          = ‖x‖ ^ (-b) * (p * ((|a x + t * c x| ^ (p - 2) * |a x + t * c x|) * |c x|)) := by ring
        _ = ‖x‖ ^ (-b) * (p * (|a x + t * c x| ^ (p - 1) * |c x|)) := by rw [hmerge]
    rw [habs_F']
    have hle := abs_add_mul_rpow_mul_le hp2 ht1 (a x) (c x)
    calc ‖x‖ ^ (-b) * (p * (|a x + t * c x| ^ (p - 1) * |c x|))
        ≤ ‖x‖ ^ (-b) * (p * (2 ^ (p - 1) * (|a x| ^ p + |c x| ^ p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hp_pos.le) hw_nn
      _ = bound x := by dsimp [bound]; ring
  have hF0_int : Integrable (F_int 0) volume := by
    simpa only [F_int, zero_mul, add_zero] using
      DotH2.integrable_weightedRellichSobolev hn hb0 hb4.le W₁
  have hderiv_int : HasDerivAt (fun t : ℝ ↦ ∫ x : E, F_int t x) (∫ x : E, F'_int 0 x) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      (.of_forall hF_meas) hF0_int hF'_meas (.of_forall hbound_pt) hbound_int
      (.of_forall hderiv_pt)).2
  have hderiv_norm : HasDerivAt (fun t : ℝ ↦ K * ‖W₁ + t • v‖ ^ p)
      (K * (p * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ)) 0 :=
    (hasDerivAt_norm_add_smul_rpow hW₁ v).const_mul K
  let G : ℝ → ℝ := fun t ↦ (∫ x : E, F_int t x) - K * ‖W₁ + t • v‖ ^ p
  have hG_le : ∀ t : ℝ, G t ≤ 0 := fun t ↦ by
    have hae_t : (DotH2.toCriticalLp hn (W₁ + t • v) : E → ℝ) =ᵐ[volume]
        fun x ↦ a x + t * c x := by
      have h1 := Lp.coeFn_add (DotH2.toCriticalLp hn W₁) (DotH2.toCriticalLp hn (t • v))
      have h2 := Lp.coeFn_smul t (DotH2.toCriticalLp hn v)
      rw [← map_add] at h1
      rw [← map_smul] at h2
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
      rw [hx1, hx2]
    have hint_eq : ∫ x : E, F_int t x =
        ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (W₁ + t • v) x| ^ p :=
      integral_congr_ae (hae_t.symm.mono fun x hx ↦ by dsimp only [F_int] at hx ⊢; rw [hx])
    have hopt := DotH2.integral_weightedRellichSobolev_le_optimal hn hb0 hb4.le (W₁ + t • v)
    dsimp [G]; linarith
  have hG_zero : G 0 = 0 := by
    dsimp [G, F_int]
    simp only [zero_mul, add_zero, zero_smul]
    exact sub_eq_zero.2 hmin
  have hmax0 : IsLocalMax G 0 :=
    Filter.Eventually.of_forall fun t ↦ (hG_le t).trans_eq hG_zero.symm
  have hG_deriv : HasDerivAt G ((∫ x : E, F'_int 0 x) - K * (p * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ)) 0 :=
    hderiv_int.sub hderiv_norm
  have hzero_eq : (∫ x : E, F'_int 0 x) - K * (p * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ) = 0 :=
    hmax0.hasDerivAt_eq_zero hG_deriv
  have hF'_pull : ∫ x : E, F'_int 0 x =
      p * ∫ x : E, ‖x‖ ^ (-b) * |a x| ^ (p - 2) * a x * c x := by
    rw [← integral_const_mul]
    congr 1; ext x; dsimp [F'_int]; simp only [zero_mul, add_zero]; ring
  rw [hF'_pull] at hzero_eq
  have hmul_eq : p * (∫ x : E, ‖x‖ ^ (-b) * |a x| ^ (p - 2) * a x * c x) =
      p * (K * ‖W₁‖ ^ (p - 2) * ⟪W₁, v⟫_ℝ) := by linarith
  exact mul_left_cancel₀ hp_pos.ne' hmul_eq

/-- **Unit-multiplier rescaling for weak ground-state solutions**: for `5 ≤ finrank ℝ E` and
`0 ≤ b < 4`, every nonzero critical Rellich–Sobolev maximizer `W₁ : DotH2 E` admits a positive
scalar multiple `c • W₁` that remains a maximizer and solves the weak biharmonic ground-state PDE
`⟪c • W₁, v⟫_ℝ = ∫ x, ‖x‖ ^ (-b) * |u x| ^ (p - 2) * u x * v x` for all `v : DotH2 E`. -/
theorem exists_pos_smul_weak_groundState_pde
    (hn : 5 ≤ Module.finrank ℝ E) {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b < 4)
    {W₁ : DotH2 E} (hW₁ : W₁ ≠ 0)
    (hmin : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₁ x| ^
        rellichSobolevExp (Module.finrank ℝ E) b =
      rellichSobolevOptimalConst E b * ‖W₁‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) :
    ∃ c : ℝ, 0 < c ∧
      (∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (c • W₁) x| ^
          rellichSobolevExp (Module.finrank ℝ E) b =
        rellichSobolevOptimalConst E b *
          ‖c • W₁‖ ^ rellichSobolevExp (Module.finrank ℝ E) b) ∧
      ∀ v : DotH2 E, ⟪c • W₁, v⟫_ℝ =
        ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (c • W₁) x| ^
          (rellichSobolevExp (Module.finrank ℝ E) b - 2) *
          DotH2.toCriticalLp hn (c • W₁) x * DotH2.toCriticalLp hn v x := by
  let _ := Fact.mk (one_le_criticalSobolevExponent (E := E) hn)
  set p : ℝ := rellichSobolevExp (Module.finrank ℝ E) b
  set K : ℝ := rellichSobolevOptimalConst E b
  have hp2 : 2 < p := two_lt_rellichSobolevExp hn hb4
  have hp2_pos : 0 < p - 2 := sub_pos.2 hp2
  have hKpos : 0 < K := rellichSobolevOptimalConst_pos hn hb0 hb4.le
  have hW₁_pos : 0 < ‖W₁‖ := norm_pos_iff.2 hW₁
  set A : ℝ := K * ‖W₁‖ ^ (p - 2)
  have hA_pos : 0 < A := mul_pos hKpos (Real.rpow_pos_of_pos hW₁_pos _)
  set c : ℝ := A ^ (-(p - 2)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hA_pos _
  have hc_pow : c ^ (p - 2) = A⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_mul hA_pos.le, neg_mul, inv_mul_cancel₀ hp2_pos.ne', Real.rpow_neg_one]
  have hcW₁_ne : c • W₁ ≠ 0 := smul_ne_zero hc_pos.ne' hW₁
  have hcW₁_min : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (c • W₁) x| ^ p =
      K * ‖c • W₁‖ ^ p := by
    have hae_c : (DotH2.toCriticalLp hn (c • W₁) : E → ℝ) =ᵐ[volume]
        fun x ↦ c * DotH2.toCriticalLp hn W₁ x := by
      rw [map_smul]
      exact (Lp.coeFn_smul c (DotH2.toCriticalLp hn W₁)).mono fun x hx ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
    have hint_eq : ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn (c • W₁) x| ^ p =
        c ^ p * ∫ x : E, ‖x‖ ^ (-b) * |DotH2.toCriticalLp hn W₁ x| ^ p := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hae_c.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      ring
    rw [hint_eq, hmin, norm_smul, Real.norm_of_nonneg hc_pos.le,
      Real.mul_rpow hc_pos.le (norm_nonneg W₁)]
    ring
  refine ⟨c, hc_pos, hcW₁_min, fun v ↦ ?_⟩
  have hfv := integral_weightedRellichSobolev_first_variation hn hb0 hb4 hcW₁_ne hcW₁_min v
  have hcoeff : K * ‖c • W₁‖ ^ (p - 2) = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg W₁)]
    calc K * (c ^ (p - 2) * ‖W₁‖ ^ (p - 2))
        = c ^ (p - 2) * A := by dsimp [A]; ring
      _ = A⁻¹ * A := by rw [hc_pow]
      _ = 1 := inv_mul_cancel₀ hA_pos.ne'
  rw [hcoeff, one_mul] at hfv
  exact hfv.symm

end FirstVariation

end PaperLib.BiharmonicSchrodinger
