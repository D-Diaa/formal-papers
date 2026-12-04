/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp.ChoquetSplit
public import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp.DualSubmeasure
public import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp.ScreenedAbsorption

/-!
# Boccardo–Gallouët–Orsina Capacity Decomposition

Pure-proof under standard Lean axioms of the Boccardo–Gallouët–Orsina (1996) / Dal
Maso–Murat–Orsina–Prignet (1999)
diffuse-singular capacity decomposition for finite nonnegative Borel measures on bounded open
domains $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$), together with a quantitative
countable series decomposition of the $p$-capacity diffuse part into $W^{-1,p'}_+(\Omega)$
components with exponentially decaying $L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ residual fluxes.

## Main declarations

* `TauCeti.PDE.exists_diffuse_series_decomp`: greedy countable exhaustion and screened $p$-Laplace
  absorption decomposing any finite $p$-capacity diffuse measure $\mu_0$ on a bounded open set
  $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$) as $\mu_0|_\Omega = \sum_{k=0}^\infty \nu_k$
  with $\nu_k = f_k - \mathrm{div}\,g_k$, $0 \le f_k \in L^1(\Omega) \cap L^{p/(p-1)}(\Omega)$,
  $\int_\Omega f_k\,dx \le (\nu_k(\Omega)).\mathrm{toReal}$, and
  $\lVert g_k\rVert_{L^{p/(p-1)}(\Omega)} \le 2^{-k}$.
* `TauCeti.PDE.boccardoGallouetOrsina_capacityDecomp_proved`: pure-proof in Lean with standard
  axioms of the
  Boccardo–Gallouët–Orsina / Dal Maso–Murat–Orsina–Prignet capacity decomposition for arbitrary
  exponents $1 < p$ ($N \ge 1$, generalizing the classical $1 < p \le N$ restriction).
* `TauCeti.PDE.exists_nontrivial_capacityDecomp_volume_add_dirac_unitBall`: concrete active
  non-vacuity witness decomposing $\mathrm{volume} + \delta_0$ on the Euclidean unit ball
  $B_1(0) \subseteq \mathbb{R}^N$ with strictly positive diffuse mass $\mu_0(B_1(0)) > 0$.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Greedy $W^{-1,p'}_+$ Exhaustion of Finite Diffuse Measures -/

section GreedyExhaustion

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- Set of nonnegative Borel submeasures $\nu \le r$ supported on $\Omega$ that are $p$-capacity
diffuse and belong to $W^{-1,p'}_+(\Omega)$ in pure divergence form $\nu = -\mathrm{div}\,g_0$. -/
private def w1pDualSubmeasureSet (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (r : Measure (EuclideanSpace ℝ (Fin N))) : Set (Measure (EuclideanSpace ℝ (Fin N))) :=
  {ν | ν ≤ r ∧ ν.restrict Ω = ν ∧ IsPCapDiffuseOn p Ω ν ∧
    ∃ g₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), HasDivergenceRepOn p Ω ν 0 g₀}

private lemma zero_mem_w1pDualSubmeasureSet (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (r : Measure (EuclideanSpace ℝ (Fin N))) :
    0 ∈ w1pDualSubmeasureSet p Ω r :=
  ⟨Measure.zero_le r, Measure.restrict_zero Ω, isPCapDiffuseOn_zero p Ω,
    0, hasDivergenceRepOn_iff.mpr ⟨integrableOn_zero, MemLp.zero, fun _ _ _ _ ↦ by simp⟩⟩

private lemma w1pDualSubmeasureSet_mono (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {r₁ r₂ : Measure (EuclideanSpace ℝ (Fin N))} (hle : r₁ ≤ r₂) :
    w1pDualSubmeasureSet p Ω r₁ ⊆ w1pDualSubmeasureSet p Ω r₂ :=
  fun _ hν ↦ ⟨hν.1.trans hle, hν.2⟩

private lemma exists_half_sup_w1pDual_submeasure {r : Measure (EuclideanSpace ℝ (Fin N))}
    (hr_fin : IsFiniteMeasure r) :
    let M := sSup ((fun ν : Measure (EuclideanSpace ℝ (Fin N)) ↦ (ν Ω).toReal) ''
      w1pDualSubmeasureSet p Ω r)
    ∃ ν ∈ w1pDualSubmeasureSet p Ω r, M / 2 ≤ (ν Ω).toReal := by
  intro M
  set S := w1pDualSubmeasureSet p Ω r
  set A : Set ℝ := (fun ν : Measure (EuclideanSpace ℝ (Fin N)) ↦ (ν Ω).toReal) '' S
  have h0S : (0 : Measure (EuclideanSpace ℝ (Fin N))) ∈ S := zero_mem_w1pDualSubmeasureSet p Ω r
  have hA_ne : A.Nonempty := ⟨((0 : Measure (EuclideanSpace ℝ (Fin N))) Ω).toReal, 0, h0S, rfl⟩
  have hA_bdd : BddAbove A := ⟨(r Ω).toReal, by
    rintro _ ⟨ν, hν, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top r Ω) (hν.1 Ω)⟩
  have hM_nn : 0 ≤ M := by
    have h0A : (0 : ℝ) ∈ A := ⟨0, h0S, by simp⟩
    exact le_csSup hA_bdd h0A
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · refine ⟨0, h0S, ?_⟩
    rw [← hM0]; simp
  · have hlt : M / 2 < M := half_lt_self hM_pos
    obtain ⟨_, ⟨ν, hν, rfl⟩, hν_gt⟩ := exists_lt_of_lt_csSup hA_ne hlt
    exact ⟨ν, hν, hν_gt.le⟩

private lemma exists_greedy_w1pDual_exhaustion [NeZero N] (hp : 1 < p) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ₀ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ₀_lt : μ₀ Ω < ⊤) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀) :
    ∃ (νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (g₀Seq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      μ₀.restrict Ω = Measure.sum νSeq ∧
      (∀ k, (νSeq k).restrict Ω = νSeq k) ∧
      (∀ k, νSeq k Ω < ⊤) ∧
      (∀ k, IsPCapDiffuseOn p Ω (νSeq k)) ∧
      (∀ k, HasDivergenceRepOn p Ω (νSeq k) 0 (g₀Seq k)) ∧
      Summable (fun k ↦ (νSeq k Ω).toReal) := by
  let step : {r : Measure (EuclideanSpace ℝ (Fin N)) //
      IsFiniteMeasure r ∧ r.restrict Ω = r ∧ IsPCapDiffuseOn p Ω r} →
      {r : Measure (EuclideanSpace ℝ (Fin N)) //
        IsFiniteMeasure r ∧ r.restrict Ω = r ∧ IsPCapDiffuseOn p Ω r} ×
      Measure (EuclideanSpace ℝ (Fin N)) := fun ⟨r, hr_fin, hr_rest, hr_diff⟩ ↦
    let hex := exists_half_sup_w1pDual_submeasure (p := p) (Ω := Ω) hr_fin
    let ν := Classical.choose hex
    have hν : ν ∈ w1pDualSubmeasureSet p Ω r := (Classical.choose_spec hex).1
    let r' := r - ν
    have hr'_fin : IsFiniteMeasure r' := isFiniteMeasure_of_le r Measure.sub_le
    have hr'_rest : r'.restrict Ω = r' := by
      have : IsFiniteMeasure ν := isFiniteMeasure_of_le r hν.1
      refine Measure.ext fun A hAm ↦ ?_
      rw [Measure.restrict_apply hAm, Measure.sub_apply (hAm.inter hΩ.measurableSet) hν.1,
        Measure.sub_apply hAm hν.1, ← Measure.restrict_apply hAm, ← Measure.restrict_apply hAm,
        hr_rest, hν.2.1]
    have hr'_diff : IsPCapDiffuseOn p Ω r' := isPCapDiffuseOn_sub hr_diff
    (⟨r', hr'_fin, hr'_rest, hr'_diff⟩, ν)
  let r₀ : Measure (EuclideanSpace ℝ (Fin N)) := μ₀.restrict Ω
  have hr₀_fin : IsFiniteMeasure r₀ := ⟨by simpa [r₀, Measure.restrict_apply_univ] using hμ₀_lt⟩
  have hr₀_rest : r₀.restrict Ω = r₀ := by
    dsimp only [r₀]; rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
  have hr₀_diff : IsPCapDiffuseOn p Ω r₀ := isPCapDiffuseOn_restrict hμ₀_diff
  let state : ℕ → {r : Measure (EuclideanSpace ℝ (Fin N)) //
      IsFiniteMeasure r ∧ r.restrict Ω = r ∧ IsPCapDiffuseOn p Ω r} :=
    fun k ↦ Nat.rec ⟨r₀, hr₀_fin, hr₀_rest, hr₀_diff⟩ (fun _ st ↦ (step st).1) k
  let rSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)) := fun k ↦ (state k).1
  let νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)) := fun k ↦ (step (state k)).2
  have hν_spec : ∀ k, νSeq k ∈ w1pDualSubmeasureSet p Ω (rSeq k) ∧
      sSup ((fun ν : Measure (EuclideanSpace ℝ (Fin N)) ↦ (ν Ω).toReal) ''
        w1pDualSubmeasureSet p Ω (rSeq k)) / 2 ≤ (νSeq k Ω).toReal := fun k ↦ by
    dsimp only [νSeq, rSeq, step]
    exact Classical.choose_spec (exists_half_sup_w1pDual_submeasure (p := p) (Ω := Ω)
      (state k).2.1)
  have hle : ∀ k, νSeq k ≤ rSeq k := fun k ↦ (hν_spec k).1.1
  have hrec : ∀ k, rSeq (k + 1) = rSeq k - νSeq k := fun _ ↦ rfl
  obtain ⟨hr_fin, hν_fin, -, -, hsum_le, hsum_univ, -, htend_univ, -, hrem_le⟩ :=
    measure_sub_rec_properties hr₀_fin hle hrec
  have hν_univ_eq : ∀ k, νSeq k univ = νSeq k Ω := fun k ↦ by
    have hrest := (hν_spec k).1.2.1
    calc νSeq k univ = (νSeq k).restrict Ω univ := by rw [hrest]
      _ = νSeq k Ω := Measure.restrict_apply_univ Ω
  have hsum_Ω : Summable (fun k ↦ (νSeq k Ω).toReal) := by
    simpa only [hν_univ_eq] using hsum_univ
  have htend_Ω : Tendsto (fun k ↦ (νSeq k Ω).toReal) atTop (𝓝 0) := by
    simpa only [hν_univ_eq] using htend_univ
  set rInf := rSeq 0 - Measure.sum νSeq
  have hrInf_zero : rInf = 0 := by
    have hrInf_le_r0 : rInf ≤ rSeq 0 := Measure.sub_le
    have hrInf_rest : rInf.restrict Ω = rInf := by
      have : IsFiniteMeasure (Measure.sum νSeq) := isFiniteMeasure_of_le (rSeq 0) hsum_le
      have hr0_rest : (rSeq 0).restrict Ω = rSeq 0 := hr₀_rest
      have hsum_rest : (Measure.sum νSeq).restrict Ω = Measure.sum νSeq := by
        rw [Measure.restrict_sum νSeq hΩ.measurableSet]
        exact congrArg Measure.sum (funext fun k ↦ (hν_spec k).1.2.1)
      refine Measure.ext fun A hAm ↦ ?_
      rw [Measure.restrict_apply hAm, Measure.sub_apply (hAm.inter hΩ.measurableSet) hsum_le,
        Measure.sub_apply hAm hsum_le, ← Measure.restrict_apply hAm,
        ← Measure.restrict_apply hAm, hr0_rest, hsum_rest]
    have hrInf_diff : IsPCapDiffuseOn p Ω rInf := isPCapDiffuseOn_sub hr₀_diff
    have hrInf_lt : rInf Ω < ⊤ := (hrInf_le_r0 Ω).trans_lt (measure_lt_top (rSeq 0) Ω)
    have hrInf_Ω_zero : rInf Ω = 0 := by
      by_contra hne
      have hpos : 0 < rInf Ω := pos_iff_ne_zero.mpr hne
      obtain ⟨ν, g, hν_le, -, hν_rest, hν_pos, hν_diff, hν_rep⟩ :=
        exists_pos_w1pDual_submeasure hp hΩ hΩb hrInf_diff hpos hrInf_lt
      have hν_mem_Inf : ν ∈ w1pDualSubmeasureSet p Ω rInf :=
        ⟨hν_le, hν_rest, hν_diff, g, hν_rep⟩
      have hν_lt_top : ν Ω < ⊤ := (hν_le Ω).trans_lt hrInf_lt
      have hν_toReal_pos : 0 < (ν Ω).toReal :=
        ENNReal.toReal_pos hν_pos.ne' hν_lt_top.ne
      have hle_every_k : ∀ k, (ν Ω).toReal / 2 ≤ (νSeq k Ω).toReal := fun k ↦ by
        have hν_mem_k : ν ∈ w1pDualSubmeasureSet p Ω (rSeq k) :=
          w1pDualSubmeasureSet_mono p Ω (hrem_le k) hν_mem_Inf
        have hbdd_k : BddAbove
            ((fun τ : Measure (EuclideanSpace ℝ (Fin N)) ↦ (τ Ω).toReal) ''
              w1pDualSubmeasureSet p Ω (rSeq k)) := ⟨(rSeq k Ω).toReal, by
          rintro _ ⟨τ, hτ, rfl⟩
          exact ENNReal.toReal_mono (let _ := hr_fin k; measure_ne_top (rSeq k) Ω) (hτ.1 Ω)⟩
        have hle_sup : (ν Ω).toReal ≤
            sSup ((fun τ : Measure (EuclideanSpace ℝ (Fin N)) ↦ (τ Ω).toReal) ''
              w1pDualSubmeasureSet p Ω (rSeq k)) :=
          le_csSup hbdd_k ⟨ν, hν_mem_k, rfl⟩
        exact (div_le_div_of_nonneg_right hle_sup (by norm_num)).trans (hν_spec k).2
      have hle_zero : (ν Ω).toReal / 2 ≤ 0 :=
        ge_of_tendsto htend_Ω (Eventually.of_forall hle_every_k)
      linarith
    rw [← hrInf_rest, Measure.restrict_eq_zero.mpr hrInf_Ω_zero]
  have hr0_eq : rSeq 0 = Measure.sum νSeq :=
    measure_eq_sum_of_sub_rec hr₀_fin hle hrec hrInf_zero
  choose g₀Seq hg₀Seq using fun k ↦ (hν_spec k).1.2.2.2
  exact ⟨νSeq, g₀Seq, hr0_eq, fun k ↦ (hν_spec k).1.2.1,
    fun k ↦ (let _ := hν_fin k; measure_lt_top (νSeq k) Ω),
    fun k ↦ (hν_spec k).1.2.2.1, hg₀Seq, hsum_Ω⟩

end GreedyExhaustion

/-! ### 2. Quantitative Diffuse Series Decomposition and BGO Capacity Decomposition -/

section MainTheorems

/-- **Quantitative countable series decomposition of finite $p$-capacity diffuse measures.**
For $N \ge 1$, $1 < p$, a bounded open set $\Omega \subseteq \mathbb{R}^N$, and any Borel measure
$\mu_0$ on $\mathbb{R}^N$ with $\mu_0(\Omega) < \infty$ that is $p$-capacity diffuse on $\Omega$,
there exist a sequence of Borel measures $(\nu_k)_{k \in \mathbb{N}}$, nonnegative functions
$f_k \in L^1(\Omega) \cap L^{p/(p-1)}(\Omega)$, and vector fields
$g_k \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ such that $\mu_0|_\Omega = \sum_{k=0}^\infty \nu_k$,
each $\nu_k$ satisfies $\nu_k|_\Omega = \nu_k$, `IsPCapDiffuseOn p Ω (ν_k)`, and
`HasDivergenceRepOn p Ω (ν_k) (f_k) (g_k)`, together with the quantitative mass and flux bounds
$\int_\Omega f_k\,dx \le (\nu_k(\Omega)).\mathrm{toReal}$ and
$\lVert g_k\rVert_{L^{p/(p-1)}(\Omega)} \le 2^{-k}$. -/
theorem exists_diffuse_series_decomp {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ₀ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hμ₀ : μ₀ Ω < ⊤) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀) :
    ∃ (νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      μ₀.restrict Ω = Measure.sum νSeq ∧
      (∀ k, (νSeq k).restrict Ω = νSeq k) ∧
      (∀ k, IsPCapDiffuseOn p Ω (νSeq k)) ∧
      (∀ k, HasDivergenceRepOn p Ω (νSeq k) (fSeq k) (gSeq k)) ∧
      (∀ k x, 0 ≤ fSeq k x) ∧
      (∀ k, IntegrableOn (fSeq k) Ω volume) ∧
      (∀ k, MemLp (fSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) ∧
      (∀ k, ∫ x in Ω, fSeq k x ∂volume ≤ (νSeq k Ω).toReal) ∧
      (∀ k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤
        ((2 : ℝ≥0∞) ^ k)⁻¹) := by
  obtain ⟨νSeq, g₀Seq, hsum_eq, hν_rest, hν_lt, hν_diff, hrep₀, _⟩ :=
    exists_greedy_w1pDual_exhaustion hp hΩ hΩb hμ₀ hμ₀_diff
  have hex_abs : ∀ k : ℕ, ∃ (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasDivergenceRepOn p Ω (νSeq k) f g ∧
      (∀ x, 0 ≤ f x) ∧
      IntegrableOn f Ω volume ∧
      MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
      ∫ x in Ω, f x ∂volume ≤ (νSeq k Ω).toReal ∧
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ :=
    fun k ↦ by
      have hε_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      obtain ⟨f, g, hfg, hf_nn, hf_int, hf_lp, hf_mass, hg_norm⟩ :=
        exists_screened_divergence_absorption hp hΩ hΩb (hν_lt k) (hν_diff k) (hrep₀ k) hε_pos
      have hpow_eq : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat, ENNReal.inv_pow]
      exact ⟨f, g, hfg, hf_nn, hf_int, hf_lp, hf_mass, hpow_eq ▸ hg_norm⟩
  choose fSeq gSeq hfg hf_nn hf_int hf_lp hf_mass hg_norm using hex_abs
  exact ⟨νSeq, fSeq, gSeq, hsum_eq, hν_rest, hν_diff, hfg, hf_nn, hf_int, hf_lp, hf_mass, hg_norm⟩

/-- **Boccardo–Gallouët–Orsina / Dal Maso–Murat–Orsina–Prignet capacity decomposition**
(pure-proof under standard Lean axioms): for every dimension $N \ge 1$ and exponent $1 < p$
(generalizing the classical
$1 < p \le N$ restriction), every Borel measure $\mu$ on $\mathbb{R}^N$ with $\mu(\Omega) < \infty$
on a bounded open set $\Omega \subseteq \mathbb{R}^N$ admits a decomposition
$\mu|_\Omega = \mu_0|_\Omega + \mu_s|_\Omega$ into a finite $p$-capacity diffuse measure
$\mu_0 = f - \mathrm{div}\,g$ ($f \in L^1(\Omega)$, $g \in L^{p/(p-1)}(\Omega; \mathbb{R}^N)$) and
a finite $p$-capacity concentrated measure $\mu_s$.

References: L. Boccardo, T. Gallouët & L. Orsina, *Ann. Inst. H. Poincaré Anal. Non Linéaire*
13 (1996), 539–551; G. Dal Maso, F. Murat, L. Orsina & A. Prignet, *Ann. Scuola Norm. Sup. Pisa
Cl. Sci.* (4) 28 (1999), 741–808. -/
theorem boccardoGallouetOrsina_capacityDecomp_proved {N : ℕ} [NeZero N] {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) :
    ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsCapacityDecomp p Ω μ μ₀ μs f g := by
  obtain ⟨μ₀, μs, hsplit, hfin₀, hfin_s, hdiff₀, hconc_s, hμ₀_rest, _⟩ :=
    exists_pcap_diffuse_concentrated_split hp1 hΩ hμ
  have hμ₀_lt : μ₀ Ω < ⊤ := by
    have h := hfin₀.measure_univ_lt_top
    rwa [Measure.restrict_apply_univ] at h
  obtain ⟨νSeq, fSeq, gSeq, hsum_eq, _, _, hrep_seq, hf_nn, hf_int, _, hf_mass, hg_norm⟩ :=
    exists_diffuse_series_decomp hp1 hΩ hΩb hμ₀_lt hdiff₀
  have hsum_Ω_lt : (Measure.sum νSeq) Ω < ⊤ := by
    rw [← hsum_eq, Measure.restrict_apply_self]
    exact hμ₀_lt
  have hν_sum_real : Summable (fun k ↦ (νSeq k Ω).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [← Measure.sum_apply νSeq hΩ.measurableSet]
    exact hsum_Ω_lt.ne
  have hf_lint_sum : ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume < ⊤ := by
    have hle : ∀ k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume ≤ ENNReal.ofReal ((νSeq k Ω).toReal) :=
      fun k ↦ by
        have heq :
            ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume = ENNReal.ofReal (∫ x in Ω, fSeq k x ∂volume) := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)]
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hf_nn k x))
        rw [heq]
        exact ENNReal.ofReal_le_ofReal (hf_mass k)
    calc ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume
        ≤ ∑' k, ENNReal.ofReal ((νSeq k Ω).toReal) := tsum_le_tsum hle
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hν_sum_real]
        exact ENNReal.ofReal_lt_top
  have hg_eLp_sum :
      ∑' k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) < ⊤ := by
    have hgeom : ∑' k : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ < ⊤ := by
      have hconv : (fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ k)⁻¹) = fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k :=
        funext fun _ ↦ ENNReal.inv_pow
      rw [hconv, ENNReal.tsum_geometric ((2 : ℝ≥0∞)⁻¹)]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by simp [← one_div, ENNReal.sub_half]
      rw [hsub, inv_inv]
      exact ENNReal.ofNat_lt_top
    exact (tsum_le_tsum hg_norm).trans_lt hgeom
  obtain ⟨_, _, hrep_sum⟩ :=
    hasDivergenceRepOn_sum hp1 hΩ.measurableSet hΩb hrep_seq hf_lint_sum hg_eLp_sum hsum_Ω_lt
  have hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ (fun x ↦ ∑' k, fSeq k x)
      (fun x ↦ ∑' k, gSeq k x) := by
    rw [← hsum_eq, hμ₀_rest] at hrep_sum
    exact hrep_sum
  exact ⟨μ₀, μs, fun x ↦ ∑' k, fSeq k x, fun x ↦ ∑' k, gSeq k x,
    isCapacityDecomp_iff.mpr ⟨hsplit, hfin₀, hfin_s, hdiff₀, hrep_μ₀, hconc_s⟩⟩

/-- Active non-vacuity witness for `boccardoGallouetOrsina_capacityDecomp_proved` on the unit ball
$B_1(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$): the mixed measure
$\mu = \mathrm{volume} + \delta_0$ admits a full capacity decomposition
$\mu|_{B_1(0)} = \mu_0|_{B_1(0)} + \mu_s|_{B_1(0)}$ with strictly positive diffuse mass
$\mu_0(B_1(0)) > 0$. -/
theorem exists_nontrivial_capacityDecomp_volume_add_dirac_unitBall {N : ℕ} [NeZero N] {p : ℝ}
    (hp1 : 1 < p) :
    let B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
    let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume + Measure.dirac 0
    ∃ (μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsCapacityDecomp p B₁ μ μ₀ μs f g ∧ 0 < μ₀ B₁ := by
  intro B₁ μ
  have hfin : μ B₁ < ⊤ := by
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨Metric.isBounded_ball.measure_lt_top, measure_lt_top _ _⟩
  obtain ⟨μ₀, μs, f, g, hdecomp⟩ :=
    boccardoGallouetOrsina_capacityDecomp_proved hp1 Metric.isOpen_ball Metric.isBounded_ball hfin
  obtain ⟨μ₀', μs', hsplit', _, _, hdiff', hconc', hrest₀', _, hpos'⟩ :=
    exists_pcap_diffuse_concentrated_split_volume_add_dirac_pos (N := N) hp1
  rcases isCapacityDecomp_iff.mp hdecomp with ⟨hsplit, _, _, hdiff, _, hconc⟩
  have huniq := isPCapDiffuse_concentrated_restrict_unique (zero_lt_one.trans hp1)
    hsplit hsplit' hdiff hdiff' hconc hconc'
  have hμ₀_pos : 0 < μ₀ B₁ := by
    have heq : (μ₀.restrict B₁) B₁ = (μ₀'.restrict B₁) B₁ :=
      congrArg (fun τ : Measure _ ↦ τ B₁) huniq.1
    rw [Measure.restrict_apply_self, hrest₀'] at heq
    exact hpos'.trans_le (heq ▸ le_rfl)
  exact ⟨μ₀, μs, f, g, hdecomp, hμ₀_pos⟩

end MainTheorems

end TauCeti.PDE
