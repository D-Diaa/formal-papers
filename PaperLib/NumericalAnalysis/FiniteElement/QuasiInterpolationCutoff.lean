module

public import PaperLib.NumericalAnalysis.FiniteElement.MultiscaleVariational

/-!
# Quasi-Interpolation Stability and Localized Fine-Scale Cutoff Bounds

This module provides universe-polymorphic inner-product-space and Hilbert-space formulations of
two standard ingredients in Localized Orthogonal Decomposition (LOD) and Variational Multiscale
(VMS) finite element analysis:

1. **Quasi-interpolation stability (`FiniteElement.QuasiInterpolationStabilityHypothesis`)**:
   existence of a bounded linear coarse quasi-interpolant `I_h : V →L[ℝ] V_h` with `L^2`-type
   approximation error `‖ι (v - I_h v)‖ ≤ C_I * h * ‖v‖`, which yields the fine-scale
   Poincaré-type inequality `‖ι w‖ ≤ C_I * h * ‖w‖` on `V_f = ker(coarseL2Proj)` (Clément 1975;
   Scott and Zhang 1990).
2. **Localized fine-scale cutoff stability (`FiniteElement.LocalFineScaleCutoffHypothesis`)**:
   annular cutoff stability and localized corrector truncation bounds in terms of patch-complement
   energy seminorms (Målqvist and Peterseim 2014; Peterseim 2017).

## References

* P. Clément, *Approximation by finite element functions using local regularization*,
  RAIRO Anal. Numér. 9(R2):77–84, 1975.
* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54(190):483–493, 1990.
* A. Målqvist and D. Peterseim, *Localization of elliptic multiscale problems*,
  Math. Comp. 83(290):2583–2603, 2014.
* D. Peterseim, *Variational multiscale stabilization and the exponential decay of fine-scale
  correctors*, ESAIM Math. Model. Numer. Anal. 51(4):1341–1362, 2017.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace

universe u v

section QuasiInterpolation

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quasi-interpolation approximation hypothesis for a coarse subspace `V_h ≤ V` at mesh
parameter `h > 0` with respect to a continuous linear map `ι : V →L[ℝ] H` (Clément 1975;
Scott and Zhang 1990): there exists a bounded linear quasi-interpolant `I_h : V →L[ℝ] V_h` such
that `‖ι (v - I_h v)‖ ≤ C_I * h * ‖v‖` for all `v : V`. -/
def QuasiInterpolationStabilityHypothesis
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) (C_I h : ℝ) : Prop :=
  0 < C_I ∧ 0 < h ∧
    ∃ I_h : V →L[ℝ] V_h, ∀ v : V, ‖ι (v - (I_h v : V))‖ ≤ C_I * h * ‖v‖

/-- Definitional characterization of `QuasiInterpolationStabilityHypothesis`. -/
theorem quasiInterpolationStabilityHypothesis_iff
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) (C_I h : ℝ) :
    QuasiInterpolationStabilityHypothesis ι V_h C_I h ↔
      0 < C_I ∧ 0 < h ∧
        ∃ I_h : V →L[ℝ] V_h, ∀ v : V, ‖ι (v - (I_h v : V))‖ ≤ C_I * h * ‖v‖ :=
  Iff.rfl

/-- Fine-scale `L^2`-type Poincaré inequality on `V_f = fineScaleSubmodule ι hι V_h` deduced from
`QuasiInterpolationStabilityHypothesis`: every `w ∈ V_f` satisfies `‖ι w‖ ≤ C_I * h * ‖w‖`. -/
theorem norm_le_mul_norm_of_mem_fineScaleSubmodule
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    {C_I h : ℝ} (hqi : QuasiInterpolationStabilityHypothesis ι V_h C_I h)
    {w : V} (hw : w ∈ fineScaleSubmodule ι hι V_h) :
    ‖ι w‖ ≤ C_I * h * ‖w‖ := by
  rcases hqi with ⟨_, _, I_h, hI⟩
  have horth : ⟪ι w, ι (I_h w : V)⟫_ℝ = 0 :=
    (mem_fineScaleSubmodule_iff ι hι V_h w).mp hw (I_h w : V) (I_h w).2
  have hsq : ‖ι w‖ ^ 2 ≤ ‖ι (w - (I_h w : V))‖ ^ 2 := by
    rw [map_sub, norm_sub_sq_real, horth]
    nlinarith [sq_nonneg ‖ι (I_h w : V)‖]
  have hle : ‖ι w‖ ≤ ‖ι (w - (I_h w : V))‖ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  exact hle.trans (hI w)

end QuasiInterpolation

section LocalizedCutoff

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Localized fine-scale cutoff stability and corrector truncation hypothesis on a family of
coarse basis elements `{ψ_i | i : ι_idx}` with nested patch submodules `W_patch i k ≤ V` and
patch-complement energy seminorms `E_compl i m : V → ℝ` (Målqvist and Peterseim 2014,
Lemmas 3.3 & 3.6; Peterseim 2017, Lemma 3.3 & Theorem 3.5):
1. `0 < C_stab` and `0 < C_cut`;
2. (*Annular cutoff stability*): for every index `i` and layer `m ≥ 1`, the global fine-scale
   corrector `φ_i = fineScaleCorrector ha_coer ι hι V_h (ψ i)` satisfies
   `E_compl i (m + 1) φ_i ^ 2 ≤ C_stab * (E_compl i m φ_i ^ 2 - E_compl i (m + 3) φ_i ^ 2)`;
3. (*Localized truncation bound*): for every index `i`, oversampling `k ≥ 4`, and localized
   corrector `φ_{i,k} ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k` satisfying
   `∀ w ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k, a φ_{i,k} w = -a (ψ i : V) w`,
   `Real.sqrt (a (φ_i - φ_{i,k}) (φ_i - φ_{i,k})) ≤ C_cut * E_compl i (k - 2) φ_i`. -/
def LocalFineScaleCutoffHypothesis
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha_coer : IsCoercive a)
    {ι_idx : Type*} (ψ : ι_idx → V_h)
    (W_patch : ι_idx → ℕ → Submodule ℝ V)
    (E_compl : ι_idx → ℕ → V → ℝ)
    (C_stab C_cut : ℝ) : Prop :=
  0 < C_stab ∧ 0 < C_cut ∧
    (∀ (i : ι_idx) (m : ℕ), 1 ≤ m →
      let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
      E_compl i (m + 1) φ_i ^ 2 ≤ C_stab * (E_compl i m φ_i ^ 2 - E_compl i (m + 3) φ_i ^ 2)) ∧
    (∀ (i : ι_idx) (k : ℕ), 4 ≤ k →
      ∀ (φ_ik : V), φ_ik ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k →
        (∀ w ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k, a φ_ik w = -a (ψ i : V) w) →
        let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
        Real.sqrt (a (φ_i - φ_ik) (φ_i - φ_ik)) ≤ C_cut * E_compl i (k - 2) φ_i)

/-- Definitional characterization of `LocalFineScaleCutoffHypothesis`. -/
theorem localFineScaleCutoffHypothesis_iff
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha_coer : IsCoercive a)
    {ι_idx : Type*} (ψ : ι_idx → V_h)
    (W_patch : ι_idx → ℕ → Submodule ℝ V)
    (E_compl : ι_idx → ℕ → V → ℝ)
    (C_stab C_cut : ℝ) :
    LocalFineScaleCutoffHypothesis ι hι V_h a ha_coer ψ W_patch E_compl C_stab C_cut ↔
      0 < C_stab ∧ 0 < C_cut ∧
        (∀ (i : ι_idx) (m : ℕ), 1 ≤ m →
          let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
          E_compl i (m + 1) φ_i ^ 2 ≤
            C_stab * (E_compl i m φ_i ^ 2 - E_compl i (m + 3) φ_i ^ 2)) ∧
        (∀ (i : ι_idx) (k : ℕ), 4 ≤ k →
          ∀ (φ_ik : V), φ_ik ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k →
            (∀ w ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k, a φ_ik w = -a (ψ i : V) w) →
            let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
            Real.sqrt (a (φ_i - φ_ik) (φ_i - φ_ik)) ≤ C_cut * E_compl i (k - 2) φ_i) :=
  Iff.rfl

/-- One-step Widman hole-filling contraction deduced from `LocalFineScaleCutoffHypothesis`
for monotone patch-complement energies `E_compl i (m + 3) φ ≤ E_compl i (m + 1) φ`:
`E_compl i (m + 3) φ_i ^ 2 ≤ (C_stab / (1 + C_stab)) * E_compl i m φ_i ^ 2`. -/
theorem annular_energy_contraction_of_cutoff
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha_coer : IsCoercive a)
    {ι_idx : Type*} (ψ : ι_idx → V_h)
    (W_patch : ι_idx → ℕ → Submodule ℝ V)
    (E_compl : ι_idx → ℕ → V → ℝ)
    {C_stab C_cut : ℝ}
    (hcut : LocalFineScaleCutoffHypothesis ι hι V_h a ha_coer ψ W_patch E_compl C_stab C_cut)
    (hnonneg : ∀ i m v, 0 ≤ E_compl i m v)
    (hanti : ∀ i m v, E_compl i (m + 3) v ≤ E_compl i (m + 1) v)
    (i : ι_idx) (m : ℕ) (hm : 1 ≤ m) :
    let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
    E_compl i (m + 3) φ_i ^ 2 ≤ (C_stab / (1 + C_stab)) * E_compl i m φ_i ^ 2 := by
  dsimp only
  obtain ⟨hCstab, _, hann, _⟩ := hcut
  set φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
  have h1 : E_compl i (m + 3) φ_i ^ 2 ≤ E_compl i (m + 1) φ_i ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (hnonneg i (m + 3) φ_i), abs_of_nonneg (hnonneg i (m + 1) φ_i)]
      exact hanti i m φ_i)
  have h2 := h1.trans (hann i m hm)
  have h1C : 0 < 1 + C_stab := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1C]
  linarith

end LocalizedCutoff

end FiniteElement

end
