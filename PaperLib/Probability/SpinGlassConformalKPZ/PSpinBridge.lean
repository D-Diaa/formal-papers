module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinSplit

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Truncated Mixed $p$-Spin Cavity Splitting Bridge and Block Telescoping

Splits the quenched log-partition increment `log Z_{N,m+1} - log Z_{N,m}` for truncated mixed
$p$-spin models into cavity `Z` and `Y` Gaussian expectations, applies
`abs_integral_pspinCavityPolyMap_sub_cavity_le` to upper bound the expected `pspinCavityPolyMap`
under `pspinExtOverlapLawAt`, and telescopes over mesoscopic blocks of length `cavStepSize N`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace Polynomial

namespace ProbabilityTheory

section BridgeHelpers

/-- Constant unit weight on `Unit` for specializing `pspinExtPartition` to canonical Ising. -/
def pspinUnitW : Unit → ℝ := fun _ ↦ 1

lemma pspinUnitW_nonneg : ∀ a : Unit, 0 ≤ pspinUnitW a := fun _ ↦ zero_le_one

lemma sum_pspinUnitW : ∑ a : Unit, pspinUnitW a = 1 := by simp [pspinUnitW]

/-- External-field Hamiltonian `F₀` on `Fin M → Bool` for specializing `pspinExtPartition`. -/
def pspinFieldF0 (M : ℕ) (h : ℝ) (σ : Fin M → Bool) (_ : Unit) : ℝ :=
  h * ∑ i : Fin M, isingSpin (σ i)

private lemma abs_log_sum_mul_two_cosh_le' {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1)
    (h : ℝ) (z : S → ℝ) :
    |Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h)))| ≤
      Real.log 2 + |h| + ∑ s : S, |z s| := by
  let C : ℝ := |h| + ∑ s : S, |z s|
  have hlow_pt (s : S) : 2 ≤ 2 * Real.cosh (z s + h) := by
    linarith [Real.one_le_cosh (z s + h)]
  have hup_pt (s : S) : 2 * Real.cosh (z s + h) ≤ 2 * Real.exp C := by
    have hz_le : |z s| ≤ ∑ τ : S, |z τ| :=
      Finset.single_le_sum (fun τ _ ↦ abs_nonneg (z τ)) (Finset.mem_univ s)
    have h1 : z s + h ≤ C := by dsimp only [C]; linarith [le_abs_self (z s), le_abs_self h]
    have h2 : -(z s + h) ≤ C := by dsimp only [C]; linarith [neg_le_abs (z s), neg_le_abs h]
    rw [Real.cosh_eq]
    have hexp1 := Real.exp_le_exp.mpr h1
    have hexp2 := Real.exp_le_exp.mpr h2
    linarith
  have hlow : 2 ≤ ∑ s : S, w s * (2 * Real.cosh (z s + h)) := by
    calc (2 : ℝ) = ∑ s : S, w s * 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ s : S, w s * (2 * Real.cosh (z s + h)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * (2 * Real.cosh (z s + h)) ≤ 2 * Real.exp C := by
    calc ∑ s : S, w s * (2 * Real.cosh (z s + h))
        ≤ ∑ s : S, w s * (2 * Real.exp C) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = 2 * Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hlog_lo : 0 ≤ Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) :=
    Real.log_nonneg (by linarith)
  have hlog_hi : Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) ≤ Real.log 2 + C := by
    have h1 := Real.log_le_log (by linarith) hup
    rwa [Real.log_mul two_ne_zero (Real.exp_ne_zero C), Real.log_exp] at h1
  rw [abs_of_nonneg hlog_lo]
  exact show Real.log (∑ s : S, w s * (2 * Real.cosh (z s + h))) ≤
    Real.log 2 + |h| + ∑ s : S, |z s| by dsimp only [C] at hlog_hi; linarith

private lemma abs_log_sum_mul_exp_le' {S : Type*} [Fintype S]
    {w : S → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : S, w s = 1) (y : S → ℝ) :
    |Real.log (∑ s : S, w s * Real.exp (y s))| ≤ ∑ s : S, |y s| := by
  let C : ℝ := ∑ s : S, |y s|
  have hlow_pt (s : S) : Real.exp (-C) ≤ Real.exp (y s) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := neg_abs_le (y s)
    have h2 := Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)
    dsimp only [C]; linarith
  have hup_pt (s : S) : Real.exp (y s) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((le_abs_self (y s)).trans
      (Finset.single_le_sum (fun τ _ ↦ abs_nonneg (y τ)) (Finset.mem_univ s)))
  have hlow : Real.exp (-C) ≤ ∑ s : S, w s * Real.exp (y s) := by
    calc Real.exp (-C) = ∑ s : S, w s * Real.exp (-C) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ s : S, w s * Real.exp (y s) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hlow_pt s) (hw_nn s)
  have hup : ∑ s : S, w s * Real.exp (y s) ≤ Real.exp C := by
    calc ∑ s : S, w s * Real.exp (y s)
        ≤ ∑ s : S, w s * Real.exp C :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hup_pt s) (hw_nn s)
      _ = Real.exp C := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsum_pos : 0 < ∑ s : S, w s * Real.exp (y s) := lt_of_lt_of_le (Real.exp_pos _) hlow
  have h1 := Real.log_le_log (Real.exp_pos _) hlow
  have h2 := Real.log_le_log hsum_pos hup
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

private lemma cov_prod_fst' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₁ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₁) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.1, fun ω : Ω₁ × Ω₂ ↦ Y ω.1; P₁.prod P₂] = cov[X, Y; P₁] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.fst) := by
    rw [(measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_fst.aemeasurable,
    (measurePreserving_fst (μ := P₁) (ν := P₂)).map_eq]

private lemma cov_prod_snd' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X Y : Ω₂ → ℝ} (hX : AEMeasurable X P₂) (hY : AEMeasurable Y P₂) :
    cov[fun ω : Ω₁ × Ω₂ ↦ X ω.2, fun ω : Ω₁ × Ω₂ ↦ Y ω.2; P₁.prod P₂] = cov[X, Y; P₂] := by
  have hX' : AEStronglyMeasurable X ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hX.aestronglyMeasurable
  have hY' : AEStronglyMeasurable Y ((P₁.prod P₂).map Prod.snd) := by
    rw [(measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]; exact hY.aestronglyMeasurable
  rw [← covariance_map_fun hX' hY' measurable_snd.aemeasurable,
    (measurePreserving_snd (μ := P₁) (ν := P₂)).map_eq]

lemma integrable_log_pspinExtPartition_x (N m K : ℕ) (β_eff : ℕ → ℝ) (h s : ℝ)
    (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    Integrable (fun x : IdxK (N + m) K → ℝ ↦
      Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u x z))
      (canonMeasureK (N + m) K) := by
  let b (σ : Fin (N + m) → Bool) : ℝ :=
    pspinFieldF0 (N + m) h σ () + pertHamiltonian s u z (pertExtSpinRestr σ)
  let A (σ : Fin (N + m) → Bool) (p : IdxK (N + m) K) : ℝ := coeffK (N + m) K β_eff σ p
  have heq (x : IdxK (N + m) K → ℝ) :
      Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u x z) =
        Real.log (∑ σ : Fin (N + m) → Bool, Real.exp (b σ + ∑ p, A σ p * x p)) := by
    congr 1
    rw [pspinExtPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Fintype.sum_unique, pspinUnitW, one_mul, canonHamiltonianK_def]
    congr 1; dsimp only [b, A]; ring
  simp_rw [heq, canonMeasureK_def]
  exact integrable_log_sum_exp_of_hasGaussianLaw b (hasGaussianLaw_linComb_pi A)

lemma integrable_log_pspinExtPartition_xz (N m K : ℕ) (β_eff : ℕ → ℝ) (h s : ℝ)
    (u : Fin N → ℝ) :
    Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u q.1 q.2))
      (pspinExtXZMeasure N m K) := by
  have hcont : Continuous
      (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log
          (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u q.1 q.2)) := by
    refine Continuous.log ?_ fun q ↦
      (pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 (N + m) h) s u q.1 q.2).ne'
    simp_rw [pspinExtPartition_def, Fintype.sum_unique, pspinUnitW, one_mul, canonHamiltonianK_def]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    have h1 : Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ p : IdxK (N + m) K, coeffK (N + m) K β_eff σ p * q.1 p) :=
      continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_apply p).comp continuous_fst)
    have h2 : Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        pertHamiltonian s u q.2 (pertExtSpinRestr σ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
          continuous_snd))
    exact (h1.add continuous_const).add h2
  let C (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    (∑ p : IdxK (N + m) K, |coeffK (N + m) K β_eff (fun _ ↦ true) p| * |q.1 p|) +
      |h| * ((N + m : ℕ) : ℝ) +
      |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|)
  have hx_int (p : IdxK (N + m) K) :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ |q.1 p|)
        (pspinExtXZMeasure N m K) := by
    have hmp := measurePreserving_eval (fun _ : IdxK (N + m) K ↦ gaussianReal 0 1) p
    have h1 : Integrable (fun x : IdxK (N + m) K → ℝ ↦ |x p|) (canonMeasureK (N + m) K) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_fst (pertCouplingMeasure N N)
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ |q.2 idx|)
        (pspinExtXZMeasure N m K) := by
    have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
    have h1 : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|) (pertCouplingMeasure N N) :=
      (hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 2 (by simp)).integrable one_le_two)).abs
    exact h1.comp_snd (canonMeasureK (N + m) K)
  have hdom : Integrable (fun q ↦ ((N + m : ℕ) : ℝ) * Real.log 2 + C q)
      (pspinExtXZMeasure N m K) := by
    refine (integrable_const _).add ((((integrable_finsetSum Finset.univ fun p _ ↦
      (hx_int p).const_mul _).add (integrable_const _)).add ?_))
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hterm (σ : Fin (N + m) → Bool) :
      |canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ () +
        pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤ C q := by
    have hc_abs (p : IdxK (N + m) K) :
        |coeffK (N + m) K β_eff σ p| = |coeffK (N + m) K β_eff (fun _ ↦ true) p| := by
      simp only [coeffK_def, abs_mul, Finset.abs_prod, abs_isingSpin]
    have hH : |canonHamiltonianK β_eff σ q.1| ≤
        ∑ p : IdxK (N + m) K, |coeffK (N + m) K β_eff (fun _ ↦ true) p| * |q.1 p| := by
      rw [canonHamiltonianK_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
        rw [abs_mul, hc_abs p])
    have hmag : |pspinFieldF0 (N + m) h σ ()| ≤ |h| * ((N + m : ℕ) : ℝ) := by
      rw [pspinFieldF0, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    have hpert : |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1)]
      have hp_abs : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤
          (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩| := by
        rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        simp [abs_isingSpin]
      exact mul_le_mul_of_nonneg_left hp_abs (mul_nonneg (pertWeight_nonneg p.1) (abs_nonneg _))
    calc |canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ () +
            pertHamiltonian s u q.2 (pertExtSpinRestr σ)|
        ≤ |canonHamiltonianK β_eff σ q.1| + |pspinFieldF0 (N + m) h σ ()| +
            |pertHamiltonian s u q.2 (pertExtSpinRestr σ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C q := add_le_add (add_le_add hH hmag) hpert
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C q) ≤
        pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u q.1 q.2 := by
      rw [pspinExtPartition_def]
      let σ₀ : Fin (N + m) → Bool := fun _ ↦ true
      calc Real.exp (-C q)
          ≤ pspinUnitW () * Real.exp (canonHamiltonianK β_eff σ₀ q.1 +
              pspinFieldF0 (N + m) h σ₀ () +
              pertHamiltonian s u q.2 (pertExtSpinRestr σ₀)) := by
            rw [pspinUnitW, one_mul]
            exact Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm σ₀))
        _ = ∑ a : Unit, pspinUnitW a * Real.exp (canonHamiltonianK β_eff σ₀ q.1 +
              pspinFieldF0 (N + m) h σ₀ () +
              pertHamiltonian s u q.2 (pertExtSpinRestr σ₀)) := by
            simp
        _ ≤ ∑ σ : Fin (N + m) → Bool, ∑ a : Unit, pspinUnitW a * Real.exp
              (canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ a +
                pertHamiltonian s u q.2 (pertExtSpinRestr σ)) :=
            Finset.single_le_sum (f := fun σ : Fin (N + m) → Bool ↦
              ∑ a : Unit, pspinUnitW a * Real.exp
                (canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ a +
                  pertHamiltonian s u q.2 (pertExtSpinRestr σ)))
              (fun σ _ ↦ Finset.sum_nonneg fun a _ ↦
                mul_nonneg (pspinUnitW_nonneg a) (Real.exp_pos _).le) (Finset.mem_univ σ₀)
    have h1 := Real.log_le_log (Real.exp_pos (-C q)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + m))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup :
        pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 (N + m) h) s u q.1 q.2 ≤
          (2 : ℝ) ^ (N + m) * Real.exp (C q) := by
      rw [pspinExtPartition_def]
      calc ∑ σ : Fin (N + m) → Bool, ∑ a : Unit, pspinUnitW a * Real.exp
              (canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ a +
                pertHamiltonian s u q.2 (pertExtSpinRestr σ))
          = ∑ σ : Fin (N + m) → Bool, Real.exp
              (canonHamiltonianK β_eff σ q.1 + pspinFieldF0 (N + m) h σ () +
                pertHamiltonian s u q.2 (pertExtSpinRestr σ)) := by
            simp [pspinUnitW]
        _ ≤ ∑ _σ : Fin (N + m) → Bool, Real.exp (C q) :=
            Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))
        _ = (2 : ℝ) ^ (N + m) * Real.exp (C q) := by simp
    have hpos := pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 (N + m) h) s u q.1 q.2
    exact (Real.log_le_log hpos hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

end BridgeHelpers

section OneStepPSpinSplit

private lemma integral_log_pspinExtPartition_succ_split {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    |(∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
          (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u x z)
          ∂canonMeasureK (N + (m + 1)) K) -
      ((∫ x', Real.log (pspinExtPartition N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
            (pspinFieldF0 (N + m) h) (pertScale N) u x' z)
          ∂canonMeasureK (N + m) K) +
        ∫ x', ∫ rc, Real.log (∑ τ : Fin (N + m) → Bool,
          pspinExtWeight (pspinBaseEffTemp (N + m) β) pspinUnitW (pspinFieldF0 (N + m) h)
            (pertScale N) u x' z τ *
            (2 * Real.cosh (pspinCavityZ (N + m) K β rc τ + h)))
          ∂pspinCavityZMeasure (N + m) K ∂canonMeasureK (N + m) K)| ≤
      (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) := by
  let M : ℕ := N + m
  have hM : 1 ≤ M := le_trans hN (Nat.le_add_right N m)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let β_eff : ℕ → ℝ := pspinBaseEffTemp M β
  let S := (Fin M → Bool) × Bool
  let b0 (p : S) : ℝ :=
    h * ∑ i : Fin M, isingSpin (p.1 i) + h * isingSpin p.2 +
      pertHamiltonian (pertScale N) u z (pertExtSpinRestr p.1)
  let A1 (p : S) (q : IdxK (M + 1) K) : ℝ :=
    coeffK (M + 1) K β (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2) q
  let X1 (x : IdxK (M + 1) K → ℝ) (p : S) : ℝ := ∑ q, A1 p q * x q
  let AG (p : S) (q : IdxK M K) : ℝ := coeffK M K β_eff p.1 q
  let G_field (x' : IdxK M K → ℝ) (p : S) : ℝ := ∑ q, AG p q * x' q
  let Z_spin (rc : IdxZK M K → ℝ) (p : S) : ℝ := isingSpin p.2 * pspinCavityZ M K β rc p.1
  let PY := (canonMeasureK M K).prod (pspinCavityZMeasure M K)
  let Y1 (ω : (IdxK M K → ℝ) × (IdxZK M K → ℝ)) (p : S) : ℝ :=
    G_field ω.1 p + Z_spin ω.2 p
  have hX1_gauss : HasGaussianLaw X1 (canonMeasureK (M + 1) K) := by
    rw [canonMeasureK_def]; exact hasGaussianLaw_linComb_pi A1
  have hX1_mean (p : S) : ∫ x, X1 x p ∂canonMeasureK (M + 1) K = 0 := by
    rw [canonMeasureK_def]; exact integral_linComb_pi A1 p
  have hG_gauss : HasGaussianLaw G_field (canonMeasureK M K) := by
    rw [canonMeasureK_def]; exact hasGaussianLaw_linComb_pi AG
  have hG_mean (p : S) : ∫ x', G_field x' p ∂canonMeasureK M K = 0 := by
    rw [canonMeasureK_def]; exact integral_linComb_pi AG p
  have hZ_spin_gauss : HasGaussianLaw Z_spin (pspinCavityZMeasure M K) := by
    let AZ (p : S) (q : IdxZK M K) : ℝ :=
      isingSpin p.2 *
        (Real.sqrt (((q.1.1 + 2 : ℕ) : ℝ) * (β (q.1.1 + 2)) ^ 2 *
          ((M : ℝ) / ((M : ℝ) + 1)) ^ (q.1.1 + 1) / (M : ℝ) ^ (q.1.1 + 1)) *
          (∏ r : Fin (q.1.1 + 1), isingSpin (p.1 (q.2 r))))
    have heq : Z_spin = fun rc p ↦ ∑ q : IdxZK M K, AZ p q * rc q := by
      ext rc p
      dsimp only [Z_spin]
      rw [pspinCavityZ_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [AZ]; ring
    rw [heq, pspinCavityZMeasure_def]
    exact hasGaussianLaw_linComb_pi AZ
  have hZ_spin_mean (p : S) : ∫ rc, Z_spin rc p ∂pspinCavityZMeasure M K = 0 := by
    simp only [Z_spin, integral_const_mul, integral_pspinCavityZ, mul_zero]
  have hY1_gauss : HasGaussianLaw Y1 PY := hasGaussianLaw_prod_add hG_gauss hZ_spin_gauss
  have hY1_mean (p : S) : ∫ ω, Y1 ω p ∂PY = 0 :=
    integral_prod_add_eq_zero hG_gauss hG_mean hZ_spin_gauss hZ_spin_mean p
  have hcov_X1 (p₁ p₂ : S) :
      cov[fun x ↦ X1 x p₁, fun x ↦ X1 x p₂; canonMeasureK (M + 1) K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((M : ℝ) + 1) *
          (siteOverlap Finset.univ (isingSpin ∘ Fin.snoc p₁.1 p₁.2)
            (isingSpin ∘ Fin.snoc p₂.1 p₂.2)) ^ (k.1 + 2) := by
    rw [canonMeasureK_def, cov_linComb_pi A1 p₁ p₂, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm (α : Fin (k.1 + 2) → Fin (M + 1)) :
        A1 p₁ ⟨k, α⟩ * A1 p₂ ⟨k, α⟩ =
          ((β (k.1 + 2)) ^ 2 / ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1)) *
            ∏ r : Fin (k.1 + 2),
              isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 (α r)) *
                isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 (α r)) := by
      dsimp only [A1]; rw [coeffK_def, coeffK_def]
      have hr : (((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 =
          ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        have hdiv : ((k.1 + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) := by
          norm_num [div_mul_cancel₀]
        rw [hdiv, Real.rpow_natCast]
      calc _ = (β (k.1 + 2)) ^ 2 / (((M + 1 : ℕ) : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
              ((∏ r : Fin (k.1 + 2), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 (α r))) *
                (∏ r : Fin (k.1 + 2),
                  isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 (α r)))) := by ring
        _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
      ← Fintype.sum_pow (f := fun i ↦
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₁.1 p₁.2 i) *
          isingSpin (Fin.snoc (α := fun _ ↦ Bool) p₂.1 p₂.2 i)),
      siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, mul_pow, inv_pow]
    have hne : ((M + 1 : ℕ) : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ (by positivity)
    push_cast
    field_simp [hM1pos.ne', hne]
    ring
  have hcov_G (p₁ p₂ : S) :
      cov[fun x' ↦ G_field x' p₁, fun x' ↦ G_field x' p₂; canonMeasureK M K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (M : ℝ) *
          ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) *
          (siteOverlap Finset.univ (isingSpin ∘ p₁.1) (isingSpin ∘ p₂.1)) ^ (k.1 + 2) := by
    rw [canonMeasureK_def, cov_linComb_pi AG p₁ p₂, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm (α : Fin (k.1 + 2) → Fin M) :
        AG p₁ ⟨k, α⟩ * AG p₂ ⟨k, α⟩ =
          ((β_eff (k.1 + 2)) ^ 2 / (M : ℝ) ^ (k.1 + 1)) *
            ∏ r : Fin (k.1 + 2), isingSpin (p₁.1 (α r)) * isingSpin (p₂.1 (α r)) := by
      dsimp only [AG]; rw [coeffK_def, coeffK_def]
      have hr : ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le]
        have hdiv : ((k.1 + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) := by
          norm_num [div_mul_cancel₀]
        rw [hdiv, Real.rpow_natCast]
      calc _ = (β_eff (k.1 + 2)) ^ 2 / ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
              ((∏ r : Fin (k.1 + 2), isingSpin (p₁.1 (α r))) *
                (∏ r : Fin (k.1 + 2), isingSpin (p₂.1 (α r)))) := by ring
        _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
      ← Fintype.sum_pow (f := fun i ↦ isingSpin (p₁.1 i) * isingSpin (p₂.1 i)),
      siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, mul_pow, inv_pow, β_eff, pspinBaseEffTemp_sq]
    have hpow : (M : ℝ) ^ (k.1 + 2) = (M : ℝ) * (M : ℝ) ^ (k.1 + 1) := by ring
    have hne : (M : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
    rw [hpow, mul_inv]
    field_simp [hMpos.ne', hne]
  have hcov_Z (p₁ p₂ : S) :
      cov[fun rc ↦ Z_spin rc p₁, fun rc ↦ Z_spin rc p₂; pspinCavityZMeasure M K] =
        ∑ k : Fin K, isingSpin p₁.2 * isingSpin p₂.2 *
          (((k.1 + 2 : ℕ) : ℝ) * (β (k.1 + 2)) ^ 2 *
            ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) *
            (siteOverlap Finset.univ (isingSpin ∘ p₁.1) (isingSpin ∘ p₂.1)) ^ (k.1 + 1)) := by
    simp_rw [Z_spin, covariance_const_mul_left, covariance_const_mul_right,
      cov_pspinCavityZ hM K β p₁.1 p₂.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcov_diff (p₁ p₂ : S) :
      |cov[fun x ↦ X1 x p₁, fun x ↦ X1 x p₂; canonMeasureK (M + 1) K] -
        cov[fun ω ↦ Y1 ω p₁, fun ω ↦ Y1 ω p₂; PY]| ≤
        (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) := by
    rw [cov_prod_add hG_gauss hZ_spin_gauss, hcov_X1 p₁ p₂, hcov_G p₁ p₂, hcov_Z p₁ p₂,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    let c : ℝ := (M : ℝ) / ((M : ℝ) + 1)
    let e : ℝ := isingSpin p₁.2 * isingSpin p₂.2
    let RM : ℝ := siteOverlap Finset.univ (isingSpin ∘ p₁.1) (isingSpin ∘ p₂.1)
    let R1 : ℝ := siteOverlap Finset.univ
      (isingSpin ∘ Fin.snoc p₁.1 p₁.2) (isingSpin ∘ Fin.snoc p₂.1 p₂.2)
    let d : ℕ := k.1 + 2
    have hRM : |RM| ≤ 1 := abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
    have hc_nn : 0 ≤ c := by positivity
    have hc_le : c ≤ 1 := (div_le_one hM1pos).mpr (by linarith)
    have he_abs : |e| = 1 := by simp [e, abs_mul, abs_isingSpin]
    have hR1_eq : R1 = e / ((M : ℝ) + 1) + c * RM := by
      dsimp only [R1, RM, e, c]
      rw [siteOverlap_def, siteOverlap_def, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      push_cast
      field_simp [hMpos.ne', hM1pos.ne']
      ring
    have hbin : R1 ^ d =
        (c * RM) ^ d + (d : ℝ) * (e / ((M : ℝ) + 1)) * (c * RM) ^ (k.1 + 1) +
          ∑ r ∈ Finset.Ico 2 (d + 1),
            (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ) := by
      rw [hR1_eq, add_pow]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ d),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1)]
      have h0 : (e / ((M : ℝ) + 1)) ^ 0 * (c * RM) ^ (d - 0) * (d.choose 0 : ℝ) = (c * RM) ^ d := by
        simp
      have h1 : (e / ((M : ℝ) + 1)) ^ 1 * (c * RM) ^ (d - 1) * (d.choose 1 : ℝ) =
          (d : ℝ) * (e / ((M : ℝ) + 1)) * (c * RM) ^ (k.1 + 1) := by
        have hd1 : d - 1 = k.1 + 1 := by omega
        rw [hd1, pow_one, Nat.choose_one_right]
        ring
      rw [h0, h1]
      ring
    have hmain0 : ((M : ℝ) + 1) * (c * RM) ^ d = (M : ℝ) * c ^ (k.1 + 1) * RM ^ d := by
      have hd : d = (k.1 + 1) + 1 := rfl
      rw [mul_pow, hd, pow_succ (c : ℝ) (k.1 + 1)]
      have hMc : ((M : ℝ) + 1) * c = (M : ℝ) := by
        dsimp only [c]; field_simp [hM1pos.ne']
      calc ((M : ℝ) + 1) * (c ^ (k.1 + 1) * c * RM ^ (k.1 + 1 + 1))
          = (((M : ℝ) + 1) * c) * c ^ (k.1 + 1) * RM ^ (k.1 + 1 + 1) := by ring
        _ = (M : ℝ) * c ^ (k.1 + 1) * RM ^ (k.1 + 1 + 1) := by rw [hMc]
    have hmain1 : ((M : ℝ) + 1) * ((d : ℝ) * (e / ((M : ℝ) + 1)) * (c * RM) ^ (k.1 + 1)) =
        e * ((d : ℝ) * c ^ (k.1 + 1) * RM ^ (k.1 + 1)) := by
      rw [mul_pow]
      field_simp [hM1pos.ne']
    have hterm_eq :
        (β d) ^ 2 * ((M : ℝ) + 1) * R1 ^ d -
          ((β d) ^ 2 * (M : ℝ) * c ^ (k.1 + 1) * RM ^ d +
            e * ((d : ℝ) * (β d) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1))) =
          (β d) ^ 2 * (((M : ℝ) + 1) * ∑ r ∈ Finset.Ico 2 (d + 1),
            (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)) := by
      rw [hbin]
      calc (β d) ^ 2 * ((M : ℝ) + 1) *
            ((c * RM) ^ d + (d : ℝ) * (e / ((M : ℝ) + 1)) * (c * RM) ^ (k.1 + 1) +
              ∑ r ∈ Finset.Ico 2 (d + 1),
                (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)) -
            ((β d) ^ 2 * (M : ℝ) * c ^ (k.1 + 1) * RM ^ d +
              e * ((d : ℝ) * (β d) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1)))
          = (β d) ^ 2 * (((M : ℝ) + 1) * (c * RM) ^ d) +
              (β d) ^ 2 * (((M : ℝ) + 1) *
                ((d : ℝ) * (e / ((M : ℝ) + 1)) * (c * RM) ^ (k.1 + 1))) -
              ((β d) ^ 2 * (M : ℝ) * c ^ (k.1 + 1) * RM ^ d +
                e * ((d : ℝ) * (β d) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1))) +
              (β d) ^ 2 * (((M : ℝ) + 1) * ∑ r ∈ Finset.Ico 2 (d + 1),
                (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)) := by ring
        _ = _ := by rw [hmain0, hmain1]; ring
    change |(β d) ^ 2 * ((M : ℝ) + 1) * R1 ^ d -
        ((β d) ^ 2 * (M : ℝ) * c ^ (k.1 + 1) * RM ^ d +
          e * ((d : ℝ) * (β d) ^ 2 * c ^ (k.1 + 1) * RM ^ (k.1 + 1)))| ≤ _
    rw [hterm_eq, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos hM1pos]
    have hsum_tail :
        ((M : ℝ) + 1) * |∑ r ∈ Finset.Ico 2 (d + 1),
            (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)| ≤
          (2 : ℝ) ^ d / ((M : ℝ) + 1) := by
      have hterm_r (r : ℕ) (hr : r ∈ Finset.Ico 2 (d + 1)) :
          ((M : ℝ) + 1) * |(e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)| ≤
            (d.choose r : ℝ) / ((M : ℝ) + 1) := by
        have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
        have he_pow : |(e / ((M : ℝ) + 1)) ^ r| = (((M : ℝ) + 1) ^ r)⁻¹ := by
          rw [abs_pow, abs_div, he_abs, one_div, abs_of_pos hM1pos, inv_pow]
        have hcR : |(c * RM) ^ (d - r)| ≤ 1 := by
          rw [abs_pow, abs_mul, abs_of_nonneg hc_nn]
          refine pow_le_one₀ (mul_nonneg hc_nn (abs_nonneg _)) ?_
          exact (mul_le_mul hc_le hRM (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hpow_le : ((M : ℝ) + 1) ^ 2 ≤ ((M : ℝ) + 1) ^ r := by
          have h1M : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
          exact pow_le_pow_right₀ h1M hr2
        have hdiv_le : ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ r)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by
          calc ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ r)⁻¹
              ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) ^ 2)⁻¹ := by
                gcongr
            _ = 1 / ((M : ℝ) + 1) := by
                rw [pow_two]; field_simp [hM1pos.ne']
        rw [abs_mul, abs_mul, he_pow, Nat.abs_cast]
        calc ((M : ℝ) + 1) * ((((M : ℝ) + 1) ^ r)⁻¹ * |(c * RM) ^ (d - r)| * (d.choose r : ℝ))
            ≤ ((M : ℝ) + 1) * ((((M : ℝ) + 1) ^ r)⁻¹ * 1 * (d.choose r : ℝ)) := by gcongr
          _ = (((M : ℝ) + 1) * (((M : ℝ) + 1) ^ r)⁻¹) * (d.choose r : ℝ) := by ring
          _ ≤ (1 / ((M : ℝ) + 1)) * (d.choose r : ℝ) := by gcongr
          _ = (d.choose r : ℝ) / ((M : ℝ) + 1) := by ring
      calc ((M : ℝ) + 1) * |∑ r ∈ Finset.Ico 2 (d + 1),
              (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)|
          ≤ ((M : ℝ) + 1) * ∑ r ∈ Finset.Ico 2 (d + 1),
              |(e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hM1pos.le
        _ = ∑ r ∈ Finset.Ico 2 (d + 1), ((M : ℝ) + 1) *
              |(e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)| :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ r ∈ Finset.Ico 2 (d + 1), (d.choose r : ℝ) / ((M : ℝ) + 1) :=
            Finset.sum_le_sum hterm_r
        _ = (∑ r ∈ Finset.Ico 2 (d + 1), (d.choose r : ℝ)) / ((M : ℝ) + 1) := by
            rw [← Finset.sum_div]
        _ ≤ (∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ)) / ((M : ℝ) + 1) := by
            refine div_le_div_of_nonneg_right ?_ hM1pos.le
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) fun _ _ _ ↦ by positivity
        _ = (2 : ℝ) ^ d / ((M : ℝ) + 1) := by
            norm_cast
            rw [Nat.sum_range_choose]
    have hM_cast : (M : ℝ) + 1 = (N : ℝ) + (m : ℝ) + 1 := by push_cast [M]; ring
    calc (β d) ^ 2 * (((M : ℝ) + 1) * |∑ r ∈ Finset.Ico 2 (d + 1),
            (e / ((M : ℝ) + 1)) ^ r * (c * RM) ^ (d - r) * (d.choose r : ℝ)|)
        ≤ (β d) ^ 2 * ((2 : ℝ) ^ d / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_tail (sq_nonneg _)
      _ = (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2) / ((N : ℝ) + (m : ℝ) + 1) := by
          rw [hM_cast]; ring
  have hcomp := abs_integral_logSumExp_sub_le b0 hX1_gauss hX1_mean hY1_gauss hY1_mean hcov_diff
  have hLHS :
      (∫ x, Real.log (∑ p : S, Real.exp (b0 p + X1 x p)) ∂canonMeasureK (M + 1) K) =
        ∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
          (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u x z) ∂canonMeasureK (N + (m + 1)) K := by
    change (∫ x, Real.log (∑ p : S, Real.exp (b0 p + X1 x p)) ∂canonMeasureK (M + 1) K) =
      ∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
        (pspinFieldF0 (M + 1) h) (pertScale N) u x z) ∂canonMeasureK (M + 1) K
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    rw [pspinExtPartition_def]
    refine Fintype.sum_equiv (snocEquiv M) _ _ fun p ↦ ?_
    simp only [Fintype.sum_unique, pspinUnitW, one_mul, snocEquiv_apply]
    congr 1
    have hX1_eq : X1 x p = canonHamiltonianK β (Fin.snoc p.1 p.2) x := by
      simp only [X1, A1, canonHamiltonianK_def]
    have hsum_spin :
        ∑ i : Fin (M + 1), isingSpin (Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 i) =
          (∑ i : Fin M, isingSpin (p.1 i)) + isingSpin p.2 := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hX1_eq, pspinFieldF0, hsum_spin, pertExtSpinRestr_snoc]
    dsimp only [b0]; ring
  have hsplit_pt (ω : (IdxK M K → ℝ) × (IdxZK M K → ℝ)) :
      Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) =
        Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
          (pertScale N) u ω.1 z) +
          Real.log (∑ τ : Fin M → Bool,
            pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h))) := by
    have hsum :
        ∑ p : S, Real.exp (b0 p + Y1 ω p) =
          pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z *
            ∑ τ : Fin M → Bool,
              pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ *
                (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h)) := by
      rw [Fintype.sum_prod_type]
      have hG_eq (τ : Fin M → Bool) :
          G_field ω.1 (τ, true) = canonHamiltonianK β_eff τ ω.1 := by
        simp only [G_field, AG, canonHamiltonianK_def]
      have hinner (τ : Fin M → Bool) :
          ∑ b : Bool, Real.exp (b0 (τ, b) + Y1 ω (τ, b)) =
            Real.exp (canonHamiltonianK β_eff τ ω.1 + pspinFieldF0 M h τ () +
                pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) *
              (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h)) := by
        have hexp (b : Bool) :
            Real.exp (b0 (τ, b) + Y1 ω (τ, b)) =
              Real.exp (canonHamiltonianK β_eff τ ω.1 + pspinFieldF0 M h τ () +
                  pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) *
                Real.exp (isingSpin b * (pspinCavityZ M K β ω.2 τ + h)) := by
          rw [← Real.exp_add]
          congr 1
          have hGb : G_field ω.1 (τ, b) = canonHamiltonianK β_eff τ ω.1 := by
            simp only [G_field, AG, canonHamiltonianK_def]
          simp only [b0, Y1, Z_spin, hGb, pspinFieldF0]
          ring
        simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
          one_mul, neg_one_mul, Real.cosh_eq]
        ring
      simp_rw [hinner]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hZ_ne := (pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 M h) (pertScale N) u ω.1 z).ne'
      have hwe : pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ =
          Real.exp (canonHamiltonianK β_eff τ ω.1 + pspinFieldF0 M h τ () +
              pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) /
            pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
              (pertScale N) u ω.1 z := by
        simp [pspinExtWeight_def, pspinUnitW]
      rw [hwe]
      field_simp [hZ_ne]
    have hZ_pos := pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u ω.1 z
    have hC_pos : 0 < ∑ τ : Fin M → Bool,
        pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ *
          (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h)) := by
      refine Finset.sum_pos (fun τ _ ↦ mul_pos ?_ ?_) Finset.univ_nonempty
      · exact div_pos (Finset.sum_pos (fun _ _ ↦ by simp [pspinUnitW, Real.exp_pos])
          Finset.univ_nonempty) hZ_pos
      · linarith [Real.one_le_cosh (pspinCavityZ M K β ω.2 τ + h)]
    rw [hsum, Real.log_mul hZ_pos.ne' hC_pos.ne']
  have hint_Z : Integrable (fun ω : (IdxK M K → ℝ) × (IdxZK M K → ℝ) ↦
      Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
        (pertScale N) u ω.1 z)) PY :=
    (integrable_log_pspinExtPartition_x N m K β_eff h (pertScale N) u z).comp_fst
      (pspinCavityZMeasure M K)
  have hint_Y1 := integrable_log_sum_exp_of_hasGaussianLaw b0 hY1_gauss
  have hint_C : Integrable (fun ω : (IdxK M K → ℝ) × (IdxZK M K → ℝ) ↦
      Real.log (∑ τ : Fin M → Bool,
        pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ *
          (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h)))) PY := by
    have heq_sub :
        (fun ω : (IdxK M K → ℝ) × (IdxZK M K → ℝ) ↦
          Real.log (∑ τ : Fin M → Bool,
            pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ *
              (2 * Real.cosh (pspinCavityZ M K β ω.2 τ + h)))) =
          fun ω ↦ Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) -
            Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
              (pertScale N) u ω.1 z) := by
      ext ω; linarith [hsplit_pt ω]
    rw [heq_sub]
    exact hint_Y1.sub hint_Z
  have hRHS_eq :
      (∫ ω, Real.log (∑ p : S, Real.exp (b0 p + Y1 ω p)) ∂PY) =
        (∫ x', Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
          (pertScale N) u x' z) ∂canonMeasureK M K) +
        ∫ x', ∫ rc, Real.log (∑ τ : Fin M → Bool,
          pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u x' z τ *
            (2 * Real.cosh (pspinCavityZ M K β rc τ + h)))
          ∂pspinCavityZMeasure M K ∂canonMeasureK M K := by
    rw [integral_congr_ae (.of_forall hsplit_pt), integral_add hint_Z hint_C]
    congr 1
    · rw [integral_prod _ hint_Z]; simp [integral_const, probReal_univ]
    · exact integral_prod _ hint_C
  rw [← hLHS, ← hRHS_eq]
  exact hcomp

private lemma integral_log_pspinExtPartition_eq {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ) (z : PertSpinIdx N N → ℝ) :
    (∫ x, Real.log (pspinExtPartition N m K β pspinUnitW (pspinFieldF0 (N + m) h)
        (pertScale N) u x z) ∂canonMeasureK (N + m) K) =
      (∫ x', Real.log (pspinExtPartition N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          (pspinFieldF0 (N + m) h) (pertScale N) u x' z) ∂canonMeasureK (N + m) K) +
        ∫ x', ∫ y, Real.log (∑ τ : Fin (N + m) → Bool,
          pspinExtWeight (pspinBaseEffTemp (N + m) β) pspinUnitW (pspinFieldF0 (N + m) h)
            (pertScale N) u x' z τ *
            Real.exp (pspinCavityY (N + m) K β y τ))
          ∂canonMeasureK (N + m) K ∂canonMeasureK (N + m) K := by
  let M : ℕ := N + m
  have hM : 1 ≤ M := le_trans hN (Nat.le_add_right N m)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let β_eff : ℕ → ℝ := pspinBaseEffTemp M β
  let S := Fin M → Bool
  let b0 (τ : S) : ℝ :=
    h * ∑ i : Fin M, isingSpin (τ i) + pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)
  let AX (τ : S) (p : IdxK M K) : ℝ := coeffK M K β τ p
  let X2 (x : IdxK M K → ℝ) (τ : S) : ℝ := ∑ p, AX τ p * x p
  let AG (τ : S) (p : IdxK M K) : ℝ := coeffK M K β_eff τ p
  let G_field (x' : IdxK M K → ℝ) (τ : S) : ℝ := ∑ p, AG τ p * x' p
  let PY := (canonMeasureK M K).prod (canonMeasureK M K)
  let Y2 (ω : (IdxK M K → ℝ) × (IdxK M K → ℝ)) (τ : S) : ℝ :=
    G_field ω.1 τ + pspinCavityY M K β ω.2 τ
  have hX2_gauss : HasGaussianLaw X2 (canonMeasureK M K) := by
    rw [canonMeasureK_def]; exact hasGaussianLaw_linComb_pi AX
  have hX2_mean (τ : S) : ∫ x, X2 x τ ∂canonMeasureK M K = 0 := by
    rw [canonMeasureK_def]; exact integral_linComb_pi AX τ
  have hG_gauss : HasGaussianLaw G_field (canonMeasureK M K) := by
    rw [canonMeasureK_def]; exact hasGaussianLaw_linComb_pi AG
  have hG_mean (τ : S) : ∫ x', G_field x' τ ∂canonMeasureK M K = 0 := by
    rw [canonMeasureK_def]; exact integral_linComb_pi AG τ
  have hCY_gauss := hasGaussianLaw_pspinCavityY M K β
  have hCY_mean := integral_pspinCavityY M K β
  have hY2_gauss : HasGaussianLaw Y2 PY := hasGaussianLaw_prod_add hG_gauss hCY_gauss
  have hY2_mean (τ : S) : ∫ ω, Y2 ω τ ∂PY = 0 :=
    integral_prod_add_eq_zero hG_gauss hG_mean hCY_gauss hCY_mean τ
  have hcov_X2 (τ₁ τ₂ : S) :
      cov[fun x ↦ X2 x τ₁, fun x ↦ X2 x τ₂; canonMeasureK M K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (M : ℝ) *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ (k.1 + 2) := by
    rw [canonMeasureK_def, cov_linComb_pi AX τ₁ τ₂, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm (α : Fin (k.1 + 2) → Fin M) :
        AX τ₁ ⟨k, α⟩ * AX τ₂ ⟨k, α⟩ =
          ((β (k.1 + 2)) ^ 2 / (M : ℝ) ^ (k.1 + 1)) *
            ∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r)) * isingSpin (τ₂ (α r)) := by
      dsimp only [AX]; rw [coeffK_def, coeffK_def]
      have hr : ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le, Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      calc _ = (β (k.1 + 2)) ^ 2 / ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
              ((∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r))) *
                (∏ r : Fin (k.1 + 2), isingSpin (τ₂ (α r)))) := by ring
        _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
      ← Fintype.sum_pow (f := fun i ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i)),
      siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, mul_pow, inv_pow]
    have hpow : (M : ℝ) ^ (k.1 + 2) = (M : ℝ) * (M : ℝ) ^ (k.1 + 1) := by ring
    have hne : (M : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
    rw [hpow, mul_inv]
    field_simp [hMpos.ne', hne]
  have hcov_G (τ₁ τ₂ : S) :
      cov[fun x' ↦ G_field x' τ₁, fun x' ↦ G_field x' τ₂; canonMeasureK M K] =
        ∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (M : ℝ) *
          ((M : ℝ) / ((M : ℝ) + 1)) ^ (k.1 + 1) *
          (siteOverlap Finset.univ (isingSpin ∘ τ₁) (isingSpin ∘ τ₂)) ^ (k.1 + 2) := by
    rw [canonMeasureK_def, cov_linComb_pi AG τ₁ τ₂, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm (α : Fin (k.1 + 2) → Fin M) :
        AG τ₁ ⟨k, α⟩ * AG τ₂ ⟨k, α⟩ =
          ((β_eff (k.1 + 2)) ^ 2 / (M : ℝ) ^ (k.1 + 1)) *
            ∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r)) * isingSpin (τ₂ (α r)) := by
      dsimp only [AG]; rw [coeffK_def, coeffK_def]
      have hr : ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (k.1 + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hMpos.le, Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      calc _ = (β_eff (k.1 + 2)) ^ 2 / ((M : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 *
              ((∏ r : Fin (k.1 + 2), isingSpin (τ₁ (α r))) *
                (∏ r : Fin (k.1 + 2), isingSpin (τ₂ (α r)))) := by ring
        _ = _ := by rw [hr, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← Finset.mul_sum,
      ← Fintype.sum_pow (f := fun i ↦ isingSpin (τ₁ i) * isingSpin (τ₂ i)),
      siteOverlap_def, Finset.card_univ, Fintype.card_fin]
    simp only [Function.comp_apply, mul_pow, inv_pow, β_eff, pspinBaseEffTemp_sq]
    have hpow : (M : ℝ) ^ (k.1 + 2) = (M : ℝ) * (M : ℝ) ^ (k.1 + 1) := by ring
    have hne : (M : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hMpos.ne'
    rw [hpow, mul_inv]
    field_simp [hMpos.ne', hne]
  have hcov_eq (τ₁ τ₂ : S) :
      cov[fun x ↦ X2 x τ₁, fun x ↦ X2 x τ₂; canonMeasureK M K] =
        cov[fun ω ↦ Y2 ω τ₁, fun ω ↦ Y2 ω τ₂; PY] := by
    rw [cov_prod_add hG_gauss hCY_gauss, hcov_X2 τ₁ τ₂, hcov_G τ₁ τ₂,
      cov_pspinCavityY hM K β τ₁ τ₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let c : ℝ := (M : ℝ) / ((M : ℝ) + 1)
    have hsum_c : ∑ j ∈ Finset.range (k.1 + 1), c ^ (j + 1) = (M : ℝ) * (1 - c ^ (k.1 + 1)) := by
      have hgeom : (1 - c) * ∑ j ∈ Finset.range (k.1 + 1), c ^ j = 1 - c ^ (k.1 + 1) := by
        have := geom_sum_mul_neg c (k.1 + 1); linarith
      have hc1 : ((M : ℝ) + 1) * (1 - c) = 1 := by
        dsimp only [c]; field_simp [hM1pos.ne']; ring
      have hsum0 : ∑ j ∈ Finset.range (k.1 + 1), c ^ j = ((M : ℝ) + 1) * (1 - c ^ (k.1 + 1)) := by
        calc ∑ j ∈ Finset.range (k.1 + 1), c ^ j
            = (((M : ℝ) + 1) * (1 - c)) * ∑ j ∈ Finset.range (k.1 + 1), c ^ j := by
              rw [hc1, one_mul]
          _ = ((M : ℝ) + 1) * ((1 - c) * ∑ j ∈ Finset.range (k.1 + 1), c ^ j) := by ring
          _ = ((M : ℝ) + 1) * (1 - c ^ (k.1 + 1)) := by rw [hgeom]
      have hpull : ∑ j ∈ Finset.range (k.1 + 1), c ^ (j + 1) =
          c * ∑ j ∈ Finset.range (k.1 + 1), c ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull, hsum0]
      dsimp only [c]
      field_simp [hM1pos.ne']
    change (β (k.1 + 2)) ^ 2 * (M : ℝ) * _ =
        (β (k.1 + 2)) ^ 2 * (M : ℝ) * c ^ (k.1 + 1) * _ +
        (β (k.1 + 2)) ^ 2 * (∑ j ∈ Finset.range (k.1 + 1), c ^ (j + 1)) * _
    rw [hsum_c]
    ring
  have hcomp := abs_integral_logSumExp_sub_le b0 hX2_gauss hX2_mean hY2_gauss hY2_mean
    (Δ := 0) fun τ₁ τ₂ ↦ by rw [hcov_eq τ₁ τ₂, sub_self, abs_zero]
  have hI_eq :
      (∫ x, Real.log (∑ τ : S, Real.exp (b0 τ + X2 x τ)) ∂canonMeasureK M K) =
        ∫ ω, Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) ∂PY := by
    have h0 := abs_nonpos_iff.mp hcomp
    linarith [sub_eq_zero.mp h0]
  have hLHS :
      (∫ x, Real.log (pspinExtPartition N m K β pspinUnitW (pspinFieldF0 M h)
          (pertScale N) u x z) ∂canonMeasureK M K) =
        ∫ x, Real.log (∑ τ : S, Real.exp (b0 τ + X2 x τ)) ∂canonMeasureK M K := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; congr 1; rw [pspinExtPartition_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Fintype.sum_unique, pspinUnitW, one_mul]
    congr 1
    have hX2_eq : X2 x τ = canonHamiltonianK β τ x := by
      dsimp only [X2, AX, M]; rw [canonHamiltonianK_def]
    rw [hX2_eq, pspinFieldF0]; dsimp only [b0]; ring
  have hsplit_pt (ω : (IdxK M K → ℝ) × (IdxK M K → ℝ)) :
      Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) =
        Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
            (pertScale N) u ω.1 z) +
          Real.log (∑ τ : S, pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h)
            (pertScale N) u ω.1 z τ * Real.exp (pspinCavityY M K β ω.2 τ)) := by
    have hsum :
        ∑ τ : S, Real.exp (b0 τ + Y2 ω τ) =
          pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z *
            ∑ τ : S, pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h)
              (pertScale N) u ω.1 z τ * Real.exp (pspinCavityY M K β ω.2 τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hZ_ne := (pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 M h) (pertScale N) u ω.1 z).ne'
      have hG_eq : G_field ω.1 τ = canonHamiltonianK β_eff τ ω.1 := by
        simp only [G_field, AG, canonHamiltonianK_def]
      have hwe : pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u ω.1 z τ =
          Real.exp (canonHamiltonianK β_eff τ ω.1 + pspinFieldF0 M h τ () +
              pertHamiltonian (pertScale N) u z (pertExtSpinRestr τ)) /
            pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
              (pertScale N) u ω.1 z := by
        simp [pspinExtWeight_def, pspinUnitW]
      rw [hwe, ← mul_assoc, mul_div_cancel₀ _ hZ_ne, ← Real.exp_add]
      congr 1; simp only [b0, Y2, hG_eq, pspinFieldF0]; ring
    have hZ_pos := pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u ω.1 z
    have hC_pos : 0 < ∑ τ : S, pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h)
        (pertScale N) u ω.1 z τ * Real.exp (pspinCavityY M K β ω.2 τ) := by
      refine Finset.sum_pos (fun τ _ ↦ mul_pos ?_ (Real.exp_pos _)) Finset.univ_nonempty
      exact div_pos (Finset.sum_pos (fun _ _ ↦ by simp [pspinUnitW, Real.exp_pos])
        Finset.univ_nonempty) hZ_pos
    rw [hsum, Real.log_mul hZ_pos.ne' hC_pos.ne']
  have hint_Z : Integrable (fun ω : (IdxK M K → ℝ) × (IdxK M K → ℝ) ↦
      Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
        (pertScale N) u ω.1 z)) PY :=
    (integrable_log_pspinExtPartition_x N m K β_eff h (pertScale N) u z).comp_fst
      (canonMeasureK M K)
  have hint_Y2 := integrable_log_sum_exp_of_hasGaussianLaw b0 hY2_gauss
  have hint_C : Integrable (fun ω : (IdxK M K → ℝ) × (IdxK M K → ℝ) ↦
      Real.log (∑ τ : S, pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h)
        (pertScale N) u ω.1 z τ * Real.exp (pspinCavityY M K β ω.2 τ))) PY := by
    have heq_sub :
        (fun ω : (IdxK M K → ℝ) × (IdxK M K → ℝ) ↦
          Real.log (∑ τ : S, pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h)
            (pertScale N) u ω.1 z τ * Real.exp (pspinCavityY M K β ω.2 τ))) =
          fun ω ↦ Real.log (∑ τ : S, Real.exp (b0 τ + Y2 ω τ)) -
            Real.log (pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h)
              (pertScale N) u ω.1 z) := by
      ext ω; linarith [hsplit_pt ω]
    rw [heq_sub]
    exact hint_Y2.sub hint_Z
  rw [hLHS, hI_eq, integral_congr_ae (.of_forall hsplit_pt), integral_add hint_Z hint_C]
  congr 1
  · rw [integral_prod _ hint_Z]; simp [integral_const, probReal_univ]; rfl
  · exact integral_prod _ hint_C

end OneStepPSpinSplit

section PSpinOverlapBridge

theorem integral_pspinCavityPolyMap_pspinExtOverlapLawAt_le
    {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) (β : ℕ → ℝ) (h : ℝ) (u : Fin N → ℝ)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ x ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval x - Real.log x| < εz)
    (hPy : ∀ x ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval x - Real.log x| < εy) :
    (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K (pspinBaseEffTemp (N + m) β) pspinUnitW
          pspinUnitW_nonneg sum_pspinUnitW (pspinFieldF0 (N + m) h) u :
          Measure OverlapArray)) ≤
      ((∫ q, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
            (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N (m + 1) K) -
        ∫ q, Real.log (pspinExtPartition N m K β pspinUnitW
            (pspinFieldF0 (N + m) h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N m K) +
        ((∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) +
          ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
            (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
            (((m : ℝ) + 1) / (N : ℝ)) +
          (εz + εy +
            4 * Real.exp (|h| - L / 2 + 9 / 8 * ∑ k : Fin K, pspinCoeffZ β K k) +
            8 * Real.exp (-L / 2 + 9 / 2 * ∑ k : Fin K, pspinCoeffY β K k))) := by
  let M : ℕ := N + m
  let β_eff : ℕ → ℝ := pspinBaseEffTemp M β
  let Q := (IdxK M K → ℝ) × (PertSpinIdx N N → ℝ)
  let P : Measure Q := pspinExtXZMeasure N m K
  let P' : Measure ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) :=
    (pspinCavityZMeasure N K).prod (canonMeasureK N K)
  let e : (Fin M → Bool) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun τ ↦ pertSpinBallVec N (pertExtSpinRestr τ)
  let w : Q → (Fin M → Bool) → ℝ :=
    fun q τ ↦ pspinExtWeight β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u q.1 q.2 τ
  let Z_lim : ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) → (Fin M → Bool) → ℝ :=
    fun ω' τ ↦ pspinLimZ N K β ω'.1 (pertExtSpinRestr τ)
  let Y_lim : ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) → (Fin M → Bool) → ℝ :=
    fun ω' τ ↦ pspinLimY N K β ω'.2 (pertExtSpinRestr τ)
  have hw_nn (q : Q) (τ : Fin M → Bool) : 0 ≤ w q τ :=
    pspinExtWeight_nonneg β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u q.1 q.2 τ
  have hw_sum (q : Q) : ∑ τ : Fin M → Bool, w q τ = 1 :=
    sum_pspinExtWeight β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u q.1 q.2
  have hw_meas (τ : Fin M → Bool) : Measurable (fun q : Q ↦ w q τ) := by
    have hnum : Continuous (fun q : Q ↦ ∑ a : Unit, pspinUnitW a * Real.exp
        (canonHamiltonianK β_eff τ q.1 + pspinFieldF0 M h τ a +
          pertHamiltonian (pertScale N) u q.2 (pertExtSpinRestr τ))) := by
      simp only [Fintype.sum_unique, pspinUnitW, one_mul]
      refine Real.continuous_exp.comp ?_
      have h1 : Continuous (fun q : Q ↦ canonHamiltonianK β_eff τ q.1) := by
        simp_rw [canonHamiltonianK_def]
        exact continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul ((continuous_apply p).comp continuous_fst)
      have h2 : Continuous (fun q : Q ↦ pertHamiltonian (pertScale N) u q.2
          (pertExtSpinRestr τ)) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr τ)).comp
            continuous_snd))
      exact (h1.add continuous_const).add h2
    have hden : Continuous (fun q : Q ↦
        pspinExtPartition N m K β_eff pspinUnitW (pspinFieldF0 M h) (pertScale N) u q.1 q.2) := by
      simp_rw [pspinExtPartition_def, Fintype.sum_unique, pspinUnitW, one_mul]
      refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
      have h1 : Continuous (fun q : Q ↦ canonHamiltonianK β_eff σ q.1) := by
        simp_rw [canonHamiltonianK_def]
        exact continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul ((continuous_apply p).comp continuous_fst)
      have h2 : Continuous (fun q : Q ↦ pertHamiltonian (pertScale N) u q.2
          (pertExtSpinRestr σ)) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr σ)).comp
            continuous_snd))
      exact (h1.add continuous_const).add h2
    refine (hnum.div hden fun q ↦ (pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg
      sum_pspinUnitW (pspinFieldF0 M h) (pertScale N) u q.1 q.2).ne').measurable
  have hG_eq (q : Q) :
      (pspinExtGibbsMeasure N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 M h) (pertScale N) u q.1 q.2 :
          Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
        ∑ τ : Fin M → Bool, ENNReal.ofReal (w q τ) • Measure.dirac (e τ) :=
    pspinExtGibbsMeasure_toMeasure_eq N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u q.1 q.2
  have hZ_lim_cont (τ : Fin M → Bool) :
      Continuous (fun ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ) ↦ Z_lim ω' τ) := by
    change Continuous fun ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ) ↦
      pspinLimZ N K β ω'.1 (pertExtSpinRestr τ)
    simp only [pspinLimZ_def]
    exact continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_const.mul ((continuous_apply p).comp continuous_fst))
  have hY_lim_cont (τ : Fin M → Bool) :
      Continuous (fun ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ) ↦ Y_lim ω' τ) := by
    change Continuous fun ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ) ↦
      pspinLimY N K β ω'.2 (pertExtSpinRestr τ)
    simp only [pspinLimY_def]
    exact continuous_finsetSum Finset.univ fun p _ ↦
      (continuous_const.mul ((continuous_apply p).comp continuous_snd))
  let L_restr : ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin M → Bool) → ℝ) :=
    { toFun f τ := f (pertExtSpinRestr τ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_pi fun τ ↦ continuous_apply (pertExtSpinRestr τ) }
  have hZ_lim_gauss : HasGaussianLaw Z_lim P' :=
    hasGaussianLaw_prod_fst ((hasGaussianLaw_pspinLimZ N K β).map_fun L_restr)
  have hY_lim_gauss : HasGaussianLaw Y_lim P' :=
    hasGaussianLaw_prod_snd ((hasGaussianLaw_pspinLimY N K β).map_fun L_restr)
  have hEZ_lim (τ : Fin M → Bool) : ∫ ω', Z_lim ω' τ ∂P' = 0 := by
    rw [integral_prod_symm _ ((hZ_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_pspinLimZ N K β (pertExtSpinRestr τ)
  have hEY_lim (τ : Fin M → Bool) : ∫ ω', Y_lim ω' τ ∂P' = 0 := by
    rw [integral_prod _ ((hY_lim_gauss.eval τ).integrable)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_pspinLimY N K β (pertExtSpinRestr τ)
  have hcovZ_lim (τ₁ τ₂ : Fin M → Bool) :
      cov[fun ω' ↦ Z_lim ω' τ₁, fun ω' ↦ Z_lim ω' τ₂; P'] =
        ∑ k : Fin K, pspinCoeffZ β K k *
          ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)),
            (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ ^ (k.1 + 1) := by
    dsimp only [Z_lim, P']
    rw [cov_prod_fst' ((hasGaussianLaw_pspinLimZ N K β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_pspinLimZ N K β).eval (pertExtSpinRestr τ₂)).aemeasurable,
      cov_pspinLimZ hN K β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)]
  have hcovY_lim (τ₁ τ₂ : Fin M → Bool) :
      cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P'] =
        ∑ k : Fin K, pspinCoeffY β K k *
          ⟪(e τ₁ : EuclideanSpace ℝ (Fin N)),
            (e τ₂ : EuclideanSpace ℝ (Fin N))⟫_ℝ ^ (k.1 + 2) := by
    dsimp only [Y_lim, P']
    rw [cov_prod_snd' ((hasGaussianLaw_pspinLimY N K β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_pspinLimY N K β).eval (pertExtSpinRestr τ₂)).aemeasurable,
      cov_pspinLimY hN K β (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂),
      inner_pertSpinBallVec hN (pertExtSpinRestr τ₁) (pertExtSpinRestr τ₂)]
  have hbridge := abs_integral_pspinCavityPolyMap_sub_cavity_le P
    (fun q : Q ↦ pspinExtGibbsMeasure N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u q.1 q.2)
    (measurable_pspinExtGibbsMeasureAt N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u)
    e w hw_nn hw_sum hw_meas hG_eq (pspinCoeffZ_nonneg β K) (pspinCoeffY_nonneg β K)
    h hL hPz hPy
    (fun τ ↦ (hZ_lim_cont τ).measurable) hZ_lim_gauss hEZ_lim hcovZ_lim
    (fun τ ↦ (hY_lim_cont τ).measurable) hY_lim_gauss hEY_lim hcovY_lim
  have hlaw_eq :
      gibbsOverlapLaw P (fun q : Q ↦ pspinExtGibbsMeasure N m K β_eff pspinUnitW pspinUnitW_nonneg
          sum_pspinUnitW (pspinFieldF0 M h) (pertScale N) u q.1 q.2)
          (measurable_pspinExtGibbsMeasureAt N m K β_eff pspinUnitW pspinUnitW_nonneg
            sum_pspinUnitW (pspinFieldF0 M h) (pertScale N) u) =
        pspinExtOverlapLawAt N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 M h) u := rfl
  rw [hlaw_eq] at hbridge
  let AZ (q : Q) : ℝ := ∫ rc : IdxZK M K → ℝ,
    Real.log (∑ τ : Fin M → Bool, w q τ * (2 * Real.cosh (pspinCavityZ M K β rc τ + h)))
      ∂pspinCavityZMeasure M K
  let AY (q : Q) : ℝ := ∫ y : IdxK M K → ℝ,
    Real.log (∑ τ : Fin M → Bool, w q τ * Real.exp (pspinCavityY M K β y τ))
      ∂canonMeasureK M K
  let BZ (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin M → Bool, w q τ * (2 * Real.cosh (Z_lim ω' τ + h))) ∂P'
  let BY (q : Q) : ℝ := ∫ ω',
    Real.log (∑ τ : Fin M → Bool, w q τ * Real.exp (Y_lim ω' τ)) ∂P'
  have hpspinCavityZ_cont (τ : Fin M → Bool) :
      Continuous (fun rc : IdxZK M K → ℝ ↦ pspinCavityZ M K β rc τ) := by
    simp only [pspinCavityZ_def]
    exact continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (continuous_apply p)
  have hpspinCavityY_cont (τ : Fin M → Bool) :
      Continuous (fun y : IdxK M K → ℝ ↦ pspinCavityY M K β y τ) := by
    simp only [pspinCavityY_def]
    exact continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul (continuous_apply p)
  have hw_cont (τ : Fin M → Bool) : Continuous (fun q : Q ↦ w q τ) :=
    continuous_pspinExtWeight_xz N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
      (pspinFieldF0 M h) (pertScale N) u τ
  have hw_pos_fn (q : Q) (τ : Fin M → Bool) : 0 < w q τ := by
    dsimp only [w]; rw [pspinExtWeight_def]
    exact div_pos (Finset.sum_pos (fun _ _ ↦ by simp [pspinUnitW, Real.exp_pos])
      Finset.univ_nonempty)
      (pspinExtPartition_pos N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
        (pspinFieldF0 M h) (pertScale N) u q.1 q.2)
  have hfAZ_int : Integrable (fun p : Q × (IdxZK M K → ℝ) ↦
      Real.log (∑ τ : Fin M → Bool, w p.1 τ * (2 * Real.cosh (pspinCavityZ M K β p.2 τ + h))))
      (P.prod (pspinCavityZMeasure M K)) := by
    have hcont : Continuous (fun p : Q × (IdxZK M K → ℝ) ↦
        Real.log (∑ τ : Fin M → Bool,
          w p.1 τ * (2 * Real.cosh (pspinCavityZ M K β p.2 τ + h)))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((hw_cont τ).comp continuous_fst).mul (continuous_const.mul (Real.continuous_cosh.comp
          (((hpspinCavityZ_cont τ).comp continuous_snd).add continuous_const))))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos_fn p.1 τ)
          (by linarith [Real.one_le_cosh (pspinCavityZ M K β p.2 τ + h)]))
          Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × (IdxZK M K → ℝ) ↦
        Real.log 2 + |h| + ∑ τ : Fin M → Bool, |pspinCavityZ M K β p.2 τ|)
        (P.prod (pspinCavityZMeasure M K)) :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
        (((hasGaussianLaw_pspinCavityZ M K β).eval τ).integrable.norm.comp_snd P))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_two_cosh_le' (hw_nn p.1) (hw_sum p.1) h (pspinCavityZ M K β p.2)
  have hfAY_int : Integrable (fun p : Q × (IdxK M K → ℝ) ↦
      Real.log (∑ τ : Fin M → Bool, w p.1 τ * Real.exp (pspinCavityY M K β p.2 τ)))
      (P.prod (canonMeasureK M K)) := by
    have hcont : Continuous (fun p : Q × (IdxK M K → ℝ) ↦
        Real.log (∑ τ : Fin M → Bool, w p.1 τ * Real.exp (pspinCavityY M K β p.2 τ))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((hw_cont τ).comp continuous_fst).mul
          (Real.continuous_exp.comp ((hpspinCavityY_cont τ).comp continuous_snd)))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos_fn p.1 τ) (Real.exp_pos _))
          Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × (IdxK M K → ℝ) ↦
        ∑ τ : Fin M → Bool, |pspinCavityY M K β p.2 τ|) (P.prod (canonMeasureK M K)) :=
      integrable_finsetSum Finset.univ fun τ _ ↦
        (((hasGaussianLaw_pspinCavityY M K β).eval τ).integrable.norm.comp_snd P)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_exp_le' (hw_nn p.1) (hw_sum p.1) (pspinCavityY M K β p.2)
  have hfBZ_int : Integrable (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
      Real.log (∑ τ : Fin M → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h))))
      (P.prod P') := by
    have hcont : Continuous (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
        Real.log (∑ τ : Fin M → Bool, w p.1 τ * (2 * Real.cosh (Z_lim p.2 τ + h)))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((hw_cont τ).comp continuous_fst).mul (continuous_const.mul (Real.continuous_cosh.comp
          (((hZ_lim_cont τ).comp continuous_snd).add continuous_const))))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos_fn p.1 τ)
          (by linarith [Real.one_le_cosh (Z_lim p.2 τ + h)])) Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
        Real.log 2 + |h| + ∑ τ : Fin M → Bool, |Z_lim p.2 τ|) (P.prod P') :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦
        ((hZ_lim_gauss.eval τ).integrable.norm.comp_snd P))
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_two_cosh_le' (hw_nn p.1) (hw_sum p.1) h (Z_lim p.2)
  have hfBY_int : Integrable (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
      Real.log (∑ τ : Fin M → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) (P.prod P') := by
    have hcont : Continuous (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
        Real.log (∑ τ : Fin M → Bool, w p.1 τ * Real.exp (Y_lim p.2 τ))) :=
      Continuous.log (continuous_finsetSum Finset.univ fun τ _ ↦
        ((hw_cont τ).comp continuous_fst).mul
          (Real.continuous_exp.comp ((hY_lim_cont τ).comp continuous_snd)))
        fun p ↦ (Finset.sum_pos (fun τ _ ↦ mul_pos (hw_pos_fn p.1 τ) (Real.exp_pos _))
          Finset.univ_nonempty).ne'
    have hdom : Integrable (fun p : Q × ((IdxZK N K → ℝ) × (IdxK N K → ℝ)) ↦
        ∑ τ : Fin M → Bool, |Y_lim p.2 τ|) (P.prod P') :=
      integrable_finsetSum Finset.univ fun τ _ ↦
        ((hY_lim_gauss.eval τ).integrable.norm.comp_snd P)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_sum_mul_exp_le' (hw_nn p.1) (hw_sum p.1) (Y_lim p.2)
  have hAZ_int : Integrable AZ P := hfAZ_int.integral_prod_left
  have hAY_int : Integrable AY P := hfAY_int.integral_prod_left
  have hBZ_int : Integrable BZ P := hfBZ_int.integral_prod_left
  have hBY_int : Integrable BY P := hfBY_int.integral_prod_left
  have hAZ_sub_BZ (q : Q) :
      |AZ q - BZ q| ≤
        (∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) *
          (((m : ℝ) + 1) / (N : ℝ)) := by
    let SZ := (Fin M → Bool) × Bool
    let bZ (p : SZ) : ℝ := Real.log (w q p.1) + h * isingSpin p.2
    let XZ (rc : IdxZK M K → ℝ) (p : SZ) : ℝ := isingSpin p.2 * pspinCavityZ M K β rc p.1
    let YZ (ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ)) (p : SZ) : ℝ :=
      isingSpin p.2 * Z_lim ω' p.1
    let L_Z : ((Fin M → Bool) → ℝ) →L[ℝ] (SZ → ℝ) :=
      { toFun f p := isingSpin p.2 * f p.1
        map_add' f₁ f₂ := by ext p; simp [mul_add]
        map_smul' c f := by ext p; simp; ring
        cont := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p.1) }
    have hXZ_gauss : HasGaussianLaw XZ (pspinCavityZMeasure M K) :=
      (hasGaussianLaw_pspinCavityZ M K β).map_fun L_Z
    have hYZ_gauss : HasGaussianLaw YZ P' := hZ_lim_gauss.map_fun L_Z
    have hEXZ (p : SZ) : ∫ rc, XZ rc p ∂pspinCavityZMeasure M K = 0 := by
      simp_rw [XZ, integral_const_mul, integral_pspinCavityZ, mul_zero]
    have hEYZ (p : SZ) : ∫ ω', YZ ω' p ∂P' = 0 := by
      simp_rw [YZ, integral_const_mul, hEZ_lim, mul_zero]
    have hAZ_eq : AZ q = ∫ rc, Real.log (∑ p : SZ, Real.exp (bZ p + XZ rc p))
        ∂pspinCavityZMeasure M K := by
      refine integral_congr_ae (.of_forall fun rc ↦ ?_)
      dsimp only; congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos := hw_pos_fn q τ
      have hexp (b : Bool) : Real.exp (bZ (τ, b) + XZ rc (τ, b)) =
          w q τ * Real.exp (isingSpin b * (pspinCavityZ M K β rc τ + h)) := by
        rw [← Real.exp_log hw_pos, ← Real.exp_add]; congr 1; simp only [bZ, XZ]; ring
      simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        one_mul, neg_one_mul, Real.cosh_eq]; ring
    have hBZ_eq : BZ q = ∫ ω', Real.log (∑ p : SZ, Real.exp (bZ p + YZ ω' p)) ∂P' := by
      refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
      dsimp only; congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hw_pos := hw_pos_fn q τ
      have hexp (b : Bool) : Real.exp (bZ (τ, b) + YZ ω' (τ, b)) =
          w q τ * Real.exp (isingSpin b * (Z_lim ω' τ + h)) := by
        rw [← Real.exp_log hw_pos, ← Real.exp_add]; congr 1; simp only [bZ, YZ]; ring
      simp_rw [hexp, ← Finset.mul_sum, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        one_mul, neg_one_mul, Real.cosh_eq]; ring
    rw [hAZ_eq, hBZ_eq]
    refine abs_integral_logSumExp_sub_le bZ hXZ_gauss hEXZ hYZ_gauss hEYZ fun p₁ p₂ ↦ ?_
    have hc1 : cov[fun rc ↦ XZ rc p₁, fun rc ↦ XZ rc p₂; pspinCavityZMeasure M K] =
        (isingSpin p₁.2 * isingSpin p₂.2) *
          cov[fun rc ↦ pspinCavityZ M K β rc p₁.1, fun rc ↦ pspinCavityZ M K β rc p₂.1;
            pspinCavityZMeasure M K] := by
      simp_rw [XZ, covariance_const_mul_left, covariance_const_mul_right]; ring
    have hc2 : cov[fun ω' ↦ YZ ω' p₁, fun ω' ↦ YZ ω' p₂; P'] =
        (isingSpin p₁.2 * isingSpin p₂.2) *
          cov[fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr p₁.1),
            fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr p₂.1); pspinCavityZMeasure N K] := by
      simp_rw [YZ, covariance_const_mul_left, covariance_const_mul_right]
      have hcov_fst : cov[fun ω' ↦ Z_lim ω' p₁.1, fun ω' ↦ Z_lim ω' p₂.1; P'] =
          cov[fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr p₁.1),
            fun rc' ↦ pspinLimZ N K β rc' (pertExtSpinRestr p₂.1); pspinCavityZMeasure N K] := by
        dsimp only [Z_lim, P']
        exact cov_prod_fst'
          ((hasGaussianLaw_pspinLimZ N K β).eval (pertExtSpinRestr p₁.1)).aemeasurable
          ((hasGaussianLaw_pspinLimZ N K β).eval (pertExtSpinRestr p₂.1)).aemeasurable
      rw [hcov_fst]; ring
    rw [hc1, hc2, ← mul_sub, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, one_mul]
    exact abs_cov_pspinCavityZ_sub_pspinLimZ_le hN m K β p₁.1 p₂.1
  have hAY_sub_BY (q : Q) :
      |AY q - BY q| ≤
        (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ)) *
          (((m : ℝ) + 1) / (N : ℝ)) := by
    let SY := Fin M → Bool
    let bY (τ : SY) : ℝ := Real.log (w q τ)
    let XY (y : IdxK M K → ℝ) (τ : SY) : ℝ := pspinCavityY M K β y τ
    let YY (ω' : (IdxZK N K → ℝ) × (IdxK N K → ℝ)) (τ : SY) : ℝ := Y_lim ω' τ
    have hXY_gauss : HasGaussianLaw XY (canonMeasureK M K) := hasGaussianLaw_pspinCavityY M K β
    have hEXY (τ : SY) : ∫ y, XY y τ ∂canonMeasureK M K = 0 := integral_pspinCavityY M K β τ
    have hAY_eq : AY q = ∫ y, Real.log (∑ τ : SY, Real.exp (bY τ + XY y τ))
        ∂canonMeasureK M K := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Real.exp_add, Real.exp_log (hw_pos_fn q τ)]
    have hBY_eq : BY q = ∫ ω', Real.log (∑ τ : SY, Real.exp (bY τ + YY ω' τ)) ∂P' := by
      refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
      dsimp only; congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Real.exp_add, Real.exp_log (hw_pos_fn q τ)]
    rw [hAY_eq, hBY_eq]
    refine abs_integral_logSumExp_sub_le bY hXY_gauss hEXY hY_lim_gauss hEY_lim fun τ₁ τ₂ ↦ ?_
    have hcov_snd : cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P'] =
        cov[fun y' ↦ pspinLimY N K β y' (pertExtSpinRestr τ₁),
          fun y' ↦ pspinLimY N K β y' (pertExtSpinRestr τ₂); canonMeasureK N K] := by
      dsimp only [Y_lim, P']
      exact cov_prod_snd'
        ((hasGaussianLaw_pspinLimY N K β).eval (pertExtSpinRestr τ₁)).aemeasurable
        ((hasGaussianLaw_pspinLimY N K β).eval (pertExtSpinRestr τ₂)).aemeasurable
    change |cov[fun y ↦ pspinCavityY M K β y τ₁,
        fun y ↦ pspinCavityY M K β y τ₂; canonMeasureK M K] -
        cov[fun ω' ↦ Y_lim ω' τ₁, fun ω' ↦ Y_lim ω' τ₂; P']| ≤ _
    rw [hcov_snd]
    exact abs_cov_pspinCavityY_sub_pspinLimY_le hN m K β τ₁ τ₂
  have hcomp_A_B :
      |(∫ q, (AZ q - AY q) ∂P) - ∫ q, (BZ q - BY q) ∂P| ≤
        ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
          (((m : ℝ) + 1) / (N : ℝ)) := by
    rw [← integral_sub (f := fun q ↦ AZ q - AY q) (g := fun q ↦ BZ q - BY q)
      (hAZ_int.sub hAY_int) (hBZ_int.sub hBY_int), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt (q : Q) : ‖(AZ q - AY q) - (BZ q - BY q)‖ ≤
        ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
          (((m : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.norm_eq_abs]
      calc |(AZ q - AY q) - (BZ q - BY q)|
          = |(AZ q - BZ q) - (AY q - BY q)| := by ring_nf
        _ ≤ |AZ q - BZ q| + |AY q - BY q| := abs_sub _ _
        _ ≤ _ := add_le_add (hAZ_sub_BZ q) (hAY_sub_BY q)
        _ = _ := by ring
    have hm := integral_mono (f := fun q ↦ ‖(AZ q - AY q) - (BZ q - BY q)‖)
      ((hAZ_int.sub hAY_int).sub (hBZ_int.sub hBY_int)).norm (integrable_const _) hpt
    simpa only [integral_const, probReal_univ, one_smul] using hm
  have hint_succ_xz := integrable_log_pspinExtPartition_xz N (m + 1) K β h (pertScale N) u
  have hint_curr_xz := integrable_log_pspinExtPartition_xz N m K β h (pertScale N) u
  have hdiff_split :
      |(∫ q, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
            (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N (m + 1) K) -
        (∫ q, Real.log (pspinExtPartition N m K β pspinUnitW
            (pspinFieldF0 M h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N m K) -
        ∫ q, (AZ q - AY q) ∂P| ≤
        (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) := by
    let f1 (y : PertSpinIdx N N → ℝ) : ℝ :=
      ∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
        (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u x y) ∂canonMeasureK (N + (m + 1)) K
    let f2 (y : PertSpinIdx N N → ℝ) : ℝ :=
      ∫ x, Real.log (pspinExtPartition N m K β pspinUnitW
        (pspinFieldF0 M h) (pertScale N) u x y) ∂canonMeasureK M K
    let fA (y : PertSpinIdx N N → ℝ) : ℝ :=
      ∫ x', (AZ (x', y) - AY (x', y)) ∂canonMeasureK M K
    have h1 :
        (∫ q, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
            (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u q.1 q.2)
            ∂pspinExtXZMeasure N (m + 1) K) = ∫ y, f1 y ∂pertCouplingMeasure N N := by
      rw [pspinExtXZMeasure_def]; exact integral_prod_symm _ hint_succ_xz
    have h2 :
        (∫ q, Real.log (pspinExtPartition N m K β pspinUnitW
            (pspinFieldF0 M h) (pertScale N) u q.1 q.2) ∂pspinExtXZMeasure N m K) =
          ∫ y, f2 y ∂pertCouplingMeasure N N := by
      rw [pspinExtXZMeasure_def]; exact integral_prod_symm _ hint_curr_xz
    have h1_int : Integrable f1 (pertCouplingMeasure N N) := hint_succ_xz.integral_prod_right
    have h2_int : Integrable f2 (pertCouplingMeasure N N) := hint_curr_xz.integral_prod_right
    have hA_z : (∫ q, (AZ q - AY q) ∂P) = ∫ y, fA y ∂pertCouplingMeasure N N := by
      change ∫ q, (AZ q - AY q) ∂((canonMeasureK M K).prod (pertCouplingMeasure N N)) = _
      exact integral_prod_symm _ (hAZ_int.sub hAY_int)
    have hae_AZ := ((integrable_prod_iff' hAZ_int.aestronglyMeasurable).mp hAZ_int).1
    have hae_AY := ((integrable_prod_iff' hAY_int.aestronglyMeasurable).mp hAY_int).1
    have hA_int_z : Integrable fA (pertCouplingMeasure N N) :=
      (hAZ_int.sub hAY_int).integral_prod_right
    have hsub12 : (∫ y, f1 y ∂pertCouplingMeasure N N) - (∫ y, f2 y ∂pertCouplingMeasure N N) =
        ∫ y, (f1 y - f2 y) ∂pertCouplingMeasure N N := (integral_sub h1_int h2_int).symm
    have hsub12A :
        (∫ y, (f1 y - f2 y) ∂pertCouplingMeasure N N) -
          (∫ y, fA y ∂pertCouplingMeasure N N) =
          ∫ y, ((f1 y - f2 y) - fA y) ∂pertCouplingMeasure N N :=
      (integral_sub (h1_int.sub h2_int) hA_int_z).symm
    rw [h1, h2, hsub12, hA_z, hsub12A, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae_pt : ∀ᵐ z ∂pertCouplingMeasure N N,
        ‖(f1 z - f2 z) - fA z‖ ≤
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) := by
      filter_upwards [hae_AZ, hae_AY] with z hzAZ hzAY
      dsimp only [f1, f2, fA, M]
      rw [Real.norm_eq_abs, integral_log_pspinExtPartition_eq hN m K β h u z,
        integral_sub hzAZ hzAY]
      dsimp only [AZ, AY, w, β_eff, M]
      have hs := integral_log_pspinExtPartition_succ_split hN m K β h u z
      have hid :
          ((∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
                (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u x z)
              ∂canonMeasureK (N + (m + 1)) K) -
            ((∫ x', Real.log (pspinExtPartition N m K β_eff pspinUnitW
                (pspinFieldF0 M h) (pertScale N) u x' z) ∂canonMeasureK M K) +
              ∫ x', AY (x', z) ∂canonMeasureK M K)) -
            ((∫ x', AZ (x', z) ∂canonMeasureK M K) - ∫ x', AY (x', z) ∂canonMeasureK M K) =
          (∫ x, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
                (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u x z)
              ∂canonMeasureK (N + (m + 1)) K) -
            ((∫ x', Real.log (pspinExtPartition N m K β_eff pspinUnitW
                (pspinFieldF0 M h) (pertScale N) u x' z) ∂canonMeasureK M K) +
              ∫ x', AZ (x', z) ∂canonMeasureK M K) := by ring
      dsimp only [AZ, AY, w, β_eff, M] at hid
      change |(_ - (_ + ∫ x', ∫ y, Real.log (∑ τ, pspinExtWeight (pspinBaseEffTemp (N + m) β)
          pspinUnitW (pspinFieldF0 (N + m) h) (pertScale N) u x' z τ *
            Real.exp (pspinCavityY (N + m) K β y τ)) ∂canonMeasureK (N + m) K
            ∂canonMeasureK (N + m) K)) -
          (_ - ∫ x', ∫ y, Real.log (∑ τ, pspinExtWeight (pspinBaseEffTemp (N + m) β)
          pspinUnitW (pspinFieldF0 (N + m) h) (pertScale N) u x' z τ *
            Real.exp (pspinCavityY (N + m) K β y τ)) ∂canonMeasureK (N + m) K
            ∂canonMeasureK (N + m) K)| ≤ _
      rw [hid]
      exact hs
    have hm := integral_mono_ae ((h1_int.sub h2_int).sub hA_int_z).norm (integrable_const _) hae_pt
    rw [integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hB_le : (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(pspinExtOverlapLawAt N m K β_eff pspinUnitW pspinUnitW_nonneg sum_pspinUnitW
          (pspinFieldF0 M h) u : Measure OverlapArray)) ≤
      (∫ q, (BZ q - BY q) ∂P) +
        (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * ∑ k : Fin K, pspinCoeffZ β K k) +
          8 * Real.exp (-L / 2 + 9 / 2 * ∑ k : Fin K, pspinCoeffY β K k)) :=
    (le_add_of_sub_left_le (le_trans (le_abs_self _) hbridge)).trans_eq (by ring)
  have hAB_le : ∫ q, (BZ q - BY q) ∂P ≤
      (∫ q, (AZ q - AY q) ∂P) +
        ((∑ k : Fin K, pspinCoeffZ β K k * ((2 * (k.1 + 1) : ℕ) : ℝ)) +
          (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * ((2 * (k.1 + 1) * (k.1 + 2) : ℕ) : ℝ))) *
          (((m : ℝ) + 1) / (N : ℝ)) := by
    linarith [neg_le_of_abs_le hcomp_A_B]
  have hA_le : ∫ q, (AZ q - AY q) ∂P ≤
      ((∫ q, Real.log (pspinExtPartition N (m + 1) K β pspinUnitW
            (pspinFieldF0 (N + (m + 1)) h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N (m + 1) K) -
        ∫ q, Real.log (pspinExtPartition N m K β pspinUnitW
            (pspinFieldF0 M h) (pertScale N) u q.1 q.2)
          ∂pspinExtXZMeasure N m K) +
        (∑ k : Fin K, (β (k.1 + 2)) ^ 2 * (2 : ℝ) ^ (k.1 + 2)) / ((N : ℝ) + (m : ℝ) + 1) := by
    linarith [neg_le_of_abs_le hdiff_split]
  linarith

end PSpinOverlapBridge

end ProbabilityTheory
