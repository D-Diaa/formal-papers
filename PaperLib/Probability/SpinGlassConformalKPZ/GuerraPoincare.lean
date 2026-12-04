module

public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianInterp
public import PaperLib.Probability.SpinGlassConformalKPZ.GenPerturbedGG
public import PaperLib.Probability.SpinGlassConformalKPZ.MixedParisiTrunc
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinConc
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleNode

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Guerra RSB Interpolation Setup & Uniform Gaussian-Poincaré Variance Bound

Provides the finite-`N` Guerra interpolation coefficients, covariance comparison identity,
and `B`-independent Gaussian-Poincaré variance bound (`variance_guerraGenPert_le`) used in
`MixedParisiUpper`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GuerraPrep

/-- Coupling index for the truncated mixed `p`-spin Hamiltonian up to order `M + 1`. -/
abbrev TruncCouplingIdx (N M : ℕ) : Type := Σ j : Fin M, (Fin (j.1 + 2) → Fin N)

/-- Non-perturbative Gaussian index set for the Guerra interpolation. -/
abbrev GuerraIdx (N M k : ℕ) (B : Fin k → ℕ) : Type :=
  TruncCouplingIdx N M ⊕ RuelleNode k B ⊕ (Fin N × RuelleNode k B)

/-- Combined Gaussian index set (non-perturbative plus perturbation couplings) for Guerra. -/
abbrev GuerraFullIdx (N M k : ℕ) (B : Fin k → ℕ) : Type :=
  GuerraIdx N M k B ⊕ PertSpinIdx N N

/-- Joint configuration space `(Ising spin, Ruelle leaf)` for Guerra interpolation. -/
abbrev GuerraSpin (N k : ℕ) (B : Fin k → ℕ) : Type :=
  (Fin N → Bool) × RuelleLeaf k B

lemma ruelleLeaf_nonempty : ∀ {k : ℕ} {B : Fin k → ℕ}, PosBranching B →
    Nonempty (RuelleLeaf k B)
  | 0, _, _ => ⟨()⟩
  | _ + 1, _, hB =>
    let ⟨r⟩ := ruelleLeaf_nonempty (posBranching_succ hB)
    ⟨(⟨0, hB 0⟩, r)⟩

lemma guerraSpin_nonempty {N k : ℕ} {B : Fin k → ℕ} (hB : PosBranching B) :
    Nonempty (GuerraSpin N k B) :=
  let ⟨r⟩ := ruelleLeaf_nonempty hB
  ⟨(fun _ ↦ false, r)⟩

/-- Deterministic base bias `log v_α + h ∑_i σ_i` for Guerra spin-leaf configurations. -/
noncomputable def guerraBaseBias {N k : ℕ} {B : Fin k → ℕ}
    (m : Fin k → ℝ) (ωW : RuelleWeightState k B) (h : ℝ) (s : GuerraSpin N k B) : ℝ :=
  Real.log (leafWeight m B ωW s.2) + h * ∑ i : Fin N, isingSpin (s.1 i)

lemma guerraBaseBias_def {N k : ℕ} {B : Fin k → ℕ}
    (m : Fin k → ℝ) (ωW : RuelleWeightState k B) (h : ℝ) (s : GuerraSpin N k B) :
    guerraBaseBias (N := N) m ωW h s =
      Real.log (leafWeight m B ωW s.2) + h * ∑ i : Fin N, isingSpin (s.1 i) := rfl

/-- Bulk `t = 0` Gaussian coupling coefficients (`p`-spin Hamiltonian plus Ruelle `θ` field). -/
noncomputable def guerraC1 {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (b₀ : Fin k → ℝ)
    (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
  match p with
  | Sum.inl (Sum.inl pJ) =>
      (pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
        ∏ r : Fin (pJ.1.1 + 2), isingSpin (s.1 (pJ.2 r))
  | Sum.inl (Sum.inr (Sum.inl nd)) =>
      if ruelleNodeMem s.2 nd then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd) else 0
  | _ => 0

lemma guerraC1_def {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (b₀ : Fin k → ℝ)
    (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) :
    guerraC1 β b₀ p s = match p with
      | Sum.inl (Sum.inl pJ) =>
          (pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (pJ.1.1 + 2), isingSpin (s.1 (pJ.2 r))
      | Sum.inl (Sum.inr (Sum.inl nd)) =>
          if ruelleNodeMem s.2 nd then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd) else 0
      | _ => 0 := rfl

@[simp] lemma guerraC1_inr {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (b₀ : Fin k → ℝ) (p : PertSpinIdx N N) (s : GuerraSpin N k B) :
    guerraC1 (M := M) β b₀ (Sum.inr p) s = 0 := rfl

/-- Decoupled `t = 1` Gaussian coupling coefficients (single-site Ruelle `v` cavity fields). -/
noncomputable def guerraC2 {N M k : ℕ} {B : Fin k → ℕ}
    (a₀ : Fin k → ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
  match p with
  | Sum.inl (Sum.inr (Sum.inr (i, nd))) =>
      if ruelleNodeMem s.2 nd then isingSpin (s.1 i) * a₀ (ruelleNodeDepth nd) else 0
  | _ => 0

lemma guerraC2_def {N M k : ℕ} {B : Fin k → ℕ}
    (a₀ : Fin k → ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) :
    guerraC2 a₀ p s = match p with
      | Sum.inl (Sum.inr (Sum.inr (i, nd))) =>
          if ruelleNodeMem s.2 nd then isingSpin (s.1 i) * a₀ (ruelleNodeDepth nd) else 0
      | _ => 0 := rfl

/-- Multi-spin perturbation coupling coefficients in the Guerra full Hamiltonian. -/
noncomputable def guerraC0 {N M k : ℕ} {B : Fin k → ℕ}
    (u : Fin N → ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
  match p with
  | Sum.inr pPert =>
      pertScale N * pertWeight pPert.1.1 * u pPert.1 *
        (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ *
        ∏ j : Fin (pPert.1.1 + 1), isingSpin (s.1 (pPert.2 j))
  | _ => 0

lemma guerraC0_def {N M k : ℕ} {B : Fin k → ℕ}
    (u : Fin N → ℝ) (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) :
    guerraC0 u p s = match p with
      | Sum.inr pPert =>
          pertScale N * pertWeight pPert.1.1 * u pPert.1 *
            (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ *
            ∏ j : Fin (pPert.1.1 + 1), isingSpin (s.1 (pPert.2 j))
      | _ => 0 := rfl

lemma guerra_disjoint {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (a₀ b₀ : Fin k → ℝ) (u : Fin N → ℝ)
    (p : GuerraFullIdx N M k B) :
    ((∀ s, guerraC2 a₀ p s = 0) ∧ (∀ s, guerraC0 u p s = 0)) ∨
    ((∀ s, guerraC1 β b₀ p s = 0) ∧ (∀ s, guerraC0 u p s = 0)) ∨
    ((∀ s, guerraC1 β b₀ p s = 0) ∧ (∀ s, guerraC2 a₀ p s = 0)) := by
  rcases p with ((pJ | nd | ⟨i, nd⟩) | pPert)
  · exact Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact Or.inr (Or.inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
  · exact Or.inr (Or.inr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

private lemma pSpinCovSeries_trunc_mul_eq {N M : ℕ} (hN : 1 ≤ N) (β : ℕ → ℝ)
    (σ τ : Fin N → Bool) :
    (∑ pJ : TruncCouplingIdx N M,
      ((pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (σ (pJ.2 r))) *
        ((pSpinTruncWeights M β (pJ.1.1 + 2) / (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) *
          ∏ r : Fin (pJ.1.1 + 2), isingSpin (τ (pJ.2 r)))) =
      (N : ℝ) * pSpinCovSeries (pSpinTruncWeights M β) (pSpinOverlap σ τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Fintype.sum_sigma]
  have hterm (j : Fin M) :
      (∑ idx : Fin (j.1 + 2) → Fin N,
        ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r))) *
          ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (j.1 + 2), isingSpin (τ (idx r)))) =
        (N : ℝ) * (pSpinTruncWeights M β (j.1 + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (j.1 + 2) := by
    have hpow_N :
        ((N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (j.1 + 1) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hNpos.le, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have hinner (idx : Fin (j.1 + 2) → Fin N) :
        ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r))) *
          ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            ∏ r : Fin (j.1 + 2), isingSpin (τ (idx r))) =
          ((pSpinTruncWeights M β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) *
            ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r)) * isingSpin (τ (idx r)) := by
      have hmul :
          (pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
            (pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) =
            (pSpinTruncWeights M β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1) := by
        rw [div_mul_div_comm, ← sq, ← sq, hpow_N]
      calc ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
              ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r))) *
            ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
              ∏ r : Fin (j.1 + 2), isingSpin (τ (idx r)))
          = ((pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) *
              (pSpinTruncWeights M β (j.1 + 2) / (N : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2))) *
              ((∏ r : Fin (j.1 + 2), isingSpin (σ (idx r))) *
                (∏ r : Fin (j.1 + 2), isingSpin (τ (idx r)))) := by ring
        _ = ((pSpinTruncWeights M β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) *
              ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r)) * isingSpin (τ (idx r)) := by
            rw [hmul, Finset.prod_mul_distrib]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum_ov :
        (∑ idx : Fin (j.1 + 2) → Fin N,
          ∏ r : Fin (j.1 + 2), isingSpin (σ (idx r)) * isingSpin (τ (idx r))) =
          (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ (j.1 + 2) := by
      simpa [Fintype.piFinset_univ] using
        (Fintype.sum_pow (fun i : Fin N ↦ isingSpin (σ i) * isingSpin (τ i)) (j.1 + 2)).symm
    have hov : (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) =
        (N : ℝ) * pSpinOverlap σ τ := by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
      simp only [Function.comp_apply]
      field_simp [hNpos.ne']
    rw [hsum_ov, hov, mul_pow]
    have hpow_succ : (N : ℝ) ^ (j.1 + 2) = (N : ℝ) * (N : ℝ) ^ (j.1 + 1) := by
      rw [pow_succ']
    rw [hpow_succ]
    field_simp [(pow_pos hNpos _).ne']
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (N : ℝ) * (pSpinTruncWeights M β (j + 2)) ^ 2 *
      (pSpinOverlap σ τ) ^ (j + 2)),
    pSpinCovSeries_def]
  have htsum :
      (∑' j : ℕ, (pSpinTruncWeights M β (j + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (j + 2)) =
        ∑ j ∈ Finset.range M,
          (pSpinTruncWeights M β (j + 2)) ^ 2 * (pSpinOverlap σ τ) ^ (j + 2) := by
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [pSpinTruncWeights_def, show ¬ j + 2 < M + 2 by omega]
  rw [htsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma sum_ising_mul_eq_overlap {N : ℕ} (hN : 1 ≤ N) (σ τ : Fin N → Bool) :
    (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) = (N : ℝ) * pSpinOverlap σ τ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_apply]
  field_simp [hNpos.ne']

lemma cov_diff_guerra_eq {N M n : ℕ} (hN : 1 ≤ N) {B : Fin (2 ^ n) → ℕ}
    (β : ℕ → ℝ) (q : Fin (2 ^ n + 1) → ℝ)
    (hq0 : q 0 = 0) (hq_last : q (Fin.last (2 ^ n)) = 1)
    (hq_mono : Monotone q) (hβM : IsAdmissiblePSpinWeights (pSpinTruncWeights M β))
    (s t : GuerraSpin N (2 ^ n) B) :
    let βM := pSpinTruncWeights M β
    let k := 2 ^ n
    let v : Fin k → ℝ :=
      fun r ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)
    let θ : Fin k → ℝ :=
      fun r ↦ pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)
    let a₀ : Fin k → ℝ := fun r ↦ √(v r)
    let b₀ : Fin k → ℝ := fun r ↦ √(θ r)
    let C₁ (x y : GuerraSpin N k B) : ℝ :=
      ∑ p : GuerraFullIdx N M k B, guerraC1 β b₀ p x * guerraC1 β b₀ p y
    let C₂ (x y : GuerraSpin N k B) : ℝ :=
      ∑ p : GuerraFullIdx N M k B, guerraC2 a₀ p x * guerraC2 a₀ p y
    let ql : ℝ := q (meetDepth s.2 t.2)
    (-(C₁ s s - C₁ s t) + (C₂ s s - C₂ s t) =
      (N : ℝ) * (pSpinCovSeries βM (pSpinOverlap s.1 t.1) - pSpinCovSeries βM ql -
        pSpinCovDeriv βM ql * (pSpinOverlap s.1 t.1 - ql))) := by
  intro βM k v θ a₀ b₀ C₁ C₂ ql
  have hq_nonneg (r : Fin (k + 1)) : 0 ≤ q r := hq0 ▸ hq_mono (Fin.zero_le r)
  have hq_le_one (r : Fin (k + 1)) : q r ≤ 1 := hq_last ▸ hq_mono (Fin.le_last r)
  have hv_nn (r : Fin k) : 0 ≤ v r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβM ⟨hq_nonneg _, hq_le_one _⟩
      ⟨hq_nonneg _, hq_le_one _⟩ (hq_mono (Fin.castSucc_le_succ r)))
  have hθ_nn (r : Fin k) : 0 ≤ θ r :=
    sub_nonneg.mpr (monotoneOn_pSpinCovTheta hβM ⟨hq_nonneg _, hq_le_one _⟩
      ⟨hq_nonneg _, hq_le_one _⟩ (hq_mono (Fin.castSucc_le_succ r)))
  have hsum_sub (f : Fin (k + 1) → ℝ) (d : Fin (k + 1)) :
      (∑ r : Fin k, if (r : ℕ) < (d : ℕ) then f r.succ - f r.castSucc else 0) =
        f d - f 0 := by
    let g : ℕ → ℝ := fun i ↦ if hi : i ≤ k then f ⟨i, Nat.lt_succ_of_le hi⟩ else 0
    have hsum :
        (∑ r : Fin k, if (r : ℕ) < (d : ℕ) then f r.succ - f r.castSucc else 0) =
          ∑ i ∈ Finset.range (d : ℕ), (g (i + 1) - g i) := by
      have hd_le : (d : ℕ) ≤ k := Nat.le_of_lt_succ d.2
      have hsplit := Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
        (p := fun r : Fin k ↦ (r : ℕ) < (d : ℕ))
        (f := fun r : Fin k ↦ f r.succ - f r.castSucc)
      have hfilt :
          (∑ r : Fin k, if (r : ℕ) < (d : ℕ) then f r.succ - f r.castSucc else 0) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ (r : ℕ) < (d : ℕ)),
              (f r.succ - f r.castSucc) := by
        rw [← hsplit]
      rw [hfilt]
      refine Finset.sum_bij (fun r _ ↦ (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro i hi
        have hid : i < (d : ℕ) := Finset.mem_range.mp hi
        refine ⟨⟨i, lt_of_lt_of_le hid hd_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid⟩, rfl⟩
      · intro r _
        have hr1 : (r : ℕ) + 1 ≤ k := Nat.succ_le_of_lt r.2
        simp only [g, r.2.le, hr1, ↓reduceDIte]
        rfl
    rw [hsum, Finset.sum_range_sub g (d : ℕ)]
    simp only [g, Nat.le_of_lt_succ d.2, Nat.zero_le k, ↓reduceDIte]
    rfl
  have hC1_eq (x y : GuerraSpin N k B) :
      C₁ x y = (N : ℝ) * pSpinCovSeries βM (pSpinOverlap x.1 y.1) +
        (N : ℝ) * pSpinCovTheta βM (q (meetDepth x.2 y.2)) := by
    dsimp only [C₁]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hz1 :
        (∑ p : Fin N × RuelleNode k B,
          guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inr p))) x *
          guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inr p))) y) = 0 := by
      simp [guerraC1]
    have hz2 :
        (∑ p : PertSpinIdx N N, guerraC1 (M := M) β b₀ (Sum.inr p) x *
          guerraC1 (M := M) β b₀ (Sum.inr p) y) = 0 := by
      simp [guerraC1]
    have h1 :
        (∑ p : TruncCouplingIdx N M, guerraC1 β b₀ (Sum.inl (Sum.inl p)) x *
          guerraC1 β b₀ (Sum.inl (Sum.inl p)) y) =
          (N : ℝ) * pSpinCovSeries βM (pSpinOverlap x.1 y.1) :=
      pSpinCovSeries_trunc_mul_eq hN β x.1 y.1
    have h2 :
        (∑ nd : RuelleNode k B, guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inl nd))) x *
          guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inl nd))) y) =
          (N : ℝ) * pSpinCovTheta βM (q (meetDepth x.2 y.2)) := by
      have heq := sum_ruelleNode_mul_eq_meetDepth (fun r ↦ Real.sqrt (N : ℝ) * b₀ r) x.2 y.2
      have hterm (nd : RuelleNode k B) :
          guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inl nd))) x *
            guerraC1 (M := M) β b₀ (Sum.inl (Sum.inr (Sum.inl nd))) y =
            (if ruelleNodeMem x.2 nd
              then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd) else 0) *
            (if ruelleNodeMem y.2 nd
              then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd) else 0) :=
        rfl
      simp_rw [hterm, heq]
      have hsq (r : Fin k) :
          (Real.sqrt (N : ℝ) * b₀ r) ^ 2 = (N : ℝ) * θ r := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (hθ_nn r)]
      simp_rw [show ∀ r : Fin k,
          (if (r : ℕ) < (meetDepth x.2 y.2 : ℕ)
            then (Real.sqrt (N : ℝ) * b₀ r) ^ 2 else 0) =
            (N : ℝ) * if (r : ℕ) < (meetDepth x.2 y.2 : ℕ) then θ r else 0 by
          intro r; split_ifs with hr <;> [exact hsq r; ring], ← Finset.mul_sum]
      rw [hsum_sub (fun r ↦ pSpinCovTheta βM (q r)) (meetDepth x.2 y.2), hq0,
        pSpinCovTheta_zero_right, sub_zero]
    rw [hz1, hz2, h1, h2, add_zero, add_zero]
  have hC2_eq (x y : GuerraSpin N k B) :
      C₂ x y = (N : ℝ) * pSpinOverlap x.1 y.1 * pSpinCovDeriv βM (q (meetDepth x.2 y.2)) := by
    dsimp only [C₂]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hz1 :
        (∑ p : TruncCouplingIdx N M, guerraC2 a₀ (Sum.inl (Sum.inl p)) x *
          guerraC2 a₀ (Sum.inl (Sum.inl p)) y) = 0 := by
      simp [guerraC2]
    have hz2 :
        (∑ nd : RuelleNode k B, guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inl nd))) x *
          guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inl nd))) y) = 0 := by
      simp [guerraC2]
    have hz3 :
        (∑ p : PertSpinIdx N N,
          guerraC2 (M := M) a₀ (Sum.inr p) x * guerraC2 (M := M) a₀ (Sum.inr p) y) = 0 := by
      simp [guerraC2]
    rw [hz1, hz2, hz3, zero_add, zero_add, add_zero, Fintype.sum_prod_type]
    have hinner (i : Fin N) :
        (∑ nd : RuelleNode k B,
          guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inr (i, nd)))) x *
            guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inr (i, nd)))) y) =
          (isingSpin (x.1 i) * isingSpin (y.1 i)) * pSpinCovDeriv βM (q (meetDepth x.2 y.2)) := by
      have hterm (nd : RuelleNode k B) :
          guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inr (i, nd)))) x *
            guerraC2 (M := M) a₀ (Sum.inl (Sum.inr (Sum.inr (i, nd)))) y =
            (isingSpin (x.1 i) * isingSpin (y.1 i)) *
              ((if ruelleNodeMem x.2 nd then a₀ (ruelleNodeDepth nd) else 0) *
                (if ruelleNodeMem y.2 nd then a₀ (ruelleNodeDepth nd) else 0)) := by
        dsimp only [guerraC2]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, sum_ruelleNode_mul_eq_meetDepth a₀ x.2 y.2]
      congr 1
      simp_rw [show ∀ r : Fin k,
          (if (r : ℕ) < (meetDepth x.2 y.2 : ℕ) then a₀ r ^ 2 else 0) =
            if (r : ℕ) < (meetDepth x.2 y.2 : ℕ) then v r else 0 by
          intro r; split_ifs with hr <;> [exact Real.sq_sqrt (hv_nn r); rfl]]
      rw [hsum_sub (fun r ↦ pSpinCovDeriv βM (q r)) (meetDepth x.2 y.2), hq0,
        pSpinCovDeriv_zero_right, sub_zero]
    simp_rw [hinner, ← Finset.sum_mul, sum_ising_mul_eq_overlap hN x.1 y.1]
  rw [hC1_eq s s, hC1_eq s t, hC2_eq s s, hC2_eq s t, meetDepth_self, hq_last,
    pSpinOverlap_self hN s.1, mul_one, pSpinCovTheta_def βM 1, one_mul]
  have hθ_ql : pSpinCovTheta βM ql = ql * pSpinCovDeriv βM ql - pSpinCovSeries βM ql :=
    pSpinCovTheta_def βM ql
  dsimp only [ql] at hθ_ql ⊢
  rw [hθ_ql]
  ring

private lemma pSpinCovSeries_taylor_nonneg {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 ≤ pSpinCovSeries β R - pSpinCovSeries β q - pSpinCovDeriv β q * (R - q) := by
  rcases eq_or_ne q R with rfl | hne
  · simp
  · have hcont : ContinuousOn (pSpinCovSeries β) (Set.uIcc q R) :=
      (continuousOn_pSpinCovSeries hβ).mono (Set.uIcc_subset_Icc
        ⟨by linarith, hq1⟩ ⟨by linarith, hR1⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.uIcc_of_le hlt.le] at hcont
      obtain ⟨c, hc, hce⟩ :=
        exists_hasDerivAt_eq_slope (pSpinCovSeries β) (pSpinCovDeriv β) hlt
          hcont fun x hx ↦ (hasDerivAt_pSpinCovSeries hβ (abs_le.mpr
            ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      have hc0 : 0 ≤ c := by linarith [hc.1]
      have hc1 : c ≤ 1 := by linarith [hc.2]
      have hslope : pSpinCovSeries β R - pSpinCovSeries β q = pSpinCovDeriv β c * (R - q) := by
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hce
        exact hce.symm
      rw [hslope]
      have hm := monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩ ⟨hc0, hc1⟩ hc.1.le
      nlinarith [sub_pos.mpr hlt]
    · rw [Set.uIcc_of_ge hgt.le] at hcont
      obtain ⟨c, hc, hce⟩ :=
        exists_hasDerivAt_eq_slope (pSpinCovSeries β) (pSpinCovDeriv β) hgt
          hcont fun x hx ↦ (hasDerivAt_pSpinCovSeries hβ (abs_le.mpr
            ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      have hc0 : 0 ≤ c := by linarith [hc.1]
      have hc1 : c ≤ 1 := by linarith [hc.2]
      have hslope : pSpinCovSeries β q - pSpinCovSeries β R = pSpinCovDeriv β c * (q - R) := by
        rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hce
        exact hce.symm
      have hslope' : pSpinCovSeries β R - pSpinCovSeries β q = pSpinCovDeriv β c * (R - q) := by
        linarith
      rw [hslope']
      have hm := monotoneOn_pSpinCovDeriv hβ ⟨hc0, hc1⟩ ⟨hq0, hq1⟩ hc.2.le
      nlinarith [sub_pos.mpr hgt]

private lemma abs_pSpinCovSeries_le_mul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {s : ℝ} (hs : |s| ≤ 1) :
    |pSpinCovSeries β s| ≤ pSpinCovSeries β 1 * |s| := by
  rw [pSpinCovSeries_def, pSpinCovSeries_one]
  have hs_cov : Summable (fun k : ℕ ↦ (β (k + 2)) ^ 2 * s ^ (k + 2)) :=
    hβ.summable_covSeries hs
  have hs_abs : Summable (fun k : ℕ ↦ |(β (k + 2)) ^ 2 * s ^ (k + 2)|) := hs_cov.abs
  have hs_1 : Summable (fun k : ℕ ↦ (β (k + 2)) ^ 2 * |s|) :=
    hβ.summable_sq.mul_right |s|
  have hrhs : (∑' k : ℕ, (β (k + 2)) ^ 2) * |s| = ∑' k : ℕ, (β (k + 2)) ^ 2 * |s| :=
    tsum_mul_right.symm
  rw [hrhs]
  have h1 : |∑' k : ℕ, (β (k + 2)) ^ 2 * s ^ (k + 2)| ≤
      ∑' k : ℕ, |(β (k + 2)) ^ 2 * s ^ (k + 2)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_cov.norm
  refine h1.trans (hs_abs.tsum_le_tsum (fun k ↦ ?_) hs_1)
  rw [abs_mul, abs_pow, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [pow_succ', abs_mul, abs_pow]
  have hle1 : |s| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
  exact mul_le_of_le_one_right (abs_nonneg s) hle1

lemma pSpinCovSeries_one_le_deriv_one (β : ℕ → ℝ)
    (hβ : IsAdmissiblePSpinWeights β) :
    pSpinCovSeries β 1 ≤ pSpinCovDeriv β 1 := by
  rw [pSpinCovSeries_def, pSpinCovDeriv_def]
  refine (hβ.summable_covSeries (by norm_num)).tsum_le_tsum (fun k ↦ ?_)
    (hβ.summable_covDeriv (by norm_num))
  have hk : (1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (k + 1)
  have hterm : (β (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 2) ≤
      ((k + 2 : ℕ) : ℝ) * (β (k + 2)) ^ 2 * (1 : ℝ) ^ (k + 1) := by
    simpa [one_pow] using mul_le_mul_of_nonneg_right hk (sq_nonneg (β (k + 2)))
  exact hterm

lemma pSpinCovSeries_taylor_lower_bound {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {δ : ℝ} (hδ : 0 < δ) {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR_lo : -1 ≤ R) (hR_hi : R ≤ 1) :
    pSpinCovSeries β R - pSpinCovSeries β q - pSpinCovDeriv β q * (R - q) ≥
      -(2 * pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1) *
          (if R ≤ -δ then (1 : ℝ) else 0) -
        pSpinCovDeriv β 1 * δ := by
  have h1s := pSpinCovSeries_one_le_deriv_one β hβ
  have hs_nn := pSpinCovSeries_one_nonneg β
  have hd_nn := pSpinCovDeriv_one_nonneg β
  by_cases hR0 : 0 ≤ R
  · have htay := pSpinCovSeries_taylor_nonneg hβ hq0 hq1 hR0 hR_hi
    have hi : (0 : ℝ) ≤ if R ≤ -δ then 1 else 0 := by split_ifs <;> norm_num
    nlinarith
  · push Not at hR0
    by_cases hRδ : R ≤ -δ
    · simp only [hRδ, ↓reduceIte, mul_one]
      have hR_abs : |R| ≤ 1 := abs_le.mpr ⟨hR_lo, hR_hi⟩
      have hξR : |pSpinCovSeries β R| ≤ pSpinCovSeries β 1 :=
        (abs_pSpinCovSeries_le_mul hβ hR_abs).trans (mul_le_of_le_one_right hs_nn hR_abs)
      have hξq : pSpinCovSeries β q ≤ pSpinCovSeries β 1 := by
        have := abs_pSpinCovSeries_le_mul hβ (abs_le.mpr ⟨by linarith, hq1⟩)
        rw [abs_of_nonneg (pSpinCovSeries_nonneg hq0), abs_of_nonneg hq0] at this
        exact this.trans (mul_le_of_le_one_right hs_nn hq1)
      have hdq : 0 ≤ pSpinCovDeriv β q ∧ pSpinCovDeriv β q ≤ pSpinCovDeriv β 1 :=
        ⟨pSpinCovDeriv_nonneg hq0,
          monotoneOn_pSpinCovDeriv hβ ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hq1⟩
      have hRq : |R - q| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod : |pSpinCovDeriv β q * (R - q)| ≤ 2 * pSpinCovDeriv β 1 := by
        rw [abs_mul, abs_of_nonneg hdq.1]
        nlinarith
      have hδd : 0 ≤ pSpinCovDeriv β 1 * δ := mul_nonneg hd_nn hδ.le
      linarith [(abs_le.mp hξR).1, (abs_le.mp hprod).2]
    · push Not at hRδ
      simp only [not_le.mpr hRδ, ↓reduceIte, mul_zero, zero_sub]
      have hθ : 0 ≤ pSpinCovTheta β q := pSpinCovTheta_nonneg hβ hq0 hq1
      rw [pSpinCovTheta_def] at hθ
      have hdq : 0 ≤ pSpinCovDeriv β q := pSpinCovDeriv_nonneg hq0
      have hR_abs : |R| ≤ 1 := abs_le.mpr ⟨hR_lo, hR_hi⟩
      have hξR := abs_pSpinCovSeries_le_mul hβ hR_abs
      rw [abs_of_neg hR0] at hξR
      have hξR_lo : -(pSpinCovDeriv β 1 * δ) ≤ pSpinCovSeries β R := by
        have h1 := (abs_le.mp hξR).1
        have h2 : pSpinCovSeries β 1 * (-R) ≤ pSpinCovDeriv β 1 * δ :=
          mul_le_mul h1s (by linarith) (by linarith) hd_nn
        linarith
      have hRq : 0 ≤ (-R) * pSpinCovDeriv β q := mul_nonneg (by linarith) hdq
      linarith

end GuerraPrep

section GuerraPoincare

private lemma measurePreserving_sumArrow {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] :
    MeasurePreserving
      (fun g : (α₁ ⊕ α₂) → ℝ ↦ (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j)))
      (Measure.pi fun _ : α₁ ⊕ α₂ ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : α₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : α₂ ↦ gaussianReal 0 1)) := by
  classical
  let e : (α₁ ⊕ α₂ → ℝ) ≃ᵐ ((α₁ → ℝ) × (α₂ → ℝ)) :=
    { toFun g := (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))
      invFun p := Sum.elim p.1 p.2
      left_inv g := funext fun x ↦ by cases x <;> rfl
      right_inv p := Prod.ext rfl rfl
      measurable_toFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
      measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
        cases x with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr j => exact (measurable_pi_apply j).comp measurable_snd }
  refine ⟨e.measurable, ?_⟩
  have heq : (Measure.pi fun _ : α₁ ⊕ α₂ ↦ gaussianReal 0 1) =
      ((Measure.pi fun _ : α₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : α₂ ↦ gaussianReal 0 1)).map e.symm := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [MeasurableEquiv.map_apply]
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun i : α₁ ↦ s (Sum.inl i))) ×ˢ
          (Set.univ.pi (fun j : α₂ ↦ s (Sum.inr j))) := by
      ext ⟨p₁, p₂⟩
      simp [e, Sum.forall]
    rw [hpre, Measure.prod_prod,
      Measure.pi_pi (fun _ : α₁ ↦ gaussianReal 0 1) (fun i ↦ s (Sum.inl i)),
      Measure.pi_pi (fun _ : α₂ ↦ gaussianReal 0 1) (fun j ↦ s (Sum.inr j)),
      Fintype.prod_sum_type]
  have hm_e : Measurable (fun g : α₁ ⊕ α₂ → ℝ ↦
      (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))) := e.measurable
  rw [heq, Measure.map_map hm_e e.symm.measurable]
  have hcomp : ((fun g : α₁ ⊕ α₂ → ℝ ↦
      (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))) ∘ ⇑e.symm) = id :=
    funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

/-- Gaussian-Poincaré variance bound for a linear-Gaussian log-sum-exp partition function
given a uniform bound `K` on the squared Gibbs-averaged coupling sensitivities. -/
lemma variance_logSumExp_linear_le_fderiv_sum {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] (b : S → ℝ) (c : α → S → ℝ) (K : ℝ)
    (hbd : ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∑ s : S, w s = 1 →
      ∑ i : α, (∑ s : S, w s * c i s) ^ 2 ≤ K) :
    MemLp (fun g : α → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + ∑ p : α, g p * c p s))) 2
        (Measure.pi fun _ : α ↦ gaussianReal 0 1) ∧
      variance
          (fun g : α → ℝ ↦ Real.log (∑ s : S, Real.exp (b s + ∑ p : α, g p * c p s)))
          (Measure.pi fun _ : α ↦ gaussianReal 0 1) ≤ K := by
  classical
  let μ : Measure (α → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Z : (α → ℝ) → ℝ := fun g ↦ ∑ s : S, Real.exp (b s + ∑ p : α, g p * c p s)
  let Φ : (α → ℝ) → ℝ := fun g ↦ Real.log (Z g)
  have hZ_pos (g : α → ℝ) : 0 < Z g :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_cd : ContDiff ℝ 1 Z :=
    ContDiff.sum fun s _ ↦ ContDiff.exp (contDiff_const.add
      (ContDiff.sum fun p _ ↦ (contDiff_pi.mp contDiff_id p).mul contDiff_const))
  have hΦ_cd : ContDiff ℝ 1 Φ := hZ_cd.log fun g ↦ (hZ_pos g).ne'
  let C₀ : ℝ := ∑ p : α, ‖c p‖
  have hC₀_ge (p : α) : ‖c p‖ ≤ C₀ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg (c q)) (Finset.mem_univ p)
  have hgrowth (g : α → ℝ) :
      |Φ g| ≤ Real.log (Fintype.card S : ℝ) + ‖b‖ + C₀ * ∑ p : α, |g p| := by
    have hE (s : S) : |b s + ∑ p : α, g p * c p s| ≤ ‖b‖ + C₀ * ∑ p : α, |g p| := by
      have hb : |b s| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b s
      have hs : |∑ p : α, g p * c p s| ≤ C₀ * ∑ p : α, |g p| := by
        calc |∑ p : α, g p * c p s| ≤ ∑ p : α, |g p * c p s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : α, |g p| * |c p s| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
          _ ≤ ∑ p : α, |g p| * C₀ := Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left
                (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c p) s).trans (hC₀_ge p))
                (abs_nonneg _)
          _ = C₀ * ∑ p : α, |g p| := by rw [← Finset.sum_mul, mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + C₀ * ∑ p : α, |g p|
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hlo : Real.exp (-M) ≤ Z g :=
      (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE s₀))).trans
        (Finset.single_le_sum (f := fun s : S ↦ Real.exp (b s + ∑ p : α, g p * c p s))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s₀))
    have hhi : Z g ≤ (Fintype.card S : ℝ) * Real.exp M := by
      calc Z g ≤ ∑ _s : S, Real.exp M :=
            Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hE s))
        _ = (Fintype.card S : ℝ) * Real.exp M := by simp
    have hlog_lo : -M ≤ Φ g := by
      have h1 := Real.log_le_log (Real.exp_pos (-M)) hlo
      rwa [Real.log_exp] at h1
    have hlog_hi : Φ g ≤ Real.log (Fintype.card S : ℝ) + M := by
      have h1 := Real.log_le_log (hZ_pos g) hhi
      rwa [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
        Real.log_exp] at h1
    have hcard_nn : 0 ≤ Real.log (Fintype.card S : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hderiv_eq (g : α → ℝ) (i : α) :
      fderiv ℝ Φ g (Pi.single i 1) =
        ∑ s : S, (Real.exp (b s + ∑ p : α, g p * c p s) / Z g) * c i s := by
    let v : α → ℝ := Pi.single i (1 : ℝ)
    let γ : ℝ → (α → ℝ) := fun t ↦ g + t • v
    have hγ0 : γ 0 = g := by simp [γ]
    have hγ : HasDerivAt γ v 0 := by
      change HasDerivAt (fun t : ℝ ↦ g + t • v) v 0
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have hL : HasDerivAt (Φ ∘ γ) (fderiv ℝ Φ g v) 0 := by
      have hdiff := (hΦ_cd.differentiable one_ne_zero g).hasFDerivAt
      rw [← hγ0] at hdiff
      simpa [hγ0] using hdiff.comp_hasDerivAt 0 hγ
    have hR : HasDerivAt (fun t : ℝ ↦ Real.log (Z (γ t)))
        ((∑ s : S, Real.exp (b s + ∑ p : α, g p * c p s) * c i s) / Z g) 0 := by
      have hZ_d : HasDerivAt (fun t : ℝ ↦ Z (γ t))
          (∑ s : S, Real.exp (b s + ∑ p : α, g p * c p s) * c i s) 0 := by
        refine HasDerivAt.fun_sum fun s _ ↦ ?_
        have hexp : HasDerivAt (fun t ↦ b s + ∑ p : α, γ t p * c p s) (c i s) 0 := by
          have hs : HasDerivAt (fun t ↦ ∑ p : α, γ t p * c p s) (∑ p : α, v p * c p s) 0 :=
            HasDerivAt.fun_sum fun p _ ↦ by
              have hp : HasDerivAt (fun t ↦ γ t p) (v p) 0 :=
                (((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (g p)).congr_deriv
                  (by simp)
              exact hp.mul_const (c p s)
          have hvsum : ∑ p : α, v p * c p s = c i s := by simp [v, Pi.single_apply]
          rw [hvsum] at hs
          exact hs.const_add (b s)
        simpa [γ, hγ0] using hexp.exp
      simpa [γ, hγ0] using hZ_d.log (hγ0.symm ▸ (hZ_pos g).ne')
    rw [hL.unique hR, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hderiv_bound (g : α → ℝ) (i : α) : |fderiv ℝ Φ g (Pi.single i 1)| ≤ C₀ := by
    rw [hderiv_eq]
    calc |∑ s : S, (Real.exp (b s + ∑ p : α, g p * c p s) / Z g) * c i s|
        ≤ ∑ s : S, |(Real.exp (b s + ∑ p : α, g p * c p s) / Z g) * c i s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, (Real.exp (b s + ∑ p : α, g p * c p s) / Z g) * |c i s| :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hZ_pos g).le)]
      _ ≤ ∑ s : S, (Real.exp (b s + ∑ p : α, g p * c p s) / Z g) * C₀ :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c i) s).trans (hC₀_ge i))
            (div_nonneg (Real.exp_pos _).le (hZ_pos g).le)
      _ = C₀ := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← show Z g = _ from rfl,
            div_self (hZ_pos g).ne', one_mul]
  obtain ⟨hmem, hpoinc⟩ :=
    variance_le_sum_integral_fderiv_sq_pi_of_lip (B := C₀) hΦ_cd hgrowth hderiv_bound
  refine ⟨hmem, hpoinc.trans ?_⟩
  have hint (i : α) :
      Integrable (fun g : α → ℝ ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) μ := by
    have hm_sq : Continuous (fun g ↦ fderiv ℝ Φ g (Pi.single i 1) ^ 2) :=
      ((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    exact Integrable.of_bound hm_sq.aestronglyMeasurable (C₀ ^ 2) (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bound g i) 2)
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hpt (g : α → ℝ) : (∑ i : α, fderiv ℝ Φ g (Pi.single i 1) ^ 2) ≤ K := by
    let w : S → ℝ := fun s ↦ Real.exp (b s + ∑ p : α, g p * c p s) / Z g
    have hw_nn (s : S) : 0 ≤ w s := div_nonneg (Real.exp_pos _).le (hZ_pos g).le
    have hw_sum : ∑ s : S, w s = 1 := by
      dsimp only [w]; rw [← Finset.sum_div]; exact div_self (hZ_pos g).ne'
    simpa [hderiv_eq] using hbd w hw_nn hw_sum
  exact (integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
    (integrable_const K) hpt).trans_eq (by rw [integral_const, probReal_univ, one_smul])

/-- Interpolated Gaussian coupling coefficient at parameter `r ∈ [0, 1]`. -/
noncomputable def guerraCoeff {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (a₀ b₀ : Fin k → ℝ) (u : Fin N → ℝ) (r : ℝ)
    (p : GuerraFullIdx N M k B) (s : GuerraSpin N k B) : ℝ :=
  Real.sqrt (1 - r) * guerraC1 β b₀ p s + Real.sqrt r * guerraC2 a₀ p s + guerraC0 u p s

/-- Non-perturbative Guerra Hamiltonian `H₀` at interpolation parameter `r ∈ [0, 1]`. -/
noncomputable def guerraH0 {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ)
    (q₀ : GuerraIdx N M k B → ℝ) (s : GuerraSpin N k B) : ℝ :=
  guerraBaseBias m ωW h s +
    ∑ p : GuerraIdx N M k B,
      q₀ p * (Real.sqrt (1 - r) * guerraC1 β b₀ (Sum.inl p) s +
        Real.sqrt r * guerraC2 a₀ (Sum.inl p) s)

lemma guerraH0_def {N M k : ℕ} {B : Fin k → ℕ}
    (β : ℕ → ℝ) (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h r : ℝ)
    (q₀ : GuerraIdx N M k B → ℝ) (s : GuerraSpin N k B) :
    guerraH0 β m a₀ b₀ ωW h r q₀ s =
      guerraBaseBias m ωW h s +
        ∑ p : GuerraIdx N M k B,
          q₀ p * (Real.sqrt (1 - r) * guerraC1 β b₀ (Sum.inl p) s +
            Real.sqrt r * guerraC2 a₀ (Sum.inl p) s) := rfl

/-- Uniform Poincaré variance constant `K(β) = ξ(1) + 2 ξ'(1) + 3` for Guerra partition logs. -/
noncomputable def guerraK (β : ℕ → ℝ) : ℝ :=
  pSpinCovSeries β 1 + 2 * pSpinCovDeriv β 1 + 3

lemma variance_guerraGenPert_le {N M k : ℕ} (hN : 1 ≤ N)
    {B : Fin k → ℕ} (hB : PosBranching B) (β : ℕ → ℝ) (hβ : IsAdmissiblePSpinWeights β)
    (m a₀ b₀ : Fin k → ℝ) (ωW : RuelleWeightState k B) (h : ℝ)
    (ha₀ : ∑ r : Fin k, a₀ r ^ 2 ≤ pSpinCovDeriv β 1)
    (hb₀ : ∑ r : Fin k, b₀ r ^ 2 ≤ pSpinCovDeriv β 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : Fin N → ℝ} (hu : ∀ i : Fin N, |u i| ≤ 3) :
    let P₀ : Measure (GuerraIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let H₀ := guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r
    MemLp (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2))
      2 (P₀.prod (pertCouplingMeasure N N)) ∧
    variance (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2))
      (P₀.prod (pertCouplingMeasure N N)) ≤ guerraK β * (N : ℝ) := by
  classical
  have hne : Nonempty (GuerraSpin N k B) := guerraSpin_nonempty hB
  let P₀ : Measure (GuerraIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let Pfull : Measure (GuerraFullIdx N M k B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let H₀ := guerraH0 (N := N) (M := M) β m a₀ b₀ ωW h r
  let b := guerraBaseBias (N := N) m ωW h
  let c := guerraCoeff (N := N) (M := M) (B := B) β a₀ b₀ u r
  let Φ : (GuerraFullIdx N M k B → ℝ) → ℝ := fun g ↦
    Real.log (∑ s : GuerraSpin N k B, Real.exp (b s + ∑ p : GuerraFullIdx N M k B, g p * c p s))
  let splitMap : (GuerraFullIdx N M k B → ℝ) →
      (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) :=
    fun g ↦ (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))
  have hmp := measurePreserving_sumArrow (α₁ := GuerraIdx N M k B) (α₂ := PertSpinIdx N N)
  have hrew (g : GuerraFullIdx N M k B → ℝ) :
      Real.log (genPertPartition H₀ Prod.fst (pertScale N) u (splitMap g).1 (splitMap g).2) =
        Φ g := by
    rw [genPertPartition_def]
    dsimp only [Φ, splitMap]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.exp ?_
    dsimp only [H₀, guerraH0, b]
    conv_rhs => rw [Fintype.sum_sum_type]
    have hleft :
        (∑ p : GuerraIdx N M k B, g (Sum.inl p) * c (Sum.inl p) s) =
          ∑ p : GuerraIdx N M k B, g (Sum.inl p) *
            (Real.sqrt (1 - r) * guerraC1 β b₀ (Sum.inl p) s +
              Real.sqrt r * guerraC2 a₀ (Sum.inl p) s) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [c, guerraCoeff, guerraC0]
      rw [add_zero]
    have hright :
        pertHamiltonian (pertScale N) u (fun j ↦ g (Sum.inr j)) (Prod.fst s) =
          ∑ p : PertSpinIdx N N, g (Sum.inr p) * c (Sum.inr p) s := by
      rw [pertHamiltonian_def, Finset.mul_sum, Fintype.sum_sigma]
      have hterm (p : Fin N) :
          pertScale N *
              (pertWeight p.1 * u p * pertTermField p (fun j ↦ g (Sum.inr j)) s.1) =
            ∑ α : Fin (p.1 + 1) → Fin N,
              g (Sum.inr ⟨p, α⟩) * c (Sum.inr ⟨p, α⟩) s := by
        rw [pertTermField_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [c, guerraCoeff, guerraC1, guerraC2, guerraC0]
        ring
      exact Finset.sum_congr rfl fun p _ ↦ hterm p
    rw [← hleft, hright]
    ring
  have hbd (w : GuerraSpin N k B → ℝ) (hw_nn : ∀ s, 0 ≤ w s)
      (hw_sum : ∑ s : GuerraSpin N k B, w s = 1) :
      ∑ p : GuerraFullIdx N M k B, (∑ s : GuerraSpin N k B, w s * c p s) ^ 2 ≤
        guerraK β * (N : ℝ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    let W : RuelleLeaf k B → ℝ := fun α ↦ ∑ σ : Fin N → Bool, w (σ, α)
    have hW_nn (α : RuelleLeaf k B) : 0 ≤ W α := Finset.sum_nonneg fun σ _ ↦ hw_nn (σ, α)
    have hW_sum : ∑ α : RuelleLeaf k B, W α = 1 := by
      dsimp only [W]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact hw_sum
    have hJ : (∑ pJ : TruncCouplingIdx N M, (∑ s, w s * c (Sum.inl (Sum.inl pJ)) s) ^ 2) ≤
        pSpinCovSeries β 1 * (N : ℝ) := by
      have hterm (pJ : TruncCouplingIdx N M) :
          (∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inl pJ)) s) ^ 2 ≤
            (pSpinTruncWeights M β (pJ.1.1 + 2)) ^ 2 / (N : ℝ) ^ (pJ.1.1 + 1) := by
        have hsqrt1 : Real.sqrt (1 - r) ^ 2 ≤ 1 := by
          rw [Real.sq_sqrt (by linarith)]; linarith
        have hpt (s : GuerraSpin N k B) :
            |c (Sum.inl (Sum.inl pJ)) s| ≤
              |pSpinTruncWeights M β (pJ.1.1 + 2)| /
                (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2) := by
          dsimp only [c, guerraCoeff, guerraC1, guerraC2, guerraC0]
          rw [mul_zero, add_zero, add_zero, abs_mul, abs_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), Finset.abs_prod]
          have h1 : |Real.sqrt (1 - r)| ≤ 1 := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_one.mpr (by linarith)
          have hprod1 : (∏ r' : Fin (pJ.1.1 + 2), |isingSpin (s.1 (pJ.2 r'))|) = 1 := by
            simp [abs_isingSpin]
          rw [hprod1, mul_one]
          exact mul_le_of_le_one_left (by positivity) h1
        have hsum_abs :
            |∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inl pJ)) s| ≤
              |pSpinTruncWeights M β (pJ.1.1 + 2)| /
                (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2) := by
          calc |∑ s, w s * c (Sum.inl (Sum.inl pJ)) s|
              ≤ ∑ s, w s * |c (Sum.inl (Sum.inl pJ)) s| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hw_nn s)])
            _ ≤ ∑ s, w s * (|pSpinTruncWeights M β (pJ.1.1 + 2)| /
                (N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) :=
                Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hw_nn s)
            _ = _ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2)
        refine hsq.trans_eq ?_
        rw [div_pow, sq_abs, ← Real.rpow_natCast ((N : ℝ) ^ (((pJ.1.1 + 1 : ℕ) : ℝ) / 2)) 2,
          Nat.cast_ofNat, ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ two_ne_zero,
          Real.rpow_natCast]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      calc ∑ pJ : TruncCouplingIdx N M, (∑ s, w s * c (Sum.inl (Sum.inl pJ)) s) ^ 2
          ≤ ∑ pJ : TruncCouplingIdx N M,
              (pSpinTruncWeights M β (pJ.1.1 + 2)) ^ 2 / (N : ℝ) ^ (pJ.1.1 + 1) :=
            Finset.sum_le_sum fun pJ _ ↦ hterm pJ
        _ = ∑ j : Fin M, (N : ℝ) ^ (j.1 + 2) *
              ((pSpinTruncWeights M β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) := by
            rw [Fintype.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul]
        _ = (N : ℝ) * pSpinCovSeries (pSpinTruncWeights M β) 1 := by
            have hsimp (j : Fin M) : (N : ℝ) ^ (j.1 + 2) *
                ((pSpinTruncWeights M β (j.1 + 2)) ^ 2 / (N : ℝ) ^ (j.1 + 1)) =
                (N : ℝ) * (pSpinTruncWeights M β (j.1 + 2)) ^ 2 := by
              rw [pow_succ' (N : ℝ) (j.1 + 1)]; field_simp [(pow_pos hNpos _).ne']
            simp_rw [hsimp, ← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun j ↦ (pSpinTruncWeights M β (j + 2)) ^ 2),
              pSpinCovSeries_pSpinTruncWeights_eq]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i < M := Finset.mem_range.mp hi
            simp [pSpinTruncWeights_def, show i + 2 < M + 2 by omega]
        _ ≤ (N : ℝ) * pSpinCovSeries β 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            rw [pSpinCovSeries_one, pSpinCovSeries_one]
            exact (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ).summable_sq.tsum_le_tsum
              (fun j ↦ by
                simp only [pSpinTruncWeights_def]
                split_ifs <;> [exact le_rfl; simp [sq_nonneg]])
              hβ.summable_sq
        _ = pSpinCovSeries β 1 * (N : ℝ) := mul_comm _ _
    have hY : (∑ nd : RuelleNode k B,
          (∑ s, w s * c (Sum.inl (Sum.inr (Sum.inl nd))) s) ^ 2) ≤
        pSpinCovDeriv β 1 * (N : ℝ) := by
      let vNd (nd : RuelleNode k B) : ℝ :=
        ∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inr (Sum.inl nd))) s
      have hv_bd (nd : RuelleNode k B) :
          |vNd nd| ≤ |Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd)| *
            ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0 := by
        have hrew_nd :
            vNd nd = Real.sqrt (1 - r) * (Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd)) *
              ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0 := by
          dsimp only [vNd, W]
          rw [show (∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inr (Sum.inl nd))) s) =
              ∑ α : RuelleLeaf k B, ∑ σ : Fin N → Bool,
                w (σ, α) * c (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α)
            from (Fintype.sum_prod_type' (fun (σ : Fin N → Bool) (α : RuelleLeaf k B) ↦
              w (σ, α) * c (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α))).trans Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          have hcomm :
              (∑ α : RuelleLeaf k B, ∑ σ : Fin N → Bool,
                w (σ, α) * c (Sum.inl (Sum.inr (Sum.inl nd))) (σ, α)) =
                ∑ α : RuelleLeaf k B, ∑ σ : Fin N → Bool,
                  w (σ, α) * (Real.sqrt (1 - r) *
                    (if ruelleNodeMem α nd then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd)
                      else 0)) := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
            dsimp only [c, guerraCoeff, guerraC1, guerraC2, guerraC0]
            ring
          rw [hcomm]
          have hfac :
              (∑ α : RuelleLeaf k B, ∑ σ : Fin N → Bool,
                w (σ, α) * (Real.sqrt (1 - r) *
                  (if ruelleNodeMem α nd then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd)
                    else 0))) =
                ∑ α : RuelleLeaf k B,
                  (∑ σ : Fin N → Bool, w (σ, α)) *
                    (Real.sqrt (1 - r) *
                      (if ruelleNodeMem α nd then Real.sqrt (N : ℝ) * b₀ (ruelleNodeDepth nd)
                        else 0)) :=
            Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
          rw [hfac]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          split_ifs <;> ring
        rw [hrew_nd, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (1 - r))]
        have hW_abs :
            |∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0| =
              ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0 :=
          abs_of_nonneg (Finset.sum_nonneg fun α _ ↦ by
            split_ifs <;> [exact hW_nn α; exact le_rfl])
        rw [hW_abs]
        have hs1 : Real.sqrt (1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (abs_nonneg _) hs1) (Finset.sum_nonneg fun α _ ↦ by
            split_ifs <;> [exact hW_nn α; exact le_rfl])
      calc ∑ nd : RuelleNode k B, vNd nd ^ 2
          ≤ ∑ j : Fin k, (Real.sqrt (N : ℝ) * b₀ j) ^ 2 :=
            sum_sq_ruelleNode_bound (fun j ↦ Real.sqrt (N : ℝ) * b₀ j)
              W hW_nn hW_sum.le vNd hv_bd
        _ = (N : ℝ) * ∑ j : Fin k, b₀ j ^ 2 := by
            simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.mul_sum]
        _ ≤ (N : ℝ) * pSpinCovDeriv β 1 := mul_le_mul_of_nonneg_left hb₀ (Nat.cast_nonneg N)
        _ = pSpinCovDeriv β 1 * (N : ℝ) := mul_comm _ _
    have hZ : (∑ p : Fin N × RuelleNode k B,
          (∑ s, w s * c (Sum.inl (Sum.inr (Sum.inr p))) s) ^ 2) ≤
        pSpinCovDeriv β 1 * (N : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hinner (i : Fin N) :
          (∑ nd : RuelleNode k B,
            (∑ s, w s * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) s) ^ 2) ≤
            ∑ j : Fin k, a₀ j ^ 2 := by
        let vNd (nd : RuelleNode k B) : ℝ :=
          ∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) s
        refine sum_sq_ruelleNode_bound a₀ W hW_nn hW_sum.le vNd fun nd ↦ ?_
        have hrew_nd :
            vNd nd = ∑ α : RuelleLeaf k B,
              (∑ σ : Fin N → Bool, w (σ, α) * (Real.sqrt r * isingSpin (σ i))) *
                (if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0) := by
          dsimp only [vNd]
          rw [show (∑ s : GuerraSpin N k B, w s * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) s) =
              ∑ α : RuelleLeaf k B, ∑ σ : Fin N → Bool,
                w (σ, α) * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) (σ, α)
            from (Fintype.sum_prod_type' (fun (σ : Fin N → Bool) (α : RuelleLeaf k B) ↦
              w (σ, α) * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) (σ, α))).trans Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp only [c, guerraCoeff, guerraC1, guerraC2, guerraC0]
          split_ifs <;> ring
        rw [hrew_nd]
        calc |∑ α : RuelleLeaf k B,
              (∑ σ : Fin N → Bool, w (σ, α) * (Real.sqrt r * isingSpin (σ i))) *
                (if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0)|
            ≤ ∑ α : RuelleLeaf k B,
                |∑ σ : Fin N → Bool, w (σ, α) * (Real.sqrt r * isingSpin (σ i))| *
                  |if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun α _ ↦ abs_mul _ _)
          _ ≤ ∑ α : RuelleLeaf k B,
                W α * |if ruelleNodeMem α nd then a₀ (ruelleNodeDepth nd) else 0| := by
              refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              calc |∑ σ : Fin N → Bool, w (σ, α) * (Real.sqrt r * isingSpin (σ i))|
                  ≤ ∑ σ : Fin N → Bool, w (σ, α) * |Real.sqrt r * isingSpin (σ i)| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ by
                      rw [abs_mul, abs_of_nonneg (hw_nn (σ, α))])
                _ ≤ ∑ σ : Fin N → Bool, w (σ, α) * 1 := by
                    refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn _)
                    rw [abs_mul, abs_isingSpin, mul_one, abs_of_nonneg (Real.sqrt_nonneg r)]
                    exact Real.sqrt_le_one.mpr hr1
                _ = W α := by simp [W]
          _ = |a₀ (ruelleNodeDepth nd)| *
                ∑ α : RuelleLeaf k B, if ruelleNodeMem α nd then W α else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              split_ifs <;> [ring; simp]
      calc ∑ i : Fin N, ∑ nd : RuelleNode k B,
            (∑ s, w s * c (Sum.inl (Sum.inr (Sum.inr (i, nd)))) s) ^ 2
          ≤ ∑ _i : Fin N, ∑ j : Fin k, a₀ j ^ 2 := Finset.sum_le_sum fun i _ ↦ hinner i
        _ = (N : ℝ) * ∑ j : Fin k, a₀ j ^ 2 := by simp
        _ ≤ (N : ℝ) * pSpinCovDeriv β 1 := mul_le_mul_of_nonneg_left ha₀ (Nat.cast_nonneg N)
        _ = pSpinCovDeriv β 1 * (N : ℝ) := mul_comm _ _
    have hPert : (∑ pPert : PertSpinIdx N N, (∑ s, w s * c (Sum.inr pPert) s) ^ 2) ≤
        3 * (N : ℝ) := by
      have hterm (pPert : PertSpinIdx N N) :
          (∑ s : GuerraSpin N k B, w s * c (Sum.inr pPert) s) ^ 2 ≤
            pertScale N ^ 2 * pertWeight pPert.1.1 ^ 2 * 9 *
              ((N : ℝ) ^ (pPert.1.1 + 1))⁻¹ := by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hpt (s : GuerraSpin N k B) :
            |c (Sum.inr pPert) s| ≤
              pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ := by
          dsimp only [c, guerraCoeff, guerraC1, guerraC2, guerraC0]
          rw [mul_zero, mul_zero, add_zero, zero_add, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pertScale_nonneg N), abs_of_nonneg (pertWeight_nonneg _),
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.abs_prod]
          have hprod1 : (∏ j : Fin (pPert.1.1 + 1), |isingSpin (s.1 (pPert.2 j))|) = 1 := by
            simp [abs_isingSpin]
          rw [hprod1, mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu pPert.1)
              (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg _)))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hsum_abs :
            |∑ s : GuerraSpin N k B, w s * c (Sum.inr pPert) s| ≤
              pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹ := by
          calc |∑ s, w s * c (Sum.inr pPert) s|
              ≤ ∑ s, w s * |c (Sum.inr pPert) s| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hw_nn s)])
            _ ≤ ∑ s, w s * (pertScale N * pertWeight pPert.1.1 * 3 *
                (Real.sqrt ((N : ℝ) ^ (pPert.1.1 + 1)))⁻¹) :=
                Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hw_nn s)
            _ = _ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2)
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (pow_nonneg hNpos.le _)]
        ring
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsN : pertScale N ^ 2 ≤ (N : ℝ) := by
        rw [show pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) from rfl,
          ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 8)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hNpos.le]
        have hle1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        simpa using Real.rpow_le_rpow_of_exponent_le hle1 (by norm_num : (3 : ℝ) / 8 * 2 ≤ 1)
      calc ∑ pPert : PertSpinIdx N N, (∑ s, w s * c (Sum.inr pPert) s) ^ 2
          ≤ ∑ pPert : PertSpinIdx N N,
              pertScale N ^ 2 * pertWeight pPert.1.1 ^ 2 * 9 * ((N : ℝ) ^ (pPert.1.1 + 1))⁻¹ :=
            Finset.sum_le_sum fun pPert _ ↦ hterm pPert
        _ = ∑ p : Fin N, ∑ α : Fin (p.1 + 1) → Fin N,
              pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 * ((N : ℝ) ^ (p.1 + 1))⁻¹ :=
            Fintype.sum_sigma _
        _ = ∑ p : Fin N, pertScale N ^ 2 * pertWeight p.1 ^ 2 * 9 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin, Nat.cast_pow]
            field_simp [(pow_pos hNpos _).ne']
        _ = 9 * pertScale N ^ 2 * ∑ p : Fin N, pertWeight p.1 ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ 9 * pertScale N ^ 2 * (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_pertWeight_sq_le N) (by positivity)
        _ = 3 * pertScale N ^ 2 := by ring
        _ ≤ 3 * (N : ℝ) := by linarith
    dsimp only [guerraK]
    linarith
  obtain ⟨hmem_Φ, hvar_Φ⟩ :=
    @variance_logSumExp_linear_le_fderiv_sum _ _ _ _ hne b c (guerraK β * (N : ℝ)) hbd
  have hcomp :
      (fun g : GuerraFullIdx N M k B → ℝ ↦
        Real.log (genPertPartition H₀ Prod.fst (pertScale N) u (splitMap g).1 (splitMap g).2)) =
      Φ := funext hrew
  have hm_sum :
      Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ s : GuerraSpin N k B,
          Real.exp (H₀ q.1 s + pertHamiltonian (pertScale N) u q.2 s.1)) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ Real.continuous_exp.measurable.comp ?_
    have hm1 : Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        H₀ q.1 s) := by
      refine measurable_const.add (Finset.measurable_sum Finset.univ fun p _ ↦ ?_)
      exact ((measurable_pi_apply p).comp measurable_fst).mul measurable_const
    have hm2 : Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        pertHamiltonian (pertScale N) u q.2 s.1) := by
      have hc : Continuous (fun z : PertSpinIdx N N → ℝ ↦
          pertHamiltonian (pertScale N) u z s.1) := by
        simp_rw [pertHamiltonian_def]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
          continuous_const.mul (continuous_pertTermField p s.1))
      exact hc.measurable.comp measurable_snd
    exact hm1.add hm2
  have hm_g :
      Measurable (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2)) := by
    change Measurable
      (Real.log ∘ fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ s : GuerraSpin N k B,
          Real.exp (H₀ q.1 s + pertHamiltonian (pertScale N) u q.2 s.1))
    exact Real.measurable_log.comp hm_sum
  have hmap_eq : P₀.prod (pertCouplingMeasure N N) = Pfull.map splitMap := by
    change P₀.prod (Measure.pi fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) = Pfull.map splitMap
    exact hmp.map_eq.symm
  have heq_comp :
      (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2)) ∘
        splitMap = Φ := funext hrew
  have hmem_prod :
      MemLp (fun q : (GuerraIdx N M k B → ℝ) × (PertSpinIdx N N → ℝ) ↦
          Real.log (genPertPartition H₀ Prod.fst (pertScale N) u q.1 q.2))
        2 (P₀.prod (pertCouplingMeasure N N)) := by
    rw [hmap_eq, memLp_map_measure_iff
      (hmap_eq ▸ hm_g.aestronglyMeasurable) hmp.measurable.aemeasurable, heq_comp]
    exact hmem_Φ
  refine ⟨hmem_prod, ?_⟩
  rw [hmap_eq, variance_map (hmap_eq ▸ hm_g.aemeasurable) hmp.measurable.aemeasurable,
    heq_comp]
  exact hvar_Φ

end GuerraPoincare

end ProbabilityTheory
