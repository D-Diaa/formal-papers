module

public import PaperLib.Probability.SingularSPDE.TorusBonyEstimates

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Periodic GIP Paracontrolled Commutator Estimate

Pure-proof under standard Lean axioms of Conjunct 4 of
`ProbabilityTheory.gip_paracontrolled_commutator`:
the Gubinelli–Imkeller–Perkowski paracontrolled commutator theorem on
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$.

## Main declarations

* `ProbabilityTheory.torusCommutator_bound`
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped FourierTransform Real SchwartzMap

namespace ProbabilityTheory

section CommutatorEstimate

variable {d : ℕ}

private lemma summable_of_norm_le_two_rpow_neg {γ M : ℝ} (hγ : 0 < γ) {a : ℕ → ℂ}
    (hbd : ∀ j : ℕ, ‖a j‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * γ)) :
    Summable a :=
  Summable.of_norm_bounded (g := fun j : ℕ ↦ M * (2 : ℝ) ^ (-(j : ℝ) * γ))
    ((summable_two_rpow_neg_nat hγ).mul_left M) hbd

private lemma rpow_comm_shift_le {j : ℕ} {i : ℤ} {a c : ℝ}
    (hi1 : (j : ℤ) - 2 ≤ i) (hi2 : i ≤ (j : ℤ)) :
    (2 : ℝ) ^ (-(i : ℝ) * a) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * c) ≤
      (2 : ℝ) ^ (2 * |a| + |c|) * (2 : ℝ) ^ (-(j : ℝ) * (a + c)) := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hji : 0 ≤ (j : ℝ) - (i : ℝ) ∧ (j : ℝ) - (i : ℝ) ≤ 2 := by
    have h1' : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi1
    have h2' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi2
    constructor <;> linarith
  have ha : ((j : ℝ) - (i : ℝ)) * a ≤ 2 * |a| := by
    calc ((j : ℝ) - (i : ℝ)) * a ≤ |((j : ℝ) - (i : ℝ)) * a| := le_abs_self _
      _ = ((j : ℝ) - (i : ℝ)) * |a| := by rw [abs_mul, abs_of_nonneg hji.1]
      _ ≤ 2 * |a| := mul_le_mul_of_nonneg_right hji.2 (abs_nonneg a)
  have hc : c ≤ |c| := le_abs_self c
  push_cast; linarith

private lemma sum_range_two_rpow_pos_le {β γ : ℝ} (hβγ : β + γ < 0) {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    ∑ j ∈ Finset.range (ℓ - 4), (2 : ℝ) ^ ((j : ℝ) * (-(β + γ))) ≤
      (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ))) := by
  have hbij : ∑ j ∈ Finset.range (ℓ - 4), (2 : ℝ) ^ ((j : ℝ) * (-(β + γ))) =
      ∑ j ∈ Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 5), (2 : ℝ) ^ ((j : ℝ) * (-(β + γ))) :=
    Finset.sum_bij (fun j _ ↦ (j : ℤ))
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun a _ b _ hab ↦ by omega)
      (fun r hr ↦ ⟨r.toNat, by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hr; omega⟩)
      (fun _ _ ↦ by simp)
  rw [hbij]
  simpa [neg_neg, Int.cast_sub] using
    sum_Icc_two_rpow_pos_le (neg_pos.mpr hβγ) 0 ((ℓ : ℤ) - 5)

private lemma sum_square_reindex {M a b : ℕ} (hb : b ≤ M) (ha : 5 ≤ a) {F : ℕ → ℕ → ℂ}
    (hvan : ∀ j n : ℕ, (j + 5 + n < a ∨ b < j + 5 + n) → F j n = 0) :
    ∑ j ∈ Finset.range M, ∑ n ∈ Finset.range M, F j n =
      ∑ ℓ ∈ Finset.Icc a b, ∑ j ∈ Finset.range (ℓ - 4), F j (ℓ - 5 - j) := by
  rw [← Finset.sum_product']
  let P : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter fun p ↦
    a ≤ p.1 + 5 + p.2 ∧ p.1 + 5 + p.2 ≤ b
  have hfilt : ∑ p ∈ Finset.range M ×ˢ Finset.range M, F p.1 p.2 = ∑ p ∈ P, F p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦
      a ≤ p.1 + 5 + p.2 ∧ p.1 + 5 + p.2 ≤ b)]
    have h0 : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ ↦
        ¬ (a ≤ p.1 + 5 + p.2 ∧ p.1 + 5 + p.2 ≤ b)), F p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp; exact hvan p.1 p.2 (by omega)
    rw [h0, add_zero]
  rw [hfilt]; symm; rw [Finset.sum_sigma']
  exact Finset.sum_bij (fun s _ ↦ (s.2, s.1 - 5 - s.2))
    (fun s hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hs
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun a₁ ha₁ a₂ ha₂ hab ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at ha₁ ha₂
      have h1 : a₁.2 = a₂.2 := congr_arg Prod.fst hab
      have h2 : a₁.1 - 5 - a₁.2 = a₂.1 - 5 - a₂.2 := congr_arg Prod.snd hab
      exact Sigma.ext (by omega) (heq_of_eq h1))
    (fun p hp ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1 + 5 + p.2, p.1⟩, by
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega,
        Prod.ext rfl (by dsimp only; omega)⟩)
    (fun _ _ ↦ rfl)

private noncomputable def commLowF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (i : ℤ)
    (f : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (-1 : ℤ) (i - 4), torusLPBlock χ ϱ ℓ f z

private noncomputable def commMidF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (i : ℤ) (j : ℕ)
    (f : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (max (-1 : ℤ) (i - 3)) ((j : ℤ) + 4), torusLPBlock χ ϱ ℓ f z

private noncomputable def commHighF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (f : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑' n : ℕ, torusLPBlock χ ϱ ((j : ℤ) + 5 + (n : ℤ)) f z

private noncomputable def commF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (f g h : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
    (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
      commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z) * torusLPBlock χ ϱ ((j : ℤ) - 1) h z

private noncomputable def midF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (f g h : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
    commMidF χ ϱ i j f z * (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z)

private noncomputable def hiF (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j : ℕ)
    (f g h : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  commHighF χ ϱ j f z * torusResShellFun χ ϱ j g h z

/-- High-frequency triple term $(\Delta_{j+5+n} f) \sum_i (\Delta_i g)(\Delta_{j-1} h)$. -/
private noncomputable def commHighTerm (χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ) (j n : ℕ)
    (f g h : TorusDistribution d) (z : UnitAddTorus (Fin d)) : ℂ :=
  torusLPBlock χ ϱ ((j : ℤ) + 5 + (n : ℤ)) f z * torusResShellFun χ ϱ j g h z

private lemma hasFiniteFourierSupport_commLowF {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i : ℤ) (f : TorusDistribution d) :
    HasFiniteFourierSupport (commLowF χ ϱ i f) :=
  HasFiniteFourierSupport.finset_sum _ fun ℓ _ ↦ hasFiniteFourierSupport_torusLPBlock hLP ℓ f

private lemma hasFiniteFourierSupport_commMidF {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (i : ℤ) (j : ℕ) (f : TorusDistribution d) :
    HasFiniteFourierSupport (commMidF χ ϱ i j f) :=
  HasFiniteFourierSupport.finset_sum _ fun ℓ _ ↦ hasFiniteFourierSupport_torusLPBlock hLP ℓ f

private lemma hasFiniteFourierSupport_commF {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (f g h : TorusDistribution d) :
    HasFiniteFourierSupport (commF χ ϱ j f g h) :=
  HasFiniteFourierSupport.finset_sum _ fun i _ ↦
    ((hasFiniteFourierSupport_torusLPBlock hLP i _).sub
      ((hasFiniteFourierSupport_commLowF hLP i f).mul
        (hasFiniteFourierSupport_torusLPBlock hLP i g))).mul
      (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) - 1) h)

private lemma hasFiniteFourierSupport_midF {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j : ℕ) (f g h : TorusDistribution d) :
    HasFiniteFourierSupport (midF χ ϱ j f g h) :=
  HasFiniteFourierSupport.finset_sum _ fun i _ ↦
    (hasFiniteFourierSupport_commMidF hLP i j f).mul
      ((hasFiniteFourierSupport_torusLPBlock hLP i g).mul
        (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) - 1) h))

private lemma hasFiniteFourierSupport_commHighTerm {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (j n : ℕ) (f g h : TorusDistribution d) :
    HasFiniteFourierSupport (commHighTerm χ ϱ j n f g h) :=
  (hasFiniteFourierSupport_torusLPBlock hLP _ f).mul
    (hasFiniteFourierSupport_torusResShellFun hLP j g h)

private lemma torusContinuousRep_split {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hα : 0 < α) {f : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    {j : ℕ} {i : ℤ} (hi : i ≤ (j : ℤ)) (z : UnitAddTorus (Fin d)) :
    torusContinuousRep χ ϱ f z =
      commLowF χ ϱ i f z + commMidF χ ϱ i j f z + commHighF χ ϱ j f z := by
  have hsum : Summable fun n : ℕ ↦ torusLPBlock χ ϱ ((n : ℤ) - 1) f z := by
    refine summable_of_norm_le_two_rpow_neg hα
      (M := torusBesovNorm χ ϱ α f * (2 : ℝ) ^ α) fun n ↦ ?_
    refine (hf.norm_torusLPBlock_le (by omega) z).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
  rw [torusContinuousRep_apply, ← hsum.sum_add_tsum_nat_add (j + 6)]
  have htail : (∑' n : ℕ, torusLPBlock χ ϱ (((n + (j + 6) : ℕ) : ℤ) - 1) f z) =
      commHighF χ ϱ j f z := by
    refine tsum_congr fun n ↦ ?_
    congr 1; push_cast; ring
  have hhead : (∑ n ∈ Finset.range (j + 6), torusLPBlock χ ϱ ((n : ℤ) - 1) f z) =
      commLowF χ ϱ i f z + commMidF χ ϱ i j f z := by
    have hbij : (∑ n ∈ Finset.range (j + 6), torusLPBlock χ ϱ ((n : ℤ) - 1) f z) =
        ∑ ℓ ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) + 4), torusLPBlock χ ϱ ℓ f z :=
      Finset.sum_bij (fun n _ ↦ (n : ℤ) - 1)
        (fun n hn ↦ by
          rw [Finset.mem_range] at hn
          rw [Finset.mem_Icc]; omega)
        (fun a _ b _ hab ↦ by omega)
        (fun ℓ hℓ ↦ ⟨(ℓ + 1).toNat, by rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hℓ; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, commLowF, commMidF]
    by_cases hi3 : i ≤ 2
    · have hemp : Finset.Icc (-1 : ℤ) (i - 4) = ∅ := Finset.Icc_eq_empty (by omega)
      have hmax : max (-1 : ℤ) (i - 3) = -1 := by omega
      rw [hemp, Finset.sum_empty, zero_add, hmax]
    · have hmax : max (-1 : ℤ) (i - 3) = i - 3 := by omega
      rw [hmax, ← Finset.sum_union]
      · congr 1; ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro ℓ h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
  rw [htail, hhead]

private lemma comm_freq_upper_of_sum {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {S : Finset ℤ} {B : ℝ}
    (hS : ∀ ℓ ∈ S, -1 ≤ ℓ ∧ (8 / 3 : ℝ) * (2 : ℝ) ^ ℓ ≤ B) (f : TorusDistribution d)
    {k : Fin d → ℤ} (hk : mFourierCoeff (fun z ↦ ∑ ℓ ∈ S, torusLPBlock χ ϱ ℓ f z) k ≠ 0) :
    ‖torusFreqVec k‖ ≤ B := by
  rw [mFourierCoeff_finset_sum S fun ℓ _ ↦ continuous_torusLPBlock χ ϱ ℓ f] at hk
  obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [mFourierCoeff_torusLPBlock hLP] at hne
  have hsym : lpSymbol χ ϱ ℓ (torusFreqVec k) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  exact (norm_le_of_lpSymbol_ne_zero hLP (hS ℓ hℓ).1 hsym).trans (hS ℓ hℓ).2

/-- Annulus frequency localization of `commHighTerm`:
$\frac{5}{8} 2^\ell \le \|k\| \le \frac{67}{24} 2^\ell$ where $\ell = j + 5 + n$. -/
private lemma commHighTerm_freq_bounds {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {j n : ℕ} {f g h : TorusDistribution d} {k : Fin d → ℤ}
    (hk : mFourierCoeff (commHighTerm χ ϱ j n f g h) k ≠ 0) :
    (5 / 8 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + 5 + (n : ℤ)) ≤ ‖torusFreqVec k‖ ∧
      ‖torusFreqVec k‖ ≤ (67 / 24 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + 5 + (n : ℤ)) := by
  set ℓ : ℤ := (j : ℤ) + 5 + (n : ℤ)
  obtain ⟨k₁, k₂, hadd, hk₁, hk₂⟩ := exists_add_eq_of_mFourierCoeff_mul_ne_zero
    (hasFiniteFourierSupport_torusLPBlock hLP ℓ f)
    (hasFiniteFourierSupport_torusResShellFun hLP j g h) hk
  rw [mFourierCoeff_torusLPBlock hLP] at hk₁
  have hsym₁ : lpSymbol χ ϱ ℓ (torusFreqVec k₁) ≠ 0 := fun h0 ↦ hk₁ (by simp [h0])
  have h1lo := le_norm_of_lpSymbol_ne_zero hLP (by omega : 0 ≤ ℓ) hsym₁
  have h1hi := norm_le_of_lpSymbol_ne_zero hLP (by omega : -1 ≤ ℓ) hsym₁
  rw [mFourierCoeff_torusResShellFun hLP] at hk₂
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk₂
  rw [Finset.mem_Icc] at hi
  have h2hi0 := (norm_torusFreqVec_of_torusBlockMulHat_ne_zero hLP (by omega) (by omega) hne).1
  have hi_pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j : ℤ) := zpow_le_zpow_right₀ one_le_two hi.2
  have h2m1 : (2 : ℝ) ^ ((j : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have h2j_le : (2 : ℝ) ^ (j : ℤ) ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ ℓ := by
    have hmul : (32 : ℝ) * (2 : ℝ) ^ (j : ℤ) = (2 : ℝ) ^ ((j : ℤ) + 5) := by
      rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have hle : (2 : ℝ) ^ ((j : ℤ) + 5) ≤ (2 : ℝ) ^ ℓ :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith
  have h2hi : ‖torusFreqVec k₂‖ ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ ℓ := by
    rw [h2m1] at h2hi0; linarith
  have hvec : torusFreqVec k = torusFreqVec k₁ + torusFreqVec k₂ := by
    ext m; simp [hadd, torusFreqVec_apply]
  have hsub : torusFreqVec k₁ = torusFreqVec k - torusFreqVec k₂ := by
    rw [hvec, add_sub_cancel_right]
  have htri1 : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec k₂‖ := by
    rw [hvec]; exact norm_add_le _ _
  have htri2 : ‖torusFreqVec k₁‖ ≤ ‖torusFreqVec k‖ + ‖torusFreqVec k₂‖ := by
    rw [hsub]; exact norm_sub_le _ _
  constructor <;> linarith

private lemma commHighTerm_coeff_eq_zero_of_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {f g h : TorusDistribution d} {k : Fin d → ℤ}
    {L j n : ℕ} (hL : 2 * ‖torusFreqVec k‖ < (L : ℝ)) (hge : L ≤ j + 5 + n) :
    mFourierCoeff (commHighTerm χ ϱ j n f g h) k = 0 := by
  by_contra hne
  have hlo := (commHighTerm_freq_bounds hLP hne).1
  have h2le : (L : ℝ) ≤ (2 : ℝ) ^ ((j : ℤ) + 5 + (n : ℤ)) := by
    have hnat : L ≤ 2 ^ (j + 5 + n) := hge.trans Nat.lt_two_pow_self.le
    have hcast : ((2 ^ (j + 5 + n) : ℕ) : ℝ) = (2 : ℝ) ^ ((j : ℤ) + 5 + (n : ℤ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; push_cast; rfl
    rw [← hcast]; exact_mod_cast hnat
  linarith

private lemma torusCommutatorShell_decomp {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α : ℝ} (hα0 : 0 < α)
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f) (j : ℕ) :
    torusCommutatorShell χ ϱ j f g h =
      TorusDistribution.ofFun (commF χ ϱ j f g h) -
      TorusDistribution.ofFun (midF χ ϱ j f g h) -
      TorusDistribution.ofFun (hiF χ ϱ j f g h) := by
  have hf_rep := hf.hasTorusContinuousRep hLP hα0
  have hhi_cont : Continuous (hiF χ ϱ j f g h) := by
    have hF_hi_cont : Continuous (commHighF χ ϱ j f) :=
      continuous_tsum (fun n ↦ continuous_torusLPBlock χ ϱ _ f)
        ((summable_two_rpow_neg_nat hα0).mul_left
          (torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(((j : ℤ) + 5 : ℤ) : ℝ) * α))) fun n z ↦
        (hf.norm_torusLPBlock_le (by omega) z).trans_eq (by
          rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring)
    exact hF_hi_cont.mul (hasFiniteFourierSupport_torusResShellFun hLP j g h).1
  have hfunc_eq : (fun z : UnitAddTorus (Fin d) ↦
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z -
          torusContinuousRep χ ϱ f z *
            (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z))) =
      commF χ ϱ j f g h - midF χ ϱ j f g h - hiF χ ϱ j f g h := by
    ext z
    simp only [Pi.sub_apply, commF, midF, hiF, torusResShellFun_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [torusContinuousRep_split hα0 hf hi.2 z]
    ring
  have hlhs_ofFun : torusCommutatorShell χ ϱ j f g h = TorusDistribution.ofFun
      (fun z ↦ ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z -
          torusContinuousRep χ ϱ f z *
            (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z))) := by
    ext k
    rw [torusCommutatorShell_def, TorusDistribution.ofFun_val,
      mFourierCoeff_finset_sum _
        (F := fun i z ↦ torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z *
            torusLPBlock χ ϱ ((j : ℤ) - 1) h z -
          torusContinuousRep χ ϱ f z *
            (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z))
        fun i _ ↦
          ((continuous_torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g)).mul
            (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h)).sub
            (hf_rep.1.mul ((continuous_torusLPBlock χ ϱ i g).mul
              (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h)))]
    simp only [Submodule.coe_sum, Submodule.coe_sub, Finset.sum_apply, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := torusBlockMulDist_eq_ofFun hLP i ((j : ℤ) - 1) (torusParaproduct χ ϱ f g) h
    have h2 := torusProduct_eq_ofFun_of_pos hLP hα0 zero_lt_one hf
      ((isSmoothTorusDist_torusBlockMulDist hLP i ((j : ℤ) - 1) g h).memTorusBesovHolder hLP 1)
    rw [h1, h2, torusContinuousRep_torusBlockMulDist hLP]
    let p1 : UnitAddTorus (Fin d) → ℂ := fun z ↦
      torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z
    let p2 : UnitAddTorus (Fin d) → ℂ := fun z ↦
      torusContinuousRep χ ϱ f z * (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z)
    have hp1 : Continuous p1 :=
      (continuous_torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g)).mul
        (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h)
    have hp2 : Continuous p2 :=
      hf_rep.1.mul ((continuous_torusLPBlock χ ϱ i g).mul
        (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h))
    have hsub := congr_arg (fun w : TorusDistribution d ↦ w.val k)
      (TorusDistribution.ofFun_add
        (hp1.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hp2.neg.integrable_of_hasCompactSupport (.of_compactSpace _)))
    have hneg := congr_arg (fun w : TorusDistribution d ↦ w.val k)
      (TorusDistribution.ofFun_smul (-1 : ℂ) p2)
    simp only [TorusDistribution.ofFun_val, Submodule.coe_add, Pi.add_apply, neg_smul, one_smul,
      Submodule.coe_neg, Pi.neg_apply] at hsub hneg
    have hfn : (fun z ↦ p1 z - p2 z) = p1 + -p2 := funext fun z ↦ by simp [sub_eq_add_neg]
    change (TorusDistribution.ofFun p1).val k -
        (TorusDistribution.ofFun (torusContinuousRep χ ϱ f *
          fun z ↦ torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z)).val k =
      mFourierCoeff (fun z ↦ p1 z - p2 z) k
    have hp2eq : (torusContinuousRep χ ϱ f *
        fun z ↦ torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z) = p2 := rfl
    rw [hp2eq, hfn, hsub, hneg]
    simp [TorusDistribution.ofFun_val, sub_eq_add_neg]
  rw [hlhs_ofFun, hfunc_eq]
  have hsub1 : TorusDistribution.ofFun (commF χ ϱ j f g h - midF χ ϱ j f g h - hiF χ ϱ j f g h) =
      TorusDistribution.ofFun (commF χ ϱ j f g h - midF χ ϱ j f g h) -
      TorusDistribution.ofFun (hiF χ ϱ j f g h) := by
    have ha := TorusDistribution.ofFun_add
      (((hasFiniteFourierSupport_commF hLP j f g h).1.sub
        (hasFiniteFourierSupport_midF hLP j f g h).1).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (hhi_cont.neg.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hn := TorusDistribution.ofFun_smul (-1 : ℂ) (hiF χ ϱ j f g h)
    simp only [neg_smul, one_smul] at hn
    have h1 : commF χ ϱ j f g h - midF χ ϱ j f g h - hiF χ ϱ j f g h =
        (commF χ ϱ j f g h - midF χ ϱ j f g h) + -hiF χ ϱ j f g h := sub_eq_add_neg _ _
    rw [h1, ha, hn, ← sub_eq_add_neg]
  have hsub2 : TorusDistribution.ofFun (commF χ ϱ j f g h - midF χ ϱ j f g h) =
      TorusDistribution.ofFun (commF χ ϱ j f g h) - TorusDistribution.ofFun (midF χ ϱ j f g h) := by
    have ha := TorusDistribution.ofFun_add
      ((hasFiniteFourierSupport_commF hLP j f g h).1.integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((hasFiniteFourierSupport_midF hLP j f g h).1.neg.integrable_of_hasCompactSupport
        (.of_compactSpace _))
    have hn := TorusDistribution.ofFun_smul (-1 : ℂ) (midF χ ϱ j f g h)
    simp only [neg_smul, one_smul] at hn
    have h1 : commF χ ϱ j f g h - midF χ ϱ j f g h =
        commF χ ϱ j f g h + -midF χ ϱ j f g h := sub_eq_add_neg _ _
    rw [h1, ha, hn, ← sub_eq_add_neg]
  rw [hsub1, hsub2]

private lemma norm_comm_block_diff_large {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β C_H : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hCH : 0 < C_H)
    (hHolder : ∀ f : TorusDistribution d, MemTorusBesovHolder χ ϱ α f →
      ∀ S : Finset ℤ, (∀ k ∈ S, -1 ≤ k) → ∀ x h : EuclideanSpace ℝ (Fin d),
        ‖∑ k ∈ S, (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
          torusLPBlock χ ϱ k f (torusQuot x))‖ ≤ C_H * torusBesovNorm χ ϱ α f * ‖h‖ ^ α)
    {f g : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) {i : ℤ} (hi4 : 4 ≤ i) (z : UnitAddTorus (Fin d)) :
    ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
      commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z‖ ≤
      (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
        56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
        torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
  have hf0 : 0 ≤ torusBesovNorm χ ϱ α f := torusBesovNorm_nonneg _ _ _ _
  have hg0 : 0 ≤ torusBesovNorm χ ϱ β g := torusBesovNorm_nonneg _ _ _ _
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  let Ji : Finset ℕ := Finset.Icc (i - 3).toNat (i + 4).toNat
  have hcardJi : (Ji.card : ℝ) ≤ 8 := by
    have hc : Ji.card ≤ 8 := by dsimp [Ji]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  let gTilde : UnitAddTorus (Fin d) → ℂ := fun w ↦
    ∑ r ∈ Finset.Icc (i - 2) (i + 5), torusLPBlock χ ϱ r g w
  have hgTilde_fin : HasFiniteFourierSupport gTilde :=
    HasFiniteFourierSupport.finset_sum _ fun r _ ↦ hasFiniteFourierSupport_torusLPBlock hLP r g
  have hFlo_fin : HasFiniteFourierSupport (commLowF χ ϱ i f) :=
    hasFiniteFourierSupport_commLowF hLP i f
  let Efun : ℕ → UnitAddTorus (Fin d) → ℂ := fun s w ↦
    (∑ ℓ ∈ Finset.Icc (i - 3) ((s : ℤ) - 1), torusLPBlock χ ϱ ℓ f w) *
      torusLPBlock χ ϱ ((s : ℤ) + 1) g w
  have hE_fin : ∀ s : ℕ, HasFiniteFourierSupport (Efun s) := fun s ↦
    (HasFiniteFourierSupport.finset_sum _ fun ℓ _ ↦
      hasFiniteFourierSupport_torusLPBlock hLP ℓ f).mul
      (hasFiniteFourierSupport_torusLPBlock hLP ((s : ℤ) + 1) g)
  have hpara_split : torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z =
      torusLPBlock χ ϱ i (TorusDistribution.ofFun (commLowF χ ϱ i f * gTilde)) z +
        ∑ s ∈ Ji, torusLPBlock χ ϱ i (TorusDistribution.ofFun (Efun s)) z := by
    rw [torusLPBlock_torusParaproduct_eq_sum hLP hf hg (by omega) z]
    have hshell_eq : ∀ s ∈ Ji, torusParaShellFun χ ϱ s f g =
        (fun w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w) + Efun s := by
      intro s hs
      simp only [Ji, Finset.mem_Icc] at hs
      ext w
      simp only [torusParaShellFun_apply, Pi.add_apply, commLowF, Efun, ← add_mul]
      congr 1
      rw [← Finset.sum_union]
      · congr 1; ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro ℓ h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
    have hsum_step : ∑ s ∈ Ji,
        torusLPBlock χ ϱ i (TorusDistribution.ofFun (torusParaShellFun χ ϱ s f g)) z =
        (∑ s ∈ Ji, torusLPBlock χ ϱ i (TorusDistribution.ofFun
          (fun w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w)) z) +
        ∑ s ∈ Ji, torusLPBlock χ ϱ i (TorusDistribution.ofFun (Efun s)) z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hadd := TorusDistribution.ofFun_add
        (f := fun w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w)
        (g := Efun s)
        ((hFlo_fin.1.mul (continuous_torusLPBlock χ ϱ _ g)).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((hE_fin s).1.integrable_of_hasCompactSupport (.of_compactSpace _))
      rw [hshell_eq s hs, hadd, torusLPBlock_add, Pi.add_apply]
    rw [hsum_step]; congr 1
    have hprod_sum : commLowF χ ϱ i f * gTilde = fun w ↦
        ∑ s ∈ Ji, commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w := by
      ext w
      rw [Pi.mul_apply]
      dsimp only [gTilde]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ (r - 1).toNat)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; simp only [Ji, Finset.mem_Icc]; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun s hs ↦ ⟨(s : ℤ) + 1,
          by
            simp only [Ji, Finset.mem_Icc] at hs
            rw [Finset.mem_Icc]; omega,
          by simp only [Ji, Finset.mem_Icc] at hs; omega⟩)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; congr 2; omega)
    rw [hprod_sum, torusLPBlock_def]
    have hlhs : ∑ s ∈ Ji, torusLPBlock χ ϱ i (TorusDistribution.ofFun
        (fun w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w)) z =
        ∑ s ∈ Ji, ∑ k ∈ torusFreqCube d i, (lpSymbol χ ϱ i (torusFreqVec k) : ℂ) *
          mFourierCoeff (fun w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w) k *
          mFourier k z :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [torusLPBlock_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [TorusDistribution.ofFun_val]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TorusDistribution.ofFun_val, mFourierCoeff_finset_sum Ji
      (F := fun s w ↦ commLowF χ ϱ i f w * torusLPBlock χ ϱ ((s : ℤ) + 1) g w)
      fun s _ ↦ hFlo_fin.1.mul (continuous_torusLPBlock χ ϱ ((s : ℤ) + 1) g),
      Finset.mul_sum, Finset.sum_mul]
  have hg_repro : torusLPBlock χ ϱ i (TorusDistribution.ofFun gTilde) z =
      torusLPBlock χ ϱ i g z :=
    congr_fun (torusLPBlock_sum_eq_self hLP (by omega) (by omega) (by omega) g) z
  have hgTilde_bd : ∀ w : UnitAddTorus (Fin d),
      ‖gTilde w‖ ≤ 8 * (2 : ℝ) ^ (5 * |β|) * torusBesovNorm χ ϱ β g *
        (2 : ℝ) ^ (-(i : ℝ) * β) := fun w ↦ by
    dsimp only [gTilde]
    have hcardR : ((Finset.Icc (i - 2) (i + 5)).card : ℝ) ≤ 8 := by
      have hc : (Finset.Icc (i - 2) (i + 5)).card ≤ 8 := by rw [Int.card_Icc]; omega
      exact_mod_cast hc
    have hrt : ∀ r ∈ Finset.Icc (i - 2) (i + 5),
        ‖torusLPBlock χ ϱ r g w‖ ≤
          (2 : ℝ) ^ (5 * |β|) * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by
      intro r hr; rw [Finset.mem_Icc] at hr
      refine (hg.norm_torusLPBlock_le (by omega) w).trans ?_
      have hp : (2 : ℝ) ^ (-(r : ℝ) * β) ≤
          (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hd : |(r : ℝ) - (i : ℝ)| ≤ 5 := by
          have h1' : (i : ℝ) - 2 ≤ (r : ℝ) := by exact_mod_cast hr.1
          have h2' : (r : ℝ) ≤ (i : ℝ) + 5 := by exact_mod_cast hr.2
          rw [abs_le]; constructor <;> linarith
        have hm : -((r : ℝ) - (i : ℝ)) * β ≤ 5 * |β| := by
          calc -((r : ℝ) - (i : ℝ)) * β ≤ |-((r : ℝ) - (i : ℝ)) * β| := le_abs_self _
            _ = |(r : ℝ) - (i : ℝ)| * |β| := by rw [abs_mul, abs_neg]
            _ ≤ 5 * |β| := mul_le_mul_of_nonneg_right hd (abs_nonneg β)
        linarith
      calc torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(r : ℝ) * β)
          ≤ torusBesovNorm χ ϱ β g * ((2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hp hg0
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hrt).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcardR (by positivity)).trans_eq (by ring)
  have hpieceA : ‖torusLPBlock χ ϱ i (TorusDistribution.ofFun (commLowF χ ϱ i f * gTilde)) z -
      commLowF χ ϱ i f z * torusLPBlock χ ϱ i (TorusDistribution.ofFun gTilde) z‖ ≤
      (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|)) *
        torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
        (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
    obtain ⟨x, rfl⟩ := surjective_torusQuot z
    let Ki : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ (lpSchwartz hLP i)
    rw [torusLPBlock_ofFun_eq_integral hLP i (hFlo_fin.mul hgTilde_fin) x,
      torusLPBlock_ofFun_eq_integral hLP i hgTilde_fin x]
    have hM_lo : ∃ M1 : ℝ, 0 ≤ M1 ∧
        ∀ w : UnitAddTorus (Fin d), ‖commLowF χ ϱ i f w‖ ≤ M1 := by
      obtain ⟨M1, hM1⟩ := isCompact_univ.exists_bound_of_continuousOn hFlo_fin.1.continuousOn
      exact ⟨max 0 M1, le_max_left 0 _,
        fun w ↦ (hM1 w (Set.mem_univ w)).trans (le_max_right 0 _)⟩
    obtain ⟨M1, hM10, hM1⟩ := hM_lo
    set M2 : ℝ := 8 * (2 : ℝ) ^ (5 * |β|) * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β)
    have hM20 : 0 ≤ M2 := by positivity
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Ki y * (commLowF χ ϱ i f * gTilde) (torusQuot (x - y))) volume := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          Ki y * (commLowF χ ϱ i f * gTilde) (torusQuot (x - y)) :=
        Ki.continuous.mul ((hFlo_fin.1.mul hgTilde_fin.1).comp
          (continuous_torusQuot.comp (continuous_const.sub continuous_id)))
      refine (Ki.integrable.norm.mul_const (M1 * M2)).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hM1 _) (hgTilde_bd _) (norm_nonneg _) hM10) (norm_nonneg _)
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        commLowF χ ϱ i f (torusQuot x) * (Ki y * gTilde (torusQuot (x - y)))) volume := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          commLowF χ ϱ i f (torusQuot x) * (Ki y * gTilde (torusQuot (x - y))) :=
        continuous_const.mul (Ki.continuous.mul (hgTilde_fin.1.comp
          (continuous_torusQuot.comp (continuous_const.sub continuous_id))))
      refine (Ki.integrable.norm.mul_const (M1 * M2)).mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, norm_mul]
      have hle := mul_le_mul (hM1 (torusQuot x))
        (mul_le_mul_of_nonneg_left (hgTilde_bd (torusQuot (x - y))) (norm_nonneg (Ki y)))
        (by positivity) hM10
      exact hle.trans_eq (by ring)
    have hsub_int : (∫ y : EuclideanSpace ℝ (Fin d),
          Ki y * (commLowF χ ϱ i f * gTilde) (torusQuot (x - y))) -
        commLowF χ ϱ i f (torusQuot x) *
          (∫ y : EuclideanSpace ℝ (Fin d), Ki y * gTilde (torusQuot (x - y))) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          Ki y * (commLowF χ ϱ i f (torusQuot (x - y)) - commLowF χ ϱ i f (torusQuot x)) *
            gTilde (torusQuot (x - y)) := by
      rw [← integral_const_mul, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [Pi.mul_apply]; ring
    change ‖(∫ y : EuclideanSpace ℝ (Fin d),
          Ki y * (commLowF χ ϱ i f * gTilde) (torusQuot (x - y))) -
        commLowF χ ϱ i f (torusQuot x) *
          (∫ y : EuclideanSpace ℝ (Fin d), Ki y * gTilde (torusQuot (x - y)))‖ ≤ _
    rw [hsub_int]
    have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (C_H * torusBesovNorm χ ϱ α f * M2) * (‖y‖ ^ α * ‖Ki y‖)) volume :=
      (integrable_rpow_mul_norm_schwartz Ki hα0.le hα1.le).const_mul _
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hdom_int (Filter.Eventually.of_forall fun y ↦ ?_)).trans ?_
    · dsimp only; rw [norm_mul, norm_mul]
      have hH : ‖commLowF χ ϱ i f (torusQuot (x - y)) - commLowF χ ϱ i f (torusQuot x)‖ ≤
          C_H * torusBesovNorm χ ϱ α f * ‖y‖ ^ α := by
        have hdiff_eq : commLowF χ ϱ i f (torusQuot (x - y)) -
            commLowF χ ϱ i f (torusQuot x) =
            ∑ ℓ ∈ Finset.Icc (-1 : ℤ) (i - 4),
              (torusLPBlock χ ϱ ℓ f (torusQuot (x + (-y))) -
                torusLPBlock χ ϱ ℓ f (torusQuot x)) := by
          rw [commLowF, commLowF, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [sub_eq_add_neg x y]
        rw [hdiff_eq]
        simpa [norm_neg] using hHolder f hf (Finset.Icc (-1 : ℤ) (i - 4))
          (fun ℓ hℓ ↦ (Finset.mem_Icc.mp hℓ).1) x (-y)
      calc ‖Ki y‖ * ‖commLowF χ ϱ i f (torusQuot (x - y)) - commLowF χ ϱ i f (torusQuot x)‖ *
            ‖gTilde (torusQuot (x - y))‖
          ≤ ‖Ki y‖ * (C_H * torusBesovNorm χ ϱ α f * ‖y‖ ^ α) * M2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH (norm_nonneg _)) (hgTilde_bd _)
              (norm_nonneg _) (by positivity)
        _ = (C_H * torusBesovNorm χ ϱ α f * M2) * (‖y‖ ^ α * ‖Ki y‖) := by ring
    · rw [integral_const_mul]
      have hmom := integral_rpow_mul_norm_fourierInv_lpSchwartz_le hLP hα0.le
        (by omega : -1 ≤ i)
      refine (mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq ?_
      dsimp [M2]
      rw [mul_add, Real.rpow_add two_pos]; ring
  have hpieceB : ‖∑ s ∈ Ji, torusLPBlock χ ϱ i (TorusDistribution.ofFun (Efun s)) z‖ ≤
      (56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
        torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
        (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
    have hs_bd : ∀ s ∈ Ji,
        ‖torusLPBlock χ ϱ i (TorusDistribution.ofFun (Efun s)) z‖ ≤
          (7 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
            (2 : ℝ) ^ (-(i : ℝ) * (α + β)) := by
      intro s hs
      simp only [Ji, Finset.mem_Icc] at hs
      let ME : ℝ := 7 * (2 : ℝ) ^ (3 * α + 5 * |β|) * torusBesovNorm χ ϱ α f *
        torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * (α + β))
      have hME0 : 0 ≤ ME := by positivity
      have hE_pt : ∀ w : UnitAddTorus (Fin d), ‖Efun s w‖ ≤ ME := fun w ↦ by
        dsimp only [Efun]
        rw [norm_mul]
        have hcardL : ((Finset.Icc (i - 3) ((s : ℤ) - 1)).card : ℝ) ≤ 7 := by
          have hc : (Finset.Icc (i - 3) ((s : ℤ) - 1)).card ≤ 7 := by rw [Int.card_Icc]; omega
          exact_mod_cast hc
        have hE1 : ‖∑ ℓ ∈ Finset.Icc (i - 3) ((s : ℤ) - 1), torusLPBlock χ ϱ ℓ f w‖ ≤
            7 * (2 : ℝ) ^ (3 * α) * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(i : ℝ) * α) := by
          refine (norm_sum_le _ _).trans ?_
          have hl : ∀ ℓ ∈ Finset.Icc (i - 3) ((s : ℤ) - 1),
              ‖torusLPBlock χ ϱ ℓ f w‖ ≤
                (2 : ℝ) ^ (3 * α) * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(i : ℝ) * α) := by
            intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
            refine (hf.norm_torusLPBlock_le (by omega) w).trans ?_
            have hp : (2 : ℝ) ^ (-(ℓ : ℝ) * α) ≤
                (2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ (-(i : ℝ) * α) := by
              rw [← Real.rpow_add two_pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have h1' : (i : ℝ) - 3 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.1
              nlinarith
            calc torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(ℓ : ℝ) * α)
                ≤ torusBesovNorm χ ϱ α f * ((2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ (-(i : ℝ) * α)) :=
                  mul_le_mul_of_nonneg_left hp hf0
              _ = _ := by ring
          refine (Finset.sum_le_card_nsmul _ _ _ hl).trans ?_
          rw [nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcardL (by positivity)).trans_eq (by ring)
        have hE2 : ‖torusLPBlock χ ϱ ((s : ℤ) + 1) g w‖ ≤
            (2 : ℝ) ^ (5 * |β|) * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by
          refine (hg.norm_torusLPBlock_le (by omega) w).trans ?_
          have hp : (2 : ℝ) ^ (-(((s : ℤ) + 1 : ℤ) : ℝ) * β) ≤
              (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
            rw [← Real.rpow_add two_pos]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hd : |((s : ℝ) + 1) - (i : ℝ)| ≤ 5 := by
              have h1' : (i : ℝ) - 3 ≤ (s : ℝ) := by
                exact_mod_cast (show i - 3 ≤ (s : ℤ) by omega)
              have h2' : (s : ℝ) ≤ (i : ℝ) + 4 := by
                exact_mod_cast (show (s : ℤ) ≤ i + 4 by omega)
              rw [abs_le]; constructor <;> linarith
            have hm : -(((s : ℝ) + 1) - (i : ℝ)) * β ≤ 5 * |β| := by
              calc -(((s : ℝ) + 1) - (i : ℝ)) * β
                  ≤ |-(((s : ℝ) + 1) - (i : ℝ)) * β| := le_abs_self _
                _ = |((s : ℝ) + 1) - (i : ℝ)| * |β| := by rw [abs_mul, abs_neg]
                _ ≤ 5 * |β| := mul_le_mul_of_nonneg_right hd (abs_nonneg β)
            push_cast; linarith
          calc torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(((s : ℤ) + 1 : ℤ) : ℝ) * β)
              ≤ torusBesovNorm χ ϱ β g * ((2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ (-(i : ℝ) * β)) :=
                mul_le_mul_of_nonneg_left hp hg0
            _ = _ := by ring
        refine (mul_le_mul hE1 hE2 (norm_nonneg _) (by positivity)).trans_eq ?_
        dsimp [ME]; rw [Real.rpow_add two_pos, mul_add, Real.rpow_add two_pos]; ring
      exact (norm_torusLPBlock_ofFun_le hLP (by omega) (hE_fin s) hME0 hE_pt z).trans_eq
        (by dsimp [ME]; ring)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hs_bd).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcardJi (by positivity)).trans_eq (by ring)
  rw [hpara_split, ← hg_repro, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  linarith [hpieceA, hpieceB]

private lemma norm_commF_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β γ C_H C_p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCH : 0 < C_H) (hCp : 0 < C_p)
    (hHolder : ∀ f : TorusDistribution d, MemTorusBesovHolder χ ϱ α f →
      ∀ S : Finset ℤ, (∀ k ∈ S, -1 ≤ k) → ∀ x h : EuclideanSpace ℝ (Fin d),
        ‖∑ k ∈ S, (torusLPBlock χ ϱ k f (torusQuot (x + h)) -
          torusLPBlock χ ϱ k f (torusQuot x))‖ ≤ C_H * torusBesovNorm χ ϱ α f * ‖h‖ ^ α)
    (hPara : ∀ u v : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ β (torusParaproduct χ ϱ u v) ≤
          C_p * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v)
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : MemTorusBesovHolder χ ϱ γ h)
    (j : ℕ) (z : UnitAddTorus (Fin d)) :
    ‖commF χ ϱ j f g h z‖ ≤
      (3 * max ((C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
          (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|))
        ((8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
          56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
          (2 : ℝ) ^ (2 * |α + β| + |γ|))) *
        (torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h) *
        (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  have hMompos : 0 < lpKernelMomentBound hLP α := lpKernelMomentBound_pos hLP α
  have hinv_α : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)))
  have hNf0 : 0 ≤ torusBesovNorm χ ϱ α f := torusBesovNorm_nonneg _ _ _ _
  have hNg0 : 0 ≤ torusBesovNorm χ ϱ β g := torusBesovNorm_nonneg _ _ _ _
  have hNh0 : 0 ≤ torusBesovNorm χ ϱ γ h := torusBesovNorm_nonneg _ _ _ _
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  let C_low1 : ℝ := (C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
    (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|)
  let C_low2 : ℝ := (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
    56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
    (2 : ℝ) ^ (2 * |α + β| + |γ|)
  let I : Finset ℤ := Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)
  have hcardI : (I.card : ℝ) ≤ 3 := by
    have hc : I.card ≤ 3 := by dsimp [I]; rw [Int.card_Icc]; omega
    exact_mod_cast hc
  have hitem : ∀ i ∈ I,
      ‖(torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
        commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z) *
        torusLPBlock χ ϱ ((j : ℤ) - 1) h z‖ ≤
        max C_low1 C_low2 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
    intro i hi
    simp only [I, Finset.mem_Icc] at hi
    rw [norm_mul]
    have hh_bd := hh.norm_torusLPBlock_le (by omega : -1 ≤ (j : ℤ) - 1) z
    by_cases hj5 : j ≤ 5
    · have hpara_fg := hPara f g hf hg
      have hp_bd : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z‖ ≤
          C_p * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) :=
        (hpara_fg.1.norm_torusLPBlock_le (by omega) z).trans
          (mul_le_mul_of_nonneg_right hpara_fg.2 (by positivity))
      have hflo_bd : ‖commLowF χ ϱ i f z‖ ≤
          torusBesovNorm χ ϱ α f * ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) := by
        rw [commLowF]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun ℓ hℓ ↦
          hf.norm_torusLPBlock_le (Finset.mem_Icc.mp hℓ).1 z).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hNf0
        simpa [Int.cast_neg, Int.cast_one] using sum_Icc_two_rpow_neg_le hα0 (-1) (i - 4)
      have hdiff_bd : ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
          commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z‖ ≤
          (C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by
        have hg_bd := hg.norm_torusLPBlock_le (by omega : -1 ≤ i) z
        have hm : ‖commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z‖ ≤
            ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
              torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) := by
          rw [norm_mul]
          refine (mul_le_mul hflo_bd hg_bd (norm_nonneg _) (by positivity)).trans_eq ?_; ring
        calc ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
                commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z‖
            ≤ ‖torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z‖ +
                ‖commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z‖ := norm_sub_le _ _
          _ ≤ C_p * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) +
              ((1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
                torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) :=
              add_le_add hp_bd hm
          _ = _ := by ring
      have hpow : (2 : ℝ) ^ (-(i : ℝ) * β) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ) ≤
          (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
        refine (rpow_comm_shift_le (le_trans (le_max_right _ _) hi.1) hi.2).trans ?_
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
        nlinarith
      refine (mul_le_mul hdiff_bd hh_bd (norm_nonneg _) (by positivity)).trans ?_
      calc (C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * β) *
            (torusBesovNorm χ ϱ γ h * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ))
          = (C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) * Nfgh *
              ((2 : ℝ) ^ (-(i : ℝ) * β) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ)) := by
            dsimp [Nfgh]; ring
        _ ≤ (C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) * Nfgh *
              ((2 : ℝ) ^ (5 * α + 2 * |β| + |γ|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C_low1 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by dsimp [C_low1]; ring
        _ ≤ max C_low1 C_low2 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    · have hAB := norm_comm_block_diff_large hLP hα0 hα1 hCH hHolder hf hg (i := i) (by omega) z
      have hpow := rpow_comm_shift_le (a := α + β) (c := γ)
        (le_trans (le_max_right _ _) hi.1) hi.2
      refine (mul_le_mul hAB hh_bd (norm_nonneg _) (by positivity)).trans ?_
      calc (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
              56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
            torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * (2 : ℝ) ^ (-(i : ℝ) * (α + β)) *
            (torusBesovNorm χ ϱ γ h * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ))
          = (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
              56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) * Nfgh *
              ((2 : ℝ) ^ (-(i : ℝ) * (α + β)) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ)) := by
            dsimp [Nfgh]; ring
        _ ≤ (8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
              56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) * Nfgh *
              ((2 : ℝ) ^ (2 * |α + β| + |γ|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C_low2 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by dsimp [C_low2]; ring
        _ ≤ max C_low1 C_low2 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hitem).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcardI (by positivity)).trans_eq
    (by dsimp [C_low1, C_low2, Nfgh]; ring)

private lemma commF_freq_lt {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (f g h : TorusDistribution d)
    (j : ℕ) (k : Fin d → ℤ) (hk : mFourierCoeff (commF χ ϱ j f g h) k ≠ 0) :
    ‖torusFreqVec k‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + (3 : ℕ)) := by
  have hcf : commF χ ϱ j f g h = fun z ↦
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
          commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z) * torusLPBlock χ ϱ ((j : ℤ) - 1) h z := rfl
  rw [hcf, mFourierCoeff_finset_sum _
    (F := fun i z ↦ (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) z -
      commLowF χ ϱ i f z * torusLPBlock χ ϱ i g z) * torusLPBlock χ ϱ ((j : ℤ) - 1) h z)
    fun i _ ↦
      ((continuous_torusLPBlock χ ϱ i _).sub
        ((hasFiniteFourierSupport_commLowF hLP i f).1.mul
          (continuous_torusLPBlock χ ϱ i g))).mul
        (continuous_torusLPBlock χ ϱ ((j : ℤ) - 1) h)] at hk
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_Icc] at hi
  obtain ⟨k₁, k₂, hadd, hk₁, hk₂⟩ := exists_add_eq_of_mFourierCoeff_mul_ne_zero
    ((hasFiniteFourierSupport_torusLPBlock hLP i _).sub
      ((hasFiniteFourierSupport_commLowF hLP i f).mul
        (hasFiniteFourierSupport_torusLPBlock hLP i g)))
    (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) - 1) h) hne
  rw [mFourierCoeff_torusLPBlock hLP] at hk₂
  have h2 : ‖torusFreqVec k₂‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - 1) :=
    norm_le_of_lpSymbol_ne_zero hLP (by omega) fun h0 ↦ hk₂ (by simp [h0])
  have h1 : ‖torusFreqVec k₁‖ ≤ (17 / 6 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    have hsub_c : mFourierCoeff (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) -
        commLowF χ ϱ i f * torusLPBlock χ ϱ i g) k₁ =
        mFourierCoeff (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g)) k₁ -
        mFourierCoeff (commLowF χ ϱ i f * torusLPBlock χ ϱ i g) k₁ := by
      have hA := congr_arg (fun w : TorusDistribution d ↦ w.val k₁)
        (TorusDistribution.ofFun_add
          (f := torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g))
          (g := -(commLowF χ ϱ i f * torusLPBlock χ ϱ i g))
          ((continuous_torusLPBlock χ ϱ i _).integrable_of_hasCompactSupport (.of_compactSpace _))
          (((hasFiniteFourierSupport_commLowF hLP i f).1.mul
            (continuous_torusLPBlock χ ϱ i g)).neg.integrable_of_hasCompactSupport
            (.of_compactSpace _)))
      have hN := congr_arg (fun w : TorusDistribution d ↦ w.val k₁)
        (TorusDistribution.ofFun_smul (-1 : ℂ) (commLowF χ ϱ i f * torusLPBlock χ ϱ i g))
      simp only [TorusDistribution.ofFun_val, Submodule.coe_add, Pi.add_apply, neg_smul, one_smul,
        Submodule.coe_neg, Pi.neg_apply] at hA hN
      rw [sub_eq_add_neg, hA, hN, ← sub_eq_add_neg]
    change mFourierCoeff (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g) -
      commLowF χ ϱ i f * torusLPBlock χ ϱ i g) k₁ ≠ 0 at hk₁
    rw [hsub_c] at hk₁
    by_cases ha : mFourierCoeff (torusLPBlock χ ϱ i (torusParaproduct χ ϱ f g)) k₁ ≠ 0
    · rw [mFourierCoeff_torusLPBlock hLP] at ha
      have hb : ‖torusFreqVec k₁‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ i :=
        norm_le_of_lpSymbol_ne_zero hLP (by omega) fun h0 ↦ ha (by simp [h0])
      have hp : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j : ℤ) := zpow_le_zpow_right₀ one_le_two hi.2
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) by positivity]
    · push Not at ha
      have hb : mFourierCoeff (commLowF χ ϱ i f * torusLPBlock χ ϱ i g) k₁ ≠ 0 :=
        fun h0 ↦ hk₁ (by simp [ha, h0])
      obtain ⟨a₁, a₂, ha_add, ha₁, ha₂⟩ := exists_add_eq_of_mFourierCoeff_mul_ne_zero
        (hasFiniteFourierSupport_commLowF hLP i f)
        (hasFiniteFourierSupport_torusLPBlock hLP i g) hb
      have hlo_b : ‖torusFreqVec a₁‖ ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (j : ℤ) :=
        comm_freq_upper_of_sum hLP (fun ℓ hℓ ↦ by
          rw [Finset.mem_Icc] at hℓ
          have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((j : ℤ) - 4) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have h2m4 : (2 : ℝ) ^ ((j : ℤ) - 4) = (1 / 16 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
            rw [zpow_sub₀ two_ne_zero]; norm_num; ring
          exact ⟨hℓ.1, by linarith⟩) f ha₁
      rw [mFourierCoeff_torusLPBlock hLP] at ha₂
      have hg_b : ‖torusFreqVec a₂‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ i :=
        norm_le_of_lpSymbol_ne_zero hLP (by omega) fun h0 ↦ ha₂ (by simp [h0])
      have hp : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j : ℤ) := zpow_le_zpow_right₀ one_le_two hi.2
      have hv : torusFreqVec k₁ = torusFreqVec a₁ + torusFreqVec a₂ := by
        ext m; simp [ha_add, torusFreqVec_apply]
      have htri : ‖torusFreqVec k₁‖ ≤ ‖torusFreqVec a₁‖ + ‖torusFreqVec a₂‖ := by
        rw [hv]; exact norm_add_le _ _
      linarith
  have hv : torusFreqVec k = torusFreqVec k₁ + torusFreqVec k₂ := by
    ext m; simp [hadd, torusFreqVec_apply]
  have htri : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec k₂‖ := by
    rw [hv]; exact norm_add_le _ _
  have h2m1 : (2 : ℝ) ^ ((j : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have h2p3 : (2 : ℝ) ^ ((j : ℤ) + (3 : ℕ)) = 8 * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  rw [h2m1] at h2; rw [h2p3]
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) by positivity]

private lemma norm_midF_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α β γ : ℝ} (hα0 : 0 < α)
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : MemTorusBesovHolder χ ϱ γ h)
    (j : ℕ) (z : UnitAddTorus (Fin d)) :
    ‖midF χ ϱ j f g h z‖ ≤
      (30 * (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|)) *
        (torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h) *
        (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
  have hf0 := torusBesovNorm_nonneg χ ϱ α f; have hg0 := torusBesovNorm_nonneg χ ϱ β g
  have hh0 := torusBesovNorm_nonneg χ ϱ γ h
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  let I : Finset ℤ := Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)
  have hcardI : (I.card : ℝ) ≤ 3 := by
    exact_mod_cast (show I.card ≤ 3 by dsimp [I]; rw [Int.card_Icc]; omega)
  have hitem : ∀ i ∈ I,
      ‖commMidF χ ϱ i j f z * (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z)‖ ≤
        (10 * (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|) * Nfgh) *
          (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := fun i hi ↦ by
    simp only [I, Finset.mem_Icc] at hi; rw [norm_mul, norm_mul]
    have hcardL : ((Finset.Icc (max (-1 : ℤ) (i - 3)) ((j : ℤ) + 4)).card : ℝ) ≤ 10 := by
      exact_mod_cast (show (Finset.Icc (max (-1 : ℤ) (i - 3)) ((j : ℤ) + 4)).card ≤ 10 by
        rw [Int.card_Icc]; omega)
    have hfm : ‖commMidF χ ϱ i j f z‖ ≤
        10 * (2 : ℝ) ^ (5 * α) * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(j : ℝ) * α) := by
      rw [commMidF]
      have hl : ∀ ℓ ∈ Finset.Icc (max (-1 : ℤ) (i - 3)) ((j : ℤ) + 4),
          ‖torusLPBlock χ ϱ ℓ f z‖ ≤
            (2 : ℝ) ^ (5 * α) * torusBesovNorm χ ϱ α f * (2 : ℝ) ^ (-(j : ℝ) * α) := fun ℓ hℓ ↦ by
        rw [Finset.mem_Icc] at hℓ
        refine (hf.norm_torusLPBlock_le (by omega) z).trans ?_
        have hp : (2 : ℝ) ^ (-(ℓ : ℝ) * α) ≤ (2 : ℝ) ^ (5 * α) * (2 : ℝ) ^ (-(j : ℝ) * α) := by
          rw [← Real.rpow_add two_pos]
          have h1' : (j : ℝ) - 5 ≤ (ℓ : ℝ) := by exact_mod_cast (show (j : ℤ) - 5 ≤ ℓ by omega)
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
        exact (mul_le_mul_of_nonneg_left hp hf0).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hl).trans ?_)
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcardL (by positivity)).trans_eq (by ring)
    have hpow : (2 : ℝ) ^ (-(j : ℝ) * α) * ((2 : ℝ) ^ (-(i : ℝ) * β) *
          (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ)) ≤
        (2 : ℝ) ^ (2 * |β| + |γ|) * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
      refine (mul_le_mul_of_nonneg_left
        (rpow_comm_shift_le (a := β) (c := γ) (le_trans (le_max_right _ _) hi.1) hi.2)
        (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add two_pos]; congr 2; ring
    have hm1 := mul_le_mul hfm
      (mul_le_mul (hg.norm_torusLPBlock_le (by omega : -1 ≤ i) z)
        (hh.norm_torusLPBlock_le (by omega : -1 ≤ (j : ℤ) - 1) z) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
    have hpow_comb : (2 : ℝ) ^ (5 * α) * (2 : ℝ) ^ (2 * |β| + |γ|) =
        (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|) := by rw [← Real.rpow_add two_pos, add_assoc]
    refine (hm1.trans_eq (show _ = (10 * (2 : ℝ) ^ (5 * α) * Nfgh) *
        ((2 : ℝ) ^ (-(j : ℝ) * α) * ((2 : ℝ) ^ (-(i : ℝ) * β) *
          (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * γ))) by dsimp [Nfgh]; ring)).trans ?_
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by rw [← hpow_comb]; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hitem).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcardI (by positivity)).trans_eq (by dsimp [Nfgh]; ring)

private lemma midF_freq_lt {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) (f g h : TorusDistribution d)
    (j : ℕ) (k : Fin d → ℤ) (hk : mFourierCoeff (midF χ ϱ j f g h) k ≠ 0) :
    ‖torusFreqVec k‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℤ) + (7 : ℕ)) := by
  have hmf : midF χ ϱ j f g h = fun z ↦
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        commMidF χ ϱ i j f z * (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z) := rfl
  rw [hmf, mFourierCoeff_finset_sum _
    (F := fun i z ↦ commMidF χ ϱ i j f z *
      (torusLPBlock χ ϱ i g z * torusLPBlock χ ϱ ((j : ℤ) - 1) h z))
    fun i _ ↦
      (hasFiniteFourierSupport_commMidF hLP i j f).1.mul
        ((continuous_torusLPBlock χ ϱ i g).mul (continuous_torusLPBlock χ ϱ _ h))] at hk
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_Icc] at hi
  obtain ⟨k₁, k₂, hadd, hk₁, hk₂⟩ := exists_add_eq_of_mFourierCoeff_mul_ne_zero
    (hasFiniteFourierSupport_commMidF hLP i j f)
    ((hasFiniteFourierSupport_torusLPBlock hLP i g).mul
      (hasFiniteFourierSupport_torusLPBlock hLP ((j : ℤ) - 1) h)) hne
  have h1 : ‖torusFreqVec k₁‖ ≤ (128 / 3 : ℝ) * (2 : ℝ) ^ (j : ℤ) :=
    comm_freq_upper_of_sum hLP (fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      refine ⟨by omega, ?_⟩
      have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((j : ℤ) + 4) :=
        zpow_le_zpow_right₀ one_le_two hℓ.2
      have h2p4 : (2 : ℝ) ^ ((j : ℤ) + 4) = 16 * (2 : ℝ) ^ (j : ℤ) := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      linarith) f hk₁
  change mFourierCoeff (fun z ↦ torusLPBlock χ ϱ i g z *
    torusLPBlock χ ϱ ((j : ℤ) - 1) h z) k₂ ≠ 0 at hk₂
  rw [← torusBlockMulHat_eq_mFourierCoeff hLP] at hk₂
  have h20 := (norm_torusFreqVec_of_torusBlockMulHat_ne_zero hLP (by omega) (by omega) hk₂).1
  have hi_pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (j : ℤ) := zpow_le_zpow_right₀ one_le_two hi.2
  have h2m1 : (2 : ℝ) ^ ((j : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  have h2p7 : (2 : ℝ) ^ ((j : ℤ) + (7 : ℕ)) = 128 * (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_add₀ two_ne_zero]; norm_num; ring
  have hv : torusFreqVec k = torusFreqVec k₁ + torusFreqVec k₂ := by
    ext m; simp [hadd, torusFreqVec_apply]
  have htri : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec k₂‖ := by
    rw [hv]; exact norm_add_le _ _
  rw [h2m1] at h20; rw [h2p7]
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) by positivity]

private lemma norm_commHighTerm_le {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ} {α β γ : ℝ}
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : MemTorusBesovHolder χ ϱ γ h)
    (j n : ℕ) (z : UnitAddTorus (Fin d)) :
    ‖commHighTerm χ ϱ j n f g h z‖ ≤
      (3 * (2 : ℝ) ^ (2 * |β| + |γ|) *
        (torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h)) *
        (2 : ℝ) ^ (-(((j : ℤ) + 5 + (n : ℤ) : ℤ) : ℝ) * α) *
        (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
  have hf0 : 0 ≤ torusBesovNorm χ ϱ α f := torusBesovNorm_nonneg _ _ _ _
  dsimp only [commHighTerm]
  rw [norm_mul]
  refine (mul_le_mul (hf.norm_torusLPBlock_le (by omega) z)
    (norm_torusResShellFun_le hg hh j z) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private lemma mFourierCoeff_hiF_eq_tsum {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β γ : ℝ} (hα0 : 0 < α)
    {f g h : TorusDistribution d} (hf : MemTorusBesovHolder χ ϱ α f)
    (hg : MemTorusBesovHolder χ ϱ β g) (hh : MemTorusBesovHolder χ ϱ γ h)
    (j : ℕ) (k : Fin d → ℤ) :
    mFourierCoeff (hiF χ ϱ j f g h) k =
      ∑' n : ℕ, mFourierCoeff (commHighTerm χ ϱ j n f g h) k := by
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hpt : ∀ z : UnitAddTorus (Fin d),
      mFourier (-k) z • hiF χ ϱ j f g h z =
        ∑' n : ℕ, mFourier (-k) z • commHighTerm χ ϱ j n f g h z := fun z ↦ by
    simp only [hiF, commHighF, commHighTerm, smul_eq_mul, ← tsum_mul_right, ← tsum_mul_left]
  simp_rw [hpt]
  have hint : ∀ n : ℕ, Integrable (fun z : UnitAddTorus (Fin d) ↦
      mFourier (-k) z • commHighTerm χ ϱ j n f g h z) volume := fun n ↦
    ((mFourier (-k)).continuous.smul (hasFiniteFourierSupport_commHighTerm hLP j n f g h).1
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hns : Summable fun n : ℕ ↦
      ∫ z : UnitAddTorus (Fin d), ‖mFourier (-k) z • commHighTerm χ ϱ j n f g h z‖ := by
    have hdom : Summable fun n : ℕ ↦
        (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh * (2 : ℝ) ^ (-(((j : ℤ) + 5 : ℤ) : ℝ) * α) *
          (2 : ℝ) ^ (-(j : ℝ) * (β + γ))) * (2 : ℝ) ^ (-(n : ℝ) * α) :=
      (summable_two_rpow_neg_nat hα0).mul_left _
    refine hdom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    let c_n : ℝ := (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh *
      (2 : ℝ) ^ (-(((j : ℤ) + 5 : ℤ) : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * (β + γ))) *
      (2 : ℝ) ^ (-(n : ℝ) * α)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const c_n) (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
      (by rw [MeasureTheory.integral_const]; simp [c_n])
    dsimp only; rw [smul_eq_mul, norm_mul]
    have hmf : ‖mFourier (-k) z‖ = 1 := by
      obtain ⟨x, rfl⟩ := surjective_torusQuot z
      rw [mFourier_torusQuot, Circle.norm_coe]
    rw [hmf, one_mul]
    refine (norm_commHighTerm_le hf hg hh j n z).trans_eq ?_
    have hsplit : (2 : ℝ) ^ (-(((j : ℤ) + 5 + (n : ℤ) : ℤ) : ℝ) * α) =
        (2 : ℝ) ^ (-(((j : ℤ) + 5 : ℤ) : ℝ) * α) * (2 : ℝ) ^ (-(n : ℝ) * α) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    rw [hsplit]; dsimp [c_n, Nfgh]; ring
  rw [← integral_tsum_of_summable_integral_norm hint hns]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

private lemma hiF_mode_sum_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hβγ : β + γ < 0)
    (hαβγ : 0 < α + β + γ) {f g h : TorusDistribution d}
    (hf : MemTorusBesovHolder χ ϱ α f) (hg : MemTorusBesovHolder χ ϱ β g)
    (hh : MemTorusBesovHolder χ ϱ γ h) (k : Fin d → ℤ) :
    Summable (fun j : ℕ ↦ mFourierCoeff (hiF χ ϱ j f g h) k) ∧
    ‖∑' j : ℕ, mFourierCoeff (hiF χ ϱ j f g h) k‖ ≤
      3 * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) *
        (torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h)) *
        (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ)) := by
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  have hNfgh : 0 ≤ Nfgh := mul_nonneg
    (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _))
    (torusBesovNorm_nonneg _ _ _ _)
  have hinv_βγ : 0 < (1 - (2 : ℝ) ^ (β + γ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ))
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * ‖torusFreqVec k‖)
  have hhi_fin : ∀ j : ℕ, L ≤ j → mFourierCoeff (hiF χ ϱ j f g h) k = 0 := fun j hj ↦ by
    rw [mFourierCoeff_hiF_eq_tsum hLP hα0 hf hg hh j k,
      tsum_congr fun n ↦ commHighTerm_coeff_eq_zero_of_le hLP hL (by omega), tsum_zero]
  have hsum_j : Summable fun j : ℕ ↦ mFourierCoeff (hiF χ ϱ j f g h) k :=
    summable_of_ne_finset_zero (s := Finset.range L) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; exact hhi_fin j hj
  refine ⟨hsum_j, ?_⟩
  have hrew_sum : ∑' j : ℕ, mFourierCoeff (hiF χ ϱ j f g h) k =
      ∑ ℓ ∈ Finset.Icc 5 L, ∑ j ∈ Finset.range (ℓ - 4),
        mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k := by
    rw [tsum_eq_sum (s := Finset.range L) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; exact hhi_fin j hj]
    have hinner : ∀ j ∈ Finset.range L,
        mFourierCoeff (hiF χ ϱ j f g h) k =
          ∑ n ∈ Finset.range L, mFourierCoeff (commHighTerm χ ϱ j n f g h) k := fun j _ ↦ by
      rw [mFourierCoeff_hiF_eq_tsum hLP hα0 hf hg hh j k,
        tsum_eq_sum (s := Finset.range L) fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          exact commHighTerm_coeff_eq_zero_of_le hLP hL (by omega)]
    rw [Finset.sum_congr rfl hinner]
    exact sum_square_reindex le_rfl le_rfl fun j n hcond ↦
      commHighTerm_coeff_eq_zero_of_le hLP hL (by omega)
  rw [hrew_sum]
  classical
  let Aℓ : Finset ℕ := (Finset.Icc 5 L).filter fun ℓ ↦
    ∑ j ∈ Finset.range (ℓ - 4), mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k ≠ 0
  have hsum_Aℓ : (∑ ℓ ∈ Finset.Icc 5 L, ∑ j ∈ Finset.range (ℓ - 4),
      mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k) =
      ∑ ℓ ∈ Aℓ, ∑ j ∈ Finset.range (ℓ - 4),
        mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 5 L) (fun ℓ ↦
      ∑ j ∈ Finset.range (ℓ - 4), mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k ≠ 0)]
    have h0 : ∑ ℓ ∈ (Finset.Icc 5 L).filter (fun ℓ ↦ ¬ ∑ j ∈ Finset.range (ℓ - 4),
        mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k ≠ 0),
        ∑ j ∈ Finset.range (ℓ - 4), mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [Finset.mem_filter, not_not] at hℓ; exact hℓ.2
    rw [h0, add_zero]
  rw [hsum_Aℓ]
  have hcardA : (Aℓ.card : ℝ) ≤ 3 := by
    rcases Aℓ.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · set ℓ₀ := Aℓ.min' hne
      have hsub : Aℓ ⊆ Finset.Icc ℓ₀ (ℓ₀ + 2) := fun ℓ hℓ ↦ by
        rw [Finset.mem_Icc]
        refine ⟨Aℓ.min'_le ℓ hℓ, ?_⟩
        have hmem₀ : ℓ₀ ∈ Aℓ := Aℓ.min'_mem hne
        simp only [Aℓ, Finset.mem_filter, Finset.mem_Icc] at hmem₀ hℓ
        obtain ⟨j₀, hj₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem₀.2
        obtain ⟨j₁, hj₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hℓ.2
        rw [Finset.mem_range] at hj₀ hj₁
        have hhi₀ := (commHighTerm_freq_bounds hLP hne₀).2
        have hlo₁ := (commHighTerm_freq_bounds hLP hne₁).1
        have hℓ₀5 : 5 ≤ ℓ₀ := hmem₀.1.1
        have hℓ5 : 5 ≤ ℓ := hℓ.1.1
        have heq₀ : (j₀ : ℤ) + 5 + ((ℓ₀ - 5 - j₀ : ℕ) : ℤ) = (ℓ₀ : ℤ) := by omega
        have heq₁ : (j₁ : ℤ) + 5 + ((ℓ - 5 - j₁ : ℕ) : ℤ) = (ℓ : ℤ) := by omega
        rw [heq₀] at hhi₀; rw [heq₁] at hlo₁
        by_contra hgt; push Not at hgt
        have h8 : (8 : ℝ) * (2 : ℝ) ^ (ℓ₀ : ℤ) ≤ (2 : ℝ) ^ (ℓ : ℤ) := by
          have h3 : (8 : ℝ) * (2 : ℝ) ^ (ℓ₀ : ℤ) = (2 : ℝ) ^ ((ℓ₀ : ℤ) + 3) := by
            rw [zpow_add₀ two_ne_zero]; norm_num; ring
          rw [h3]; exact zpow_le_zpow_right₀ one_le_two (by omega)
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (ℓ₀ : ℤ) by positivity]
      have hc : Aℓ.card ≤ 3 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc
  have hℓ_bd : ∀ ℓ ∈ Aℓ,
      ‖∑ j ∈ Finset.range (ℓ - 4), mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k‖ ≤
        (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) *
          (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ)) := fun ℓ hℓ ↦ by
    simp only [Aℓ, Finset.mem_filter, Finset.mem_Icc] at hℓ
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ j ∈ Finset.range (ℓ - 4),
        ‖mFourierCoeff (commHighTerm χ ϱ j (ℓ - 5 - j) f g h) k‖ ≤
          ((3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (2 : ℝ) ^ (-(ℓ : ℝ) * α)) *
            (2 : ℝ) ^ ((j : ℝ) * (-(β + γ))) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      refine (norm_mFourierCoeff_le (by positivity)
        (norm_commHighTerm_le hf hg hh j (ℓ - 5 - j)) k).trans_eq ?_
      have hcast : (((j : ℤ) + 5 + ((ℓ - 5 - j : ℕ) : ℤ) : ℤ) : ℝ) = (ℓ : ℝ) := by
        have : (j : ℤ) + 5 + ((ℓ - 5 - j : ℕ) : ℤ) = (ℓ : ℤ) := by omega
        exact_mod_cast this
      have hpow_j : -(j : ℝ) * (β + γ) = (j : ℝ) * (-(β + γ)) := by ring
      rw [hcast, hpow_j]
    refine (Finset.sum_le_sum ht).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_range_two_rpow_pos_le hβγ hℓ.1.1)
      (by positivity)).trans ?_
    have hle1 : (2 : ℝ) ^ (-(ℓ : ℝ) * (α + β + γ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
        have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
        nlinarith)
    have hpow_eq : (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ))) =
        (2 : ℝ) ^ (5 * (β + γ)) * (2 : ℝ) ^ (-(ℓ : ℝ) * (α + β + γ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    calc (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (2 : ℝ) ^ (-(ℓ : ℝ) * α) *
          ((1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ))))
        = (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (1 - (2 : ℝ) ^ (β + γ))⁻¹ *
            ((2 : ℝ) ^ (-(ℓ : ℝ) * α) * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ)))) := by ring
      _ = (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (1 - (2 : ℝ) ^ (β + γ))⁻¹ *
            ((2 : ℝ) ^ (5 * (β + γ)) * (2 : ℝ) ^ (-(ℓ : ℝ) * (α + β + γ))) := by rw [hpow_eq]
      _ ≤ (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (1 - (2 : ℝ) ^ (β + γ))⁻¹ *
            ((2 : ℝ) ^ (5 * (β + γ)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (by positivity)) (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hℓ_bd).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcardA (by positivity)).trans_eq (by dsimp [Nfgh]; ring)

private lemma hiF_lpBlock_sum_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hβγ : β + γ < 0)
    (hαβγ : 0 < α + β + γ) {f g h : TorusDistribution d}
    (hf : MemTorusBesovHolder χ ϱ α f) (hg : MemTorusBesovHolder χ ϱ β g)
    (hh : MemTorusBesovHolder χ ϱ γ h) {q : ℤ} (hq : -1 ≤ q) (z : UnitAddTorus (Fin d)) :
    Summable (fun j : ℕ ↦ torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z) ∧
    ‖∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z‖ ≤
      (4 * lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|)) *
        (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ) + (α + β + γ))) *
        (torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h) *
        (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) := by
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  have hNfgh : 0 ≤ Nfgh := mul_nonneg
    (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _))
    (torusBesovNorm_nonneg _ _ _ _)
  have hinv_βγ : 0 < (1 - (2 : ℝ) ^ (β + γ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ))
  let Nq : ℕ := (q + 2).toNat + 1
  have hhi_blk_fin : ∀ j : ℕ, (q + 2).toNat < j →
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z = 0 := fun j hj ↦ by
    have hzero : torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) = 0 := by
      refine torusLPBlock_ofFun_eq_zero_of_freq q fun k hk ↦ ?_
      rw [mFourierCoeff_hiF_eq_tsum hLP hα0 hf hg hh j k]
      have hzn : ∀ n : ℕ, mFourierCoeff (commHighTerm χ ϱ j n f g h) k = 0 := fun n ↦ by
        by_contra hne
        have hlo := (commHighTerm_freq_bounds hLP hne).1
        set ℓ : ℤ := (j : ℤ) + 5 + (n : ℤ)
        have h2m3 : (2 : ℝ) ^ (ℓ - (3 : ℕ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ ℓ := by
          rw [zpow_sub₀ two_ne_zero]; norm_num; ring
        have hlt : (8 / 3 : ℝ) * (2 : ℝ) ^ (ℓ - (3 : ℕ)) < ‖torusFreqVec k‖ := by
          rw [h2m3]; linarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
        have hq_ge := sub_add_one_le_of_lpSymbol_ne_zero_of_lt_norm hLP hq hk hlt
        omega
      rw [tsum_congr hzn, tsum_zero]
    rw [hzero, Pi.zero_apply]
  have hhi_blk_sum : Summable fun j : ℕ ↦
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z :=
    summable_of_ne_finset_zero (s := Finset.range Nq) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; exact hhi_blk_fin j (by dsimp [Nq] at hj; omega)
  refine ⟨hhi_blk_sum, ?_⟩
  have hhi_jn_van : ∀ j n : ℕ,
      ((j : ℤ) + 5 + (n : ℤ) < q - 1 ∨ q + 2 < (j : ℤ) + 5 + (n : ℤ)) →
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (commHighTerm χ ϱ j n f g h)) z = 0 := by
    intro j n hcond
    have h0 : torusLPBlock χ ϱ q (TorusDistribution.ofFun (commHighTerm χ ϱ j n f g h)) = 0 := by
      refine torusLPBlock_ofFun_eq_zero_of_freq q fun k hk ↦ ?_
      by_contra hne
      have hfb := commHighTerm_freq_bounds hLP hne
      set ℓ : ℤ := (j : ℤ) + 5 + (n : ℤ)
      have h2p2 : (2 : ℝ) ^ (ℓ + (2 : ℕ)) = 4 * (2 : ℝ) ^ ℓ := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      have h2m3 : (2 : ℝ) ^ (ℓ - (3 : ℕ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ ℓ := by
        rw [zpow_sub₀ two_ne_zero]; norm_num; ring
      have hup : q ≤ ℓ + 1 := by
        have hlt : ‖torusFreqVec k‖ < (3 / 4 : ℝ) * (2 : ℝ) ^ (ℓ + (2 : ℕ)) := by
          rw [h2p2]; linarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
        have := le_of_lpSymbol_ne_zero_of_norm_lt hLP hq (by omega) hk hlt
        omega
      have hlo : ℓ ≤ q + 2 := by
        have hlt : (8 / 3 : ℝ) * (2 : ℝ) ^ (ℓ - (3 : ℕ)) < ‖torusFreqVec k‖ := by
          rw [h2m3]; linarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
        have := sub_add_one_le_of_lpSymbol_ne_zero_of_lt_norm hLP hq hk hlt
        omega
      omega
    rw [h0, Pi.zero_apply]
  have hhi_expand : ∀ j : ℕ,
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z =
        ∑ n ∈ Finset.range Nq,
          torusLPBlock χ ϱ q (TorusDistribution.ofFun (commHighTerm χ ϱ j n f g h)) z := by
    intro j
    have hts := (hasSum_torusLPBlock_of_modewise (χ := χ) (ϱ := ϱ)
      (T := fun n ↦ TorusDistribution.ofFun (commHighTerm χ ϱ j n f g h))
      (w := TorusDistribution.ofFun (hiF χ ϱ j f g h))
      (fun k ↦ by
        rw [TorusDistribution.ofFun_val, mFourierCoeff_hiF_eq_tsum hLP hα0 hf hg hh j k]
        simp only [TorusDistribution.ofFun_val]
        obtain ⟨L, hL⟩ := exists_nat_gt (2 * ‖torusFreqVec k‖)
        exact (summable_of_ne_finset_zero (s := Finset.range L) fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          exact commHighTerm_coeff_eq_zero_of_le hLP hL (by omega)).hasSum) q z).tsum_eq
    rw [← hts]
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    exact hhi_jn_van j n (Or.inr (by dsimp [Nq] at hn; omega))
  have htsum_hi : (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z) =
      ∑ ℓ ∈ Finset.Icc (max 5 (q - 1).toNat) (q + 2).toNat,
        ∑ j ∈ Finset.range (ℓ - 4),
          torusLPBlock χ ϱ q (TorusDistribution.ofFun
            (commHighTerm χ ϱ j (ℓ - 5 - j) f g h)) z := by
    rw [tsum_eq_sum (s := Finset.range Nq) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; exact hhi_blk_fin j (by dsimp [Nq] at hj; omega)]
    simp_rw [hhi_expand]
    exact sum_square_reindex (by dsimp [Nq]; omega) (le_max_left 5 _) fun j n hcond ↦
      hhi_jn_van j n (by rcases hcond with h1 | h2 <;> [left; right] <;> omega)
  rw [htsum_hi]
  let Lq : Finset ℕ := Finset.Icc (max 5 (q - 1).toNat) (q + 2).toNat
  have hcardLq : (Lq.card : ℝ) ≤ 4 := by
    have hc : Lq.card ≤ 4 := by dsimp [Lq]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hℓ_bd : ∀ ℓ ∈ Lq,
      ‖∑ j ∈ Finset.range (ℓ - 4),
        torusLPBlock χ ϱ q (TorusDistribution.ofFun (commHighTerm χ ϱ j (ℓ - 5 - j) f g h)) z‖ ≤
        (lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|)) *
          (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ) + (α + β + γ)) * Nfgh) *
          (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) := fun ℓ hℓ ↦ by
    simp only [Lq, Finset.mem_Icc, max_le_iff] at hℓ
    refine (norm_sum_le _ _).trans ?_
    have hj_bd : ∀ j ∈ Finset.range (ℓ - 4),
        ‖torusLPBlock χ ϱ q (TorusDistribution.ofFun
            (commHighTerm χ ϱ j (ℓ - 5 - j) f g h)) z‖ ≤
          (lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) *
            (2 : ℝ) ^ (-(ℓ : ℝ) * α)) * (2 : ℝ) ^ ((j : ℝ) * (-(β + γ))) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      refine (norm_torusLPBlock_ofFun_le hLP hq
        (hasFiniteFourierSupport_commHighTerm hLP _ _ f g h)
        (by positivity) (norm_commHighTerm_le hf hg hh j (ℓ - 5 - j)) z).trans_eq ?_
      have hcast : (((j : ℤ) + 5 + ((ℓ - 5 - j : ℕ) : ℤ) : ℤ) : ℝ) = (ℓ : ℝ) := by
        have : (j : ℤ) + 5 + ((ℓ - 5 - j : ℕ) : ℤ) = (ℓ : ℤ) := by omega
        exact_mod_cast this
      have hpow_j : -(j : ℝ) * (β + γ) = (j : ℝ) * (-(β + γ)) := by ring
      rw [hcast, hpow_j]; dsimp [Nfgh]; ring
    refine (Finset.sum_le_sum hj_bd).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_range_two_rpow_pos_le hβγ hℓ.1.1)
      (by positivity)).trans ?_
    have hℓq : (q : ℝ) - 1 ≤ (ℓ : ℝ) := by exact_mod_cast (show q - 1 ≤ (ℓ : ℤ) by omega)
    have hpow_le : (2 : ℝ) ^ (-(ℓ : ℝ) * α) * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ))) ≤
        (2 : ℝ) ^ (5 * (β + γ) + (α + β + γ)) * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith
    calc lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) * (2 : ℝ) ^ (-(ℓ : ℝ) * α) *
          ((1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ))))
        = lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) *
            (1 - (2 : ℝ) ^ (β + γ))⁻¹ *
            ((2 : ℝ) ^ (-(ℓ : ℝ) * α) * (2 : ℝ) ^ (((ℓ : ℝ) - 5) * (-(β + γ)))) := by ring
      _ ≤ lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) *
            (1 - (2 : ℝ) ^ (β + γ))⁻¹ *
            ((2 : ℝ) ^ (5 * (β + γ) + (α + β + γ)) * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hℓ_bd).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcardLq (by positivity)).trans_eq (by dsimp [Nfgh]; ring)

/-- **Conjunct 4**: Gubinelli–Imkeller–Perkowski paracontrolled commutator theorem
($0 < \alpha < 1$, $\beta + \gamma < 0$, $\alpha + \beta + \gamma > 0$). -/
theorem torusCommutator_bound {χ ϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLP : IsDyadicLPPartition d χ ϱ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hαβγ : 0 < α + β + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g h : TorusDistribution d,
      MemTorusBesovHolder χ ϱ α f → MemTorusBesovHolder χ ϱ β g → MemTorusBesovHolder χ ϱ γ h →
        HasTorusCommutator χ ϱ f g h (torusCommutator χ ϱ f g h) ∧
        MemTorusBesovHolder χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ∧
        torusBesovNorm χ ϱ (α + β + γ) (torusCommutator χ ϱ f g h) ≤
          C * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h := by
  obtain ⟨C_H, hCH, hHolder⟩ := exists_holder_bound_sum_torusLPBlock hLP hα0 hα1
  obtain ⟨C_p, hCp, hPara⟩ := torusParaproduct_bound_pos hLP hα0 (β := β)
  have hLPpos : 0 < lpKernelL1Bound hLP := lpKernelL1Bound_pos hLP
  have hMompos : 0 < lpKernelMomentBound hLP α := lpKernelMomentBound_pos hLP α
  have hinv_α : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0)))
  have hinv_αβγ : 0 < (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβγ)))
  have hinv_βγ : 0 < (1 - (2 : ℝ) ^ (β + γ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ))
  let C_comm0 : ℝ := 3 * max
    ((C_p + (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ α) * (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|))
    ((8 * C_H * lpKernelMomentBound hLP α * (2 : ℝ) ^ (5 * |β|) +
      56 * lpKernelL1Bound hLP * (2 : ℝ) ^ (3 * α + 5 * |β|)) *
      (2 : ℝ) ^ (2 * |α + β| + |γ|))
  let C_mid0 : ℝ := 30 * (2 : ℝ) ^ (5 * α + 2 * |β| + |γ|)
  let C_comm : ℝ := lpKernelL1Bound hLP * C_comm0 * (2 : ℝ) ^ (2 * (α + β + γ)) *
    (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹
  let C_mid : ℝ := lpKernelL1Bound hLP * C_mid0 * (2 : ℝ) ^ (6 * (α + β + γ)) *
    (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹
  let C_hi : ℝ := 4 * lpKernelL1Bound hLP * (3 * (2 : ℝ) ^ (2 * |β| + |γ|)) *
    (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ) + (α + β + γ))
  refine ⟨C_comm + C_mid + C_hi, by positivity, fun f g h hf hg hh ↦ ?_⟩
  let Nfgh : ℝ := torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h
  have hNfgh : 0 ≤ Nfgh := mul_nonneg
    (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _))
    (torusBesovNorm_nonneg _ _ _ _)
  have hcommF_bd : ∀ j z, ‖commF χ ϱ j f g h z‖ ≤
      C_comm0 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) :=
    norm_commF_le hLP hα0 hα1 hCH hCp hHolder hPara hf hg hh
  have hmidF_bd : ∀ j z, ‖midF χ ϱ j f g h z‖ ≤
      C_mid0 * Nfgh * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) :=
    norm_midF_le hα0 hf hg hh
  have hcomm_mode_sum : ∀ k : Fin d → ℤ,
      Summable (fun j : ℕ ↦ mFourierCoeff (commF χ ϱ j f g h) k) :=
    fun k ↦ summable_of_norm_le_two_rpow_neg hαβγ fun j ↦
      norm_mFourierCoeff_le (by positivity) (hcommF_bd j) k
  have hmid_mode_sum : ∀ k : Fin d → ℤ,
      Summable (fun j : ℕ ↦ mFourierCoeff (midF χ ϱ j f g h) k) :=
    fun k ↦ summable_of_norm_le_two_rpow_neg hαβγ fun j ↦
      norm_mFourierCoeff_le (by positivity) (hmidF_bd j) k
  have hhi_mode_sum_bd := hiF_mode_sum_bound hLP hα0 hβγ hαβγ hf hg hh
  have hshell_mode_sum : ∀ k : Fin d → ℤ,
      Summable (fun j : ℕ ↦ (torusCommutatorShell χ ϱ j f g h).val k) := fun k ↦ by
    have heq : (fun j : ℕ ↦ (torusCommutatorShell χ ϱ j f g h).val k) =
        fun j : ℕ ↦ mFourierCoeff (commF χ ϱ j f g h) k -
          mFourierCoeff (midF χ ϱ j f g h) k -
          mFourierCoeff (hiF χ ϱ j f g h) k := funext fun j ↦ by
      rw [torusCommutatorShell_decomp hLP hα0 hf j]; simp [TorusDistribution.ofFun_val]
    rw [heq]
    exact ((hcomm_mode_sum k).sub (hmid_mode_sum k)).sub (hhi_mode_sum_bd k).1
  let seq : (Fin d → ℤ) → ℂ := fun k ↦ ∑' j : ℕ, (torusCommutatorShell χ ϱ j f g h).val k
  have htemp : IsTemperateFourierSeq seq := by
    let B_tot : ℝ := C_comm0 * Nfgh * (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹ +
      C_mid0 * Nfgh * (1 - (2 : ℝ) ^ (-(α + β + γ)))⁻¹ +
      3 * (3 * (2 : ℝ) ^ (2 * |β| + |γ|) * Nfgh) *
        (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (5 * (β + γ))
    refine isTemperateFourierSeq_of_bounded (C := B_tot) (by positivity) fun k ↦ ?_
    have heq : seq k = (∑' j : ℕ, mFourierCoeff (commF χ ϱ j f g h) k) -
        (∑' j : ℕ, mFourierCoeff (midF χ ϱ j f g h) k) -
        (∑' j : ℕ, mFourierCoeff (hiF χ ϱ j f g h) k) := by
      dsimp [seq]
      have hfn : (fun j : ℕ ↦ (torusCommutatorShell χ ϱ j f g h).val k) =
          fun j : ℕ ↦ mFourierCoeff (commF χ ϱ j f g h) k -
            mFourierCoeff (midF χ ϱ j f g h) k -
            mFourierCoeff (hiF χ ϱ j f g h) k := funext fun j ↦ by
        rw [torusCommutatorShell_decomp hLP hα0 hf j]; simp [TorusDistribution.ofFun_val]
      rw [hfn, Summable.tsum_sub ((hcomm_mode_sum k).sub (hmid_mode_sum k)) (hhi_mode_sum_bd k).1,
        Summable.tsum_sub (hcomm_mode_sum k) (hmid_mode_sum k)]
    rw [heq]
    have h1 := norm_tsum_le_of_norm_le_two_rpow_neg hαβγ (by positivity)
      (fun j ↦ norm_mFourierCoeff_le (by positivity) (hcommF_bd j) k)
    have h2 := norm_tsum_le_of_norm_le_two_rpow_neg hαβγ (by positivity)
      (fun j ↦ norm_mFourierCoeff_le (by positivity) (hmidF_bd j) k)
    have h3 := (hhi_mode_sum_bd k).2
    have htri := (norm_sub_le
      ((∑' j : ℕ, mFourierCoeff (commF χ ϱ j f g h) k) -
        (∑' j : ℕ, mFourierCoeff (midF χ ϱ j f g h) k))
      (∑' j : ℕ, mFourierCoeff (hiF χ ϱ j f g h) k)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    dsimp [B_tot]; linarith
  let w : TorusDistribution d := torusDistOfFourierSeq seq
  have hw_val : ∀ k : Fin d → ℤ, w.val k = seq k :=
    congr_fun (torusDistOfFourierSeq_val_of_temperate htemp)
  have hhas : HasTorusCommutator χ ϱ f g h w := fun k ↦ by
    rw [hw_val k]; exact (hshell_mode_sum k).hasSum
  have hweq : w = torusCommutator χ ϱ f g h := hhas.eq_torusCommutator
  rw [← hweq]
  have hCtot_nn : 0 ≤ (C_comm + C_mid + C_hi) * torusBesovNorm χ ϱ α f *
      torusBesovNorm χ ϱ β g * torusBesovNorm χ ϱ γ h :=
    (mul_nonneg (by positivity : 0 ≤ C_comm + C_mid + C_hi) hNfgh).trans_eq (by dsimp [Nfgh]; ring)
  refine ⟨hhas, memTorusBesovHolder_and_norm_le_of_bound hCtot_nn fun q hq z ↦ ?_⟩
  have hblk_has := hasSum_torusLPBlock_of_modewise (χ := χ) (ϱ := ϱ)
    (T := fun j ↦ torusCommutatorShell χ ϱ j f g h) (w := w) hhas q z
  have hcomm_blk_sum : Summable fun j : ℕ ↦
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (commF χ ϱ j f g h)) z :=
    summable_of_norm_le_two_rpow_neg hαβγ (M := lpKernelL1Bound hLP * C_comm0 * Nfgh) fun j ↦
      (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_commF hLP j f g h)
        (by positivity) (hcommF_bd j) z).trans_eq (by ring)
  have hmid_blk_sum : Summable fun j : ℕ ↦
      torusLPBlock χ ϱ q (TorusDistribution.ofFun (midF χ ϱ j f g h)) z :=
    summable_of_norm_le_two_rpow_neg hαβγ (M := lpKernelL1Bound hLP * C_mid0 * Nfgh) fun j ↦
      (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_midF hLP j f g h)
        (by positivity) (hmidF_bd j) z).trans_eq (by ring)
  have hhi_res := hiF_lpBlock_sum_bound hLP hα0 hβγ hαβγ hf hg hh hq z
  have hblk_split : torusLPBlock χ ϱ q w z =
      (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (commF χ ϱ j f g h)) z) -
      (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (midF χ ϱ j f g h)) z) -
      (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z) := by
    rw [← hblk_has.tsum_eq]
    have hfn : (fun j : ℕ ↦ torusLPBlock χ ϱ q (torusCommutatorShell χ ϱ j f g h) z) =
        fun j : ℕ ↦ torusLPBlock χ ϱ q (TorusDistribution.ofFun (commF χ ϱ j f g h)) z -
          torusLPBlock χ ϱ q (TorusDistribution.ofFun (midF χ ϱ j f g h)) z -
          torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z := funext fun j ↦ by
      rw [torusCommutatorShell_decomp hLP hα0 hf j, torusLPBlock_sub, torusLPBlock_sub]; rfl
    rw [hfn, Summable.tsum_sub (hcomm_blk_sum.sub hmid_blk_sum) hhi_res.1,
      Summable.tsum_sub hcomm_blk_sum hmid_blk_sum]
  rw [hblk_split]
  have hB1 : ‖∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (commF χ ϱ j f g h)) z‖ ≤
      C_comm * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) :=
    (norm_tsum_of_vanish_lt_sub (q := q) (K := 2) hαβγ (M := lpKernelL1Bound hLP * C_comm0 * Nfgh)
      (by positivity)
      (fun j hj ↦ by
        rw [torusLPBlock_ofFun_eq_zero_of_freq q fun k hk ↦ by
          by_contra hne
          have hle := le_of_lpSymbol_ne_zero_of_norm_lt hLP hq (by omega) hk
            (commF_freq_lt hLP f g h j k hne)
          omega, Pi.zero_apply])
      (fun j ↦ (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_commF hLP j f g h)
        (by positivity) (hcommF_bd j) z).trans_eq (by ring))).trans_eq (by dsimp [C_comm]; ring)
  have hB2 : ‖∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (midF χ ϱ j f g h)) z‖ ≤
      C_mid * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) :=
    (norm_tsum_of_vanish_lt_sub (q := q) (K := 6) hαβγ (M := lpKernelL1Bound hLP * C_mid0 * Nfgh)
      (by positivity)
      (fun j hj ↦ by
        rw [torusLPBlock_ofFun_eq_zero_of_freq q fun k hk ↦ by
          by_contra hne
          have hle := le_of_lpSymbol_ne_zero_of_norm_lt hLP hq (by omega) hk
            (midF_freq_lt hLP f g h j k hne)
          omega, Pi.zero_apply])
      (fun j ↦ (norm_torusLPBlock_ofFun_le hLP hq (hasFiniteFourierSupport_midF hLP j f g h)
        (by positivity) (hmidF_bd j) z).trans_eq (by ring))).trans_eq (by dsimp [C_mid]; ring)
  have hB3 : ‖∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z‖ ≤
      C_hi * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) := hhi_res.2
  have htri := (norm_sub_le
    ((∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (commF χ ϱ j f g h)) z) -
      (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (midF χ ϱ j f g h)) z))
    (∑' j : ℕ, torusLPBlock χ ϱ q (TorusDistribution.ofFun (hiF χ ϱ j f g h)) z)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  have htot : (C_comm + C_mid + C_hi) * torusBesovNorm χ ϱ α f * torusBesovNorm χ ϱ β g *
      torusBesovNorm χ ϱ γ h * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) =
      C_comm * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) +
      C_mid * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) +
      C_hi * Nfgh * (2 : ℝ) ^ (-(q : ℝ) * (α + β + γ)) := by dsimp [Nfgh]; ring
  linarith

end CommutatorEstimate

end ProbabilityTheory
