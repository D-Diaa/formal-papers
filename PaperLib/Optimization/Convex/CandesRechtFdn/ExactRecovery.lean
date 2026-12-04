module

public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate
public import PaperLib.Optimization.Convex.CandesRechtFdn.SamplingConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Optimization.Conic.MatrixCompletion.TangentOperators
import PaperLib.Optimization.Convex.CandesRechtFdn.RowColConcentration

/-!
# Exact Matrix Completion under Subspace Incoherence via Nuclear Norm Minimization

This module proves the Candès–Recht–Chen exact matrix completion theorem unconditionally under
standard Lean axioms, requiring only the subspace incoherence condition `(A0)` on the column and
row spaces of `M` (without any joint coherence hypothesis `(A1)`), for both uniform fixed-size
entry sampling and independent Bernoulli entry sampling.

## Main declarations

* `bernoulliProb_ge_mul_uniformSampleMeasure_real`: monotone Bernoulli-to-uniform mask coupling.
* `bernoulliProb_card_le_half_mean_le`: Chernoff lower tail for Bernoulli(`p`) support size.
* `candes_recht_exact_recovery_log_sq`: unconditional exact recovery at `C μ₀ n r (log n)²`.
* `candes_recht_exact_recovery_rpow`: `n^{6/5} r log n` and `n^{5/4} r log n` recovery corollaries.
* `candes_recht_exact_recovery_matrixIncoherence`: intrinsic `matrixIncoherence` recovery form.
* `candes_recht_exact_recovery_bernoulli`: Bernoulli(`p`) exact recovery at `C μ₀ n r (log n)²`.
* `candes_recht_exact_recovery_bernoulli_rpow`: Bernoulli(`p`) recovery at `C μ₀ n^{6/5} r log n`.

## References

* E. J. Candès and B. Recht, "Exact matrix completion via convex optimization," *Found. Comput.
  Math.* **9** (2009), no. 6, 717–772.
* D. Gross, "Recovering low-rank matrices from few coefficients in any basis," *IEEE Trans.
  Inform. Theory* **57** (2011), no. 3, 1548–1566.
* B. Recht, "A simpler approach to matrix completion," *J. Mach. Learn. Res.* **12** (2011),
  3413–3430.
* Y. Chen, "Incoherence-optimal matrix completion," *IEEE Trans. Inform. Theory* **61** (2015),
  no. 5, 2909–2923.
-/

public section

namespace PaperLib.Optimization.Convex.CandesRechtFdn.ExactRecovery

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators ENNReal
open PaperLib.Optimization.Convex.CandesRechtFdn.DualCertificate
open PaperLib.Optimization.Convex.CandesRechtFdn.SamplingConcentration
open PaperLib.Optimization.Convex.CandesRechtFdn.RowColConcentration
open PaperLib.MatrixCompletion

/-! ### 1. Monotone Bernoulli-to-Uniform Coupling and Binomial Lower Tail -/

private lemma bernoulliWeight_eq_prod {I J : Type*} [Fintype I] [Fintype J] (p : ℝ)
    (ω : MaskSpace I J) : bernoulliWeight p ω = ∏ e : I × J, if ω e then p else 1 - p := rfl

private lemma bernoulliExpect_eq_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (p : ℝ) (f : MaskSpace I J → ℝ) :
    bernoulliExpect p f = ∑ ω : MaskSpace I J, bernoulliWeight p ω * f ω := rfl

private lemma bernoulliProb_eq_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (p : ℝ) (E : Set (MaskSpace I J)) [DecidablePred (· ∈ E)] :
    bernoulliProb p E = ∑ ω : MaskSpace I J, bernoulliWeight p ω * if ω ∈ E then 1 else 0 := by
  have h : bernoulliProb p E = ∑ ω : MaskSpace I J,
      bernoulliWeight p ω * (@ite _ (ω ∈ E) (Classical.propDecidable _) (1 : ℝ) 0) := rfl
  rw [h]; exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω]

private lemma uniformSampleMeasure_real_eq_card_div {n₁ n₂ k : ℕ}
    (E : Finset (Fin n₁ × Fin n₂) → Prop) [DecidablePred E] :
    (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} =
      (((Finset.univ.powersetCard k).filter E).card : ℝ) / (((n₁ * n₂).choose k : ℕ) : ℝ) := by
  let S : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.powersetCard k
  let T : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.filter E
  have hmeas : Matrix.uniformSampleMeasure n₁ n₂ k {Ω | E Ω} =
      ((S ∩ T).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
    rw [Matrix.uniformSampleMeasure_def, ← Matrix.coe_powersetCard_univ_eq_uniformSampleSet,
      ← show (T : Set (Finset (Fin n₁ × Fin n₂))) = {Ω | E Ω} by ext Ω; simp [T]]
    exact ProbabilityTheory.uniformOn_apply_finset (s := S) (t := T)
  rw [Measure.real, hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    show S.card = (n₁ * n₂).choose k by simp [S, Finset.card_powersetCard],
    show S ∩ T = S.filter E by ext Ω; simp [S, T]]

private lemma card_superset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset α} {k m : ℕ} (hA : A.card = k) (hkm : k ≤ m) :
    ((Finset.univ.powersetCard m).filter (fun B : Finset α ↦ A ⊆ B)).card =
      (Fintype.card α - k).choose (m - k) := by
  rw [show ((Finset.univ.powersetCard m).filter (fun B : Finset α ↦ A ⊆ B)).card =
      ((Finset.univ \ A).powersetCard (m - k)).card by
    refine Finset.card_bij (fun B _ ↦ B \ A) (fun B hB ↦ ?_) (fun B₁ h₁ B₂ h₂ heq ↦ ?_)
      (fun C hC ↦ ?_)
    · rcases Finset.mem_filter.mp hB with ⟨hpow, hsub⟩
      rw [Finset.mem_powersetCard] at hpow ⊢
      exact ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩,
        by rw [Finset.card_sdiff_of_subset hsub, hpow.2, hA]⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2, heq,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2]
    · rcases Finset.mem_powersetCard.mp hC with ⟨hsub, hcard⟩
      have hdisj : Disjoint A C :=
        Finset.disjoint_left.mpr fun x hxA hxC ↦ (Finset.mem_sdiff.mp (hsub hxC)).2 hxA
      refine ⟨A ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint hdisj, hA, hcard]; omega⟩,
        Finset.subset_union_left⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
        fun hx ↦ ⟨Or.inr hx, fun hxA ↦ Finset.disjoint_left.mp hdisj hxA hx⟩⟩,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, hA]

private lemma card_subset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    {B : Finset α} {k m : ℕ} (hB : B.card = m) :
    ((Finset.univ.powersetCard k).filter (fun A : Finset α ↦ A ⊆ B)).card = m.choose k := by
  rw [show (Finset.univ.powersetCard k).filter (fun A : Finset α ↦ A ⊆ B) = B.powersetCard k by
    ext A; simp [Finset.mem_powersetCard, and_comm], Finset.card_powersetCard, hB]

private lemma uniformSampleMeasure_real_mono_card {n₁ n₂ k m : ℕ}
    (hk : k ≤ n₁ * n₂) (hkm : k ≤ m) (hm : m ≤ n₁ * n₂) {E : Finset (Fin n₁ × Fin n₂) → Prop}
    (hmono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → E Ω₁ → E Ω₂) :
    (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} ≤
      (Matrix.uniformSampleMeasure n₁ n₂ m).real {Ω | E Ω} := by
  classical
  rw [uniformSampleMeasure_real_eq_card_div, uniformSampleMeasure_real_eq_card_div]
  let Sk := Finset.univ.powersetCard k (α := Fin n₁ × Fin n₂)
  let Sm := Finset.univ.powersetCard m (α := Fin n₁ × Fin n₂)
  have hpair_le : (Sk.filter E).card * (n₁ * n₂ - k).choose (m - k) ≤
      (Sm.filter E).card * m.choose k := by
    let P := ((Sk.filter E) ×ˢ (Sm.filter E)).filter fun q ↦ q.1 ⊆ q.2
    have h1 : (Sk.filter E).card * (n₁ * n₂ - k).choose (m - k) = P.card := by
      rw [show P.card = ∑ A ∈ Sk.filter E, ((Sm.filter E).filter fun B ↦ A ⊆ B).card by
        dsimp [P]; rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm,
        ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [show (Sm.filter E).filter (fun B ↦ A ⊆ B) = Sm.filter (fun B ↦ A ⊆ B) by
          ext B; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hBm, _⟩, hsub⟩ ↦ ⟨hBm, hsub⟩, fun ⟨hBm, hsub⟩ ↦
            ⟨⟨hBm, hmono A B hsub (Finset.mem_filter.mp hA).2⟩, hsub⟩⟩,
        card_superset_powersetCard (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2 hkm]
      simp [Fintype.card_prod]
    have h2 : P.card ≤ (Sm.filter E).card * m.choose k := by
      rw [show P.card = ∑ B ∈ Sm.filter E, ((Sk.filter E).filter fun A ↦ A ⊆ B).card by
        dsimp [P]; rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm]
      calc ∑ B ∈ Sm.filter E, ((Sk.filter E).filter fun A ↦ A ⊆ B).card
          ≤ ∑ B ∈ Sm.filter E, (Sk.filter fun A ↦ A ⊆ B).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_card fun A hA ↦ by
              simp only [Finset.mem_filter] at hA ⊢; exact ⟨hA.1.1, hA.2⟩
        _ = ∑ _B ∈ Sm.filter E, m.choose k := Finset.sum_congr rfl fun B hB ↦
            card_subset_powersetCard (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
        _ = (Sm.filter E).card * m.choose k := by rw [Finset.sum_const, smul_eq_mul]
    exact h1.trans_le h2
  have htot : (n₁ * n₂).choose k * (n₁ * n₂ - k).choose (m - k) =
      (n₁ * n₂).choose m * m.choose k := by
    let Q := (Sk ×ˢ Sm).filter fun q ↦ q.1 ⊆ q.2
    have h1 : Q.card = (n₁ * n₂).choose k * (n₁ * n₂ - k).choose (m - k) := by
      dsimp [Q]; rw [Finset.card_filter, Finset.sum_product]
      have hsum : ∑ A ∈ Sk, ∑ B ∈ Sm, (if A ⊆ B then 1 else 0) =
          ∑ _A ∈ Sk, (n₁ * n₂ - k).choose (m - k) := Finset.sum_congr rfl fun A hA ↦ by
        rw [← Finset.card_filter, card_superset_powersetCard (Finset.mem_powersetCard.mp hA).2 hkm]
        simp [Fintype.card_prod]
      rw [hsum, Finset.sum_const, smul_eq_mul]; simp [Sk, Finset.card_powersetCard]
    have h2 : Q.card = (n₁ * n₂).choose m * m.choose k := by
      dsimp [Q]; rw [Finset.card_filter, Finset.sum_product_right]
      have hsum : ∑ B ∈ Sm, ∑ A ∈ Sk, (if A ⊆ B then 1 else 0) = ∑ _B ∈ Sm, m.choose k :=
        Finset.sum_congr rfl fun B hB ↦ by
          rw [← Finset.card_filter, card_subset_powersetCard (Finset.mem_powersetCard.mp hB).2]
      rw [hsum, Finset.sum_const, smul_eq_mul]; simp [Sm, Finset.card_powersetCard]
    exact h1.symm.trans h2
  have hck_pos : (0 : ℝ) < ((n₁ * n₂).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hcm_pos : (0 : ℝ) < ((n₁ * n₂).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hdiff_pos : (0 : ℝ) < ((n₁ * n₂ - k).choose (m - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hck_pos hcm_pos]
  have hpair_r : (((Sk.filter E).card : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) ≤
      (((Sm.filter E).card : ℝ) * (m.choose k : ℝ)) := by exact_mod_cast hpair_le
  have htot_r : (((n₁ * n₂).choose k : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) =
      (((n₁ * n₂).choose m : ℝ) * (m.choose k : ℝ)) := by exact_mod_cast htot
  exact le_of_mul_le_mul_right (by nlinarith) hdiff_pos

private lemma bernoulliWeight_eq_pow {n₁ n₂ : ℕ} (p : ℝ) (ω : MaskSpace (Fin n₁) (Fin n₂)) :
    bernoulliWeight p ω = p ^ (Finset.univ.filter fun e ↦ ω e = true).card *
      (1 - p) ^ (n₁ * n₂ - (Finset.univ.filter fun e ↦ ω e = true).card) := by
  have hcompl : (Finset.univ.filter fun e ↦ ¬ ω e = true).card =
      n₁ * n₂ - (Finset.univ.filter fun e ↦ ω e = true).card := by
    have hcard := Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter_not Finset.univ Finset.univ
        (fun e : Fin n₁ × Fin n₂ ↦ ω e = true))
    rw [Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard; omega
  rw [bernoulliWeight_eq_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ ω e = true)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  · rw [← hcompl, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by
      have hne : ω e ≠ true := (Finset.mem_filter.mp he).2; simp [hne]

private lemma bernoulliProb_eq_sum_card {n₁ n₂ : ℕ} (p : ℝ)
    (P : Finset (Fin n₁ × Fin n₂) → Prop) [DecidablePred P] :
    bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        P (Finset.univ.filter fun e ↦ ω e = true)} =
      ∑ k ∈ Finset.range (n₁ * n₂ + 1),
        p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((Finset.univ.powersetCard k).filter P).card : ℝ) := by
  classical
  let eMask : MaskSpace (Fin n₁) (Fin n₂) ≃ Finset (Fin n₁ × Fin n₂) :=
    { toFun := fun ω ↦ Finset.univ.filter fun e ↦ ω e = true
      invFun := fun Ω e ↦ decide (e ∈ Ω)
      left_inv := fun ω ↦ by funext e; cases h : ω e <;> simp [h]
      right_inv := fun Ω ↦ by ext e; simp }
  have hstep1 : bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        P (Finset.univ.filter fun e ↦ ω e = true)} =
      ∑ Ω : Finset (Fin n₁ × Fin n₂),
        p ^ Ω.card * (1 - p) ^ (n₁ * n₂ - Ω.card) * (if P Ω then 1 else 0) := by
    rw [bernoulliProb_eq_sum]
    refine Fintype.sum_equiv eMask _ _ fun ω ↦ ?_
    rw [bernoulliWeight_eq_pow]; simp only [Set.mem_ofPred_eq, eMask, Equiv.coe_fn_mk]
  rw [hstep1, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n₁ * n₂ + 1))
    (g := Finset.card) (fun Ω _ ↦ by
      rw [Finset.mem_range]
      have hle : Ω.card ≤ n₁ * n₂ := by simpa [Fintype.card_prod] using Finset.card_le_univ Ω
      omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : (Finset.univ.filter fun Ω : Finset (Fin n₁ × Fin n₂) ↦ Ω.card = k) =
      Finset.univ.powersetCard k := by ext Ω; simp [Finset.mem_powersetCard]
  have hsum : ∑ Ω ∈ Finset.univ.powersetCard k,
      p ^ Ω.card * (1 - p) ^ (n₁ * n₂ - Ω.card) * (if P Ω then (1 : ℝ) else 0) =
      ∑ Ω ∈ Finset.univ.powersetCard k,
        p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (if P Ω then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun Ω hΩ ↦ by rw [(Finset.mem_powersetCard.mp hΩ).2]
  rw [hfib, hsum, ← Finset.mul_sum, Finset.sum_boole]

/-- **Monotone Bernoulli-to-uniform coupling**: for any upward-closed predicate `E` on subsets
`Ω ⊆ Fin n₁ × Fin n₂` and any `m₀ ≤ n₁ * n₂`, the Bernoulli(`p`) probability of `E` is at least
the product of the support-cardinality tail probability `ℙ(|supp(ω)| ≥ m₀)` and the fixed-size
uniform sampling probability `(Matrix.uniformSampleMeasure n₁ n₂ m₀).real {Ω | E Ω}`. -/
theorem bernoulliProb_ge_mul_uniformSampleMeasure_real {n₁ n₂ m₀ : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm₀ : m₀ ≤ n₁ * n₂)
    {E : Finset (Fin n₁ × Fin n₂) → Prop}
    (hmono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → E Ω₁ → E Ω₂) :
    bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        m₀ ≤ (Finset.univ.filter fun e ↦ ω e = true).card} *
      (Matrix.uniformSampleMeasure n₁ n₂ m₀).real {Ω | E Ω} ≤
    bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        E (Finset.univ.filter fun e ↦ ω e = true)} := by
  classical
  rw [bernoulliProb_eq_sum_card p (fun Ω ↦ m₀ ≤ Ω.card), bernoulliProb_eq_sum_card p E]
  have h1p : 0 ≤ 1 - p := by linarith
  let U : Finset (Fin n₁ × Fin n₂) := Finset.univ
  have htail_eq : ∑ k ∈ Finset.range (n₁ * n₂ + 1), p ^ k * (1 - p) ^ (n₁ * n₂ - k) *
        (((U.powersetCard k).filter (fun Ω ↦ m₀ ≤ Ω.card)).card : ℝ) =
      ∑ k ∈ (Finset.range (n₁ * n₂ + 1)).filter (m₀ ≤ ·),
        p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((n₁ * n₂).choose k : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n₁ * n₂ + 1)) (m₀ ≤ ·)]
    have hzero : ∑ k ∈ (Finset.range (n₁ * n₂ + 1)).filter (fun k ↦ ¬ m₀ ≤ k),
        p ^ k * (1 - p) ^ (n₁ * n₂ - k) *
          (((U.powersetCard k).filter (fun Ω ↦ m₀ ≤ Ω.card)).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [show (U.powersetCard k).filter (fun Ω ↦ m₀ ≤ Ω.card) = ∅ by
          ext Ω; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
            iff_false, not_and]
          intro hpow hmle; exact (Finset.mem_filter.mp hk).2 (hpow.2 ▸ hmle)]; simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show (U.powersetCard k).filter (fun Ω ↦ m₀ ≤ Ω.card) = U.powersetCard k by
      ext Ω; simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_left_iff_imp]
      intro hpow; exact hpow.2 ▸ (Finset.mem_filter.mp hk).2, Finset.card_powersetCard]
    simp [U, Fintype.card_prod]
  rw [htail_eq, Finset.sum_mul]
  calc ∑ k ∈ (Finset.range (n₁ * n₂ + 1)).filter (m₀ ≤ ·),
          p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((n₁ * n₂).choose k : ℕ) : ℝ) *
            (Matrix.uniformSampleMeasure n₁ n₂ m₀).real {Ω | E Ω}
      ≤ ∑ k ∈ (Finset.range (n₁ * n₂ + 1)).filter (m₀ ≤ ·),
          p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((n₁ * n₂).choose k : ℕ) : ℝ) *
            (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (uniformSampleMeasure_real_mono_card hm₀ (Finset.mem_filter.mp hk).2
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) hmono)
          (by positivity)
    _ = ∑ k ∈ (Finset.range (n₁ * n₂ + 1)).filter (m₀ ≤ ·),
          p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((Finset.univ.powersetCard k).filter E).card : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hch_pos : (0 : ℝ) < (((n₁ * n₂).choose k : ℕ) : ℝ) := Nat.cast_pos.mpr
            (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)))
          rw [uniformSampleMeasure_real_eq_card_div E, mul_assoc, mul_div_cancel₀ _ hch_pos.ne']
    _ ≤ ∑ k ∈ Finset.range (n₁ * n₂ + 1),
          p ^ k * (1 - p) ^ (n₁ * n₂ - k) * (((Finset.univ.powersetCard k).filter E).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

/-- **Binomial lower-tail Chernoff bound** for Bernoulli(`p`) entry sampling: whenever
`m₀ ≤ (1 / 2) p n₁ n₂`, `ℙ(|supp(ω)| ≤ m₀) ≤ exp(-p n₁ n₂ / 8)`. -/
theorem bernoulliProb_card_le_half_mean_le {n₁ n₂ m₀ : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm₀ : (m₀ : ℝ) ≤ (1 / 2 : ℝ) * p * ((n₁ : ℝ) * (n₂ : ℝ))) :
    bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        (Finset.univ.filter fun e ↦ ω e = true).card ≤ m₀} ≤
      Real.exp (-p * ((n₁ : ℝ) * (n₂ : ℝ)) / 8) := by
  let f : MaskSpace (Fin n₁) (Fin n₂) → ℝ := fun ω ↦
    Real.exp (-((Finset.univ.filter fun e ↦ ω e = true).card : ℝ))
  let t : ℝ := Real.exp (-(m₀ : ℝ))
  have hf_prod (ω : MaskSpace (Fin n₁) (Fin n₂)) :
      f ω = ∏ e : Fin n₁ × Fin n₂, if ω e then Real.exp (-1) else 1 := by
    dsimp only [f]
    rw [show -((Finset.univ.filter fun e ↦ ω e = true).card : ℝ) =
        ∑ e : Fin n₁ × Fin n₂, if ω e then (-1 : ℝ) else 0 by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]; ring,
      Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ ↦ by cases ω e <;> simp
  have hexpect : bernoulliExpect p f = (1 - p * (1 - Real.exp (-1))) ^ (n₁ * n₂) := by
    rw [bernoulliExpect_eq_sum]
    simp_rw [show ∀ ω : MaskSpace (Fin n₁) (Fin n₂), bernoulliWeight p ω * f ω =
        ∏ e : Fin n₁ × Fin n₂, if ω e then p * Real.exp (-1) else 1 - p from fun ω ↦ by
      rw [bernoulliWeight_eq_prod, hf_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ ↦ by cases ω e <;> simp]
    rw [← Fintype.prod_sum
      (fun (_ : Fin n₁ × Fin n₂) (b : Bool) ↦ if b then p * Real.exp (-1) else 1 - p)]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have hexp_inv_lt : Real.exp (-1) < 3 / 8 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < (8 / 3 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
      _ = 3 / 8 := by norm_num
  have hpow_le : (1 - p * (1 - Real.exp (-1))) ^ (n₁ * n₂) ≤
      Real.exp (-p * (1 - Real.exp (-1)) * ((n₁ : ℝ) * (n₂ : ℝ))) := by
    calc (1 - p * (1 - Real.exp (-1))) ^ (n₁ * n₂)
        ≤ (Real.exp (-p * (1 - Real.exp (-1)))) ^ (n₁ * n₂) :=
          pow_le_pow_left₀ (by nlinarith [Real.exp_pos (-1)])
            (by linarith [Real.add_one_le_exp (-p * (1 - Real.exp (-1)))]) (n₁ * n₂)
      _ = Real.exp (((n₁ * n₂ : ℕ) : ℝ) * (-p * (1 - Real.exp (-1)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-p * (1 - Real.exp (-1)) * ((n₁ : ℝ) * (n₂ : ℝ))) := by push_cast; ring_nf
  have hpN_nn : 0 ≤ p * ((n₁ : ℝ) * (n₂ : ℝ)) := mul_nonneg hp0 (by positivity)
  rw [show {ω : MaskSpace (Fin n₁) (Fin n₂) |
      (Finset.univ.filter fun e ↦ ω e = true).card ≤ m₀} = {ω | t ≤ f ω} by
    ext ω; simp only [Set.mem_ofPred_eq, f, t, Real.exp_le_exp, neg_le_neg_iff, Nat.cast_le]]
  calc bernoulliProb p {ω | t ≤ f ω} ≤ bernoulliExpect p f / t :=
        bernoulliProb_ge_le_expect_div p t hp0 hp1 (Real.exp_pos _) f (fun _ ↦ (Real.exp_pos _).le)
    _ = Real.exp (m₀ : ℝ) * (1 - p * (1 - Real.exp (-1))) ^ (n₁ * n₂) := by
        rw [hexpect, show t = (Real.exp (m₀ : ℝ))⁻¹ from Real.exp_neg _, div_inv_eq_mul, mul_comm]
    _ ≤ Real.exp (m₀ : ℝ) * Real.exp (-p * (1 - Real.exp (-1)) * ((n₁ : ℝ) * (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = Real.exp ((m₀ : ℝ) + -p * (1 - Real.exp (-1)) * ((n₁ : ℝ) * (n₂ : ℝ))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-p * ((n₁ : ℝ) * (n₂ : ℝ)) / 8) := Real.exp_le_exp.mpr (by nlinarith)

/-! ### 2. Golfing Scheme under Subspace Incoherence (A0) -/

private noncomputable def golfW {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0, _ => U * Vᵀ
  | t + 1, ωs =>
      let W := golfW U V t (fun i ↦ ωs i.castSucc)
      projT U V (W - PaperLib.MatrixCompletion.samplingOp (ωs (Fin.last t)) W)

private noncomputable def golfY {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0, _ => 0
  | t + 1, ωs =>
      let W := golfW U V t (fun i ↦ ωs i.castSucc)
      golfY U V t (fun i ↦ ωs i.castSucc) +
        PaperLib.MatrixCompletion.samplingOp (ωs (Fin.last t)) W

private def GolfGood {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ : ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Prop
  | 0, _ => True
  | t + 1, ωs =>
      let prev := fun i : Fin t ↦ ωs i.castSucc
      let ω := ωs (Fin.last t)
      let W := golfW U V t prev
      let Wnext := golfW U V (t + 1) ωs
      GolfGood U V μ₀ t prev ∧
        ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ < 1 / 2 ∧
        ‖PaperLib.MatrixCompletion.samplingOp ω W - W‖ < (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
        (∀ p : Fin n₁ × Fin n₂, |Wnext p.1 p.2| <
            (2 : ℝ)⁻¹ ^ (t + 1) * (μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))) ∧
        (∀ i : Fin n₁, ∑ j : Fin n₂, (Wnext i j) ^ 2 <
            ((2 : ℝ)⁻¹ ^ (t + 1)) ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ))) ∧
        (∀ j : Fin n₂, ∑ i : Fin n₁, (Wnext i j) ^ 2 <
            ((2 : ℝ)⁻¹ ^ (t + 1)) ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)))

private noncomputable local instance instDecidableGolfGood {n₁ n₂ r s : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (μ₀ : ℝ) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), Decidable (GolfGood U V μ₀ t ωs)
  | 0, _ => isTrue trivial
  | t + 1, ωs =>
      @instDecidableAnd _ _ (instDecidableGolfGood U V μ₀ t (fun i ↦ ωs i.castSucc))
        (@instDecidableAnd _ _ (Classical.propDecidable _)
          (@instDecidableAnd _ _ (Classical.propDecidable _)
            (@instDecidableAnd _ _ (Classical.propDecidable _)
              (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))))

private lemma golfW_in_T {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), projT U V (golfW U V t ωs) = golfW U V t ωs
  | 0, _ => projT_polar hU hV
  | _ + 1, _ => projT_idem hU hV _

private lemma golfY_projT_add_golfW {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      projT U V (golfY U V t ωs) + golfW U V t ωs = U * Vᵀ
  | 0, _ => by simp [golfY, golfW, projT_zero]
  | t + 1, ωs => by
      dsimp only [golfY, golfW]
      rw [projT_add, projT_sub, golfW_in_T hU hV,
        ← golfY_projT_add_golfW hU hV t (fun i ↦ ωs i.castSucc)]; abel

private lemma golfY_supp {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂) (i : Fin n₁) (j : Fin n₂),
      (∀ (a : Fin t) (k : Fin s), ωs a k ≠ (i, j)) → golfY U V t ωs i j = 0
  | 0, _, _, _, _ => rfl
  | t + 1, ωs, i, j, hnot => by
      dsimp only [golfY]
      rw [Matrix.add_apply,
        golfY_supp U V t (fun a ↦ ωs a.castSucc) i j fun a k ↦ hnot a.castSucc k, zero_add]
      refine samplingOp_supp (ωs (Fin.last t)) _ fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; exact hnot (Fin.last t) k hk

private lemma sum_sq_polar_row_eq {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hV : Vᵀ * V = 1) (i : Fin n₁) :
    ∑ j : Fin n₂, ((U * Vᵀ) i j) ^ 2 = (U * Uᵀ) i i := by
  have h1 : ((U * Vᵀ) * (U * Vᵀ)ᵀ) i i = ∑ j : Fin n₂, ((U * Vᵀ) i j) ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [← h1, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]

private lemma sum_sq_polar_col_eq {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (j : Fin n₂) :
    ∑ i : Fin n₁, ((U * Vᵀ) i j) ^ 2 = (V * Vᵀ) j j := by
  have h1 : ((U * Vᵀ)ᵀ * (U * Vᵀ)) j j = ∑ i : Fin n₁, ((U * Vᵀ) i j) ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [← h1, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

private lemma abs_polar_le_of_coh {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hμ₀ : 0 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) (i : Fin n₁) (j : Fin n₂) :
    |(U * Vᵀ) i j| ≤ μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := by
  have hcs : ((U * Vᵀ) i j) ^ 2 ≤ (U * Uᵀ) i i * (V * Vᵀ) j j := by
    simpa [Matrix.mul_apply, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ U i k) (fun k ↦ V j k)
  have hV_nn : 0 ≤ (V * Vᵀ) j j := by
    rw [show (V * Vᵀ) j j = ∑ k : Fin r, (V j k) ^ 2 by simp [Matrix.mul_apply, sq]]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hUi : (U * Uᵀ) i i ≤ μ₀ * (r : ℝ) / (n₁ : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hn₁)).mpr (by linarith [hU_coh i])
  have hVj : (V * Vᵀ) j j ≤ μ₀ * (r : ℝ) / (n₂ : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hn₂)).mpr (by linarith [hV_coh j])
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc ((U * Vᵀ) i j) ^ 2 ≤ (U * Uᵀ) i i * (V * Vᵀ) j j := hcs
    _ ≤ (μ₀ * (r : ℝ) / (n₁ : ℝ)) * (μ₀ * (r : ℝ) / (n₂ : ℝ)) :=
        mul_le_mul hUi hVj hV_nn (by positivity)
    _ = (μ₀ * (r : ℝ)) ^ 2 / ((n₁ : ℝ) * (n₂ : ℝ)) := by ring

private lemma golfGood_infNorm {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hμ₀ : 0 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      ∀ i j, |golfW U V t ωs i j| ≤
        (2 : ℝ)⁻¹ ^ t * (μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
  | 0, _, _, i, j => by simpa [golfW] using abs_polar_le_of_coh hn₁ hn₂ hμ₀ hU_coh hV_coh i j
  | _ + 1, _, hgood, i, j => (hgood.2.2.2.1 (i, j)).le

private lemma golfGood_rowNorm {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ} (hn₁ : 1 ≤ n₁) (hV : Vᵀ * V = 1)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      ∀ i : Fin n₁, ∑ j : Fin n₂, (golfW U V t ωs i j) ^ 2 ≤
        ((2 : ℝ)⁻¹ ^ t) ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ))
  | 0, _, _, i => by
      simp only [golfW, pow_zero, one_pow, one_mul, sum_sq_polar_row_eq hV i]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn₁)).mpr (by linarith [hU_coh i])
  | _ + 1, _, hgood, i => (hgood.2.2.2.2.1 i).le

private lemma golfGood_colNorm {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ} (hn₂ : 1 ≤ n₂) (hU : Uᵀ * U = 1)
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      ∀ j : Fin n₂, ∑ i : Fin n₁, (golfW U V t ωs i j) ^ 2 ≤
        ((2 : ℝ)⁻¹ ^ t) ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ))
  | 0, _, _, j => by
      simp only [golfW, pow_zero, one_pow, one_mul, sum_sq_polar_col_eq hU j]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn₂)).mpr (by linarith [hV_coh j])
  | _ + 1, _, hgood, j => (hgood.2.2.2.2.2 j).le

private lemma golfGood_frob_le {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      Real.sqrt (((golfW U V t ωs)ᵀ * golfW U V t ωs).trace) ≤ (2 : ℝ)⁻¹ ^ t * Real.sqrt (r : ℝ)
  | 0, _, _ => by
      dsimp only [golfW]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, Matrix.trace_mul_comm, hV,
        Matrix.trace_one, Fintype.card_fin, pow_zero, one_mul]
  | t + 1, ωs, hgood => by
      let prev := fun i : Fin t ↦ ωs i.castSucc; let W := golfW U V t prev; let ω := ωs (Fin.last t)
      let v : EuclideanSpace ℝ (Fin n₁ × Fin n₂) := WithLp.toLp 2 (fun p ↦ W p.1 p.2)
      have hv_norm : ‖v‖ = Real.sqrt ((Wᵀ * W).trace) := by
        rw [← show ‖v‖ ^ 2 = (Wᵀ * W).trace by
          rw [EuclideanSpace.real_norm_sq_eq, trace_transpose_mul_eq_sum_sq],
          Real.sqrt_sq (norm_nonneg v)]
      have hWnext_norm : Real.sqrt (((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace) =
            ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ := by
        rw [show ((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace =
            ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ ^ 2 by
          rw [trace_transpose_mul_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.sub_mulVec, Pi.sub_apply]
          change (golfW U V (t + 1) ωs p.1 p.2) ^ 2 =
            ((tangentSamplingMatrix U V ω).mulVec (fun q ↦ W q.1 q.2) p -
              (tangentProjMatrix U V).mulVec (fun q ↦ W q.1 q.2) p) ^ 2
          rw [tangentSamplingMatrix_mulVec, tangentProjMatrix_mulVec, golfW_in_T hU hV]
          dsimp only [golfW]; rw [projT_sub, golfW_in_T hU hV, Matrix.sub_apply]; ring,
          Real.sqrt_sq (norm_nonneg _)]
      have hop : ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ ≤
          ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (tangentSamplingMatrix U V ω - tangentProjMatrix U V)).le_opNorm v
      calc Real.sqrt (((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace)
          ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ * ‖v‖ := hWnext_norm ▸ hop
        _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Wᵀ * W).trace) := by
            rw [hv_norm]; exact mul_le_mul_of_nonneg_right hgood.2.1.le (Real.sqrt_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ t * Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (golfGood_frob_le hU hV t prev hgood.1) (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ (t + 1) * Real.sqrt (r : ℝ) := by rw [pow_succ]; ring

private lemma golfGood_perp_le {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      ‖projTPerp U V (golfY U V t ωs)‖ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t)
  | 0, _, _ => by simp [golfY]
  | t + 1, ωs, hgood => by
      let prev := fun i : Fin t ↦ ωs i.castSucc; let W := golfW U V t prev; let ω := ωs (Fin.last t)
      have hperp_step : projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W) =
          projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W - W) := by
        rw [show projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W - W) =
          projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W) - projTPerp U V W by
          simp only [projTPerp_def, Matrix.mul_sub, Matrix.sub_mul]; abel,
          show projTPerp U V W = 0 by
            dsimp only [W]; rw [← golfW_in_T hU hV t prev]; exact projTPerp_projT hU hV _, sub_zero]
      dsimp only [golfY]; rw [projTPerp_add, hperp_step]
      calc ‖projTPerp U V (golfY U V t prev) +
              projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W - W)‖
          ≤ ‖projTPerp U V (golfY U V t prev)‖ +
              ‖projTPerp U V (PaperLib.MatrixCompletion.samplingOp ω W - W)‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t) +
              ‖PaperLib.MatrixCompletion.samplingOp ω W - W‖ :=
            add_le_add (golfGood_perp_le hU hV t prev hgood.1) (l2_opNorm_projTPerp_le hU hV _)
        _ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t) + (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by
            linarith [hgood.2.2.1]
        _ = (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (t + 1)) := by rw [pow_succ]; ring

private lemma golfGood_step0_rip {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ} :
    ∀ (t : ℕ) (ht : 0 < t) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂), GolfGood U V μ₀ t ωs →
      ‖tangentSamplingMatrix U V (ωs ⟨0, ht⟩) - tangentProjMatrix U V‖ < 1 / 2
  | 0, ht, _, _ => absurd ht (lt_irrefl 0)
  | 1, _, _, hgood => hgood.2.1
  | t + 2, _, ωs, hgood =>
      golfGood_step0_rip (t + 1) (Nat.succ_pos t) (fun i ↦ ωs i.castSucc) hgood.1

private lemma card_golfBad_step_le {n₁ n₂ r s t : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hμr₁ : μ₀ * (r : ℝ) ≤ (n₁ : ℝ)) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ))
    (prev : Fin t → Fin s → Fin n₁ × Fin n₂) (hprev : GolfGood U V μ₀ t prev) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
      (10 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ)) * (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) := by
  classical
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  let d : ℝ := (2 : ℝ)⁻¹ ^ t; let α : ℝ := d * (μ₀ * (r : ℝ) / Real.sqrt N)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hnmax
  have hμ₀_nn : 0 ≤ μ₀ := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let W := golfW U V t prev
  have hW_T : projT U V W = W := golfW_in_T hU hV t prev
  have hW_inf' : ∀ i j, |W i j| ≤ α := golfGood_infNorm hn₁ hn₂ hμ₀_nn hU_coh hV_coh t prev hprev
  have hW_inf : ∀ i j, |W i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt N := fun i j ↦
    (hW_inf' i j).trans_eq (by dsimp only [α]; ring)
  have hW_row := golfGood_rowNorm hn₁ hV hU_coh t prev hprev
  have hW_col := golfGood_colNorm hn₂ hU hV_coh t prev hprev
  let BadA := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
    (1 / 2 : ℝ) ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖
  let BadB := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
    (1 / 4 : ℝ) * d ≤ ‖PaperLib.MatrixCompletion.samplingOp ω W - W‖
  let BadC := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
    ∃ p : Fin n₁ × Fin n₂,
      (1 / 2 : ℝ) * α ≤ |projT U V (W - PaperLib.MatrixCompletion.samplingOp ω W) p.1 p.2|
  let BadD := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
    ∃ i : Fin n₁, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
      ∑ j : Fin n₂, (projT U V (W - PaperLib.MatrixCompletion.samplingOp ω W) i j) ^ 2
  let BadE := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
    ∃ j : Fin n₂, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
      ∑ i : Fin n₁, (projT U V (W - PaperLib.MatrixCompletion.samplingOp ω W) i j) ^ 2
  have hsub_union : (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc prev ω)) ⊆ (((BadA ∪ BadB) ∪ BadC) ∪ BadD) ∪ BadE := by
    intro ω hω; by_contra hnotmem
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_le, not_exists, BadA, BadB, BadC, BadD, BadE] at hnotmem
    rcases hnotmem with ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩
    apply (Finset.mem_filter.mp hω).2; dsimp only [GolfGood]
    have hprev_eq : (fun i : Fin t ↦ Fin.snoc (α := fun _ ↦ Fin s → Fin n₁ × Fin n₂)
        prev ω i.castSucc) = prev := by funext i; simp [Fin.snoc]
    have hlast_eq : Fin.snoc (α := fun _ ↦ Fin s → Fin n₁ × Fin n₂)
        prev ω (Fin.last t) = ω := by simp [Fin.snoc]
    rw [hprev_eq, hlast_eq]
    refine ⟨hprev, hA, hB, fun p ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [golfW]; rw [hprev_eq, hlast_eq, show (2 : ℝ)⁻¹ ^ (t + 1) *
        (μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) = (1 / 2 : ℝ) * α by
        dsimp only [α, d, N]; rw [pow_succ]; ring]; exact hC p
    · dsimp only [golfW]; rw [hprev_eq, hlast_eq, show ((2 : ℝ)⁻¹ ^ (t + 1)) ^ 2 *
        (μ₀ * (r : ℝ) / (n₁ : ℝ)) = (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) by
        dsimp only [d]; rw [pow_succ]; ring]; exact hD i
    · dsimp only [golfW]; rw [hprev_eq, hlast_eq, show ((2 : ℝ)⁻¹ ^ (t + 1)) ^ 2 *
        (μ₀ * (r : ℝ) / (n₂ : ℝ)) = (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) by
        dsimp only [d]; rw [pow_succ]; ring]; exact hE j
  have hcard_le : ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
      (BadA.card : ℝ) + (BadB.card : ℝ) + (BadC.card : ℝ) + (BadD.card : ℝ) + (BadE.card : ℝ) := by
    have hnat : (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc prev ω)).card ≤
        BadA.card + BadB.card + BadC.card + BadD.card + BadE.card := by
      linarith [Finset.card_le_card hsub_union, Finset.card_union_le (((BadA ∪ BadB) ∪ BadC) ∪ BadD)
        BadE, Finset.card_union_le ((BadA ∪ BadB) ∪ BadC) BadD,
        Finset.card_union_le (BadA ∪ BadB) BadC, Finset.card_union_le BadA BadB]
    exact_mod_cast hnat
  have hA_le : (BadA.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
    (div_le_iff₀ (pow_pos hN_pos s)).mp <| by
      simpa only [hn_cast] using card_tangentRIP_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
        hU_coh hV_coh hs_ge
  have hB_le : (BadB.card : ℝ) ≤ (2 * (n : ℝ) ^ (-9 : ℤ)) * (N ^ s) :=
    (div_le_iff₀ (pow_pos hN_pos s)).mp <| by
      simpa only [hn_cast] using card_samplingOp_opNorm_bad_le hn₁ hn₂ hr hnmax hμ₀_ge hd_pos
        hW_inf hW_row hW_col hs_ge
  have hC_le : (BadC.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
    (div_le_iff₀ (pow_pos hN_pos s)).mp <| by
      simpa only [hn_cast] using card_tangentSampling_infNorm_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
        hU_coh hV_coh hW_T hα_pos hW_inf' hs_ge
  have hD_le : (BadD.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
    (div_le_iff₀ (pow_pos hN_pos s)).mp <| by
      simpa only [hn_cast] using card_tangentSampling_rowNorm_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
        hμr₁ hμr₂ hU_coh hV_coh hW_T hd_pos hW_inf hW_row hs_ge
  have hE_le : (BadE.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
    (div_le_iff₀ (pow_pos hN_pos s)).mp <| by
      simpa only [hn_cast] using card_tangentSampling_colNorm_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
        hμr₁ hμr₂ hU_coh hV_coh hW_T hd_pos hW_inf hW_col hs_ge
  have hn9_le : (n : ℝ) ^ (-9 : ℤ) ≤ (n : ℝ) ^ (-8 : ℤ) :=
    zpow_le_zpow_right₀ (by linarith) (by decide)
  rw [hn_cast]; nlinarith [pow_nonneg hN_pos.le s]

private lemma card_golfBad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hμr₁ : μ₀ * (r : ℝ) ≤ (n₁ : ℝ)) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ∀ t : ℕ, ((Finset.univ.filter fun ωs : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ t ωs).card : ℝ) / ((((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ^ t) ≤
      (t : ℝ) * (10 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ))
  | 0 => by
      have hempty : (Finset.univ.filter fun ωs : Fin 0 → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V μ₀ 0 ωs) = ∅ := by ext ωs; simp [GolfGood]
      rw [hempty]; simp
  | t + 1 => by
      classical
      let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
      have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
      have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
      let e : (Fin (t + 1) → Fin s → Fin n₁ × Fin n₂) ≃
          (Fin t → Fin s → Fin n₁ × Fin n₂) × (Fin s → Fin n₁ × Fin n₂) :=
        { toFun := fun ωs ↦ (fun i ↦ ωs i.castSucc, ωs (Fin.last t))
          invFun := fun q ↦ Fin.snoc q.1 q.2
          left_inv := fun ωs ↦ by
            funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [Fin.snoc]
          right_inv := fun ⟨prev, ω⟩ ↦ by ext k <;> simp [Fin.snoc] }
      let Bad := Finset.univ.filter fun ωs : Fin (t + 1) → Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ (t + 1) ωs
      let BadPrev := Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
        ¬ GolfGood U V μ₀ t prev
      let GoodPrev := Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
        ¬ ¬ GolfGood U V μ₀ t prev
      let BadStep (prev : Fin t → Fin s → Fin n₁ × Fin n₂) :=
        Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc prev ω)
      have hbad_card : (Bad.card : ℝ) ≤ (BadPrev.card : ℝ) * (N ^ s) +
          ((N ^ s) ^ t) * ((10 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
        have hcount : (Bad.card : ℝ) = ∑ prev, ((BadStep prev).card : ℝ) := by
          have hbi : Bad.card = (Finset.univ.filter fun q : (Fin t → Fin s → Fin n₁ × Fin n₂) ×
                (Fin s → Fin n₁ × Fin n₂) ↦ ¬ GolfGood U V μ₀ (t + 1) (Fin.snoc q.1 q.2)).card :=
            Finset.card_bij (fun ωs _ ↦ e ωs) (fun ωs hωs ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                have hinv : Fin.snoc (e ωs).1 (e ωs).2 = ωs := e.left_inv ωs
                rw [hinv]; exact (Finset.mem_filter.mp hωs).2⟩)
              (fun _ _ _ _ h ↦ e.injective h)
              (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hq).2⟩, e.apply_symm_apply q⟩)
          have hnat : Bad.card = ∑ prev, (BadStep prev).card := by
            rw [hbi, Finset.card_filter, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
          exact_mod_cast hnat
        rw [hcount, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun prev ↦ ¬ GolfGood U V μ₀ t prev)]
        refine add_le_add ?_ ?_
        · calc ∑ prev ∈ BadPrev, ((BadStep prev).card : ℝ)
              ≤ ∑ _prev ∈ BadPrev, (N ^ s) := Finset.sum_le_sum fun prev _ ↦ by
                have hle : (BadStep prev).card ≤ (n₁ * n₂) ^ s :=
                  (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
                dsimp only [N]; exact_mod_cast hle
            _ = (BadPrev.card : ℝ) * (N ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ prev ∈ GoodPrev, ((BadStep prev).card : ℝ)
              ≤ ∑ _prev ∈ GoodPrev, ((10 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) :=
                Finset.sum_le_sum fun prev hp ↦ by
                  simpa only [hn_cast] using card_golfBad_step_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
                    hμr₁ hμr₂ hU_coh hV_coh hs_ge prev (not_not.mp (Finset.mem_filter.mp hp).2)
            _ = (GoodPrev.card : ℝ) * ((10 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N ^ s) ^ t) * ((10 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : GoodPrev.card ≤ ((n₁ * n₂) ^ s) ^ t :=
                  (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
                dsimp only [N]; exact_mod_cast hle
      have hih := card_golfBad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge hμr₁ hμr₂ hU_coh hV_coh hs_ge t
      rw [hn_cast] at hih ⊢
      have hpow_pos : 0 < (N ^ s) ^ t := pow_pos (pow_pos hN_pos s) t
      have hNs_pos : 0 < N ^ s := pow_pos hN_pos s
      calc (Bad.card : ℝ) / ((N ^ s) ^ (t + 1))
          ≤ ((BadPrev.card : ℝ) * (N ^ s) + ((N ^ s) ^ t) * ((10 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)))
              / (((N ^ s) ^ t) * (N ^ s)) := by
            rw [pow_succ]; exact div_le_div_of_nonneg_right hbad_card (by positivity)
        _ = (BadPrev.card : ℝ) / ((N ^ s) ^ t) + 10 * (n : ℝ) ^ (-8 : ℤ) := by
            rw [add_div, mul_div_mul_right _ _ hNs_pos.ne',
              mul_div_mul_left _ _ hpow_pos.ne', mul_div_cancel_right₀ _ hNs_pos.ne']
        _ ≤ (t : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) + 10 * (n : ℝ) ^ (-8 : ℤ) := add_le_add hih le_rfl
        _ = ((t + 1 : ℕ) : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) := by push_cast; ring

private lemma log_gt_half_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
  (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma candes_recht_exact_recovery_explicit {n₁ n₂ r m : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hrmin : r ≤ min n₁ n₂)
    (hnmax : 2 ≤ max n₁ n₂) (hm : m ≤ n₁ * n₂)
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ}
    (hA0 : M.HasSubspaceCoherence r μ₀)
    (hm_ge : 26000 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) *
      (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤ (m : ℝ)) :
    1 - 160 * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
      (Matrix.uniformSampleMeasure n₁ n₂ m).real
        {Ω : Finset (Fin n₁ × Fin n₂) |
          ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} := by
  classical
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  rw [hn_cast] at hm_ge ⊢
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hnmax
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_half_of_two_le hnmax
  have hlog_le : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hN_pos : 0 < N := mul_pos hn₁_pos hn₂_pos
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_le_n : (r : ℝ) ≤ n := by
    exact_mod_cast (hrmin.trans (min_le_left n₁ n₂)).trans (le_max_left n₁ n₂)
  have hμ₀_ge : 1 ≤ μ₀ := hA0.one_le hn₁ hr
  have hμr_n_le : μ₀ * (n : ℝ) * (r : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
    have hm_le_N : (m : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hm
    have hlog_sq_gt : (1 / 4 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith [show 0 ≤ μ₀ * (n : ℝ) * (r : ℝ) by positivity]
  have hμr₁ : μ₀ * (r : ℝ) ≤ (n₁ : ℝ) := le_of_mul_le_mul_right (by
    calc μ₀ * (r : ℝ) * (n₂ : ℝ) ≤ μ₀ * (r : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right n₁ n₂) (by positivity)
      _ ≤ (n₁ : ℝ) * (n₂ : ℝ) := by linarith) hn₂_pos
  have hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ) := le_of_mul_le_mul_right (by
    calc μ₀ * (r : ℝ) * (n₁ : ℝ) ≤ μ₀ * (r : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left n₁ n₂) (by positivity)
      _ ≤ (n₂ : ℝ) * (n₁ : ℝ) := by linarith) hn₁_pos
  obtain ⟨_, U, σ, V, hsvd, hU_coh, hV_coh⟩ := hA0
  let L : ℕ := ⌈4 * Real.log (n : ℝ)⌉₊ + 5
  let s : ℕ := ⌈1600 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)⌉₊
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hL_le : (L : ℝ) ≤ 16 * Real.log (n : ℝ) := by
    dsimp only [L]; push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.log (n : ℝ) by positivity)]
  have hs_ge : 1600 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hμnrl : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
    nlinarith [show 1 ≤ (n : ℝ) * Real.log (n : ℝ) by nlinarith, show 1 ≤ μ₀ * (r : ℝ) by nlinarith]
  have hs_pos : 1 ≤ s := by exact_mod_cast ((by linarith : (1 : ℝ) ≤ _).trans hs_ge)
  have hs_le : (s : ℝ) ≤ 1601 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
    linarith [Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 1600 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) by positivity)]
  have hLs_le_m : L * s ≤ m := by
    exact_mod_cast (show ((L * s : ℕ) : ℝ) ≤ (m : ℝ) by
      push_cast
      calc (L : ℝ) * (s : ℝ)
          ≤ (16 * Real.log (n : ℝ)) * (1601 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul hL_le hs_le (Nat.cast_nonneg s) (by positivity)
        _ ≤ 26000 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            nlinarith [show 0 ≤ μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 by positivity]
        _ ≤ (m : ℝ) := hm_ge)
  have h2L : 8 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
    have hge : 2 * Real.log (n : ℝ) ≤ ((⌈4 * Real.log (n : ℝ)⌉₊ + 2 : ℕ) : ℝ) * Real.log 2 := by
      have hc : 4 * Real.log (n : ℝ) ≤ (⌈4 * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; nlinarith [Real.log_two_gt_d9]
    have hexp : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (⌈4 * Real.log (n : ℝ)⌉₊ + 2) := by
      rw [← show Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos],
        ← show Real.exp (((⌈4 * Real.log (n : ℝ)⌉₊ + 2 : ℕ) : ℝ) * Real.log 2) =
          (2 : ℝ) ^ (⌈4 * Real.log (n : ℝ)⌉₊ + 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr hge
    rw [show L = 3 + (⌈4 * Real.log (n : ℝ)⌉₊ + 2) by dsimp only [L]; omega, pow_add]
    norm_num; linarith
  let Rec : Finset (Fin n₁ × Fin n₂) → Prop := fun Ω ↦
    ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M
  have hRec_mono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → Rec Ω₁ → Rec Ω₂ :=
    fun _ _ hsub h₁ ↦ uniqueNuclearCompletionMinimizer_mono (Finset.coe_subset.mpr hsub) h₁
  have hgood_implies_rec (ωs : Fin L → Fin s → Fin n₁ × Fin n₂) (hgood : GolfGood U V μ₀ L ωs) :
      Rec (Finset.univ.image fun k : Fin (L * s) ↦
        ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    let Ωf : Finset (Fin n₁ × Fin n₂) := Finset.univ.image fun k : Fin (L * s) ↦
      ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hmem_of (a : Fin L) (k : Fin s) : ωs a k ∈ (Ωf : Set (Fin n₁ × Fin n₂)) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨finProdFinEquiv (a, k), Finset.mem_univ _, by simp⟩
    have hY_T : Real.sqrt (((projT U V (golfY U V L ωs) - U * Vᵀ)ᵀ *
        (projT U V (golfY U V L ωs) - U * Vᵀ)).trace) ≤ 1 / (8 * (n : ℝ)) := by
      rw [show projT U V (golfY U V L ωs) - U * Vᵀ = -(golfW U V L ωs) by
        rw [← golfY_projT_add_golfW hsvd.1 hsvd.2.1 L ωs]; abel,
        Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have hsqrt_r : Real.sqrt (r : ℝ) ≤ (n : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
      calc Real.sqrt (((golfW U V L ωs)ᵀ * golfW U V L ωs).trace)
          ≤ (2 : ℝ)⁻¹ ^ L * Real.sqrt (r : ℝ) := golfGood_frob_le hsvd.1 hsvd.2.1 L ωs hgood
        _ ≤ (2 : ℝ)⁻¹ ^ L * (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
        _ ≤ 1 / (8 * (n : ℝ)) := by
            rw [inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    intro X
    exact isNuclearCompletionMinimizer_iff_eq_of_approxDualCert hn₁ hn₂ hs_pos hsvd
      (fun k ↦ hmem_of ⟨0, hL_pos⟩ k) (golfGood_step0_rip L hL_pos ωs hgood).le
      (fun i j hnot ↦ golfY_supp U V L ωs i j fun a k hEq ↦ hnot (hEq ▸ hmem_of a k))
      (by rw [hn_cast]; exact hY_T)
      ((golfGood_perp_le hsvd.1 hsvd.2.1 L ωs hgood).trans (by
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ L by positivity]))
  let eIdx : (Fin L → Fin s → Fin n₁ × Fin n₂) ≃ (Fin (L * s) → Fin n₁ × Fin n₂) :=
    { toFun := fun ωs k ↦ ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun ω a k ↦ ω (finProdFinEquiv (a, k))
      left_inv := fun ωs ↦ by funext a k; simp
      right_inv := fun ω ↦ by funext k; exact congrArg ω (finProdFinEquiv.apply_symm_apply k) }
  let GoodL := Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
    GolfGood U V μ₀ L ωs
  let BadL := Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
    ¬ GolfGood U V μ₀ L ωs
  let RecSet := Finset.univ.filter fun ω : Fin (L * s) → Fin n₁ × Fin n₂ ↦
    Rec (Finset.univ.image ω)
  have hbad_bound : (BadL.card : ℝ) / ((N ^ s) ^ L) ≤ (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) := by
    simpa only [hn_cast] using card_golfBad_le hn₁ hn₂ hr hnmax hsvd.1 hsvd.2.1
      hμ₀_ge hμr₁ hμr₂ hU_coh hV_coh (by rwa [hn_cast]) L
  have hgood_frac :
      1 - (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) ≤ (RecSet.card : ℝ) / (N ^ (L * s)) := by
    rw [show N ^ (L * s) = (N ^ s) ^ L by rw [← pow_mul, mul_comm]]
    have hcard_ge : (GoodL.card : ℝ) ≤ (RecSet.card : ℝ) := by
      have hnat : GoodL.card ≤ RecSet.card := by
        rw [← Finset.card_image_of_injective _ eIdx.injective]
        refine Finset.card_le_card fun ω hω ↦ ?_
        rcases Finset.mem_image.mp hω with ⟨ωs, hωs, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hgood_implies_rec ωs (Finset.mem_filter.mp hωs).2⟩
      exact_mod_cast hnat
    have hcompl : (GoodL.card : ℝ) + (BadL.card : ℝ) = (N ^ s) ^ L := by
      have hnat : GoodL.card + BadL.card = ((n₁ * n₂) ^ s) ^ L := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
          Finset.filter_union_filter_not_eq]; simp [Fintype.card_prod]
      dsimp only [N]; exact_mod_cast hnat
    have hdiv_pos : 0 < (N ^ s) ^ L := pow_pos (pow_pos hN_pos s) L
    have h1 : 1 - (BadL.card : ℝ) / ((N ^ s) ^ L) = (GoodL.card : ℝ) / ((N ^ s) ^ L) := by
      rw [sub_eq_iff_eq_add, ← add_div, hcompl, div_self hdiv_pos.ne']
    calc 1 - (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) ≤ 1 - (BadL.card : ℝ) / ((N ^ s) ^ L) := by
          linarith
      _ = (GoodL.card : ℝ) / ((N ^ s) ^ L) := h1
      _ ≤ (RecSet.card : ℝ) / ((N ^ s) ^ L) := div_le_div_of_nonneg_right hcard_ge hdiv_pos.le
  have htail : (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) ≤ 160 * (n : ℝ) ^ (-3 : ℤ) := by
    have h1 : (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) ≤ (16 * (n : ℝ)) * (10 * (n : ℝ) ^ (-8 : ℤ)) :=
      mul_le_mul_of_nonneg_right (hL_le.trans (by linarith : 16 * Real.log (n : ℝ) ≤ 16 * (n : ℝ)))
        (by positivity)
    have hpow : (n : ℝ) * (n : ℝ) ^ (-8 : ℤ) = (n : ℝ) ^ (-7 : ℤ) := by
      conv_lhs => arg 1; rw [← zpow_one (n : ℝ)]
      rw [← zpow_add₀ hn_pos.ne']; norm_num
    have h73 : (n : ℝ) ^ (-7 : ℤ) ≤ (n : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by decide)
    calc (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ)) ≤ 160 * ((n : ℝ) * (n : ℝ) ^ (-8 : ℤ)) := by linarith
      _ = 160 * (n : ℝ) ^ (-7 : ℤ) := by rw [hpow]
      _ ≤ 160 * (n : ℝ) ^ (-3 : ℤ) := by nlinarith [zpow_nonneg hn_pos.le (-3 : ℤ)]
  exact (by linarith :
    1 - 160 * (n : ℝ) ^ (-3 : ℤ) ≤ 1 - (L : ℝ) * (10 * (n : ℝ) ^ (-8 : ℤ))).trans
    (hgood_frac.trans (card_image_mem_div_le_uniformSampleMeasure_real hn₁ hn₂ hLs_le_m hm
      Rec hRec_mono))

/-- **Candès–Recht–Chen exact matrix completion under subspace incoherence `(A0)` alone**:
there exist universal constants `C, c > 0` such that whenever `M` satisfies
`HasSubspaceCoherence r μ₀` and `C μ₀ n r (log n)² ≤ m ≤ n₁ n₂` (`n = max n₁ n₂ ≥ 2`), nuclear
norm minimization uniquely recovers `M` with uniform sampling probability at least `1 - c n⁻³`. -/
theorem candes_recht_exact_recovery_log_sq :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ},
          M.HasSubspaceCoherence r μ₀ →
          C * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤ (m : ℝ) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            (Matrix.uniformSampleMeasure n₁ n₂ m).real
              {Ω : Finset (Fin n₁ × Fin n₂) |
                ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔
                  X = M} :=
  ⟨26000, 160, by norm_num, by norm_num,
    fun {_ _ _ _} hn₁ hn₂ hr hrmin hnmax hm {_ _} hA0 hm_ge ↦
      candes_recht_exact_recovery_explicit hn₁ hn₂ hr hrmin hnmax hm hA0 hm_ge⟩

/-! ### 3. Polynomial-Exponent and Intrinsic-Incoherence Corollaries -/

private lemma mul_log_sq_le_five_rpow {C₀ μ₀ n r : ℝ} (hC₀ : 0 ≤ C₀) (hμ₀ : 0 ≤ μ₀)
    (hn : 1 ≤ n) (hr : 0 ≤ r) :
    C₀ * μ₀ * n * r * (Real.log n) ^ 2 ≤ 5 * C₀ * μ₀ * n ^ (6 / 5 : ℝ) * r * Real.log n := by
  have hn_pos : 0 < n := by linarith
  have hlog_le : Real.log n ≤ 5 * n ^ (1 / 5 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 5 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hrpow : n * n ^ (1 / 5 : ℝ) = n ^ (6 / 5 : ℝ) := by
    rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
  calc C₀ * μ₀ * n * r * (Real.log n) ^ 2
      ≤ C₀ * μ₀ * n * r * (5 * n ^ (1 / 5 : ℝ) * Real.log n) := mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le (Real.log_nonneg hn)) (by positivity)
    _ = 5 * C₀ * μ₀ * (n * n ^ (1 / 5 : ℝ)) * r * Real.log n := by ring
    _ = 5 * C₀ * μ₀ * n ^ (6 / 5 : ℝ) * r * Real.log n := by rw [hrpow]

/-- **Polynomial-exponent exact matrix completion under subspace incoherence `(A0)`**:
both the `C μ₀ n^{6/5} r log n` and `C μ₀ n^{5/4} r log n` sample-complexity regimes guarantee
unique nuclear-norm recovery with probability at least `1 - c n⁻³`. -/
theorem candes_recht_exact_recovery_rpow :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ},
          M.HasSubspaceCoherence r μ₀ →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let ev : Set (Finset (Fin n₁ × Fin n₂)) :=
            {Ω | ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔
              X = M}
          (C * μ₀ * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (Matrix.uniformSampleMeasure n₁ n₂ m).real ev) ∧
          (C * μ₀ * n ^ (5 / 4 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (Matrix.uniformSampleMeasure n₁ n₂ m).real ev) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hmain⟩ := candes_recht_exact_recovery_log_sq
  refine ⟨5 * C₀, c₀, by positivity, hc₀, fun {n₁ n₂ r m} hn₁ hn₂ hr hrmin hnmax hm {M μ₀} hμ₀ ↦ ?_⟩
  intro n ev
  have hn_ge1 : (1 : ℝ) ≤ n := by
    rw [show n = ((max n₁ n₂ : ℕ) : ℝ) from (Nat.cast_max n₁ n₂).symm]
    exact_mod_cast (by omega : 1 ≤ max n₁ n₂)
  have hμ₀_nn : 0 ≤ μ₀ := hμ₀.1
  have h65 : 5 * C₀ * μ₀ * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n ≤ (m : ℝ) →
      1 - c₀ * n ^ (-3 : ℤ) ≤ (Matrix.uniformSampleMeasure n₁ n₂ m).real ev := fun hsample ↦
    hmain hn₁ hn₂ hr hrmin hnmax hm hμ₀
      ((mul_log_sq_le_five_rpow hC₀.le hμ₀_nn hn_ge1 (Nat.cast_nonneg r)).trans hsample)
  refine ⟨h65, fun h54 ↦ h65 (le_trans ?_ h54)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
      (by positivity)) (Nat.cast_nonneg r)) (Real.log_nonneg hn_ge1)

/-- **Intrinsic-incoherence exact matrix completion**: for every nonzero matrix `M`, exact
nuclear-norm recovery holds with probability at least `1 - c n⁻³` whenever either
`C μ₀(M) n rank(M) (log n)² ≤ m` or `C μ₀(M) n^{6/5} rank(M) log n ≤ m`, where
`μ₀(M) = DualCertificate.matrixIncoherence M`. -/
theorem candes_recht_exact_recovery_matrixIncoherence :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ}, 1 ≤ M.rank →
          let n : ℝ := (max n₁ n₂ : ℝ)
          let μ₀ : ℝ := DualCertificate.matrixIncoherence M
          let ev : Set (Finset (Fin n₁ × Fin n₂)) :=
            {Ω | ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔
              X = M}
          (C * μ₀ * n * (M.rank : ℝ) * (Real.log n) ^ 2 ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (Matrix.uniformSampleMeasure n₁ n₂ m).real ev) ∧
          (C * μ₀ * n ^ (6 / 5 : ℝ) * (M.rank : ℝ) * Real.log n ≤ (m : ℝ) →
            1 - c * n ^ (-3 : ℤ) ≤ (Matrix.uniformSampleMeasure n₁ n₂ m).real ev) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hmain⟩ := candes_recht_exact_recovery_log_sq
  refine ⟨5 * C₀, c₀, by positivity, hc₀, fun {n₁ n₂ m} hn₁ hn₂ hnmax hm {M} hrank ↦ ?_⟩
  intro n μ₀ ev
  have hcoh := DualCertificate.hasSubspaceCoherence_matrixIncoherence M hrank
  have hrmin : M.rank ≤ min n₁ n₂ := le_min M.rank_le_height M.rank_le_width
  have hn_ge1 : (1 : ℝ) ≤ n := by
    rw [show n = ((max n₁ n₂ : ℕ) : ℝ) from (Nat.cast_max n₁ n₂).symm]
    exact_mod_cast (by omega : 1 ≤ max n₁ n₂)
  have hμ₀_nn : 0 ≤ μ₀ := hcoh.1
  refine ⟨fun hlogsq ↦ hmain hn₁ hn₂ hrank hrmin hnmax hm hcoh
    (by nlinarith [show 0 ≤ μ₀ * n * (M.rank : ℝ) * (Real.log n) ^ 2 by positivity]),
    fun hrpow ↦ hmain hn₁ hn₂ hrank hrmin hnmax hm hcoh
      ((mul_log_sq_le_five_rpow hC₀.le hμ₀_nn hn_ge1 (Nat.cast_nonneg _)).trans hrpow)⟩

/-! ### 4. Exact Matrix Completion under Independent Bernoulli Entry Sampling -/

private lemma bernoulliProb_nonneg {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Set (MaskSpace I J)) : 0 ≤ bernoulliProb p E := by
  classical
  rw [bernoulliProb_eq_sum]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (by
    rw [bernoulliWeight_eq_prod]; exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    (by split_ifs <;> norm_num)

private lemma bernoulliProb_mono {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Set (MaskSpace I J)} (hsub : E₁ ⊆ E₂) :
    bernoulliProb p E₁ ≤ bernoulliProb p E₂ := by
  classical
  rw [bernoulliProb_eq_sum, bernoulliProb_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (by
    rw [bernoulliWeight_eq_prod]; exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
  split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (hsub h1) h2 | norm_num

private lemma bernoulliProb_compl {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : ℝ) (E : Set (MaskSpace I J)) :
    bernoulliProb p E + bernoulliProb p Eᶜ = 1 := by
  classical
  rw [bernoulliProb_eq_sum, bernoulliProb_eq_sum, ← Finset.sum_add_distrib]
  simp_rw [show ∀ ω : MaskSpace I J, bernoulliWeight p ω * (if ω ∈ E then (1 : ℝ) else 0) +
      bernoulliWeight p ω * (if ω ∈ Eᶜ then (1 : ℝ) else 0) = bernoulliWeight p ω from fun ω ↦ by
    by_cases h : ω ∈ E <;> simp [Set.mem_compl_iff, h]]
  exact sum_bernoulliWeight_eq_one p

/-- **Exact matrix completion under independent Bernoulli(`p`) entry sampling**:
there exist universal constants `C, c > 0` such that whenever `M` satisfies
`HasSubspaceCoherence r μ₀` and `C μ₀ n r (log n)² ≤ p n₁ n₂`, nuclear norm minimization
uniquely recovers `M` with Bernoulli(`p`) probability at least `1 - c n⁻³`. -/
theorem candes_recht_exact_recovery_bernoulli :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ},
          M.HasSubspaceCoherence r μ₀ →
          C * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤
            p * ((n₁ : ℝ) * (n₂ : ℝ)) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
              ∀ X, Matrix.IsNuclearCompletionMinimizer (maskSet ω) M X ↔ X = M} := by
  refine ⟨53000, 161, by norm_num, by norm_num, ?_⟩
  intro n₁ n₂ r hn₁ hn₂ hr hrmin hnmax p hp0 hp1 M μ₀ hA0 hpN_ge
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  rw [hn_cast] at hpN_ge ⊢
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hnmax
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_half_of_two_le hnmax
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ₀_ge : 1 ≤ μ₀ := hA0.one_le hn₁ hr
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  have hμnr_ge2 : (2 : ℝ) ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have hμn : (2 : ℝ) ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  let m₀ : ℕ := ⌊(1 / 2 : ℝ) * p * N⌋₊
  have hm₀_le_half : (m₀ : ℝ) ≤ (1 / 2 : ℝ) * p * N := Nat.floor_le (by positivity)
  have hm₀_gt : (1 / 2 : ℝ) * p * N - 1 < (m₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 / 2 : ℝ) * p * N)]
  have hm₀_le_N : m₀ ≤ n₁ * n₂ := by
    exact_mod_cast (by push_cast; nlinarith : (m₀ : ℝ) ≤ ((n₁ * n₂ : ℕ) : ℝ))
  have hm₀_ge_req : 26000 * μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (m₀ : ℝ) := by
    have h1 : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hrec_unif : 1 - 160 * (n : ℝ) ^ (-3 : ℤ) ≤
      (Matrix.uniformSampleMeasure n₁ n₂ m₀).real {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} := by
    simpa only [hn_cast] using candes_recht_exact_recovery_explicit hn₁ hn₂ hr hrmin hnmax
      hm₀_le_N hA0 (by simpa only [hn_cast] using hm₀_ge_req)
  have hexp_le : Real.exp (-p * N / 8) ≤ (n : ℝ) ^ (-3 : ℤ) := by
    have hb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h1 : Real.log (n : ℝ) ≤ μ₀ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    rw [← show Real.exp (-3 * Real.log (n : ℝ)) = (n : ℝ) ^ (-3 : ℤ) by
      rw [show (-3 : ℝ) * Real.log (n : ℝ) = -(((3 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos,
        show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]]
    exact Real.exp_le_exp.mpr (by linarith)
  have htail_ge : 1 - (n : ℝ) ^ (-3 : ℤ) ≤
      bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
        m₀ ≤ (Finset.univ.filter fun e ↦ ω e = true).card} := by
    let Ege : Set (MaskSpace (Fin n₁) (Fin n₂)) :=
      {ω | m₀ ≤ (Finset.univ.filter fun e ↦ ω e = true).card}
    have hcompl_sub : Egeᶜ ⊆ {ω | (Finset.univ.filter fun e ↦ ω e = true).card ≤ m₀} := fun ω hω ↦
      (by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Ege, not_le] at hω ⊢; exact hω.le)
    have hcompl_le : bernoulliProb p Egeᶜ ≤ (n : ℝ) ^ (-3 : ℤ) :=
      (bernoulliProb_mono hp0.le hp1 hcompl_sub).trans
        ((bernoulliProb_card_le_half_mean_le hp0.le hp1 hm₀_le_half).trans hexp_le)
    linarith [bernoulliProb_compl p Ege]
  let Rec : Finset (Fin n₁ × Fin n₂) → Prop := fun Ω ↦
    ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M
  have hcoupl := bernoulliProb_ge_mul_uniformSampleMeasure_real hp0.le hp1 hm₀_le_N
    (fun _ _ hsub h₁ ↦ uniqueNuclearCompletionMinimizer_mono (Finset.coe_subset.mpr hsub) h₁ :
      ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → Rec Ω₁ → Rec Ω₂)
  rw [show {ω : MaskSpace (Fin n₁) (Fin n₂) |
        ∀ X, Matrix.IsNuclearCompletionMinimizer (maskSet ω) M X ↔ X = M} =
      {ω : MaskSpace (Fin n₁) (Fin n₂) | Rec (Finset.univ.filter fun e ↦ ω e = true)} by
    ext ω
    have hmask : maskSet ω = ((Finset.univ.filter fun e ↦ ω e = true) : Set (Fin n₁ × Fin n₂)) := by
      ext e; change ω e = true ↔ _; simp
    simp only [Set.mem_ofPred_eq, Rec, hmask]]
  have hz_nn : 0 ≤ (n : ℝ) ^ (-3 : ℤ) := zpow_nonneg hn_pos.le _
  by_cases hneg : 1 - 160 * (n : ℝ) ^ (-3 : ℤ) ≤ 0
  · exact (by linarith : 1 - 161 * (n : ℝ) ^ (-3 : ℤ) ≤ 0).trans
      (bernoulliProb_nonneg hp0.le hp1 _)
  · exact (by nlinarith [sq_nonneg ((n : ℝ) ^ (-3 : ℤ))] :
      1 - 161 * (n : ℝ) ^ (-3 : ℤ) ≤
        (1 - (n : ℝ) ^ (-3 : ℤ)) * (1 - 160 * (n : ℝ) ^ (-3 : ℤ))).trans
      ((mul_le_mul htail_ge hrec_unif (not_le.mp hneg).le
        (bernoulliProb_nonneg hp0.le hp1 _)).trans hcoupl)

/-- **Polynomial-exponent exact matrix completion under independent Bernoulli(`p`) sampling**:
under subspace incoherence `(A0)` alone and `C μ₀ n^{6/5} r log n ≤ p n₁ n₂`, nuclear norm
minimization uniquely recovers `M` with Bernoulli(`p`) probability at least `1 - c n⁻³`. -/
theorem candes_recht_exact_recovery_bernoulli_rpow :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ : ℝ},
          M.HasSubspaceCoherence r μ₀ →
          C * μ₀ * (max n₁ n₂ : ℝ) ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤
            p * ((n₁ : ℝ) * (n₂ : ℝ)) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            bernoulliProb p {ω : MaskSpace (Fin n₁) (Fin n₂) |
              ∀ X, Matrix.IsNuclearCompletionMinimizer (maskSet ω) M X ↔ X = M} := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hmain⟩ := candes_recht_exact_recovery_bernoulli
  refine ⟨5 * C₀, c₀, by positivity, hc₀,
    fun {n₁ n₂ r} hn₁ hn₂ hr hrmin hnmax {p} hp0 hp1 {M μ₀} hμ₀ hsample ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (max n₁ n₂ : ℝ) := by
    rw [show (max n₁ n₂ : ℝ) = ((max n₁ n₂ : ℕ) : ℝ) from (Nat.cast_max n₁ n₂).symm]
    exact_mod_cast (by omega : 1 ≤ max n₁ n₂)
  exact hmain hn₁ hn₂ hr hrmin hnmax hp0 hp1 hμ₀
    ((mul_log_sq_le_five_rpow hC₀.le hμ₀.1 hn_ge1 (Nat.cast_nonneg r)).trans hsample)

/-! ### 5. Non-Vacuity Witness -/

/-- Non-vacuity witness: in dimension `n = 10^8`, the rank-`1` all-ones matrix satisfies
`HasSubspaceCoherence 1 1`, the explicit sample-complexity inequality
`26000 * 1 * n * 1 * (log n)^2 ≤ n * n`, and the positive probability bound `0 < 1 - 160 n⁻³`. -/
example :
    let n : ℕ := 10 ^ 8
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    M.HasSubspaceCoherence 1 1 ∧
      26000 * (1 : ℝ) * (n : ℝ) * (1 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((n * n : ℕ) : ℝ) ∧
      0 < 1 - 160 * (n : ℝ) ^ (-3 : ℤ) := by
  dsimp only
  let n : ℕ := 10 ^ 8; let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  refine ⟨?_, ?_, by norm_num [n]⟩
  · let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt (n : ℝ))⁻¹
    have hn_pos : (0 : ℝ) < n := by positivity
    have hU : Uᵀ * U = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    have hM : M = U * Matrix.diagonal (fun _ : Fin 1 ↦ (n : ℝ)) * Uᵀ := by
      ext i j; simp only [M, U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_one, ↓reduceIte]
      field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; rw [Real.sq_sqrt hn_pos.le]
    have hU_coh : ∀ i : Fin n, (n : ℝ) * (U * Uᵀ) i i ≤ 1 * (1 : ℕ) := fun i ↦ by
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']; norm_num
    exact ⟨by norm_num, U, fun _ ↦ (n : ℝ), U, ⟨hU, hU, fun _ ↦ hn_pos, hM⟩, hU_coh, hU_coh⟩
  · have hlog_le : Real.log (n : ℝ) ≤ 27 := by
      have h2 : Real.log (n : ℝ) ≤ 27 * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log (by norm_num [n] : (0 : ℝ) < n)
          (by norm_num [n] : (n : ℝ) ≤ 2 ^ 27)
      linarith [(Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
        (by norm_num : (2 : ℝ) - 1 ≤ 1)]
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 27 ^ 2 := by
      nlinarith [Real.log_nonneg (by norm_num [n] : (1 : ℝ) ≤ n)]
    exact (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans (by norm_num [n])

end PaperLib.Optimization.Convex.CandesRechtFdn.ExactRecovery
