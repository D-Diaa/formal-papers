module

public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Optimization.Conic.MatrixCompletion.MatrixBernstein

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sampling Coupling, Tangent-Space Operators, and Approximate Dual Certificates

This module develops the deterministic and combinatorial foundations for Gross's golfing scheme
and Recht's simplified proof of incoherent matrix completion, building on
`PaperLib.Optimization.MatrixCompletion.Basic` and
`PaperLib.Optimization.Conic.MatrixCompletion.MatrixBernstein`.

## Main declarations

* `PaperLib.MatrixCompletion.card_image_mem_div_le_uniformSampleMeasure_real`: monotone coupling
  from `m'` independent uniform draws with replacement to uniform fixed-size sampling
  `Matrix.uniformSampleMeasure n₁ n₂ m` (`m' ≤ m ≤ n₁ * n₂`).
* `PaperLib.MatrixCompletion.projT`, `PaperLib.MatrixCompletion.projTPerp`,
  `PaperLib.MatrixCompletion.samplingOp`, `PaperLib.MatrixCompletion.tangentProjMatrix`,
  `PaperLib.MatrixCompletion.tangentSamplingMatrix`: tangent-space projection and sampling
  operators for a positive compact SVD.
* `PaperLib.MatrixCompletion.isNuclearCompletionMinimizer_iff_eq_of_approxDualCert`: deterministic
  approximate dual-certificate uniqueness theorem.

## References

* D. Gross, "Recovering low-rank matrices from few coefficients in any basis," *IEEE Trans.
  Inform. Theory* **57** (2011), no. 3, 1548–1566.
* B. Recht, "A simpler approach to matrix completion," *J. Mach. Learn. Res.* **12** (2011),
  3413–3430, Theorem 2.
-/

public section

namespace PaperLib.MatrixCompletion

open MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Monotone Coupling from Sampling with Replacement to Fixed-Size Sampling -/

section SamplingCoupling

theorem uniqueNuclearCompletionMinimizer_mono {n₁ n₂ : ℕ}
    {Ω₁ Ω₂ : Set (Fin n₁ × Fin n₂)} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (hsub : Ω₁ ⊆ Ω₂)
    (h₁ : ∀ X, Matrix.IsNuclearCompletionMinimizer Ω₁ M X ↔ X = M) :
    ∀ X, Matrix.IsNuclearCompletionMinimizer Ω₂ M X ↔ X = M := by
  have hM₁ : Matrix.IsNuclearCompletionMinimizer Ω₁ M M := (h₁ M).mpr rfl
  have hM₂ : Matrix.IsNuclearCompletionMinimizer Ω₂ M M :=
    ⟨Matrix.agreesOnMask_refl Ω₂ M, fun Y hY ↦
      hM₁.2 Y fun i j hij ↦ hY i j (hsub hij)⟩
  intro X
  refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ hM₂⟩
  have hX₁ : Matrix.AgreesOnMask Ω₁ X M := fun i j hij ↦ hX.1 i j (hsub hij)
  have hle₁ : Matrix.nuclearNorm M ≤ Matrix.nuclearNorm X := hM₁.2 X hX₁
  have hle₂ : Matrix.nuclearNorm X ≤ Matrix.nuclearNorm M :=
    hX.2 M (Matrix.agreesOnMask_refl Ω₂ M)
  have heq : Matrix.nuclearNorm X = Matrix.nuclearNorm M := le_antisymm hle₂ hle₁
  exact (h₁ X).mp ⟨hX₁, fun Y hY ↦ heq.symm ▸ hM₁.2 Y hY⟩

private lemma uniformSampleMeasure_real_eq_card_div {n₁ n₂ k : ℕ}
    (E : Finset (Fin n₁ × Fin n₂) → Prop) [DecidablePred E] :
    (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} =
      (((Finset.univ.powersetCard k).filter E).card : ℝ) /
        (((n₁ * n₂).choose k : ℕ) : ℝ) := by
  let S : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.powersetCard k
  let T : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.filter E
  have hS_card : S.card = (n₁ * n₂).choose k := by simp [S, Finset.card_powersetCard]
  have hmeas : Matrix.uniformSampleMeasure n₁ n₂ k {Ω | E Ω} =
      ((S ∩ T).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
    rw [Matrix.uniformSampleMeasure_def, ← Matrix.coe_powersetCard_univ_eq_uniformSampleSet,
      ← show (T : Set (Finset (Fin n₁ × Fin n₂))) = {Ω | E Ω} by ext Ω; simp [T]]
    exact ProbabilityTheory.uniformOn_apply_finset (s := S) (t := T)
  rw [Measure.real, hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hS_card, show S ∩ T = S.filter E by ext Ω; simp [S, T]]

private lemma card_superset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset α} {k m : ℕ} (hA : A.card = k) (hkm : k ≤ m) :
    ((Finset.univ.powersetCard m).filter (fun B : Finset α ↦ A ⊆ B)).card =
      (Fintype.card α - k).choose (m - k) := by
  have hbij :
      ((Finset.univ.powersetCard m).filter (fun B : Finset α ↦ A ⊆ B)).card =
        ((Finset.univ \ A).powersetCard (m - k)).card := by
    refine Finset.card_bij (fun B _ ↦ B \ A) ?_ ?_ ?_
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hpow, hsub⟩
      rw [Finset.mem_powersetCard] at hpow ⊢
      refine ⟨fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hsub, hpow.2, hA]
    · intro B₁ h₁ B₂ h₂ heq
      have hs₁ := (Finset.mem_filter.mp h₁).2
      have hs₂ := (Finset.mem_filter.mp h₂).2
      rw [← Finset.sdiff_union_of_subset hs₁, heq, Finset.sdiff_union_of_subset hs₂]
    · intro C hC
      rcases Finset.mem_powersetCard.mp hC with ⟨hsub, hcard⟩
      have hdisj : Disjoint A C :=
        Finset.disjoint_left.mpr fun x hxA hxC ↦ (Finset.mem_sdiff.mp (hsub hxC)).2 hxA
      refine ⟨A ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hA, hcard]; omega
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
          fun hx ↦ ⟨Or.inr hx, fun hxA ↦ Finset.disjoint_left.mp hdisj hxA hx⟩⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, hA]

private lemma card_subset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    {B : Finset α} {k m : ℕ} (hB : B.card = m) :
    ((Finset.univ.powersetCard k).filter (fun A : Finset α ↦ A ⊆ B)).card = m.choose k := by
  have heq : (Finset.univ.powersetCard k).filter (fun A : Finset α ↦ A ⊆ B) =
      B.powersetCard k := by
    ext A; simp [Finset.mem_powersetCard, and_comm]
  rw [heq, Finset.card_powersetCard, hB]

private lemma uniformSampleMeasure_real_mono_card {n₁ n₂ k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ n₁ * n₂)
    {E : Finset (Fin n₁ × Fin n₂) → Prop}
    (hmono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → E Ω₁ → E Ω₂) :
    (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} ≤
      (Matrix.uniformSampleMeasure n₁ n₂ m).real {Ω | E Ω} := by
  classical
  rw [uniformSampleMeasure_real_eq_card_div, uniformSampleMeasure_real_eq_card_div]
  let Sk := Finset.univ.powersetCard k (α := Fin n₁ × Fin n₂)
  let Sm := Finset.univ.powersetCard m (α := Fin n₁ × Fin n₂)
  have hpair_le :
      (Sk.filter E).card * (n₁ * n₂ - k).choose (m - k) ≤
        (Sm.filter E).card * m.choose k := by
    let P := ((Sk.filter E) ×ˢ (Sm.filter E)).filter fun p ↦ p.1 ⊆ p.2
    have h1 : (Sk.filter E).card * (n₁ * n₂ - k).choose (m - k) = P.card := by
      have hcard_p : P.card = ∑ A ∈ Sk.filter E,
          ((Sm.filter E).filter fun B ↦ A ⊆ B).card := by
        dsimp [P]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_p, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hA_card : A.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hA_E : E A := (Finset.mem_filter.mp hA).2
      have hfilt : (Sm.filter E).filter (fun B ↦ A ⊆ B) = Sm.filter (fun B ↦ A ⊆ B) := by
        ext B; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hBm, _⟩, hsub⟩ ↦ ⟨hBm, hsub⟩,
          fun ⟨hBm, hsub⟩ ↦ ⟨⟨hBm, hmono A B hsub hA_E⟩, hsub⟩⟩
      rw [hfilt, card_superset_powersetCard hA_card hkm]
      simp [Fintype.card_prod]
    have h2 : P.card ≤ (Sm.filter E).card * m.choose k := by
      have hcard_p : P.card = ∑ B ∈ Sm.filter E,
          ((Sk.filter E).filter fun A ↦ A ⊆ B).card := by
        dsimp [P]
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_p]
      calc ∑ B ∈ Sm.filter E, ((Sk.filter E).filter fun A ↦ A ⊆ B).card
          ≤ ∑ B ∈ Sm.filter E, (Sk.filter fun A ↦ A ⊆ B).card :=
            Finset.sum_le_sum fun B _ ↦ Finset.card_le_card fun A hA ↦ by
              simp only [Finset.mem_filter] at hA ⊢; exact ⟨hA.1.1, hA.2⟩
        _ = ∑ _B ∈ Sm.filter E, m.choose k := Finset.sum_congr rfl fun B hB ↦
            card_subset_powersetCard (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
        _ = (Sm.filter E).card * m.choose k := by rw [Finset.sum_const, smul_eq_mul]
    exact h1.trans_le h2
  have htot : (n₁ * n₂).choose k * (n₁ * n₂ - k).choose (m - k) =
      (n₁ * n₂).choose m * m.choose k := by
    let Q := (Sk ×ˢ Sm).filter fun p ↦ p.1 ⊆ p.2
    have h1 : Q.card = (n₁ * n₂).choose k * (n₁ * n₂ - k).choose (m - k) := by
      dsimp [Q]; rw [Finset.card_filter, Finset.sum_product]
      have hsum : ∑ A ∈ Sk, ∑ B ∈ Sm, (if A ⊆ B then 1 else 0) =
          ∑ _A ∈ Sk, (n₁ * n₂ - k).choose (m - k) :=
        Finset.sum_congr rfl fun A hA ↦ by
          rw [← Finset.card_filter,
            card_superset_powersetCard (Finset.mem_powersetCard.mp hA).2 hkm]
          simp [Fintype.card_prod]
      rw [hsum, Finset.sum_const, smul_eq_mul]; simp [Sk, Finset.card_powersetCard]
    have h2 : Q.card = (n₁ * n₂).choose m * m.choose k := by
      dsimp [Q]; rw [Finset.card_filter, Finset.sum_product_right]
      have hsum : ∑ B ∈ Sm, ∑ A ∈ Sk, (if A ⊆ B then 1 else 0) =
          ∑ _B ∈ Sm, m.choose k :=
        Finset.sum_congr rfl fun B hB ↦ by
          rw [← Finset.card_filter, card_subset_powersetCard (Finset.mem_powersetCard.mp hB).2]
      rw [hsum, Finset.sum_const, smul_eq_mul]; simp [Sm, Finset.card_powersetCard]
    exact h1.symm.trans h2
  have hck_pos : (0 : ℝ) < ((n₁ * n₂).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hm))
  have hcm_pos : (0 : ℝ) < ((n₁ * n₂).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hdiff_pos : (0 : ℝ) < ((n₁ * n₂ - k).choose (m - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hck_pos hcm_pos]
  have hpair_r : (((Sk.filter E).card : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) ≤
      (((Sm.filter E).card : ℝ) * (m.choose k : ℝ)) := by exact_mod_cast hpair_le
  have htot_r : (((n₁ * n₂).choose k : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) =
      (((n₁ * n₂).choose m : ℝ) * (m.choose k : ℝ)) := by exact_mod_cast htot
  have hmul : (((Sk.filter E).card : ℝ) * ((n₁ * n₂).choose m : ℝ)) *
        ((n₁ * n₂ - k).choose (m - k) : ℝ) ≤
      (((Sm.filter E).card : ℝ) * ((n₁ * n₂).choose k : ℝ)) *
        ((n₁ * n₂ - k).choose (m - k) : ℝ) := by
    calc (((Sk.filter E).card : ℝ) * ((n₁ * n₂).choose m : ℝ)) *
          ((n₁ * n₂ - k).choose (m - k) : ℝ)
        = (((Sk.filter E).card : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) *
            ((n₁ * n₂).choose m : ℝ) := by ring
      _ ≤ (((Sm.filter E).card : ℝ) * (m.choose k : ℝ)) * ((n₁ * n₂).choose m : ℝ) :=
            mul_le_mul_of_nonneg_right hpair_r hcm_pos.le
      _ = ((Sm.filter E).card : ℝ) *
            (((n₁ * n₂).choose m : ℝ) * (m.choose k : ℝ)) := by ring
      _ = ((Sm.filter E).card : ℝ) *
            (((n₁ * n₂).choose k : ℝ) * ((n₁ * n₂ - k).choose (m - k) : ℝ)) := by
            rw [← htot_r]
      _ = (((Sm.filter E).card : ℝ) * ((n₁ * n₂).choose k : ℝ)) *
            ((n₁ * n₂ - k).choose (m - k) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hdiff_pos

private lemma exists_perm_image_eq {α : Type*} [DecidableEq α]
    (A B : Finset α) (hcard : A.card = B.card) :
    ∃ e : α ≃ α, A.image e = B := by
  have hdiff : Fintype.card {x : α // x ∈ A \ B} = Fintype.card {x : α // x ∈ B \ A} := by
    simp only [Fintype.card_coe]
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  let e₁ : {x : α // x ∈ A \ B} ≃ {x : α // x ∈ B \ A} := Fintype.equivOfCardEq hdiff
  let f : α → α := fun x ↦
    if hx : x ∈ A \ B then (e₁ ⟨x, hx⟩ : α)
    else if hx' : x ∈ B \ A then (e₁.symm ⟨x, hx'⟩ : α)
    else x
  have hf_invol : Function.Involutive f := by
    intro x
    by_cases hx : x ∈ A \ B
    · have hfx : f x = (e₁ ⟨x, hx⟩ : α) := by simp only [f, hx, ↓reduceDIte]
      have hmem : (e₁ ⟨x, hx⟩ : α) ∈ B \ A := (e₁ ⟨x, hx⟩).2
      have hnot : (e₁ ⟨x, hx⟩ : α) ∉ A \ B := fun h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hmem).1
      rw [hfx]; simp only [f, hnot, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hx' : x ∈ B \ A
      · have hfx : f x = (e₁.symm ⟨x, hx'⟩ : α) := by simp only [f, hx, hx', ↓reduceDIte]
        have hmem : (e₁.symm ⟨x, hx'⟩ : α) ∈ A \ B := (e₁.symm ⟨x, hx'⟩).2
        rw [hfx]; simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hfx : f x = x := by simp only [f, hx, hx', ↓reduceDIte]
        rw [hfx]; exact hfx
  refine ⟨hf_invol.toPerm f, ?_⟩
  ext y
  simp only [Finset.mem_image, Function.Involutive.coe_toPerm]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hxb : x ∈ B
    · have h1 : x ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hxb
      have h2 : x ∉ B \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
      have hfx : f x = x := by simp only [f, h1, h2, ↓reduceDIte]
      rwa [hfx]
    · have h1 : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
      have hfx : f x = (e₁ ⟨x, h1⟩ : α) := by simp only [f, h1, ↓reduceDIte]
      rw [hfx]; exact (Finset.mem_sdiff.mp (e₁ ⟨x, h1⟩).2).1
  · intro hy
    refine ⟨f y, ?_, hf_invol y⟩
    by_cases hya : y ∈ A
    · have h1 : y ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
      have h2 : y ∉ B \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hya
      have hfy : f y = y := by simp only [f, h1, h2, ↓reduceDIte]
      rwa [hfy]
    · have h1 : y ∉ A \ B := fun h ↦ hya (Finset.mem_sdiff.mp h).1
      have h2 : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hy, hya⟩
      have hfy : f y = (e₁.symm ⟨y, h2⟩ : α) := by simp only [f, h1, h2, ↓reduceDIte]
      rw [hfy]; exact (Finset.mem_sdiff.mp (e₁.symm ⟨y, h2⟩).2).1

private lemma card_tuples_image_eq_const {α : Type*} [Fintype α] [DecidableEq α] {m' : ℕ}
    (A B : Finset α) (hcard : A.card = B.card) :
    (Finset.univ.filter fun ω : Fin m' → α ↦ Finset.univ.image ω = A).card =
      (Finset.univ.filter fun ω : Fin m' → α ↦ Finset.univ.image ω = B).card := by
  obtain ⟨e, he⟩ := exists_perm_image_eq A B hcard
  refine Finset.card_bij (fun ω _ ↦ fun k ↦ e (ω k)) ?_ ?_ ?_
  · intro ω hω
    have him := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show Finset.univ.image (fun k ↦ e (ω k)) = (Finset.univ.image ω).image e by
      rw [Finset.image_image]; rfl, him, he]
  · intro ω₁ _ ω₂ _ hEq
    funext k; exact e.injective (congrFun hEq k)
  · intro ω hω
    have him := (Finset.mem_filter.mp hω).2
    refine ⟨fun k ↦ e.symm (ω k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      funext fun k ↦ e.apply_symm_apply (ω k)⟩
    have hA : B.image e.symm = A := by
      rw [← he, Finset.image_image]
      simp
    rw [show Finset.univ.image (fun k ↦ e.symm (ω k)) = (Finset.univ.image ω).image e.symm by
      rw [Finset.image_image]; rfl, him, hA]

/-- **Monotone coupling from sampling with replacement to fixed-size sampling**
(Recht 2011, Prop. 3.3): for any upward-closed event `E` on observation masks and any
`m' ≤ m ≤ n₁ * n₂` (`1 ≤ n₁, 1 ≤ n₂`), the probability that `m'` i.i.d. uniform draws from
`Fin n₁ × Fin n₂` land in `E` is at most `(uniformSampleMeasure n₁ n₂ m).real {Ω | E Ω}`. -/
theorem card_image_mem_div_le_uniformSampleMeasure_real {n₁ n₂ m' m : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm' : m' ≤ m) (hm : m ≤ n₁ * n₂)
    (E : Finset (Fin n₁ × Fin n₂) → Prop) [DecidablePred E]
    (hmono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → E Ω₁ → E Ω₂) :
    ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
        E (Finset.univ.image ω)).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ m') ≤
      (Matrix.uniformSampleMeasure n₁ n₂ m).real {Ω | E Ω} := by
  have hN_pos : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  let p_m : ℝ := (Matrix.uniformSampleMeasure n₁ n₂ m).real {Ω | E Ω}
  suffices hmul :
      ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          E (Finset.univ.image ω)).card : ℝ) ≤
        p_m * (((n₁ : ℝ) * (n₂ : ℝ)) ^ m') by
    rwa [div_le_iff₀ (pow_pos hN_pos m')]
  have hpart_all :
      (∑ k ∈ Finset.range (m' + 1),
        (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k).card : ℕ) = (n₁ * n₂) ^ m' := by
    rw [← Finset.card_biUnion]
    · have huniv :
          (Finset.range (m' + 1)).biUnion (fun k ↦ Finset.univ.filter
              fun ω : Fin m' → Fin n₁ × Fin n₂ ↦ (Finset.univ.image ω).card = k) =
            Finset.univ := by
        ext ω
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        refine ⟨(Finset.univ.image ω).card, ?_, rfl⟩
        exact Nat.lt_succ_of_le ((Finset.card_image_le).trans (by simp))
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hpart_E :
      (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
        E (Finset.univ.image ω)).card =
      ∑ k ∈ Finset.range (m' + 1),
        (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k ∧ E (Finset.univ.image ω)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨fun hE ↦ ⟨(Finset.univ.image ω).card,
        Nat.lt_succ_of_le ((Finset.card_image_le).trans (by simp)), rfl, hE⟩,
        fun ⟨_, _, _, hE⟩ ↦ hE⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  have hstep : ∀ k ∈ Finset.range (m' + 1),
      ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k ∧ E (Finset.univ.image ω)).card : ℝ) ≤
        p_m * ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k).card : ℝ) := by
    intro k hk
    have hkm : k ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hm'
    have hkn : k ≤ n₁ * n₂ := hkm.trans hm
    let Sk := Finset.univ.powersetCard k (α := Fin n₁ × Fin n₂)
    have hSk_ne : Sk.Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨A₀, hA₀⟩ := hSk_ne
    let ck : ℕ := (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
      Finset.univ.image ω = A₀).card
    have hfiber (A : Finset (Fin n₁ × Fin n₂)) (hA : A ∈ Sk) :
        (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          Finset.univ.image ω = A).card = ck :=
      card_tuples_image_eq_const A A₀
        ((Finset.mem_powersetCard.mp hA).2.trans (Finset.mem_powersetCard.mp hA₀).2.symm)
    have hcard_Tk :
        (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k).card = ((n₁ * n₂).choose k) * ck := by
      have hbi :
          (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
              (Finset.univ.image ω).card = k) =
            Sk.biUnion fun A ↦ Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
              Finset.univ.image ω = A := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Sk,
          Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun hc ↦ ⟨Finset.univ.image ω, hc, rfl⟩,
          fun ⟨A, hAc, hEq⟩ ↦ hEq ▸ hAc⟩
      rw [hbi, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun A hA ↦ hfiber A hA, Finset.sum_const, smul_eq_mul]
        simp [Sk, Finset.card_powersetCard]
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro ω h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hcard_TkE :
        (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          (Finset.univ.image ω).card = k ∧ E (Finset.univ.image ω)).card =
          (Sk.filter E).card * ck := by
      have hbi :
          (Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
              (Finset.univ.image ω).card = k ∧ E (Finset.univ.image ω)) =
            (Sk.filter E).biUnion fun A ↦
              Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
              Finset.univ.image ω = A := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Sk,
          Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun ⟨hc, hE⟩ ↦ ⟨Finset.univ.image ω, ⟨hc, hE⟩, rfl⟩,
          fun ⟨A, ⟨hAc, hAE⟩, hEq⟩ ↦ hEq ▸ ⟨hAc, hAE⟩⟩
      rw [hbi, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun A hA ↦ hfiber A (Finset.mem_filter.mp hA).1,
          Finset.sum_const, smul_eq_mul]
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro ω h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hcard_TkE, hcard_Tk]
    have hpk_le : (Matrix.uniformSampleMeasure n₁ n₂ k).real {Ω | E Ω} ≤ p_m :=
      uniformSampleMeasure_real_mono_card hkm hm hmono
    rw [uniformSampleMeasure_real_eq_card_div] at hpk_le
    have hch_pos : (0 : ℝ) < ((n₁ * n₂).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have h1 : ((Sk.filter E).card : ℝ) ≤ p_m * ((n₁ * n₂).choose k : ℝ) :=
      (div_le_iff₀ hch_pos).mp hpk_le
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ck]
  calc ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
          E (Finset.univ.image ω)).card : ℝ)
      = ∑ k ∈ Finset.range (m' + 1),
          ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
            (Finset.univ.image ω).card = k ∧ E (Finset.univ.image ω)).card : ℝ) := by
          rw [hpart_E]; push_cast; rfl
    _ ≤ ∑ k ∈ Finset.range (m' + 1),
          p_m * ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
            (Finset.univ.image ω).card = k).card : ℝ) :=
          Finset.sum_le_sum hstep
    _ = p_m * ∑ k ∈ Finset.range (m' + 1),
          ((Finset.univ.filter fun ω : Fin m' → Fin n₁ × Fin n₂ ↦
            (Finset.univ.image ω).card = k).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = p_m * (((n₁ : ℝ) * (n₂ : ℝ)) ^ m') := by
          congr 1; exact_mod_cast hpart_all

end SamplingCoupling

/-! ### 2. Tangent-Space Operators, Spectral Helpers, and Coherence Bounds -/

section TangentOperators

open scoped Matrix.Norms.L2Operator

/-- Orthogonal projection `P_T(Z) = U Uᵀ Z + Z V Vᵀ - U Uᵀ Z V Vᵀ` onto the tangent space
`T(M)` of the rank-`r` manifold at `M = U * diagonal σ * Vᵀ`. -/
def projT {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  U * Uᵀ * Z + Z * (V * Vᵀ) - U * Uᵀ * Z * (V * Vᵀ)

/-- Definitional equation for `projT`. -/
theorem projT_def {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V Z = U * Uᵀ * Z + Z * (V * Vᵀ) - U * Uᵀ * Z * (V * Vᵀ) := by
  unfold projT; rfl

/-- Orthogonal projection `P_{T^⊥}(Z) = (1 - U Uᵀ) Z (1 - V Vᵀ)` onto `T(M)^⊥`. -/
def projTPerp {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  (1 - U * Uᵀ) * Z * (1 - V * Vᵀ)

/-- Definitional equation for `projTPerp`. -/
theorem projTPerp_def {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projTPerp U V Z = (1 - U * Uᵀ) * Z * (1 - V * Vᵀ) := by
  unfold projTPerp; rfl

/-- Unbiased single-batch sampling operator
`R_ω(Z) = (n₁ * n₂ / s) ∑_{k : Fin s} Z_{ω(k)} E_{ω(k)}`. -/
noncomputable def samplingOp {n₁ n₂ s : ℕ} (ω : Fin s → Fin n₁ × Fin n₂)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) •
    ∑ k : Fin s, Z (ω k).1 (ω k).2 • Matrix.single (ω k).1 (ω k).2 (1 : ℝ)

/-- Definitional equation for `samplingOp`. -/
theorem samplingOp_def {n₁ n₂ s : ℕ} (ω : Fin s → Fin n₁ × Fin n₂)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    samplingOp ω Z = (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) •
      ∑ k : Fin s, Z (ω k).1 (ω k).2 • Matrix.single (ω k).1 (ω k).2 (1 : ℝ) := by
  unfold samplingOp; rfl

/-- Matrix representation of `P_T` on `ℝ^{n₁ × n₂}` indexed by `Fin n₁ × Fin n₂`. -/
def tangentProjMatrix {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun p q ↦ projT U V (Matrix.single q.1 q.2 (1 : ℝ)) p.1 p.2

/-- Definitional equation for `tangentProjMatrix`. -/
theorem tangentProjMatrix_def {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    tangentProjMatrix U V =
      Matrix.of fun p q ↦ projT U V (Matrix.single q.1 q.2 (1 : ℝ)) p.1 p.2 := by
  unfold tangentProjMatrix; rfl

/-- Matrix representation of `P_T ∘ R_ω ∘ P_T` on `ℝ^{n₁ × n₂}` indexed by
`Fin n₁ × Fin n₂`. -/
noncomputable def tangentSamplingMatrix {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (ω : Fin s → Fin n₁ × Fin n₂) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun p q ↦
    projT U V (samplingOp ω (projT U V (Matrix.single q.1 q.2 (1 : ℝ)))) p.1 p.2

/-- Definitional equation for `tangentSamplingMatrix`. -/
theorem tangentSamplingMatrix_def {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (ω : Fin s → Fin n₁ × Fin n₂) :
    tangentSamplingMatrix U V ω = Matrix.of fun p q ↦
      projT U V (samplingOp ω (projT U V (Matrix.single q.1 q.2 (1 : ℝ)))) p.1 p.2 := by
  unfold tangentSamplingMatrix; rfl

private lemma projT_add_projTPerp {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V Z + projTPerp U V Z = Z := by
  rw [projT_def, projTPerp_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

@[simp]
theorem projT_zero {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) : projT U V 0 = 0 := by
  simp [projT_def]

theorem projT_add {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V (A + B) = projT U V A + projT U V B := by
  rw [projT_def, projT_def, projT_def]
  simp only [Matrix.mul_add, Matrix.add_mul]; abel

theorem projT_sub {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V (A - B) = projT U V A - projT U V B := by
  rw [projT_def, projT_def, projT_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul]; abel

theorem projT_smul {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (c : ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V (c • A) = c • projT U V A := by
  rw [projT_def, projT_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

theorem projT_sum {ι : Type*} {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (S : Finset ι)
    (f : ι → Matrix (Fin n₁) (Fin n₂) ℝ) :
    projT U V (∑ k ∈ S, f k) = ∑ k ∈ S, projT U V (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, projT_add, ih]

theorem projTPerp_add {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    projTPerp U V (A + B) = projTPerp U V A + projTPerp U V B := by
  rw [projTPerp_def, projTPerp_def, projTPerp_def]
  simp only [Matrix.mul_add, Matrix.add_mul]

@[simp]
theorem projTPerp_zero {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) : projTPerp U V 0 = 0 := by
  simp [projTPerp_def]

theorem projT_idem {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : projT U V (projT U V Z) = projT U V Z := by
  have hPU : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have hPV : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  rw [projT_def, projT_def]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
  have h1 : U * Uᵀ * (U * Uᵀ * Z) = U * Uᵀ * Z := by rw [← Matrix.mul_assoc, hPU]
  have h2 : U * Uᵀ * (U * Uᵀ * Z * (V * Vᵀ)) = U * Uᵀ * Z * (V * Vᵀ) := by
    simp only [← Matrix.mul_assoc, hPU]
  have h3 : Z * (V * Vᵀ) * (V * Vᵀ) = Z * (V * Vᵀ) := by rw [Matrix.mul_assoc, hPV]
  have h4 : U * Uᵀ * Z * (V * Vᵀ) * (V * Vᵀ) = U * Uᵀ * Z * (V * Vᵀ) := by
    rw [Matrix.mul_assoc (U * Uᵀ * Z), hPV]
  have h5 : U * Uᵀ * (Z * (V * Vᵀ)) = U * Uᵀ * Z * (V * Vᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, h5, h4]
  abel

theorem projT_polar {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    projT U V (U * Vᵀ) = U * Vᵀ := by
  rw [projT_def]
  have h1 : U * Uᵀ * (U * Vᵀ) = U * Vᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have h2 : U * Vᵀ * (V * Vᵀ) = U * Vᵀ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
  rw [h1, h2]; abel

theorem projTPerp_projT {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : projTPerp U V (projT U V Z) = 0 := by
  have h := projT_add_projTPerp U V (projT U V Z)
  rw [projT_idem hU hV] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

private lemma trace_transpose_projT_mul {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ((projT U V A)ᵀ * B).trace = (Aᵀ * projT U V B).trace := by
  rw [projT_def, projT_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add]
  have h1 : (Aᵀ * (U * Uᵀ) * B).trace = (Aᵀ * (U * Uᵀ * B)).trace := by
    simp only [Matrix.mul_assoc]
  have h2 : (V * Vᵀ * Aᵀ * B).trace = (Aᵀ * (B * (V * Vᵀ))).trace := by
    calc (V * Vᵀ * Aᵀ * B).trace
        = ((V * Vᵀ) * (Aᵀ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Aᵀ * B) * (V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Aᵀ * (B * (V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]
  have h3 : (V * Vᵀ * (Aᵀ * (U * Uᵀ)) * B).trace =
      (Aᵀ * (U * Uᵀ * B * (V * Vᵀ))).trace := by
    calc (V * Vᵀ * (Aᵀ * (U * Uᵀ)) * B).trace
        = ((V * Vᵀ) * (Aᵀ * (U * Uᵀ) * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Aᵀ * (U * Uᵀ) * B) * (V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Aᵀ * (U * Uᵀ * B * (V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

private lemma trace_transpose_projT_projTPerp {n₁ n₂ r : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ((projT U V A)ᵀ * projTPerp U V B).trace = 0 := by
  have h := trace_transpose_projT_mul U V A (projTPerp U V B)
  have h0 : projT U V (projTPerp U V B) = 0 := by
    have hsum := projT_add_projTPerp U V B
    have := congrArg (projT U V) hsum
    rw [projT_add, projT_idem hU hV] at this
    exact add_left_cancel (this.trans (add_zero _).symm)
  rw [h, h0, Matrix.mul_zero, Matrix.trace_zero]

private lemma toEuclideanLin_apply_ofLp' {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (i : α) :
    (A.toEuclideanLin x).ofLp i = (A.mulVec x.ofLp) i := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma norm_toEuclideanLin_le' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [Matrix.l2_opNorm_def] using
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x

private lemma norm_orth_proj_compl_le' {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖((1 : Matrix (Fin n) (Fin n) ℝ) - U * Uᵀ).toEuclideanLin x‖ ≤ ‖x‖ := by
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - U * Uᵀ
  let y := Q.toEuclideanLin x
  have hQ_symm : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, Matrix.transpose_mul]
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, sub_self, sub_zero]
  have hsq : ‖y‖ ^ 2 = inner ℝ x y := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm]
    have hmul : Q.toEuclideanLin (Q.toEuclideanLin x) = (Q * Q).toEuclideanLin x := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]
    rw [hmul, hQ_idem]
  nlinarith [real_inner_le_norm x y, norm_nonneg x, norm_nonneg y]

theorem l2_opNorm_projTPerp_le {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) : ‖projTPerp U V A‖ ≤ ‖A‖ := by
  rw [projTPerp_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
  have hmul : (((1 : Matrix (Fin n₁) (Fin n₁) ℝ) - U * Uᵀ) * A *
      ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) - V * Vᵀ)).toEuclideanLin y =
      ((1 - U * Uᵀ).toEuclideanLin (A.toEuclideanLin ((1 - V * Vᵀ).toEuclideanLin y))) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2),
      Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply, LinearMap.comp_apply]
  change ‖(((1 : Matrix (Fin n₁) (Fin n₁) ℝ) - U * Uᵀ) * A *
      ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) - V * Vᵀ)).toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖
  rw [hmul]
  exact (norm_orth_proj_compl_le' hU _).trans
    ((norm_toEuclideanLin_le' A _).trans
      (mul_le_mul_of_nonneg_left (norm_orth_proj_compl_le' hV y) (norm_nonneg A)))

theorem matrix_eq_sum_single {n₁ n₂ : ℕ} (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Z = ∑ p : Fin n₁ × Fin n₂, Z p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_and]
  simp

theorem tangentProjMatrix_mulVec {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    (p : Fin n₁ × Fin n₂) :
    (tangentProjMatrix U V).mulVec (fun q ↦ Z q.1 q.2) p = projT U V Z p.1 p.2 := by
  conv_rhs => rw [matrix_eq_sum_single Z, projT_sum]
  rw [Matrix.mulVec, dotProduct, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tangentProjMatrix_def, Matrix.of_apply, projT_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem tangentProjMatrix_symm {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    (tangentProjMatrix U V)ᵀ = tangentProjMatrix U V := by
  ext p q
  rw [Matrix.transpose_apply, tangentProjMatrix_def, Matrix.of_apply, Matrix.of_apply]
  have h1 (A : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin n₁ × Fin n₂) :
      ((Matrix.single a.1 a.2 (1 : ℝ))ᵀ * A).trace = A a.1 a.2 := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
    simp only [Matrix.single, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_and]
    simp
  calc projT U V (Matrix.single p.1 p.2 (1 : ℝ)) q.1 q.2
      = ((Matrix.single q.1 q.2 (1 : ℝ))ᵀ *
          projT U V (Matrix.single p.1 p.2 (1 : ℝ))).trace := (h1 _ q).symm
    _ = ((projT U V (Matrix.single q.1 q.2 (1 : ℝ)))ᵀ *
          Matrix.single p.1 p.2 (1 : ℝ)).trace := (trace_transpose_projT_mul U V _ _).symm
    _ = ((Matrix.single p.1 p.2 (1 : ℝ))ᵀ *
          projT U V (Matrix.single q.1 q.2 (1 : ℝ))).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = projT U V (Matrix.single q.1 q.2 (1 : ℝ)) p.1 p.2 := h1 _ p

theorem tangentProjMatrix_mul_self {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    tangentProjMatrix U V * tangentProjMatrix U V = tangentProjMatrix U V := by
  ext p q
  rw [Matrix.mul_apply]
  have h := tangentProjMatrix_mulVec U V (projT U V (Matrix.single q.1 q.2 1)) p
  rw [projT_idem hU hV] at h
  simpa [Matrix.mulVec, dotProduct, tangentProjMatrix_def] using h

theorem sum_sq_tangentProjMatrix_eq_diag {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (a : Fin n₁ × Fin n₂) :
    ∑ p : Fin n₁ × Fin n₂, (tangentProjMatrix U V p a) ^ 2 = tangentProjMatrix U V a a := by
  have h := congrFun (congrFun (tangentProjMatrix_mul_self hU hV) a) a
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsym := congrFun (congrFun (tangentProjMatrix_symm U V) a) p
  rw [Matrix.transpose_apply] at hsym
  rw [sq, ← hsym]

theorem tangentProjMatrix_diag_le {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (a : Fin n₁ × Fin n₂) :
    tangentProjMatrix U V a a ≤
      2 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hUU : U * Uᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hVV : V * Vᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [tangentProjMatrix_def, Matrix.of_apply, projT_def, hUU, hVV]
    simp
  rw [tangentProjMatrix_def, Matrix.of_apply, projT_def]
  have h1 : (U * Uᵀ * Matrix.single a.1 a.2 (1 : ℝ)) a.1 a.2 = (U * Uᵀ) a.1 a.1 := by
    simp [Matrix.mul_apply, Matrix.single]
  have h2 : (Matrix.single a.1 a.2 (1 : ℝ) * (V * Vᵀ)) a.1 a.2 = (V * Vᵀ) a.2 a.2 := by
    simp [Matrix.mul_apply, Matrix.single]
  have h3 : (U * Uᵀ * Matrix.single a.1 a.2 (1 : ℝ) * (V * Vᵀ)) a.1 a.2 =
      (U * Uᵀ) a.1 a.1 * (V * Vᵀ) a.2 a.2 := by
    rw [Matrix.mul_apply]
    have hstep (j : Fin n₂) :
        (U * Uᵀ * Matrix.single a.1 a.2 (1 : ℝ)) a.1 j =
          if j = a.2 then (U * Uᵀ) a.1 a.1 else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : j = a.2
      · subst hj; simp [Matrix.single]
      · simp [Matrix.single, hj, Ne.symm hj]
    simp [hstep]
  have hUnn : 0 ≤ (U * Uᵀ) a.1 a.1 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
  have hVnn : 0 ≤ (V * Vᵀ) a.2 a.2 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
  have hval : (U * Uᵀ * Matrix.single a.1 a.2 (1 : ℝ) +
      Matrix.single a.1 a.2 (1 : ℝ) * (V * Vᵀ) -
      U * Uᵀ * Matrix.single a.1 a.2 (1 : ℝ) * (V * Vᵀ)) a.1 a.2 =
      (U * Uᵀ) a.1 a.1 + (V * Vᵀ) a.2 a.2 - (U * Uᵀ) a.1 a.1 * (V * Vᵀ) a.2 a.2 := by
    simp only [Matrix.sub_apply, Matrix.add_apply, h1, h2, h3]
  rw [hval]
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hU_le : (U * Uᵀ) a.1 a.1 ≤ μ₀ * (r : ℝ) / (n₁ : ℝ) :=
    (le_div_iff₀ hn₁_pos).mpr (by linarith [hU_coh a.1])
  have hV_le : (V * Vᵀ) a.2 a.2 ≤ μ₀ * (r : ℝ) / (n₂ : ℝ) :=
    (le_div_iff₀ hn₂_pos).mpr (by linarith [hV_coh a.2])
  have hsum_le :
      (U * Uᵀ) a.1 a.1 + (V * Vᵀ) a.2 a.2 - (U * Uᵀ) a.1 a.1 * (V * Vᵀ) a.2 a.2 ≤
      μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ) := by
    nlinarith [mul_nonneg hUnn hVnn]
  refine hsum_le.trans ?_
  have hmax₁ : (n₁ : ℝ) ≤ (max n₁ n₂ : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hmax₂ : (n₂ : ℝ) ≤ (max n₁ n₂ : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  have hμ₀_nn : 0 ≤ μ₀ := by
    have := hU_coh a.1
    nlinarith [mul_nonneg hn₁_pos.le hUnn]
  rw [div_add_div _ _ hn₁_pos.ne' hn₂_pos.ne',
    div_le_div_iff_of_pos_right (mul_pos hn₁_pos hn₂_pos)]
  nlinarith [mul_nonneg hμ₀_nn (Nat.cast_nonneg (α := ℝ) r)]

theorem abs_tangentProjMatrix_le {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (p a : Fin n₁ × Fin n₂) :
    |tangentProjMatrix U V p a| ≤
      2 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  let P := tangentProjMatrix U V
  have hpa : P p a = ∑ q : Fin n₁ × Fin n₂, P q p * P q a := by
    have h := congrFun (congrFun (tangentProjMatrix_mul_self hU hV) p) a
    rw [Matrix.mul_apply] at h
    dsimp only [P]
    rw [← h]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsym := congrFun (congrFun (tangentProjMatrix_symm U V) p) q
    rw [Matrix.transpose_apply] at hsym
    rw [hsym]
  have hcs : (P p a) ^ 2 ≤ (∑ q, (P q p) ^ 2) * (∑ q, (P q a) ^ 2) := by
    rw [hpa]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n₁ × Fin n₂)))
        (fun q ↦ P q p) (fun q ↦ P q a)
  rw [sum_sq_tangentProjMatrix_eq_diag hU hV p, sum_sq_tangentProjMatrix_eq_diag hU hV a] at hcs
  let B := 2 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))
  have hp_nn : 0 ≤ P p p := by
    dsimp only [P]
    rw [← sum_sq_tangentProjMatrix_eq_diag hU hV p]
    exact Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have ha_nn : 0 ≤ P a a := by
    dsimp only [P]
    rw [← sum_sq_tangentProjMatrix_eq_diag hU hV a]
    exact Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hp_le : P p p ≤ B := tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh p
  have ha_le : P a a ≤ B := tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh a
  have hB_nn : 0 ≤ B := hp_nn.trans hp_le
  have hsq : (P p a) ^ 2 ≤ B ^ 2 :=
    hcs.trans (by rw [sq]; exact mul_le_mul hp_le ha_le ha_nn hB_nn)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hB_nn)

theorem tangentSamplingMatrix_eq_sum {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (ω : Fin s → Fin n₁ × Fin n₂) :
    tangentSamplingMatrix U V ω =
      (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) •
        ∑ k : Fin s,
          Matrix.vecMulVec (fun p ↦ tangentProjMatrix U V p (ω k))
            (fun q ↦ tangentProjMatrix U V q (ω k)) := by
  ext p q
  rw [tangentSamplingMatrix_def, Matrix.of_apply, samplingOp_def, projT_smul, projT_sum,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [projT_smul, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  have hsym := congrFun (congrFun (tangentProjMatrix_symm U V) q) (ω k)
  rw [Matrix.transpose_apply] at hsym
  rw [← hsym]
  simp only [tangentProjMatrix_def, Matrix.of_apply, mul_comm]

theorem tangentSamplingMatrix_mulVec {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (ω : Fin s → Fin n₁ × Fin n₂)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) (p : Fin n₁ × Fin n₂) :
    (tangentSamplingMatrix U V ω).mulVec (fun q ↦ Z q.1 q.2) p =
      projT U V (samplingOp ω (projT U V Z)) p.1 p.2 := by
  have hsamp_sum (S : Finset (Fin n₁ × Fin n₂))
      (f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ) :
      samplingOp ω (∑ i ∈ S, f i) = ∑ i ∈ S, samplingOp ω (f i) := by
    induction S using Finset.induction_on with
    | empty => simp [samplingOp_def]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [samplingOp_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  have hsamp_smul (c : ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
      samplingOp ω (c • A) = c • samplingOp ω A := by
    rw [samplingOp_def, samplingOp_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdecomp : projT U V (samplingOp ω (projT U V Z)) =
      ∑ q : Fin n₁ × Fin n₂,
        Z q.1 q.2 • projT U V (samplingOp ω (projT U V (Matrix.single q.1 q.2 (1 : ℝ)))) := by
    conv_lhs => rw [matrix_eq_sum_single Z, projT_sum]
    rw [hsamp_sum, projT_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [projT_smul, hsamp_smul, projT_smul]
  rw [hdecomp, Matrix.mulVec, dotProduct, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tangentSamplingMatrix_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem samplingOp_supp {n₁ n₂ s : ℕ} (ω : Fin s → Fin n₁ × Fin n₂)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) {i : Fin n₁} {j : Fin n₂}
    (hnot : (i, j) ∉ Finset.univ.image ω) :
    samplingOp ω Z i j = 0 := by
  rw [samplingOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  convert mul_zero _
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : ω k ≠ (i, j) := fun h ↦ hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.single]
  by_cases hi : (ω k).1 = i
  · have hj : (ω k).2 ≠ j := fun hj ↦ hne (Prod.ext hi hj)
    simp [Matrix.of_apply, hi, hj]
  · simp [Matrix.of_apply, hi]

theorem l2_opNorm_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ‖A‖ ≤ ‖B‖ := by
  have hAh : A.IsHermitian := hA.isHermitian
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  have hcoeff := hAh.eigenvectorBasis.sum_repr' x
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : n, (hAh.eigenvectorBasis.repr x i) ^ 2 := by
    rw [← hAh.eigenvectorBasis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  have hAx : A.toEuclideanLin x =
      ∑ i : n,
        (hAh.eigenvalues i * hAh.eigenvectorBasis.repr x i) • hAh.eigenvectorBasis i := by
    conv_lhs => rw [← hcoeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← hAh.eigenvectorBasis.repr_apply_apply x i, mul_comm, mul_smul]
    congr 1
    apply PiLp.ext; intro j
    simpa [toEuclideanLin_apply_ofLp'] using congrFun (hAh.mulVec_eigenvectorBasis i) j
  have hnorm_Ax : ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ i : n, (hAh.eigenvalues i * hAh.eigenvectorBasis.repr x i) ^ 2 := by
    have hrepr : hAh.eigenvectorBasis.repr (A.toEuclideanLin x) =
        WithLp.toLp 2 (fun i : n ↦ hAh.eigenvalues i * hAh.eigenvectorBasis.repr x i) := by
      rw [hAx, map_sum]
      apply PiLp.ext; intro j
      simp [map_smul, hAh.eigenvectorBasis.repr_self, Pi.single_apply]
    rw [← hAh.eigenvectorBasis.repr.norm_map, hrepr, EuclideanSpace.real_norm_sq_eq]
  have heig (i : n) : |hAh.eigenvalues i| ≤ ‖B‖ := by
    let v : EuclideanSpace ℝ n := hAh.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hAh.eigenvectorBasis.orthonormal.1 i
    have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq v
      rw [hv_norm, one_pow] at h
      simpa [dotProduct, sq] using h.symm
    have hAv : star v.ofLp ⬝ᵥ A.mulVec v.ofLp = hAh.eigenvalues i := by
      rw [show A.mulVec v.ofLp = hAh.eigenvalues i • v.ofLp from hAh.mulVec_eigenvectorBasis i,
        dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have hge0 : 0 ≤ hAh.eigenvalues i := by
      rw [← hAv]; exact hA.dotProduct_mulVec_nonneg v.ofLp
    have hleB : hAh.eigenvalues i ≤ star v.ofLp ⬝ᵥ B.mulVec v.ofLp := by
      have hsub := hBA.dotProduct_mulVec_nonneg v.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, hAv] at hsub
      linarith
    have hB_inner : star v.ofLp ⬝ᵥ B.mulVec v.ofLp = inner ℝ v (B.toEuclideanLin v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [toEuclideanLin_apply_ofLp', dotProduct, mul_comm]
    have hB_le : star v.ofLp ⬝ᵥ B.mulVec v.ofLp ≤ ‖B‖ := by
      rw [hB_inner]
      calc inner ℝ v (B.toEuclideanLin v)
          ≤ ‖v‖ * ‖B.toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖B‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le' B v) (norm_nonneg _)
        _ = ‖B‖ := by rw [hv_norm]; ring
    rw [abs_of_nonneg hge0]
    exact hleB.trans hB_le
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
    rw [hnorm_Ax, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have h1 : (hAh.eigenvalues i) ^ 2 ≤ ‖B‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg B) (norm_nonneg x))).2

theorem l2_opNorm_vecMulVec_self_le {n : Type*} [Fintype n] [DecidableEq n] (u : n → ℝ) :
    ‖Matrix.vecMulVec u u‖ ≤ ∑ i : n, (u i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : n, (u i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
  have hcs : (∑ j : n, u j * x.ofLp j) ^ 2 ≤ (∑ j : n, (u j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset n)) u (fun j ↦ x.ofLp j)
  have hsq :
      ‖(Matrix.vecMulVec u u).toEuclideanLin x‖ ^ 2 ≤ ((∑ i : n, (u i) ^ 2) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hlin (i : n) :
        ((Matrix.vecMulVec u u).toEuclideanLin x).ofLp i = u i * ∑ j : n, u j * x.ofLp j := by
      rw [toEuclideanLin_apply_ofLp', Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vecMulVec_apply, mul_assoc]
    calc ∑ i : n, (((Matrix.vecMulVec u u).toEuclideanLin x).ofLp i) ^ 2
        = ∑ i : n, (u i) ^ 2 * (∑ j : n, u j * x.ofLp j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hlin i, mul_pow]
      _ = (∑ i : n, (u i) ^ 2) * (∑ j : n, u j * x.ofLp j) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : n, (u i) ^ 2) * ((∑ j : n, (u j) ^ 2) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hnn
      _ = ((∑ i : n, (u i) ^ 2) * ‖x‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hnn (norm_nonneg x))).2

theorem l2_opNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    ‖Matrix.diagonal d‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [toEuclideanLin_apply_ofLp', Matrix.mulVec_diagonal, mul_pow]
    have h1 : (d i) ^ 2 ≤ c ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hc (norm_nonneg x))).2

theorem l2_opNorm_single_one_le {n₁ n₂ : ℕ} (i₀ : Fin n₁) (j₀ : Fin n₂) :
    ‖Matrix.single i₀ j₀ (1 : ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖(Matrix.single i₀ j₀ (1 : ℝ)).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hlin (i : Fin n₁) :
        ((Matrix.single i₀ j₀ (1 : ℝ)).toEuclideanLin x).ofLp i =
          if i = i₀ then x.ofLp j₀ else 0 := by
      rw [toEuclideanLin_apply_ofLp', Matrix.mulVec, dotProduct]
      by_cases hi : i = i₀
      · subst hi; simp [Matrix.single]
      · simp [Matrix.single, hi, Ne.symm hi]
    simp_rw [hlin]
    simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.single_le_sum (f := fun j : Fin n₂ ↦ (x.ofLp j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

theorem l2_opNorm_le_sqrt_sum_sq {n₁ n₂ : ℕ} (Z : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ‖Z‖ ≤ Real.sqrt (∑ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖Z.toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hnn,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [toEuclideanLin_apply_ofLp', Matrix.mulVec, dotProduct]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n₂)))
        (fun j ↦ Z i j) (fun j ↦ x.ofLp j)
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).2

theorem l2_opNorm_fin_one (c : ℝ) :
    ‖Matrix.of fun (_ _ : Fin 1) ↦ c‖ = |c| := by
  refine le_antisymm ?_ ?_
  · have h := l2_opNorm_diagonal_le (fun _ : Fin 1 ↦ c) (abs_nonneg c) (fun _ ↦ le_rfl)
    have heq : (Matrix.of fun (_ _ : Fin 1) ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
      ext i j; fin_cases i; fin_cases j; simp
    rwa [heq]
  · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e]
      nlinarith [norm_nonneg e]
    have hle := norm_toEuclideanLin_le' (Matrix.of fun (_ _ : Fin 1) ↦ c) e
    have hval : ‖(Matrix.of fun (_ _ : Fin 1) ↦ c).toEuclideanLin e‖ = |c| := by
      have hsq : ‖(Matrix.of fun (_ _ : Fin 1) ↦ c).toEuclideanLin e‖ ^ 2 = |c| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Matrix.mulVec, dotProduct, e]
      nlinarith [norm_nonneg ((Matrix.of fun (_ _ : Fin 1) ↦ c).toEuclideanLin e), abs_nonneg c]
    rw [hval, he, mul_one] at hle
    exact hle

theorem l2_opNorm_tangentProjMatrix_le_one {n₁ n₂ r : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖tangentProjMatrix U V‖ ≤ 1 := by
  let P := tangentProjMatrix U V
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖P.toEuclideanLin x‖ ≤ ‖x‖
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 = inner ℝ x (P.toEuclideanLin x) := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, tangentProjMatrix_symm]
    have hmul : P.toEuclideanLin (P.toEuclideanLin x) = (P * P).toEuclideanLin x := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]
    rw [hmul, tangentProjMatrix_mul_self hU hV]
  nlinarith [real_inner_le_norm x (P.toEuclideanLin x), norm_nonneg x,
    norm_nonneg (P.toEuclideanLin x)]

theorem posSemidef_vecMulVec_self {n : Type*} (u : n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change (Matrix.vecMulVec u u)ᴴ = Matrix.vecMulVec u u
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.vecMulVec u u i j * xj) =
        (x.sum fun i xi ↦ u i * xi) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact sq_nonneg _

end TangentOperators

/-! ### 3. Deterministic Approximate Dual-Certificate Uniqueness -/

section ApproxDualCertificate

open scoped Matrix.Norms.L2Operator

private lemma sqrt_trace_transpose_mul_le_nuclearNorm {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Real.sqrt ((Aᵀ * A).trace) ≤ Matrix.nuclearNorm A := by
  open scoped Matrix.Norms.Frobenius in
  have h1 := Matrix.frobenius_norm_le_nuclearNorm A
  have h2 : (Aᵀ * A).trace = ‖A‖ ^ 2 := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_self_eq_norm_sq]
  rw [h2, Real.sqrt_sq (norm_nonneg A)]
  exact h1

theorem trace_transpose_mul_eq_sum_sq {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (Aᵀ * A).trace = ∑ p : Fin n₁ × Fin n₂, (A p.1 p.2) ^ 2 := by
  rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma abs_trace_transpose_mul_le_frob {n₁ n₂ : ℕ}
    (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    |(Aᵀ * B).trace| ≤ Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Bᵀ * B).trace) := by
  have htr : (Aᵀ * B).trace = ∑ p : Fin n₁ × Fin n₂, A p.1 p.2 * B p.1 p.2 := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
      Fintype.sum_prod_type]
  have hcs : ((Aᵀ * B).trace) ^ 2 ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
    rw [htr, trace_transpose_mul_eq_sum_sq A, trace_transpose_mul_eq_sum_sq B]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n₁ × Fin n₂)))
        (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  have hA : 0 ≤ (Aᵀ * A).trace := by
    rw [trace_transpose_mul_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ (Bᵀ * B).trace := by
    rw [trace_transpose_mul_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ((Aᵀ * B).trace) ^ 2 ≤
      (Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Bᵀ * B).trace)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- **Deterministic approximate dual-certificate uniqueness** (Gross 2011; Recht 2011):
if `M = U * diagonal σ * Vᵀ` is a positive compact SVD (`1 ≤ n₁, n₂`, `n = max n₁ n₂`),
`ω₀ : Fin s → Fin n₁ × Fin n₂` (`1 ≤ s`) has image inside `Ω`,
`‖tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V‖ ≤ 1 / 2`, and `Y` is supported on `Ω`
with `‖projT U V Y - U * Vᵀ‖_F ≤ 1 / (8 n)` and `‖projTPerp U V Y‖ ≤ 1 / 2`, then `M` is the
nuclear-norm completion minimizer for `(M, Ω)`. -/
theorem isNuclearCompletionMinimizer_iff_eq_of_approxDualCert {n₁ n₂ r s : ℕ}
    {Ω : Set (Fin n₁ × Fin n₂)} {M X Y : Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {σ : Fin r → ℝ}
    {ω₀ : Fin s → Fin n₁ × Fin n₂}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hs : 1 ≤ s)
    (hsvd : Matrix.IsPosCompactSVD U σ V M)
    (hω₀_sub : ∀ k : Fin s, ω₀ k ∈ Ω)
    (hrip : ‖tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V‖ ≤ 1 / 2)
    (hY_supp : ∀ i j, (i, j) ∉ Ω → Y i j = 0)
    (hY_T : Real.sqrt (((projT U V Y - U * Vᵀ)ᵀ * (projT U V Y - U * Vᵀ)).trace) ≤
      1 / (8 * (max n₁ n₂ : ℝ)))
    (hY_perp : ‖projTPerp U V Y‖ ≤ 1 / 2) :
    Matrix.IsNuclearCompletionMinimizer Ω M X ↔ X = M := by
  rcases hsvd with ⟨hU, hV, hσ, hM⟩
  have hstrict : ∀ Z : Matrix (Fin n₁) (Fin n₂) ℝ,
      Matrix.AgreesOnMask Ω Z M → Z ≠ M → Matrix.nuclearNorm M < Matrix.nuclearNorm Z := by
    intro Z hZ hne
    let H : Matrix (Fin n₁) (Fin n₂) ℝ := Z - M
    let HT : Matrix (Fin n₁) (Fin n₂) ℝ := projT U V H
    let Hperp : Matrix (Fin n₁) (Fin n₂) ℝ := projTPerp U V H
    have hH_decomp : HT + Hperp = H := projT_add_projTPerp U V H
    have hH_vanish : ∀ i j, (i, j) ∈ Ω → H i j = 0 :=
      fun i j hij ↦ sub_eq_zero.mpr (hZ i j hij)
    have hN_pos : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hHT_frob_le :
        Real.sqrt ((HTᵀ * HT).trace) ≤
          2 * (max n₁ n₂ : ℝ) * Matrix.nuclearNorm Hperp := by
      let coeff : Fin n₁ × Fin n₂ → ℝ := fun p ↦
        (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) *
          ((Finset.univ.filter fun k : Fin s ↦ ω₀ k = p).card : ℝ)
      have hcoeff_nn (p : Fin n₁ × Fin n₂) : 0 ≤ coeff p := by dsimp [coeff]; positivity
      have hcoeff_le (p : Fin n₁ × Fin n₂) : coeff p ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
        dsimp [coeff]
        have hc : ((Finset.univ.filter fun k : Fin s ↦ ω₀ k = p).card : ℝ) ≤
            (s : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
        calc (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) *
              ((Finset.univ.filter fun k : Fin s ↦ ω₀ k = p).card : ℝ)
            ≤ (((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) * (s : ℝ) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (n₁ : ℝ) * (n₂ : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
      have hquad_eq :
          (HTᵀ * projT U V (samplingOp ω₀ HT)).trace =
            ∑ p : Fin n₁ × Fin n₂, coeff p * (HT p.1 p.2) ^ 2 := by
        rw [← trace_transpose_projT_mul U V HT (samplingOp ω₀ HT), projT_idem hU hV]
        rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
          Fintype.sum_prod_type]
        rw [samplingOp_def]
        have hstep (p : Fin n₁ × Fin n₂) :
            ((((n₁ : ℝ) * (n₂ : ℝ)) / (s : ℝ)) •
              ∑ k : Fin s,
                HT (ω₀ k).1 (ω₀ k).2 • Matrix.single (ω₀ k).1 (ω₀ k).2 (1 : ℝ)) p.1 p.2 =
              coeff p * HT p.1 p.2 := by
          rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          dsimp [coeff]; rw [mul_assoc]; congr 1
          have hterm (k : Fin s) :
              (HT (ω₀ k).1 (ω₀ k).2 •
                Matrix.single (ω₀ k).1 (ω₀ k).2 (1 : ℝ)) p.1 p.2 =
                if ω₀ k = p then HT p.1 p.2 else 0 := by
            rw [Matrix.smul_apply, smul_eq_mul, Matrix.single]
            by_cases hkp : ω₀ k = p
            · subst hkp; simp [Matrix.of_apply]
            · by_cases h1 : (ω₀ k).1 = p.1
              · have h2 : (ω₀ k).2 ≠ p.2 := fun h2 ↦ hkp (Prod.ext h1 h2)
                simp [Matrix.of_apply, hkp, h1, h2]
              · simp [Matrix.of_apply, hkp, h1]
          calc ∑ k : Fin s,
                (HT (ω₀ k).1 (ω₀ k).2 •
                  Matrix.single (ω₀ k).1 (ω₀ k).2 (1 : ℝ)) p.1 p.2
              = ∑ k : Fin s, if ω₀ k = p then HT p.1 p.2 else 0 :=
                Finset.sum_congr rfl fun k _ ↦ hterm k
            _ = ((Finset.univ.filter fun k : Fin s ↦ ω₀ k = p).card : ℝ) * HT p.1 p.2 := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hs := hstep (i, j)
        dsimp only at hs ⊢
        change HT i j * _ = coeff (i, j) * HT i j ^ 2
        rw [hs]; ring
      have hquad_ge : (1 / 2 : ℝ) * (HTᵀ * HT).trace ≤
          (HTᵀ * projT U V (samplingOp ω₀ HT)).trace := by
        let v : EuclideanSpace ℝ (Fin n₁ × Fin n₂) := WithLp.toLp 2 (fun p ↦ HT p.1 p.2)
        have hv_sq : ‖v‖ ^ 2 = (HTᵀ * HT).trace := by
          rw [EuclideanSpace.real_norm_sq_eq, trace_transpose_mul_eq_sum_sq]
        have hdiff_inner :
            (HTᵀ * projT U V (samplingOp ω₀ HT)).trace - (HTᵀ * HT).trace =
              inner ℝ v
                ((tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V).toEuclideanLin v) := by
          have h1 : (HTᵀ * projT U V (samplingOp ω₀ HT)).trace =
              ∑ p : Fin n₁ × Fin n₂, HT p.1 p.2 *
                ((tangentSamplingMatrix U V ω₀).mulVec (fun q ↦ HT q.1 q.2) p) := by
            rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [tangentSamplingMatrix_mulVec, projT_idem hU hV]
          have h2 : (HTᵀ * HT).trace =
              ∑ p : Fin n₁ × Fin n₂, HT p.1 p.2 *
                ((tangentProjMatrix U V).mulVec (fun q ↦ HT q.1 q.2) p) := by
            rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [tangentProjMatrix_mulVec, projT_idem hU hV]
          rw [h1, h2, ← Finset.sum_sub_distrib, EuclideanSpace.inner_eq_star_dotProduct]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [star_trivial, toEuclideanLin_apply_ofLp', Matrix.sub_mulVec, Pi.sub_apply, v]
          ring
        have hbound : |inner ℝ v
            ((tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V).toEuclideanLin v)| ≤
            (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
          calc |inner ℝ v
                ((tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V).toEuclideanLin v)|
              ≤ ‖v‖ *
                  ‖(tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V).toEuclideanLin v‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖v‖ *
                  (‖tangentSamplingMatrix U V ω₀ - tangentProjMatrix U V‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le' _ v) (norm_nonneg v)
            _ ≤ ‖v‖ * ((1 / 2 : ℝ) * ‖v‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrip (norm_nonneg v))
                  (norm_nonneg v)
            _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
        rw [← hdiff_inner, hv_sq] at hbound
        linarith [(abs_le.mp hbound).1]
      have hquad_le : ∑ p : Fin n₁ × Fin n₂, coeff p * (HT p.1 p.2) ^ 2 ≤
          ((n₁ : ℝ) * (n₂ : ℝ)) * (Hperpᵀ * Hperp).trace := by
        rw [trace_transpose_mul_eq_sum_sq Hperp, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hmem : p ∈ Finset.univ.image ω₀
        · rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          have hpΩ : p ∈ Ω := hk ▸ hω₀_sub k
          have hsum0 : HT p.1 p.2 + Hperp p.1 p.2 = 0 := by
            have := congrFun (congrFun hH_decomp p.1) p.2
            rw [Matrix.add_apply, hH_vanish p.1 p.2 hpΩ] at this; exact this
          have hsq_eq : (HT p.1 p.2) ^ 2 = (Hperp p.1 p.2) ^ 2 := by
            have : HT p.1 p.2 = -Hperp p.1 p.2 := by linarith
            rw [this, neg_sq]
          rw [hsq_eq]
          exact mul_le_mul_of_nonneg_right (hcoeff_le p) (sq_nonneg _)
        · have hc0 : coeff p = 0 := by
            dsimp [coeff]
            have hfilt : (Finset.univ.filter fun k : Fin s ↦ ω₀ k = p) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              exact fun hk ↦ hmem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
            rw [hfilt]; simp
          rw [hc0, zero_mul]
          exact mul_nonneg hN_pos.le (sq_nonneg _)
      have hsq_HT : (HTᵀ * HT).trace ≤
          (2 * (max n₁ n₂ : ℝ)) ^ 2 * (Hperpᵀ * Hperp).trace := by
        have hN_le : 2 * ((n₁ : ℝ) * (n₂ : ℝ)) ≤ (2 * (max n₁ n₂ : ℝ)) ^ 2 := by
          have h1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℝ) := by
            exact_mod_cast le_max_left n₁ n₂
          have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℝ) := by
            exact_mod_cast le_max_right n₁ n₂
          have hnn : (0 : ℝ) ≤ (max n₁ n₂ : ℝ) := by positivity
          nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hnn]
        have hHp_nn : 0 ≤ (Hperpᵀ * Hperp).trace := by
          rw [trace_transpose_mul_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : (HTᵀ * HT).trace ≤
            2 * ((n₁ : ℝ) * (n₂ : ℝ)) * (Hperpᵀ * Hperp).trace := by
          linarith [hquad_ge, hquad_eq, hquad_le]
        exact h1.trans (mul_le_mul_of_nonneg_right hN_le hHp_nn)
      have hsqrt_le : Real.sqrt ((HTᵀ * HT).trace) ≤
          2 * (max n₁ n₂ : ℝ) * Real.sqrt ((Hperpᵀ * Hperp).trace) := by
        calc Real.sqrt ((HTᵀ * HT).trace)
            ≤ Real.sqrt ((2 * (max n₁ n₂ : ℝ)) ^ 2 * (Hperpᵀ * Hperp).trace) :=
              Real.sqrt_le_sqrt hsq_HT
          _ = Real.sqrt ((2 * (max n₁ n₂ : ℝ)) ^ 2) * Real.sqrt ((Hperpᵀ * Hperp).trace) :=
              Real.sqrt_mul (sq_nonneg _) _
          _ = 2 * (max n₁ n₂ : ℝ) * Real.sqrt ((Hperpᵀ * Hperp).trace) := by
              rw [Real.sqrt_sq (by positivity)]
      exact hsqrt_le.trans (mul_le_mul_of_nonneg_left
        (sqrt_trace_transpose_mul_le_nuclearNorm Hperp) (by positivity))
    have hHperp_pos : 0 < Matrix.nuclearNorm Hperp := by
      refine lt_of_le_of_ne (Matrix.nuclearNorm_nonneg Hperp) (Ne.symm fun h0 ↦ ?_)
      have hHp0 : Hperp = 0 := Matrix.nuclearNorm_eq_zero_iff.mp h0
      rw [h0, mul_zero] at hHT_frob_le
      have hHT_tr0 : (HTᵀ * HT).trace = 0 := by
        have hnn : 0 ≤ (HTᵀ * HT).trace := by
          rw [trace_transpose_mul_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsq0 : Real.sqrt ((HTᵀ * HT).trace) = 0 :=
          le_antisymm hHT_frob_le (Real.sqrt_nonneg _)
        rw [← Real.sq_sqrt hnn, hsq0]; ring
      have hHT0 : HT = 0 := by
        rw [trace_transpose_mul_eq_sum_sq] at hHT_tr0
        ext i j
        have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg (HT p.1 p.2))).mp
          hHT_tr0 (i, j) (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp hij
      have hH0 : H = 0 := by rw [← hH_decomp, hHT0, hHp0, add_zero]
      exact hne (sub_eq_zero.mp hH0)
    obtain ⟨W₀, hW₀_norm, hW₀_tr⟩ := Matrix.exists_polar_factor_trace_eq Hperp
    let W₁ : Matrix (Fin n₁) (Fin n₂) ℝ := projTPerp U V W₀
    have hWit₁ : Matrix.IsNuclearSubgradWitness U V W₁ := by
      rw [Matrix.isNuclearSubgradWitness_iff]
      have hUtQ : Uᵀ * ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) - U * Uᵀ) = 0 := by
        simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          sub_self]
      have hQV : ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) - V * Vᵀ) * V = 0 := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
      refine ⟨by dsimp only [W₁]; rw [projTPerp_def]; simp only [← Matrix.mul_assoc, hUtQ,
          Matrix.zero_mul],
        by dsimp only [W₁]; rw [projTPerp_def]
           simp only [Matrix.mul_assoc, hQV, Matrix.mul_zero],
        (l2_opNorm_projTPerp_le hU hV W₀).trans hW₀_norm⟩
    have hsubgrad := Matrix.mem_nuclearNormSubdiff_iff.mp
      ((Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hM).mpr
        ⟨W₁, rfl, hWit₁⟩) Z
    have hW₁_H : (W₁ᵀ * H).trace = Matrix.nuclearNorm Hperp := by
      have hQU : ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul]
      have hQV : ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) - V * Vᵀ)ᵀ = 1 - V * Vᵀ := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul]
      calc (W₁ᵀ * H).trace
          = ((1 - V * Vᵀ) * (W₀ᵀ * (1 - U * Uᵀ) * H)).trace := by
              dsimp [W₁]; rw [projTPerp_def]
              simp only [Matrix.transpose_mul, hQU, hQV, Matrix.mul_assoc]
        _ = ((W₀ᵀ * (1 - U * Uᵀ) * H) * (1 - V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (W₀ᵀ * Hperp).trace := by
            dsimp [Hperp]; rw [projTPerp_def]; simp only [Matrix.mul_assoc]
        _ = Matrix.nuclearNorm Hperp := hW₀_tr
    have hUV_H : ((U * Vᵀ)ᵀ * H).trace = ((U * Vᵀ)ᵀ * HT).trace := by
      rw [← projT_polar hU hV, trace_transpose_projT_mul, projT_polar hU hV]
    have hY_H : (Yᵀ * H).trace = 0 := by
      rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hij : (i, j) ∈ Ω <;> simp [hij, hH_vanish, hY_supp]
    have hY_split : ((projT U V Y)ᵀ * HT).trace + ((projTPerp U V Y)ᵀ * Hperp).trace = 0 := by
      have h1 : (Yᵀ * H).trace =
          ((projT U V Y + projTPerp U V Y)ᵀ * (HT + Hperp)).trace := by
        rw [projT_add_projTPerp, hH_decomp]
      rw [h1, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add] at hY_H
      have hcross1 : ((projT U V Y)ᵀ * Hperp).trace = 0 :=
        trace_transpose_projT_projTPerp hU hV Y H
      have hcross2 : ((projTPerp U V Y)ᵀ * HT).trace = 0 := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
        exact trace_transpose_projT_projTPerp hU hV H Y
      linarith
    have hdiff_bound :
        |((projT U V Y - U * Vᵀ)ᵀ * HT).trace| ≤
          (1 / 4 : ℝ) * Matrix.nuclearNorm Hperp := by
      have hn_pos : (0 : ℝ) < (max n₁ n₂ : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_max_left n₁ n₂)
      calc |((projT U V Y - U * Vᵀ)ᵀ * HT).trace|
          ≤ Real.sqrt (((projT U V Y - U * Vᵀ)ᵀ * (projT U V Y - U * Vᵀ)).trace) *
              Real.sqrt ((HTᵀ * HT).trace) := abs_trace_transpose_mul_le_frob _ _
        _ ≤ (1 / (8 * (max n₁ n₂ : ℝ))) *
              (2 * (max n₁ n₂ : ℝ) * Matrix.nuclearNorm Hperp) :=
            mul_le_mul hY_T hHT_frob_le (Real.sqrt_nonneg _) (by positivity)
        _ = (1 / 4 : ℝ) * Matrix.nuclearNorm Hperp := by field_simp; ring
    have hperp_bound :
        |((projTPerp U V Y)ᵀ * Hperp).trace| ≤ (1 / 2 : ℝ) * Matrix.nuclearNorm Hperp :=
      (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
        (mul_le_mul_of_nonneg_right hY_perp (Matrix.nuclearNorm_nonneg Hperp))
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add] at hsubgrad
    change Matrix.nuclearNorm M + (((U * Vᵀ)ᵀ * H).trace + (W₁ᵀ * H).trace) ≤
      Matrix.nuclearNorm Z at hsubgrad
    rw [hUV_H, hW₁_H] at hsubgrad
    have hsub_tr : ((projT U V Y - U * Vᵀ)ᵀ * HT).trace =
        ((projT U V Y)ᵀ * HT).trace - ((U * Vᵀ)ᵀ * HT).trace := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
    rw [hsub_tr] at hdiff_bound
    linarith [(abs_le.mp hdiff_bound).2, (abs_le.mp hperp_bound).2, hY_split, hsubgrad, hHperp_pos]
  have hM_min : Matrix.IsNuclearCompletionMinimizer Ω M M :=
    ⟨Matrix.agreesOnMask_refl Ω M, fun Z hZ ↦ by
      by_cases hZM : Z = M
      · rw [hZM]
      · exact (hstrict Z hZ hZM).le⟩
  refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ hM_min⟩
  by_contra hne
  exact not_lt_of_ge (hX.2 M (Matrix.agreesOnMask_refl Ω M)) (hstrict X hX.1 hne)

end ApproxDualCertificate

end PaperLib.MatrixCompletion
