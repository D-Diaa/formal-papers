module

public import PaperLib.Analysis.Polynomial.BivariateSublevelCore

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Sublevel Set Measure Estimates for Homogeneous Binary Forms

This module re-exports the projective root multiplicity theory, linear-form sublevel bounds,
Farkas pairing lemmas (`PaperLib.Analysis.Polynomial.BivariateSublevelBase`), and pointwise
well-curved, high-multiplicity, and strictly well-curved sublevel estimates
(`PaperLib.Analysis.Polynomial.BivariateSublevelCore`), and completes the suite with:

## Main declarations

- `Polynomial.volume_sublevel_binaryForm_wellCurved_uniform`: uniform sublevel set estimate on a
  coefficient neighborhood of a well-curved binary form via compactness root clustering and
  inter-cluster Farkas pairing.
- `Polynomial.volume_sublevel_sq_exact`, `Polynomial.volume_sublevel_mul_sharp_lower`: non-vacuity
  and sharpness witnesses at `d = 2` for $P(s, t) = s^2$ and $P(s, t) = s t$.
-/

open scoped BigOperators Matrix Polynomial ComplexConjugate
open MeasureTheory Set Filter Topology

namespace Polynomial

/-! ### Section 1: Uniform Sublevel Estimate under Coefficient Perturbation -/

section UniformPerturbation

private lemma continuous_prodLinearForm_apply (d : ℕ) (j : Fin (d + 1)) :
    Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ prodLinearForm p.2 p.1 j) := by
  have hexp : ∀ p : (Fin d → ℂ) × (Fin d → ℂ),
      prodLinearForm p.2 p.1 j =
        ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset,
          if s.card = j.1 then (∏ i ∈ s, p.2 i) * (∏ i ∈ Finset.univ \ s, p.1 i) else 0 := by
    intro p
    rw [prodLinearForm_apply, Finset.prod_add]
    change (lcoeff ℂ j.1) (∑ s ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ i ∈ s, C (p.2 i) * X) * ∏ i ∈ Finset.univ \ s, C (p.1 i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ((∏ i ∈ s, C (p.2 i) * X) * ∏ i ∈ Finset.univ \ s, C (p.1 i)).coeff j.1 = _
    have h1 : (∏ i ∈ s, (C (p.2 i) * X)) = C (∏ i ∈ s, p.2 i) * X ^ s.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
    have h2 : (∏ i ∈ Finset.univ \ s, C (p.1 i)) = C (∏ i ∈ Finset.univ \ s, p.1 i) := by
      rw [map_prod]
    rw [h1, h2, show C (∏ i ∈ s, p.2 i) * X ^ s.card * C (∏ i ∈ Finset.univ \ s, p.1 i) =
      C ((∏ i ∈ s, p.2 i) * (∏ i ∈ Finset.univ \ s, p.1 i)) * X ^ s.card by
      rw [map_mul]; ring, coeff_C_mul_X_pow]
    by_cases h : s.card = j.1
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hexp]
  have hsum : ∀ (S : Finset (Finset (Fin d))),
      Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        ∑ s ∈ S, if s.card = j.1 then
          (∏ i ∈ s, p.2 i) * (∏ i ∈ Finset.univ \ s, p.1 i) else 0) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert s S hs ih =>
      simp_rw [Finset.sum_insert hs]
      refine Continuous.add ?_ ih
      by_cases h : s.card = j.1
      · simp only [h, ↓reduceIte]
        have hprod : ∀ (T : Finset (Fin d)) (g : Fin d → ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ),
            (∀ i, Continuous (g i)) → Continuous (fun p ↦ ∏ i ∈ T, g i p) := fun T g hg ↦ by
          induction T using Finset.induction_on with
          | empty => simp only [Finset.prod_empty]; exact continuous_const
          | @insert i T hi ihT => simp_rw [Finset.prod_insert hi]; exact (hg i).mul ihT
        exact (hprod s (fun i p ↦ p.2 i) fun i ↦ (continuous_apply i).comp continuous_snd).mul
          (hprod (Finset.univ \ s) (fun i p ↦ p.1 i) fun i ↦
            (continuous_apply i).comp continuous_fst)
      · simp only [h, ↓reduceIte]; exact continuous_const
  exact hsum _

private lemma continuous_prodLinearForm (d : ℕ) :
    Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ prodLinearForm p.2 p.1) :=
  continuous_pi fun j ↦ continuous_prodLinearForm_apply d j

private lemma continuous_norm_prodLinearForm (d : ℕ) :
    Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ‖prodLinearForm p.2 p.1‖) := by
  have heq : ∀ p : (Fin d → ℂ) × (Fin d → ℂ),
      ‖prodLinearForm p.2 p.1‖ =
        (Finset.univ : Finset (Fin (d + 1))).sup' Finset.univ_nonempty
          (fun j ↦ ‖prodLinearForm p.2 p.1 j‖) := fun p ↦ by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _)
        (Finset.le_sup' (fun j ↦ ‖prodLinearForm p.2 p.1 j‖) (Finset.mem_univ 0)))]
      intro j
      exact Finset.le_sup' (fun j ↦ ‖prodLinearForm p.2 p.1 j‖) (Finset.mem_univ j)
    · exact Finset.sup'_le _ _ fun j _ ↦ norm_le_pi_norm (prodLinearForm p.2 p.1) j
  simp_rw [heq]
  have hsup : ∀ (S : Finset (Fin (d + 1))) (hS : S.Nonempty),
      Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦
        S.sup' hS (fun j ↦ ‖prodLinearForm p.2 p.1 j‖)) := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton j =>
      simp only [Finset.sup'_singleton]
      exact continuous_norm.comp (continuous_prodLinearForm_apply d j)
    | cons j S hne hmem ih =>
      simp_rw [Finset.sup'_cons hmem]
      exact (continuous_norm.comp (continuous_prodLinearForm_apply d j)).max ih
  exact hsup Finset.univ Finset.univ_nonempty

private lemma exists_perm_unit_factorization_eq {d : ℕ}
    {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {a b a' b' : Fin d → ℂ}
    (hnorm : ∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1)
    (hnorm' : ∀ i, ‖a' i‖ ^ 2 + ‖b' i‖ ^ 2 = 1)
    (heq : c • prodLinearForm b a = c' • prodLinearForm b' a') :
    ∃ σ : Equiv.Perm (Fin d),
      (∀ i, a (σ i) * b' i - a' i * b (σ i) = 0) ∧ ‖c‖ = ‖c'‖ := by
  classical
  have hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0 := fun i ↦ by
    by_contra h; push Not at h; have := hnorm i; simp [h.1, h.2] at this
  have hab' : ∀ i, a' i ≠ 0 ∨ b' i ≠ 0 := fun i ↦ by
    by_contra h; push Not at h; have := hnorm' i; simp [h.1, h.2] at this
  obtain ⟨cls', hcls'_iff, hcls'_idem⟩ := exists_canonical_root_classes a' b' hnorm'
  let C' : Fin d → Finset (Fin d) := fun r ↦ Finset.univ.filter fun i ↦ cls' i = r
  let A : Fin d → Finset (Fin d) := fun r ↦
    Finset.univ.filter fun i ↦ a i * b' r - a' r * b i = 0
  have hcard_eq : ∀ r : Fin d, cls' r = r → (C' r).card = (A r).card := by
    intro r hr
    have huv : -b' r ≠ 0 ∨ a' r ≠ 0 := by
      rcases hab' r with ha | hb
      · exact Or.inr ha
      · exact Or.inl (neg_ne_zero.mpr hb)
    have hmult_eq : binaryFormRootMult d (prodLinearForm b' a') (-b' r) (a' r) =
        binaryFormRootMult d (prodLinearForm b a) (-b' r) (a' r) := by
      calc binaryFormRootMult d (prodLinearForm b' a') (-b' r) (a' r)
          = binaryFormRootMult d (c' • prodLinearForm b' a') (-b' r) (a' r) :=
            (binaryFormRootMult_smul_form d hc' _ _ _).symm
        _ = binaryFormRootMult d (c • prodLinearForm b a) (-b' r) (a' r) := by rw [← heq]
        _ = binaryFormRootMult d (prodLinearForm b a) (-b' r) (a' r) :=
            binaryFormRootMult_smul_form d hc _ _ _
    rw [rootMultiplicity_prod_linear hab' huv, rootMultiplicity_prod_linear hab huv] at hmult_eq
    have h1 : (Finset.univ.filter fun i : Fin d ↦ a' i * (-b' r) + b' i * a' r = 0) = C' r := by
      ext i; simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show (cls' i = r) ↔ (cls' i = cls' r) by rw [hr], hcls'_iff i r]
      constructor <;> intro h <;> linear_combination -h
    have h2 : (Finset.univ.filter fun i : Fin d ↦ a i * (-b' r) + b i * a' r = 0) = A r := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination -h
    rwa [h1, h2] at hmult_eq
  have hA_disj : ∀ r₁ r₂ : Fin d, cls' r₁ = r₁ → cls' r₂ = r₂ →
      ∀ i, i ∈ A r₁ → i ∈ A r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ i hi₁ hi₂
    have h1 : a i * b' r₁ - a' r₁ * b i = 0 := (Finset.mem_filter.mp hi₁).2
    have h2 : a i * b' r₂ - a' r₂ * b i = 0 := (Finset.mem_filter.mp hi₂).2
    have hdet : a' r₁ * b' r₂ - a' r₂ * b' r₁ = 0 := by
      rcases hab i with ha | hb
      · exact mul_right_cancel₀ ha (by linear_combination -a' r₂ * h1 + a' r₁ * h2)
      · exact mul_right_cancel₀ hb (by linear_combination -b' r₂ * h1 + b' r₁ * h2)
    rw [← hr₁, ← hr₂]
    exact (hcls'_iff r₁ r₂).mpr hdet
  have hequiv : ∀ r : Fin d, cls' r = r → {i : Fin d // i ∈ C' r} ≃ {i : Fin d // i ∈ A r} :=
    fun r hr ↦ Fintype.equivOfCardEq (by simp [hcard_eq r hr])
  let f : Fin d → Fin d := fun i ↦
    (hequiv (cls' i) (hcls'_idem i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
  have hf_mem : ∀ i : Fin d, f i ∈ A (cls' i) := fun i ↦
    (hequiv (cls' i) (hcls'_idem i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
  have heq_sub : ∀ {r₁ r₂ : Fin d} (_hr : r₁ = r₂) (h1 : cls' r₁ = r₁) (h2 : cls' r₂ = r₂)
      (x : {k : Fin d // k ∈ C' r₁}) (y : {k : Fin d // k ∈ C' r₂}),
      (hequiv r₁ h1 x).1 = (hequiv r₂ h2 y).1 → x.1 = y.1 := by
    rintro r _ rfl h1 h2 x y hxy
    exact congrArg Subtype.val ((hequiv r h1).injective (Subtype.ext hxy))
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hcls_eq : cls' i = cls' j :=
      hA_disj (cls' i) (cls' j) (hcls'_idem i) (hcls'_idem j) (f i) (hf_mem i) (hij ▸ hf_mem j)
    exact heq_sub hcls_eq (hcls'_idem i) (hcls'_idem j)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ hij
  let σ : Equiv.Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_det : ∀ i : Fin d, a (σ i) * b' i - a' i * b (σ i) = 0 := by
    intro i
    have h1 : a (σ i) * b' (cls' i) - a' (cls' i) * b (σ i) = 0 :=
      (Finset.mem_filter.mp (hf_mem i)).2
    have h2 : a' i * b' (cls' i) - a' (cls' i) * b' i = 0 :=
      (hcls'_iff i (cls' i)).mp (hcls'_idem i).symm
    rcases hab' (cls' i) with ha | hb
    · exact mul_right_cancel₀ ha (by linear_combination a' i * h1 - a (σ i) * h2)
    · exact mul_right_cancel₀ hb (by linear_combination b' i * h1 - b (σ i) * h2)
  have hnorm_c : ‖c‖ = ‖c'‖ := by
    have hu_ex : ∀ i : Fin d, ∃ u : ℂ, ‖u‖ = 1 ∧ a (σ i) = u * a' i ∧ b (σ i) = u * b' i :=
      fun i ↦ unit_linear_proportional_of_det_zero (hnorm (σ i)) (hnorm' i) (hσ_det i)
    choose u hu_norm hua hub using hu_ex
    have hpoly_eq : C c * binaryFormToPoly d (prodLinearForm b a) =
        C c' * binaryFormToPoly d (prodLinearForm b' a') := by
      rw [← binaryFormToPoly_smul, ← binaryFormToPoly_smul, heq]
    have hprod_eq : binaryFormToPoly d (prodLinearForm b a) =
        C (∏ i : Fin d, u i) * binaryFormToPoly d (prodLinearForm b' a') := by
      rw [binaryFormToPoly_prodLinearForm, binaryFormToPoly_prodLinearForm,
        ← Equiv.prod_comp σ (fun i ↦ C (b i) * X + C (a i)), map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hua i, hub i, map_mul, map_mul]; ring
    have hpoly_ne : binaryFormToPoly d (prodLinearForm b' a') ≠ 0 := by
      rw [binaryFormToPoly_prodLinearForm]
      refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
      rcases hab' i with ha | hb
      · have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0; simp [ha] at this
      · have := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h0; simp [hb] at this
    rw [hprod_eq, ← mul_assoc, ← map_mul] at hpoly_eq
    have hc_eq : c * ∏ i : Fin d, u i = c' := C_injective (mul_right_cancel₀ hpoly_ne hpoly_eq)
    have h1 := congrArg norm hc_eq
    rw [norm_mul, norm_prod, Finset.prod_congr rfl (fun i _ ↦ hu_norm i), Finset.prod_const_one,
      mul_one] at h1
    exact h1
  exact ⟨σ, hσ_det, hnorm_c⟩

private lemma exists_norm_bounds_unit_prodLinearForm (d : ℕ) :
    ∃ (mK MK : ℝ), 0 < mK ∧ 0 < MK ∧
      IsCompact {p : (Fin d → ℂ) × (Fin d → ℂ) | ∀ i, ‖p.1 i‖ ^ 2 + ‖p.2 i‖ ^ 2 = 1} ∧
      ∀ a b : Fin d → ℂ, (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) →
        mK ≤ ‖prodLinearForm b a‖ ∧ ‖prodLinearForm b a‖ ≤ MK := by
  let K : Set ((Fin d → ℂ) × (Fin d → ℂ)) := {p | ∀ i, ‖p.1 i‖ ^ 2 + ‖p.2 i‖ ^ 2 = 1}
  have hK_closed : IsClosed K := by
    have : K = ⋂ i : Fin d,
        (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ‖p.1 i‖ ^ 2 + ‖p.2 i‖ ^ 2) ⁻¹' {1} := by
      ext p; simp [K]
    rw [this]
    refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
    exact ((continuous_norm.comp ((continuous_apply i).comp continuous_fst)).pow 2).add
      ((continuous_norm.comp ((continuous_apply i).comp continuous_snd)).pow 2)
  have hbox_compact : IsCompact
      ((Set.pi Set.univ fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1) ×ˢ
       (Set.pi Set.univ fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1)
  have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed fun p hp ↦ by
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩ <;>
      rw [Metric.mem_closedBall, dist_zero_right] <;>
      nlinarith [hp i, norm_nonneg (p.1 i), norm_nonneg (p.2 i)]
  have hK_ne : K.Nonempty := ⟨(fun _ ↦ 1, fun _ ↦ 0), fun _ ↦ by simp⟩
  have hΦ_ne : ∀ p ∈ K, prodLinearForm p.2 p.1 ≠ 0 := by
    intro p hp
    rw [← binaryFormToPoly_ne_zero_iff, binaryFormToPoly_prodLinearForm]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have h1 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) h0
    have h2 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) h0
    simp at h1 h2
    have := hp i; simp [h1, h2] at this
  have hcont : Continuous (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ‖prodLinearForm p.2 p.1‖) :=
    continuous_norm_prodLinearForm d
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  obtain ⟨p_max, hp_max_mem, hp_max_ge⟩ := hK_compact.exists_isMaxOn hK_ne hcont.continuousOn
  have hmin_pos : 0 < ‖prodLinearForm p_min.2 p_min.1‖ :=
    norm_pos_iff.mpr (hΦ_ne p_min hp_min_mem)
  have hmax_pos : 0 < ‖prodLinearForm p_max.2 p_max.1‖ :=
    lt_of_lt_of_le hmin_pos (hp_max_ge hp_min_mem)
  refine ⟨‖prodLinearForm p_min.2 p_min.1‖, ‖prodLinearForm p_max.2 p_max.1‖,
    hmin_pos, hmax_pos, hK_compact, fun a b hab ↦ ?_⟩
  have hmem : (a, b) ∈ K := hab
  exact ⟨isMinOn_iff.mp hp_min_le (a, b) hmem, isMaxOn_iff.mp hp_max_ge (a, b) hmem⟩

private lemma exists_clustered_factorization_near {d : ℕ}
    {f₀ : Fin (d + 1) → ℂ} {c₀ : ℂ} {a₀ b₀ : Fin d → ℂ}
    (hc₀ : c₀ ≠ 0) (hnorm₀ : ∀ i, ‖a₀ i‖ ^ 2 + ‖b₀ i‖ ^ 2 = 1)
    (hf₀_eq : f₀ = c₀ • prodLinearForm b₀ a₀) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ f : Fin (d + 1) → ℂ, ‖f - f₀‖ < ε →
      ∃ (c : ℂ) (a b : Fin d → ℂ),
        ‖c₀‖ / 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 2 * ‖c₀‖ ∧
        (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) ∧
        f = c • prodLinearForm b a ∧
        ∀ i, ‖a i * b₀ i - a₀ i * b i‖ < η := by
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  let K : Set ((Fin d → ℂ) × (Fin d → ℂ)) := {p | ∀ i, ‖p.1 i‖ ^ 2 + ‖p.2 i‖ ^ 2 = 1}
  obtain ⟨mK, MK, hmK_pos, hMK_pos, hK_compact, hK_bounds⟩ :=
    exists_norm_bounds_unit_prodLinearForm d
  have hf₀_pos : 0 < ‖f₀‖ := by
    rw [hf₀_eq, norm_smul]
    exact mul_pos hc₀_pos (lt_of_lt_of_le hmK_pos (hK_bounds a₀ b₀ hnorm₀).1)
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ f : Fin (d + 1) → ℂ, ‖f - f₀‖ < ‖f₀‖ / (2 * (n + 1 : ℝ)) ∧
      ∀ (c : ℂ) (a b : Fin d → ℂ),
        ‖c₀‖ / 2 ≤ ‖c‖ → ‖c‖ ≤ 2 * ‖c₀‖ →
        (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) →
        f = c • prodLinearForm b a →
        ∃ i, η ≤ ‖a i * b₀ i - a₀ i * b i‖ :=
    fun n ↦ hno (‖f₀‖ / (2 * (n + 1 : ℝ))) (by positivity)
  choose fs hfs_close hfs_bad using hseq
  have hfs_ne : ∀ n : ℕ, fs n ≠ 0 := fun n h0 ↦ by
    have h1 := hfs_close n; rw [h0, zero_sub, norm_neg] at h1
    have h2 : ‖f₀‖ / (2 * (n + 1 : ℝ)) ≤ ‖f₀‖ / 2 :=
      div_le_div_of_nonneg_left hf₀_pos.le zero_lt_two (by linarith)
    linarith
  have hfac_n : ∀ n : ℕ, ∃ (c : ℂ) (a b : Fin d → ℂ),
      c ≠ 0 ∧ (∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1) ∧ fs n = c • prodLinearForm b a :=
    fun n ↦ exists_unit_prodLinearForm (fs n) (hfs_ne n)
  choose cs as bs hcs_ne hnorm_n hfs_eq using hfac_n
  let R_c : ℝ := 2 * ‖f₀‖ / mK
  let r_c : ℝ := ‖f₀‖ / (2 * MK)
  let A_c : Set ℂ := {z : ℂ | r_c ≤ ‖z‖ ∧ ‖z‖ ≤ R_c}
  have hA_compact : IsCompact A_c := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm)
    · exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R_c, fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2⟩
  have hmem_AK : ∀ n : ℕ, (cs n, (as n, bs n)) ∈ A_c ×ˢ K := fun n ↦ by
    obtain ⟨hphi_ge, hphi_le⟩ := hK_bounds (as n) (bs n) (hnorm_n n)
    have hfn_eq : ‖fs n‖ = ‖cs n‖ * ‖prodLinearForm (bs n) (as n)‖ := by
      rw [hfs_eq n, norm_smul]
    have hstep_n : ‖f₀‖ / (2 * (n + 1 : ℝ)) ≤ ‖f₀‖ / 2 :=
      div_le_div_of_nonneg_left hf₀_pos.le zero_lt_two (by linarith)
    refine ⟨⟨?_, ?_⟩, hnorm_n n⟩
    · have hfn_lb : ‖f₀‖ / 2 ≤ ‖fs n‖ := by
        have h1 : ‖f₀‖ - ‖fs n‖ ≤ ‖fs n - f₀‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le f₀ (fs n)
        linarith [hfs_close n]
      rw [div_le_iff₀ (by positivity)]
      have : ‖fs n‖ ≤ ‖cs n‖ * MK := by
        rw [hfn_eq]; exact mul_le_mul_of_nonneg_left hphi_le (norm_nonneg _)
      linarith
    · have hfn_ub : ‖fs n‖ ≤ 2 * ‖f₀‖ := by
        have h1 : ‖fs n‖ - ‖f₀‖ ≤ ‖fs n - f₀‖ := norm_sub_norm_le (fs n) f₀
        linarith [hfs_close n]
      rw [le_div_iff₀ hmK_pos]
      have : ‖cs n‖ * mK ≤ ‖fs n‖ := by
        rw [hfn_eq]; exact mul_le_mul_of_nonneg_left hphi_ge (norm_nonneg _)
      linarith
  obtain ⟨⟨c_lim, a_lim, b_lim⟩, ⟨hc_lim_mem, hab_lim_mem⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    (hA_compact.prod hK_compact).tendsto_subseq hmem_AK
  have hc_lim_ne : c_lim ≠ 0 := by
    have : 0 < r_c := by positivity
    exact norm_pos_iff.mp (lt_of_lt_of_le this hc_lim_mem.1)
  have hfs_tendsto : Tendsto (fun k ↦ fs (φ k)) atTop (𝓝 f₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (‖f₀‖ / (2 * δ))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_le : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    have hpos_k : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    calc dist (fs (φ k)) f₀ = ‖fs (φ k) - f₀‖ := dist_eq_norm _ _
      _ < ‖f₀‖ / (2 * ((φ k : ℝ) + 1)) := hfs_close (φ k)
      _ < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : ‖f₀‖ / (2 * δ) < (φ k : ℝ) + 1 := by linarith
          have h2 := (div_lt_iff₀ (by positivity)).mp h1
          linarith
  have hprod_tendsto : Tendsto (fun k ↦ cs (φ k) • prodLinearForm (bs (φ k)) (as (φ k)))
      atTop (𝓝 (c_lim • prodLinearForm b_lim a_lim)) :=
    ((continuous_fst.smul ((continuous_prodLinearForm d).comp continuous_snd)).tendsto _).comp
      hφ_tendsto
  have hlim_eq : c_lim • prodLinearForm b_lim a_lim = c₀ • prodLinearForm b₀ a₀ := by
    rw [← hf₀_eq]
    exact tendsto_nhds_unique
      (by simpa only [← hfs_eq] using hprod_tendsto) hfs_tendsto
  obtain ⟨σ, hσ_det, hσ_norm⟩ :=
    exists_perm_unit_factorization_eq hc_lim_ne hc₀ hab_lim_mem hnorm₀ hlim_eq
  have hc_tendsto : Tendsto (fun k ↦ ‖cs (φ k)‖) atTop (𝓝 ‖c₀‖) := by
    rw [← hσ_norm]
    exact ((continuous_norm.comp continuous_fst).tendsto _).comp hφ_tendsto
  have hdet_tendsto : ∀ i : Fin d,
      Tendsto (fun k ↦ ‖as (φ k) (σ i) * b₀ i - a₀ i * bs (φ k) (σ i)‖) atTop (𝓝 0) := fun i ↦ by
    have h0 : ‖a_lim (σ i) * b₀ i - a₀ i * b_lim (σ i)‖ = 0 := by rw [hσ_det i, norm_zero]
    rw [← h0]
    let g : ℂ × ((Fin d → ℂ) × (Fin d → ℂ)) → ℝ := fun q ↦
      ‖q.2.1 (σ i) * b₀ i - a₀ i * q.2.2 (σ i)‖
    have hg_cont : Continuous g := by
      refine continuous_norm.comp (Continuous.sub ?_ ?_)
      · exact ((continuous_apply (σ i)).comp
          (continuous_fst.comp continuous_snd)).mul continuous_const
      · exact continuous_const.mul
          ((continuous_apply (σ i)).comp (continuous_snd.comp continuous_snd))
    exact (hg_cont.tendsto _).comp hφ_tendsto
  have hev_c : ∀ᶠ k in atTop, ‖c₀‖ / 2 ≤ ‖cs (φ k)‖ ∧ ‖cs (φ k)‖ ≤ 2 * ‖c₀‖ := by
    have h1 := (tendsto_order.mp hc_tendsto).1 (‖c₀‖ / 2) (by linarith)
    have h2 := (tendsto_order.mp hc_tendsto).2 (2 * ‖c₀‖) (by linarith)
    filter_upwards [h1, h2] with k hk1 hk2 using ⟨hk1.le, hk2.le⟩
  have hev_det : ∀ᶠ k in atTop, ∀ i : Fin d,
      ‖as (φ k) (σ i) * b₀ i - a₀ i * bs (φ k) (σ i)‖ < η :=
    eventually_all.mpr fun i ↦ (tendsto_order.mp (hdet_tendsto i)).2 η hη
  obtain ⟨k, ⟨hk_lb, hk_ub⟩, hk_det⟩ := (hev_c.and hev_det).exists
  have hperm_eq : fs (φ k) =
      cs (φ k) • prodLinearForm (fun i ↦ bs (φ k) (σ i)) (fun i ↦ as (φ k) (σ i)) := by
    rw [hfs_eq (φ k)]
    congr 1
    apply binaryFormToPoly_injective d
    rw [binaryFormToPoly_prodLinearForm, binaryFormToPoly_prodLinearForm]
    exact (Equiv.prod_comp σ (fun i ↦ C (bs (φ k) i) * X + C (as (φ k) i))).symm
  obtain ⟨i, hi⟩ := hfs_bad (φ k) (cs (φ k)) (fun i ↦ as (φ k) (σ i)) (fun i ↦ bs (φ k) (σ i))
    hk_lb hk_ub (fun i ↦ hnorm_n (φ k) (σ i)) hperm_eq
  linarith [hk_det i]

private lemma complex_lagrange_decomp (x y x₀ y₀ : ℂ) (h0 : ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 = 1) :
    ‖conj x₀ * x + conj y₀ * y‖ ^ 2 + ‖x * y₀ - x₀ * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
    x = (conj x₀ * x + conj y₀ * y) * x₀ + (x * y₀ - x₀ * y) * conj y₀ ∧
    y = (conj x₀ * x + conj y₀ * y) * y₀ - (x * y₀ - x₀ * y) * conj x₀ := by
  have hlag : ‖conj x₀ * x + conj y₀ * y‖ ^ 2 + ‖x * y₀ - x₀ * y‖ ^ 2 =
      (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hnormC : conj x₀ * x₀ + conj y₀ * y₀ = 1 := by
    have h1 : conj x₀ * x₀ = ((‖x₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : conj y₀ * y₀ = ((‖y₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, ← Complex.ofReal_add, h0, Complex.ofReal_one]
  refine ⟨by rw [hlag, h0, one_mul], ?_, ?_⟩
  · linear_combination -x * hnormC
  · linear_combination -y * hnormC

private lemma det_perturbation_lower_bound {a₁ b₁ a₂ b₂ a₁₀ b₁₀ a₂₀ b₂₀ : ℂ}
    (h1 : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = 1) (h2 : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 = 1)
    (h10 : ‖a₁₀‖ ^ 2 + ‖b₁₀‖ ^ 2 = 1) (h20 : ‖a₂₀‖ ^ 2 + ‖b₂₀‖ ^ 2 = 1)
    {η : ℝ} (hη1 : ‖a₁ * b₁₀ - a₁₀ * b₁‖ ≤ η) (hη2 : ‖a₂ * b₂₀ - a₂₀ * b₂‖ ≤ η)
    (hη_le : η ≤ 1 / 4) :
    (9 / 16 : ℝ) * ‖a₁₀ * b₂₀ - a₂₀ * b₁₀‖ - 4 * η ≤ ‖a₁ * b₂ - a₂ * b₁‖ := by
  have hunit_le : ∀ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 → ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := fun x y hxy ↦
    ⟨by nlinarith [norm_nonneg x, norm_nonneg y], by nlinarith [norm_nonneg x, norm_nonneg y]⟩
  obtain ⟨hlag1, ha1_eq, hb1_eq⟩ := complex_lagrange_decomp a₁ b₁ a₁₀ b₁₀ h10
  obtain ⟨hlag2, ha2_eq, hb2_eq⟩ := complex_lagrange_decomp a₂ b₂ a₂₀ b₂₀ h20
  rw [h1] at hlag1; rw [h2] at hlag2
  set lam₁ : ℂ := conj a₁₀ * a₁ + conj b₁₀ * b₁
  set mu₁ : ℂ := a₁ * b₁₀ - a₁₀ * b₁
  set lam₂ : ℂ := conj a₂₀ * a₂ + conj b₂₀ * b₂
  set mu₂ : ℂ := a₂ * b₂₀ - a₂₀ * b₂
  have hlam1_lb : 3 / 4 ≤ ‖lam₁‖ := by
    have : ‖mu₁‖ ≤ 1 / 4 := hη1.trans hη_le
    nlinarith [norm_nonneg lam₁, norm_nonneg mu₁]
  have hlam2_lb : 3 / 4 ≤ ‖lam₂‖ := by
    have : ‖mu₂‖ ≤ 1 / 4 := hη2.trans hη_le
    nlinarith [norm_nonneg lam₂, norm_nonneg mu₂]
  have hlam1_ub : ‖lam₁‖ ≤ 1 := (hunit_le lam₁ mu₁ hlag1).1
  obtain ⟨ha10_ub, hb10_ub⟩ := hunit_le a₁₀ b₁₀ h10
  obtain ⟨ha2_ub, hb2_ub⟩ := hunit_le a₂ b₂ h2
  obtain ⟨ha20_ub, hb20_ub⟩ := hunit_le a₂₀ b₂₀ h20
  set r₁ : ℂ := mu₁ * conj b₁₀
  set s₁ : ℂ := -(mu₁ * conj a₁₀)
  set r₂ : ℂ := mu₂ * conj b₂₀
  set s₂ : ℂ := -(mu₂ * conj a₂₀)
  set E : ℂ := r₁ * b₂ - s₁ * a₂ + lam₁ * a₁₀ * s₂ - lam₁ * b₁₀ * r₂
  have hdet_id : a₁ * b₂ - a₂ * b₁ = lam₁ * lam₂ * (a₁₀ * b₂₀ - a₂₀ * b₁₀) + E := by
    have hb1' : b₁ = lam₁ * b₁₀ + s₁ := by linear_combination hb1_eq
    have hb2' : b₂ = lam₂ * b₂₀ + s₂ := by linear_combination hb2_eq
    linear_combination b₂ * ha1_eq - a₂ * hb1' + lam₁ * a₁₀ * hb2' - lam₁ * b₁₀ * ha2_eq
  have hη_nn : 0 ≤ η := (norm_nonneg mu₁).trans hη1
  have hr1 : ‖r₁‖ ≤ η := by
    rw [show ‖r₁‖ = ‖mu₁‖ * ‖b₁₀‖ by simp [r₁]]
    exact (mul_le_mul hη1 hb10_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have hs1 : ‖s₁‖ ≤ η := by
    rw [show ‖s₁‖ = ‖mu₁‖ * ‖a₁₀‖ by simp [s₁]]
    exact (mul_le_mul hη1 ha10_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have hr2 : ‖r₂‖ ≤ η := by
    rw [show ‖r₂‖ = ‖mu₂‖ * ‖b₂₀‖ by simp [r₂]]
    exact (mul_le_mul hη2 hb20_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have hs2 : ‖s₂‖ ≤ η := by
    rw [show ‖s₂‖ = ‖mu₂‖ * ‖a₂₀‖ by simp [s₂]]
    exact (mul_le_mul hη2 ha20_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have h_t1 : ‖r₁ * b₂‖ ≤ η := by
    rw [norm_mul]; exact (mul_le_mul hr1 hb2_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have h_t2 : ‖s₁ * a₂‖ ≤ η := by
    rw [norm_mul]; exact (mul_le_mul hs1 ha2_ub (norm_nonneg _) hη_nn).trans (by linarith)
  have h_t3 : ‖lam₁ * a₁₀ * s₂‖ ≤ η := by
    rw [norm_mul, norm_mul]
    have hprod1 : ‖lam₁‖ * ‖a₁₀‖ ≤ 1 :=
      (mul_le_mul hlam1_ub ha10_ub (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul hprod1 hs2 (norm_nonneg _) zero_le_one).trans (by linarith)
  have h_t4 : ‖lam₁ * b₁₀ * r₂‖ ≤ η := by
    rw [norm_mul, norm_mul]
    have hprod1 : ‖lam₁‖ * ‖b₁₀‖ ≤ 1 :=
      (mul_le_mul hlam1_ub hb10_ub (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul hprod1 hr2 (norm_nonneg _) zero_le_one).trans (by linarith)
  have herr : ‖E‖ ≤ 4 * η := by
    have h1 := norm_sub_le (r₁ * b₂ - s₁ * a₂ + lam₁ * a₁₀ * s₂) (lam₁ * b₁₀ * r₂)
    have h2 := norm_add_le (r₁ * b₂ - s₁ * a₂) (lam₁ * a₁₀ * s₂)
    have h3 := norm_sub_le (r₁ * b₂) (s₁ * a₂)
    linarith
  have hrev : ‖lam₁ * lam₂ * (a₁₀ * b₂₀ - a₂₀ * b₁₀)‖ - ‖E‖ ≤ ‖a₁ * b₂ - a₂ * b₁‖ := by
    have h := norm_add_le (a₁ * b₂ - a₂ * b₁) (-E)
    rw [show (a₁ * b₂ - a₂ * b₁) + -E = lam₁ * lam₂ * (a₁₀ * b₂₀ - a₂₀ * b₁₀) by
      rw [hdet_id]; ring, norm_neg] at h
    linarith
  have hmain : (9 / 16 : ℝ) * ‖a₁₀ * b₂₀ - a₂₀ * b₁₀‖ ≤
      ‖lam₁ * lam₂ * (a₁₀ * b₂₀ - a₂₀ * b₁₀)‖ := by
    rw [norm_mul, norm_mul]
    have h916 : (9 / 16 : ℝ) ≤ ‖lam₁‖ * ‖lam₂‖ := by
      have := mul_le_mul hlam1_lb hlam2_lb (by norm_num) (norm_nonneg _)
      linarith
    exact mul_le_mul_of_nonneg_right h916 (norm_nonneg _)
  linarith

/-- **Uniform well-curved sublevel set estimate under coefficient perturbation.** If `1 ≤ d`,
`f₀ : Fin (d + 1) → ℝ` is nonzero, and `2 * maxComplexRootMult d f₀ ≤ d`, then there exist
`ε > 0` and `C > 0` such that for every real degree-`d` binary form `f` with `‖f - f₀‖ < ε`
and every `δ > 0`,
`volume {p ∈ [-1, 1]² | |P_f(p)| ≤ δ} ≤ C * δ^(2 / d) * max 1 (log (1 / δ))`. -/
public theorem volume_sublevel_binaryForm_wellCurved_uniform {d : ℕ} (hd : 1 ≤ d)
    (f₀ : Fin (d + 1) → ℝ) (hf₀ : f₀ ≠ 0) (hm₀ : 2 * maxComplexRootMult d f₀ ≤ d) :
    ∃ ε > 0, ∃ C > 0, ∀ f : Fin (d + 1) → ℝ, ‖f - f₀‖ < ε → ∀ δ > 0,
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ ((2 : ℝ) / d) * max 1 (Real.log (1 / δ))) := by
  let f₀C : Fin (d + 1) → ℂ := fun k ↦ (f₀ k : ℂ)
  have hf₀C : f₀C ≠ 0 := fun h ↦ hf₀ (_root_.funext fun k ↦ Complex.ofReal_injective (congrFun h k))
  obtain ⟨c₀, a₀, b₀, hc₀_ne, hnorm₀, hf₀_eq⟩ := exists_unit_prodLinearForm f₀C hf₀C
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  obtain ⟨cls₀, hcls₀_iff, _⟩ := exists_canonical_root_classes a₀ b₀ hnorm₀
  have hhab₀ : ∀ i, a₀ i ≠ 0 ∨ b₀ i ≠ 0 := fun i ↦ by
    by_contra h; push Not at h; have := hnorm₀ i; simp [h.1, h.2] at this
  have hcluster_le : ∀ r : Fin d,
      2 * (Finset.univ.filter fun i : Fin d ↦ cls₀ i = r).card ≤ d := by
    intro r
    by_cases hne : (Finset.univ.filter fun i : Fin d ↦ cls₀ i = r).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_cls : cls₀ i₀ = r := (Finset.mem_filter.mp hi₀).2
      let u : ℂ := -b₀ i₀
      let v : ℂ := a₀ i₀
      have huv : (u, v) ≠ (0, 0) := by
        intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hb0 : b₀ i₀ = 0 := neg_eq_zero.mp h1
        have ha0 : a₀ i₀ = 0 := h2
        have := hnorm₀ i₀; simp [ha0, hb0] at this
      have huv' : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
      have hcard_eq : (Finset.univ.filter fun i : Fin d ↦ cls₀ i = r).card =
          binaryFormRootMult d f₀C u v := by
        rw [hf₀_eq, binaryFormRootMult_smul_form d hc₀_ne, rootMultiplicity_prod_linear hhab₀ huv']
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, v]
        rw [← hi₀_cls, hcls₀_iff i i₀]
        constructor <;> intro h <;> linear_combination -h
      rw [hcard_eq]
      exact (Nat.mul_le_mul_left 2 (binaryFormRootMult_le_maxRootMult d f₀C huv)).trans hm₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  obtain ⟨α, hα0, hαcls, hαsym, hαrow⟩ := exists_clustered_farkas_pairing cls₀ (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (fun r ↦ by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcluster_le r)
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ cls₀ p.1 ≠ cls₀ p.2
  have hpairs_ne : pairs.Nonempty := by
    have hrow0 := hαrow ⟨0, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, 0 < α ⟨0, by omega⟩ j := by
      by_contra hall; push Not at hall
      have : ∑ j, α ⟨0, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hα0 _ j)
      linarith
    exact ⟨(⟨0, by omega⟩, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ by linarith [hαcls _ j h]⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image pairs
    (fun p ↦ ‖a₀ p.1 * b₀ p.2 - a₀ p.2 * b₀ p.1‖) hpairs_ne
  let D₀ : ℝ := ‖a₀ p₀.1 * b₀ p₀.2 - a₀ p₀.2 * b₀ p₀.1‖
  have hD₀_pos : 0 < D₀ := norm_pos_iff.mpr
    (mt (hcls₀_iff p₀.1 p₀.2).mpr (Finset.mem_filter.mp hp₀_mem).2)
  have hsep₀ : ∀ i j, cls₀ i ≠ cls₀ j → D₀ ≤ ‖a₀ i * b₀ j - a₀ j * b₀ i‖ := fun i j hij ↦
    hp₀_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  let η : ℝ := min (1 / 4) (D₀ / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, hε_pos, hnear⟩ := exists_clustered_factorization_near hc₀_ne hnorm₀ hf₀_eq hη_pos
  let C : ℝ := (d : ℝ) ^ 2 * (32 / (D₀ / 4)) *
    (1 + logPlus (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
    (1 / (‖c₀‖ / 2)) ^ ((2 : ℝ) / d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := by
    have : 0 < 1 + logPlus (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d)) := by
      linarith [logPlus_pos (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d))]
    positivity
  refine ⟨ε, hε_pos, C, hC_pos, fun f hf_close δ hδ ↦ ?_⟩
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  have hfC_close : ‖fC - f₀C‖ < ε := by
    have hnorm_eq : ‖fC - f₀C‖ = ‖f - f₀‖ := by
      simp only [Pi.norm_def, Pi.sub_apply, fC, f₀C, ← Complex.ofReal_sub, Complex.nnNorm_real]
    rwa [hnorm_eq]
  obtain ⟨c, a, b, hc_lb, hc_ub, hnorm, hfC_eq, hdet_near⟩ := hnear fC hfC_close
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc_lb
  have hsep : ∀ i j, cls₀ i ≠ cls₀ j → D₀ / 4 ≤ ‖a i * b j - a j * b i‖ := by
    intro i j hij
    have h1 := det_perturbation_lower_bound (hnorm i) (hnorm j) (hnorm₀ i) (hnorm₀ j)
      (hdet_near i).le (hdet_near j).le (min_le_left _ _)
    have h2 : D₀ ≤ ‖a₀ i * b₀ j - a₀ j * b₀ i‖ := hsep₀ i j hij
    have h3 : η ≤ D₀ / 16 := min_le_right _ _
    linarith
  have hfacR : ∀ s t : ℝ, Complex.ofReal (AlgebraicGeometry.evalBinaryForm d f s t) =
      c * ∏ i : Fin d, (a i * (s : ℂ) + b i * (t : ℂ)) := fun s t ↦ by
    have hmap : Complex.ofReal (AlgebraicGeometry.evalBinaryForm d f s t) =
        AlgebraicGeometry.evalBinaryForm d fC (s : ℂ) (t : ℂ) := by
      simpa [fC] using AlgebraicGeometry.evalBinaryForm_map (algebraMap ℝ ℂ) d f s t
    rw [hmap, hfC_eq, evalBinaryForm_smul, evalBinaryForm_prodLinearForm]
  refine (volume_sublevel_of_clustered_pairing hd hc_pos hnorm
    hα0 hαcls hαsym hαrow (by positivity : 0 < D₀ / 4) hsep hfacR hδ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) / d := by positivity
  have hlog_le : 1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d)) ≤
      1 + logPlus (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d)) := by
    have hpow : ‖c‖ ^ ((2 : ℝ) / d) ≤ (2 * ‖c₀‖) ^ ((2 : ℝ) / d) :=
      Real.rpow_le_rpow hc_pos.le hc_ub h2d_nn
    have hmul_le : 4 * ‖c‖ ^ ((2 : ℝ) / d) ≤ 4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith [logPlus_mono (by positivity : 0 < 4 * ‖c‖ ^ ((2 : ℝ) / d)) hmul_le]
  have hinv_le : (1 / ‖c‖) ^ ((2 : ℝ) / d) ≤ (1 / (‖c₀‖ / 2)) ^ ((2 : ℝ) / d) :=
    Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) hc_lb) h2d_nn
  have hlp_ub_nn : 0 ≤ 1 + logPlus (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d)) := by
    linarith [logPlus_pos (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d))]
  have h1 : (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
      (1 / ‖c‖) ^ ((2 : ℝ) / d) ≤
      (1 + logPlus (4 * (2 * ‖c₀‖) ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
      (1 / (‖c₀‖ / 2)) ^ ((2 : ℝ) / d) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hlog_le (by positivity)) hinv_le
      (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d : ℝ) ^ 2 * (32 / (D₀ / 4)) by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ δ ^ ((2 : ℝ) / d) * logPlus (1 / δ) by
      exact mul_nonneg (by positivity) (logPlus_pos _).le)
  simpa only [C, logPlus_def, mul_assoc] using h3

end UniformPerturbation

/-! ### Section 2: Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

/-- Exact sublevel set volume for the degenerate degree-2 binary form $P(s, t) = s^2$:
for every `0 < δ ≤ 1`, the sublevel set on `[-1, 1]²` has exact Lebesgue measure `4 √δ`,
witnessing sharpness of `volume_sublevel_binaryForm_highMult` at `d = 2, m = 2`. -/
public theorem volume_sublevel_sq_exact {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        |AlgebraicGeometry.evalBinaryForm 2 ![1, 0, 0] p.1 p.2| ≤ δ} =
      ENNReal.ofReal (4 * Real.sqrt δ) := by
  have heval : ∀ s t : ℝ, AlgebraicGeometry.evalBinaryForm 2 ![1, 0, 0] s t = s ^ 2 := fun s t ↦ by
    change (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ AlgebraicGeometry.veroneseHom 2 s t = s ^ 2
    simp [dotProduct, Fin.sum_univ_three, AlgebraicGeometry.veroneseHom_apply]
  have hsqrt_le : Real.sqrt δ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
  have hset : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        |AlgebraicGeometry.evalBinaryForm 2 ![1, 0, 0] p.1 p.2| ≤ δ} =
      Icc (-Real.sqrt δ) (Real.sqrt δ) ×ˢ Icc (-1) 1 := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, heval, abs_of_nonneg (sq_nonneg p.1)]
    constructor
    · rintro ⟨_, hp2, hsq⟩
      have habs : |p.1| ≤ Real.sqrt δ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      exact ⟨abs_le.mp habs, hp2⟩
    · rintro ⟨hp1, hp2⟩
      have habs : |p.1| ≤ Real.sqrt δ := abs_le.mpr hp1
      refine ⟨⟨by linarith, by linarith⟩, hp2, ?_⟩
      have h1 : |p.1| ^ 2 ≤ (Real.sqrt δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hδ.le] at h1
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [Real.sqrt_nonneg δ])]
  congr 1; ring

/-- Sharp lower bound for the well-curved degree-2 binary form $P(s, t) = s t$:
for every `0 < δ ≤ 1`,
$$|\{(s, t) \in [-1, 1]^2 : |s t| \le \delta\}| \ge 4 \delta (1 + \log(1 / \delta)),$$
witnessing sharpness of both the exponent `2 / d = 1` and the logarithmic factor in
`volume_sublevel_binaryForm_wellCurved`. -/
public theorem volume_sublevel_mul_sharp_lower {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (4 * δ * (1 + Real.log (1 / δ))) ≤
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          |AlgebraicGeometry.evalBinaryForm 2 ![0, 1, 0] p.1 p.2| ≤ δ} := by
  have heval : ∀ s t : ℝ, AlgebraicGeometry.evalBinaryForm 2 ![0, 1, 0] s t = s * t := fun s t ↦ by
    change (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ AlgebraicGeometry.veroneseHom 2 s t = s * t
    simp [dotProduct, Fin.sum_univ_three, AlgebraicGeometry.veroneseHom_apply]
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧ |p.1 * p.2| ≤ δ}
  have hS_eq : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      |AlgebraicGeometry.evalBinaryForm 2 ![0, 1, 0] p.1 p.2| ≤ δ} = S := by
    ext p; simp [S, heval]
  rw [hS_eq]
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd))
          measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  let g : ℝ → ENNReal := fun x ↦
    (Icc (-δ) δ).indicator (fun _ ↦ ENNReal.ofReal 2) x +
    (Ioc δ 1).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x +
    (Ico (-1) (-δ)).indicator (fun x ↦ ENNReal.ofReal (2 * δ / (-x))) x
  have hslice : ∀ x : ℝ, g x ≤ volume {y : ℝ | (x, y) ∈ S} := by
    intro x
    by_cases hx1 : x ∈ Icc (-δ) δ
    · have h2 : x ∉ Ioc δ 1 := fun h ↦ by linarith [hx1.2, h.1]
      have h3 : x ∉ Ico (-1) (-δ) := fun h ↦ by linarith [hx1.1, h.2]
      simp only [g, indicator_of_mem hx1, indicator_of_notMem h2, indicator_of_notMem h3, add_zero]
      have hsub : Icc (-1 : ℝ) 1 ⊆ {y : ℝ | (x, y) ∈ S} := fun y hy ↦ by
        refine ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, hy, ?_⟩
        rw [abs_mul]
        calc |x| * |y| ≤ δ * 1 := mul_le_mul (abs_le.mpr hx1) (abs_le.mpr hy) (abs_nonneg _) hδ.le
          _ = δ := mul_one δ
      calc ENNReal.ofReal 2 = volume (Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
        _ ≤ volume {y : ℝ | (x, y) ∈ S} := measure_mono hsub
    · by_cases hx2 : x ∈ Ioc δ 1
      · have h3 : x ∉ Ico (-1) (-δ) := fun h ↦ by linarith [hx2.1, h.2]
        simp only [g, indicator_of_notMem hx1, indicator_of_mem hx2, indicator_of_notMem h3,
          zero_add, add_zero]
        have hxpos : 0 < x := lt_trans hδ hx2.1
        have hsub : Icc (-(δ / x)) (δ / x) ⊆ {y : ℝ | (x, y) ∈ S} := fun y hy ↦ by
          have hdx_le : δ / x ≤ 1 := (div_le_one hxpos).mpr hx2.1.le
          refine ⟨⟨by linarith, hx2.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
          rw [abs_mul, abs_of_pos hxpos]
          have : |y| ≤ δ / x := abs_le.mpr hy
          exact (mul_le_mul_of_nonneg_left this hxpos.le).trans_eq (mul_div_cancel₀ δ hxpos.ne')
        calc ENNReal.ofReal (2 * δ / x) = volume (Icc (-(δ / x)) (δ / x)) := by
              rw [Real.volume_Icc]; congr 1; ring
          _ ≤ volume {y : ℝ | (x, y) ∈ S} := measure_mono hsub
      · by_cases hx3 : x ∈ Ico (-1) (-δ)
        · simp only [g, indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_mem hx3,
            zero_add]
          have hnxpos : 0 < -x := by linarith [hx3.2]
          have hsub : Icc (-(δ / (-x))) (δ / (-x)) ⊆ {y : ℝ | (x, y) ∈ S} := fun y hy ↦ by
            have hdx_le : δ / (-x) ≤ 1 := (div_le_one hnxpos).mpr (by linarith [hx3.2])
            refine ⟨⟨hx3.1, by linarith [hx3.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
            rw [abs_mul, abs_of_neg (by linarith : x < 0)]
            have : |y| ≤ δ / (-x) := abs_le.mpr hy
            exact (mul_le_mul_of_nonneg_left this hnxpos.le).trans_eq (mul_div_cancel₀ δ hnxpos.ne')
          calc ENNReal.ofReal (2 * δ / (-x)) = volume (Icc (-(δ / (-x))) (δ / (-x))) := by
                rw [Real.volume_Icc]; congr 1; ring
            _ ≤ volume {y : ℝ | (x, y) ∈ S} := measure_mono hsub
        · simp only [g, indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_notMem hx3,
            add_zero]; exact bot_le
  refine le_trans ?_ (lintegral_mono hslice)
  change ENNReal.ofReal (4 * δ * (1 + Real.log (1 / δ))) ≤
    ∫⁻ x, ((Icc (-δ) δ).indicator (fun _ ↦ ENNReal.ofReal 2) x +
      (Ioc δ 1).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x +
      (Ico (-1) (-δ)).indicator (fun x ↦ ENNReal.ofReal (2 * δ / (-x))) x)
  have hm0 : Measurable (fun x : ℝ ↦ (Icc (-δ) δ).indicator (fun _ ↦ ENNReal.ofReal 2) x) :=
    Measurable.indicator measurable_const measurableSet_Icc
  have hm1 : Measurable (fun x : ℝ ↦ (Ioc δ 1).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hm01 : Measurable fun x : ℝ ↦
      (Icc (-δ) δ).indicator (fun _ ↦ ENNReal.ofReal 2) x +
      (Ioc δ 1).indicator (fun x ↦ ENNReal.ofReal (2 * δ / x)) x := hm0.add hm1
  rw [lintegral_add_left hm01, lintegral_add_left hm0,
    lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ico]
  have hI0 : ∫⁻ _x in Icc (-δ) δ, ENNReal.ofReal 2 = ENNReal.ofReal (4 * δ) := by
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  have hcalc : ∫ x in δ..1, 2 * δ / x = 2 * δ * Real.log (1 / δ) := by
    have h1 : (fun x : ℝ ↦ 2 * δ / x) = fun x : ℝ ↦ (2 * δ) * x⁻¹ := by
      ext x; exact div_eq_mul_inv _ _
    rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hδ zero_lt_one]
  have hI1 : ∫⁻ x in Ioc δ 1, ENNReal.ofReal (2 * δ / x) =
      ENNReal.ofReal (2 * δ * Real.log (1 / δ)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 2 * δ / x) (Icc δ 1) :=
      continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le hδ hx.1).ne'
    have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * δ / x) (Ioc δ 1) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        div_nonneg (by positivity) (lt_trans hδ hx.1).le),
      ← intervalIntegral.integral_of_le hδ1, hcalc]
  have hI2 : ∫⁻ x in Ico (-1) (-δ), ENNReal.ofReal (2 * δ / (-x)) =
      ENNReal.ofReal (2 * δ * Real.log (1 / δ)) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hcont : ContinuousOn (fun x : ℝ ↦ 2 * δ / (-x)) (Icc (-1) (-δ)) :=
      continuousOn_const.div continuousOn_neg fun x hx ↦ by linarith [hx.2]
    have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * δ / (-x)) (Ioc (-1) (-δ)) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        div_nonneg (by positivity) (by linarith [hx.2])),
      ← intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ -δ)]
    have hcomp : ∫ x in (-1 : ℝ)..(-δ), 2 * δ / (-x) = ∫ x in δ..1, 2 * δ / x := by
      rw [intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := -δ)
        (f := fun x : ℝ ↦ 2 * δ / x), neg_neg, neg_neg]
    rw [hcomp, hcalc]
  have hlog_nn : 0 ≤ 2 * δ * Real.log (1 / δ) :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ).mpr hδ1))
  rw [hI0, hI1, hI2, ← ENNReal.ofReal_add (by positivity) hlog_nn,
    ← ENNReal.ofReal_add (by positivity) hlog_nn]
  refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl

end SharpnessWitnesses

end Polynomial
