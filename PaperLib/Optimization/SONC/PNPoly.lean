module

public import PaperLib.Optimization.SONC.Decomposition
public import PaperLib.Optimization.SONC.RatSOBS

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Power Substitution and PN-Polynomial Invariance

This module establishes the reduction from general polynomials to PN-polynomials (`pnPoly`,
`IsPNPoly`) and odd-power exponent scaling invariance for the SONC cone (`soncCone`):

- `Optimization.SONC.pnPoly`, `Optimization.SONC.IsPNPoly`: PN-polynomial companion and
  predicate (`posEvenSupport` invariant, all remaining coefficients nonpositive).
- `Optimization.SONC.mem_soncCone_iff_pnPoly_mem_soncCone`: invariance of `soncCone` under
  replacing a polynomial by its PN companion `pnPoly f`.
- `Optimization.SONC.scaleMvPoly_mem_soncCone_iff_of_odd`: odd-power substitution invariance
  `f ∈ soncCone σ ↔ scaleMvPoly r f ∈ soncCone σ` for odd `r`.
- `Optimization.SONC.IsPNPoly.scaleMvPoly_mem_soncCone_iff_of_pos`: positive scaling invariance
  for PN-polynomials.

## Main declarations

- `Optimization.SONC.pnPoly`, `Optimization.SONC.IsPNPoly`,
  `Optimization.SONC.mem_soncCone_iff_pnPoly_mem_soncCone`.
- `Optimization.SONC.scaleMvPoly_mem_soncCone_iff_of_odd`,
  `Optimization.SONC.IsPNPoly.scaleMvPoly_mem_soncCone_iff_of_pos`,
  `Optimization.SONC.IsProperCircuitSupport.circuitPoly_isPNPoly`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

/-! ### Odd-power and PN-polynomial invariance -/

section OddPowerAndPNPoly

variable {σ : Type*}

/-- The PN-polynomial companion `pnPoly f` obtained from `f` by keeping positive even-exponent
monomials unchanged and negating the absolute value of every remaining coefficient. -/
noncomputable def pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ α ∈ posEvenSupport f, C (f.coeff α) * monomial α 1 +
    ∑ β ∈ negSupport f, C (-|f.coeff β|) * monomial β 1

/-- Definitional formula for `Optimization.SONC.pnPoly`. -/
theorem pnPoly_def [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    pnPoly f =
      ∑ α ∈ posEvenSupport f, C (f.coeff α) * monomial α 1 +
        ∑ β ∈ negSupport f, C (-|f.coeff β|) * monomial β 1 := rfl

/-- A polynomial `f` is a *PN-polynomial* (`IsPNPoly f`) if every coefficient outside
`posEvenSupport f` is strictly negative (`f.coeff β < 0` for all `β ∈ negSupport f`). -/
def IsPNPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) : Prop :=
  ∀ β ∈ negSupport f, f.coeff β < 0

/-- Definitional formula for `Optimization.SONC.IsPNPoly`. -/
theorem isPNPoly_def [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    IsPNPoly f ↔ ∀ β ∈ negSupport f, f.coeff β < 0 := Iff.rfl

/-- Characterization of `Optimization.SONC.IsPNPoly`. -/
@[simp, grind =]
theorem isPNPoly_iff [DecidableEq σ] {f : MvPolynomial σ ℝ} :
    IsPNPoly f ↔ ∀ β ∈ negSupport f, f.coeff β < 0 := Iff.rfl

private lemma coeff_sum_C_mul_monomial [DecidableEq σ] {s : Finset (σ →₀ ℕ)} (c : (σ →₀ ℕ) → ℝ)
    (γ : σ →₀ ℕ) :
    (∑ α ∈ s, C (c α) * monomial α 1).coeff γ = if γ ∈ s then c γ else 0 := by
  classical
  simp only [C_mul_monomial, mul_one, coeff_sum, coeff_monomial]
  by_cases hγ : γ ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h, Finset.sum_eq_single γ]
    · simp
    · intro α _ hne; simp [hne]
    · intro h; exact absurd hγ h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]
    exact Finset.sum_eq_zero fun α hα ↦ by
      have hne : α ≠ γ := fun h ↦ hγ (h ▸ hα)
      simp [hne]

theorem coeff_pnPoly_of_mem_posEvenSupport [DecidableEq σ] {f : MvPolynomial σ ℝ} {α : σ →₀ ℕ}
    (hα : α ∈ posEvenSupport f) : (pnPoly f).coeff α = f.coeff α := by
  have hnot : α ∉ negSupport f := fun h ↦ (Finset.mem_sdiff.mp h).2 hα
  rw [pnPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum_C_mul_monomial,
    coeff_sum_C_mul_monomial]
  simp [hα, hnot]

theorem coeff_pnPoly_of_mem_negSupport [DecidableEq σ] {f : MvPolynomial σ ℝ} {β : σ →₀ ℕ}
    (hβ : β ∈ negSupport f) : (pnPoly f).coeff β = -|f.coeff β| := by
  have hnot : β ∉ posEvenSupport f := (Finset.mem_sdiff.mp hβ).2
  rw [pnPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum_C_mul_monomial,
    coeff_sum_C_mul_monomial]
  simp [hβ, hnot]

theorem coeff_pnPoly_of_notMem_support [DecidableEq σ] {f : MvPolynomial σ ℝ} {γ : σ →₀ ℕ}
    (hγ : γ ∉ f.support) : (pnPoly f).coeff γ = 0 := by
  have h1 : γ ∉ posEvenSupport f := fun h ↦ hγ (mem_posEvenSupport_iff.mp h).1
  have h2 : γ ∉ negSupport f := fun h ↦ hγ (mem_negSupport_iff.mp h).1
  rw [pnPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum_C_mul_monomial,
    coeff_sum_C_mul_monomial]
  simp [h1, h2]

@[simp]
theorem support_pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    (pnPoly f).support = f.support := by
  ext γ
  simp only [mem_support_iff, ne_eq]
  by_cases hγ : γ ∈ f.support
  · by_cases hp : γ ∈ posEvenSupport f
    · rw [coeff_pnPoly_of_mem_posEvenSupport hp]
    · have hn : γ ∈ negSupport f := Finset.mem_sdiff.mpr ⟨hγ, hp⟩
      rw [coeff_pnPoly_of_mem_negSupport hn]
      have hne : f.coeff γ ≠ 0 := mem_support_iff.mp hγ
      simp [hne]
  · rw [coeff_pnPoly_of_notMem_support hγ]
    have h0 : f.coeff γ = 0 := notMem_support_iff.mp hγ
    simp [h0]

@[simp]
theorem posEvenSupport_pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    posEvenSupport (pnPoly f) = posEvenSupport f := by
  ext α
  rw [mem_posEvenSupport_iff, mem_posEvenSupport_iff, support_pnPoly]
  by_cases hα : α ∈ f.support
  · by_cases hp : α ∈ posEvenSupport f
    · rw [coeff_pnPoly_of_mem_posEvenSupport hp]
    · have hn : α ∈ negSupport f := Finset.mem_sdiff.mpr ⟨hα, hp⟩
      rw [coeff_pnPoly_of_mem_negSupport hn]
      have hnot : ¬(EvenExponent α ∧ 0 < -|f.coeff α|) := fun h ↦ by
        linarith [abs_nonneg (f.coeff α)]
      have hnot' : ¬(EvenExponent α ∧ 0 < f.coeff α) := (mem_negSupport_iff.mp hn).2
      exact ⟨fun h ↦ absurd ⟨h.2.1, h.2.2⟩ hnot, fun h ↦ absurd ⟨h.2.1, h.2.2⟩ hnot'⟩
  · simp [hα]

@[simp]
theorem negSupport_pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    negSupport (pnPoly f) = negSupport f := by
  ext α
  simp only [mem_negSupport_iff, support_pnPoly]
  constructor <;> rintro ⟨hα, hnot⟩ <;> refine ⟨hα, fun h ↦ hnot ?_⟩
  · have hm : α ∈ posEvenSupport (pnPoly f) := by
      rw [posEvenSupport_pnPoly]; exact mem_posEvenSupport_iff.mpr ⟨hα, h.1, h.2⟩
    exact ⟨(mem_posEvenSupport_iff.mp hm).2.1, (mem_posEvenSupport_iff.mp hm).2.2⟩
  · have hm : α ∈ posEvenSupport f := by
      rw [← posEvenSupport_pnPoly]
      exact mem_posEvenSupport_iff.mpr ⟨support_pnPoly f ▸ hα, h.1, h.2⟩
    exact ⟨(mem_posEvenSupport_iff.mp hm).2.1, (mem_posEvenSupport_iff.mp hm).2.2⟩

@[simp]
theorem circuitFamilies_pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    circuitFamilies (pnPoly f) β = circuitFamilies f β := by
  ext T
  rw [mem_circuitFamilies_iff, mem_circuitFamilies_iff, posEvenSupport_pnPoly]

@[simp]
theorem remainingPosEvenSupport_pnPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    remainingPosEvenSupport (pnPoly f) = remainingPosEvenSupport f := by
  ext α
  simp [mem_remainingPosEvenSupport_iff]

theorem pnPoly_isPNPoly [DecidableEq σ] (f : MvPolynomial σ ℝ) : IsPNPoly (pnPoly f) := by
  intro β hβ
  rw [negSupport_pnPoly] at hβ
  rw [coeff_pnPoly_of_mem_negSupport hβ]
  have hne : f.coeff β ≠ 0 := mem_support_iff.mp (mem_negSupport_iff.mp hβ).1
  linarith [abs_pos.mpr hne]

theorem pnPoly_eq_self_of_isPNPoly [DecidableEq σ] {f : MvPolynomial σ ℝ} (hf : IsPNPoly f) :
    pnPoly f = f := by
  ext γ
  by_cases hγ : γ ∈ f.support
  · by_cases hp : γ ∈ posEvenSupport f
    · exact coeff_pnPoly_of_mem_posEvenSupport hp
    · have hn : γ ∈ negSupport f := Finset.mem_sdiff.mpr ⟨hγ, hp⟩
      rw [coeff_pnPoly_of_mem_negSupport hn, abs_of_neg (hf γ hn), neg_neg]
  · rw [coeff_pnPoly_of_notMem_support hγ, notMem_support_iff.mp hγ]

theorem pnPoly_eq_self_iff [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    pnPoly f = f ↔ IsPNPoly f :=
  ⟨fun h ↦ h ▸ pnPoly_isPNPoly f, pnPoly_eq_self_of_isPNPoly⟩

theorem eval_pnPoly_le_eval [DecidableEq σ] (f : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval (fun i ↦ |x i|) (pnPoly f) ≤ eval x f := by
  have hf : f = ∑ α ∈ posEvenSupport f, C (f.coeff α) * monomial α 1 +
      ∑ β ∈ negSupport f, C (f.coeff β) * monomial β 1 := by
    ext γ
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum_C_mul_monomial,
      coeff_sum_C_mul_monomial]
    by_cases hγ : γ ∈ f.support
    · by_cases hp : γ ∈ posEvenSupport f
      · have hn : γ ∉ negSupport f := fun h ↦ (Finset.mem_sdiff.mp h).2 hp
        simp [hp, hn]
      · have hn : γ ∈ negSupport f := Finset.mem_sdiff.mpr ⟨hγ, hp⟩
        simp [hp, hn]
    · have hp : γ ∉ posEvenSupport f := fun h ↦ hγ (mem_posEvenSupport_iff.mp h).1
      have hn : γ ∉ negSupport f := fun h ↦ hγ (mem_negSupport_iff.mp h).1
      rw [notMem_support_iff.mp hγ]; simp [hp, hn]
  conv_rhs => rw [hf]
  rw [pnPoly, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  refine add_le_add ?_ ?_
  · refine le_of_eq (Finset.sum_congr rfl fun α hα ↦ ?_)
    simp only [map_mul, eval_C, eval_monomial_one_abs_of_even (mem_posEvenSupport_iff.mp hα).2.1]
  · refine Finset.sum_le_sum fun β _ ↦ ?_
    simp only [map_mul, eval_C, eval_monomial, one_mul, Finsupp.prod]
    have habs : (∏ i ∈ β.support, |x i| ^ β i) = |∏ i ∈ β.support, x i ^ β i| := by
      rw [Finset.abs_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (abs_pow (x i) (β i)).symm
    rw [habs, neg_mul, ← abs_mul]
    exact neg_abs_le (f.coeff β * ∏ i ∈ β.support, x i ^ β i)

theorem eval_nonneg_of_pnPoly_nonneg [DecidableEq σ] {f : MvPolynomial σ ℝ}
    (hf : ∀ x : σ → ℝ, 0 ≤ eval x (pnPoly f)) (x : σ → ℝ) : 0 ≤ eval x f :=
  (hf fun i ↦ |x i|).trans (eval_pnPoly_le_eval f x)

private lemma mem_soncCone_of_signFlip [DecidableEq σ] (p q : MvPolynomial σ ℝ)
    (hpos : posEvenSupport p = posEvenSupport q)
    (hneg : negSupport p = negSupport q)
    (hcf : ∀ β, circuitFamilies p β = circuitFamilies q β)
    (hrem : remainingPosEvenSupport p = remainingPosEvenSupport q)
    (hcp : ∀ α ∈ posEvenSupport p, p.coeff α = q.coeff α)
    (hcn : ∀ β ∈ negSupport p, |p.coeff β| = |q.coeff β|)
    (hce : ∀ β ∈ negSupport p, EvenExponent β → p.coeff β = q.coeff β)
    (hp : p ∈ soncCone σ) : q ∈ soncCone σ := by
  rw [mem_soncCone_iff_decomposition] at hp ⊢
  obtain ⟨g, e, hg, he, he_rem, hp_eq⟩ := hp
  let g' : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
    if p.coeff β = q.coeff β then g β T
    else g β T + C (-2 * (g β T).coeff β) * monomial β 1
  have hg'_coeff : ∀ β ∈ negSupport p, ∀ T ∈ circuitFamilies p β, ∀ γ,
      (g' β T).coeff γ =
        if γ = β ∧ p.coeff β ≠ q.coeff β then -(g β T).coeff β else (g β T).coeff γ := by
    intro β _ T _ γ
    by_cases heq : p.coeff β = q.coeff β <;> by_cases hγ : γ = β
    · simp [g', heq, hγ]
    · simp [g', heq, hγ]
    · subst hγ
      dsimp only [g']
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, heq⟩ h), AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, C_mul_monomial, mul_one, coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ring
    · dsimp only [g']
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
        ite_eq_right_iff.mpr (fun (h : γ = β ∧ p.coeff β ≠ q.coeff β) ↦ absurd h.1 hγ),
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, C_mul_monomial, mul_one, coeff_monomial,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hγ), add_zero]
  refine ⟨g', e, ?_, fun α hα ↦ he α (hpos ▸ hα), fun α hα ↦ by
      have := he_rem α (hrem ▸ hα)
      rwa [hcp α (Finset.sdiff_subset (hrem ▸ hα))] at this, ?_⟩
  · intro β hβ T hT
    have hβp : β ∈ negSupport p := hneg ▸ hβ
    have hTp : T ∈ circuitFamilies p β := hcf β ▸ hT
    have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβp hTp
    rcases hg β hβp T hTp with h0 | ⟨c, d, hc, hd, hpoly⟩
    · left; dsimp only [g']; split_ifs <;> simp [h0]
    · by_cases heq : p.coeff β = q.coeff β
      · right; refine ⟨c, d, hc, heq ▸ hd, ?_⟩
        dsimp only [g']; simp [heq, hpoly]
      · right
        have hnot_ev : ¬EvenExponent β := fun hev ↦ heq (hce β hβp hev)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ev] at hd
        have hqcoeff : q.coeff β = -p.coeff β :=
          (abs_eq_abs.mp (hcn β hβp)).elim (fun h ↦ absurd h heq) fun h ↦ by linarith
        refine ⟨c, -d, hc, ?_, ?_⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ev]
          refine ⟨?_, by simpa using hd.2⟩
          rw [hqcoeff]; simpa [neg_mul_neg] using hd.1
        · dsimp only [g']
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, hpoly,
            coeff_circuitPoly_self_of_notMem _ _ hprop.2, circuitPoly_def, circuitPoly_def]
          simp only [map_neg, map_mul, map_ofNat]
          ring
  · rw [← hpos, ← hneg]
    simp_rw [← hcf]
    ext γ
    have hp_coeff := congrArg (fun r : MvPolynomial σ ℝ ↦ r.coeff γ) hp_eq
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum] at hp_coeff ⊢
    by_cases hγp : γ ∈ posEvenSupport p
    · have hne : ∀ β ∈ negSupport p, γ ≠ β := fun β hβ h ↦
        (mem_negSupport_iff.mp hβ).2 (h ▸ (mem_posEvenSupport_iff.mp hγp).2)
      have hsum_eq : ∑ β ∈ negSupport p, ∑ T ∈ circuitFamilies p β, (g' β T).coeff γ =
          ∑ β ∈ negSupport p, ∑ T ∈ circuitFamilies p β, (g β T).coeff γ :=
        Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun T hT ↦ by
          rw [hg'_coeff β hβ T hT γ, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (hne β hβ)]
      rw [hsum_eq, ← hp_coeff, hcp γ hγp]
    · have he0 : ∑ α ∈ posEvenSupport p, (C (e α) * monomial α 1).coeff γ = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by
          have hne : α ≠ γ := fun h ↦ hγp (h ▸ hα)
          simp [C_mul_monomial, hne]
      rw [he0, add_zero] at hp_coeff ⊢
      have hother : ∀ β ∈ negSupport p, β ≠ γ → ∀ T ∈ circuitFamilies p β,
          (g' β T).coeff γ = 0 ∧ (g β T).coeff γ = 0 := fun β hβ hne T hT ↦ by
        have hγT : γ ∉ T := fun h ↦ hγp ((mem_circuitFamilies_iff.mp hT).1 h)
        have hg0 : (g β T).coeff γ = 0 := by
          rcases hg β hβ T hT with h0 | ⟨c, d, _, _, hpoly⟩
          · simp [h0]
          · rw [hpoly, coeff_circuitPoly_of_notMem _ _ _ _ hγT hne.symm]
        rw [hg'_coeff β hβ T hT γ, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne.symm]
        exact ⟨hg0, hg0⟩
      by_cases hγn : γ ∈ negSupport p
      · have hsg : ∑ β ∈ negSupport p, ∑ T ∈ circuitFamilies p β, (g β T).coeff γ =
            ∑ T ∈ circuitFamilies p γ, (g γ T).coeff γ := by
          rw [← Finset.add_sum_erase _ _ hγn, Finset.sum_eq_zero (fun β hβ ↦ Finset.sum_eq_zero
            fun T hT ↦ (hother β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ) T hT).2),
            add_zero]
        have hsg' : ∑ β ∈ negSupport p, ∑ T ∈ circuitFamilies p β, (g' β T).coeff γ =
            ∑ T ∈ circuitFamilies p γ, (g' γ T).coeff γ := by
          rw [← Finset.add_sum_erase _ _ hγn, Finset.sum_eq_zero (fun β hβ ↦ Finset.sum_eq_zero
            fun T hT ↦ (hother β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ) T hT).1),
            add_zero]
        rw [hsg] at hp_coeff
        rw [hsg']
        by_cases heq : p.coeff γ = q.coeff γ
        · rw [← heq, hp_coeff]
          exact Finset.sum_congr rfl fun T hT ↦ by simp [hg'_coeff γ hγn T hT γ, heq]
        · have hqcoeff : q.coeff γ = -p.coeff γ :=
            (abs_eq_abs.mp (hcn γ hγn)).elim (fun h ↦ absurd h heq) fun h ↦ by linarith
          rw [hqcoeff, hp_coeff, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun T hT ↦ by simp [hg'_coeff γ hγn T hT γ, heq]
      · have hnotq : γ ∉ q.support := fun hqsup ↦ by
          by_cases hqp : γ ∈ posEvenSupport q
          · exact hγp (hpos ▸ hqp)
          · exact hγn (hneg ▸ Finset.mem_sdiff.mpr ⟨hqsup, hqp⟩)
        rw [notMem_support_iff.mp hnotq]
        exact (Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun T hT ↦
          (hother β hβ (fun h ↦ hγn (h ▸ hβ)) T hT).1).symm

/-- Membership in `soncCone σ` is invariant under replacing `f` by its PN companion `pnPoly f`. -/
theorem mem_soncCone_iff_pnPoly_mem_soncCone [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    f ∈ soncCone σ ↔ pnPoly f ∈ soncCone σ := by
  have hlt : ∀ β ∈ negSupport f, EvenExponent β → f.coeff β < 0 := fun β hβ hev ↦ by
    have hn := mem_negSupport_iff.mp hβ
    exact lt_of_le_of_ne (not_lt.mp fun hgt ↦ hn.2 ⟨hev, hgt⟩) (mem_support_iff.mp hn.1)
  refine ⟨fun hf ↦ mem_soncCone_of_signFlip f (pnPoly f) (posEvenSupport_pnPoly f).symm
      (negSupport_pnPoly f).symm (fun β ↦ (circuitFamilies_pnPoly f β).symm)
      (remainingPosEvenSupport_pnPoly f).symm
      (fun α hα ↦ (coeff_pnPoly_of_mem_posEvenSupport hα).symm)
      (fun β hβ ↦ by rw [coeff_pnPoly_of_mem_negSupport hβ, abs_neg, abs_abs])
      (fun β hβ hev ↦ by
        rw [coeff_pnPoly_of_mem_negSupport hβ, abs_of_neg (hlt β hβ hev), neg_neg]) hf,
    fun hpn ↦ mem_soncCone_of_signFlip (pnPoly f) f (posEvenSupport_pnPoly f)
      (negSupport_pnPoly f) (circuitFamilies_pnPoly f) (remainingPosEvenSupport_pnPoly f)
      (fun α hα ↦ coeff_pnPoly_of_mem_posEvenSupport (posEvenSupport_pnPoly f ▸ hα))
      (fun β hβ ↦ by
        rw [negSupport_pnPoly] at hβ
        rw [coeff_pnPoly_of_mem_negSupport hβ, abs_neg, abs_abs])
      (fun β hβ hev ↦ by
        rw [negSupport_pnPoly] at hβ
        rw [coeff_pnPoly_of_mem_negSupport hβ, abs_of_neg (hlt β hβ hev), neg_neg]) hpn⟩

/-- Integer scaling preserves evenness of exponent vectors. -/
theorem evenExponent_nsmul {r : ℕ} {α : σ →₀ ℕ} (hα : EvenExponent α) :
    EvenExponent (r • α) := fun i ↦ by
  rw [Finsupp.smul_apply, smul_eq_mul]; exact Even.mul_left (hα i) r

/-- Odd integer scaling preserves and reflects evenness of exponent vectors. -/
theorem evenExponent_nsmul_iff {r : ℕ} (hr : Odd r) {α : σ →₀ ℕ} :
    EvenExponent (r • α) ↔ EvenExponent α := by
  refine ⟨fun h i ↦ ?_, evenExponent_nsmul⟩
  have hi := h i
  rw [Finsupp.smul_apply, smul_eq_mul, Nat.even_mul] at hi
  exact hi.resolve_left (Nat.not_even_iff_odd.mpr hr)

/-- Positive scalar multiplication on `σ →₀ ℕ` is injective. -/
theorem nsmul_right_injective_nat {r : ℕ} (hr : 0 < r) :
    Function.Injective (fun α : σ →₀ ℕ ↦ r • α) := fun α₁ α₂ h ↦ by
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left hr hi

private lemma div_nsmul_nat {r : ℕ} (hr : 0 < r) (α : σ →₀ ℕ) :
    (r • α).mapRange (· / r) (Nat.zero_div r) = α := by
  ext i; simp [Nat.mul_div_cancel_left _ hr]

private lemma affineIndependent_image_nsmul_iff [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    (T : Finset (σ →₀ ℕ)) :
    AffineIndependent ℝ (fun α' : T.image (r • ·) ↦ expToReal α'.1) ↔
      AffineIndependent ℝ (fun α : T ↦ expToReal α.1) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  let e : T ≃ T.image (r • ·) :=
    { toFun := fun α ↦ ⟨r • α.1, Finset.mem_image_of_mem _ α.2⟩
      invFun := fun α' ↦ ⟨α'.1.mapRange (· / r) (Nat.zero_div r), by
        rcases Finset.mem_image.mp α'.2 with ⟨a, ha, hae⟩
        rw [← hae, div_nsmul_nat hr]; exact ha⟩
      left_inv := fun α ↦ Subtype.ext (div_nsmul_nat hr α.1)
      right_inv := fun α' ↦ Subtype.ext (by
        rcases Finset.mem_image.mp α'.2 with ⟨a, _, hae⟩
        dsimp only; rw [← hae, div_nsmul_nat hr]) }
  let L : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun x ↦ (r : ℝ) • x
      invFun := fun x ↦ (r : ℝ)⁻¹ • x
      left_inv := fun x ↦ by ext i; simp [hr0]
      right_inv := fun x ↦ by ext i; simp [hr0]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ smul_comm (r : ℝ) c x }
  have hcomp : (fun α : T ↦ expToReal (e α).1) = L.toAffineEquiv ∘ (fun α : T ↦ expToReal α.1) := by
    ext α i; simp [e, L]
  rw [affineIndependent_iff, affineIndependent_iff]
  constructor
  · intro h s w hw0 hwv α hα
    let s' := s.map e.toEmbedding
    let w' : T.image (r • ·) → ℝ := fun α' ↦ w (e.symm α')
    have hw0' : ∑ α' ∈ s', w' α' = 0 := by simpa [s', w'] using hw0
    have hwv' : ∑ α' ∈ s', w' α' • expToReal α'.1 = 0 := by
      rw [Finset.sum_map]
      have hs' : ∑ x ∈ s, w' (e.toEmbedding x) • expToReal (e.toEmbedding x).1 =
          L (∑ x ∈ s, w x • expToReal x.1) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          have hx := congrArg (fun f : T → σ → ℝ ↦ f x) hcomp
          simp only [Function.comp_apply, LinearEquiv.coe_toAffineEquiv] at hx
          simp [w', hx]
      rw [hs', hwv, map_zero]
    simpa [w'] using h s' w' hw0' hwv' (e α) (Finset.mem_map.mpr ⟨α, hα, rfl⟩)
  · intro h s' w' hw0' hwv' α' hα'
    let s := s'.map e.symm.toEmbedding
    let w : T → ℝ := fun α ↦ w' (e α)
    have hw0 : ∑ α ∈ s, w α = 0 := by simpa [s, w] using hw0'
    have hwv : ∑ α ∈ s, w α • expToReal α.1 = 0 := by
      rw [Finset.sum_map]
      have hs : L (∑ x ∈ s', w (e.symm.toEmbedding x) • expToReal (e.symm.toEmbedding x).1) =
          ∑ x ∈ s', w' x • expToReal x.1 := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          have hx := congrArg (fun f : T → σ → ℝ ↦ f (e.symm x)) hcomp
          simp only [Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
            Equiv.apply_symm_apply] at hx
          simp [w, hx]
      exact L.injective (by rw [hs, hwv', map_zero])
    simpa [w] using h s w hw0 hwv (e.symm α') (Finset.mem_map.mpr ⟨α', hα', rfl⟩)

private lemma isCircuitSupport_image_nsmul [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} (hT : IsCircuitSupport T β) :
    IsCircuitSupport (T.image (r • ·)) (r • β) := by
  refine ⟨⟨fun α' hα' ↦ ?_, (affineIndependent_image_nsmul_iff hr T).mpr hT.1.2⟩,
    fun α' ↦ circuitWeights T β (α'.mapRange (· / r) (Nat.zero_div r)), ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp hα' with ⟨α, hα, rfl⟩; exact evenExponent_nsmul (hT.1.1 α hα)
  · intro α' hα'; rcases Finset.mem_image.mp hα' with ⟨α, hα, rfl⟩
    dsimp only; rw [div_nsmul_nat hr]; exact hT.circuitWeights_pos hα
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
    exact (Finset.sum_congr rfl fun α _ ↦ by rw [div_nsmul_nat hr]).trans hT.sum_circuitWeights
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
    have hsum : ∑ α ∈ T, circuitWeights T β ((r • α).mapRange (· / r) (Nat.zero_div r)) •
        expToReal (r • α) = (r : ℝ) • ∑ α ∈ T, circuitWeights T β α • expToReal α := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [div_nsmul_nat hr, smul_comm]; congr 1; ext i; simp
    rw [hsum, hT.sum_circuitWeights_smul]
    ext i; simp

private lemma isCircuitSupport_of_image_nsmul [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    {T : Finset (σ →₀ ℕ)} (hTev : ∀ α ∈ T, EvenExponent α) {β : σ →₀ ℕ}
    (hT' : IsCircuitSupport (T.image (r • ·)) (r • β)) :
    IsCircuitSupport T β := by
  refine ⟨⟨hTev, (affineIndependent_image_nsmul_iff hr T).mp hT'.1.2⟩,
    fun α ↦ circuitWeights (T.image (r • ·)) (r • β) (r • α),
    fun α hα ↦ hT'.circuitWeights_pos (Finset.mem_image_of_mem _ hα), ?_, ?_⟩
  · have := hT'.sum_circuitWeights
    rwa [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)] at this
  · have hcomb := hT'.sum_circuitWeights_smul
    rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)] at hcomb
    have hsmul : (r : ℝ) • ∑ α ∈ T, circuitWeights (T.image (r • ·)) (r • β) (r • α) •
        expToReal α = (r : ℝ) • expToReal β := by
      rw [Finset.smul_sum]
      calc ∑ α ∈ T, (r : ℝ) • (circuitWeights (T.image (r • ·)) (r • β) (r • α) • expToReal α)
        _ = ∑ α ∈ T, circuitWeights (T.image (r • ·)) (r • β) (r • α) • expToReal (r • α) :=
            Finset.sum_congr rfl fun α _ ↦ by rw [smul_comm]; congr 1; ext i; simp
        _ = expToReal (r • β) := hcomb
        _ = (r : ℝ) • expToReal β := by ext i; simp
    exact (smul_right_injective (σ → ℝ) (Nat.cast_ne_zero.mpr hr.ne')).eq_iff.mp hsmul

private lemma circuitWeights_image_nsmul [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} (hT : IsCircuitSupport T β) {α : σ →₀ ℕ} (hα : α ∈ T) :
    circuitWeights (T.image (r • ·)) (r • β) (r • α) = circuitWeights T β α := by
  have hw1 : ∑ α' ∈ T.image (r • ·),
      circuitWeights T β (α'.mapRange (· / r) (Nat.zero_div r)) = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
    exact (Finset.sum_congr rfl fun a _ ↦ by rw [div_nsmul_nat hr]).trans hT.sum_circuitWeights
  have hwβ : ∑ α' ∈ T.image (r • ·),
      circuitWeights T β (α'.mapRange (· / r) (Nat.zero_div r)) • expToReal α' =
      expToReal (r • β) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
    have hsmul : ∑ a ∈ T, circuitWeights T β ((r • a).mapRange (· / r) (Nat.zero_div r)) •
        expToReal (r • a) = (r : ℝ) • ∑ a ∈ T, circuitWeights T β a • expToReal a := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [div_nsmul_nat hr, smul_comm]; congr 1; ext i; simp
    rw [hsmul, hT.sum_circuitWeights_smul]; ext i; simp
  have heq := (isCircuitSupport_image_nsmul hr hT).eq_circuitWeights_of_affineCombination hw1 hwβ
    (Finset.mem_image_of_mem _ hα)
  rw [div_nsmul_nat hr] at heq
  exact heq.symm

private lemma circuitNumber_image_nsmul [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} (hT : IsCircuitSupport T β)
    (c c' : (σ →₀ ℕ) → ℝ) (hcc' : ∀ α ∈ T, c' (r • α) = c α) :
    circuitNumber c' (T.image (r • ·)) (r • β) = circuitNumber c T β := by
  rw [circuitNumber_def, Finset.prod_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  rw [hcc' α hα, circuitWeights_image_nsmul hr hT hα]

private lemma scaleMvPoly_circuitPoly [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ) :
    scaleMvPoly r (circuitPoly c T d β) =
      circuitPoly (fun γ ↦ c (γ.mapRange (· / r) (Nat.zero_div r)))
        (T.image (r • ·)) d (r • β) := by
  simp only [circuitPoly_def, map_sub, map_sum, map_mul, scaleMvPoly_C, scaleMvPoly_monomial]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [div_nsmul_nat hr]

/-- Positive integer power substitution `scaleMvPoly r` maps `soncCone σ` into itself. -/
theorem scaleMvPoly_mem_soncCone_of_mem {r : ℕ} (hr : 0 < r) {f : MvPolynomial σ ℝ}
    (hf : f ∈ soncCone σ) : scaleMvPoly r f ∈ soncCone σ := by
  classical
  rw [mem_soncCone_iff_exists_fin_sum] at hf
  obtain ⟨n, g, hg, rfl⟩ := hf
  rw [map_sum]
  refine Finset.sum_induction _ (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
    zero_mem_soncCone fun i _ ↦ ?_
  rcases hg i with ⟨c, α, hc, hα, hgi⟩ | ⟨c, T, d, β, hT, hc, hgi, hnonneg⟩
  · rw [hgi, map_mul, scaleMvPoly_C, scaleMvPoly_monomial]
    exact subset_soncCone (isNonnegCircuit_monomial hc (evenExponent_nsmul hα))
  · rw [hgi, scaleMvPoly_circuitPoly hr]
    refine subset_soncCone (Or.inr ⟨_, T.image (r • ·), d, r • β,
      isCircuitSupport_image_nsmul hr hT, fun α' hα' ↦ ?_, rfl, fun x ↦ ?_⟩)
    · rcases Finset.mem_image.mp hα' with ⟨α, hα, rfl⟩; rw [div_nsmul_nat hr]; exact hc α hα
    · rw [← scaleMvPoly_circuitPoly hr, eval_scaleMvPoly, ← hgi]; exact hnonneg fun j ↦ x j ^ r

private lemma scaleMvPoly_mem_soncCone_of_scaled [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    {f : MvPolynomial σ ℝ}
    (hpos_eq : posEvenSupport (scaleMvPoly r f) = (posEvenSupport f).image (r • ·))
    (hneg_eq : negSupport (scaleMvPoly r f) = (negSupport f).image (r • ·))
    (hodd_or_pn : Odd r ∨ IsPNPoly f)
    (hF : scaleMvPoly r f ∈ soncCone σ) : f ∈ soncCone σ := by
  let F := scaleMvPoly r f
  obtain ⟨gF, eF, hgF, heF, heF_rem, hF_eq⟩ := (mem_soncCone_iff_decomposition F).mp hF
  have hcf : ∀ β ∈ negSupport f, ∀ T, T ∈ circuitFamilies f β ↔
      T.image (r • ·) ∈ circuitFamilies F (r • β) := by
    intro β _ T
    rw [mem_circuitFamilies_iff, mem_circuitFamilies_iff, hpos_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Finset.image_subset_image h1, isCircuitSupport_image_nsmul hr h2⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    have hTsub : T ⊆ posEvenSupport f := fun α hα ↦ by
      rcases Finset.mem_image.mp (h1 (Finset.mem_image_of_mem _ hα)) with ⟨α₀, hα₀, heq⟩
      exact (nsmul_right_injective_nat hr heq) ▸ hα₀
    exact ⟨hTsub, isCircuitSupport_of_image_nsmul hr
      (fun α hα ↦ (mem_posEvenSupport_iff.mp (hTsub hα)).2.1) h2⟩
  have hcf_image : ∀ β ∈ negSupport f,
      circuitFamilies F (r • β) = (circuitFamilies f β).image (Finset.image (r • ·)) := by
    intro β hβ
    ext T'
    rw [Finset.mem_image]
    constructor
    · intro hT'
      have hT'sub : T' ⊆ (posEvenSupport f).image (r • ·) :=
        hpos_eq ▸ (mem_circuitFamilies_iff.mp hT').1
      let T : Finset (σ →₀ ℕ) := T'.image (fun γ ↦ γ.mapRange (· / r) (Nat.zero_div r))
      have hTeq : T.image (r • ·) = T' := by
        ext γ
        simp only [Finset.mem_image, T]
        constructor
        · rintro ⟨α, ⟨γ', hγ', rfl⟩, rfl⟩
          rcases Finset.mem_image.mp (hT'sub hγ') with ⟨α₀, _, rfl⟩
          rwa [div_nsmul_nat hr]
        · intro hγ
          rcases Finset.mem_image.mp (hT'sub hγ) with ⟨α₀, _, rfl⟩
          exact ⟨α₀, ⟨r • α₀, hγ, div_nsmul_nat hr α₀⟩, rfl⟩
      exact ⟨T, (hcf β hβ T).mpr (hTeq ▸ hT'), hTeq⟩
    · rintro ⟨T, hT, rfl⟩; exact (hcf β hβ T).mp hT
  have himg_inj : Function.Injective (fun T : Finset (σ →₀ ℕ) ↦ T.image (r • ·)) := by
    intro T₁ T₂ h
    ext α
    have hmem := Finset.ext_iff.mp h (r • α)
    simpa [Finset.mem_image, (nsmul_right_injective_nat hr).eq_iff] using hmem
  let g : (σ →₀ ℕ) → Finset (σ →₀ ℕ) → MvPolynomial σ ℝ := fun β T ↦
    if gF (r • β) (T.image (r • ·)) = 0 then 0
    else circuitPoly (fun α ↦ (gF (r • β) (T.image (r • ·))).coeff (r • α)) T
      (-(gF (r • β) (T.image (r • ·))).coeff (r • β)) β
  let e : (σ →₀ ℕ) → ℝ := fun α ↦ eF (r • α)
  have hne0_of_eq : ∀ {β' T' c' d}, IsProperCircuitSupport T' β' →
      (if EvenExponent β' then 0 < d ∧ d ≤ circuitNumber c' T' β'
       else 0 < d * -F.coeff β' ∧ |d| ≤ circuitNumber c' T' β') →
      gF β' T' = circuitPoly c' T' d β' → gF β' T' ≠ 0 := by
    intro β' T' c' d hprop' hd' hpoly h0
    rw [h0] at hpoly
    have hc0 := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff β') hpoly
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      coeff_circuitPoly_self_of_notMem _ _ hprop'.2] at hc0
    have hd0 : d = 0 := by simpa using hc0
    split_ifs at hd' with h'
    · exact hd'.1.ne' hd0
    · simp [hd0] at hd'
  refine (mem_soncCone_iff_decomposition f).mpr ⟨g, e, ?_, ?_, ?_, ?_⟩
  · intro β hβ T hT
    have hβ' : r • β ∈ negSupport F := hneg_eq ▸ Finset.mem_image_of_mem _ hβ
    have hT' : T.image (r • ·) ∈ circuitFamilies F (r • β) := (hcf β hβ T).mp hT
    have hprop' := isProperCircuitSupport_of_mem_circuitFamilies hβ' hT'
    have hprop := isProperCircuitSupport_of_mem_circuitFamilies hβ hT
    rcases hgF (r • β) hβ' (T.image (r • ·)) hT' with h0 | ⟨c', d, hc', hd', hpoly⟩
    · left; dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    · right
      have hne0 := hne0_of_eq hprop' hd' hpoly
      let c : (σ →₀ ℕ) → ℝ := fun α ↦ (gF (r • β) (T.image (r • ·))).coeff (r • α)
      have hcc' : ∀ α ∈ T, c α = c' (r • α) := fun α hα ↦ by
        dsimp only [c]
        rw [hpoly, coeff_circuitPoly_mem_of_notMem _ _ hprop'.2 (Finset.mem_image_of_mem _ hα)]
      have hd_eq : -(gF (r • β) (T.image (r • ·))).coeff (r • β) = d := by
        rw [hpoly, coeff_circuitPoly_self_of_notMem _ _ hprop'.2, neg_neg]
      have hnum : circuitNumber c T β = circuitNumber c' (T.image (r • ·)) (r • β) :=
        (circuitNumber_image_nsmul hr hprop.1 c c' (fun α hα ↦ (hcc' α hα).symm)).symm
      refine ⟨c, d, fun α hα ↦ hcc' α hα ▸ hc' (r • α) (Finset.mem_image_of_mem _ hα), ?_, ?_⟩
      · rw [coeff_scaleMvPoly_nsmul hr f β] at hd'
        rw [hnum]
        rcases hodd_or_pn with hodd | hpn
        · have hev_iff : EvenExponent (r • β) ↔ EvenExponent β := evenExponent_nsmul_iff hodd
          split_ifs with h1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr h1) h] at hd'; exact hd'
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hev_iff.mp h) h1] at hd'; exact hd'
        · have hfβ_neg : f.coeff β < 0 := hpn β hβ
          have hd_pos : 0 < d ∧ d ≤ circuitNumber c' (T.image (r • ·)) (r • β) := by
            split_ifs at hd' with h'
            · exact hd'
            · have hd_gt : 0 < d := pos_of_mul_pos_left hd'.1 (neg_pos.mpr hfβ_neg).le
              exact ⟨hd_gt, (abs_of_pos hd_gt) ▸ hd'.2⟩
          split_ifs
          · exact hd_pos
          · exact ⟨mul_pos hd_pos.1 (neg_pos.mpr hfβ_neg), (abs_of_pos hd_pos.1).symm ▸ hd_pos.2⟩
      · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, hd_eq]
  · intro α hα; exact heF (r • α) (hpos_eq ▸ Finset.mem_image_of_mem _ hα)
  · intro α hα
    have hα' := mem_remainingPosEvenSupport_iff.mp hα
    have hrα : r • α ∈ remainingPosEvenSupport F := by
      rw [mem_remainingPosEvenSupport_iff]
      refine ⟨hpos_eq ▸ Finset.mem_image_of_mem _ hα'.1, fun β' hβ' T' hT' hmem ↦ ?_⟩
      rcases Finset.mem_image.mp (hneg_eq ▸ hβ') with ⟨β, hβ, rfl⟩
      rcases Finset.mem_image.mp (hcf_image β hβ ▸ hT') with ⟨T, hT, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨α₀, hα₀, heq⟩
      exact hα'.2 β hβ T hT ((nsmul_right_injective_nat hr heq) ▸ hα₀)
    simpa [e, F, coeff_scaleMvPoly_nsmul hr] using heF_rem (r • α) hrα
  · apply scaleMvPoly_injective hr
    rw [map_add, map_sum, map_sum]
    simp_rw [map_sum]
    have hsum1 : ∑ β ∈ negSupport f, ∑ T ∈ circuitFamilies f β, scaleMvPoly r (g β T) =
        ∑ β' ∈ negSupport F, ∑ T' ∈ circuitFamilies F β', gF β' T' := by
      rw [hneg_eq, Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [hcf_image β hβ, Finset.sum_image (fun _ _ _ _ h ↦ himg_inj h)]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hβ' : r • β ∈ negSupport F := hneg_eq ▸ Finset.mem_image_of_mem _ hβ
      have hT' : T.image (r • ·) ∈ circuitFamilies F (r • β) := (hcf β hβ T).mp hT
      have hprop' := isProperCircuitSupport_of_mem_circuitFamilies hβ' hT'
      rcases hgF (r • β) hβ' (T.image (r • ·)) hT' with h0 | ⟨c', d, _, hd', hpoly⟩
      · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, map_zero, h0]
      · have hne0 := hne0_of_eq hprop' hd' hpoly
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, scaleMvPoly_circuitPoly hr, hpoly,
          coeff_circuitPoly_self_of_notMem _ _ hprop'.2, neg_neg, circuitPoly_def, circuitPoly_def]
        congr 1
        refine Finset.sum_congr rfl fun α' hα' ↦ ?_
        rcases Finset.mem_image.mp hα' with ⟨α, _, rfl⟩
        rw [div_nsmul_nat hr, ← circuitPoly_def, coeff_circuitPoly_mem_of_notMem _ _ hprop'.2 hα']
    have hsum2 : ∑ α ∈ posEvenSupport f, scaleMvPoly r (C (e α) * monomial α 1) =
        ∑ α' ∈ posEvenSupport F, C (eF α') * monomial α' 1 := by
      rw [hpos_eq, Finset.sum_image (fun _ _ _ _ h ↦ nsmul_right_injective_nat hr h)]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [e, scaleMvPoly_monomial]
    rw [hsum1, hsum2, ← hF_eq]

private lemma support_scaleMvPoly [DecidableEq σ] {r : ℕ} (hr : 0 < r)
    (f : MvPolynomial σ ℝ) : (scaleMvPoly r f).support = f.support.image (r • ·) := by
  ext δ
  rw [mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    by_contra! hnot
    exact hne (coeff_scaleMvPoly_eq_zero_of_forall_ne r f fun α heq ↦
      hnot α (mem_support_iff.mpr (by rw [← coeff_scaleMvPoly_nsmul hr, heq]; exact hne)) heq)
  · rintro ⟨α, hα, rfl⟩
    rw [coeff_scaleMvPoly_nsmul hr]
    exact mem_support_iff.mp hα

/-- Odd-power substitution invariance of `soncCone σ`: for odd `r`, `f ∈ soncCone σ` iff
`scaleMvPoly r f ∈ soncCone σ`. -/
theorem scaleMvPoly_mem_soncCone_iff_of_odd {r : ℕ} (hr : Odd r) (f : MvPolynomial σ ℝ) :
    f ∈ soncCone σ ↔ scaleMvPoly r f ∈ soncCone σ := by
  classical
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  refine ⟨scaleMvPoly_mem_soncCone_of_mem hr_pos, fun hF ↦ ?_⟩
  have hpos_eq : posEvenSupport (scaleMvPoly r f) = (posEvenSupport f).image (r • ·) := by
    ext δ
    simp only [mem_posEvenSupport_iff, support_scaleMvPoly hr_pos, Finset.mem_image]
    constructor
    · rintro ⟨⟨α, hα, rfl⟩, hev, hpos⟩
      rw [coeff_scaleMvPoly_nsmul hr_pos] at hpos
      exact ⟨α, ⟨hα, (evenExponent_nsmul_iff hr).mp hev, hpos⟩, rfl⟩
    · rintro ⟨α, ⟨hα, hev, hpos⟩, rfl⟩
      exact ⟨⟨α, hα, rfl⟩, evenExponent_nsmul hev,
        (coeff_scaleMvPoly_nsmul hr_pos f α).symm ▸ hpos⟩
  have hneg_eq : negSupport (scaleMvPoly r f) = (negSupport f).image (r • ·) := by
    ext δ
    simp only [Finset.mem_image]
    constructor
    · intro hδ
      have hδ' := mem_negSupport_iff.mp hδ
      have hsup : δ ∈ (scaleMvPoly r f).support := hδ'.1
      rw [support_scaleMvPoly hr_pos] at hsup
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hsup
      refine ⟨α, mem_negSupport_iff.mpr ⟨hα, fun h ↦ hδ'.2 ?_⟩, rfl⟩
      have hm : r • α ∈ posEvenSupport (scaleMvPoly r f) := by
        rw [hpos_eq]; exact Finset.mem_image_of_mem _ (mem_posEvenSupport_iff.mpr ⟨hα, h.1, h.2⟩)
      exact ⟨(mem_posEvenSupport_iff.mp hm).2.1, (mem_posEvenSupport_iff.mp hm).2.2⟩
    · rintro ⟨α, hα, rfl⟩
      have hα' := mem_negSupport_iff.mp hα
      refine mem_negSupport_iff.mpr
        ⟨(support_scaleMvPoly hr_pos f).symm ▸ Finset.mem_image_of_mem _ hα'.1, fun h ↦ hα'.2 ?_⟩
      have hm : r • α ∈ (posEvenSupport f).image (r • ·) := by
        rw [← hpos_eq]
        exact mem_posEvenSupport_iff.mpr
          ⟨(support_scaleMvPoly hr_pos f).symm ▸ Finset.mem_image_of_mem _ hα'.1, h.1, h.2⟩
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hm
      have ha_eq : a = α := nsmul_right_injective_nat hr_pos heq
      rw [← ha_eq]
      exact ⟨(mem_posEvenSupport_iff.mp ha).2.1, (mem_posEvenSupport_iff.mp ha).2.2⟩
  exact scaleMvPoly_mem_soncCone_of_scaled hr_pos hpos_eq hneg_eq (Or.inl hr) hF

/-- For a PN-polynomial `f`, positive power substitution `scaleMvPoly r` (`0 < r`) preserves and
reflects membership in `soncCone σ`. -/
theorem IsPNPoly.scaleMvPoly_mem_soncCone_iff_of_pos [DecidableEq σ] {f : MvPolynomial σ ℝ}
    (hf : IsPNPoly f) {r : ℕ} (hr : 0 < r) :
    f ∈ soncCone σ ↔ scaleMvPoly r f ∈ soncCone σ := by
  refine ⟨scaleMvPoly_mem_soncCone_of_mem hr, fun hF ↦ ?_⟩
  have hpos_eq : posEvenSupport (scaleMvPoly r f) = (posEvenSupport f).image (r • ·) := by
    ext δ
    simp only [mem_posEvenSupport_iff, support_scaleMvPoly hr, Finset.mem_image]
    constructor
    · rintro ⟨⟨α, hα, rfl⟩, _, hpos⟩
      rw [coeff_scaleMvPoly_nsmul hr] at hpos
      by_cases hp : α ∈ posEvenSupport f
      · exact ⟨α, mem_posEvenSupport_iff.mp hp, rfl⟩
      · linarith [hf α (Finset.mem_sdiff.mpr ⟨hα, hp⟩)]
    · rintro ⟨α, ⟨hα, hev, hpos⟩, rfl⟩
      exact ⟨⟨α, hα, rfl⟩, evenExponent_nsmul hev,
        (coeff_scaleMvPoly_nsmul hr f α).symm ▸ hpos⟩
  have hneg_eq : negSupport (scaleMvPoly r f) = (negSupport f).image (r • ·) := by
    ext δ
    simp only [Finset.mem_image]
    constructor
    · intro hδ
      have hδ' := mem_negSupport_iff.mp hδ
      have hsup : δ ∈ (scaleMvPoly r f).support := hδ'.1
      rw [support_scaleMvPoly hr] at hsup
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hsup
      refine ⟨α, mem_negSupport_iff.mpr ⟨hα, fun h ↦ hδ'.2 ?_⟩, rfl⟩
      have hm : r • α ∈ posEvenSupport (scaleMvPoly r f) := by
        rw [hpos_eq]; exact Finset.mem_image_of_mem _ (mem_posEvenSupport_iff.mpr ⟨hα, h.1, h.2⟩)
      exact ⟨(mem_posEvenSupport_iff.mp hm).2.1, (mem_posEvenSupport_iff.mp hm).2.2⟩
    · rintro ⟨α, hα, rfl⟩
      have hα' := mem_negSupport_iff.mp hα
      refine mem_negSupport_iff.mpr
        ⟨(support_scaleMvPoly hr f).symm ▸ Finset.mem_image_of_mem _ hα'.1, fun h ↦ hα'.2 ?_⟩
      have hm : r • α ∈ (posEvenSupport f).image (r • ·) := by
        rw [← hpos_eq]
        exact mem_posEvenSupport_iff.mpr
          ⟨(support_scaleMvPoly hr f).symm ▸ Finset.mem_image_of_mem _ hα'.1, h.1, h.2⟩
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hm
      have ha_eq : a = α := nsmul_right_injective_nat hr heq
      rw [← ha_eq]
      exact ⟨(mem_posEvenSupport_iff.mp ha).2.1, (mem_posEvenSupport_iff.mp ha).2.2⟩
  exact scaleMvPoly_mem_soncCone_of_scaled hr hpos_eq hneg_eq (Or.inr hf) hF

/-- Every proper circuit polynomial with positive trellis coefficients and `0 ≤ d` is a
PN-polynomial. -/
theorem IsProperCircuitSupport.circuitPoly_isPNPoly [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} (hT : IsProperCircuitSupport T β)
    {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 < c α) {d : ℝ} (hd : 0 ≤ d) :
    IsPNPoly (circuitPoly c T d β) := by
  intro γ hγ
  have hn := mem_negSupport_iff.mp hγ
  rcases Finset.mem_insert.mp (support_circuitPoly_subset c T d β hn.1) with rfl | hmem
  · rw [coeff_circuitPoly_self_of_notMem _ _ hT.2]
    have hne : -d ≠ 0 := by
      have := mem_support_iff.mp hn.1
      rwa [coeff_circuitPoly_self_of_notMem _ _ hT.2] at this
    have hdpos : 0 < d := lt_of_le_of_ne hd (fun h ↦ hne (by simp [← h]))
    linarith
  · exfalso
    apply hn.2
    refine ⟨hT.1.1.1 γ hmem, ?_⟩
    rw [coeff_circuitPoly_mem_of_notMem _ _ hT.2 hmem]
    exact hc γ hmem

end OddPowerAndPNPoly

end Optimization.SONC
