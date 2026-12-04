module

public import PaperLib.InformationTheory.Coding.ExpanderCode.TannerGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases

/-!
# Configuration-Model Expanders and Fawzi–Grospellier–Leverrier Existence Bounds

This module formalizes the bipartite stub-matching configuration model, the
Fawzi–Grospellier–Leverrier probabilistic existence theorem for bounded-degree left–right
expanding Tanner graphs, asymptotic good expander-code families via the Sipser–Spielman bound,
and concrete small Tanner graph witnesses ($K_4$ incidence matrix and $K_{2,2}$ stopping-set
boundary witness).

## Main definitions

* `PaperLib.ExpanderCode.configParityCheck`, `PaperLib.ExpanderCode.configExpanderRadius`:
  the collapsed parity-check matrix and explicit expansion radius for the stub-matching
  configuration model.
* `PaperLib.ExpanderCode.k4EdgeEndpoints`, `PaperLib.ExpanderCode.k4IncidenceMatrix`,
  `PaperLib.ExpanderCode.k22Matrix`: concrete $K_4$ and $K_{2,2}$ Tanner graph benchmark matrices.

## Main results

* `PaperLib.ExpanderCode.fgl_left_prob_bound`, `PaperLib.ExpanderCode.fgl_leftRight_prob_bound`,
  `PaperLib.ExpanderCode.exists_pos_constants_leftRightExpander_prob_bound`,
  `PaperLib.ExpanderCode.exists_leftRightExpander_of_large`,
  `PaperLib.ExpanderCode.exists_asymptotic_expander_code_family`: Fawzi–Grospellier–Leverrier
  probabilistic left–right expansion bounds and asymptotic expander-code existence.
* `PaperLib.ExpanderCode.isBiregular_k4IncidenceMatrix`,
  `PaperLib.ExpanderCode.isLeftRightExpander_k4IncidenceMatrix`,
  `PaperLib.ExpanderCode.finrank_k4IncidenceMatrix_checkedBy`,
  `PaperLib.ExpanderCode.hammingMinDist_k4IncidenceMatrix_checkedBy`,
  `PaperLib.ExpanderCode.isBiregular_k22Matrix`,
  `PaperLib.ExpanderCode.isLeftExpander_k22Matrix_half`,
  `PaperLib.ExpanderCode.isStoppingSet_k22Matrix_univ`: concrete biregularity, expansion,
  code dimension, minimum distance, and stopping-set sharpness witnesses.

## References

* O. Fawzi, A. Grospellier, and A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, IEEE 59th Annual Symposium on Foundations of Computer Science (FOCS),
  2018, 743–754, `https://doi.org/10.1109/focs.2018.00076`.
* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008,
  `https://doi.org/10.1017/cbo9780511791338`.
-/

public section

namespace PaperLib.ExpanderCode

open Finset _root_.Matrix TauCeti PaperLib.Matrix

/-! ### 1. Configuration Model and Fawzi–Grospellier–Leverrier Expansion -/

section ConfigurationModel

universe u v

/-- Collapsed simple bipartite parity-check matrix for a stub bijection
`π : (V × Fin dV) ≃ (C × Fin dC)`. -/
@[expose] noncomputable def configParityCheck {V C : Type*} {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) : Matrix C V (ZMod 2) :=
  _root_.Matrix.of fun c v ↦
    @ite _ (∃ i : Fin dV, ∃ j : Fin dC, π (v, i) = (c, j)) (Classical.propDecidable _) 1 0

theorem configParityCheck_def {V C : Type*} {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) :
    configParityCheck π = _root_.Matrix.of fun c v ↦
      @ite _ (∃ i : Fin dV, ∃ j : Fin dC, π (v, i) = (c, j))
        (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem configParityCheck_apply_ne_zero {V C : Type*} {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) (c : C) (v : V) :
    configParityCheck π c v ≠ 0 ↔ ∃ i : Fin dV, ∃ j : Fin dC, π (v, i) = (c, j) := by
  classical
  simp only [configParityCheck, _root_.Matrix.of_apply]; split_ifs with h <;> simp [h]

@[grind =] theorem configParityCheck_apply_eq_one_iff {V C : Type*} {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) (c : C) (v : V) :
    configParityCheck π c v = 1 ↔ ∃ i : Fin dV, ∃ j : Fin dC, π (v, i) = (c, j) := by
  classical
  simp only [configParityCheck, _root_.Matrix.of_apply]; split_ifs with h <;> simp [h]

@[simp] theorem configParityCheck_symm_eq_transpose {V C : Type*} {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) :
    configParityCheck π.symm = (configParityCheck π)ᵀ := by
  ext c' v'
  have h1 : (∃ j : Fin dC, ∃ i : Fin dV, π.symm (v', j) = (c', i)) ↔
      (∃ i : Fin dV, ∃ j : Fin dC, π (c', i) = (v', j)) :=
    ⟨fun ⟨j, i, h⟩ ↦ ⟨i, j, by rw [← h, Equiv.apply_symm_apply]⟩,
      fun ⟨i, j, h⟩ ↦ ⟨j, i, by rw [← h, Equiv.symm_apply_apply]⟩⟩
  simp only [_root_.Matrix.transpose_apply]
  by_cases hL : ∃ j : Fin dC, ∃ i : Fin dV, π.symm (v', j) = (c', i)
  · rw [(configParityCheck_apply_eq_one_iff π.symm c' v').mpr hL,
      (configParityCheck_apply_eq_one_iff π v' c').mpr (h1.mp hL)]
  · have hR : ¬ ∃ i : Fin dV, ∃ j : Fin dC, π (c', i) = (v', j) := fun h ↦ hL (h1.mpr h)
    have h0L : configParityCheck π.symm c' v' = 0 := by
      by_contra hne; exact hL ((configParityCheck_apply_ne_zero π.symm c' v').mp hne)
    have h0R : configParityCheck π v' c' = 0 := by
      by_contra hne; exact hR ((configParityCheck_apply_ne_zero π v' c').mp hne)
    rw [h0L, h0R]

theorem card_varNeighbors_configParityCheck_le {V C : Type*} [Fintype C] {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) (v : V) :
    (varNeighbors (configParityCheck π) v).card ≤ dV := by
  classical
  have hsub : varNeighbors (configParityCheck π) v ⊆
      (Finset.univ : Finset (Fin dV)).image fun i ↦ (π (v, i)).1 := fun c hc ↦ by
    obtain ⟨i, _, hij⟩ := (configParityCheck_apply_ne_zero π c v).mp (mem_varNeighbors.mp hc)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Prod.fst hij⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin dV).le)

theorem card_checkNeighbors_configParityCheck_le {V C : Type*} [Fintype V] {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) (c : C) :
    (checkNeighbors (configParityCheck π) c).card ≤ dC := by
  rw [← varNeighbors_transpose, ← configParityCheck_symm_eq_transpose]
  exact card_varNeighbors_configParityCheck_le π.symm c

private lemma tannerNeighbors_configParityCheck_nonempty {V C : Type*} [Fintype C] {dV dC : ℕ}
    (π : (V × Fin dV) ≃ (C × Fin dC)) (hdV : 0 < dV) {S : Finset V} (hS : S.Nonempty) :
    (tannerNeighbors (configParityCheck π) S).Nonempty := by
  obtain ⟨v, hv⟩ := hS; let i : Fin dV := ⟨0, hdV⟩
  exact ⟨(π (v, i)).1, mem_tannerNeighbors.mpr ⟨v, hv,
    (configParityCheck_apply_ne_zero _ _ _).mpr ⟨i, (π (v, i)).2, (Prod.eta _).symm⟩⟩⟩

private lemma equiv_heq_of_val {α β : Type*} {S₁ S₂ : Set β} (hS : S₁ = S₂)
    (e₁ : α ≃ {b // b ∉ S₁}) (e₂ : α ≃ {b // b ∉ S₂})
    (hval : ∀ x : α, (e₁ x : β) = (e₂ x : β)) : e₁ ≍ e₂ := by
  subst hS; exact heq_of_eq (Equiv.ext fun x ↦ Subtype.ext (hval x))

private lemma card_equiv_maps_into {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (A : Finset α) (B : Finset β) :
    Fintype.card {π : α ≃ β // ∀ a ∈ A, π a ∈ B} =
      B.card.descFactorial A.card * Nat.factorial (Fintype.card α - A.card) := by
  let img (f : {a // a ∈ A} ↪ {b // b ∈ B}) : Set β := Set.range fun x ↦ (f x : β)
  let toF (π : α ≃ β) (hπ : ∀ a ∈ A, π a ∈ B) : {a // a ∈ A} ↪ {b // b ∈ B} :=
    ⟨fun x ↦ ⟨π x.1, hπ x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (π.injective (congrArg Subtype.val h))⟩
  let invPhi (f : {a // a ∈ A} ↪ {b // b ∈ B}) (g : {a // a ∉ A} ≃ {b // b ∉ img f}) :
      {π : α ≃ β // ∀ a ∈ A, π a ∈ B} :=
    let φ : α → β := fun a ↦ if ha : a ∈ A then (f ⟨a, ha⟩ : β) else (g ⟨a, ha⟩ : β)
    have hinj : Function.Injective φ := fun a₁ a₂ hφ ↦ by
      dsimp only [φ] at hφ; split_ifs at hφ with h₁ h₂ h₂
      · exact congrArg Subtype.val (f.injective (Subtype.ext hφ))
      · exact False.elim ((g ⟨a₂, h₂⟩).2 ⟨⟨a₁, h₁⟩, hφ⟩)
      · exact False.elim ((g ⟨a₁, h₁⟩).2 ⟨⟨a₂, h₂⟩, hφ.symm⟩)
      · exact congrArg Subtype.val (g.injective (Subtype.ext hφ))
    ⟨Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩),
      fun a ha ↦ by change φ a ∈ B; dsimp only [φ]; split_ifs; exact (f ⟨a, ha⟩).2⟩
  let Φ : {π : α ≃ β // ∀ a ∈ A, π a ∈ B} ≃
      Σ f : {a // a ∈ A} ↪ {b // b ∈ B}, {a // a ∉ A} ≃ {b // b ∉ img f} :=
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨toF π hπ,
        { toFun := fun ⟨a, ha⟩ ↦ ⟨π a, fun ⟨x, hx⟩ ↦ ha ((π.injective hx).symm ▸ x.2)⟩
          invFun := fun ⟨b, hb⟩ ↦
            ⟨π.symm b, fun hm ↦ hb ⟨⟨π.symm b, hm⟩, π.apply_symm_apply b⟩⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (π.symm_apply_apply a)
          right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (π.apply_symm_apply b) }⟩
      invFun := fun ⟨f, g⟩ ↦ invPhi f g
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.ext fun a ↦ by
        simp only [invPhi, Equiv.ofBijective_apply]; split_ifs <;> rfl)
      right_inv := fun ⟨f, g⟩ ↦ by
        have hf : toF (invPhi f g).1 (invPhi f g).2 = f := by
          ext x
          change ((invPhi f g).1 x.1 : β) = (f x : β)
          simp only [invPhi, Equiv.ofBijective_apply]
          split_ifs with hx
          · rfl
          · exact absurd x.2 hx
        refine Sigma.ext hf (equiv_heq_of_val (congrArg img hf) _ _ fun ⟨a, ha⟩ ↦ ?_)
        change ((invPhi f g).1 a : β) = (g ⟨a, ha⟩ : β)
        simp only [invPhi, Equiv.ofBijective_apply]
        split_ifs
        rfl }
  rw [Fintype.card_congr Φ, Fintype.card_sigma]
  have hterm (f : {a // a ∈ A} ↪ {b // b ∈ B}) :
      Fintype.card ({a // a ∉ A} ≃ {b // b ∉ img f}) = Nat.factorial (Fintype.card α - A.card) := by
    have hinj : Function.Injective (fun x : {a // a ∈ A} ↦ (f x : β)) :=
      fun _ _ h ↦ f.injective (Subtype.ext h)
    have himg : Fintype.card (img f) = A.card := by
      simpa using Fintype.card_congr (Equiv.ofInjective _ hinj).symm
    have hcard_eq : Fintype.card {a // a ∉ A} = Fintype.card {b // b ∉ img f} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, himg, hcard]; simp
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), Fintype.card_subtype_compl]; simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_coe]

private lemma descFactorial_mul_pow_le (r N k : ℕ) (hrN : r ≤ N) :
    r.descFactorial k * N ^ k ≤ N.descFactorial k * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkr : k < r
    · have hstep : (r - k) * N ≤ r * (N - k) := by zify [hkr.le, hkr.le.trans hrN]; nlinarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc ((r - k) * r.descFactorial k) * (N ^ k * N)
          = ((r - k) * N) * (r.descFactorial k * N ^ k) := by ring
        _ ≤ (r * (N - k)) * (N.descFactorial k * r ^ k) := Nat.mul_le_mul hstep ih
        _ = ((N - k) * N.descFactorial k) * (r ^ k * r) := by ring
    · rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_le (not_lt.mp hkr)), zero_mul]
      exact Nat.zero_le _

private lemma card_equiv_maps_into_div_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (hpos : 0 < Fintype.card β) (A : Finset α) (B : Finset β) :
    (Fintype.card {π : α ≃ β // ∀ a ∈ A, π a ∈ B} : ℝ) / (Fintype.card (α ≃ β) : ℝ) ≤
      ((B.card : ℝ) / Fintype.card β) ^ A.card := by
  have hA := A.card_le_univ; have hB := B.card_le_univ
  rw [card_equiv_maps_into hcard A B, Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  have hfactR : (Nat.factorial (Fintype.card α - A.card) : ℝ) *
      ((Fintype.card α).descFactorial A.card : ℝ) = (Nat.factorial (Fintype.card α) : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hA
  have hrem_pos : (0 : ℝ) < (Nat.factorial (Fintype.card α - A.card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN!_pos : (0 : ℝ) < (Nat.factorial (Fintype.card α) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hreal_ineq : (B.card.descFactorial A.card : ℝ) * (Fintype.card α : ℝ) ^ A.card ≤
      ((Fintype.card α).descFactorial A.card : ℝ) * (B.card : ℝ) ^ A.card := by
    exact_mod_cast descFactorial_mul_pow_le B.card (Fintype.card α) A.card (hcard ▸ hB)
  rw [div_pow, div_le_div_iff₀ hN!_pos (by positivity)]
  calc ((B.card.descFactorial A.card * Nat.factorial (Fintype.card α - A.card) : ℕ) : ℝ) *
        (Fintype.card β : ℝ) ^ A.card
      = (B.card.descFactorial A.card : ℝ) * (Fintype.card α : ℝ) ^ A.card *
          (Nat.factorial (Fintype.card α - A.card) : ℝ) := by push_cast; rw [hcard]; ring
    _ ≤ ((Fintype.card α).descFactorial A.card : ℝ) * (B.card : ℝ) ^ A.card *
          (Nat.factorial (Fintype.card α - A.card) : ℝ) :=
          mul_le_mul_of_nonneg_right hreal_ineq hrem_pos.le
    _ = (B.card : ℝ) ^ A.card * ((Nat.factorial (Fintype.card α - A.card) : ℝ) *
          ((Fintype.card α).descFactorial A.card : ℝ)) := by ring
    _ = (B.card : ℝ) ^ A.card * (Nat.factorial (Fintype.card α) : ℝ) := by rw [hfactR]

private lemma two_pow_le_factorial_succ : ∀ j : ℕ, 2 ^ j ≤ Nat.factorial (j + 1)
  | 0 => by decide
  | j + 1 => by
    rw [pow_succ, Nat.factorial_succ, mul_comm (2 ^ j) 2]
    exact Nat.mul_le_mul (by omega) (two_pow_le_factorial_succ j)

private lemma sum_one_half_pow_le (k : ℕ) : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
    show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k by ring]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma pow_le_three_pow_mul_factorial :
    ∀ k : ℕ, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (Nat.factorial k : ℝ)
  | 0 => by norm_num
  | k + 1 => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have ih := pow_le_three_pow_mul_factorial k
      have hbin : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
        rw [add_comm 1 (1 / (k : ℝ)), add_pow]
        have hterm : ∀ j ∈ Finset.range (k + 1),
            (1 / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) ≤
              (1 : ℝ) / (Nat.factorial j : ℝ) := fun j _ ↦ by
          have hkpow : (k : ℝ) ^ j ≠ 0 := pow_ne_zero j hkR.ne'
          calc (1 / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ)
              = (k.choose j : ℝ) / (k : ℝ) ^ j := by
                rw [one_pow, mul_one, one_div, inv_pow, div_eq_inv_mul]
            _ ≤ ((k : ℝ) ^ j / (Nat.factorial j : ℝ)) / (k : ℝ) ^ j :=
                div_le_div_of_nonneg_right (Nat.choose_le_pow_div j k) (by positivity)
            _ = (1 : ℝ) / (Nat.factorial j : ℝ) := by field_simp
        calc ∑ j ∈ Finset.range (k + 1),
              (1 / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ)
            ≤ ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (Nat.factorial j : ℝ) := Finset.sum_le_sum hterm
          _ = 1 + ∑ j ∈ Finset.range k, (1 : ℝ) / (Nat.factorial (j + 1) : ℝ) := by
              rw [Finset.sum_range_succ', add_comm]; simp [Nat.factorial_zero]
          _ ≤ 1 + ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
              refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
              rw [one_div, one_div, inv_pow]
              exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_le_factorial_succ j)
          _ ≤ 3 := by linarith [sum_one_half_pow_le k]
      have hmul : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) by push_cast; field_simp, mul_pow,
          mul_comm ((k : ℝ) ^ k) _]
        exact mul_le_mul_of_nonneg_right hbin (by positivity)
      rw [Nat.factorial_succ, pow_succ]; push_cast
      calc ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1)
          ≤ (3 * (k : ℝ) ^ k) * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by simpa using hmul) (by positivity)
        _ ≤ (3 * ((3 : ℝ) ^ k * (Nat.factorial k : ℝ))) * ((k : ℝ) + 1) := by gcongr
        _ = (3 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by ring

private lemma choose_le_three_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hfac : (k : ℝ) ^ k / (3 : ℝ) ^ k ≤ (Nat.factorial k : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact pow_le_three_pow_mul_factorial k
    calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := Nat.choose_le_pow_div k n
      _ ≤ (n : ℝ) ^ k / ((k : ℝ) ^ k / (3 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (3 * (n : ℝ) / k) ^ k := by
          rw [div_pow, mul_pow, div_div_eq_mul_div, mul_comm ((n : ℝ) ^ k) ((3 : ℝ) ^ k)]

/-- Explicit left-expansion radius constant `γV > 0` for the configuration-model bound. -/
@[expose] noncomputable def configExpanderRadius (dV dC : ℕ) (δV : ℝ) : ℝ :=
  if δV < 1 then
    let A : ℝ := (3 : ℝ) ^ (1 + (1 - δV) * dV) * ((1 - δV) * dC) ^ (δV * dV)
    min 1 ((2 * A) ^ (-(1 : ℝ) / (δV * dV - 1)))
  else 1

theorem configExpanderRadius_def (dV dC : ℕ) (δV : ℝ) :
    configExpanderRadius dV dC δV =
      if δV < 1 then
        let A : ℝ := (3 : ℝ) ^ (1 + (1 - δV) * dV) * ((1 - δV) * dC) ^ (δV * dV)
        min 1 ((2 * A) ^ (-(1 : ℝ) / (δV * dV - 1)))
      else 1 := rfl

theorem configExpanderRadius_pos (dV : ℕ) {dC : ℕ} (δV : ℝ) (hdC : 0 < dC) :
    0 < configExpanderRadius dV dC δV := by
  rw [configExpanderRadius_def]; split_ifs with hlt
  · have hA : 0 < (3 : ℝ) ^ (1 + (1 - δV) * dV) * ((1 - δV) * dC) ^ (δV * dV) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hdC)) _)
    exact lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  · exact zero_lt_one

theorem configExpanderRadius_le_one (dV dC : ℕ) (δV : ℝ) :
    configExpanderRadius dV dC δV ≤ 1 := by
  rw [configExpanderRadius_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private lemma fgl_badAtSize_bound {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] {dV dC : ℕ} {δV : ℝ} (hδV : 0 < δV) (hδV1 : δV < 1)
    (hdV : (1 : ℝ) / δV < dV) (hdC : 0 < dC)
    (hbal : dV * Fintype.card V = dC * Fintype.card C) (hn : 0 < Fintype.card V)
    {s : ℕ} (hs : 0 < s) :
    let n := Fintype.card V
    let A : ℝ := (3 : ℝ) ^ (1 + (1 - δV) * dV) * ((1 - δV) * dC) ^ (δV * dV)
    let η : ℝ := δV * dV - 1
    ((Finset.univ.filter fun π : (V × Fin dV) ≃ (C × Fin dC) ↦
      ∃ S : Finset V, S.card = s ∧
        ((tannerNeighbors (configParityCheck π) S).card : ℝ) <
          (1 - δV) * dV * S.card).card : ℝ) /
      (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) ≤ (A * ((s : ℝ) / n) ^ η) ^ s := by
  classical
  intro n A η
  set badAtSize : Finset ((V × Fin dV) ≃ (C × Fin dC)) :=
    Finset.univ.filter fun π ↦ ∃ S : Finset V, S.card = s ∧
      ((tannerNeighbors (configParityCheck π) S).card : ℝ) < (1 - δV) * dV * S.card
  by_cases hne : badAtSize.Nonempty
  · have hη_pos : 0 < η := by dsimp only [η]; rw [div_lt_iff₀ hδV] at hdV; linarith
    have hdV_pos : 0 < dV := Nat.cast_pos.mp ((one_div_pos.mpr hδV).trans hdV)
    have hdVR_pos : (0 : ℝ) < dV := Nat.cast_pos.mpr hdV_pos
    have hm_pos : 0 < Fintype.card C := by
      by_contra hm0; rw [not_lt, Nat.le_zero] at hm0; rw [hm0, mul_zero] at hbal
      have : 0 < dV * Fintype.card V := Nat.mul_pos hdV_pos hn; omega
    set m : ℕ := Fintype.card C
    obtain ⟨π₀, hπ₀⟩ := hne
    obtain ⟨S₀, hS₀_card, hS₀_lt⟩ := (Finset.mem_filter.mp hπ₀).2
    have hbound_gt_one : (1 : ℝ) < (1 - δV) * dV * s := by
      have hN₀ : 0 < (tannerNeighbors (configParityCheck π₀) S₀).card := Finset.card_pos.mpr
        (tannerNeighbors_configParityCheck_nonempty π₀ hdV_pos (Finset.card_pos.mp (hS₀_card ▸ hs)))
      have h1 : (1 : ℝ) ≤ (tannerNeighbors (configParityCheck π₀) S₀).card := by exact_mod_cast hN₀
      rw [hS₀_card] at hS₀_lt; exact h1.trans_lt hS₀_lt
    set t : ℕ := min (Nat.ceil ((1 - δV) * dV * s) - 1) m
    have ht_pos : 0 < t := lt_min (by
      have hgt : 1 < Nat.ceil ((1 - δV) * dV * s) := Nat.lt_ceil.mpr (by simpa using hbound_gt_one)
      omega) hm_pos
    have htm : t ≤ m := min_le_right _ _
    have ht_lt_real : (t : ℝ) < (1 - δV) * dV * s := by
      have h1 : 1 ≤ Nat.ceil ((1 - δV) * dV * s) :=
        Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; linarith))
      have hnot : ¬ ((1 - δV) * dV * s ≤ ((Nat.ceil ((1 - δV) * dV * s) - 1 : ℕ) : ℝ)) := by
        rw [← Nat.ceil_le]; omega
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans_lt (lt_of_not_ge hnot)
    let badSet (S : Finset V) (T : Finset C) : Finset ((V × Fin dV) ≃ (C × Fin dC)) :=
      Finset.univ.filter fun π ↦ ∀ v ∈ S, ∀ i : Fin dV, (π (v, i)).1 ∈ T
    have hcover : badAtSize ⊆ (Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard t).biUnion
        fun p ↦ badSet p.1 p.2 := fun π hπ ↦ by
      obtain ⟨S, hS_card, hS_lt⟩ := (Finset.mem_filter.mp hπ).2; rw [hS_card] at hS_lt
      have hk_lt : (tannerNeighbors (configParityCheck π) S).card <
          Nat.ceil ((1 - δV) * dV * s) := Nat.lt_ceil.mpr hS_lt
      obtain ⟨T, hST, -, hT_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _)
        (le_min (Nat.le_sub_one_of_lt hk_lt) (Finset.card_le_univ _)) htm
      refine Finset.mem_biUnion.mpr ⟨(S, T), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv i ↦ hST (mem_tannerNeighbors.mpr ⟨v, hv,
          (configParityCheck_apply_ne_zero _ _ _).mpr ⟨i, (π (v, i)).2, (Prod.eta _).symm⟩⟩)⟩⟩
    have hcard_total : Fintype.card (V × Fin dV) = Fintype.card (C × Fin dC) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; linarith [mul_comm dV (Fintype.card V),
        mul_comm dC (Fintype.card C)]
    have hbadSet_bound : ∀ S : Finset V, S.card = s → ∀ T : Finset C, T.card = t →
        ((badSet S T).card : ℝ) / (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) ≤
          ((t : ℝ) / m) ^ (dV * s) := fun S hS_card T hT_card ↦ by
      let Aset := S ×ˢ (Finset.univ : Finset (Fin dV))
      let Bset := T ×ˢ (Finset.univ : Finset (Fin dC))
      have heq_sub : (badSet S T).card =
          Fintype.card {π : (V × Fin dV) ≃ (C × Fin dC) // ∀ a ∈ Aset, π a ∈ Bset} := by
        rw [Fintype.card_subtype]; congr 1; ext π
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Aset, Bset,
          Finset.mem_product, Prod.forall]
        exact ⟨fun h v i ⟨hv, _⟩ ↦ ⟨h v hv i, trivial⟩, fun h v hv i ↦ (h v i ⟨hv, trivial⟩).1⟩
      rw [heq_sub]
      have hposC : 0 < Fintype.card (C × Fin dC) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hm_pos hdC
      have hdiv := card_equiv_maps_into_div_le hcard_total hposC Aset Bset
      have hA_card : Aset.card = dV * s := by simp [Aset, Finset.card_product, hS_card, mul_comm]
      have hB_card : Bset.card = dC * t := by simp [Bset, Finset.card_product, hT_card, mul_comm]
      have hcard_rhs : (Fintype.card (C × Fin dC) : ℝ) = (dC : ℝ) * m := by
        simp [Fintype.card_prod, Fintype.card_fin, m, mul_comm]
      rw [hA_card, hB_card, hcard_rhs] at hdiv
      have hdCR : (dC : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdC).ne'
      rwa [show ((dC * t : ℕ) : ℝ) / ((dC : ℝ) * m) = (t : ℝ) / m by push_cast; field_simp] at hdiv
    have htotal_pos : (0 : ℝ) < Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_total)]
      exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep1 : (badAtSize.card : ℝ) / (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) ≤
        (n.choose s : ℝ) * (m.choose t : ℝ) * ((t : ℝ) / m) ^ (dV * s) := by
      have hbad_le : (badAtSize.card : ℝ) ≤
          ∑ p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard t,
            ((badSet p.1 p.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      calc (badAtSize.card : ℝ) / (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ)
          ≤ (∑ p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard t,
              ((badSet p.1 p.2).card : ℝ)) /
              (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) :=
            div_le_div_of_nonneg_right hbad_le htotal_pos.le
        _ = ∑ p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard t,
              ((badSet p.1 p.2).card : ℝ) /
              (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _p ∈ Finset.univ.powersetCard s ×ˢ Finset.univ.powersetCard t,
              ((t : ℝ) / m) ^ (dV * s) := Finset.sum_le_sum fun p hp ↦ by
            rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
            exact hbadSet_bound p.1 hp.1.2 p.2 hp.2.2
        _ = (n.choose s : ℝ) * (m.choose t : ℝ) * ((t : ℝ) / m) ^ (dV * s) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
              Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, nsmul_eq_mul]
            push_cast [n, m]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have htm_pos : (0 : ℝ) < (t : ℝ) / m :=
      div_pos (Nat.cast_pos.mpr ht_pos) (Nat.cast_pos.mpr hm_pos)
    have htm_le_lin : (t : ℝ) / m ≤ (1 - δV) * dC * ((s : ℝ) / n) := by
      have hbalR : (dV : ℝ) * n = (dC : ℝ) * m := by exact_mod_cast hbal
      have hdCR : (dC : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdC).ne'
      have hdVR : (dV : ℝ) ≠ 0 := hdVR_pos.ne'
      calc (t : ℝ) / m = ((dC : ℝ) * t) / ((dC : ℝ) * m) := by field_simp
        _ = ((dC : ℝ) * t) / ((dV : ℝ) * n) := by rw [← hbalR]
        _ ≤ ((dC : ℝ) * ((1 - δV) * dV * s)) / ((dV : ℝ) * n) := by gcongr
        _ = (1 - δV) * dC * ((s : ℝ) / n) := by field_simp
    have ht_lt_dVs : t ≤ dV * s := by
      have hltR : (t : ℝ) < (dV : ℝ) * s := ht_lt_real.trans (by nlinarith)
      rw [← Nat.cast_mul] at hltR; exact (Nat.cast_lt.mp hltR).le
    have hdiff_ge : δV * dV * s ≤ ((dV * s - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht_lt_dVs, Nat.cast_mul]; linarith [ht_lt_real]
    have hcomb : (3 * (n : ℝ) / s) ^ s * (3 * (m : ℝ) / t) ^ t * ((t : ℝ) / m) ^ (dV * s) =
        (3 : ℝ) ^ (s + t) * ((n : ℝ) / s) ^ s * ((t : ℝ) / m) ^ (dV * s - t) := by
      rw [show ((t : ℝ) / m) ^ (dV * s) = ((t : ℝ) / m) ^ t * ((t : ℝ) / m) ^ (dV * s - t) by
        rw [← pow_add, Nat.add_sub_cancel' ht_lt_dVs]]
      have hmt : (3 * (m : ℝ) / t) ^ t * ((t : ℝ) / m) ^ t = (3 : ℝ) ^ t := by
        have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht_pos).ne'
        have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
        rw [← mul_pow, show 3 * (m : ℝ) / t * ((t : ℝ) / m) = 3 by field_simp]
      calc (3 * (n : ℝ) / s) ^ s * (3 * (m : ℝ) / t) ^ t *
            (((t : ℝ) / m) ^ t * ((t : ℝ) / m) ^ (dV * s - t))
          = ((3 : ℝ) ^ s * ((n : ℝ) / s) ^ s) *
              ((3 * (m : ℝ) / t) ^ t * ((t : ℝ) / m) ^ t) * ((t : ℝ) / m) ^ (dV * s - t) := by ring
        _ = (3 : ℝ) ^ (s + t) * ((n : ℝ) / s) ^ s * ((t : ℝ) / m) ^ (dV * s - t) := by
            rw [hmt, pow_add]; ring
    have h3pow : (3 : ℝ) ^ (s + t) ≤ (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [Nat.cast_add]; linarith [ht_lt_real])
    have htm_rpow : ((t : ℝ) / m) ^ (dV * s - t) ≤
        ((1 - δV) * dC * ((s : ℝ) / n)) ^ (δV * dV * s) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_ge htm_pos
        ((div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr htm))
        hdiff_ge).trans (Real.rpow_le_rpow htm_pos.le htm_le_lin (by positivity))
    have hrhs_eq : (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) * ((n : ℝ) / s) ^ s *
          ((1 - δV) * dC * ((s : ℝ) / n)) ^ (δV * dV * s) = (A * ((s : ℝ) / n) ^ η) ^ s := by
      have h1d : 0 < 1 - δV := sub_pos.mpr hδV1
      have hdCR : (0 : ℝ) < dC := Nat.cast_pos.mpr hdC
      have hsn_pos : (0 : ℝ) < (s : ℝ) / n := div_pos hs_pos hn_pos
      have hbase1 : 0 < (3 : ℝ) ^ (1 + (1 - δV) * dV) := Real.rpow_pos_of_pos (by norm_num) _
      have hbase2 : 0 < ((1 - δV) * dC) ^ (δV * dV) :=
        Real.rpow_pos_of_pos (mul_pos h1d hdCR) _
      rw [show ((n : ℝ) / s) ^ s = ((s : ℝ) / n) ^ (-(s : ℝ)) by
        rw [← Real.rpow_natCast, Real.rpow_neg hsn_pos.le, ← Real.inv_rpow hsn_pos.le, inv_div]]
      rw [Real.mul_rpow (mul_pos h1d hdCR).le hsn_pos.le,
        ← Real.rpow_natCast (A * ((s : ℝ) / n) ^ η) s,
        Real.mul_rpow (mul_pos hbase1 hbase2).le (by positivity),
        show A ^ (s : ℝ) = (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) *
          ((1 - δV) * dC) ^ (δV * dV * s) by
          dsimp only [A]
          rw [Real.mul_rpow hbase1.le hbase2.le, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (mul_pos h1d hdCR).le],
        ← Real.rpow_mul hsn_pos.le]
      have hexp : ((s : ℝ) / n) ^ (-(s : ℝ)) * ((s : ℝ) / n) ^ (δV * dV * s) =
          ((s : ℝ) / n) ^ (η * s) := by rw [← Real.rpow_add hsn_pos]; congr 1; dsimp only [η]; ring
      calc (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) * ((s : ℝ) / n) ^ (-(s : ℝ)) *
            (((1 - δV) * dC) ^ (δV * dV * s) * ((s : ℝ) / n) ^ (δV * dV * s))
          = (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) * ((1 - δV) * dC) ^ (δV * dV * s) *
              (((s : ℝ) / n) ^ (-(s : ℝ)) * ((s : ℝ) / n) ^ (δV * dV * s)) := by ring
        _ = (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) * ((1 - δV) * dC) ^ (δV * dV * s) *
              ((s : ℝ) / n) ^ (η * s) := by rw [hexp]
    have hcs := choose_le_three_mul_div_pow n s
    have hct := choose_le_three_mul_div_pow m t
    have hstep2 : (n.choose s : ℝ) * (m.choose t : ℝ) * ((t : ℝ) / m) ^ (dV * s) ≤
        (3 * (n : ℝ) / s) ^ s * (3 * (m : ℝ) / t) ^ t * ((t : ℝ) / m) ^ (dV * s) := by gcongr
    have hstep3 : (3 : ℝ) ^ (s + t) * ((n : ℝ) / s) ^ s * ((t : ℝ) / m) ^ (dV * s - t) ≤
        (3 : ℝ) ^ ((1 + (1 - δV) * dV) * s) * ((n : ℝ) / s) ^ s *
          ((1 - δV) * dC * ((s : ℝ) / n)) ^ (δV * dV * s) := by gcongr
    exact hstep1.trans (hstep2.trans ((hcomb ▸ hstep3).trans hrhs_eq.le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_div]
    exact pow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hδV1.le) (Nat.cast_nonneg _)) _))
      (Real.rpow_nonneg (by positivity) _)) _

/-- **Fawzi–Grospellier–Leverrier probabilistic left-expansion theorem**. -/
theorem fgl_left_prob_bound {dV dC : ℕ} {δV ε : ℝ} (hδV : 0 < δV)
    (hdV : (1 : ℝ) / δV < dV) (hdC : 0 < dC) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) (C : Type v) [Fintype V] [Fintype C],
      N₀ ≤ Fintype.card V → dV * Fintype.card V = dC * Fintype.card C →
      (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftExpander (configParityCheck π) dV (configExpanderRadius dV dC δV) δV} : ℝ) /
        (Nat.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) < ε := by
  by_cases hδV1 : 1 ≤ δV
  · refine ⟨1, fun V C _ _ _ _ ↦ ?_⟩
    have hzero : IsEmpty {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftExpander (configParityCheck π) dV (configExpanderRadius dV dC δV) δV} :=
      ⟨fun ⟨π, hbad⟩ ↦ hbad ⟨configExpanderRadius_pos dV δV hdC, hδV, fun S _ ↦
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδV1)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]; exact hε
  · rw [not_le] at hδV1
    let γV : ℝ := configExpanderRadius dV dC δV
    have hγV_pos : 0 < γV := configExpanderRadius_pos dV δV hdC
    let A : ℝ := (3 : ℝ) ^ (1 + (1 - δV) * dV) * ((1 - δV) * dC) ^ (δV * dV)
    let η : ℝ := δV * dV - 1
    have hη_pos : 0 < η := by dsimp only [η]; rw [div_lt_iff₀ hδV] at hdV; linarith
    have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hδV1) (Nat.cast_pos.mpr hdC)) _)
    have hγV_bound : A * γV ^ η ≤ 1 / 2 := by
      have hle_min : γV ≤ (2 * A) ^ (-(1 : ℝ) / η) := by
        dsimp only [γV, configExpanderRadius]; split_ifs with hlt
        · exact min_le_right _ _
        · exact absurd hδV1 hlt
      calc A * γV ^ η ≤ A * ((2 * A) ^ (-(1 : ℝ) / η)) ^ η :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hγV_pos.le hle_min hη_pos.le) hA_pos.le
        _ = A * (2 * A) ^ ((-(1 : ℝ) / η) * η) := by rw [← Real.rpow_mul (by linarith)]
        _ = 1 / 2 := by
            rw [show (-(1 : ℝ) / η) * η = -1 by field_simp, Real.rpow_neg_one]; field_simp
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let δ₀ : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hε (by positivity))
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((M : ℝ) / (δ₀ / A) ^ ((1 : ℝ) / η))
    refine ⟨max 1 N₁, fun V C _ _ hV hbal ↦ ?_⟩
    classical
    have hn_pos : 0 < Fintype.card V := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left 1 N₁)) hV
    have hn_ge_N₁ : (M : ℝ) / (δ₀ / A) ^ ((1 : ℝ) / η) ≤ Fintype.card V :=
      hN₁.trans (Nat.cast_le.mpr ((le_max_right 1 N₁).trans hV))
    let K : ℕ := Nat.floor (γV * Fintype.card V)
    let badAll := Finset.univ.filter fun π : (V × Fin dV) ≃ (C × Fin dC) ↦
      ¬ IsLeftExpander (configParityCheck π) dV γV δV
    let badAtSize (s : ℕ) := Finset.univ.filter fun π : (V × Fin dV) ≃ (C × Fin dC) ↦
      ∃ S : Finset V, S.card = s ∧
        ((tannerNeighbors (configParityCheck π) S).card : ℝ) < (1 - δV) * dV * S.card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hcover : badAll ⊆ (Finset.Icc 1 K).biUnion badAtSize := fun π hπ ↦ by
      have hbad := (Finset.mem_filter.mp hπ).2
      rw [isLeftExpander_iff] at hbad; push Not at hbad
      obtain ⟨S, hS_le, hS_lt⟩ := hbad hγV_pos hδV
      have hS_pos : 1 ≤ S.card := by
        by_contra h0; have h0' : S.card = 0 := by omega
        rw [h0', Nat.cast_zero, mul_zero] at hS_lt
        exact absurd hS_lt (not_lt_of_ge (Nat.cast_nonneg _))
      exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS_pos, Nat.le_floor hS_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, rfl, hS_lt⟩⟩
    have hcard_total : Fintype.card (V × Fin dV) = Fintype.card (C × Fin dC) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; linarith [mul_comm dV (Fintype.card V),
        mul_comm dC (Fintype.card C)]
    have htotal_pos : (0 : ℝ) < Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_total)]
      exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsum_le : (badAll.card : ℝ) / (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 K, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s := by
      have h1 : (badAll.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 K, ((badAtSize s).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      calc (badAll.card : ℝ) / (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ)
          ≤ (∑ s ∈ Finset.Icc 1 K, ((badAtSize s).card : ℝ)) /
              (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) :=
            div_le_div_of_nonneg_right h1 htotal_pos.le
        _ = ∑ s ∈ Finset.Icc 1 K, ((badAtSize s).card : ℝ) /
              (Fintype.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ s ∈ Finset.Icc 1 K, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_Icc] at hs
            exact fgl_badAtSize_bound hδV hδV1 hdV hdC hbal hn_pos hs.1
    let S₁ := (Finset.Icc 1 K).filter fun s ↦ s ≤ M
    let S₂ := (Finset.Icc 1 K).filter fun s ↦ M < s
    have hsplit : ∑ s ∈ Finset.Icc 1 K, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s =
        ∑ s ∈ S₁, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s +
          ∑ s ∈ S₂, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun s ↦ s ≤ M)]
      simp only [S₁, S₂, not_le]
    have hS₁_bound : ∑ s ∈ S₁, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s < ε / 2 := by
      have hterm1 : ∀ s ∈ S₁, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s ≤ ε / (2 * (M + 1)) := by
        intro s hs; rw [Finset.mem_filter, Finset.mem_Icc] at hs
        have hnR_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn_pos
        have hbase_pos : (0 : ℝ) < (δ₀ / A) ^ ((1 : ℝ) / η) :=
          Real.rpow_pos_of_pos (div_pos hδ₀_pos hA_pos) _
        have hM_le : (M : ℝ) ≤ (δ₀ / A) ^ ((1 : ℝ) / η) * Fintype.card V := by
          rw [mul_comm]; exact (div_le_iff₀ hbase_pos).mp hn_ge_N₁
        have hsn_le : (s : ℝ) / Fintype.card V ≤ (δ₀ / A) ^ ((1 : ℝ) / η) :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs.2) hnR_pos.le).trans
            ((div_le_iff₀ hnR_pos).mpr hM_le)
        have hrpow_le : ((s : ℝ) / Fintype.card V) ^ η ≤ δ₀ / A := by
          calc ((s : ℝ) / Fintype.card V) ^ η
              ≤ ((δ₀ / A) ^ ((1 : ℝ) / η)) ^ η :=
                Real.rpow_le_rpow (by positivity) hsn_le hη_pos.le
            _ = (δ₀ / A) ^ (((1 : ℝ) / η) * η) := by
                rw [← Real.rpow_mul (div_pos hδ₀_pos hA_pos).le]
            _ = δ₀ / A := by rw [show ((1 : ℝ) / η) * η = 1 by field_simp, Real.rpow_one]
        have hbase_le_δ₀ : A * ((s : ℝ) / Fintype.card V) ^ η ≤ δ₀ := by
          have hA_ne : A ≠ 0 := hA_pos.ne'
          calc A * ((s : ℝ) / Fintype.card V) ^ η ≤ A * (δ₀ / A) :=
                mul_le_mul_of_nonneg_left hrpow_le hA_pos.le
            _ = δ₀ := by field_simp
        have hbase_le_one : A * ((s : ℝ) / Fintype.card V) ^ η ≤ 1 :=
          hbase_le_δ₀.trans ((min_le_left _ _).trans (by norm_num))
        have hpow1 : (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s ≤
            (A * ((s : ℝ) / Fintype.card V) ^ η) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hbase_le_one hs.1.1
        rw [pow_one] at hpow1
        exact hpow1.trans (hbase_le_δ₀.trans (min_le_right _ _))
      have hS₁_card : S₁.card ≤ M := (Finset.card_le_card fun s hs ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hs; exact Finset.mem_Icc.mpr ⟨hs.1.1, hs.2⟩).trans
        (by simp)
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      calc ∑ s ∈ S₁, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s
          ≤ ∑ _s ∈ S₁, ε / (2 * (M + 1)) := Finset.sum_le_sum hterm1
        _ = (S₁.card : ℝ) * (ε / (2 * (M + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (ε / (2 * (M + 1))) := by gcongr
        _ < (M + 1 : ℝ) * (ε / (2 * (M + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    have hS₂_bound : ∑ s ∈ S₂, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s < ε / 2 := by
      have hterm2 : ∀ s ∈ S₂, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s ≤ (1 / 2 : ℝ) ^ s := by
        intro s hs; rw [Finset.mem_filter, Finset.mem_Icc] at hs
        have hsn_le : (s : ℝ) / Fintype.card V ≤ γV :=
          (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr
            ((Nat.cast_le.mpr hs.1.2).trans (Nat.floor_le (by positivity)))
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hsn_le hη_pos.le) hA_pos.le).trans hγV_bound) s
      have hS₂_sub : S₂ ⊆ Finset.Icc (M + 1) K := fun s hs ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hs
        exact Finset.mem_Icc.mpr ⟨by omega, hs.1.2⟩
      have hsum_tail : ∑ s ∈ Finset.Icc (M + 1) K, (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ M := by
        by_cases hMK : M + 1 ≤ K
        · have hIcc : Finset.Icc (M + 1) K = Finset.Ico (M + 1) (K + 1) := rfl
          rw [hIcc, Finset.sum_Ico_eq_sum_range]
          simp_rw [fun j ↦ pow_add (1 / 2 : ℝ) (M + 1) j, ← Finset.mul_sum]
          calc (1 / 2 : ℝ) ^ (M + 1) * ∑ j ∈ Finset.range (K + 1 - (M + 1)), (1 / 2 : ℝ) ^ j
              ≤ (1 / 2 : ℝ) ^ (M + 1) * 2 :=
                mul_le_mul_of_nonneg_left (sum_one_half_pow_le _) (by positivity)
            _ = (1 / 2 : ℝ) ^ M := by rw [pow_succ]; ring
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      calc ∑ s ∈ S₂, (A * ((s : ℝ) / Fintype.card V) ^ η) ^ s
          ≤ ∑ s ∈ S₂, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hterm2
        _ ≤ ∑ s ∈ Finset.Icc (M + 1) K, (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun _ _ _ ↦ by positivity
        _ ≤ (1 / 2 : ℝ) ^ M := hsum_tail
        _ < ε / 2 := hM
    have hbadAll_eq : (Finset.univ.filter fun x : (V × Fin dV) ≃ (C × Fin dC) ↦
        ¬ IsLeftExpander (configParityCheck x) dV (configExpanderRadius dV dC δV) δV) =
        badAll := rfl
    rw [hbadAll_eq]; linarith

/-- **Fawzi–Grospellier–Leverrier probabilistic left–right expansion theorem**. -/
theorem fgl_leftRight_prob_bound {dV dC : ℕ} {δV δC ε : ℝ}
    (hδV : 0 < δV) (hδC : 0 < δC) (hdV : (1 : ℝ) / δV < dV) (hdC : (1 : ℝ) / δC < dC)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) (C : Type v) [Fintype V] [Fintype C],
      N₀ ≤ Fintype.card V → dV * Fintype.card V = dC * Fintype.card C →
      (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftRightExpander (configParityCheck π) dV dC
            (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC} : ℝ) /
        (Nat.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) < ε := by
  have hdV_pos : 0 < dV := Nat.cast_pos.mp ((one_div_pos.mpr hδV).trans hdV)
  have hdC_pos : 0 < dC := Nat.cast_pos.mp ((one_div_pos.mpr hδC).trans hdC)
  obtain ⟨N₁, hN₁⟩ := fgl_left_prob_bound.{u, v} hδV hdV hdC_pos (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := fgl_left_prob_bound.{v, u} hδC hdC hdV_pos (half_pos hε)
  refine ⟨max N₁ (dC * N₂), fun V C _ _ hV hbal ↦ ?_⟩
  classical
  have hC₂ : N₂ ≤ Fintype.card C := Nat.le_of_mul_le_mul_left
    (((le_max_right N₁ (dC * N₂)).trans hV).trans
      ((Nat.le_mul_of_pos_left _ hdV_pos).trans hbal.le)) hdC_pos
  have hbL := hN₁ V C ((le_max_left N₁ (dC * N₂)).trans hV) hbal
  have hbR := hN₂ C V hC₂ hbal.symm
  let γV := configExpanderRadius dV dC δV
  let γC := configExpanderRadius dC dV δC
  have hsymm_card : Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsRightExpander (configParityCheck π) dC γC δC} =
      Nat.card {σ : (C × Fin dC) ≃ (V × Fin dV) //
        ¬ IsLeftExpander (configParityCheck σ) dC γC δC} :=
    Nat.card_congr
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π.symm, fun h ↦ hπ (by
          rwa [isRightExpander_iff_isLeftExpander_transpose,
            ← configParityCheck_symm_eq_transpose])⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, fun h ↦ hσ (by
          have h' := h
          rwa [isRightExpander_iff_isLeftExpander_transpose, ← configParityCheck_symm_eq_transpose,
            Equiv.symm_symm] at h')⟩
        left_inv := fun ⟨π, _⟩ ↦ Subtype.ext π.symm_symm
        right_inv := fun ⟨σ, _⟩ ↦ Subtype.ext σ.symm_symm }
  have htot_eq : Nat.card ((V × Fin dV) ≃ (C × Fin dC)) =
      Nat.card ((C × Fin dC) ≃ (V × Fin dV)) :=
    Nat.card_congr ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  have hsub : Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftRightExpander (configParityCheck π) dV dC γV δV γC δC} ≤
      Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftExpander (configParityCheck π) dV γV δV} +
      Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsRightExpander (configParityCheck π) dC γC δC} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    exact (Finset.card_le_card fun π hπ ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        isLeftRightExpander_iff, not_and_or] at hπ ⊢; exact hπ).trans (Finset.card_union_le _ _)
  have hsubR : (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftRightExpander (configParityCheck π) dV dC γV δV γC δC} : ℝ) ≤
      (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftExpander (configParityCheck π) dV γV δV} : ℝ) +
      (Nat.card {σ : (C × Fin dC) ≃ (V × Fin dV) //
        ¬ IsLeftExpander (configParityCheck σ) dC γC δC} : ℝ) := by
    rw [← hsymm_card]; exact_mod_cast hsub
  calc _ ≤ ((Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
            ¬ IsLeftExpander (configParityCheck π) dV γV δV} : ℝ) +
          (Nat.card {σ : (C × Fin dC) ≃ (V × Fin dV) //
            ¬ IsLeftExpander (configParityCheck σ) dC γC δC} : ℝ)) /
          (Nat.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) :=
        div_le_div_of_nonneg_right hsubR (Nat.cast_nonneg _)
    _ = (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
            ¬ IsLeftExpander (configParityCheck π) dV γV δV} : ℝ) /
          (Nat.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) +
        (Nat.card {σ : (C × Fin dC) ≃ (V × Fin dV) //
            ¬ IsLeftExpander (configParityCheck σ) dC γC δC} : ℝ) /
          (Nat.card ((C × Fin dC) ≃ (V × Fin dV)) : ℝ) := by rw [add_div, htot_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hbL hbR
    _ = ε := add_halves ε

/-- Existential constants version of the Fawzi–Grospellier–Leverrier probabilistic bound. -/
theorem exists_pos_constants_leftRightExpander_prob_bound {dV dC : ℕ} {δV δC : ℝ}
    (hδV : 0 < δV) (hδC : 0 < δC) (hdV : (1 : ℝ) / δV < dV) (hdC : (1 : ℝ) / δC < dC) :
    ∃ γV > 0, ∃ γC > 0, ∀ ε > 0, ∃ N₀ : ℕ,
      ∀ (V : Type u) (C : Type v) [Fintype V] [Fintype C],
        N₀ ≤ Fintype.card V → dV * Fintype.card V = dC * Fintype.card C →
        (Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
          ¬ IsLeftRightExpander (configParityCheck π) dV dC γV δV γC δC} : ℝ) /
          (Nat.card ((V × Fin dV) ≃ (C × Fin dC)) : ℝ) < ε :=
  have hdV_pos : 0 < dV := Nat.cast_pos.mp ((one_div_pos.mpr hδV).trans hdV)
  have hdC_pos : 0 < dC := Nat.cast_pos.mp ((one_div_pos.mpr hδC).trans hdC)
  ⟨configExpanderRadius dV dC δV, configExpanderRadius_pos dV δV hdC_pos,
    configExpanderRadius dC dV δC, configExpanderRadius_pos dC δC hdV_pos,
    fun _ hε ↦ fgl_leftRight_prob_bound hδV hδC hdV hdC hε⟩

/-- Existence of a left-degree-`≤ dV`, right-degree-`≤ dC` `(γV, δV, γC, δC)`-left–right
expanding parity-check matrix for all sufficiently large balanced `(V, C)`. -/
theorem exists_leftRightExpander_of_large {dV dC : ℕ} {δV δC : ℝ}
    (hδV : 0 < δV) (hδC : 0 < δC) (hdV : (1 : ℝ) / δV < dV) (hdC : (1 : ℝ) / δC < dC) :
    ∃ N₀ : ℕ, ∀ (V : Type u) (C : Type v) [Fintype V] [Fintype C],
      N₀ ≤ Fintype.card V → dV * Fintype.card V = dC * Fintype.card C →
      ∃ H : Matrix C V (ZMod 2),
        (∀ v : V, (varNeighbors H v).card ≤ dV) ∧
        (∀ c : C, (checkNeighbors H c).card ≤ dC) ∧
        IsLeftRightExpander H dV dC
          (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC := by
  obtain ⟨N₀, hN₀⟩ := fgl_leftRight_prob_bound.{u, v} hδV hδC hdV hdC zero_lt_one
  refine ⟨N₀, fun V C _ _ hV hbal ↦ ?_⟩
  classical
  have hlt := hN₀ V C hV hbal
  have hcard_total : Fintype.card (V × Fin dV) = Fintype.card (C × Fin dC) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; linarith [mul_comm dV (Fintype.card V),
      mul_comm dC (Fintype.card C)]
  have htot_pos : (0 : ℝ) < Nat.card ((V × Fin dV) ≃ (C × Fin dC)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq hcard_total)]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbad_lt : Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
        ¬ IsLeftRightExpander (configParityCheck π) dV dC
            (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC} <
      Nat.card ((V × Fin dV) ≃ (C × Fin dC)) :=
    Nat.cast_lt.mp ((div_lt_one htot_pos).mp hlt)
  have hex_good : ∃ π : (V × Fin dV) ≃ (C × Fin dC),
      IsLeftRightExpander (configParityCheck π) dV dC
        (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC := by
    by_contra hnone
    have hforall := not_exists.mp hnone
    have heq : Nat.card {π : (V × Fin dV) ≃ (C × Fin dC) //
          ¬ IsLeftRightExpander (configParityCheck π) dV dC
              (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC} =
        Nat.card ((V × Fin dV) ≃ (C × Fin dC)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_eq_self.mpr fun π _ ↦ hforall π, Finset.card_univ]
    omega
  obtain ⟨π, hπ⟩ := hex_good
  exact ⟨configParityCheck π, card_varNeighbors_configParityCheck_le π,
    card_checkNeighbors_configParityCheck_le π, hπ⟩

/-- Asymptotic good expander-code family via configuration-model expansion and Sipser–Spielman. -/
theorem exists_asymptotic_expander_code_family {dV dC : ℕ} {δV δC : ℝ}
    (hδV : 0 < δV) (hδC : 0 < δC) (hdV : (1 : ℝ) / δV < dV) (hdC : (1 : ℝ) / δC < dC)
    (hδV_half : δV < 1 / 2) (hVC : dV < dC) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∃ H : Matrix (Fin (dV * k)) (Fin (dC * k)) (ZMod 2),
        (∀ v, (varNeighbors H v).card ≤ dV) ∧
        (∀ c, (checkNeighbors H c).card ≤ dC) ∧
        IsLeftRightExpander H dV dC
          (configExpanderRadius dV dC δV) δV (configExpanderRadius dC dV δC) δC ∧
        (dC * k - dV * k ≤ Module.finrank (ZMod 2) H.checkedBy) ∧
        configExpanderRadius dV dC δV * (dC * k : ℕ) <
          (H.checkedBy : Set (Fin (dC * k) → ZMod 2)).hammingMinDist := by
  have hdV_pos : 0 < dV := Nat.cast_pos.mp ((one_div_pos.mpr hδV).trans hdV)
  obtain ⟨N₀, hN₀⟩ := exists_leftRightExpander_of_large.{0, 0} hδV hδC hdV hdC
  refine ⟨max 1 N₀, zero_lt_one.trans_le (le_max_left 1 N₀), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le ((le_max_left 1 N₀).trans hk)
  have hcardV : N₀ ≤ Fintype.card (Fin (dC * k)) := by
    rw [Fintype.card_fin]
    exact ((le_max_right 1 N₀).trans hk).trans (Nat.le_mul_of_pos_left k (hdV_pos.trans hVC))
  have hbal : dV * Fintype.card (Fin (dC * k)) = dC * Fintype.card (Fin (dV * k)) := by
    simp only [Fintype.card_fin]; ring
  obtain ⟨H, hdegV, hdegC, hexp⟩ := hN₀ (Fin (dC * k)) (Fin (dV * k)) hcardV hbal
  have hdim : dC * k - dV * k ≤ Module.finrank (ZMod 2) H.checkedBy := by
    rw [_root_.Matrix.finrank_checkedBy, Fintype.card_fin]
    exact Nat.sub_le_sub_left
      (by simpa [Fintype.card_fin] using _root_.Matrix.rank_le_card_height H) _
  have hne : H.checkedBy ≠ ⊥ := by
    have hpos : 0 < Module.finrank (ZMod 2) H.checkedBy := by
      have : 0 < dC * k - dV * k := Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_right hVC hk_pos)
      omega
    intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  have hdist := hexp.left.lt_hammingMinDist_of_card_le hdegV hdV_pos hδV_half hne
  rw [Fintype.card_fin] at hdist
  exact ⟨H, hdegV, hdegC, hexp, hdim, hdist⟩

end ConfigurationModel

/-! ### 2. Concrete Benchmark and Sharpness Witnesses -/

section Witnesses

/-- Endpoints of the six edges of $K_4$ on four check vertices. -/
@[expose] def k4EdgeEndpoints : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- The $4 \times 6$ vertex-edge incidence matrix of $K_4$ over $\mathbb{F}_2$. -/
@[expose] def k4IncidenceMatrix : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  _root_.Matrix.of fun c v ↦ if c = (k4EdgeEndpoints v).1 ∨ c = (k4EdgeEndpoints v).2 then 1 else 0

theorem isBiregular_k4IncidenceMatrix : IsBiregular k4IncidenceMatrix 2 3 :=
  ⟨fun v ↦ by fin_cases v <;> decide, fun c ↦ by fin_cases c <;> decide⟩

theorem isLeftRightExpander_k4IncidenceMatrix :
    IsLeftRightExpander k4IncidenceMatrix 2 3 (1 / 3) (1 / 4) (1 / 2) (1 / 6) := by
  refine ⟨⟨by norm_num, by norm_num, fun S hS ↦ ?_⟩, ⟨by norm_num, by norm_num, fun T hT ↦ ?_⟩⟩
  · rw [Fintype.card_fin] at hS
    have hS2 : S.card ≤ 2 := Nat.cast_le.mp (hS.trans (by norm_num))
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | h2
    · rw [(by omega : S.card = 0), Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hv2 : ∀ w : Fin 6, 2 ≤ (tannerNeighbors k4IncidenceMatrix {w}).card := by decide
      have hvR : (2 : ℝ) ≤ (tannerNeighbors k4IncidenceMatrix {v}).card := by exact_mod_cast hv2 v
      rw [Finset.card_singleton, Nat.cast_one]; linarith
    · obtain ⟨v₁, v₂, hne, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
      have hv3 : ∀ w₁ w₂ : Fin 6, w₁ ≠ w₂ →
          3 ≤ (tannerNeighbors k4IncidenceMatrix {w₁, w₂}).card := by decide
      rw [Finset.card_pair hne]; norm_num; exact hv3 v₁ v₂ hne
  · rw [Fintype.card_fin] at hT
    have hT2 : T.card ≤ 2 := Nat.cast_le.mp (hT.trans (by norm_num))
    rcases Nat.lt_trichotomy T.card 1 with h0 | h1 | h2
    · rw [(by omega : T.card = 0), Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      have hc3 : ∀ d : Fin 4, 3 ≤ (checkSetNeighbors k4IncidenceMatrix {d}).card := by decide
      have hcR : (3 : ℝ) ≤ (checkSetNeighbors k4IncidenceMatrix {c}).card := by
        exact_mod_cast hc3 c
      rw [Finset.card_singleton, Nat.cast_one]; linarith
    · obtain ⟨c₁, c₂, hne, rfl⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
      have hc5 : ∀ d₁ d₂ : Fin 4, d₁ ≠ d₂ →
          5 ≤ (checkSetNeighbors k4IncidenceMatrix {d₁, d₂}).card := by decide
      rw [Finset.card_pair hne]; norm_num; exact hc5 c₁ c₂ hne

theorem k4IncidenceMatrix_checkedBy_ne_bot : k4IncidenceMatrix.checkedBy ≠ ⊥ := by
  let x : Fin 6 → ZMod 2 := fun v ↦ if v = 0 ∨ v = 1 ∨ v = 3 then 1 else 0
  have hx : x ∈ k4IncidenceMatrix.checkedBy := by rw [_root_.Matrix.mem_checkedBy_iff]; decide
  intro hbot; rw [hbot, Submodule.mem_bot] at hx; exact (by decide : x ≠ 0) hx

theorem finrank_k4IncidenceMatrix_checkedBy :
    Module.finrank (ZMod 2) k4IncidenceMatrix.checkedBy = 3 := by
  classical
  have hcard_eq : Fintype.card k4IncidenceMatrix.checkedBy =
      2 ^ Module.finrank (ZMod 2) k4IncidenceMatrix.checkedBy := by
    have he := Fintype.card_congr
      (Module.finBasis (ZMod 2) k4IncidenceMatrix.checkedBy).equivFun.toEquiv
    simpa [Fintype.card_fun, ZMod.card] using he
  have hcard8 : Fintype.card k4IncidenceMatrix.checkedBy = 8 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦
        x ∈ k4IncidenceMatrix.checkedBy) =
        Finset.univ.filter fun x : Fin 6 → ZMod 2 ↦ k4IncidenceMatrix *ᵥ x = 0 := by
      ext x; simp [_root_.Matrix.mem_checkedBy_iff]
    rw [hfilt]
    decide
  have hpow : 2 ^ Module.finrank (ZMod 2) k4IncidenceMatrix.checkedBy = 2 ^ 3 := by omega
  exact Nat.pow_right_injective (by norm_num) hpow

theorem hammingMinDist_k4IncidenceMatrix_checkedBy :
    (k4IncidenceMatrix.checkedBy : Set (Fin 6 → ZMod 2)).hammingMinDist = 3 := by
  have hgt := isLeftRightExpander_k4IncidenceMatrix.left.lt_hammingMinDist_of_isBiregular
    isBiregular_k4IncidenceMatrix (by decide) (by norm_num) k4IncidenceMatrix_checkedBy_ne_bot
  rw [Fintype.card_fin] at hgt; norm_num at hgt
  let x : Fin 6 → ZMod 2 := fun v ↦ if v = 0 ∨ v = 1 ∨ v = 3 then 1 else 0
  have hx : x ∈ k4IncidenceMatrix.checkedBy := by rw [_root_.Matrix.mem_checkedBy_iff]; decide
  have hle3 : (k4IncidenceMatrix.checkedBy : Set (Fin 6 → ZMod 2)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm k4IncidenceMatrix.checkedBy.zero_mem hx (by decide)).trans_eq
      (by decide)
  omega

/-- The $2 \times 2$ all-ones parity-check matrix of $K_{2,2}$. -/
@[expose] def k22Matrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := _root_.Matrix.of fun _ _ ↦ 1

@[simp] theorem k22Matrix_apply (i j : Fin 2) : k22Matrix i j = 1 := rfl

theorem isBiregular_k22Matrix : IsBiregular k22Matrix 2 2 :=
  ⟨fun v ↦ by fin_cases v <;> decide, fun c ↦ by fin_cases c <;> decide⟩

theorem isLeftExpander_k22Matrix_half : IsLeftExpander k22Matrix 2 1 (1 / 2) := by
  refine ⟨zero_lt_one, by norm_num, fun S _ ↦ ?_⟩
  have hbound : ∀ T : Finset (Fin 2), T.card ≤ (tannerNeighbors k22Matrix T).card := by decide
  have hR : (S.card : ℝ) ≤ (tannerNeighbors k22Matrix S).card := by exact_mod_cast hbound S
  linarith

theorem isStoppingSet_k22Matrix_univ : IsStoppingSet k22Matrix Finset.univ := fun c ↦ by
  fin_cases c <;> decide

theorem hammingMinDist_k22Matrix_checkedBy :
    (k22Matrix.checkedBy : Set (Fin 2 → ZMod 2)).hammingMinDist = 2 := by
  let x : Fin 2 → ZMod 2 := fun _ ↦ 1
  have hx : x ∈ k22Matrix.checkedBy := by rw [_root_.Matrix.mem_checkedBy_iff]; decide
  have hne : k22Matrix.checkedBy ≠ ⊥ := fun hbot ↦
    (by decide : x ≠ 0) (by rw [hbot, Submodule.mem_bot] at hx; exact hx)
  have hE : k22Matrix.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦
    hne (Submodule.ext fun y ↦ by simpa using congrArg (y ∈ ·) h)
  have hall : ∀ y : Fin 2 → ZMod 2, k22Matrix *ᵥ y = 0 → y ≠ 0 → 2 ≤ hammingNorm y := by decide
  have h2_le : 2 ≤ (k22Matrix.checkedBy : Set (Fin 2 → ZMod 2)).hammingMinDist := by
    have hset : (k22Matrix.checkedBy.toAddSubgroup : Set (Fin 2 → ZMod 2)) =
        (k22Matrix.checkedBy : Set (Fin 2 → ZMod 2)) := rfl
    rw [← hset, Set.le_hammingMinDist_iff_hammingNorm hE]
    exact fun y hy hy0 ↦ hall y (_root_.Matrix.mem_checkedBy_iff.mp hy) hy0
  have hle2 : (k22Matrix.checkedBy : Set (Fin 2 → ZMod 2)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm k22Matrix.checkedBy.zero_mem hx (by decide)).trans_eq
      (by decide)
  exact le_antisymm hle2 h2_le

end Witnesses

end PaperLib.ExpanderCode
