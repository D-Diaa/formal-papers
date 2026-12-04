/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.VasersteinStability.ParabolicCoset

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vaserstein `sr ≤ 2` Surjective `K₂` Stability and Elementary `H₂` Transgression

Completes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
Vaserstein's surjective `K₂` stability theorem for commutative rings of Bass stable range at most
`2` (hence all Dedekind domains and number-field rings of integers `𝓞 F₀`) and constructs the
canonical surjective Hopf transgression from `H₂(E_N(R), ℤ)` onto `Additive (AlgebraicK2 R)`:

1. **Vaserstein Shift Invariance and Equivariant Parabolic Action (`lowerIndex_succ_inf_ker_le`,
   `surjective_unstableK2_of_hasStableRange_two`, `surjective_unstableK2_ringOfIntegers`)**:
   extends `goodParabolicCoset` to an `S_{n+1}`-equivariant coset invariant on all unimodular
   `(n + 1)`-columns for `3 ≤ n` under `[Ring.HasStableRange 2 R]`, proves
   `lowerIndexSubgroup (n + 1) R ⊓ ker(toStableGL R) ≤ lowerIndexSubgroup n R`, and deduces
   `Function.Surjective (AlgebraicKTheory.stabilizeUnstableK2 N R)` for every `3 ≤ N`.
2. **Unstable Elementary Central Extension and Surjective `H₂` Transgression
   (`lowerIndexToSLElementary`, `lowerIndexToSLElementary_central_perfect`,
   `elementaryK2Transgression`, `surjective_elementaryK2Transgression`,
   `surjective_elementaryK2Transgression_ringOfIntegers`,
   `exists_surjective_slElementary_ringOfIntegers`,
   `exists_surjective_subgroupH2_to_algebraicK2`,
   `exists_surjective_slH2_to_algebraicK2_of_eq_top`)**:
   exhibits `1 → AlgebraicK2 R → lowerIndexSubgroup N R → slElementarySubgroup N R → 1` (`3 ≤ N`,
   `[Ring.HasStableRange 2 R]`) as a central extension with perfect total group and applies
   `surjective_hopf_transgression` to obtain a surjective homomorphism
   `H₂(slElementarySubgroup N R, ℤ) →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)` (and onto
   `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)` from `H₂(SL_N(R), ℤ)` whenever
   `slElementarySubgroup N R = ⊤`,
   in particular over Euclidean domains such as `ℤ` and `𝓞 ℚ`).
-/

public noncomputable section

open CategoryTheory IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability
open PaperLib.Algebra.KTheory.SuslinLinearStability (slElementarySubgroup
  mem_slElementarySubgroup_iff_toGL slElementarySubgroup_eq_top_of_euclideanDomain)
open scoped BigOperators commutatorElement Matrix NumberField

open PaperLib.Algebra.KTheory.VasersteinStability.ParabolicCoset

namespace PaperLib.Algebra.KTheory.VasersteinStability.SurjectiveK2Stability

/-! ### 1. Vaserstein Shift Lemma and `S_{n+1}`-Equivariant Coset Invariant -/

private theorem dot_single_self {n : ℕ} {R : Type} [CommRing R] (i : Fin n) :
    (Pi.single i (1 : R) : Fin n → R) ⬝ᵥ (Pi.single i (1 : R) : Fin n → R) = 1 := by
  simp

private theorem dot_single_ne {n : ℕ} {R : Type} [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    (Pi.single i (1 : R) : Fin n → R) ⬝ᵥ (Pi.single j (1 : R) : Fin n → R) = 0 := by
  rw [single_dotProduct, one_mul, Pi.single_eq_of_ne hij]

private theorem smul_beta_goodParabolicCoset {m : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hm : 2 ≤ m) (c d : R)
    {u₁ u₂ : Fin (m + 1) → R}
    (hu₁ : Module.IsUnimodular R u₁) (hu₂ : Module.IsUnimodular R u₂)
    (hu₁_eq : u₁ = (Pi.single (Fin.last m) (1 : R) : Fin (m + 1) → R) +
      d • (Pi.single (0 : Fin (m + 1)) (1 : R) : Fin (m + 1) → R))
    (hu₂_eq : u₂ = (1 + d * c) • (Pi.single (Fin.last m) (1 : R) : Fin (m + 1) → R) +
      d • (Pi.single (0 : Fin (m + 1)) (1 : R) : Fin (m + 1) → R)) :
    (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
        (Multiplicative.ofAdd
          (c • (Pi.single (Fin.last m) (1 : R) : Fin (m + 1) → R))),
        upperCol_mem_lowerSucc _⟩ :
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1 + 1) R) •
      goodParabolicCoset (m + 1) u₁ hu₁ d =
      goodParabolicCoset (m + 1) u₂ hu₂ d := by
  let n := m + 1
  have hn : 3 ≤ n := by omega
  let i₀ : Fin n := Fin.last m
  let i₂ : Fin n := 0
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₂] at hv
    omega
  let e₀ : Fin n → R := Pi.single i₀ (1 : R)
  let e₂ : Fin n → R := Pi.single i₂ (1 : R)
  have hb₀_1 : e₀ ⬝ᵥ u₁ = 1 := by
    rw [hu₁_eq, dotProduct_add, dotProduct_smul, dot_single_self i₀, dot_single_ne hi₀₂,
      smul_zero, add_zero]
  have hb₀_0 : e₀ ⬝ᵥ e₀ = 1 := dot_single_self i₀
  have hu_e₀ : Module.IsUnimodular R e₀ := isUnimodular_pi_iff_dot.mpr ⟨e₀, hb₀_0⟩
  have hdisj_neg : ∀ k : Fin n, (-e₂) k = 0 ∨ e₀ k = 0 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk
      exact Or.inl (by simp [e₂, Pi.single_eq_of_ne hi₀₂])
    · exact Or.inr (by simp [e₀, Pi.single_eq_of_ne hk])
  have hdisj_pos : ∀ k : Fin n, e₂ k = 0 ∨ e₀ k = 0 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk
      exact Or.inl (by simp [e₂, Pi.single_eq_of_ne hi₀₂])
    · exact Or.inr (by simp [e₀, Pi.single_eq_of_ne hk])
  have hvec1 : u₁ + d • (-e₂) = e₀ := by
    rw [hu₁_eq]
    ext k
    simp only [e₀, e₂, i₀, i₂, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hstep1 := smul_upperCol_disjoint_goodParabolicCoset hn hb₀_1 hdisj_neg d hu₁ hu_e₀ hvec1
  let g₁ := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hi₀₂) (-c)
  have hg₁ : g₁ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R :=
    PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup i₀.isLt i₂.isLt
      (Fin.val_injective.ne hi₀₂) (-c)
  have hg₁_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g₁ =
      TauCeti.StableGeneralLinearGroup.of R n (TauCeti.transvectionUnit hi₀₂ (-c)) :=
    SteinbergGroup.toStableGL_gen_of_lt i₀.isLt i₂.isLt (Fin.val_injective.ne hi₀₂) (-c)
  have hact₁ : (TauCeti.transvectionUnit hi₀₂ (-c)).val *ᵥ e₀ = e₀ := by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec]
    have h0 : Matrix.single i₀ i₂ (-c) *ᵥ e₀ = 0 := by
      ext k
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₂]
      · simp [e₀, Pi.single_eq_of_ne hi₀₂.symm]
      · exact fun j _ hj ↦ by
          rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hj, zero_mul]
      · exact fun hi₂ ↦ absurd (Finset.mem_univ _) hi₂
    rw [h0, add_zero]
  have hstep2 := smul_lower_goodParabolicCoset hn hg₁ hg₁_gl hu_e₀ hu_e₀ hact₁ d
  have hstep3 := smul_upperCol_disjoint_goodParabolicCoset hn hb₀_0 hdisj_pos d hu_e₀ hu₁
    hu₁_eq.symm
  let g₂ := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hi₀₂) c
  have hg₂ : g₂ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R :=
    SteinbergGroup.gen_mem_lowerIndexSubgroup i₀.isLt i₂.isLt (Fin.val_injective.ne hi₀₂) c
  have hg₂_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g₂ =
      TauCeti.StableGeneralLinearGroup.of R n (TauCeti.transvectionUnit hi₀₂ c) :=
    SteinbergGroup.toStableGL_gen_of_lt i₀.isLt i₂.isLt (Fin.val_injective.ne hi₀₂) c
  have hact₂ : (TauCeti.transvectionUnit hi₀₂ c).val *ᵥ u₁ = u₂ := by
    rw [hu₁_eq, hu₂_eq, TauCeti.coe_transvectionUnit_eq_one_add_single]
    ext k
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [i₀, i₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsingle_dot : (∑ j : Fin n, Matrix.single i₀ i₂ c k j * (e₀ j + d * e₂ j)) =
        if k = i₀ then c * d else 0 := by
      rw [Finset.sum_eq_single i₂]
      · by_cases hk : k = i₀
        · subst hk
          simp [e₀, e₂, Pi.single_eq_of_ne hi₀₂.symm]
        · simp [hk, Ne.symm hk]
      · exact fun j _ hj ↦ by simp [hj.symm]
      · exact fun hj ↦ absurd (Finset.mem_univ _) hj
    change (e₀ k + d * e₂ k) + (∑ j : Fin n, Matrix.single i₀ i₂ c k j * (e₀ j + d * e₂ j)) =
      (1 + d * c) * e₀ k + d * e₂ k
    rw [hsingle_dot]
    by_cases hk : k = i₀
    · subst hk
      simp only [↓reduceIte, e₀, Pi.single_eq_same]
      ring
    · simp only [hk, ↓reduceIte, e₀, Pi.single_eq_of_ne hk]
      ring
  have hstep4 := smul_lower_goodParabolicCoset hn hg₂ hg₂_gl hu₁ hu₂ hact₂ d
  have hcomm_id : SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (c • e₀)) =
      g₂ * PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd e₂) *
        g₁ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-e₂)) := by
    have hc_smul : c • e₀ = Pi.single i₀ c := by
      ext k
      by_cases hk : k = i₀
      · subst hk
        simp [e₀]
      · simp [e₀, Pi.single_eq_of_ne hk]
    have hn_e₂ : -e₂ = Pi.single i₂ (-1 : R) := by
      ext k
      by_cases hk : k = i₂
      · subst hk
        simp [e₂]
      · simp [e₂, Pi.single_eq_of_ne hk]
    rw [hc_smul, upperColHom_single, show e₂ = Pi.single i₂ (1 : R) from rfl, upperColHom_single,
      hn_e₂, upperColHom_single]
    have hchev := IndexedSteinbergGroup.commutatorElement_gen (Fin.val_injective.ne hi₀₂)
      i₂.isLt.ne i₀.isLt.ne c (1 : R)
    rw [mul_one, commutatorElement_def, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv] at hchev
    exact hchev.symm
  have hprod_sub : (⟨SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (c • e₀)),
        upperCol_mem_lowerSucc _⟩ : SteinbergGroup.lowerIndexSubgroup (n + 1) R) =
      ⟨g₂, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg₂⟩ *
      ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd e₂),
        upperCol_mem_lowerSucc e₂⟩ *
      ⟨g₁, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg₁⟩ *
      ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-e₂)),
        upperCol_mem_lowerSucc (-e₂)⟩ :=
    Subtype.ext hcomm_id
  rw [hprod_sub, mul_smul, mul_smul, mul_smul, hstep1, hstep2, hstep3, hstep4]

private theorem col_zero_shear_exists {m : ℕ} {R : Type} [CommRing R] (y : Fin m → R) :
    ∃ g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1) R,
      ∃ A : GL (Fin (m + 1)) R,
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g =
          TauCeti.StableGeneralLinearGroup.of R (m + 1) A ∧
        ∀ v : Fin (m + 1) → R,
          (A.val *ᵥ v) 0 = v 0 ∧
          ∀ k : Fin m, (A.val *ᵥ v) k.succ = v k.succ + y k * v 0 := by
  let A : GL (Fin (m + 1)) R :=
    (List.ofFn fun k : Fin m ↦
      TauCeti.transvectionUnit (Fin.succ_ne_zero k) (y k)).prod
  have hA_elem : A ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R := by
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact TauCeti.transvectionUnit_mem_elementarySubgroup _ _
  obtain ⟨g, hg, hA_gl⟩ := exists_lowerIndex_of_elemGL hA_elem
  have hA_mat : A.val = 1 + ∑ k : Fin m, Matrix.single k.succ 0 (y k) :=
    coe_list_prod_transvec Fin.succ (fun _ ↦ 0) Fin.succ_ne_zero
      (fun _ j ↦ (Fin.succ_ne_zero j).symm) y
  refine ⟨g, hg, A, hA_gl, fun v ↦ ⟨?_, fun k₀ ↦ ?_⟩⟩
  · rw [hA_mat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    have h0 : ((∑ k : Fin m, Matrix.single k.succ (0 : Fin (m + 1)) (y k)) *ᵥ v) 0 = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.sum_apply, Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Fin.succ_ne_zero k), zero_mul]
    rw [h0, add_zero]
  · rw [hA_mat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · rw [Matrix.sum_apply, Finset.sum_eq_single k₀]
      · rw [Matrix.single_apply]
        simp
      · exact fun k _ hk ↦ by
          rw [Matrix.single_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.succ_inj.mp h.1) hk
      · exact fun hk ↦ absurd (Finset.mem_univ _) hk
    · intro j _ hj
      rw [Matrix.sum_apply, Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hj, zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

private theorem smul_shift_goodParabolicCoset {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {u Δ : Fin n → R} {d : R}
    (hu : Module.IsUnimodular R u) (hu' : Module.IsUnimodular R (u + d • Δ)) :
    (⟨SteinbergGroup.upperColHom n R (Multiplicative.ofAdd Δ), upperCol_mem_lowerSucc Δ⟩ :
        SteinbergGroup.lowerIndexSubgroup (n + 1) R) • goodParabolicCoset n u hu d =
      goodParabolicCoset n (u + d • Δ) hu' d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨A₀, hA₀_elem, hA₀_u⟩ := exists_elementary_mulVec_eq_lastBasisVec hm hu
  obtain ⟨g₀, hg₀, hA₀_gl⟩ := exists_lowerIndex_of_elemGL hA₀_elem
  let i₀ : Fin (m + 1) := Fin.last m
  let i₂ : Fin (m + 1) := 0
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₂] at hv
    omega
  let e₀ : Fin (m + 1) → R := Pi.single i₀ (1 : R)
  let e₂ : Fin (m + 1) → R := Pi.single i₂ (1 : R)
  have he₀_last : lastBasisVec m R = e₀ := rfl
  let Δ₁ : Fin (m + 1) → R := A₀.val *ᵥ Δ
  have hu₁_eq : A₀.val *ᵥ (u + d • Δ) = e₀ + d • Δ₁ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA₀_u, he₀_last]
  have hu₁ : Module.IsUnimodular R (e₀ + d • Δ₁) := by
    obtain ⟨b, hb⟩ := isUnimodular_pi_iff_dot.mp hu'
    refine isUnimodular_pi_iff_dot.mpr ⟨Matrix.vecMul b (A₀⁻¹).val, ?_⟩
    rw [← hu₁_eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec, hb]
  obtain ⟨α, hα⟩ := isUnimodular_pi_iff_dot.mp hu₁
  have hsr_m : Ring.HasStableRange m R := Ring.HasStableRange.mono hm
  have hrel_m : (fun k : Fin m ↦ α k.succ) ⬝ᵥ (fun k : Fin m ↦ (e₀ + d • Δ₁) k.succ) +
      α 0 * (e₀ + d • Δ₁) 0 = 1 := by
    rw [← hα]
    conv_rhs => rw [dotProduct, Fin.sum_univ_succ]
    rw [add_comm]
    rfl
  obtain ⟨y, w, hyw⟩ := hsr_m.exists_unimodular_add_mul _ _ _ _ hrel_m
  obtain ⟨gS, hgS, AS, hAS_gl, hAS_vec⟩ := col_zero_shear_exists y
  have hAS_e₀ : AS.val *ᵥ e₀ = e₀ := by
    have he₀_0 : e₀ 0 = 0 := by simp [e₀, i₂, Pi.single_eq_of_ne hi₀₂.symm]
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact (hAS_vec e₀).1
    · rw [(hAS_vec e₀).2 k, he₀_0, mul_zero, add_zero]
  let Δ₂ : Fin (m + 1) → R := AS.val *ᵥ Δ₁
  let u₂ : Fin (m + 1) → R := e₀ + d • Δ₂
  have hu₂_eq : AS.val *ᵥ (e₀ + d • Δ₁) = u₂ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAS_e₀]
  let b₂ : Fin (m + 1) → R := Fin.cons 0 w
  have hb₂_0 : b₂ 0 = 0 := rfl
  have hb₂_succ : ∀ k : Fin m, b₂ k.succ = w k := fun k ↦ by simp [b₂]
  have hb₂_u₂ : b₂ ⬝ᵥ u₂ = 1 := by
    rw [← hu₂_eq, dotProduct, Fin.sum_univ_succ, hb₂_0, zero_mul, zero_add]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hyw
    rw [hb₂_succ k, (hAS_vec (e₀ + d • Δ₁)).2 k]
  let Δ₂_rest : Fin (m + 1) → R := fun j ↦
    if j = i₀ ∨ j = i₂ then 0 else Δ₂ j
  have hΔ₂_split : Δ₂ = e₂ + Δ₂ i₀ • e₀ + Δ₂_rest + (Δ₂ i₂ - 1) • e₂ := by
    ext j
    by_cases hj₀ : j = i₀
    · subst hj₀
      simp [Δ₂_rest, e₀, e₂, Pi.single_eq_of_ne hi₀₂]
    · by_cases hj₂ : j = i₂
      · subst hj₂
        simp only [Δ₂_rest, e₀, e₂, or_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hi₀₂.symm, smul_eq_mul]
        ring
      · simp [Δ₂_rest, e₀, e₂, hj₀, hj₂]
  have hb₀_0 : e₀ ⬝ᵥ e₀ = 1 := dot_single_self i₀
  have hu_e₀ : Module.IsUnimodular R e₀ := isUnimodular_pi_iff_dot.mpr ⟨e₀, hb₀_0⟩
  let v₁ : Fin (m + 1) → R := e₀ + d • e₂
  have hb₀_v₁ : e₀ ⬝ᵥ v₁ = 1 := by
    dsimp only [v₁]
    rw [dotProduct_add, dotProduct_smul, hb₀_0, dot_single_ne hi₀₂, smul_zero, add_zero]
  have hu_v₁ : Module.IsUnimodular R v₁ := isUnimodular_pi_iff_dot.mpr ⟨e₀, hb₀_v₁⟩
  have hdisj_A : ∀ k : Fin (m + 1), e₂ k = 0 ∨ e₀ k = 0 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk
      exact Or.inl (by simp [e₂, Pi.single_eq_of_ne hi₀₂])
    · exact Or.inr (by simp [e₀, Pi.single_eq_of_ne hk])
  have hstepA := smul_upperCol_disjoint_goodParabolicCoset hn hb₀_0 hdisj_A d hu_e₀ hu_v₁ rfl
  let v₂ : Fin (m + 1) → R := (1 + d * Δ₂ i₀) • e₀ + d • e₂
  let b₁ : Fin (m + 1) → R := e₀ - Δ₂ i₀ • e₂
  have hb₁_v₂ : b₁ ⬝ᵥ v₂ = 1 := by
    dsimp only [b₁, v₂]
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, dot_single_self i₀,
      dot_single_self i₂, dot_single_ne hi₀₂, dot_single_ne hi₀₂.symm]
    simp only [smul_eq_mul]
    ring
  have hu_v₂ : Module.IsUnimodular R v₂ := isUnimodular_pi_iff_dot.mpr ⟨b₁, hb₁_v₂⟩
  have hstepB := smul_beta_goodParabolicCoset hm (Δ₂ i₀) d hu_v₁ hu_v₂ rfl rfl
  let v₃ : Fin (m + 1) → R := v₂ + d • Δ₂_rest
  have hv₃_u₂ : v₃ + d • ((Δ₂ i₂ - 1) • e₂) = u₂ := by
    dsimp only [v₃, v₂, u₂]
    conv_rhs => rw [hΔ₂_split]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb₁_v₃ : b₁ ⬝ᵥ v₃ = 1 := by
    have h0 : b₁ ⬝ᵥ Δ₂_rest = 0 := by
      rw [dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i₀ ∨ k = i₂
      · simp [Δ₂_rest, hk]
      · rcases not_or.mp hk with ⟨hk1, hk2⟩
        simp [b₁, e₀, e₂, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
    dsimp only [v₃]
    rw [dotProduct_add, dotProduct_smul, hb₁_v₂, h0, smul_zero, add_zero]
  have hu_v₃ : Module.IsUnimodular R v₃ := isUnimodular_pi_iff_dot.mpr ⟨b₁, hb₁_v₃⟩
  have hdisj_C : ∀ k : Fin (m + 1), Δ₂_rest k = 0 ∨ b₁ k = 0 := fun k ↦ by
    by_cases hk : k = i₀ ∨ k = i₂
    · exact Or.inl (by simp [Δ₂_rest, hk])
    · rcases not_or.mp hk with ⟨hk1, hk2⟩
      exact Or.inr (by simp [b₁, e₀, e₂, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2])
  have hstepC := smul_upperCol_disjoint_goodParabolicCoset hn hb₁_v₂ hdisj_C d hu_v₂ hu_v₃ rfl
  have hb₂_v₃ : b₂ ⬝ᵥ v₃ = 1 := by
    have h0 : b₂ ⬝ᵥ (d • ((Δ₂ i₂ - 1) • e₂)) = 0 := by
      rw [dotProduct_smul, dotProduct_smul, dotProduct_single, mul_one, hb₂_0, smul_zero, smul_zero]
    have hsum : b₂ ⬝ᵥ u₂ = b₂ ⬝ᵥ v₃ + b₂ ⬝ᵥ (d • ((Δ₂ i₂ - 1) • e₂)) := by
      rw [← hv₃_u₂, dotProduct_add]
    rw [hb₂_u₂, h0, add_zero] at hsum
    exact hsum.symm
  have hu_u₂ : Module.IsUnimodular R u₂ := isUnimodular_pi_iff_dot.mpr ⟨b₂, hb₂_u₂⟩
  have hdisj_D : ∀ k : Fin (m + 1), ((Δ₂ i₂ - 1) • e₂) k = 0 ∨ b₂ k = 0 := fun k ↦ by
    by_cases hk : k = i₂
    · subst hk
      exact Or.inr hb₂_0
    · exact Or.inl (by simp [e₂, Pi.single_eq_of_ne hk])
  have hstepD := smul_upperCol_disjoint_goodParabolicCoset hn hb₂_v₃ hdisj_D d hu_v₃ hu_u₂ hv₃_u₂
  let colSub (v : Fin (m + 1) → R) : SteinbergGroup.lowerIndexSubgroup (m + 1 + 1) R :=
    ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd v),
      upperCol_mem_lowerSucc v⟩
  have hcol_mul : ∀ x y : Fin (m + 1) → R, colSub (x + y) = colSub x * colSub y :=
    fun x y ↦ Subtype.ext <| by
      change SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (x + y)) =
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd x) *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd y)
      rw [ofAdd_add, map_mul]
  have hΔ₂_smul : colSub Δ₂ • goodParabolicCoset (m + 1) e₀ hu_e₀ d =
      goodParabolicCoset (m + 1) u₂ hu_u₂ d := by
    have hrev : Δ₂ = (Δ₂ i₂ - 1) • e₂ + (Δ₂_rest + (Δ₂ i₀ • e₀ + e₂)) := by
      conv_lhs => rw [hΔ₂_split]
      abel
    rw [hrev, hcol_mul, hcol_mul, hcol_mul, mul_smul, mul_smul, mul_smul,
      hstepA, hstepB, hstepC, hstepD]
  let gTot := gS * g₀
  have hgTot : gTot ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1) R :=
    Subgroup.mul_mem _ hgS hg₀
  let ATot := AS * A₀
  have hATot_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R gTot =
      TauCeti.StableGeneralLinearGroup.of R (m + 1) ATot := by
    dsimp only [gTot, ATot]
    rw [map_mul, hAS_gl, hA₀_gl, ← map_mul]
  have hATot_u : ATot.val *ᵥ u = e₀ := by
    dsimp only [ATot]
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA₀_u, he₀_last, hAS_e₀]
  have hATot_Δ : ATot.val *ᵥ Δ = Δ₂ := by
    dsimp only [ATot, Δ₂, Δ₁]
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  have hATot_u' : ATot.val *ᵥ (u + d • Δ) = u₂ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hATot_u, hATot_Δ]
  let gTotSub : PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1 + 1) R :=
    ⟨gTot, SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ (m + 1)) hgTot⟩
  suffices hsmul_tot : gTotSub • (colSub Δ • goodParabolicCoset (m + 1) u hu d) =
      gTotSub • goodParabolicCoset (m + 1) (u + d • Δ) hu' d from
    MulAction.injective gTotSub hsmul_tot
  have hconj_col : gTotSub * colSub Δ = colSub Δ₂ * gTotSub := Subtype.ext <| by
    change gTot * SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd Δ) =
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd Δ₂) * gTot
    rw [← hATot_Δ, ← conj_upperCol_eq hgTot hATot_gl Δ]
    group
  rw [← mul_smul, hconj_col, mul_smul,
    smul_lower_goodParabolicCoset hn hgTot hATot_gl hu hu_e₀ hATot_u d, hΔ₂_smul,
    smul_lower_goodParabolicCoset hn hgTot hATot_gl hu' hu_u₂ hATot_u' d]

private theorem exists_unimodular_shift_avoiding {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {u : Fin n → R} {d : R}
    (hud : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) u d)) (k : Fin n) :
    ∃ s : Fin n → R, s k = 0 ∧ Module.IsUnimodular R (u + d • s) := by
  classical
  obtain ⟨β, hβ⟩ := isUnimodular_pi_iff_dot.mp hud
  have hrel : (fun j : Fin n ↦ β j.castSucc) ⬝ᵥ u + β (Fin.last n) * d = 1 := by
    rw [← hβ]
    symm
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, dotProduct]
  have hcard_lt1 : ({k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp
    omega
  obtain ⟨p, -, hpk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt1
  have hp_ne_k : p ≠ k := fun h ↦ hpk (by simp [h])
  have hcard_lt2 : ({k, p} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle : ({k, p} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨q, -, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt2
  have hq_ne_k : q ≠ k := fun h ↦ hq_not (by simp [h])
  have hq_ne_p : q ≠ p := fun h ↦ hq_not (by simp [h])
  let rest : Finset (Fin n) := Finset.univ.filter fun j ↦ j ≠ p ∧ j ≠ q
  let I : Ideal R := Ideal.span (u '' (rest : Set (Fin n)))
  let πI : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hsr_quot : Ring.HasStableRange 2 (R ⧸ I) :=
    Ring.HasStableRange.of_surjective πI Ideal.Quotient.mk_surjective
  have hrel_quot : ![πI (β p.castSucc), πI (β q.castSucc)] ⬝ᵥ ![πI (u p), πI (u q)] +
      πI (β (Fin.last n)) * πI d = 1 := by
    have hmap := congrArg πI hrel
    rw [map_add, map_mul, map_one, dotProduct, map_sum] at hmap
    have hsplit : (∑ j : Fin n, πI (β j.castSucc * u j)) =
        πI (β p.castSucc) * πI (u p) + πI (β q.castSucc) * πI (u q) := by
      have hsub : (∑ j : Fin n, πI (β j.castSucc * u j)) =
          ∑ j ∈ ({p, q} : Finset (Fin n)), πI (β j.castSucc * u j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj_rest : j ∈ rest := by
          simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ hj (by simp [h]), fun h ↦ hj (by simp [h])⟩
        have hu_mem : u j ∈ I := Ideal.subset_span ⟨j, hj_rest, rfl⟩
        have h0 : πI (u j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu_mem
        rw [map_mul, h0, mul_zero]
      rw [hsub, Finset.sum_pair hq_ne_p.symm, map_mul, map_mul]
    rw [hsplit] at hmap
    simpa [dotProduct, Fin.sum_univ_two] using hmap
  obtain ⟨yQ, wQ, hywQ⟩ := hsr_quot.exists_unimodular_add_mul _ _ _ _ hrel_quot
  obtain ⟨yp, hyp⟩ := Ideal.Quotient.mk_surjective (yQ 0)
  obtain ⟨yq, hyq⟩ := Ideal.Quotient.mk_surjective (yQ 1)
  obtain ⟨wp, hwp⟩ := Ideal.Quotient.mk_surjective (wQ 0)
  obtain ⟨wq, hwq⟩ := Ideal.Quotient.mk_surjective (wQ 1)
  let s : Fin n → R := yp • Pi.single p 1 + yq • Pi.single q 1
  have hsk : s k = 0 := by
    simp [s, Pi.single_eq_of_ne hp_ne_k.symm, Pi.single_eq_of_ne hq_ne_k.symm]
  refine ⟨s, hsk, ?_⟩
  have hmem_I : 1 - (wp * (u + d • s) p + wq * (u + d • s) q) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hsp : (u + d • s) p = u p + yp * d := by
      simp only [s, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hq_ne_p.symm, smul_eq_mul]
      ring
    have hsq : (u + d • s) q = u q + yq * d := by
      simp only [s, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hq_ne_p, smul_eq_mul]
      ring
    rw [hsp, hsq, map_sub, map_one, map_add, map_mul, map_mul, map_add, map_add, map_mul, map_mul]
    change 1 - (πI wp * (πI (u p) + πI yp * πI d) + πI wq * (πI (u q) + πI yq * πI d)) = 0
    rw [hyp, hyq, hwp, hwq]
    have hyw2 : wQ 0 * (πI (u p) + yQ 0 * πI d) + wQ 1 * (πI (u q) + yQ 1 * πI d) = 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hywQ
    rw [hyw2, sub_self]
  let J : Ideal R := Ideal.span (Set.range (u + d • s))
  have hI_le_J : I ≤ J := Ideal.span_le.mpr <| by
    rintro _ ⟨j, hj_rest, rfl⟩
    have hj_pq : j ≠ p ∧ j ≠ q := (Finset.mem_filter.mp hj_rest).2
    have hsj : s j = 0 := by
      simp [s, Pi.single_eq_of_ne hj_pq.1, Pi.single_eq_of_ne hj_pq.2]
    have huj : u j = (u + d • s) j := by simp [hsj]
    rw [huj]
    exact Ideal.subset_span ⟨j, rfl⟩
  have h1_mem_J : (1 : R) ∈ J := by
    have hsub_J : 1 - (wp * (u + d • s) p + wq * (u + d • s) q) ∈ J := hI_le_J hmem_I
    have hp_J : wp * (u + d • s) p ∈ J := Ideal.mul_mem_left J wp (Ideal.subset_span ⟨p, rfl⟩)
    have hq_J : wq * (u + d • s) q ∈ J := Ideal.mul_mem_left J wq (Ideal.subset_span ⟨q, rfl⟩)
    have hsum_J := J.add_mem hsub_J (J.add_mem hp_J hq_J)
    simpa using hsum_J
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1_mem_J
  refine isUnimodular_pi_iff_dot.mpr ⟨fun j ↦ c j, ?_⟩
  rw [← hc, Finsupp.sum, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ c.support) fun j _ hj ↦ ?_).symm.trans ?_
  · rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul]

private def unimodParabolicCoset {n : ℕ} {R : Type} [CommRing R] [Ring.HasStableRange 2 R]
    (hn : 3 ≤ n) (u : Fin n → R) (d : R)
    (hud : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) u d)) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R ⧸
      (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R).subgroupOf
        (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) :=
  let s := (exists_unimodular_shift_avoiding hn hud ⟨0, by omega⟩).choose
  let hs := (exists_unimodular_shift_avoiding hn hud ⟨0, by omega⟩).choose_spec.2
  (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
      upperCol_mem_lowerSucc (-s)⟩ :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
    goodParabolicCoset n (u + d • s) hs d

private theorem unimodParabolicCoset_eq_of_shift {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {u s : Fin n → R} {d : R}
    (hud : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) u d))
    (hs : Module.IsUnimodular R (u + d • s)) :
    unimodParabolicCoset hn u d hud =
      (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
          upperCol_mem_lowerSucc (-s)⟩ :
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
        goodParabolicCoset n (u + d • s) hs d := by
  dsimp only [unimodParabolicCoset]
  let s₀ := (exists_unimodular_shift_avoiding hn hud ⟨0, by omega⟩).choose
  let hs₀ := (exists_unimodular_shift_avoiding hn hud ⟨0, by omega⟩).choose_spec.2
  have heq_vec : (u + d • s₀) + d • (s - s₀) = u + d • s := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hs_diff : Module.IsUnimodular R ((u + d • s₀) + d • (s - s₀)) := heq_vec.symm ▸ hs
  have hshift := smul_shift_goodParabolicCoset hn hs₀ hs_diff
  have hmul : (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
        upperCol_mem_lowerSucc (-s)⟩ : SteinbergGroup.lowerIndexSubgroup (n + 1) R) *
      ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (s - s₀)),
        upperCol_mem_lowerSucc (s - s₀)⟩ =
      ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s₀)),
        upperCol_mem_lowerSucc (-s₀)⟩ := Subtype.ext <| by
    change PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) *
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (s - s₀)) = _
    rw [← map_mul, ← ofAdd_add]
    congr 2
    abel
  rw [← hmul, mul_smul, hshift, goodParabolicCoset_congr heq_vec hs_diff hs d]

private theorem isUnimodular_snoc_castSucc {n : ℕ} {R : Type} [CommRing R]
    {v : Fin (n + 1) → R} (hv : Module.IsUnimodular R v) :
    Module.IsUnimodular R
      (Fin.snoc (α := fun _ ↦ R) (fun i ↦ v i.castSucc) (v (Fin.last n))) := by
  have heq : Fin.snoc (α := fun _ ↦ R) (fun i ↦ v i.castSucc) (v (Fin.last n)) = v :=
    Fin.snoc_init_self v
  exact heq.symm ▸ hv

private theorem smul_gen_unimodParabolicCoset {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {p q : Fin (n + 1)} (hpq : p ≠ q) (r : R)
    {v v' : Fin (n + 1) → R} (hv : Module.IsUnimodular R v) (hv' : Module.IsUnimodular R v')
    (hv'_eq : (TauCeti.transvectionUnit hpq r).val *ᵥ v = v') :
    (⟨PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r,
        PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup p.isLt q.isLt
          (Fin.val_injective.ne hpq) r⟩ :
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
      unimodParabolicCoset hn (fun i ↦ v i.castSucc) (v (Fin.last n))
        (isUnimodular_snoc_castSucc hv) =
      unimodParabolicCoset hn (fun i ↦ v' i.castSucc) (v' (Fin.last n))
        (isUnimodular_snoc_castSucc hv') := by
  let u : Fin n → R := fun i ↦ v i.castSucc
  let d : R := v (Fin.last n)
  have hud : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) u d) :=
    isUnimodular_snoc_castSucc hv
  let u' : Fin n → R := fun i ↦ v' i.castSucc
  let d' : R := v' (Fin.last n)
  have hud' : Module.IsUnimodular R (Fin.snoc (α := fun _ ↦ R) u' d') :=
    isUnimodular_snoc_castSucc hv'
  have hv'_apply : ∀ x : Fin (n + 1), v' x = v x + if x = p then r * v q else 0 := fun x ↦ by
    rw [← hv'_eq, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
    · by_cases hxp : x = p
      · subst hxp
        simp
      · simp [hxp, Ne.symm hxp]
    · exact fun j _ hj ↦ by simp [hj.symm]
    · exact fun hq ↦ absurd (Finset.mem_univ _) hq
  by_cases hp : p = Fin.last n
  · subst hp
    have hq_ne : q ≠ Fin.last n := hpq.symm
    obtain ⟨q₀, rfl⟩ : ∃ q₀ : Fin n, q₀.castSucc = q :=
      ⟨⟨q.val, Nat.lt_of_le_of_ne (Fin.le_last q) (Fin.val_injective.ne hq_ne)⟩, Fin.ext rfl⟩
    have hu'_eq : u' = u := funext fun i ↦ by
      change v' i.castSucc = v i.castSucc
      rw [hv'_apply]
      simp [Fin.castSucc_ne_last i]
    have hd'_eq : d' = d + r * u q₀ := by
      change v' (Fin.last n) = d + r * u q₀
      rw [hv'_apply]
      simp [d, u]
    obtain ⟨s, hsq₀, hs⟩ := exists_unimodular_shift_avoiding hn hud q₀
    rw [unimodParabolicCoset_eq_of_shift hn hud hs]
    let u₁ : Fin n → R := u + d • s
    have hu₁_q₀ : u₁ q₀ = u q₀ := by simp [u₁, hsq₀]
    let w_single : Fin n → R := r • Pi.single q₀ (1 : R)
    have hdisj_sr : ∀ j : Fin n, (-s) j = 0 ∨ w_single j = 0 := fun j ↦ by
      by_cases hj : j = q₀
      · subst hj
        exact Or.inl (by simp [hsq₀])
      · exact Or.inr (by simp [w_single, Pi.single_eq_of_ne hj])
    obtain ⟨gS, hgS, hmatS, heqS⟩ := upperCol_mul_lowerRow_of_disjoint (-s) w_single hdisj_sr
    obtain ⟨AS, -, hAS⟩ := exists_elemGL_of_mem_lowerIndex hgS
    have hAS_mat : AS.val = 1 + Matrix.vecMulVec (-s) w_single := hmatS AS hAS
    have hws_dot : w_single ⬝ᵥ (-s) = 0 := by simp [w_single, hsq₀]
    have hAS_inv : (AS⁻¹).val = 1 - Matrix.vecMulVec (-s) w_single := by
      have hmul : AS.val * (1 - Matrix.vecMulVec (-s) w_single) = 1 := by
        rw [hAS_mat, mul_sub, mul_one, add_mul, one_mul,
          vecMulVec_mul_zero (-s) (-s) w_single hws_dot, add_zero, add_sub_cancel_right]
      calc (AS⁻¹).val = (AS⁻¹).val * (AS.val * (1 - Matrix.vecMulVec (-s) w_single)) := by
            rw [hmul, Matrix.mul_one]
        _ = ((AS⁻¹).val * AS.val) * (1 - Matrix.vecMulVec (-s) w_single) := by
            rw [Matrix.mul_assoc]
        _ = 1 - Matrix.vecMulVec (-s) w_single := by rw [Units.inv_mul, Matrix.one_mul]
    have hAS_fix_s : (AS⁻¹).val *ᵥ (-s) = -s := by
      rw [hAS_inv]
      ext i
      rw [Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin n, (1 - Matrix.vecMulVec (-s) w_single) i j * (-s) j) =
          (-s) i - (-s) i * (w_single ⬝ᵥ (-s)) := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, sub_mul,
          Finset.sum_sub_distrib, dotProduct]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · exact fun j _ hj ↦ by simp [hj.symm]
          · exact fun hi ↦ absurd (Finset.mem_univ _) hi
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, hws_dot, mul_zero, sub_zero]
    have hAS_u₁ : (AS⁻¹).val *ᵥ u₁ = u' + d' • s := by
      rw [hAS_inv, hu'_eq, hd'_eq]
      ext i
      rw [Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin n, (1 - Matrix.vecMulVec (-s) w_single) i j * u₁ j) =
          u₁ i - (-s) i * (w_single ⬝ᵥ u₁) := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, sub_mul,
          Finset.sum_sub_distrib, dotProduct]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · exact fun j _ hj ↦ by simp [hj.symm]
          · exact fun hi ↦ absurd (Finset.mem_univ _) hi
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hwu₁ : w_single ⬝ᵥ u₁ = r * u q₀ := by simp [w_single, hu₁_q₀]
      rw [hsum, hwu₁]
      simp only [u₁, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hs' : Module.IsUnimodular R (u' + d' • s) := by
      obtain ⟨b, hb⟩ := isUnimodular_pi_iff_dot.mp hs
      refine isUnimodular_pi_iff_dot.mpr ⟨Matrix.vecMul b AS.val, ?_⟩
      rw [← hAS_u₁, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec, hb]
    have hgen_row : IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r =
        SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) := by
      have h1 : w_single = Pi.single q₀ r := by
        ext j
        by_cases hj : j = q₀
        · subst hj
          simp [w_single]
        · simp [w_single, Pi.single_eq_of_ne hj]
      rw [h1, lowerRowHom_single]
    have hgS_inv_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R gS⁻¹ =
        TauCeti.StableGeneralLinearGroup.of R n AS⁻¹ := by
      rw [map_inv, hAS, ← map_inv]
    have hgS_comm_s : gS⁻¹ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) =
        SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) * gS⁻¹ := by
      have hc := conj_upperCol_eq (Subgroup.inv_mem _ hgS) hgS_inv_gl (-s)
      rw [hAS_fix_s] at hc
      calc gS⁻¹ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s))
          = (gS⁻¹ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) *
              (gS⁻¹)⁻¹) * gS⁻¹ := by group
        _ = SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) * gS⁻¹ := by
            rw [hc]
    have hrew_prod : (⟨IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r,
          SteinbergGroup.gen_mem_lowerIndexSubgroup (Fin.last n).isLt q₀.castSucc.isLt
            (Fin.val_injective.ne hpq) r⟩ :
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) *
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
          upperCol_mem_lowerSucc (-s)⟩ =
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
          upperCol_mem_lowerSucc (-s)⟩ *
        ⟨gS⁻¹, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n)
          (Subgroup.inv_mem _ hgS)⟩ *
        ⟨PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single),
          lowerRow_mem_lowerSucc w_single⟩ := Subtype.ext <| by
      change PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) =
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) * gS⁻¹ *
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single)
      rw [hgen_row, ← hgS_comm_s]
      calc PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) *
            PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s))
          = gS⁻¹ * (gS * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) *
              SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s))) := by group
        _ = gS⁻¹ * (SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) *
              SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single)) := by
            rw [← heqS]
        _ = gS⁻¹ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) *
              SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) := by group
    have hrow_good : (⟨SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single),
          lowerRow_mem_lowerSucc w_single⟩ :
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
        goodParabolicCoset n u₁ hs d = goodParabolicCoset n u₁ hs d' := by
      let b₁ := (isUnimodular_pi_iff_dot.mp hs).choose
      have hb₁ : b₁ ⬝ᵥ u₁ = 1 := (isUnimodular_pi_iff_dot.mp hs).choose_spec
      rw [goodParabolicCoset_def]
      have hsmul_rc : (⟨SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single),
            lowerRow_mem_lowerSucc w_single⟩ :
            PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
          rawParabolicCoset n ((d - 1) • b₁) u₁ =
          rawParabolicCoset n (w_single + (d - 1) • b₁) u₁ := by
        change QuotientGroup.mk
            (⟨SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) *
              (SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd ((d - 1) • b₁)) *
                SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u₁)), _⟩ :
              PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) =
          QuotientGroup.mk _
        refine congrArg QuotientGroup.mk (Subtype.ext ?_)
        change SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w_single) *
          (SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd ((d - 1) • b₁)) * _) = _
        rw [← mul_assoc, ← map_mul, ← ofAdd_add]
      rw [hsmul_rc]
      refine rawParabolicCoset_eq_good hn hs ?_
      change (w_single + (d - 1) • b₁) ⬝ᵥ u₁ = d' - 1
      have hwu₁ : w_single ⬝ᵥ u₁ = r * u q₀ := by simp [w_single, hu₁_q₀]
      rw [add_dotProduct, hwu₁, smul_dotProduct, hb₁, smul_eq_mul, mul_one, hd'_eq]
      ring
    rw [← mul_smul, hrew_prod, mul_smul, mul_smul, hrow_good,
      smul_lower_goodParabolicCoset hn (Subgroup.inv_mem _ hgS) hgS_inv_gl hs hs' hAS_u₁ d',
      unimodParabolicCoset_eq_of_shift hn hud' hs']
  · obtain ⟨p₀, rfl⟩ : ∃ p₀ : Fin n, p₀.castSucc = p :=
      ⟨⟨p.val, Nat.lt_of_le_of_ne (Fin.le_last p) (Fin.val_injective.ne hp)⟩, Fin.ext rfl⟩
    by_cases hq : q = Fin.last n
    · subst hq
      have hu'_eq : u' = u + d • (r • Pi.single p₀ (1 : R)) := funext fun i ↦ by
        change v' i.castSucc = u i + d * (r * (Pi.single p₀ (1 : R) : Fin n → R) i)
        rw [hv'_apply]
        by_cases hip : i = p₀
        · subst hip
          simp [d]
          ring
        · simp [hip, u]
      have hd'_eq : d' = d := by
        change v' (Fin.last n) = d
        rw [hv'_apply]
        simp [(Fin.castSucc_ne_last p₀).symm, d]
      obtain ⟨s, -, hs⟩ := exists_unimodular_shift_avoiding hn hud p₀
      let s' : Fin n → R := s - r • Pi.single p₀ (1 : R)
      have hvec_eq : u' + d' • s' = u + d • s := by
        rw [hu'_eq, hd'_eq]
        ext i
        simp only [s', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have hs' : Module.IsUnimodular R (u' + d' • s') := hvec_eq.symm ▸ hs
      rw [unimodParabolicCoset_eq_of_shift hn hud hs, unimodParabolicCoset_eq_of_shift hn hud' hs']
      have hmul_col : (⟨IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r,
            SteinbergGroup.gen_mem_lowerIndexSubgroup p₀.castSucc.isLt (Fin.last n).isLt
              (Fin.val_injective.ne hpq) r⟩ :
            PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) *
          ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
            upperCol_mem_lowerSucc (-s)⟩ =
          ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s')),
            upperCol_mem_lowerSucc (-s')⟩ := Subtype.ext <| by
        change PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) = _
        have hgen_col : IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r =
            PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
              (Multiplicative.ofAdd (r • Pi.single p₀ (1 : R))) := by
          have h1 : r • Pi.single p₀ (1 : R) = Pi.single p₀ r := by
            ext i
            by_cases hi : i = p₀
            · subst hi
              simp
            · simp [Pi.single_eq_of_ne hi]
          rw [h1, upperColHom_single]
        rw [hgen_col, ← map_mul, ← ofAdd_add]
        congr 2
        ext i
        simp only [s', Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
        ring
      rw [← mul_smul, hmul_col]
      congr 1
      exact (goodParabolicCoset_congr hvec_eq.symm hs hs' d).trans
        (congrArg (goodParabolicCoset n (u' + d' • s') hs') hd'_eq.symm)
    · obtain ⟨q₀, rfl⟩ : ∃ q₀ : Fin n, q₀.castSucc = q :=
        ⟨⟨q.val, Nat.lt_of_le_of_ne (Fin.le_last q) (Fin.val_injective.ne hq)⟩, Fin.ext rfl⟩
      have hp₀q₀ : p₀ ≠ q₀ := fun h ↦ hpq (congrArg Fin.castSucc h)
      let g₀ := PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen (Fin.val_injective.ne hp₀q₀) r
      have hg₀ : g₀ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R :=
        PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup p₀.isLt q₀.isLt
          (Fin.val_injective.ne hp₀q₀) r
      let A₀ : GL (Fin n) R := TauCeti.transvectionUnit hp₀q₀ r
      have hg₀_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g₀ =
          TauCeti.StableGeneralLinearGroup.of R n A₀ :=
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt p₀.isLt q₀.isLt
          (Fin.val_injective.ne hp₀q₀) r
      have hu'_eq : u' = A₀.val *ᵥ u := funext fun i ↦ by
        change v' i.castSucc = (A₀.val *ᵥ u) i
        rw [hv'_apply]
        dsimp only [A₀]
        rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
          Pi.add_apply]
        congr 1
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q₀]
        · by_cases hip : i = p₀
          · subst hip
            simp [u]
          · simp [hip, Ne.symm hip]
        · exact fun j _ hj ↦ by simp [hj.symm]
        · exact fun hq ↦ absurd (Finset.mem_univ _) hq
      have hd'_eq : d' = d := by
        change v' (Fin.last n) = d
        rw [hv'_apply]
        simp [(Fin.castSucc_ne_last p₀).symm, d]
      obtain ⟨s, -, hs⟩ := exists_unimodular_shift_avoiding hn hud p₀
      let s' : Fin n → R := A₀.val *ᵥ s
      have hvec_act : A₀.val *ᵥ (u + d • s) = u' + d' • s' := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu'_eq, hd'_eq]
      have hs' : Module.IsUnimodular R (u' + d' • s') := by
        obtain ⟨b, hb⟩ := isUnimodular_pi_iff_dot.mp hs
        refine isUnimodular_pi_iff_dot.mpr ⟨Matrix.vecMul b (A₀⁻¹).val, ?_⟩
        rw [← hvec_act, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.inv_mul,
          Matrix.one_mulVec, hb]
      rw [unimodParabolicCoset_eq_of_shift hn hud hs, unimodParabolicCoset_eq_of_shift hn hud' hs']
      have hconj_s : (⟨IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r,
            SteinbergGroup.gen_mem_lowerIndexSubgroup p₀.castSucc.isLt q₀.castSucc.isLt
              (Fin.val_injective.ne hpq) r⟩ :
            PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) *
          ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)),
            upperCol_mem_lowerSucc (-s)⟩ =
          ⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s')),
            upperCol_mem_lowerSucc (-s')⟩ *
          ⟨g₀, SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg₀⟩ :=
        Subtype.ext <| by
          change g₀ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) =
            SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s')) * g₀
          have hc := conj_upperCol_eq hg₀ hg₀_gl (-s)
          have hns : A₀.val *ᵥ (-s) = -s' := Matrix.mulVec_neg s A₀.val
          rw [hns] at hc
          calc g₀ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s))
              = (g₀ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s)) * g₀⁻¹) *
                  g₀ := by group
            _ = SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-s')) * g₀ := by
                rw [hc]
      rw [← mul_smul, hconj_s, mul_smul,
        smul_lower_goodParabolicCoset hn hg₀ hg₀_gl hs hs' hvec_act d]
      congr 1
      exact congrArg (goodParabolicCoset n (u' + d' • s') hs') hd'_eq.symm

/-- **Vaserstein Kernel Descent Step**: over `[Ring.HasStableRange 2 R]` with `3 ≤ n`,
`lowerIndexSubgroup (n + 1) R ⊓ ker(toStableGL R) ≤ lowerIndexSubgroup n R`
(`\label{thm:vas-sk2-vaserstein}`). -/
theorem lowerIndex_succ_inf_ker_le {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R ⊓
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker ≤
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R := by
  let S_sub := PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R
  let Q_sup := PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R
  let Q_sub : Subgroup S_sub := Q_sup.subgroupOf S_sub
  let USet := {v : Fin (n + 1) → R // Module.IsUnimodular R v}
  let φ_coset : USet → S_sub ⧸ Q_sub := fun ⟨v, hv⟩ ↦
    unimodParabolicCoset hn (fun i ↦ v i.castSucc) (v (Fin.last n))
      (isUnimodular_snoc_castSucc hv)
  let projGL : S_sub →* GL (Fin (n + 1)) R :=
    { toFun := fun x ↦ (exists_elemGL_of_mem_lowerIndex x.2).choose
      map_one' := TauCeti.StableGeneralLinearGroup.of_injective (n + 1) <| by
        rw [(exists_elemGL_of_mem_lowerIndex (1 : S_sub).2).choose_spec.2.symm]
        simp
      map_mul' := fun x y ↦ TauCeti.StableGeneralLinearGroup.of_injective (n + 1) <| by
        have hxy := (exists_elemGL_of_mem_lowerIndex (x * y).2).choose_spec.2.symm
        have hx := (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.2
        have hy := (exists_elemGL_of_mem_lowerIndex y.2).choose_spec.2
        exact hxy.trans (((map_mul (SteinbergGroup.toStableGL R) x.1 y.1).trans
          (congrArg₂ (· * ·) hx hy)).trans (map_mul _ _ _).symm) }
  have hprojGL_spec : ∀ x : S_sub,
      TauCeti.StableGeneralLinearGroup.of R (n + 1) (projGL x) =
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R x.1 :=
    fun x ↦ (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.2.symm
  let actU : S_sub → USet → USet := fun x ⟨v, hv⟩ ↦
    ⟨(projGL x).val *ᵥ v, by
      obtain ⟨b, hb⟩ := isUnimodular_pi_iff_dot.mp hv
      exact isUnimodular_pi_iff_dot.mpr
        ⟨Matrix.vecMul b ((projGL x)⁻¹).val, by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.inv_mul,
            Matrix.one_mulVec, hb]⟩⟩
  have hact_mul : ∀ (x y : S_sub) (u : USet), actU (x * y) u = actU x (actU y u) :=
    fun x y ⟨v, _⟩ ↦ Subtype.ext <| by
      change (projGL (x * y)).val *ᵥ v = (projGL x).val *ᵥ ((projGL y).val *ᵥ v)
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hact_one : ∀ u : USet, actU 1 u = u := fun ⟨v, _⟩ ↦ Subtype.ext <| by
    change (projGL 1).val *ᵥ v = v
    rw [map_one, Units.val_one, Matrix.one_mulVec]
  let H_eqv : Subgroup S_sub :=
    { carrier := {x : S_sub | ∀ u : USet, x • φ_coset u = φ_coset (actU x u)}
      one_mem' := fun u ↦ by rw [one_smul, hact_one]
      mul_mem' := fun {x y} hx hy u ↦ by rw [mul_smul, hy u, hx (actU y u), ← hact_mul]
      inv_mem' := fun {x} hx u ↦ by
        have h := hx (actU x⁻¹ u)
        rw [← hact_mul, mul_inv_cancel, hact_one] at h
        exact inv_smul_eq_iff.mpr h.symm }
  have hH_top : H_eqv = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_cl : x.1 ∈ (H_eqv.map S_sub.subtype) := by
      have hx2 : x.1 ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R := x.2
      rw [PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_def] at hx2
      refine (Subgroup.closure_le _).mpr ?_ hx2
      rintro _ ⟨p, q, hpq, r, rfl⟩
      let gSub : S_sub := ⟨IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) r,
        PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup p.isLt q.isLt
          (Fin.val_injective.ne hpq) r⟩
      have hproj_gen : projGL gSub = TauCeti.transvectionUnit hpq r :=
        TauCeti.StableGeneralLinearGroup.of_injective (n + 1)
          ((hprojGL_spec gSub).trans
            (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt p.isLt q.isLt
              (Fin.val_injective.ne hpq) r))
      refine ⟨gSub, fun ⟨v, hv⟩ ↦ ?_, rfl⟩
      exact smul_gen_unimodParabolicCoset hn hpq r hv (actU gSub ⟨v, hv⟩).2
        (by rw [← hproj_gen])
    rcases hx_cl with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  rintro z ⟨hz_S, hz_ker⟩
  have hz_one : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R z = 1 := hz_ker
  let zSub : S_sub := ⟨z, hz_S⟩
  have hproj_z : projGL zSub = 1 :=
    TauCeti.StableGeneralLinearGroup.of_injective (n + 1)
      ((hprojGL_spec zSub).trans (hz_one.trans (map_one _).symm))
  let u_last : USet := ⟨lastBasisVec n R,
    isUnimodular_pi_iff_dot.mpr ⟨lastBasisVec n R, by
      rw [lastBasisVec_eq_single]
      simp⟩⟩
  have hfix_u : actU zSub u_last = u_last := Subtype.ext <| by
    change (projGL zSub).val *ᵥ lastBasisVec n R = lastBasisVec n R
    rw [hproj_z, Units.val_one, Matrix.one_mulVec]
  have hφ_last : φ_coset u_last = QuotientGroup.mk (1 : S_sub) := by
    let e₀ : Fin n → R := Pi.single ⟨0, by omega⟩ 1
    have hinit : (fun i : Fin n ↦ lastBasisVec n R i.castSucc) = 0 :=
      funext fun i ↦ by
        rw [lastBasisVec_eq_single]
        simp [Fin.castSucc_ne_last i]
    have hlast1 : lastBasisVec n R (Fin.last n) = 1 := by
      rw [lastBasisVec_eq_single]
      simp
    have hud_last : Module.IsUnimodular R
        (Fin.snoc (α := fun _ ↦ R) (fun i : Fin n ↦ lastBasisVec n R i.castSucc)
          (lastBasisVec n R (Fin.last n))) :=
      isUnimodular_snoc_castSucc u_last.2
    have hs_e₀ : Module.IsUnimodular R
        ((fun i : Fin n ↦ lastBasisVec n R i.castSucc) +
          (lastBasisVec n R (Fin.last n)) • e₀) := by
      rw [hinit, hlast1, zero_add, one_smul]
      exact isUnimodular_pi_iff_dot.mpr ⟨e₀, dot_single_self _⟩
    dsimp only [φ_coset, u_last]
    rw [unimodParabolicCoset_eq_of_shift hn hud_last hs_e₀]
    have hrc : rawParabolicCoset n 0
        ((fun i : Fin n ↦ lastBasisVec n R i.castSucc) +
          (lastBasisVec n R (Fin.last n)) • e₀) =
        goodParabolicCoset n _ hs_e₀ (lastBasisVec n R (Fin.last n)) :=
      rawParabolicCoset_eq_good hn hs_e₀ (by rw [hlast1, sub_self, zero_dotProduct])
    rw [← hrc]
    change QuotientGroup.mk
        (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-e₀)) *
          (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd 0) *
            PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
              (Multiplicative.ofAdd ((fun i : Fin n ↦ lastBasisVec n R i.castSucc) +
                (lastBasisVec n R (Fin.last n)) • e₀))), _⟩ : S_sub) =
      QuotientGroup.mk (1 : S_sub)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (-e₀)) *
        (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd 0) *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
            (Multiplicative.ofAdd ((fun i : Fin n ↦ lastBasisVec n R i.castSucc) +
              (lastBasisVec n R (Fin.last n)) • e₀))))⁻¹ * 1 ∈ Q_sup
    rw [hinit, hlast1, zero_add, one_smul, ofAdd_zero, map_one, one_mul, ← map_mul, ← ofAdd_add]
    have h0 : -e₀ + e₀ = 0 := neg_add_cancel e₀
    rw [h0, ofAdd_zero, map_one, inv_one, one_mul]
    exact Q_sup.one_mem
  have heqv_z : zSub • φ_coset u_last = φ_coset (actU zSub u_last) :=
    (hH_top ▸ Subgroup.mem_top zSub) u_last
  rw [hfix_u, hφ_last] at heqv_z
  have hz_Q : z ∈ Q_sup := by
    have hmk : QuotientGroup.mk (s := Q_sub) (zSub * 1) = QuotientGroup.mk (s := Q_sub) 1 :=
      heqv_z
    rw [mul_one, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hmk
    have hz_inv : z⁻¹ ∈ Q_sup := by simpa using hmk
    simpa using Q_sup.inv_mem hz_inv
  exact sup_lowerIndex_lowerRow_inf_ker_le ⟨hz_Q, hz_ker⟩

/-- **Vaserstein `sr(R) ≤ 2` Surjective `K₂` Stability
(`surjective_unstableK2_of_hasStableRange_two`)**: over any commutative ring `R` satisfying
`Ring.HasStableRange 2 R` and for every matrix rank `3 ≤ N`, the canonical stabilization
homomorphism `AlgebraicKTheory.stabilizeUnstableK2 N R : UnstableK2 N R →*
PaperLib.Algebra.KTheory.AlgebraicK2 R`
is surjective (`\label{thm:vas-sk2-vaserstein}`). -/
theorem surjective_unstableK2_of_hasStableRange_two (N : ℕ) (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (hN : 3 ≤ N) :
    Function.Surjective (AlgebraicKTheory.stabilizeUnstableK2 N R) := by
  intro z
  obtain ⟨M, hNM, hzM⟩ := SteinbergGroup.exists_gt_mem_lowerIndexSubgroup z.1 N
  have hdesc : ∀ d : ℕ, z.1 ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (N + d) R →
      z.1 ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro hzd
      exact ih (lowerIndex_succ_inf_ker_le (by omega : 3 ≤ N + d) ⟨hzd, z.2⟩)
  have hzN : z.1 ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R :=
    hdesc (M - N) (by rwa [Nat.add_sub_of_le hNM.le])
  rw [← range_ofUnstable_eq_lowerIndex N R] at hzN
  rcases hzN with ⟨y, hy⟩
  have hy_ker : y ∈ (AlgebraicKTheory.toElementary N R).ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    apply TauCeti.StableGeneralLinearGroup.of_injective N
    have hcomm : (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).comp
        (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R N) =
        ((TauCeti.StableGeneralLinearGroup.of R N).comp
          (TauCeti.elementarySubgroup (Fin N) R).subtype).comp
          (AlgebraicKTheory.toElementary N R) := by
      ext i j hij r
      simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_gen,
        Subgroup.coe_subtype, AlgebraicKTheory.toElementary_gen]
      exact SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r
    have hval := (DFunLike.congr_fun hcomm y).symm
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hval
    have hz1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R z.1 = 1 := z.2
    rw [hval, hy, hz1, Subgroup.coe_one, map_one]
  exact ⟨⟨y, hy_ker⟩,
    Subtype.ext ((AlgebraicKTheory.coe_stabilizeUnstableK2 R ⟨y, hy_ker⟩).trans hy)⟩

/-- Number-field specialization: for every number field `F₀` and every `3 ≤ N`,
`AlgebraicKTheory.stabilizeUnstableK2 N (𝓞 F₀)` is surjective (`\label{thm:vas-sk2-vaserstein}`). -/
theorem surjective_unstableK2_ringOfIntegers (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 3 ≤ N) :
    Function.Surjective (AlgebraicKTheory.stabilizeUnstableK2 N (𝓞 F₀)) := by
  have _ : Ring.HasStableRange 2 (𝓞 F₀) := hasStableRange_two_of_isDedekindDomain (𝓞 F₀)
  exact surjective_unstableK2_of_hasStableRange_two N (𝓞 F₀) hN

/-! ### 2. Surjective `H₂` Hopf Transgression onto `AlgebraicK2` -/

private theorem toGL_toGLKerEquiv_symm {N : ℕ} {R : Type} [CommRing R]
    (A : GL (Fin N) R) (hd : A ∈ Matrix.GeneralLinearGroup.det.ker) :
    (Matrix.SpecialLinearGroup.toGLKerEquiv.symm ⟨A, hd⟩).toGL = A :=
  congrArg Subtype.val (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply ⟨A, hd⟩)

/-- Canonical evaluation homomorphism `lowerIndexSubgroup N R →* slElementarySubgroup N R`
(`\label{def:vas-sk2-transgression}`). -/
@[expose] def lowerIndexToSLElementary (N : ℕ) (R : Type) [CommRing R] :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R →* slElementarySubgroup N R where
  toFun x :=
    ⟨Matrix.SpecialLinearGroup.toGLKerEquiv.symm
        ⟨(exists_elemGL_of_mem_lowerIndex x.2).choose,
          (TauCeti.elementarySubgroup_le_iff.mpr
            fun _ _ _ _ ↦ MonoidHom.mem_ker.mpr (by simp))
            (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.1⟩,
      by
        rw [mem_slElementarySubgroup_iff_toGL, toGL_toGLKerEquiv_symm]
        exact (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.1⟩
  map_one' := Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
    (TauCeti.StableGeneralLinearGroup.of_injective N <| by
      rw [toGL_toGLKerEquiv_symm]
      have h1 := (exists_elemGL_of_mem_lowerIndex
        (1 : PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R).2).choose_spec.2.symm
      exact h1.trans (by simp)))
  map_mul' x y := Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
    (TauCeti.StableGeneralLinearGroup.of_injective N <| by
      rw [Subgroup.coe_mul (H := slElementarySubgroup N R), map_mul, map_mul,
        toGL_toGLKerEquiv_symm, toGL_toGLKerEquiv_symm, toGL_toGLKerEquiv_symm]
      have hxy := (exists_elemGL_of_mem_lowerIndex (x * y).2).choose_spec.2.symm
      have hx := (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.2
      have hy := (exists_elemGL_of_mem_lowerIndex y.2).choose_spec.2
      exact hxy.trans ((map_mul (SteinbergGroup.toStableGL R) x.1 y.1).trans
        (congrArg₂ (· * ·) hx hy))))

private theorem of_toGL_lowerIndexToSLElementary {N : ℕ} {R : Type} [CommRing R]
    (x : PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R) :
    TauCeti.StableGeneralLinearGroup.of R N (lowerIndexToSLElementary N R x).1.toGL =
      PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R x.1 := by
  change TauCeti.StableGeneralLinearGroup.of R N
      (Matrix.SpecialLinearGroup.toGLKerEquiv.symm
        ⟨(exists_elemGL_of_mem_lowerIndex x.2).choose, _⟩).toGL = _
  rw [toGL_toGLKerEquiv_symm]
  exact (exists_elemGL_of_mem_lowerIndex x.2).choose_spec.2.symm

/-- Surjectivity, centrality, and perfection of `lowerIndexToSLElementary N R` for `3 ≤ N`
(`\label{thm:vas-sk2-transgression}`). -/
theorem lowerIndexToSLElementary_central_perfect (N : ℕ) (R : Type) [CommRing R] (hN : 3 ≤ N) :
    Function.Surjective (lowerIndexToSLElementary N R) ∧
      (lowerIndexToSLElementary N R).ker ≤
        Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R) ∧
      commutator (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hA : s.toGL ∈ TauCeti.elementarySubgroup (Fin N) R :=
      mem_slElementarySubgroup_iff_toGL.mp hs
    obtain ⟨g, hg, hg_gl⟩ := exists_lowerIndex_of_elemGL hA
    refine ⟨⟨g, hg⟩, Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective ?_)⟩
    exact TauCeti.StableGeneralLinearGroup.of_injective N
      ((of_toGL_lowerIndexToSLElementary ⟨g, hg⟩).trans hg_gl)
  · intro z hz
    have hker_st : z.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker := by
      rw [MonoidHom.mem_ker, ← of_toGL_lowerIndexToSLElementary z, MonoidHom.mem_ker.mp hz,
        Subgroup.coe_one, map_one, map_one]
    have hcent : z.1 ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
      rwa [← PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center R]
    exact Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp hcent y.1)
  · rw [eq_top_iff]
    intro x _
    have hx_rng : x.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R N).range := by
      rw [range_ofUnstable_eq_lowerIndex N R]
      exact x.2
    rcases hx_rng with ⟨y, hy⟩
    let liftSub : PaperLib.Algebra.KTheory.UnstableSteinbergGroup N R →*
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R :=
      (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R N).codRestrict _ fun u ↦ by
        rw [← range_ofUnstable_eq_lowerIndex N R]
        exact ⟨u, rfl⟩
    have hy_comm : y ∈ commutator (PaperLib.Algebra.KTheory.UnstableSteinbergGroup N R) := by
      rw [PaperLib.Algebra.KTheory.UnstableSteinbergGroup.commutator_eq_top R hN]
      trivial
    have hmap := Subgroup.mem_map_of_mem liftSub hy_comm
    change liftSub y ∈ Subgroup.map liftSub ⁅⊤, ⊤⁆ at hmap
    rw [Subgroup.map_commutator] at hmap
    have hx_eq : liftSub y = x := Subtype.ext hy
    rw [hx_eq] at hmap
    exact Subgroup.commutator_mono le_top le_top hmap

/-- Canonical Hopf–Vaserstein transgression homomorphism
`H₂(slElementarySubgroup N R, ℤ) →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)` (`3 ≤ N`)
(`\label{def:vas-sk2-transgression}`). -/
@[expose] def elementaryK2Transgression (N : ℕ) (R : Type) [CommRing R] (hN : 3 ≤ N) :
    groupHomology (Rep.trivial ℤ (slElementarySubgroup N R) ℤ) 2 →+
      Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) :=
  ({ toFun := fun k ↦ ⟨k.1.1, by
        rw [MonoidHom.mem_ker, ← of_toGL_lowerIndexToSLElementary k.1, MonoidHom.mem_ker.mp k.2,
          Subgroup.coe_one, map_one, map_one]⟩
     map_one' := rfl
     map_mul' := fun _ _ ↦ rfl } :
    (lowerIndexToSLElementary N R).ker →* PaperLib.Algebra.KTheory.AlgebraicK2 R).toAdditive.comp
    (hopfTransgression (lowerIndexToSLElementary N R)
      (lowerIndexToSLElementary_central_perfect N R hN).1
      (lowerIndexToSLElementary_central_perfect N R hN).2.1)

/-- **Surjectivity of `elementaryK2Transgression`** (`3 ≤ N`, `[Ring.HasStableRange 2 R]`):
combines `surjective_hopf_transgression` with Vaserstein's `sr ≤ 2` `K₂` stability
(`surjective_unstableK2_of_hasStableRange_two`) (`\label{thm:vas-sk2-transgression}`). -/
theorem surjective_elementaryK2Transgression (N : ℕ) (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (hN : 3 ≤ N) :
    Function.Surjective (elementaryK2Transgression N R hN) := by
  intro y
  let z : PaperLib.Algebra.KTheory.AlgebraicK2 R := Additive.toMul y
  obtain ⟨u, rfl⟩ := surjective_unstableK2_of_hasStableRange_two N R hN z
  have hu_mem : (AlgebraicKTheory.stabilizeUnstableK2 N R u : SteinbergGroup R) ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R := by
    rw [AlgebraicKTheory.coe_stabilizeUnstableK2, ← range_ofUnstable_eq_lowerIndex N R]
    exact ⟨u.1, rfl⟩
  let kSub : PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup N R :=
    ⟨(AlgebraicKTheory.stabilizeUnstableK2 N R u : SteinbergGroup R), hu_mem⟩
  have hk_ker : kSub ∈ (lowerIndexToSLElementary N R).ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.toGL_injective
    apply TauCeti.StableGeneralLinearGroup.of_injective N
    have h1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R kSub.1 = 1 :=
      (AlgebraicKTheory.stabilizeUnstableK2 N R u).2
    rw [of_toGL_lowerIndexToSLElementary kSub, h1, Subgroup.coe_one, map_one, map_one]
  obtain ⟨hSL, hcent, hperf⟩ := lowerIndexToSLElementary_central_perfect N R hN
  obtain ⟨x, hx⟩ := surjective_hopf_transgression (lowerIndexToSLElementary N R) hSL hcent hperf
    (Additive.ofMul ⟨kSub, hk_ker⟩)
  refine ⟨x, ?_⟩
  dsimp only [elementaryK2Transgression, AddMonoidHom.comp_apply]
  rw [hx]
  rfl

/-- Number-field specialization: for every number field `F₀` and every `3 ≤ N` (in particular
`N = 12`), `elementaryK2Transgression N (𝓞 F₀) hN` surjects onto
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))` (`\label{thm:vas-sk2-transgression}`). -/
theorem surjective_elementaryK2Transgression_ringOfIntegers (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 3 ≤ N) :
    Function.Surjective (elementaryK2Transgression N (𝓞 F₀) hN) := by
  have _ : Ring.HasStableRange 2 (𝓞 F₀) := hasStableRange_two_of_isDedekindDomain (𝓞 F₀)
  exact surjective_elementaryK2Transgression N (𝓞 F₀) hN

/-- Existential number-field transgression bridge: for every number field `F₀` and every `3 ≤ N`
(in particular `N = 12`), there exists a surjective additive homomorphism
`H₂(slElementarySubgroup N (𝓞 F₀), ℤ) →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))`
(`\label{thm:vas-sk2-transgression}`). -/
theorem exists_surjective_slElementary_ringOfIntegers (F₀ : Type) [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 3 ≤ N) :
    ∃ π : groupHomology (Rep.trivial ℤ (slElementarySubgroup N (𝓞 F₀)) ℤ) 2 →+
        Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)),
      Function.Surjective π :=
  ⟨elementaryK2Transgression N (𝓞 F₀) hN,
    surjective_elementaryK2Transgression_ringOfIntegers F₀ hN⟩

/-- Generic `SL_N(R)`-subgroup wrapper: for any subgroup `H ≤ SL_N(R)` (`3 ≤ N`,
`[Ring.HasStableRange 2 R]`) whose `GL_N(R)`-image coincides with `TauCeti.elementarySubgroup`,
there exists a surjective homomorphism `H₂(H, ℤ) →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2
R)`
(`\label{thm:vas-sk2-transgression}`). -/
theorem exists_surjective_subgroupH2_to_algebraicK2 (N : ℕ) (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (hN : 3 ≤ N)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin N) R))
    (hH : ∀ g : Matrix.SpecialLinearGroup (Fin N) R,
      g ∈ H ↔ g.toGL ∈ TauCeti.elementarySubgroup (Fin N) R) :
    ∃ π : groupHomology (Rep.trivial ℤ H ℤ) 2 →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R),
      Function.Surjective π := by
  let eSub : H ≃* slElementarySubgroup N R :=
    { toFun := fun g ↦ ⟨g.1, mem_slElementarySubgroup_iff_toGL.mpr ((hH g.1).mp g.2)⟩
      invFun := fun g ↦ ⟨g.1, (hH g.1).mpr (mem_slElementarySubgroup_iff_toGL.mp g.2)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let isoH2 : groupHomology (Rep.trivial ℤ H ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ (slElementarySubgroup N R) ℤ) 2 :=
    groupHomology.mapIso eSub (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  exact ⟨(elementaryK2Transgression N R hN).comp isoH2.toLinearEquiv.toAddMonoidHom,
    (surjective_elementaryK2Transgression N R hN).comp isoH2.toLinearEquiv.surjective⟩

/-- Whenever `slElementarySubgroup N R = ⊤` (`3 ≤ N`, `[Ring.HasStableRange 2 R]`), there exists a
surjective homomorphism `H₂(SL_N(R), ℤ) →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R)`
(`\label{thm:vas-sk2-transgression}`). -/
theorem exists_surjective_slH2_to_algebraicK2_of_eq_top (N : ℕ) (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (hN : 3 ≤ N) (htop : slElementarySubgroup N R = ⊤) :
    ∃ π : groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) R) ℤ) 2 →+
        Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R),
      Function.Surjective π := by
  let eTop : Matrix.SpecialLinearGroup (Fin N) R ≃* slElementarySubgroup N R :=
    { toFun := fun g ↦ ⟨g, htop ▸ Subgroup.mem_top g⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let isoH2 : groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) R) ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ (slElementarySubgroup N R) ℤ) 2 :=
    groupHomology.mapIso eTop (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  exact ⟨(elementaryK2Transgression N R hN).comp isoH2.toLinearEquiv.toAddMonoidHom,
    (surjective_elementaryK2Transgression N R hN).comp isoH2.toLinearEquiv.surjective⟩

/-! ### 3. Concrete Ground Producers over `ℤ` and `ℚ` -/

/-- Closed `0`-binder ground witness exercising `lowerIndexToSLElementary`,
`elementaryK2Transgression`, `surjective_unstableK2_ringOfIntegers`, and
`exists_surjective_slH2_to_algebraicK2_of_eq_top` at `N = 12` over `ℤ` and `𝓞 ℚ`
(`\label{prop:vas-sk2-ground}`). -/
theorem ground_vaserstein_k2_stability :
    Function.Surjective (lowerIndexToSLElementary 12 ℤ) ∧
      Function.Surjective (elementaryK2Transgression 12 (𝓞 ℚ) (by omega)) ∧
      Function.Surjective (AlgebraicKTheory.stabilizeUnstableK2 12 (𝓞 ℚ)) ∧
      ∃ π : groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) ℤ) ℤ) 2 →+
          Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℤ),
        Function.Surjective π := by
  have _ : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  exact ⟨(lowerIndexToSLElementary_central_perfect 12 ℤ (by omega)).1,
    surjective_elementaryK2Transgression_ringOfIntegers ℚ (by omega),
    surjective_unstableK2_ringOfIntegers ℚ (by omega),
    exists_surjective_slH2_to_algebraicK2_of_eq_top 12 ℤ (by omega)
      (slElementarySubgroup_eq_top_of_euclideanDomain 12 ℤ)⟩

end PaperLib.Algebra.KTheory.VasersteinStability.SurjectiveK2Stability
