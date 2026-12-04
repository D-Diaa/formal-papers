/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Isotropic Spherical Fourth Moments on Unit Spheres

Computes the uniform-sphere expectations `𝔼[ξ_i^4]`, `𝔼[ξ_i^2 ξ_j^2]`, and the general isotropic
fourth-order moment `𝔼[ξ_a ξ_b ξ_c ξ_d]` on `S^{n-1} ⊆ ℝⁿ` (`n ≥ 2`) using the symmetric
Dirichlet / Beta coordinate-square marginals from `TauCeti.Probability` and orthogonal coordinate
reflection symmetry.

## Main declarations

- `SphericalMoments.expect_uniformSphere_pow_four`: `𝔼[ξ_i^4] = 3 / (n (n + 2))`.
- `SphericalMoments.expect_uniformSphere_sq_mul_sq`: `𝔼[ξ_i^2 ξ_j^2] = 1 / (n (n + 2))` (`i ≠ j`).
- `SphericalMoments.expect_uniformSphere_coord_four`:
  `𝔼[ξ_a ξ_b ξ_c ξ_d] = (δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc}) / (n (n + 2))`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Finset

namespace SphericalMoments

/-- Fourth coordinate moment `∫_{S^{n-1}} u_i^4 dμ = 3 / (n (n + 2))` under the uniform probability
measure on `S^{n-1} ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem expect_uniformSphere_pow_four {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val i) ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      3 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hlaw := TauCeti.Probability.map_sq_eval_uniformSphereMeasure (ι := Fin n) i
  have h4 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u.val i) ^ 4) =
      fun u ↦ ((u.val i) ^ 2) ^ 2 := by
    ext u; ring
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < ((Fintype.card (Fin n) : ℝ) - 1) / 2 := by
    simp only [Fintype.card_fin]
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hm_phi : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u.val i) ^ 2) := by
    fun_prop
  have hm_f : StronglyMeasurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [h4, ← integral_map hm_phi.aemeasurable hm_f.aestronglyMeasurable, hlaw,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb 2]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hprod_ne : (n : ℝ) * 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hn0, hn2, hprod_ne]
  ring

/-- Mixed quadratic-square moment `∫_{S^{n-1}} u_i^2 u_j^2 dμ = 1 / (n (n + 2))` (`i ≠ j`) under
the uniform probability measure on `S^{n-1} ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem expect_uniformSphere_sq_mul_sq {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val i) ^ 2 * (u.val j) ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hi := expect_uniformSphere_pow_four hn i
  have hj := expect_uniformSphere_pow_four hn j
  have hint_i : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u.val i) ^ 4) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hint_j : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u.val j) ^ 4) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hsum_sq :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((u.val i) ^ 2 + (u.val j) ^ 2) ^ 2 ∂μ =
        8 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    by_cases hn2 : n = 2
    · subst hn2
      have htot : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (u.val i) ^ 2 + (u.val j) ^ 2 = 1 := by
        intro u
        have hnorm : ‖u.val‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]
        rw [EuclideanSpace.real_norm_sq_eq] at hnorm
        fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
      have hprob : IsProbabilityMeasure μ := inferInstance
      simp only [htot, one_pow, integral_const, probReal_univ, one_smul]
      norm_num
    · have hn3 : 3 ≤ n := by omega
      let s : Finset (Fin n) := {i, j}
      have hs_card : s.card = 2 := Finset.card_pair hij
      have hsc_nonempty : sᶜ.Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hs_card]
        omega
      have hlaw := TauCeti.Probability.map_sum_sq_uniformSphereMeasure (ι := Fin n)
        (Finset.insert_nonempty i {j}) hsc_nonempty
      have hsum_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∑ k ∈ s, (u.val k) ^ 2 = (u.val i) ^ 2 + (u.val j) ^ 2 := fun u ↦
        Finset.sum_pair hij
      have hcomp :
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ((u.val i) ^ 2 + (u.val j) ^ 2) ^ 2) =
            fun u ↦ (∑ k ∈ s, (u.val k) ^ 2) ^ 2 := by
        ext u; rw [hsum_eq]
      have ha : (0 : ℝ) < (s.card : ℝ) / 2 := by rw [hs_card]; norm_num
      have hb : (0 : ℝ) < (sᶜ.card : ℝ) / 2 := by
        have : 0 < sᶜ.card := Finset.card_pos.mpr hsc_nonempty
        positivity
      have hcards2 : (s.card : ℝ) / 2 + (sᶜ.card : ℝ) / 2 = (n : ℝ) / 2 := by
        have h := Finset.card_add_card_compl s
        rw [Fintype.card_fin] at h
        have h' : (s.card : ℝ) + (sᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h
        linarith
      have hm_phi : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ∑ k ∈ s, (u.val k) ^ 2) := by fun_prop
      have hm_f : StronglyMeasurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
      rw [hcomp, ← integral_map hm_phi.aemeasurable hm_f.aestronglyMeasurable, hlaw,
        TauCeti.Probability.integral_pow_betaMeasure_eq_prod ha hb 2]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      rw [hcards2, hs_card]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn2' : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  have hlin :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((u.val i) ^ 2 + (u.val j) ^ 2) ^ 2 ∂μ =
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val i) ^ 4 ∂μ) +
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val j) ^ 4 ∂μ) +
        2 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val i) ^ 2 * (u.val j) ^ 2 ∂μ := by
    let fi : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ (u.val i) ^ 4
    let fj : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ (u.val j) ^ 4
    let fij : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun u ↦ 2 * ((u.val i) ^ 2 * (u.val j) ^ 2)
    have hint_ij : Integrable fij μ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hexp : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((u.val i) ^ 2 + (u.val j) ^ 2) ^ 2) = fun u ↦ (fi u + fj u) + fij u := by
      ext u; simp only [fi, fj, fij]; ring
    rw [hexp, integral_add (f := fun u ↦ fi u + fj u) (g := fij) (hint_i.add hint_j) hint_ij,
      integral_add (f := fi) (g := fj) hint_i hint_j, integral_const_mul]
  change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val i) ^ 4 ∂μ =
    3 / ((n : ℝ) * ((n : ℝ) + 2)) at hi
  change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u.val j) ^ 4 ∂μ =
    3 / ((n : ℝ) * ((n : ℝ) + 2)) at hj
  have hres : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (u.val i) ^ 2 * (u.val j) ^ 2 ∂μ = 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
    have hden : (n : ℝ) * ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp at hsum_sq hi hj ⊢
    have hlin' := congrArg (fun r : ℝ ↦ (n : ℝ) * ((n : ℝ) + 2) * r) hlin
    linarith
  exact hres

private def coordFlip {n : ℕ} (r : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = r then -x.ofLp k else x.ofLp k)
      map_add' := fun x y ↦ by
        ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      invFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = r then -x.ofLp k else x.ofLp k)
      left_inv := fun x ↦ by
        ext k; simp only; split_ifs <;> simp
      right_inv := fun x ↦ by
        ext k; simp only; split_ifs <;> simp }
  norm_map' := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if k = r then -x.ofLp k else x.ofLp k) ^ 2 = x.ofLp k ^ 2
    split_ifs <;> ring

private theorem expect_uniformSphere_odd_coord {n : ℕ} (r : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (hodd : ∀ x : EuclideanSpace ℝ (Fin n), f (coordFlip r x) = -f x) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u.val
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map (coordFlip r) fun x hx ↦ by simpa using hx
  have hg : Measurable g := (coordFlip r).continuous.measurable.subtype_map _
  have hmp : μ.map g = μ := (coordFlip r).map_uniformSphereMeasure
  have h1 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u.val ∂μ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (g u).val ∂μ := by
    conv_lhs => rw [← hmp]
    exact integral_map hg.aemeasurable (hf.comp continuous_subtype_val).aestronglyMeasurable
  have h2 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (g u).val ∂μ =
      -∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u.val ∂μ := by
    simp only [g, Subtype.map_coe, hodd, integral_neg]
  linarith

private def idxParity {n : ℕ} (a b c d r : Fin n) : ℕ :=
  ((if a = r then 1 else 0) + (if b = r then 1 else 0) +
    (if c = r then 1 else 0) + (if d = r then 1 else 0)) % 2

/-- Isotropic fourth coordinate moment `∫_{S^{n-1}} u_a u_b u_c u_d dμ =
(δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc}) / (n (n + 2))` under the uniform probability
measure on `S^{n-1} ⊆ ℝⁿ` (`n ≥ 2`). -/
theorem expect_uniformSphere_coord_four {n : ℕ} (hn : 2 ≤ n) (a b c d : Fin n) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u.val a * u.val b * u.val c * u.val d
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
       (if a = c then 1 else 0) * (if b = d then 1 else 0) +
       (if a = d then 1 else 0) * (if b = c then 1 else 0)) /
      ((n : ℝ) * ((n : ℝ) + 2)) := by
  by_cases hodd : ∃ r : Fin n, idxParity a b c d r = 1
  · obtain ⟨r, hr⟩ := hodd
    have hflip : ∀ x : EuclideanSpace ℝ (Fin n),
        coordFlip r x a * coordFlip r x b * coordFlip r x c * coordFlip r x d =
          -(x a * x b * x c * x d) := by
      intro x
      simp only [coordFlip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      have hparity : (if a = r then (-1 : ℝ) else 1) * (if b = r then (-1 : ℝ) else 1) *
          (if c = r then (-1 : ℝ) else 1) * (if d = r then (-1 : ℝ) else 1) = -1 := by
        simp only [idxParity] at hr
        by_cases ha : a = r <;> by_cases hb : b = r <;>
          by_cases hc : c = r <;> by_cases hd : d = r <;>
          simp only [ha, hb, hc, hd, ↓reduceIte] at hr ⊢ <;> first | omega | norm_num
      calc (if a = r then -x.ofLp a else x.ofLp a) *
            (if b = r then -x.ofLp b else x.ofLp b) *
            (if c = r then -x.ofLp c else x.ofLp c) *
            (if d = r then -x.ofLp d else x.ofLp d)
          = ((if a = r then (-1 : ℝ) else 1) * (if b = r then (-1 : ℝ) else 1) *
              (if c = r then (-1 : ℝ) else 1) * (if d = r then (-1 : ℝ) else 1)) *
              (x a * x b * x c * x d) := by split_ifs <;> ring
        _ = -(x a * x b * x c * x d) := by rw [hparity, neg_one_mul]
    have hzero := expect_uniformSphere_odd_coord r
      (fun x ↦ x a * x b * x c * x d) (by fun_prop) hflip
    have hrhs : (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0) = 0 := by
      have h1 : ¬(a = b ∧ c = d) := by
        rintro ⟨rfl, rfl⟩; simp only [idxParity] at hr; omega
      have h2 : ¬(a = c ∧ b = d) := by
        rintro ⟨rfl, rfl⟩; simp only [idxParity] at hr; omega
      have h3 : ¬(a = d ∧ b = c) := by
        rintro ⟨rfl, rfl⟩; simp only [idxParity] at hr; omega
      split_ifs <;> simp_all
    rw [hzero, hrhs, zero_div]
  · push Not at hodd
    have heven : ∀ r : Fin n, idxParity a b c d r = 0 := by
      intro r
      have hlt : idxParity a b c d r < 2 := Nat.mod_lt _ (by omega)
      have hne := hodd r
      omega
    have ha_par := heven a
    simp only [idxParity, ↓reduceIte] at ha_par
    by_cases hab : a = b
    · subst hab
      have hcd : c = d := by
        by_cases hcd : c = d
        · exact hcd
        · exfalso
          have hc := heven c
          have hdc : d ≠ c := Ne.symm hcd
          simp only [idxParity, ↓reduceIte, hdc] at hc
          omega
      subst hcd
      by_cases hac : a = c
      · subst hac
        have h4 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            u.val a * u.val a * u.val a * u.val a) = fun u ↦ (u.val a) ^ 4 := by
          ext u; ring
        rw [h4, expect_uniformSphere_pow_four hn a]
        simp only [↓reduceIte]
        ring
      · have h22 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            u.val a * u.val a * u.val c * u.val c) =
            fun u ↦ (u.val a) ^ 2 * (u.val c) ^ 2 := by
          ext u; ring
        rw [h22, expect_uniformSphere_sq_mul_sq hn hac]
        simp only [↓reduceIte, hac, mul_one, mul_zero, add_zero]
    · by_cases hac : a = c
      · subst hac
        have hbd : b = d := by
          by_cases hbd : b = d
          · exact hbd
          · exfalso
            have hb := heven b
            have hdb : d ≠ b := Ne.symm hbd
            simp only [idxParity, ↓reduceIte, hdb] at hb
            omega
        subst hbd
        have h22 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            u.val a * u.val b * u.val a * u.val b) =
            fun u ↦ (u.val a) ^ 2 * (u.val b) ^ 2 := by
          ext u; ring
        rw [h22, expect_uniformSphere_sq_mul_sq hn hab]
        simp only [↓reduceIte, hab, Ne.symm hab, mul_one, mul_zero, zero_add, add_zero]
      · have had : a = d := by
          by_cases had : a = d
          · exact had
          · exfalso
            simp only [Ne.symm hab, Ne.symm hac, Ne.symm had, ↓reduceIte] at ha_par
            omega
        subst had
        have hbc : b = c := by
          by_cases hbc : b = c
          · exact hbc
          · exfalso
            have hb := heven b
            have hcb : c ≠ b := Ne.symm hbc
            simp only [idxParity, ↓reduceIte, hcb] at hb
            omega
        subst hbc
        have h22 : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            u.val a * u.val b * u.val b * u.val a) =
            fun u ↦ (u.val a) ^ 2 * (u.val b) ^ 2 := by
          ext u; ring
        rw [h22, expect_uniformSphere_sq_mul_sq hn hab]
        simp only [↓reduceIte, hab, Ne.symm hab, mul_one, mul_zero, zero_add]

end SphericalMoments
