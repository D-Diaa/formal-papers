/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.NewtonianParametrix

import PaperLib.Analysis.ExtensibleCurrent.BigradedCoord
import PaperLib.Analysis.ExtensibleCurrent.GrowthWeightExtension
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundCoercivity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Coordinate Distributional `∂̄`-Solver on the Complex Upper Half-Space

This module develops the coordinate distributional `∂̄`-operator and its formal adjoint on global
scalar distributions on `EuclideanSpace ℂ (Fin n)`, proves the coordinate Weitzenböck–Kodaira
identity `∂̄ ϑ + ϑ ∂̄ = □₀`, combines the compactly supported Newtonian parametrix with
Demailly–Hörmander weighted `L²` `∂̄`-existence and polynomial-growth distribution extension to
solve `∂̄ S = T` on `Complex.complexUpperHalfSpace n hn` for `∂̄`-closed global coordinate
distributions, and dualizes via Hodge complement on `Fin n` to solve the divergence-form `∂̄`
system arising from currents in bidegree coordinates.

## Main declarations

* **Coordinate distributional `∂̄`, formal adjoint, and Weitzenböck identity**:
  `Complex.distDbar` (`Complex.distDbar_def`), `Complex.distDbarAdj` (`Complex.distDbarAdj_def`),
  `Complex.distDbar_parametrix`, `Complex.distDbar_add`, `Complex.distDbar_sub`,
  `Complex.distDbar_distDbar`, `Complex.distDbar_distDbarAdj_add_distDbarAdj_distDbar`.
* **Half-space coordinate `∂̄`-solver**: `Complex.exists_distDbar_eq_on_halfSpace`.
* **Hodge-complement divergence `∂̄`-solver**: `Complex.exists_divDbar_eq_on_halfSpace`.
-/

public section

open Filter Finset MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Complex

/-! ### Part 1: Coordinate Distributional `∂̄`, Formal Adjoint, and Weitzenböck Identity -/

section ScalarDistWeitzenbock

private abbrev GlobalScalarDist (n : ℕ) :=
  𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ

/-- The coordinate distributional `∂̄`-operator on tuples of global scalar distributions indexed by
strictly increasing `q`-tuples `Fin q ↪o Fin n`. -/
noncomputable def distDbar {n q : ℕ}
    (u : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q + 1) ↪o Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ :=
  ∑ r : Fin (q + 1),
    (-1 : ℂ) ^ (r : ℕ) • distConjWirtingerDerivCLM n (I r) (u (removeOrderEmb I r))

/-- Explicit unfolding of `Complex.distDbar`. -/
theorem distDbar_def {n q : ℕ}
    (u : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q + 1) ↪o Fin n) :
    distDbar u I = ∑ r : Fin (q + 1),
      (-1 : ℂ) ^ (r : ℕ) • distConjWirtingerDerivCLM n (I r) (u (removeOrderEmb I r)) := by
  rfl

/-- The formal adjoint `ϑ` of `Complex.distDbar` on tuples of global scalar distributions indexed
by strictly increasing `(q + 1)`-tuples `Fin (q + 1) ↪o Fin n`, built from holomorphic Wirtinger
derivatives `∂ / ∂z_j`. -/
noncomputable def distDbarAdj {n q : ℕ}
    (w : (Fin (q + 1) ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (J : Fin q ↪o Fin n) :
    𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ :=
  ∑ K : Fin (q + 1) ↪o Fin n, ∑ r : Fin (q + 1),
    if removeOrderEmb K r = J then (-1 : ℂ) ^ (r : ℕ) • distWirtingerDerivCLM n (K r) (w K) else 0

/-- Explicit unfolding of `Complex.distDbarAdj`. -/
theorem distDbarAdj_def {n q : ℕ}
    (w : (Fin (q + 1) ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (J : Fin q ↪o Fin n) :
    distDbarAdj w J = ∑ K : Fin (q + 1) ↪o Fin n, ∑ r : Fin (q + 1),
      if removeOrderEmb K r = J then
        (-1 : ℂ) ^ (r : ℕ) • distWirtingerDerivCLM n (K r) (w K) else 0 := by
  rfl

private lemma distWirtinger_comm_conjWirtinger {n : ℕ} (j k : Fin n) (u : GlobalScalarDist n) :
    distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n k u) =
      distConjWirtingerDerivCLM n k (distWirtingerDerivCLM n j u) := by
  ext φ; simp only [distWirtingerDerivCLM_apply, distConjWirtingerDerivCLM_apply, neg_neg,
    testWirtingerDerivCLM_comm_conjWirtingerDerivCLM]

private lemma distConjWirtinger_parametrix {n : ℕ} (j : Fin n)
    (u : GlobalScalarDist n) :
    distConjWirtingerDerivCLM n j (parametrixConvDistCLM n u) =
      parametrixConvDistCLM n (distConjWirtingerDerivCLM n j u) := by
  ext φ; simp only [distConjWirtingerDerivCLM_apply, parametrixConvDistCLM_apply,
    testConjWirtingerDerivCLM_parametrixConvTestCLM]

/-- Coordinate distributional `∂̄` commutes with coefficientwise convolution by the compactly
supported Newtonian parametrix. -/
theorem distDbar_parametrix {n q : ℕ}
    (u : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q + 1) ↪o Fin n) :
    distDbar (fun J ↦ parametrixConvDistCLM n (u J)) I =
      parametrixConvDistCLM n (distDbar u I) := by
  simp only [distDbar, map_sum, map_smul, distConjWirtinger_parametrix]

/-- Additivity of `Complex.distDbar`. -/
theorem distDbar_add {n q : ℕ}
    (u v : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q + 1) ↪o Fin n) : distDbar (u + v) I = distDbar u I + distDbar v I := by
  simp only [distDbar, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- Subtractivity of `Complex.distDbar`. -/
theorem distDbar_sub {n q : ℕ}
    (u v : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q + 1) ↪o Fin n) : distDbar (u - v) I = distDbar u I - distDbar v I := by
  simp only [distDbar, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

private lemma distConjWirtinger_comm {n : ℕ} (j k : Fin n) (u : GlobalScalarDist n) :
    distConjWirtingerDerivCLM n j (distConjWirtingerDerivCLM n k u) =
      distConjWirtingerDerivCLM n k (distConjWirtingerDerivCLM n j u) := by
  ext φ; simp only [distConjWirtingerDerivCLM_apply, neg_neg]; congr 1; ext z
  rw [testConjWirtingerDerivCLM_apply, funext (testConjWirtingerDerivCLM_apply n j φ),
    testConjWirtingerDerivCLM_apply, funext (testConjWirtingerDerivCLM_apply n k φ)]
  exact TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm
    ((φ.contDiff.of_le (by simp)).contDiffAt) _ _

/-- The coordinate distributional `∂̄`-operator squares to zero: `∂̄(∂̄ u) = 0`. -/
theorem distDbar_distDbar {n q : ℕ}
    (u : (Fin q ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (K : Fin (q + 2) ↪o Fin n) : distDbar (distDbar u) K = 0 := by
  simp only [distDbar, map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp_rw [← pow_add, removeOrderEmb_apply]
  let f : Fin (q + 2) × Fin (q + 1) → GlobalScalarDist n := fun p ↦
    (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) • distConjWirtingerDerivCLM n (K p.1)
      (distConjWirtingerDerivCLM n (K (p.1.succAbove p.2))
        (u (removeOrderEmb (removeOrderEmb K p.1) p.2)))
  change ∑ r : Fin (q + 2), ∑ s : Fin (q + 1), f (r, s) = 0
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (q + 2) × Fin (q + 1) ↦ p.1.val ≤ p.2.val)]
  suffices (∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) ↦ ¬ p.1.val ≤ p.2.val),
      f p) = -∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) ↦ p.1.val ≤ p.2.val),
      f p by rw [this, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij (fun p : Fin (q + 2) × Fin (q + 1) ↦
      if hp : p.1 ≠ 0 then (p.2.castSucc, p.1.pred hp) else (0, 0)) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.2.val < p.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp0 : p.1 ≠ 0 := fun h ↦ by simp [h] at hlt
    simp only [hp0, ne_eq, not_false_eq_true, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.val_castSucc, Fin.val_pred]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.2.val < p₁.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.2.val < p₂.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₂).2
    have hp1 : p₁.1 ≠ 0 := fun h ↦ by simp [h] at h1
    have hp2 : p₂.1 ≠ 0 := fun h ↦ by simp [h] at h2
    simp only [hp1, hp2, ne_eq, not_false_eq_true, ↓reduceDIte] at heq
    have hfst : p₁.2.val = p₂.2.val := congrArg (fun x : Fin (q + 2) × Fin (q + 1) ↦ x.1.val) heq
    have hsnd : p₁.1.val - 1 = p₂.1.val - 1 := by
      simpa using congrArg (fun x : Fin (q + 2) × Fin (q + 1) ↦ x.2.val) heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hfst)
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    refine ⟨(p.2.succ, ⟨p.1.val, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
    simp only [Fin.succ_ne_zero, ne_eq, not_false_eq_true, ↓reduceDIte, Fin.pred_succ]
    exact Prod.ext (Fin.ext rfl) rfl
  · intro ⟨r, s⟩ hp
    have hlt : s.val < r.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hlt
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hr0
    simp only [Fin.succ_ne_zero, ne_eq, not_false_eq_true, ↓reduceDIte, Fin.pred_succ]
    have hab : s ≤ b := by simp only [Fin.le_def, Fin.val_succ] at hlt ⊢; omega
    have hs1 : b.succ.succAbove s = s.castSucc := Fin.succAbove_of_castSucc_lt b.succ s
      (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    have hs2 : s.castSucc.succAbove b = b.succ :=
      Fin.succAbove_of_le_castSucc s.castSucc b (Fin.castSucc_le_castSucc_iff.mpr hab)
    dsimp only [f]
    rw [hs1, hs2, removeOrderEmb_removeOrderEmb_of_le K hab,
      distConjWirtinger_comm (K b.succ) (K s.castSucc), ← neg_smul]
    congr 1
    rw [Fin.val_succ, Fin.val_castSucc, show b.val + 1 + s.val = (s.val + b.val) + 1 by omega,
      pow_succ]
    ring

private lemma orderEmbToFinset_orderEmbOfFin {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    orderEmbToFinset (s.orderEmbOfFin hs) = s := by
  rw [orderEmbToFinset_def, Finset.image_orderEmbOfFin_univ]

private lemma exists_unique_insert_orderEmb {n q : ℕ} (J : Fin q ↪o Fin n) {j : Fin n}
    (hj : j ∉ Set.range J) :
    ∃! p : (Fin (q + 1) ↪o Fin n) × Fin (q + 1), removeOrderEmb p.1 p.2 = J ∧ p.1 p.2 = j := by
  have hj_not : j ∉ orderEmbToFinset J := fun hm ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm; exact hj ⟨a, ha⟩
  let K : Fin (q + 1) ↪o Fin n := (insert j (orderEmbToFinset J)).orderEmbOfFin (by
    rw [Finset.card_insert_of_notMem hj_not, card_orderEmbToFinset])
  obtain ⟨r, hr⟩ : j ∈ Set.range K := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self j _
  have hrem : removeOrderEmb K r = J := (orderEmbEquivPowersetCard n q).injective (Subtype.ext <| by
    change orderEmbToFinset (removeOrderEmb K r) = orderEmbToFinset J
    rw [orderEmbToFinset_removeOrderEmb, hr, orderEmbToFinset_orderEmbOfFin,
      Finset.erase_insert hj_not])
  refine ⟨(K, r), ⟨hrem, hr⟩, fun ⟨K', r'⟩ ⟨hrem', hr'⟩ ↦ ?_⟩
  obtain ⟨hK', hr''⟩ :=
    eq_of_removeOrderEmb_eq_of_apply_eq (hrem'.trans hrem.symm) (hr'.trans hr.symm)
  exact Prod.ext hK' hr''

private lemma removeOrderEmb_comm_pair {n q₀ : ℕ} (L : Fin (q₀ + 2) ↪o Fin n)
    {a t : Fin (q₀ + 2)} {r s : Fin (q₀ + 1)}
    (hr : a.succAbove r = t) (hs : t.succAbove s = a) (hne : a ≠ t) :
    removeOrderEmb (removeOrderEmb L t) s = removeOrderEmb (removeOrderEmb L a) r ∧
      r.val + s.val + 1 = a.val + t.val := by
  have hlt_case : ∀ {a t : Fin (q₀ + 2)} {r s : Fin (q₀ + 1)},
      a.succAbove r = t → t.succAbove s = a → a < t →
        r.val + s.val + 1 = a.val + t.val ∧
        ∀ x : Fin q₀, t.succAbove (s.succAbove x) = a.succAbove (r.succAbove x) := by
    intro a t r s hr hs hlt
    have hr_eq : r.succ = t := by
      rw [← hr]; symm; apply Fin.succAbove_of_le_castSucc; by_contra h
      rw [Fin.succAbove_of_castSucc_lt _ _ (not_le.mp h)] at hr
      have : r.val < a.val := not_le.mp h; have : r.val = t.val := congrArg Fin.val hr
      have : a.val < t.val := hlt; omega
    have hs_eq : s.castSucc = a := by
      rw [← hs]; symm; apply Fin.succAbove_of_castSucc_lt; by_contra h
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)] at hs
      have : t.val ≤ s.val := not_lt.mp h; have : s.val + 1 = a.val := congrArg Fin.val hs
      have : a.val < t.val := hlt; omega
    have h1 : r.val + 1 = t.val := congrArg Fin.val hr_eq
    have h2 : s.val = a.val := congrArg Fin.val hs_eq
    refine ⟨by omega, fun x ↦ ?_⟩
    rw [← hr_eq, ← hs_eq]; apply Fin.ext; simp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hsum, hstep⟩ := hlt_case hr hs hlt
    exact ⟨by ext x; exact congrArg (fun k ↦ (L k).val) (hstep x), hsum⟩
  · obtain ⟨hsum, hstep⟩ := hlt_case hs hr hgt
    exact ⟨by ext x; exact congrArg (fun k ↦ (L k).val) (hstep x).symm, by omega⟩

private lemma distDbar_distDbarAdj_split {n q₀ : ℕ}
    (w : (Fin (q₀ + 1) ↪o Fin n) → GlobalScalarDist n) (I : Fin (q₀ + 1) ↪o Fin n) :
    distDbar (distDbarAdj w) I =
      (∑ r : Fin (q₀ + 1),
        distWirtingerDerivCLM n (I r) (distConjWirtingerDerivCLM n (I r) (w I))) +
      ∑ r : Fin (q₀ + 1), ∑ K : Fin (q₀ + 1) ↪o Fin n, ∑ s : Fin (q₀ + 1),
        if K ≠ I ∧ removeOrderEmb K s = removeOrderEmb I r then
          (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) •
            distWirtingerDerivCLM n (K s) (distConjWirtingerDerivCLM n (I r) (w K)) else 0 := by
  classical
  simp only [distDbar, distDbarAdj, map_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit : ∀ K : Fin (q₀ + 1) ↪o Fin n,
      (∑ s : Fin (q₀ + 1), (-1 : ℂ) ^ (r : ℕ) • distConjWirtingerDerivCLM n (I r)
          (if removeOrderEmb K s = removeOrderEmb I r then
            (-1 : ℂ) ^ (s : ℕ) • distWirtingerDerivCLM n (K s) (w K) else 0)) =
      (if K = I then distWirtingerDerivCLM n (I r) (distConjWirtingerDerivCLM n (I r) (w I))
        else 0) +
      ∑ s : Fin (q₀ + 1), if K ≠ I ∧ removeOrderEmb K s = removeOrderEmb I r then
          (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) •
            distWirtingerDerivCLM n (K s) (distConjWirtingerDerivCLM n (I r) (w K)) else 0 := by
    intro K; by_cases hKI : K = I
    · subst hKI
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, map_smul, smul_smul, ← pow_add,
          show (r : ℕ) + (r : ℕ) = 2 * (r : ℕ) by omega, pow_mul, neg_one_sq, one_pow,
          one_smul, distWirtinger_comm_conjWirtinger]
      · intro s _ hsr; simp [show removeOrderEmb K s ≠ removeOrderEmb K r from
          fun h ↦ hsr ((removeOrderEmb_eq_iff_eq K s r).mp h)]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    · simp only [hKI, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, true_and]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrem : removeOrderEmb K s = removeOrderEmb I r
      · simp only [hrem, ↓reduceIte, map_smul, smul_smul, ← pow_add,
          distWirtinger_comm_conjWirtinger]
      · simp [hrem]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma distDbarAdj_distDbar_split {n q₀ : ℕ}
    (w : (Fin (q₀ + 1) ↪o Fin n) → GlobalScalarDist n) (I : Fin (q₀ + 1) ↪o Fin n) :
    distDbarAdj (distDbar w) I =
      (∑ j ∈ (Finset.univ : Finset (Fin n)) \ orderEmbToFinset I,
        distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (w I))) +
      ∑ L : Fin (q₀ + 2) ↪o Fin n, ∑ a : Fin (q₀ + 2), ∑ t : Fin (q₀ + 2),
        if removeOrderEmb L a = I ∧ t ≠ a then
          (-1 : ℂ) ^ ((a : ℕ) + (t : ℕ)) • distWirtingerDerivCLM n (L a)
            (distConjWirtingerDerivCLM n (L t) (w (removeOrderEmb L t))) else 0 := by
  classical
  simp only [distDbarAdj, distDbar]
  have hL : ∀ L : Fin (q₀ + 2) ↪o Fin n,
      (∑ a : Fin (q₀ + 2), if removeOrderEmb L a = I then
          (-1 : ℂ) ^ (a : ℕ) • distWirtingerDerivCLM n (L a)
            (∑ t : Fin (q₀ + 2), (-1 : ℂ) ^ (t : ℕ) •
              distConjWirtingerDerivCLM n (L t) (w (removeOrderEmb L t))) else 0) =
      (∑ a : Fin (q₀ + 2), if removeOrderEmb L a = I then
          distWirtingerDerivCLM n (L a) (distConjWirtingerDerivCLM n (L a) (w I)) else 0) +
      ∑ a : Fin (q₀ + 2), ∑ t : Fin (q₀ + 2),
        if removeOrderEmb L a = I ∧ t ≠ a then
          (-1 : ℂ) ^ ((a : ℕ) + (t : ℕ)) • distWirtingerDerivCLM n (L a)
            (distConjWirtingerDerivCLM n (L t) (w (removeOrderEmb L t))) else 0 := fun L ↦ by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hrem : removeOrderEmb L a = I
    · simp only [hrem, ↓reduceIte, true_and, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; congr 1
      · rw [← pow_add, show (a : ℕ) + (a : ℕ) = 2 * (a : ℕ) by omega, pow_mul, neg_one_sq,
          one_pow, one_smul, hrem]
      · rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext t; simp) fun t _ ↦ by rw [pow_add]
    · simp [hrem]
  simp_rw [hL, Finset.sum_add_distrib]; congr 1
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_nbij (fun p : (Fin (q₀ + 2) ↪o Fin n) × Fin (q₀ + 2) ↦ p.1 p.2) ?_ ?_ ?_
    fun _ _ ↦ rfl
  · intro p hp; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact Fin.succAbove_ne p.2 r (p.1.injective
      (by rw [← removeOrderEmb_apply, (Finset.mem_filter.mp hp).2]; exact hr))
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hL, ha⟩ := eq_of_removeOrderEmb_eq_of_apply_eq
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
    exact Prod.ext hL ha
  · intro j hj
    obtain ⟨p, ⟨hrem, hval⟩, _⟩ := exists_unique_insert_orderEmb I fun ⟨r, hr⟩ ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩, hval⟩

private lemma distDbar_weitzenbock_offDiag_cancel {n q₀ : ℕ}
    (w : (Fin (q₀ + 1) ↪o Fin n) → GlobalScalarDist n) (I : Fin (q₀ + 1) ↪o Fin n) :
    (∑ r : Fin (q₀ + 1), ∑ K : Fin (q₀ + 1) ↪o Fin n, ∑ s : Fin (q₀ + 1),
      if K ≠ I ∧ removeOrderEmb K s = removeOrderEmb I r then
        (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) •
          distWirtingerDerivCLM n (K s) (distConjWirtingerDerivCLM n (I r) (w K)) else 0) +
    (∑ L : Fin (q₀ + 2) ↪o Fin n, ∑ a : Fin (q₀ + 2), ∑ t : Fin (q₀ + 2),
      if removeOrderEmb L a = I ∧ t ≠ a then
        (-1 : ℂ) ^ ((a : ℕ) + (t : ℕ)) • distWirtingerDerivCLM n (L a)
          (distConjWirtingerDerivCLM n (L t) (w (removeOrderEmb L t))) else 0) = 0 := by
  classical
  rw [add_eq_zero_iff_eq_neg]
  let A := Finset.univ.filter fun p : Fin (q₀ + 1) × (Fin (q₀ + 1) ↪o Fin n) × Fin (q₀ + 1) ↦
    p.2.1 ≠ I ∧ removeOrderEmb p.2.1 p.2.2 = removeOrderEmb I p.1
  let B := Finset.univ.filter fun p : (Fin (q₀ + 2) ↪o Fin n) × Fin (q₀ + 2) × Fin (q₀ + 2) ↦
    removeOrderEmb p.1 p.2.1 = I ∧ p.2.2 ≠ p.2.1
  rw [show (∑ r : Fin (q₀ + 1), ∑ K : Fin (q₀ + 1) ↪o Fin n, ∑ s : Fin (q₀ + 1),
      if K ≠ I ∧ removeOrderEmb K s = removeOrderEmb I r then (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) •
        distWirtingerDerivCLM n (K s) (distConjWirtingerDerivCLM n (I r) (w K)) else 0) =
    ∑ p ∈ A, (-1 : ℂ) ^ ((p.1 : ℕ) + (p.2.2 : ℕ)) •
      distWirtingerDerivCLM n (p.2.1 p.2.2) (distConjWirtingerDerivCLM n (I p.1) (w p.2.1)) from by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]]
  rw [show (∑ L : Fin (q₀ + 2) ↪o Fin n, ∑ a : Fin (q₀ + 2), ∑ t : Fin (q₀ + 2),
      if removeOrderEmb L a = I ∧ t ≠ a then (-1 : ℂ) ^ ((a : ℕ) + (t : ℕ)) •
        distWirtingerDerivCLM n (L a) (distConjWirtingerDerivCLM n (L t)
          (w (removeOrderEmb L t))) else 0) =
    ∑ p ∈ B, (-1 : ℂ) ^ ((p.2.1 : ℕ) + (p.2.2 : ℕ)) • distWirtingerDerivCLM n (p.1 p.2.1)
      (distConjWirtingerDerivCLM n (p.1 p.2.2) (w (removeOrderEmb p.1 p.2.2))) from by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]]
  rw [← Finset.sum_neg_distrib]
  let Φ : (Fin (q₀ + 2) ↪o Fin n) × Fin (q₀ + 2) × Fin (q₀ + 2) →
      Fin (q₀ + 1) × (Fin (q₀ + 1) ↪o Fin n) × Fin (q₀ + 1) := fun q ↦
    if h : q.2.2 ≠ q.2.1 then
      (Classical.choose (Fin.exists_succAbove_eq h), removeOrderEmb q.1 q.2.2,
       Classical.choose (Fin.exists_succAbove_eq h.symm))
    else (0, I, 0)
  have hΦ : ∀ (q : (Fin (q₀ + 2) ↪o Fin n) × Fin (q₀ + 2) × Fin (q₀ + 2)) (h : q.2.2 ≠ q.2.1),
      Φ q = (Classical.choose (Fin.exists_succAbove_eq h), removeOrderEmb q.1 q.2.2,
        Classical.choose (Fin.exists_succAbove_eq h.symm)) := fun q h ↦ by simp [Φ, h]
  symm; refine Finset.sum_nbij Φ ?_ ?_ ?_ ?_
  · intro q hq; obtain ⟨hrem, hne⟩ := (Finset.mem_filter.mp hq).2; rw [hΦ q hne]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hKI ↦ hne ((removeOrderEmb_eq_iff_eq q.1 q.2.2 q.2.1).mp (hKI.trans hrem.symm)), ?_⟩
    rw [← hrem]
    exact (removeOrderEmb_comm_pair q.1 (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      (Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)) hne.symm).1
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨hrem₁, hne₁⟩ := (Finset.mem_filter.mp hq₁).2
    obtain ⟨hrem₂, hne₂⟩ := (Finset.mem_filter.mp hq₂).2
    rw [hΦ q₁ hne₁, hΦ q₂ hne₂] at heq
    have hr₁ := Classical.choose_spec (Fin.exists_succAbove_eq hne₁)
    have hs₁ := Classical.choose_spec (Fin.exists_succAbove_eq hne₁.symm)
    have hr₂ := Classical.choose_spec (Fin.exists_succAbove_eq hne₂)
    have hs₂ := Classical.choose_spec (Fin.exists_succAbove_eq hne₂.symm)
    have hr_eq := congrArg Prod.fst heq
    have hK_eq := congrArg (fun p ↦ p.2.1) heq
    have hs_eq := congrArg (fun p ↦ p.2.2) heq
    dsimp only at hr_eq hK_eq hs_eq
    have hLa_eq : q₁.1 q₁.2.1 = q₂.1 q₂.2.1 := by
      have h1 : removeOrderEmb q₁.1 q₁.2.2
          (Classical.choose (Fin.exists_succAbove_eq hne₁.symm)) = q₁.1 q₁.2.1 := by
        rw [removeOrderEmb_apply, hs₁]
      have h2 : removeOrderEmb q₂.1 q₂.2.2
          (Classical.choose (Fin.exists_succAbove_eq hne₂.symm)) = q₂.1 q₂.2.1 := by
        rw [removeOrderEmb_apply, hs₂]
      rw [← h1, ← h2, hK_eq, hs_eq]
    obtain ⟨hL_eq, ha_eq⟩ := eq_of_removeOrderEmb_eq_of_apply_eq (hrem₁.trans hrem₂.symm) hLa_eq
    exact Prod.ext hL_eq (Prod.ext ha_eq
      (hr₁.symm.trans ((congrArg₂ Fin.succAbove ha_eq hr_eq).trans hr₂)))
  · intro p hp; obtain ⟨hKI, hrem_p⟩ := (Finset.mem_filter.mp hp).2
    have hKs_not : p.2.1 p.2.2 ∉ Set.range I := by
      rintro ⟨u, hu⟩
      have hmem_rem : p.2.1 p.2.2 ∉ Set.range (removeOrderEmb I p.1) := by
        rw [← hrem_p]; rintro ⟨m, hm⟩
        exact Fin.succAbove_ne p.2.2 m (p.2.1.injective (by rwa [removeOrderEmb_apply] at hm))
      have hu_eq : u = p.1 := by
        by_contra hup; obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hup
        exact hmem_rem ⟨m, by rw [removeOrderEmb_apply]; exact hu⟩
      subst hu_eq; exact hKI (eq_of_removeOrderEmb_eq_of_apply_eq hrem_p hu.symm).1
    obtain ⟨⟨L, a⟩, ⟨hLa_rem, hLa_val⟩, _⟩ := exists_unique_insert_orderEmb I hKs_not
    let t : Fin (q₀ + 2) := a.succAbove p.1; have hne : t ≠ a := Fin.succAbove_ne a p.1
    have hr_ch : Classical.choose (Fin.exists_succAbove_eq hne) = p.1 :=
      Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
    have hs := Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)
    have hrem_Lt : removeOrderEmb (removeOrderEmb L t)
        (Classical.choose (Fin.exists_succAbove_eq hne.symm)) = removeOrderEmb I p.1 := by
      rw [← hLa_rem]; exact (removeOrderEmb_comm_pair L rfl hs hne.symm).1
    obtain ⟨hK_eq, hs_eq⟩ := eq_of_removeOrderEmb_eq_of_apply_eq (hrem_Lt.trans hrem_p.symm)
      (by rw [removeOrderEmb_apply, hs, hLa_val])
    refine ⟨(L, a, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLa_rem, hne⟩, ?_⟩
    rw [hΦ (L, a, t) hne]; exact Prod.ext hr_ch (Prod.ext hK_eq hs_eq)
  · intro q hq; obtain ⟨hrem, hne⟩ := (Finset.mem_filter.mp hq).2; rw [hΦ q hne]
    have hr := Classical.choose_spec (Fin.exists_succAbove_eq hne)
    have hs := Classical.choose_spec (Fin.exists_succAbove_eq hne.symm)
    dsimp only
    rw [show removeOrderEmb q.1 q.2.2
          (Classical.choose (Fin.exists_succAbove_eq hne.symm)) = q.1 q.2.1 from by
        rw [removeOrderEmb_apply, hs],
      show I (Classical.choose (Fin.exists_succAbove_eq hne)) = q.1 q.2.2 from by
        rw [← hrem, removeOrderEmb_apply, hr], ← neg_smul]; congr 1
    rw [← (removeOrderEmb_comm_pair q.1 hr hs hne.symm).2, pow_succ]; ring

/-- **Coordinate Weitzenböck–Kodaira identity**: for any tuple `w` of global scalar distributions
indexed by `Fin (q₀ + 1) ↪o Fin n`, `(∂̄ ϑ + ϑ ∂̄) w = □₀ w` coefficientwise, where
`□₀ = ∑ j, ∂_{z_j} ∂_{\bar z_j}` is the complex quarter-Laplacian. -/
theorem distDbar_distDbarAdj_add_distDbarAdj_distDbar {n q₀ : ℕ}
    (w : (Fin (q₀ + 1) ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (I : Fin (q₀ + 1) ↪o Fin n) :
    distDbar (distDbarAdj w) I + distDbarAdj (distDbar w) I =
      ∑ j : Fin n, distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (w I)) := by
  have hdiag :
      (∑ r : Fin (q₀ + 1),
        distWirtingerDerivCLM n (I r) (distConjWirtingerDerivCLM n (I r) (w I))) +
      (∑ j ∈ (Finset.univ : Finset (Fin n)) \ orderEmbToFinset I,
        distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (w I))) =
      ∑ j : Fin n, distWirtingerDerivCLM n j (distConjWirtingerDerivCLM n j (w I)) := by
    rw [← Finset.sum_image (f := fun j ↦ distWirtingerDerivCLM n j
        (distConjWirtingerDerivCLM n j (w I))) (fun a _ b _ h ↦ I.injective h),
      ← orderEmbToFinset_def, add_comm, Finset.sum_sdiff (Finset.subset_univ (orderEmbToFinset I))]
  rw [distDbar_distDbarAdj_split, distDbarAdj_distDbar_split, add_add_add_comm, hdiag,
    distDbar_weitzenbock_offDiag_cancel, add_zero]

end ScalarDistWeitzenbock

/-! ### Part 2: Coordinate Half-Space `∂̄`-Solver via Parametrix + Weighted `L²` -/

section HalfSpaceCoordSolver

private lemma wirtingerDeriv_eq_conj_conjWirtingerDeriv {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (v : EuclideanSpace ℂ (Fin n)) :
    TauCeti.wirtingerDeriv f z v =
      starRingEnd ℂ (TauCeti.conjWirtingerDeriv (fun y ↦ starRingEnd ℂ (f y)) z v) := by
  have hc : HasFDerivAt (fun y ↦ starRingEnd ℂ (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt
  apply Complex.ext
  · simp [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hc.fderiv]
  · simp [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hc.fderiv]; ring

private lemma contDiffOn_wirtingerDeriv_apply {n : ℕ} {m k : WithTop ℕ∞}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} {s : Set (EuclideanSpace ℂ (Fin n))}
    (hg : ContDiffOn ℝ k g s) (hs : IsOpen s) (hmk : m + 1 ≤ k)
    (v : EuclideanSpace ℂ (Fin n)) :
    ContDiffOn ℝ m (fun z ↦ TauCeti.wirtingerDeriv g z v) s := by
  have h1 : ContDiffOn ℝ k (fun y ↦ starRingEnd ℂ (g y)) s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  refine (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
    (h1.conjWirtingerDeriv_apply_of_isOpen hs hmk v)).congr fun z hz ↦ ?_
  have h1k : (1 : WithTop ℕ∞) ≤ k := (le_add_left le_rfl).trans hmk
  exact wirtingerDeriv_eq_conj_conjWirtingerDeriv
    (((hg.of_le h1k).differentiableOn one_ne_zero z hz).differentiableAt (hs.mem_nhds hz)) v

private lemma integral_mul_conjWirtingerDeriv_eq_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (EuclideanSpace ℂ (Fin n))))
    (φ : 𝓓(Ω, ℂ)) (j : Fin n) :
    ∫ z, u z * TauCeti.conjWirtingerDeriv (φ : EuclideanSpace ℂ (Fin n) → ℂ) z
        (EuclideanSpace.single j 1) =
      -∫ z, TauCeti.conjWirtingerDeriv u z (EuclideanSpace.single j 1) * φ z := by
  classical
  let E := EuclideanSpace ℂ (Fin n); let v : E := EuclideanSpace.single j 1
  let w : E → ℂ := fun z ↦ if z ∈ Ω then u z * φ z else 0
  have hw_eq : EqOn w (fun z ↦ u z * φ z) (Ω : Set E) := fun z hz ↦ by
    dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hw_c1 : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z ∈ (Ω : Set E)
    · exact ((hu.contDiffAt (Ω.isOpen.mem_nhds hz)).mul
        (φ.contDiff.of_le (by simp)).contDiffAt).congr_of_eventuallyEq
          (hw_eq.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (φ.tsupport_subset hm)]
        with y hy
      by_cases hyΩ : y ∈ Ω <;> simp [w, hy]
  have hwc : HasCompactSupport w := φ.hasCompactSupport.mono fun z hz hφ0 ↦ by
    simp only [w, Function.mem_support] at hz
    split_ifs at hz with hΩ
    · exact hz (by simp [hφ0])
    · exact hz rfl
  have hpt : ∀ z : E, TauCeti.conjWirtingerDeriv w z v =
      u z * TauCeti.conjWirtingerDeriv (φ : E → ℂ) z v +
        TauCeti.conjWirtingerDeriv u z v * φ z := fun z ↦ by
    by_cases hz : z ∈ tsupport (φ : E → ℂ)
    · have hev : w =ᶠ[𝓝 z] fun y ↦ u y * φ y :=
        hw_eq.eventuallyEq_of_mem (Ω.isOpen.mem_nhds (φ.tsupport_subset hz))
      have huz := (hu.differentiableOn one_ne_zero z (φ.tsupport_subset hz)).differentiableAt
        (Ω.isOpen.mem_nhds (φ.tsupport_subset hz))
      rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_fun_mul huz
        (φ.contDiff.differentiable (by simp) z), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm (φ z)]
    · have hφ0 : (φ : E → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have hw0 : w =ᶠ[𝓝 z] 0 := hφ0.mono fun y hy ↦ by by_cases hyΩ : y ∈ Ω <;> simp [w, hy]
      rw [hw0.conjWirtingerDeriv_eq, hφ0.conjWirtingerDeriv_eq, hφ0.self_of_nhds,
        show (0 : E → ℂ) = fun _ ↦ (0 : ℂ) from rfl,
        (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]; simp
  let ψ : 𝓓(Ω, ℂ) := TestFunction.conjWirtingerDerivCLM Ω v φ
  have hint1 : Integrable (fun z ↦ u z * TauCeti.conjWirtingerDeriv (φ : E → ℂ) z v) volume := by
    rw [show (fun z ↦ u z * TauCeti.conjWirtingerDeriv (φ : E → ℂ) z v) = fun z ↦ u z * ψ z from
      funext fun z ↦ by simp [ψ]]
    exact locallyIntegrableOn_integrable_mul_right
      (hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
      ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
  have hint2 : Integrable (fun z ↦ TauCeti.conjWirtingerDeriv u z v * φ z) volume :=
    locallyIntegrableOn_integrable_mul_right
      (((hu.conjWirtingerDeriv_apply_of_isOpen Ω.isOpen (m := 0) (by norm_num) v).continuousOn
        ).locallyIntegrableOn Ω.isOpen.measurableSet)
      φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have hzero := integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    hw_c1 hwc v
  simp_rw [hpt] at hzero; rw [integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

private lemma integral_mul_wirtingerDeriv_eq_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu : ContDiffOn ℝ 1 u (Ω : Set (EuclideanSpace ℂ (Fin n))))
    (φ : 𝓓(Ω, ℂ)) (j : Fin n) :
    ∫ z, u z * TauCeti.wirtingerDeriv (φ : EuclideanSpace ℂ (Fin n) → ℂ) z
        (EuclideanSpace.single j 1) =
      -∫ z, TauCeti.wirtingerDeriv u z (EuclideanSpace.single j 1) * φ z := by
  let E := EuclideanSpace ℂ (Fin n); let v : E := EuclideanSpace.single j 1
  let φ' : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ
  have hφ'_fun : (φ' : E → ℂ) = fun y ↦ starRingEnd ℂ (φ y) := funext fun _ ↦ rfl
  have hu' : ContDiffOn ℝ 1 (fun y ↦ starRingEnd ℂ (u y)) (Ω : Set E) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hu
  have hibp := congrArg (starRingEnd ℂ) (integral_mul_conjWirtingerDeriv_eq_neg hu' φ' j)
  rw [← integral_conj, map_neg, ← integral_conj] at hibp
  have hL : (∫ z, starRingEnd ℂ (starRingEnd ℂ (u z) *
        TauCeti.conjWirtingerDeriv (φ' : E → ℂ) z v)) =
      ∫ z, u z * TauCeti.wirtingerDeriv (φ : E → ℂ) z v :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [map_mul, Complex.conj_conj, hφ'_fun,
        ← wirtingerDeriv_eq_conj_conjWirtingerDeriv (φ.contDiff.differentiable (by simp) z) v])
  have hR : (∫ z, starRingEnd ℂ (TauCeti.conjWirtingerDeriv (fun y ↦ starRingEnd ℂ (u y)) z v *
        φ' z)) = ∫ z, TauCeti.wirtingerDeriv u z v * φ z :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      by_cases hz : z ∈ tsupport (φ : E → ℂ)
      · have huz := (hu.differentiableOn one_ne_zero z (φ.tsupport_subset hz)).differentiableAt
          (Ω.isOpen.mem_nhds (φ.tsupport_subset hz))
        rw [map_mul, show φ' z = starRingEnd ℂ (φ z) from rfl, Complex.conj_conj,
          wirtingerDeriv_eq_conj_conjWirtingerDeriv huz v]
      · simp [show φ' z = starRingEnd ℂ (φ z) from rfl, image_eq_zero_of_notMem_tsupport hz])
  rw [hL, hR] at hibp; exact hibp

private lemma distWirtingerDeriv_eq_integral_of_smooth {n : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {u : GlobalScalarDist n}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : ContDiffOn ℝ 1 g (Ω : Set (EuclideanSpace ℂ (Fin n))))
    (hrep : ∀ φ : 𝓓(Ω, ℂ), u (TestFunction.monoCLMℂ φ) = ∫ z, g z * φ z)
    (j : Fin n) (φ : 𝓓(Ω, ℂ)) :
    distWirtingerDerivCLM n j u (TestFunction.monoCLMℂ φ) =
      ∫ z, TauCeti.wirtingerDeriv g z (EuclideanSpace.single j 1) * φ z := by
  let E := EuclideanSpace ℂ (Fin n); let v : E := EuclideanSpace.single j 1
  have hsub : Function.support (fun z ↦ TauCeti.wirtingerDeriv (φ : E → ℂ) z v) ⊆
      tsupport (φ : E → ℂ) := fun z hz ↦ by
    by_contra hnot
    have hev : (φ : E → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hz (by
      change TauCeti.wirtingerDeriv (φ : E → ℂ) z v = 0
      rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply,
        show (0 : E → ℂ) = fun _ ↦ (0 : ℂ) from rfl, fderiv_const_apply]; simp)
  let ψ : 𝓓(Ω, ℂ) :=
    ⟨fun z ↦ TauCeti.wirtingerDeriv (φ : E → ℂ) z v,
      contDiffOn_univ.mp (contDiffOn_wirtingerDeriv_apply φ.contDiff.contDiffOn isOpen_univ
        (by simp) v),
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact hsub,
      (closure_minimal hsub (isClosed_tsupport _)).trans φ.tsupport_subset⟩
  have hmono : testWirtingerDerivCLM n j (TestFunction.monoCLMℂ φ) = TestFunction.monoCLMℂ ψ := by
    ext z
    rw [testWirtingerDerivCLM_apply, TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤),
      show ((TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) = (φ : E → ℂ) from
        funext fun w ↦ TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) φ w]; rfl
  rw [distWirtingerDerivCLM_apply, hmono, hrep ψ]
  change -(∫ z, g z * TauCeti.wirtingerDeriv (φ : E → ℂ) z v) = _
  rw [integral_mul_wirtingerDeriv_eq_neg hg φ j, neg_neg]

private lemma distConjWirtingerDeriv_eq_integral_of_smooth {n : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {u : GlobalScalarDist n}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : ContDiffOn ℝ 1 g (Ω : Set (EuclideanSpace ℂ (Fin n))))
    (hrep : ∀ φ : 𝓓(Ω, ℂ), u (TestFunction.monoCLMℂ φ) = ∫ z, g z * φ z)
    (j : Fin n) (φ : 𝓓(Ω, ℂ)) :
    distConjWirtingerDerivCLM n j u (TestFunction.monoCLMℂ φ) =
      ∫ z, TauCeti.conjWirtingerDeriv g z (EuclideanSpace.single j 1) * φ z := by
  let ψ : 𝓓(Ω, ℂ) := TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single j 1) φ
  have hmono : testConjWirtingerDerivCLM n j (TestFunction.monoCLMℂ φ) =
      TestFunction.monoCLMℂ ψ := by
    ext z
    rw [testConjWirtingerDerivCLM_apply, TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤),
      TestFunction.conjWirtingerDerivCLM_apply,
      show ((TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
        EuclideanSpace ℂ (Fin n) → ℂ) = (φ : EuclideanSpace ℂ (Fin n) → ℂ) from
        funext fun w ↦ TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) φ w]
  rw [distConjWirtingerDerivCLM_apply, hmono, hrep ψ,
    show (∫ z, g z * ψ z) = ∫ z, g z * TauCeti.conjWirtingerDeriv
      (φ : EuclideanSpace ℂ (Fin n) → ℂ) z (EuclideanSpace.single j 1) from
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only [ψ]; rw [TestFunction.conjWirtingerDerivCLM_apply]),
    integral_mul_conjWirtingerDeriv_eq_neg hg φ j, neg_neg]

private lemma eqOn_zero_of_integral_mul_testFun_eq_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ContinuousOn f (Ω : Set (EuclideanSpace ℂ (Fin n))))
    (hzero : ∀ φ : 𝓓(Ω, ℂ), ∫ z, f z * φ z = 0) :
    ∀ z ∈ (Ω : Set (EuclideanSpace ℂ (Fin n))), f z = 0 := by
  have hae : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℂ (Fin n)))] 0 := by
    have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn Ω.isOpen.measurableSet) fun g hg hgc hgs ↦ by
      let φ : 𝓓(Ω, ℂ) := ⟨fun z ↦ (g z : ℂ), Complex.ofRealCLM.contDiff.comp hg,
        hgc.comp_left Complex.ofReal_zero, (tsupport_comp_subset Complex.ofReal_zero g).trans hgs⟩
      rw [show (fun z ↦ g z • f z) = fun z ↦ f z * φ z from
        funext fun z ↦ by change (g z : ℂ) * f z = f z * (g z : ℂ); ring]
      exact hzero φ
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hz] with z hz hzΩ; exact hz hzΩ
  exact fun z hz ↦ Measure.eqOn_open_of_ae_eq hae Ω.isOpen hf continuousOn_const hz

private lemma smooth_polyGrowth_remainder_form {n q₀ : ℕ} (hn : 1 ≤ n)
    (g : (Fin (q₀ + 2) ↪o Fin n) → EuclideanSpace ℂ (Fin n) → ℂ)
    (hg_sm : ∀ K, ContDiffOn ℝ ∞ (g K)
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))))
    (hg_bd : ∀ K (R : ℝ), 0 ≤ R → ∃ C ≥ 0, ∃ N : ℕ,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R ∩
        (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
        ‖g K z‖ ≤ C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N) ∧
        ∀ j : Fin n, ‖TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single j (1 : ℂ))‖ ≤
          C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N))
    (r : (Fin (q₀ + 1) ↪o Fin n) → EuclideanSpace ℂ (Fin n) → ℂ)
    (hr_sm : ∀ I, ContDiff ℝ ∞ (r I)) :
    let Ω := complexUpperHalfSpace n hn
    let f : DolbeaultForm n (q₀ + 1) := fun I z ↦
      (∑ K : Fin (q₀ + 2) ↪o Fin n, ∑ s : Fin (q₀ + 2),
        if removeOrderEmb K s = I then
          (-1 : ℂ) ^ (s : ℕ) * TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ))
        else 0) - r I z
    (∀ I, ContDiffOn ℝ ∞ (f I) (Ω : Set (EuclideanSpace ℂ (Fin n)))) ∧
    ∃ (C : ℕ → ℝ) (N : ℕ → ℕ), (∀ k, 0 ≤ C k) ∧
      ∀ k : ℕ, ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩
        (Ω : Set (EuclideanSpace ℂ (Fin n))),
        ∀ I : Fin (q₀ + 1) ↪o Fin n,
          ‖f I z‖ ≤ C k * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ (N k)) := by
  classical
  intro Ω f
  refine ⟨fun I ↦ (ContDiffOn.sum fun K _ ↦ ContDiffOn.sum fun s _ ↦ ?_).sub (hr_sm I).contDiffOn,
    ?_⟩
  · by_cases hrem : removeOrderEmb K s = I
    · simp only [hrem, ↓reduceIte]
      exact contDiffOn_const.mul (contDiffOn_wirtingerDeriv_apply (hg_sm K) Ω.isOpen (by simp) _)
    · simp only [hrem, ↓reduceIte]; exact contDiffOn_const
  · have hball_k : ∀ k : ℕ, ∃ C ≥ 0, ∃ N : ℕ,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩ (Ω : Set _),
          ∀ I : Fin (q₀ + 1) ↪o Fin n,
            ‖f I z‖ ≤ C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N) := fun k ↦ by
      have hg_k : ∀ K : Fin (q₀ + 2) ↪o Fin n, ∃ C ≥ 0, ∃ N : ℕ,
          ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩ (Ω : Set _),
            ∀ j : Fin n, ‖TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single j (1 : ℂ))‖ ≤
              C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N) := fun K ↦ by
        obtain ⟨C, hC0, N, hCN⟩ := hg_bd K (k + 1 : ℝ) (by positivity)
        exact ⟨C, hC0, N, fun z hz ↦ (hCN z hz).2⟩
      choose Cg hCg0 Ng hCg using hg_k
      have hr_k : ∀ I : Fin (q₀ + 1) ↪o Fin n, ∃ M ≥ 0,
          ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ), ‖r I z‖ ≤ M := fun I ↦ by
        obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n))
          (k + 1 : ℝ)).image_of_continuousOn (hr_sm I).continuous.norm.continuousOn).bddAbove
        exact ⟨max M 0, le_max_right _ _, fun z hz ↦ (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
      choose Mr hMr0 hMr using hr_k
      let N : ℕ := Finset.univ.sup Ng
      let C₁ : ℝ := ∑ K : Fin (q₀ + 2) ↪o Fin n, ((q₀ + 2 : ℕ) : ℝ) * (2 * Cg K)
      let C₂ : ℝ := ∑ I : Fin (q₀ + 1) ↪o Fin n, Mr I
      refine ⟨C₁ + C₂, add_nonneg (Finset.sum_nonneg fun K _ ↦ by have := hCg0 K; positivity)
        (Finset.sum_nonneg fun I _ ↦ hMr0 I), N, fun z hz I ↦ ?_⟩
      set y : ℝ := (z.ofLp ⟨n - 1, by omega⟩).im; have hy_pos : 0 < y := hz.2
      have hpow_le : ∀ K, 1 + y⁻¹ ^ (Ng K) ≤ 2 * (1 + y⁻¹ ^ N) := fun K ↦ by
        have hnn : 0 ≤ y⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hy_pos.le) N
        by_cases h1 : 1 ≤ y⁻¹
        · linarith [pow_le_pow_right₀ h1 (Finset.le_sup (f := Ng) (Finset.mem_univ K))]
        · linarith [pow_le_one₀ (n := Ng K) (inv_nonneg.mpr hy_pos.le) (le_of_not_ge h1)]
      have hsum_bd : ‖∑ K : Fin (q₀ + 2) ↪o Fin n, ∑ s : Fin (q₀ + 2),
          if removeOrderEmb K s = I then (-1 : ℂ) ^ (s : ℕ) *
            TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ)) else 0‖ ≤
          C₁ * (1 + y⁻¹ ^ N) := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun K _ ↦ (norm_sum_le _ _).trans ?_
        calc ∑ s : Fin (q₀ + 2), _ ≤ ∑ _s : Fin (q₀ + 2), (2 * Cg K) * (1 + y⁻¹ ^ N) :=
              Finset.sum_le_sum fun s _ ↦ by
                by_cases hrem : removeOrderEmb K s = I
                · simp only [hrem, ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                    one_mul]
                  exact (hCg K z hz (K s)).trans
                    (by linarith [mul_le_mul_of_nonneg_left (hpow_le K) (hCg0 K)])
                · simp only [hrem, ↓reduceIte, norm_zero]; have := hCg0 K; positivity
          _ = ((q₀ + 2 : ℕ) : ℝ) * (2 * Cg K) * (1 + y⁻¹ ^ N) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hr_bd : ‖r I z‖ ≤ C₂ * (1 + y⁻¹ ^ N) := by
        have h1 : 1 ≤ 1 + y⁻¹ ^ N := by linarith [pow_nonneg (inv_nonneg.mpr hy_pos.le) N]
        have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun J _ ↦ hMr0 J
        exact (hMr I z hz.1).trans ((Finset.single_le_sum (fun J _ ↦ hMr0 J)
          (Finset.mem_univ I)).trans (by simpa using mul_le_mul_of_nonneg_left h1 hC₂0))
      exact (norm_sub_le _ _).trans (by linarith)
    choose C hC0 N hCN using hball_k; exact ⟨C, N, hC0, hCN⟩

private lemma exists_distDbar_eq_of_smooth_polyGrowth_halfSpace {n q₀ : ℕ} (hn : 1 ≤ n)
    (hqn : q₀ + 1 ≤ n) (f : DolbeaultForm n (q₀ + 1))
    (hf_sm : ∀ I, ContDiffOn ℝ ∞ (f I)
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))))
    (hf_closed : IsClosedDolbeaultFormOn
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))) f)
    {C : ℕ → ℝ} {N : ℕ → ℕ} (hC0 : ∀ k, 0 ≤ C k)
    (hCN : ∀ k : ℕ, ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩
      (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
      ∀ I : Fin (q₀ + 1) ↪o Fin n,
        ‖f I z‖ ≤ C k * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ (N k))) :
    ∃ S₁ : (Fin q₀ ↪o Fin n) → GlobalScalarDist n,
      ∀ I : Fin (q₀ + 1) ↪o Fin n, ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        distDbar S₁ I (TestFunction.monoCLMℂ φ) = ∫ z, f I z * φ z := by
  let Ω := complexUpperHalfSpace n hn; let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨ρ, _, _, hρ_comp, hρ_int, hρ_lb⟩ := exists_psh_growth_weight_halfSpace hn C hC0 N
  obtain ⟨u_weak, hu_weak, hu_int_pi, _⟩ := exists_weak_dbar_solution_smooth_compound_l2
    (isPseudoconvex_complexUpperHalfSpace n hn) (hρ_comp q₀ hqn) hf_closed
    (hρ_int q₀ hqn f (fun I ↦ (hf_sm I).of_le (by simp)) hCN)
  let u : DolbeaultForm n q₀ := unliftDolbeaultForm u_weak
  have hmp := measurePreserving_piMeasEquiv n
  have hpre : (piMeasEquiv n) ⁻¹' (piEquiv n '' (Ω : Set E)) = (Ω : Set E) :=
    Set.preimage_image_eq _ (piEquiv n).injective
  have hu_meas : ∀ J : Fin q₀ ↪o Fin n, AEStronglyMeasurable (u J) (volume.restrict (Ω : Set E)) :=
    fun J ↦ by
      have hloc := hu_weak.1 (orderEmbToFinset J) (orderEmbToFinset_mem_powersetCard J)
      have hmp_res : MeasurePreserving (piMeasEquiv n) (volume.restrict (Ω : Set E))
          ((piMeasure n).restrict (piEquiv n '' (Ω : Set E))) := by
        simpa only [hpre] using hmp.restrict_preimage_emb (piMeasEquiv n).measurableEmbedding
          (piEquiv n '' (Ω : Set E))
      exact hloc.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving
  have hu_int : IntegrableOn (weightedL2Density ρ u) (Ω : Set E) volume := by
    have hcomp := (hmp.integrableOn_comp_preimage (piMeasEquiv n).measurableEmbedding
      (s := piEquiv n '' (Ω : Set E))).mpr hu_int_pi
    rw [hpre] at hcomp; refine hcomp.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply]; rw [weightedL2Density_apply]
    have hsum : (∑ K ∈ powersetCard q₀ (Finset.univ : Finset (Fin n)),
        ‖u_weak K (piEquiv n z)‖ ^ 2) = ∑ J : Fin q₀ ↪o Fin n, ‖u J z‖ ^ 2 := by
      rw [← Finset.sum_attach (powersetCard q₀ (Finset.univ : Finset (Fin n)))]
      exact (Fintype.sum_equiv (orderEmbEquivPowersetCard n q₀) _ _ fun _ ↦ rfl).symm
    rw [show (piMeasEquiv n) z = piEquiv n z from rfl, hsum, (piEquiv n).symm_apply_apply z]
  choose S₁ hS₁ using fun J ↦ exists_global_dist_extension_of_weighted_l2_density hn hρ_lb
    hu_meas hu_int J
  refine ⟨S₁, fun I φ ↦ ?_⟩
  let η : (Fin n → ℂ) → ℂ := fun w ↦ φ ((piEquiv n).symm w)
  have hη_sub : tsupport η ⊆ piEquiv n '' (Ω : Set E) := by
    rw [show tsupport η = (piEquiv n).symm ⁻¹' tsupport (φ : E → ℂ) from
      tsupport_comp_eq_preimage (φ : E → ℂ) (piEquiv n).symm.toHomeomorph]
    exact fun w hw ↦ ⟨(piEquiv n).symm w, φ.tsupport_subset hw, (piEquiv n).apply_symm_apply w⟩
  have hw_eq := hu_weak.2.2 η (φ.contDiff.comp ((piEquiv n).symm.contDiff.restrict_scalars ℝ))
    (φ.hasCompactSupport.comp_homeomorph (piEquiv n).symm.toHomeomorph) hη_sub
    (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I)
  have hLHS : (∫ w, liftDolbeaultForm f (orderEmbToFinset I) w * η w ∂(piMeasure n)) =
      ∫ z, f I z * φ z := by
    rw [← hmp.integral_comp' (g := fun w ↦ liftDolbeaultForm f (orderEmbToFinset I) w * η w)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change liftDolbeaultForm f (orderEmbToFinset I) (piEquiv n z) *
      φ ((piEquiv n).symm (piEquiv n z)) = f I z * φ z
    rw [liftDolbeaultForm_orderEmbToFinset, (piEquiv n).symm_apply_apply]
  have hRHS_term : ∀ r : Fin (q₀ + 1),
      (∫ w, u_weak ((orderEmbToFinset I).erase (I r)) w *
          TauCeti.conjWirtingerDeriv η w (Pi.single (I r) 1) ∂(piMeasure n)) =
        -distConjWirtingerDerivCLM n (I r) (S₁ (removeOrderEmb I r)) (TestFunction.monoCLMℂ φ) := by
    intro r
    let ψ : 𝓓(Ω, ℂ) := TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single (I r) 1) φ
    have hmono : testConjWirtingerDerivCLM n (I r) (TestFunction.monoCLMℂ φ) =
        TestFunction.monoCLMℂ ψ := by
      ext z
      rw [testConjWirtingerDerivCLM_apply, TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤),
        TestFunction.conjWirtingerDerivCLM_apply,
        show ((TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) = (φ : E → ℂ) from
          funext fun w ↦ TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) φ w]
    rw [distConjWirtingerDerivCLM_apply, neg_neg, hmono, hS₁ (removeOrderEmb I r) ψ,
      ← hmp.integral_comp' (g := fun w ↦ u_weak ((orderEmbToFinset I).erase (I r)) w *
        TauCeti.conjWirtingerDeriv η w (Pi.single (I r) 1)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) fun z hz ↦ by
        have hd : TauCeti.conjWirtingerDeriv η (piEquiv n z) (Pi.single (I r) 1) = 0 := by
          rw [conjWirtingerDeriv_comp_piEquiv_symm, dbarCoord_def,
            ← TestFunction.conjWirtingerDerivCLM_apply Ω (EuclideanSpace.single (I r) 1) φ z]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hz (ψ.tsupport_subset hm)
        change u_weak ((orderEmbToFinset I).erase (I r)) (piEquiv n z) *
          TauCeti.conjWirtingerDeriv η (piEquiv n z) (Pi.single (I r) 1) = 0
        rw [hd, mul_zero]]
    refine setIntegral_congr_ae Ω.isOpen.measurableSet (.of_forall fun z _ ↦ ?_)
    change u_weak ((orderEmbToFinset I).erase (I r)) (piEquiv n z) *
      TauCeti.conjWirtingerDeriv η (piEquiv n z) (Pi.single (I r) 1) =
      u (removeOrderEmb I r) z * ψ z
    rw [← orderEmbToFinset_removeOrderEmb I r, conjWirtingerDeriv_comp_piEquiv_symm, dbarCoord_def,
      TestFunction.conjWirtingerDerivCLM_apply]; rfl
  rw [hLHS, orderEmbToFinset_def, Finset.sum_image (fun a _ b _ h ↦ I.injective h)] at hw_eq
  have hsum : (∑ r : Fin (q₀ + 1), (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < I r} *
      ∫ w, u_weak ((orderEmbToFinset I).erase (I r)) w *
        TauCeti.conjWirtingerDeriv η w (Pi.single (I r) 1) ∂(piMeasure n)) =
      ∑ r : Fin (q₀ + 1), (-1 : ℂ) ^ (r : ℕ) *
        (-distConjWirtingerDerivCLM n (I r) (S₁ (removeOrderEmb I r)) (TestFunction.monoCLMℂ φ)) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [card_filter_lt_orderEmbToFinset I r, hRHS_term r]
  rw [← orderEmbToFinset_def, hsum] at hw_eq; rw [hw_eq]
  simp only [distDbar, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- **Coordinate distributional `∂̄`-solver on the complex upper half-space**: for `1 ≤ n` and
`q₀ + 1 ≤ n`, every tuple `T` of global scalar distributions on `EuclideanSpace ℂ (Fin n)`
indexed by `Fin (q₀ + 1) ↪o Fin n` that is `∂̄`-closed on `complexUpperHalfSpace n hn` admits a
tuple `S` of global scalar distributions indexed by `Fin q₀ ↪o Fin n` solving `distDbar S = T` on
`complexUpperHalfSpace n hn`. -/
theorem exists_distDbar_eq_on_halfSpace {n q₀ : ℕ} (hn : 1 ≤ n) (hqn : q₀ + 1 ≤ n)
    (T : (Fin (q₀ + 1) ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (hclosed : ∀ K : Fin (q₀ + 2) ↪o Fin n, ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
      distDbar T K (TestFunction.monoCLMℂ φ) = 0) :
    ∃ S : (Fin q₀ ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ),
      ∀ I : Fin (q₀ + 1) ↪o Fin n, ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        distDbar S I (TestFunction.monoCLMℂ φ) = T I (TestFunction.monoCLMℂ φ) := by
  classical
  let Ω := complexUpperHalfSpace n hn; let E := EuclideanSpace ℂ (Fin n)
  let W : (Fin (q₀ + 1) ↪o Fin n) → GlobalScalarDist n := fun I ↦ parametrixConvDistCLM n (T I)
  have hweit (I : Fin (q₀ + 1) ↪o Fin n) :
      T I - distDbar (distDbarAdj W) I =
        distDbarAdj (distDbar W) I - remainderDistCLM n (T I) := by
    have h3 := (distDbar_distDbarAdj_add_distDbarAdj_distDbar W I).trans
      (sum_distWirtingerDeriv_conjWirtingerDeriv_parametrixConvDistCLM n hn (T I))
    exact eq_sub_of_add_eq (by
      calc T I - distDbar (distDbarAdj W) I + remainderDistCLM n (T I)
          = (T I + remainderDistCLM n (T I)) - distDbar (distDbarAdj W) I := by abel
        _ = (distDbar (distDbarAdj W) I + distDbarAdj (distDbar W) I) -
              distDbar (distDbarAdj W) I := by rw [h3]
        _ = distDbarAdj (distDbar W) I := by abel)
  have hg_ex : ∀ K : Fin (q₀ + 2) ↪o Fin n,
      ∃ g : E → ℂ, ContDiffOn ℝ ∞ g (Ω : Set E) ∧
        (∀ φ : 𝓓(Ω, ℂ), distDbar W K (TestFunction.monoCLMℂ φ) = ∫ z, g z * φ z) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ C ≥ 0, ∃ N : ℕ, ∀ z ∈ closedBall (0 : E) R ∩ (Ω : Set E),
          ‖g z‖ ≤ C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N) ∧
          ∀ j : Fin n, ‖TauCeti.wirtingerDeriv g z (EuclideanSpace.single j (1 : ℂ))‖ ≤
            C * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ N)) := fun K ↦ by
    rw [distDbar_parametrix T K]
    exact exists_smooth_polyGrowth_of_parametrixConvDist_vanish_on_halfSpace n hn
      (distDbar T K) (hclosed K)
  choose g hg_sm hg_rep hg_bd using hg_ex
  choose r hr_sm hr_rep using fun I ↦ remainderDistCLM_eq_integral_smooth n (T I)
  let f : DolbeaultForm n (q₀ + 1) := fun I z ↦
    (∑ K : Fin (q₀ + 2) ↪o Fin n, ∑ s : Fin (q₀ + 2),
      if removeOrderEmb K s = I then
        (-1 : ℂ) ^ (s : ℕ) * TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ))
      else 0) - r I z
  obtain ⟨hf_sm, C, N, hC0, hCN⟩ := smooth_polyGrowth_remainder_form hn g hg_sm hg_bd r hr_sm
  have hf_rep : ∀ (I : Fin (q₀ + 1) ↪o Fin n) (φ : 𝓓(Ω, ℂ)),
      (T I - distDbar (distDbarAdj W) I) (TestFunction.monoCLMℂ φ) = ∫ z, f I z * φ z := by
    intro I φ; rw [hweit I, sub_apply]
    have hrem_int : remainderDistCLM n (T I) (TestFunction.monoCLMℂ φ) = ∫ z, r I z * φ z := by
      rw [hr_rep I (TestFunction.monoCLMℂ φ)]
      exact integral_congr_ae (.of_forall fun z ↦ by
        dsimp only; rw [TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤)])
    have hterm_int : ∀ (K : Fin (q₀ + 2) ↪o Fin n) (s : Fin (q₀ + 2)),
        Integrable (fun z ↦ (if removeOrderEmb K s = I then (-1 : ℂ) ^ (s : ℕ) *
          TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ)) else 0) * φ z)
          volume := fun K s ↦ by
      by_cases hrem : removeOrderEmb K s = I
      · simp only [hrem, ↓reduceIte]
        exact locallyIntegrableOn_integrable_mul_right
          ((continuousOn_const.mul ((contDiffOn_wirtingerDeriv_apply (hg_sm K) Ω.isOpen (m := 0)
            (by simp) _).continuousOn)).locallyIntegrableOn Ω.isOpen.measurableSet)
          φ.continuous φ.hasCompactSupport φ.tsupport_subset
      · simp [hrem]
    have hadj_int : distDbarAdj (distDbar W) I (TestFunction.monoCLMℂ φ) =
        ∫ z, (∑ K : Fin (q₀ + 2) ↪o Fin n, ∑ s : Fin (q₀ + 2),
          if removeOrderEmb K s = I then (-1 : ℂ) ^ (s : ℕ) *
            TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ)) else 0) * φ z := by
      simp only [distDbarAdj, FunLike.coe_sum, Finset.sum_apply]; simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun K _ ↦ integrable_finsetSum _ fun s _ ↦ hterm_int K s]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ hterm_int K s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrem : removeOrderEmb K s = I
      · simp only [hrem, ↓reduceIte, smul_apply, smul_eq_mul,
          distWirtingerDeriv_eq_integral_of_smooth ((hg_sm K).of_le (by simp)) (hg_rep K) (K s) φ]
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ by ring)
      · simp [hrem]
    have hint_adj : Integrable (fun z ↦ (∑ K : Fin (q₀ + 2) ↪o Fin n, ∑ s : Fin (q₀ + 2),
        if removeOrderEmb K s = I then (-1 : ℂ) ^ (s : ℕ) *
          TauCeti.wirtingerDeriv (g K) z (EuclideanSpace.single (K s) (1 : ℂ)) else 0) * φ z)
        volume := by
      simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ fun K _ ↦ integrable_finsetSum _ fun s _ ↦ hterm_int K s
    have hint_rem : Integrable (fun z ↦ r I z * φ z) volume :=
      ((hr_sm I).continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    rw [hadj_int, hrem_int, ← integral_sub hint_adj hint_rem]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [f]; ring)
  have hf_closed : IsClosedDolbeaultFormOn (Ω : Set E) f := by
    refine ⟨fun I ↦ (hf_sm I).of_le (by simp), fun K z hz ↦ ?_⟩
    have hdbar_cont : ContinuousOn (dbar f K) (Ω : Set E) :=
      continuousOn_finsetSum _ fun s _ ↦ continuousOn_const.mul
        (((hf_sm (removeOrderEmb K s)).conjWirtingerDeriv_apply_of_isOpen Ω.isOpen (m := 0)
          (by simp) _).continuousOn)
    refine eqOn_zero_of_integral_mul_testFun_eq_zero hdbar_cont (fun φ ↦ ?_) z hz
    have hint_s : ∀ s : Fin (q₀ + 2), Integrable (fun w ↦ (-1 : ℂ) ^ (s : ℕ) *
        dbarCoord (f (removeOrderEmb K s)) (K s) w * φ w) volume := fun s ↦
      locallyIntegrableOn_integrable_mul_right
        ((continuousOn_const.mul (((hf_sm (removeOrderEmb K s)).conjWirtingerDeriv_apply_of_isOpen
          Ω.isOpen (m := 0) (by simp) _).continuousOn)).locallyIntegrableOn Ω.isOpen.measurableSet)
        φ.continuous φ.hasCompactSupport φ.tsupport_subset
    have hsum_int : (∫ w, dbar f K w * φ w) =
        distDbar (T - distDbar (distDbarAdj W)) K (TestFunction.monoCLMℂ φ) := by
      simp_rw [dbar_apply, Finset.sum_mul]
      rw [integral_finsetSum _ fun s _ ↦ hint_s s, distDbar]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Pi.sub_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [distConjWirtingerDeriv_eq_integral_of_smooth ((hf_sm _).of_le (by simp)) (hf_rep _)
        (K s) φ, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [dbarCoord_def]; ring)
    rw [hsum_int, distDbar_sub, sub_apply, hclosed K φ,
      distDbar_distDbar (distDbarAdj W) K, zero_apply, sub_zero]
  obtain ⟨S₁, hS1_dbar⟩ := exists_distDbar_eq_of_smooth_polyGrowth_halfSpace hn hqn f hf_sm
    hf_closed hC0 hCN
  refine ⟨distDbarAdj W + S₁, fun I φ ↦ ?_⟩
  rw [distDbar_add, add_apply, hS1_dbar I φ, ← hf_rep I φ, sub_apply]; ring

end HalfSpaceCoordSolver

/-! ### Part 3: Hodge Complement Duality on `Fin n` -/

section HodgeComplement

private def complOrderEmb {n b : ℕ} (J : Fin b ↪o Fin n) : Fin (n - b) ↪o Fin n :=
  ((Finset.univ : Finset (Fin n)) \ orderEmbToFinset J).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_orderEmbToFinset])

private lemma orderEmbToFinset_complOrderEmb {n b : ℕ} (J : Fin b ↪o Fin n) :
    orderEmbToFinset (complOrderEmb J) = (Finset.univ : Finset (Fin n)) \ orderEmbToFinset J :=
  orderEmbToFinset_orderEmbOfFin _ _

private lemma orderEmbToFinset_cast_trans {n a b : ℕ} (e : Fin a ≃o Fin b) (J : Fin b ↪o Fin n) :
    orderEmbToFinset (e.toOrderEmbedding.trans J) = orderEmbToFinset J := by
  ext x; simp only [orderEmbToFinset_def, Finset.mem_image, Finset.mem_univ, true_and,
    RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by simpa using hr⟩⟩

private def indexSum {n b : ℕ} (J : Fin b ↪o Fin n) : ℕ := ∑ r : Fin b, (J r : ℕ)

private lemma indexSum_eq_sum_finset {n b : ℕ} (J : Fin b ↪o Fin n) :
    indexSum J = ∑ x ∈ orderEmbToFinset J, (x : ℕ) := by
  rw [indexSum, orderEmbToFinset_def, Finset.sum_image fun a _ b _ h ↦ J.injective h]

private lemma indexSum_removeOrderEmb {n b : ℕ} (K : Fin (b + 1) ↪o Fin n) (s : Fin (b + 1)) :
    indexSum (removeOrderEmb K s) + (K s : ℕ) = indexSum K := by
  rw [indexSum_eq_sum_finset, indexSum_eq_sum_finset, orderEmbToFinset_removeOrderEmb]
  exact Finset.sum_erase_add (orderEmbToFinset K) (fun x : Fin n ↦ (x : ℕ))
    (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)

private def hodgeSign {n b : ℕ} (J : Fin b ↪o Fin n) : ℂ := (-1 : ℂ) ^ (indexSum J)

private lemma hodgeSign_sq {n b : ℕ} (J : Fin b ↪o Fin n) : hodgeSign J * hodgeSign J = 1 := by
  rw [hodgeSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private def complOrderEmbEquiv {n b : ℕ} (hb : b ≤ n) :
    (Fin b ↪o Fin n) ≃ (Fin (n - b) ↪o Fin n) where
  toFun := complOrderEmb
  invFun L := ((Finset.univ : Finset (Fin n)) \ orderEmbToFinset L).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_orderEmbToFinset]; omega)
  left_inv J := (orderEmbEquivPowersetCard n b).injective (Subtype.ext <| by
    change orderEmbToFinset _ = orderEmbToFinset J
    rw [orderEmbToFinset_orderEmbOfFin, orderEmbToFinset_complOrderEmb,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)])
  right_inv L := (orderEmbEquivPowersetCard n (n - b)).injective (Subtype.ext <| by
    change orderEmbToFinset (complOrderEmb _) = orderEmbToFinset L
    rw [orderEmbToFinset_complOrderEmb, orderEmbToFinset_orderEmbOfFin,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)])

private lemma orderEmbToFinset_complOrderEmbEquiv_symm {n b : ℕ} (hb : b ≤ n)
    (L : Fin (n - b) ↪o Fin n) :
    orderEmbToFinset ((complOrderEmbEquiv hb).symm L) =
      (Finset.univ : Finset (Fin n)) \ orderEmbToFinset L := by
  have h := congrArg orderEmbToFinset ((complOrderEmbEquiv hb).apply_symm_apply L)
  change orderEmbToFinset (complOrderEmb ((complOrderEmbEquiv hb).symm L)) = _ at h
  rw [orderEmbToFinset_complOrderEmb] at h
  rw [← h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]

private lemma complOrderEmb_remove_relation {n b q₀ : ℕ} (hq : q₀ + 1 = n - b)
    (K : Fin (b + 1) ↪o Fin n) (s : Fin (b + 1)) :
    let L : Fin (q₀ + 1) ↪o Fin n :=
      (Fin.castOrderIso hq).toOrderEmbedding.trans (complOrderEmb (removeOrderEmb K s))
    ∃ r : Fin (q₀ + 1), L r = K s ∧
      orderEmbToFinset (removeOrderEmb L r) = orderEmbToFinset (complOrderEmb K) ∧
      (s : ℕ) + (r : ℕ) = (K s : ℕ) := by
  intro L
  have hL_set : orderEmbToFinset L =
      (Finset.univ : Finset (Fin n)) \ orderEmbToFinset (removeOrderEmb K s) := by
    rw [orderEmbToFinset_cast_trans, orderEmbToFinset_complOrderEmb]
  have hKs_mem : K s ∈ orderEmbToFinset L := by
    rw [hL_set, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
    rw [orderEmbToFinset_removeOrderEmb, Finset.mem_erase] at hm; exact hm.1 rfl
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hKs_mem
  refine ⟨r, hr, ?_, ?_⟩
  · rw [orderEmbToFinset_removeOrderEmb, hr, hL_set, orderEmbToFinset_complOrderEmb,
      orderEmbToFinset_removeOrderEmb]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and]
    exact ⟨fun ⟨hne, h⟩ hxK ↦ h hne hxK,
      fun hnotK ↦ ⟨fun hEq ↦ hnotK (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩),
        fun _ hxK ↦ hnotK hxK⟩⟩
  · rw [(card_filter_lt_orderEmbToFinset K s).symm, (card_filter_lt_orderEmbToFinset L r).symm, hr]
    have hdisj : Disjoint (Finset.filter (fun i ↦ i < K s) (orderEmbToFinset K))
        (Finset.filter (fun i ↦ i < K s) (orderEmbToFinset L)) := by
      rw [Finset.disjoint_left]; intro i hiK hiL
      have h2 := (Finset.mem_filter.mp hiL).1
      rw [hL_set, Finset.mem_sdiff, orderEmbToFinset_removeOrderEmb, Finset.mem_erase] at h2
      exact h2.2 ⟨ne_of_lt (Finset.mem_filter.mp hiK).2, (Finset.mem_filter.mp hiK).1⟩
    have hunion : (Finset.filter (fun i ↦ i < K s) (orderEmbToFinset K)) ∪
        (Finset.filter (fun i ↦ i < K s) (orderEmbToFinset L)) =
        Finset.univ.filter (fun i : Fin n ↦ i < K s) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hL_set,
        Finset.mem_sdiff, orderEmbToFinset_removeOrderEmb, Finset.mem_erase]
      refine ⟨fun h ↦ h.elim (fun x ↦ x.2) (fun x ↦ x.2), fun hlt ↦ ?_⟩
      by_cases hiK : i ∈ orderEmbToFinset K
      · exact Or.inl ⟨hiK, hlt⟩
      · exact Or.inr ⟨fun h ↦ hiK h.2, hlt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard : #{i : Fin n | i < K s} = (Finset.range (K s : ℕ)).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hlt : m < (K s : ℕ) := Finset.mem_range.mp hm
      exact ⟨⟨m, hlt.trans (K s).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hcard, Finset.card_range]

private lemma div_dbar_eq_hodgeSign_smul_distDbar {n b q₀ : ℕ} (hb : b + 1 ≤ n)
    (hq : q₀ + 1 = n - b) (v : (Fin (b + 1) ↪o Fin n) → GlobalScalarDist n)
    (J : Fin b ↪o Fin n) :
    (∑ K : Fin (b + 1) ↪o Fin n, ∑ s : Fin (b + 1),
      if removeOrderEmb K s = J then
        (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (K s) (v K) else 0) =
    hodgeSign J • distDbar
      (fun M : Fin q₀ ↪o Fin n ↦
        hodgeSign ((complOrderEmbEquiv hb).symm
          ((Fin.castOrderIso (by omega : q₀ = n - (b + 1))).symm.toOrderEmbedding.trans M)) •
        v ((complOrderEmbEquiv hb).symm
          ((Fin.castOrderIso (by omega : q₀ = n - (b + 1))).symm.toOrderEmbedding.trans M)))
      ((Fin.castOrderIso hq).toOrderEmbedding.trans (complOrderEmb J)) := by
  classical
  let L : Fin (q₀ + 1) ↪o Fin n := (Fin.castOrderIso hq).toOrderEmbedding.trans (complOrderEmb J)
  have hL_set : orderEmbToFinset L = (Finset.univ : Finset (Fin n)) \ orderEmbToFinset J := by
    rw [orderEmbToFinset_cast_trans, orderEmbToFinset_complOrderEmb]
  let idxOf (K : Fin (b + 1) ↪o Fin n) (s : Fin (b + 1)) : Fin (q₀ + 1) :=
    Classical.choose (complOrderEmb_remove_relation hq K s)
  have hidx_val : ∀ K s, removeOrderEmb K s = J → L (idxOf K s) = K s := fun K s hrem ↦ by
    have h1 := (Classical.choose_spec (complOrderEmb_remove_relation hq K s)).1
    change ((Fin.castOrderIso hq).toOrderEmbedding.trans (complOrderEmb (removeOrderEmb K s)))
      (idxOf K s) = K s at h1
    simpa only [L, hrem] using h1
  have hidx_set : ∀ K s, removeOrderEmb K s = J →
      orderEmbToFinset (removeOrderEmb L (idxOf K s)) = orderEmbToFinset (complOrderEmb K) :=
    fun K s hrem ↦ by
      have h1 := (Classical.choose_spec (complOrderEmb_remove_relation hq K s)).2.1
      change orderEmbToFinset (removeOrderEmb ((Fin.castOrderIso hq).toOrderEmbedding.trans
        (complOrderEmb (removeOrderEmb K s))) (idxOf K s)) = _ at h1
      simpa only [L, hrem] using h1
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, distDbar, Finset.smul_sum]
  refine Finset.sum_nbij (fun p : (Fin (b + 1) ↪o Fin n) × Fin (b + 1) ↦ idxOf p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : removeOrderEmb p₁.1 p₁.2 = J := (Finset.mem_filter.mp hp₁).2
    have h2 : removeOrderEmb p₂.1 p₂.2 = J := (Finset.mem_filter.mp hp₂).2
    obtain ⟨hK, hs⟩ := eq_of_removeOrderEmb_eq_of_apply_eq (h1.trans h2.symm)
      ((hidx_val p₁.1 p₁.2 h1).symm.trans ((congrArg L heq).trans (hidx_val p₂.1 p₂.2 h2)))
    exact Prod.ext hK hs
  · intro r _
    have hLr_not : L r ∉ Set.range J := by
      rintro ⟨a, ha⟩
      have hmem : L r ∈ orderEmbToFinset L := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
      rw [hL_set, Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    obtain ⟨⟨K, s⟩, ⟨hrem, hval⟩, _⟩ := exists_unique_insert_orderEmb J hLr_not
    exact ⟨(K, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩,
      L.injective ((hidx_val K s hrem).trans hval)⟩
  · intro p hp
    have hrem : removeOrderEmb p.1 p.2 = J := (Finset.mem_filter.mp hp).2
    have hLr : L (idxOf p.1 p.2) = p.1 p.2 := hidx_val p.1 p.2 hrem
    have hsum : (p.2 : ℕ) + (idxOf p.1 p.2 : ℕ) = (p.1 p.2 : ℕ) :=
      (Classical.choose_spec (complOrderEmb_remove_relation hq p.1 p.2)).2.2
    have hK_eq : (complOrderEmbEquiv hb).symm
        ((Fin.castOrderIso (by omega : q₀ = n - (b + 1))).symm.toOrderEmbedding.trans
          (removeOrderEmb L (idxOf p.1 p.2))) = p.1 := by
      apply (orderEmbEquivPowersetCard n (b + 1)).injective; apply Subtype.ext
      change orderEmbToFinset _ = orderEmbToFinset p.1
      rw [orderEmbToFinset_complOrderEmbEquiv_symm, orderEmbToFinset_cast_trans,
        hidx_set p.1 p.2 hrem, orderEmbToFinset_complOrderEmb,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
    change (-1 : ℂ) ^ (p.2 : ℕ) • distConjWirtingerDerivCLM n (p.1 p.2) (v p.1) =
      hodgeSign J • (-1 : ℂ) ^ (idxOf p.1 p.2 : ℕ) • distConjWirtingerDerivCLM n (L (idxOf p.1 p.2))
        (hodgeSign ((complOrderEmbEquiv hb).symm
          ((Fin.castOrderIso (by omega : q₀ = n - (b + 1))).symm.toOrderEmbedding.trans
            (removeOrderEmb L (idxOf p.1 p.2)))) •
        v ((complOrderEmbEquiv hb).symm
          ((Fin.castOrderIso (by omega : q₀ = n - (b + 1))).symm.toOrderEmbedding.trans
            (removeOrderEmb L (idxOf p.1 p.2)))))
    rw [hLr, hK_eq, map_smul, smul_smul, smul_smul]; congr 1
    rw [hodgeSign, hodgeSign, ← pow_add, ← pow_add]
    have hidx : indexSum J + (p.1 p.2 : ℕ) = indexSum p.1 := by
      rw [← hrem]; exact indexSum_removeOrderEmb p.1 p.2
    have hpar : indexSum J + (idxOf p.1 p.2 : ℕ) + indexSum p.1 =
        (p.2 : ℕ) + 2 * (indexSum J + (idxOf p.1 p.2 : ℕ)) := by omega
    rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Hodge-complement divergence `∂̄`-solver on the complex upper half-space**: for `1 ≤ n` and
`b + 1 ≤ n`, every divergence-free tuple `T` of global scalar distributions indexed by
`Fin b ↪o Fin n` on `complexUpperHalfSpace n hn` admits a tuple `S` of global scalar distributions
indexed by `Fin (b + 1) ↪o Fin n` solving the coordinate divergence `∂̄` equation on
`complexUpperHalfSpace n hn`. -/
theorem exists_divDbar_eq_on_halfSpace {n b : ℕ} (hn : 1 ≤ n) (hb : b + 1 ≤ n)
    (T : (Fin b ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ))
    (hclosed : ∀ (b' : ℕ) (hbb : b' + 1 = b) (J' : Fin b' ↪o Fin n)
        (φ : 𝓓(complexUpperHalfSpace n hn, ℂ)),
      (∑ K : Fin (b' + 1) ↪o Fin n, ∑ s : Fin (b' + 1),
        if removeOrderEmb K s = J' then (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (K s)
          (T ((Fin.castOrderIso hbb).symm.toOrderEmbedding.trans K)) else 0)
        (TestFunction.monoCLMℂ φ) = 0) :
    ∃ S : (Fin (b + 1) ↪o Fin n) → (𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ),
      ∀ J : Fin b ↪o Fin n, ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        (∑ K : Fin (b + 1) ↪o Fin n, ∑ s : Fin (b + 1),
          if removeOrderEmb K s = J then
            (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (K s) (S K) else 0)
          (TestFunction.monoCLMℂ φ) = T J (TestFunction.monoCLMℂ φ) := by
  classical
  let q₀ : ℕ := n - (b + 1); have hq : q₀ + 1 = n - b := by omega
  let eCast : Fin (q₀ + 1) ≃o Fin (n - b) := Fin.castOrderIso hq
  let eCast0 : Fin q₀ ≃o Fin (n - (b + 1)) := Fin.castOrderIso (by omega : q₀ = n - (b + 1))
  let Tdual : (Fin (q₀ + 1) ↪o Fin n) → GlobalScalarDist n := fun L ↦
    hodgeSign ((complOrderEmbEquiv (by omega : b ≤ n)).symm (eCast.symm.toOrderEmbedding.trans L)) •
      T ((complOrderEmbEquiv (by omega : b ≤ n)).symm (eCast.symm.toOrderEmbedding.trans L))
  have hTdual_closed : ∀ K : Fin (q₀ + 2) ↪o Fin n, ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
      distDbar Tdual K (TestFunction.monoCLMℂ φ) = 0 := by
    intro K φ
    cases b with
    | zero =>
      exfalso; have : q₀ + 2 ≤ n := by simpa using Fintype.card_le_of_injective K K.injective
      omega
    | succ b' =>
      have hq' : (q₀ + 1) + 1 = n - b' := by omega
      let eCast' : Fin (q₀ + 2) ≃o Fin (n - b') := Fin.castOrderIso hq'
      let J' : Fin b' ↪o Fin n :=
        (complOrderEmbEquiv (by omega : b' ≤ n)).symm (eCast'.symm.toOrderEmbedding.trans K)
      have hK_eq : K = eCast'.toOrderEmbedding.trans (complOrderEmb J') := by
        ext r
        have h1 := (complOrderEmbEquiv (by omega : b' ≤ n)).apply_symm_apply
          (eCast'.symm.toOrderEmbedding.trans K)
        simpa [J', complOrderEmbEquiv] using
          (congrArg (fun f : Fin (n - b') ↪o Fin n ↦ (f (eCast' r) : ℕ)) h1).symm
      have hdiv := div_dbar_eq_hodgeSign_smul_distDbar (n := n) (b := b') (q₀ := q₀ + 1)
        (by omega) hq' T J'
      have htrans : ∀ x : Fin (b' + 1) ↪o Fin n,
          (Fin.castOrderIso (rfl : b' + 1 = b' + 1)).symm.toOrderEmbedding.trans x = x :=
        fun x ↦ by ext i; rfl
      have hdiv_zero : (∑ M : Fin (b' + 1) ↪o Fin n, ∑ s : Fin (b' + 1),
          if removeOrderEmb M s = J' then
            (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (M s) (T M) else 0)
          (TestFunction.monoCLMℂ φ) = 0 := by simpa only [htrans] using hclosed b' rfl J' φ
      change _ = hodgeSign J' • distDbar Tdual (eCast'.toOrderEmbedding.trans (complOrderEmb J'))
        at hdiv
      rw [← hK_eq] at hdiv
      have hsmul0 := congrArg
        (fun u : GlobalScalarDist n ↦ hodgeSign J' * u (TestFunction.monoCLMℂ φ)) hdiv
      simp only [hdiv_zero, mul_zero, smul_apply, smul_eq_mul, ← mul_assoc, hodgeSign_sq,
        one_mul] at hsmul0
      exact hsmul0.symm
  obtain ⟨Sdual, hSdual⟩ := exists_distDbar_eq_on_halfSpace hn (by omega : q₀ + 1 ≤ n)
    Tdual hTdual_closed
  let S : (Fin (b + 1) ↪o Fin n) → GlobalScalarDist n := fun K ↦
    hodgeSign K • Sdual (eCast0.toOrderEmbedding.trans (complOrderEmb K))
  refine ⟨S, fun J φ ↦ ?_⟩
  have hdiv := div_dbar_eq_hodgeSign_smul_distDbar hb hq S J
  have hvDual_eq : (fun M : Fin q₀ ↪o Fin n ↦
      hodgeSign ((complOrderEmbEquiv hb).symm (eCast0.symm.toOrderEmbedding.trans M)) •
        S ((complOrderEmbEquiv hb).symm (eCast0.symm.toOrderEmbedding.trans M))) = Sdual := by
    ext M ψ; dsimp only [S]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hodgeSign_sq, one_mul]
    congr 2; ext a
    have h1 := (complOrderEmbEquiv hb).apply_symm_apply (eCast0.symm.toOrderEmbedding.trans M)
    simpa [complOrderEmbEquiv] using
      congrArg (fun f : Fin (n - (b + 1)) ↪o Fin n ↦ (f (eCast0 a) : ℕ)) h1
  rw [hvDual_eq] at hdiv
  rw [hdiv, smul_apply, smul_eq_mul, hSdual (eCast.toOrderEmbedding.trans (complOrderEmb J)) φ]
  dsimp only [Tdual]
  have hJ_back : (complOrderEmbEquiv (by omega : b ≤ n)).symm
      (eCast.symm.toOrderEmbedding.trans (eCast.toOrderEmbedding.trans (complOrderEmb J))) = J := by
    have hinner : eCast.symm.toOrderEmbedding.trans
        (eCast.toOrderEmbedding.trans (complOrderEmb J)) =
        complOrderEmbEquiv (by omega : b ≤ n) J := by ext r; simp [complOrderEmbEquiv]
    rw [hinner, Equiv.symm_apply_apply]
  rw [hJ_back, smul_apply, smul_eq_mul, ← mul_assoc, hodgeSign_sq, one_mul]

end HodgeComplement

end Complex
